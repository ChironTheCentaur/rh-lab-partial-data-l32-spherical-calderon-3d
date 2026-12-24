/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalKelvinOddPairing3D

/-!
# AH80 rung 7c, part R4: partial-data Calderón uniqueness with a spherical inaccessible part (ℝ³)

Plan of the whole rung: `/mnt/project-files/board-1215-sidework/AH80-spherical-kelvin/r7c/PLAN.md`.

## The theorem (`spherical_isakov_partial_data_uniqueness`)

Let `Ω ⊆ ℝ³` be a bounded measurable set, `c ∈ ℝ³`, `ρ > 0`, and assume

* `Ω ⊆ B(c, ρ)` (`Ω` lies inside the ball, so its boundary can touch the sphere
  `S = ∂B(c, ρ)` only from inside);
* `c ∉ closure Ω` (the centre of the sphere stays away from `Ω`);
* some point `p` of the sphere is not in `closure Ω` (the inaccessible part `∂Ω ∩ S` is not the
  whole sphere).

Let `q₁, q₂` be real, measurable, bounded by `M` on `Ω`, with `L∞` representatives `q₁L, q₂L`
for which the weak Dirichlet problem is well posed (`SchrodWellPosedDom`). **Data used:** the weak
Dirichlet-to-Neumann pairings `⟨Λ_{q_k} g, h⟩` of `AH94` agree for all Dirichlet data `g, h` in
`H10DomOff hb S`, the `H¹(Ω)`-closure of the `C²` functions whose support misses the sphere
(`HasEqualWeakH1DtNDomOn`). In words: Dirichlet data vanish on the spherical part `∂Ω ∩ S`, and
the Neumann data are read only on the rest of the boundary. **Conclusion:** `q₁ = q₂` a.e. on `Ω`.
No hypothesis is left over beyond the three geometric ones above.

This is Isakov's 2007 spherical partial-data theorem (Inverse Probl. Imaging 1, Thm 1) in the
case `c ∉ closure Ω`, for bounded measurable potentials on an arbitrary bounded measurable domain,
in the weak `H¹` formulation of `DomainSobolevH1DtN3D`. Isakov also allows `c ∈ Ω` (by a Möbius
change to the half-space case); that case is **not** covered here.

## Route

* **Pole (`exists_annulus_of_pole`).** With `ε = dist(p, closure Ω) > 0` and
  `d = dist(c, closure Ω) > 0`, both `Ω` and its Kelvin reflection `K⁻¹Ω` stay at distance `≥ ε`
  from `p` (`‖Ky - p‖ = ρ ‖y - p‖ / ‖y - c‖ ≥ ‖y - p‖` for `y` inside the ball), and inside
  `B(p, ρ²/d + 2ρ)`. So `Ω ∪ K⁻¹Ω` is well inside an annulus around `p`, which is the
  hypothesis R3 left open.
* **Split (`integral_odd_mul_odd_split`).** `∫_Ω Q (u₁ + K♯u₁)(u₂ + K♯u₂)` equals the glued main
  term `∫_A Q̃ u₁ u₂` (`Q̃ = 1_Ω Q + 1_{K⁻¹Ω} (ρ/‖·-c‖)⁴ Q∘K`, Kelvin change of variables) plus
  the two cross terms `∫_Ω Q u₁ K♯u₂` and `∫_Ω Q K♯u₁ u₂`.
* **CGO limit (`integral_oddGlue_kAmp_sq_planeWave`).** Rung 6 CGOs at the pole `p` with
  directions `(e, w)` and `(-e, -w)`, `e` tangent to the sphere at `p` and `w` not tangent. The
  main term converges to `∫_A Q̃ ‖x-p‖⁻² e^{i⟨Kx, ξ⟩}` with an `O(1/τ)` error; in the cross terms
  the real exponents cancel exactly (`norm_crossPhase₁`, `norm_crossPhase₂`), the remainder parts
  are `O(1/τ)` (the reflection is an `L²` contraction from `K⁻¹Ω` to `Ω`,
  `l2n_kOddC_le`), and the amplitude parts tend to `0` by spherical non-stationary phase
  (`tendsto_cgo_cross_term_of_opposite`, step 3).
* **Directions (`exists_tangent_frame`, `integral_oddGlue_kAmp_sq_planeWave_all`).** Such a frame
  `e, w ⊥ ξ` exists whenever `⟨ξ, m⟩ ≠ 0` for a fixed `m ⊥ (p - c)`; the remaining `ξ` follow by
  continuity of `ξ ↦ ∫_A Q̃ ‖x-p‖⁻² e^{i⟨Kx, ξ⟩}`.
* **Fourier (rung 7a `ae_eq_zero_of_kelvin_fourier`)** gives `Q̃ = 0` a.e. on the annulus, so
  `q₁ = q₂` a.e. on `Ω`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalIsakovUniqueness3D

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
  (R3 kelvin kelvin_kelvin norm_kelvin_sub norm_kelvin_sub_kelvin kAmp kelvinLinWeight
    kelvinLinWeight_kelvin)
open MathlibExt.Analysis.Scattering.SphericalKelvinNonStationaryPhase3D
  (kelvinLinWeight_neg tendsto_cgo_cross_term_of_opposite cgoPhase)
open MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D (sphCarlemanConst
  sphCarlemanConst_nonneg)
open MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D
  (sphAnnulus sphAnnulusOpen measurableSet_sphAnnulus sphExp sphPhase sphAmp norm_sphExp
    measurable_sphExp measurable_sphAmp sph_cgo_exists sphCGOSource kAmp_le norm_integral_mul_le
    flatTransport_planeWave flatTransport_const)
open MathlibExt.Analysis.Scattering.SphericalKelvinCGOUniqueness3D
  (IsSphWeakSol sphExp_mul_neg planeWave contDiff_planeWave memLp_sphAmp isSphWeakSol_cgo
    sqrt_le_of_le_four_mul exists_orthonormal_perp ae_eq_zero_of_kelvin_fourier norm_planeWave)
open MathlibExt.Analysis.Scattering.SphericalIsakovPartialData3D (HasEqualWeakH1DtNDomOn)
open MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D (qKel)
open MathlibExt.Analysis.Scattering.SphericalKelvinOddPairing3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1 — Choosing the pole: `Ω ∪ K⁻¹Ω` sits inside an annulus around `p` -/

section Geometry

variable {Ω : Set E3} {c p : E3} {ρ : ℝ}

lemma kelvin_of_mem_sphere (hp : ‖p - c‖ = ρ) (hρ : 0 < ρ) : kelvin c ρ p = p := by
  have h : ρ ^ 2 / ‖p - c‖ ^ 2 = 1 := by rw [hp]; field_simp
  simp [kelvin, h]

/-- For `y` inside the ball, the reflection moves `y` away from the pole:
`‖K y - p‖ = ρ ‖y - p‖ / ‖y - c‖ ≥ ‖y - p‖`. -/
lemma norm_sub_pole_le_kelvin (hρ : 0 < ρ) (hp : ‖p - c‖ = ρ) {y : E3} (hyc : y ≠ c)
    (hy : ‖y - c‖ < ρ) : ‖y - p‖ ≤ ‖kelvin c ρ y - p‖ := by
  have hpc : p ≠ c := by
    intro h; rw [h, sub_self, norm_zero] at hp; linarith
  have hr : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hyc)
  have hK := norm_kelvin_sub_kelvin (R := ρ) hyc hpc
  rw [kelvin_of_mem_sphere hp hρ, hp] at hK
  rw [hK, le_div_iff₀ (by positivity)]
  have h0 : 0 ≤ ‖y - p‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hy.le (mul_nonneg h0 hρ.le)]

/-- **The pole.** If `p` is a point of the sphere outside `closure Ω` and the centre `c` is
outside `closure Ω`, then `Ω ∪ K⁻¹Ω` is at positive distance inside an annulus around `p`. -/
theorem exists_annulus_of_pole (hρ : 0 < ρ) (hΩc : Ω ⊆ Metric.ball c ρ) (hcΩ : c ∉ closure Ω)
    (hp : ‖p - c‖ = ρ) (hpΩ : p ∉ closure Ω) (hne : Ω.Nonempty) :
    ∃ d r₁ r₂ δ : ℝ, 0 < d ∧ (∀ x ∈ Ω, d ≤ ‖x - c‖) ∧ 0 < r₁ ∧ 0 < δ ∧
      Metric.cthickening δ (Ω ∪ kelvin c ρ ⁻¹' Ω) ⊆ sphAnnulusOpen p r₁ r₂ := by
  have hcΩ' : c ∉ Ω := fun h => hcΩ (subset_closure h)
  set d := Metric.infDist c (closure Ω) with hd_def
  set ε := Metric.infDist p (closure Ω) with hε_def
  have hd : 0 < d := (isClosed_closure.notMem_iff_infDist_pos hne.closure).1 hcΩ
  have hε : 0 < ε := (isClosed_closure.notMem_iff_infDist_pos hne.closure).1 hpΩ
  have hdΩ : ∀ x ∈ Ω, d ≤ ‖x - c‖ := fun x hx => by
    rw [← dist_eq_norm, dist_comm]; exact Metric.infDist_le_dist_of_mem (subset_closure hx)
  have hεΩ : ∀ x ∈ Ω, ε ≤ ‖x - p‖ := fun x hx => by
    rw [← dist_eq_norm, dist_comm]; exact Metric.infDist_le_dist_of_mem (subset_closure hx)
  set L : ℝ := ρ ^ 2 / d + 2 * ρ with hL
  -- every point of `G = Ω ∪ K⁻¹Ω` lies in `ε ≤ ‖· - p‖ ≤ L`
  have hG : ∀ g ∈ Ω ∪ kelvin c ρ ⁻¹' Ω, ε ≤ ‖g - p‖ ∧ ‖g - p‖ ≤ L := by
    rintro g (hg | hg)
    · refine ⟨hεΩ g hg, ?_⟩
      have h1 : ‖g - c‖ < ρ := by
        have := hΩc hg; rwa [Metric.mem_ball, dist_eq_norm] at this
      have h2 : ‖g - p‖ ≤ ‖g - c‖ + ‖p - c‖ := by
        rw [show g - p = (g - c) - (p - c) by abel]; exact norm_sub_le _ _
      have : 0 ≤ ρ ^ 2 / d := by positivity
      rw [hL]; linarith
    · have hgc := ne_center_of_mem_preimage hcΩ' hg
      set x := kelvin c ρ g with hx
      have hxΩ : x ∈ Ω := hg
      have hxc := ne_center_of_mem hcΩ' hxΩ
      have hxr : ‖x - c‖ < ρ := by
        have := hΩc hxΩ; rwa [Metric.mem_ball, dist_eq_norm] at this
      have hgx : g = kelvin c ρ x := (kelvin_kelvin hρ.ne' hgc).symm
      refine ⟨?_, ?_⟩
      · rw [hgx]; exact (hεΩ x hxΩ).trans (norm_sub_pole_le_kelvin hρ hp hxc hxr)
      · have hxpos : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
        have h1 : ‖g - c‖ ≤ ρ ^ 2 / d := by
          rw [hgx, norm_kelvin_sub hxc]
          exact div_le_div_of_nonneg_left (by positivity) hd (hdΩ x hxΩ)
        have h2 : ‖g - p‖ ≤ ‖g - c‖ + ‖p - c‖ := by
          rw [show g - p = (g - c) - (p - c) by abel]; exact norm_sub_le _ _
        rw [hL]; linarith
  refine ⟨d, ε / 2, L + ε, ε / 4, hd, hdΩ, by positivity, by positivity, ?_⟩
  refine (Metric.cthickening_subset_thickening' (by positivity : 0 < ε / 3) (by linarith) _).trans
    ?_
  intro z hz
  obtain ⟨g, hg, hzg⟩ := Metric.mem_thickening_iff.1 hz
  rw [dist_eq_norm] at hzg
  obtain ⟨h1, h2⟩ := hG g hg
  have t1 : ‖g - p‖ ≤ ‖z - g‖ + ‖z - p‖ := by
    rw [show g - p = (z - p) - (z - g) by abel]
    exact (norm_sub_le _ _).trans (by rw [add_comm])
  have t2 : ‖z - p‖ ≤ ‖z - g‖ + ‖g - p‖ := by
    rw [show z - p = (z - g) + (g - p) by abel]; exact norm_add_le _ _
  constructor <;> linarith

lemma subset_sphAnnulus_of_cthickening {G : Set E3} {r₁ r₂ δ : ℝ}
    (hGA : Metric.cthickening δ G ⊆ sphAnnulusOpen p r₁ r₂) : G ⊆ sphAnnulus p r₁ r₂ :=
  fun x hx => by
    have h := hGA (Metric.self_subset_cthickening G hx)
    exact ⟨h.1.le, h.2.le⟩

end Geometry

/-! ## Section 2 — `L²` bookkeeping -/

section L2

/-- The `L²` norm, written out. -/
def l2n {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) : ℝ :=
  Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)

lemma l2n_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) : 0 ≤ l2n μ f :=
  Real.sqrt_nonneg _

lemma memLp_mul_of_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α} {θ h : α → ℂ}
    {B : ℝ} (hθm : AEStronglyMeasurable θ μ) (hθ : ∀ᵐ x ∂μ, ‖θ x‖ ≤ B) (hh : MemLp h 2 μ) :
    MemLp (fun x => θ x * h x) 2 μ :=
  hh.of_le_mul (c := B) (hθm.mul hh.aestronglyMeasurable) (by
    filter_upwards [hθ] with x hx
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

lemma l2n_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {θ h : α → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hθ : ∀ᵐ x ∂μ, ‖θ x‖ ≤ B) (hh : MemLp h 2 μ) :
    l2n μ (fun x => θ x * h x) ≤ B * l2n μ h := by
  rw [l2n, l2n, ← Real.sqrt_sq hB, ← Real.sqrt_mul (sq_nonneg _), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).1 hh).const_mul _) ?_)
  filter_upwards [hθ] with x hx
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)

lemma l2n_mono_set {s t : Set E3} (hst : s ⊆ t) {f : E3 → ℂ}
    (hf : MemLp f 2 (volume.restrict t)) :
    l2n (volume.restrict s) f ≤ l2n (volume.restrict t) f := by
  refine Real.sqrt_le_sqrt (setIntegral_mono_set
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall fun x hx => hst hx))

/-- **Bilinear remainder estimate.** For `‖θ‖ ≤ B`,
`‖∫ θ (f₀ + f)(g₀ + g) - ∫ θ f₀ g₀‖ ≤ B (‖f₀‖ ‖g‖ + ‖f‖ ‖g₀‖ + ‖f‖ ‖g‖)` (`L²` norms). -/
theorem norm_integral_bilinear_sub_le {μ : Measure E3}
    {θ f₀ f g₀ g : E3 → ℂ} {B : ℝ} (hB : 0 ≤ B) (hθm : AEStronglyMeasurable θ μ)
    (hθ : ∀ᵐ x ∂μ, ‖θ x‖ ≤ B) (hf₀ : MemLp f₀ 2 μ) (hf : MemLp f 2 μ) (hg₀ : MemLp g₀ 2 μ)
    (hg : MemLp g 2 μ) :
    ‖∫ x, θ x * (f₀ x + f x) * (g₀ x + g x) ∂μ - ∫ x, θ x * f₀ x * g₀ x ∂μ‖ ≤
      B * (l2n μ f₀ * l2n μ g + l2n μ f * l2n μ g₀ + l2n μ f * l2n μ g) := by
  have m0 := memLp_mul_of_ae_bound hθm hθ hf₀
  have m1 := memLp_mul_of_ae_bound hθm hθ hf
  have i0 : Integrable (fun x => (θ x * f₀ x) * g₀ x) μ := m0.integrable_mul hg₀
  have i1 : Integrable (fun x => (θ x * f₀ x) * g x) μ := m0.integrable_mul hg
  have i2 : Integrable (fun x => (θ x * f x) * g₀ x) μ := m1.integrable_mul hg₀
  have i3 : Integrable (fun x => (θ x * f x) * g x) μ := m1.integrable_mul hg
  have e1 := integral_add ((i0.add i1).add i2) i3
  have e2 := integral_add (i0.add i1) i2
  have e3 := integral_add i0 i1
  simp only [Pi.add_apply] at e1 e2 e3
  have hsplit : ∫ x, θ x * (f₀ x + f x) * (g₀ x + g x) ∂μ =
      ∫ x, (θ x * f₀ x) * g₀ x + (θ x * f₀ x) * g x + (θ x * f x) * g₀ x +
        (θ x * f x) * g x ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [hsplit, e1, e2, e3]
  have hdiff : ∫ x, (θ x * f₀ x) * g₀ x ∂μ + ∫ x, (θ x * f₀ x) * g x ∂μ +
      ∫ x, (θ x * f x) * g₀ x ∂μ + ∫ x, (θ x * f x) * g x ∂μ - ∫ x, θ x * f₀ x * g₀ x ∂μ =
      ∫ x, (θ x * f₀ x) * g x ∂μ + ∫ x, (θ x * f x) * g₀ x ∂μ +
        ∫ x, (θ x * f x) * g x ∂μ := by ring
  rw [hdiff]
  have b1 := norm_integral_mul_le m0 hg
  have b2 := norm_integral_mul_le m1 hg₀
  have b3 := norm_integral_mul_le m1 hg
  have n0 := l2n_mul_le hB hθ hf₀
  have n1 := l2n_mul_le hB hθ hf
  change _ ≤ l2n μ _ * l2n μ g at b1
  change _ ≤ l2n μ _ * l2n μ g₀ at b2
  change _ ≤ l2n μ _ * l2n μ g at b3
  have hg0 := l2n_nonneg μ g
  have hg₀0 := l2n_nonneg μ g₀
  have c1 := mul_le_mul_of_nonneg_right n0 hg0
  have c2 := mul_le_mul_of_nonneg_right n1 hg₀0
  have c3 := mul_le_mul_of_nonneg_right n1 hg0
  calc ‖∫ x, (θ x * f₀ x) * g x ∂μ + ∫ x, (θ x * f x) * g₀ x ∂μ +
        ∫ x, (θ x * f x) * g x ∂μ‖
      ≤ ‖∫ x, (θ x * f₀ x) * g x ∂μ‖ + ‖∫ x, (θ x * f x) * g₀ x ∂μ‖ +
          ‖∫ x, (θ x * f x) * g x ∂μ‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ B * (l2n μ f₀ * l2n μ g + l2n μ f * l2n μ g₀ + l2n μ f * l2n μ g) := by
        nlinarith [b1, b2, b3, c1, c2, c3]

/-- `B (α ε₂ + ε₁ β + ε₁ ε₂) ≤ B (α D₂ + D₁ β + D₁ D₂) / τ` when `ε_k ≤ D_k / τ`, `τ ≥ 1`. -/
lemma tri_bound {B α β ε₁ ε₂ D₁ D₂ τ : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hε₂ : 0 ≤ ε₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hτ : 1 ≤ τ) (h1 : ε₁ ≤ D₁ / τ)
    (h2 : ε₂ ≤ D₂ / τ) :
    B * (α * ε₂ + ε₁ * β + ε₁ * ε₂) ≤ B * (α * D₂ + D₁ * β + D₁ * D₂) / τ := by
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos hτ
  have h12 : ε₁ * ε₂ ≤ D₁ * D₂ / τ := by
    calc ε₁ * ε₂ ≤ (D₁ / τ) * (D₂ / τ) := mul_le_mul h1 h2 hε₂ (by positivity)
      _ = D₁ * D₂ / τ / τ := by ring
      _ ≤ D₁ * D₂ / τ := div_le_self (by positivity) hτ
  have a1 := mul_le_mul_of_nonneg_left h2 hα
  have a2 := mul_le_mul_of_nonneg_right h1 hβ
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB
  calc α * ε₂ + ε₁ * β + ε₁ * ε₂ ≤ α * (D₂ / τ) + D₁ / τ * β + D₁ * D₂ / τ := by linarith
    _ = (α * D₂ + D₁ * β + D₁ * D₂) / τ := by ring

end L2

/-! ## Section 3 — The reflection on `L²` and the change of variables of the main term -/

section Transport

variable {Ω : Set E3} {c : E3} {ρ : ℝ}

theorem integral_norm_sq_kOddC (hΩ : MeasurableSet Ω) (hcΩ : c ∉ Ω) (hρ : 0 < ρ) (u : E3 → ℂ) :
    ∫ x in Ω, ‖kOddC c ρ u x‖ ^ 2 =
      ∫ y in kelvin c ρ ⁻¹' Ω, (ρ / ‖y - c‖) ^ 4 * ‖u y‖ ^ 2 := by
  rw [setIntegral_kelvin_preimage_smul hΩ hcΩ hρ.ne']
  refine setIntegral_congr_fun hΩ fun x hx => ?_
  have hxc := ne_center_of_mem hcΩ hx
  have hr : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
  simp only [kOddC, norm_mul, Complex.norm_real, Real.norm_eq_abs, smul_eq_mul,
    norm_kelvin_sub hxc, abs_neg, abs_of_nonneg (by positivity : 0 ≤ ρ / ‖x - c‖)]
  field_simp

/-- The odd reflection `K♯ : L²(K⁻¹Ω) → L²(Ω)` does not increase the `L²` norm. -/
theorem l2n_kOddC_le (hΩ : MeasurableSet Ω) (hcΩ : c ∉ Ω) (hρ : 0 < ρ)
    (hΩc : Ω ⊆ Metric.ball c ρ) {u : E3 → ℂ} (hu : MemLp u 2 (volume.restrict (kelvin c ρ ⁻¹' Ω))) :
    l2n (volume.restrict Ω) (kOddC c ρ u) ≤ l2n (volume.restrict (kelvin c ρ ⁻¹' Ω)) u := by
  have hK : MeasurableSet (kelvin c ρ ⁻¹' Ω) := measurableSet_kelvin_preimage hΩ c ρ
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  refine Real.sqrt_le_sqrt ?_
  rw [integral_norm_sq_kOddC hΩ hcΩ hρ u]
  refine setIntegral_mono_on ?_ hu2 hK fun y hy => ?_
  · refine hu2.bdd_mul (c := 1) ?_ ?_
    · exact ((measurable_const.div
        ((measurable_id.sub_const c).norm)).pow_const 4).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hK] with y hy
      have hlt := lt_norm_of_mem_preimage hρ hΩc hcΩ hy
      rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity) ((div_le_one (hρ.trans hlt)).2 hlt.le)
  · have hlt := lt_norm_of_mem_preimage hρ hΩc hcΩ hy
    have h1 : (ρ / ‖y - c‖) ^ 4 ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one (hρ.trans hlt)).2 hlt.le)
    exact (mul_le_of_le_one_left (sq_nonneg _) h1)

/-- The doubly reflected product is the weighted product on `K⁻¹Ω`. -/
theorem integral_kOddC_mul_kOddC (hΩ : MeasurableSet Ω) (hcΩ : c ∉ Ω) (hρ : 0 < ρ)
    (Q : E3 → ℝ) (u₁ u₂ : E3 → ℂ) :
    ∫ x in Ω, (Q x : ℂ) * kOddC c ρ u₁ x * kOddC c ρ u₂ x =
      ∫ y in kelvin c ρ ⁻¹' Ω, (qKel c ρ Q y : ℂ) * u₁ y * u₂ y := by
  rw [setIntegral_kelvin_preimage_smul hΩ hcΩ hρ.ne']
  refine setIntegral_congr_fun hΩ fun x hx => ?_
  have hxc := ne_center_of_mem hcΩ hx
  have hr : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
  simp only [kOddC, qKel, Complex.real_smul, norm_kelvin_sub hxc, kelvin_kelvin hρ.ne' hxc]
  push_cast
  field_simp

/-- **Split of the odd product.** For `L²` functions on a measurable `A ⊇ Ω ∪ K⁻¹Ω`, the odd
product integral is the glued main term plus the two cross terms. -/
theorem integral_odd_mul_odd_split (hΩ : MeasurableSet Ω) (hρ : 0 < ρ)
    (hΩc : Ω ⊆ Metric.ball c ρ) (hcΩ : c ∉ Ω) {d : ℝ} (hd : 0 < d) (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - c‖)
    {A : Set E3} (hGA : Ω ∪ kelvin c ρ ⁻¹' Ω ⊆ A) {Q : E3 → ℝ} {MQ : ℝ}
    (hQm : Measurable Q) (hQM : ∀ x ∈ Ω, |Q x| ≤ MQ) {u₁ u₂ : E3 → ℂ}
    (hu₁ : MemLp u₁ 2 (volume.restrict A)) (hu₂ : MemLp u₂ 2 (volume.restrict A)) :
    ∫ x in Ω, (Q x : ℂ) * (u₁ x + kOddC c ρ u₁ x) * (u₂ x + kOddC c ρ u₂ x) =
      (∫ x in A, ((oddGlue Ω c ρ Q (qKel c ρ Q) x : ℝ) : ℂ) * u₁ x * u₂ x) +
        (∫ x in Ω, (Q x : ℂ) * u₁ x * kOddC c ρ u₂ x) +
        ∫ x in Ω, (Q x : ℂ) * kOddC c ρ u₁ x * u₂ x := by
  set K' := kelvin c ρ ⁻¹' Ω with hK'_def
  have hK' : MeasurableSet K' := measurableSet_kelvin_preimage hΩ c ρ
  have hdisj := disjoint_kelvin_preimage hρ hΩc hcΩ
  have hΩA : Ω ⊆ A := Set.subset_union_left.trans hGA
  have hKA : K' ⊆ A := Set.subset_union_right.trans hGA
  have rΩ : ∀ {u : E3 → ℂ}, MemLp u 2 (volume.restrict A) → MemLp u 2 (volume.restrict Ω) :=
    fun hu => hu.mono_measure (Measure.restrict_mono hΩA le_rfl)
  have rK : ∀ {u : E3 → ℂ}, MemLp u 2 (volume.restrict A) → MemLp u 2 (volume.restrict K') :=
    fun hu => hu.mono_measure (Measure.restrict_mono hKA le_rfl)
  have v₁ := memLp_kOddC hΩ hcΩ hρ hΩc hd hdΩ (rK hu₁)
  have v₂ := memLp_kOddC hΩ hcΩ hρ hΩc hd hdΩ (rK hu₂)
  -- the potential as a bounded multiplier on `Ω`
  have hQc : AEStronglyMeasurable (fun x => (Q x : ℂ)) (volume.restrict Ω) :=
    (Complex.measurable_ofReal.comp hQm).aestronglyMeasurable
  have hQb : ∀ᵐ x ∂(volume.restrict Ω), ‖(Q x : ℂ)‖ ≤ MQ :=
    (ae_restrict_iff' hΩ).2 (Filter.Eventually.of_forall fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hQM x hx)
  have mQ : ∀ {h : E3 → ℂ}, MemLp h 2 (volume.restrict Ω) →
      MemLp (fun x => (Q x : ℂ) * h x) 2 (volume.restrict Ω) := fun hh =>
    memLp_mul_of_ae_bound hQc hQb hh
  have i11 : Integrable (fun x => (Q x : ℂ) * u₁ x * u₂ x) (volume.restrict Ω) :=
    (mQ (rΩ hu₁)).integrable_mul (rΩ hu₂)
  have i22 : Integrable (fun x => (Q x : ℂ) * kOddC c ρ u₁ x * kOddC c ρ u₂ x)
      (volume.restrict Ω) := (mQ v₁).integrable_mul v₂
  have i12 : Integrable (fun x => (Q x : ℂ) * u₁ x * kOddC c ρ u₂ x) (volume.restrict Ω) :=
    (mQ (rΩ hu₁)).integrable_mul v₂
  have i21 : Integrable (fun x => (Q x : ℂ) * kOddC c ρ u₁ x * u₂ x) (volume.restrict Ω) :=
    (mQ v₁).integrable_mul (rΩ hu₂)
  have e1 := integral_add ((i11.add i22).add i12) i21
  have e2 := integral_add (i11.add i22) i12
  have e3 := integral_add i11 i22
  simp only [Pi.add_apply] at e1 e2 e3
  have hsplit : ∫ x in Ω, (Q x : ℂ) * (u₁ x + kOddC c ρ u₁ x) * (u₂ x + kOddC c ρ u₂ x) =
      ∫ x in Ω, (Q x : ℂ) * u₁ x * u₂ x + (Q x : ℂ) * kOddC c ρ u₁ x * kOddC c ρ u₂ x +
        (Q x : ℂ) * u₁ x * kOddC c ρ u₂ x + (Q x : ℂ) * kOddC c ρ u₁ x * u₂ x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [hsplit, e1, e2, e3, integral_kOddC_mul_kOddC hΩ hcΩ hρ Q u₁ u₂]
  -- the glued main term
  have hqK : ∀ y ∈ K', |qKel c ρ Q y| ≤ max MQ 0 := fun y hy => by
    have h := abs_oddGlue_qKel_le hρ hΩc hcΩ hQM y
    rwa [oddGlue_of_mem_preimage hdisj _ _ hy] at h
  have jK : Integrable (fun y => (qKel c ρ Q y : ℂ) * u₁ y * u₂ y) (volume.restrict K') := by
    have hm : MemLp (fun y => (qKel c ρ Q y : ℂ) * u₁ y) 2 (volume.restrict K') :=
      memLp_mul_of_ae_bound (B := max MQ 0)
        (Complex.measurable_ofReal.comp (measurable_qKel c ρ hQm)).aestronglyMeasurable
        ((ae_restrict_iff' hK').2 (Filter.Eventually.of_forall fun y hy => by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact hqK y hy)) (rK hu₁)
    exact hm.integrable_mul (rK hu₂)
  have hpt : ∀ x, ((oddGlue Ω c ρ Q (qKel c ρ Q) x : ℝ) : ℂ) * u₁ x * u₂ x =
      Ω.indicator (fun x => (Q x : ℂ) * u₁ x * u₂ x) x +
        K'.indicator (fun y => (qKel c ρ Q y : ℂ) * u₁ y * u₂ y) x := fun x => by
    rw [hK'_def]
    by_cases h1 : x ∈ Ω <;> by_cases h2 : x ∈ kelvin c ρ ⁻¹' Ω <;>
      simp [oddGlue, h1, h2, add_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add ((IntegrableOn.integrable_indicator i11 hΩ).restrict)
      ((IntegrableOn.integrable_indicator jK hK').restrict),
    setIntegral_indicator hΩ, setIntegral_indicator hK', Set.inter_eq_right.2 hΩA,
    Set.inter_eq_right.2 hKA]

end Transport

/-! ## Section 4 — The cross phases -/

section Phases

variable {c p e w : E3} {ρ : ℝ}

/-- The cross phase of the first cross term. -/
def crossPhase₁ (c : E3) (ρ : ℝ) (p e w : E3) (τ : ℝ) (x : E3) : ℂ :=
  sphExp p e w τ x * sphExp p (-e) (-w) τ (kelvin c ρ x)

/-- The cross phase of the second cross term. -/
def crossPhase₂ (c : E3) (ρ : ℝ) (p e w : E3) (τ : ℝ) (x : E3) : ℂ :=
  sphExp p e w τ (kelvin c ρ x) * sphExp p (-e) (-w) τ x

lemma measurable_crossPhase₁ (c : E3) (ρ : ℝ) (p e w : E3) (τ : ℝ) :
    Measurable (crossPhase₁ c ρ p e w τ) :=
  (measurable_sphExp p e w τ).mul
    ((measurable_sphExp p (-e) (-w) τ).comp
      (MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.measurable_kelvin c ρ))

lemma measurable_crossPhase₂ (c : E3) (ρ : ℝ) (p e w : E3) (τ : ℝ) :
    Measurable (crossPhase₂ c ρ p e w τ) :=
  ((measurable_sphExp p e w τ).comp
      (MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.measurable_kelvin c ρ)).mul
    (measurable_sphExp p (-e) (-w) τ)

/-- With `e` tangent at `p`, the real exponents of the first cross term cancel exactly. -/
lemma norm_crossPhase₁ (hρ : 0 < ρ) (hp : ‖p - c‖ = ρ) (he : ⟪p - c, e⟫ = 0) {x : E3}
    (hx : x ≠ c) (hxp : x ≠ p) (τ : ℝ) : ‖crossPhase₁ c ρ p e w τ x‖ = 1 := by
  rw [crossPhase₁, norm_mul, norm_sphExp, norm_sphExp, kelvinLinWeight_neg,
    kelvinLinWeight_kelvin hρ hp he hx hxp, ← Real.exp_add]
  simp

lemma norm_crossPhase₂ (hρ : 0 < ρ) (hp : ‖p - c‖ = ρ) (he : ⟪p - c, e⟫ = 0) {x : E3}
    (hx : x ≠ c) (hxp : x ≠ p) (τ : ℝ) : ‖crossPhase₂ c ρ p e w τ x‖ = 1 := by
  rw [crossPhase₂, norm_mul, norm_sphExp, norm_sphExp, kelvinLinWeight_neg,
    kelvinLinWeight_kelvin hρ hp he hx hxp, ← Real.exp_add]
  simp

/-- The amplitude part of the first cross term vanishes in the limit (step 3). -/
lemma tendsto_crossPhase₁ (hρ : 0 < ρ) (hp : ‖p - c‖ = ρ) (he : ⟪p - c, e⟫ = 0)
    (hw : ⟪p - c, w⟫ ≠ 0) (F : E3 → ℂ) :
    Tendsto (fun τ : ℝ => ∫ x, F x * crossPhase₁ c ρ p e w τ x) atTop (𝓝 0) :=
  tendsto_cgo_cross_term_of_opposite hρ hp he hw F

/-- The amplitude part of the second cross term vanishes in the limit (step 3, with the roles
of `(e, w)` and `(-e, -w)` exchanged). -/
lemma tendsto_crossPhase₂ (hρ : 0 < ρ) (hp : ‖p - c‖ = ρ) (he : ⟪p - c, e⟫ = 0)
    (hw : ⟪p - c, w⟫ ≠ 0) (F : E3 → ℂ) :
    Tendsto (fun τ : ℝ => ∫ x, F x * crossPhase₂ c ρ p e w τ x) atTop (𝓝 0) := by
  have he' : ⟪p - c, -e⟫ = 0 := by rw [inner_neg_right, he, neg_zero]
  have hw' : ⟪p - c, -w⟫ ≠ 0 := by rw [inner_neg_right]; exact neg_ne_zero.2 hw
  have h := tendsto_cgo_cross_term_of_opposite hρ hp he' hw' F
  simp only [neg_neg] at h
  refine h.congr fun τ => integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [crossPhase₂, sphExp, sphPhase, cgoPhase]
  ring

end Phases

/-! ## Section 5 — The CGO limit: the glued main term vanishes -/

section Limit

/-- **Main term of the odd product.** If `∫_Ω Q (u₁ + K♯u₁)(u₂ + K♯u₂) = 0` for all annulus weak
solutions `u_k` of `q_k`, then for every frame `e, w ⊥ ξ` with `e` tangent and `w` not tangent at
the pole, `∫_A Q̃ ‖x-p‖⁻² e^{i⟨Kx, ξ⟩} = 0` (`Q̃` the even Kelvin glue of `Q`). -/
theorem integral_oddGlue_kAmp_sq_planeWave {Ω : Set E3} (hΩ : MeasurableSet Ω) {c p : E3}
    {ρ : ℝ} (hρ : 0 < ρ) (hp : ‖p - c‖ = ρ) (hΩc : Ω ⊆ Metric.ball c ρ) (hcΩ : c ∉ Ω)
    {d : ℝ} (hd : 0 < d) (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - c‖)
    {r₁ r₂ M MQ : ℝ} (hr₁ : 0 < r₁) (hM : 0 ≤ M) (hMQ : 0 ≤ MQ)
    (hGA : Ω ∪ kelvin c ρ ⁻¹' Ω ⊆ sphAnnulus p r₁ r₂)
    {q₁ q₂ : E3 → ℂ} (hq₁ : AEStronglyMeasurable q₁ volume) (hq₂ : AEStronglyMeasurable q₂ volume)
    (hq₁_bd : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q₁ x‖ ≤ M)
    (hq₂_bd : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q₂ x‖ ≤ M)
    {Q : E3 → ℝ} (hQm : Measurable Q) (hQM : ∀ x ∈ Ω, |Q x| ≤ MQ)
    (horth : ∀ u₁ u₂, IsSphWeakSol p r₁ r₂ q₁ u₁ → IsSphWeakSol p r₁ r₂ q₂ u₂ →
      ∫ x in Ω, (Q x : ℂ) * (u₁ x + kOddC c ρ u₁ x) * (u₂ x + kOddC c ρ u₂ x) = 0)
    {ξ e w : E3} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (hew : ⟪e, w⟫ = 0) (hξe : ⟪ξ, e⟫ = 0)
    (hξw : ⟪ξ, w⟫ = 0) (het : ⟪p - c, e⟫ = 0) (hwn : ⟪p - c, w⟫ ≠ 0) :
    ∫ x in sphAnnulus p r₁ r₂, ((oddGlue Ω c ρ Q (qKel c ρ Q) x : ℝ) : ℂ) *
      ((kAmp p x ^ 2 : ℝ) : ℂ) * planeWave ξ (kelvin p 1 x) = 0 := by
  set A := sphAnnulus p r₁ r₂ with hA_def
  set μ : Measure E3 := volume.restrict A with hμ_def
  set μΩ : Measure E3 := volume.restrict Ω with hμΩ_def
  set K' := kelvin c ρ ⁻¹' Ω with hK'_def
  have hA : MeasurableSet A := measurableSet_sphAnnulus p r₁ r₂
  have hK' : MeasurableSet K' := measurableSet_kelvin_preimage hΩ c ρ
  have hΩA : Ω ⊆ A := Set.subset_union_left.trans hGA
  have hKA : K' ⊆ A := Set.subset_union_right.trans hGA
  have rΩ : ∀ {u : E3 → ℂ}, MemLp u 2 μ → MemLp u 2 μΩ :=
    fun hu => hu.mono_measure (Measure.restrict_mono hΩA le_rfl)
  have rK : ∀ {u : E3 → ℂ}, MemLp u 2 μ → MemLp u 2 (volume.restrict K') :=
    fun hu => hu.mono_measure (Measure.restrict_mono hKA le_rfl)
  have kΩ : ∀ {u : E3 → ℂ}, MemLp u 2 μ → MemLp (kOddC c ρ u) 2 μΩ :=
    fun hu => memLp_kOddC hΩ hcΩ hρ hΩc hd hdΩ (rK hu)
  have lΩ : ∀ {u : E3 → ℂ}, MemLp u 2 μ → l2n μΩ u ≤ l2n μ u := fun hu => l2n_mono_set hΩA hu
  have lK : ∀ {u : E3 → ℂ}, MemLp u 2 μ → l2n μΩ (kOddC c ρ u) ≤ l2n μ u := fun hu =>
    (l2n_kOddC_le hΩ hcΩ hρ hΩc (rK hu)).trans (l2n_mono_set hKA hu)
  have hpΩ : p ∉ Ω := fun h => by
    have := hΩc h; rw [Metric.mem_ball, dist_eq_norm, hp] at this; exact lt_irrefl _ this
  -- the glued multiplier
  set Qt : E3 → ℂ := fun x => ((oddGlue Ω c ρ Q (qKel c ρ Q) x : ℝ) : ℂ) with hQt
  set MQ' := max MQ 0 with hMQ'
  have hMQ'0 : 0 ≤ MQ' := le_max_right _ _
  have hQtm : Measurable Qt := Complex.measurable_ofReal.comp
    ((hQm.indicator hΩ).add ((measurable_qKel c ρ hQm).indicator hK'))
  have hQtb : ∀ x, ‖Qt x‖ ≤ MQ' := fun x => by
    rw [hQt, Complex.norm_real, Real.norm_eq_abs]; exact abs_oddGlue_qKel_le hρ hΩc hcΩ hQM x
  -- the cross multipliers `θ_k = phase · Q` on `Ω`
  have hθb : ∀ (φ : E3 → ℂ), (∀ x ∈ Ω, ‖φ x‖ = 1) →
      ∀ᵐ x ∂μΩ, ‖φ x * (Q x : ℂ)‖ ≤ MQ := fun φ hφ =>
    (ae_restrict_iff' hΩ).2 (Filter.Eventually.of_forall fun x hx => by
      rw [norm_mul, hφ x hx, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hQM x hx)
  have hφ₁ : ∀ τ, ∀ x ∈ Ω, ‖crossPhase₁ c ρ p e w τ x‖ = 1 := fun τ x hx =>
    norm_crossPhase₁ hρ hp het (ne_center_of_mem hcΩ hx) (fun h => hpΩ (h ▸ hx)) τ
  have hφ₂ : ∀ τ, ∀ x ∈ Ω, ‖crossPhase₂ c ρ p e w τ x‖ = 1 := fun τ x hx =>
    norm_crossPhase₂ hρ hp het (ne_center_of_mem hcΩ hx) (fun h => hpΩ (h ▸ hx)) τ
  -- directions for the second CGO
  have he' : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hw' : ‖-w‖ = 1 := by rw [norm_neg, hw]
  have hew' : ⟪-e, -w⟫ = 0 := by rw [inner_neg_left, inner_neg_right, neg_neg, hew]
  set C := sphCarlemanConst p r₁ r₂ with hC_def
  have hC : 0 ≤ C := sphCarlemanConst_nonneg p r₁ r₂
  set T : ℝ := 3 * Real.sqrt 3 * (‖p‖ + 1 / r₁) + 2 * Real.sqrt C * M + 1 with hT_def
  have hT1 : 1 ≤ T := by
    have : 0 ≤ 3 * Real.sqrt 3 * (‖p‖ + 1 / r₁) := by positivity
    have : 0 ≤ 2 * Real.sqrt C * M := by positivity
    linarith
  -- the τ-independent amplitudes
  set a₁ : E3 → ℂ := sphAmp p (planeWave ξ) with ha₁
  set a₂ : E3 → ℂ := sphAmp p (fun _ => 1) with ha₂
  have ha₁m : MemLp a₁ 2 μ := memLp_sphAmp hr₁ (contDiff_planeWave ξ).continuous
  have ha₂m : MemLp a₂ 2 μ := memLp_sphAmp hr₁ continuous_const
  set b₁ := kOddC c ρ a₁ with hb₁
  set b₂ := kOddC c ρ a₂ with hb₂
  set N₁ := Real.sqrt (∫ x in A, ‖sphCGOSource p q₁ (planeWave ξ) x‖ ^ 2)
  set N₂ := Real.sqrt (∫ x in A, ‖sphCGOSource p q₂ (fun _ => 1) x‖ ^ 2)
  set D₁ := 2 * Real.sqrt C * N₁ with hD₁
  set D₂ := 2 * Real.sqrt C * N₂ with hD₂
  have hD₁0 : 0 ≤ D₁ := by positivity
  have hD₂0 : 0 ≤ D₂ := by positivity
  set I : ℂ := ∫ x, Qt x * a₁ x * a₂ x ∂μ with hI_def
  set S₁ : ℝ → ℂ := fun τ =>
    ∫ x, (crossPhase₁ c ρ p e w τ x * (Q x : ℂ)) * a₁ x * b₂ x ∂μΩ with hS₁
  set S₂ : ℝ → ℂ := fun τ =>
    ∫ x, (crossPhase₂ c ρ p e w τ x * (Q x : ℂ)) * b₁ x * a₂ x ∂μΩ with hS₂
  set Kc : ℝ := MQ' * (l2n μ a₁ * D₂ + D₁ * l2n μ a₂ + D₁ * D₂) +
    MQ * (l2n μΩ a₁ * D₂ + D₁ * l2n μΩ b₂ + D₁ * D₂) +
    MQ * (l2n μΩ b₁ * D₂ + D₁ * l2n μΩ a₂ + D₁ * D₂) with hKc
  have hbound : ∀ τ : ℝ, T ≤ τ → ‖I‖ ≤ ‖S₁ τ‖ + ‖S₂ τ‖ + Kc / τ := by
    intro τ hτT
    have hτ0 : 0 < τ := lt_of_lt_of_le (by linarith) hτT
    have hτ1 : 1 ≤ τ := hT1.trans hτT
    have hτ : 3 * Real.sqrt 3 * (‖p‖ + 1 / r₁) ≤ τ := by
      have : 0 ≤ 2 * Real.sqrt C * M := by positivity
      linarith
    have hτq : 4 * C * M ^ 2 ≤ τ ^ 2 := by
      have h2 : 2 * Real.sqrt C * M ≤ τ := by
        have : 0 ≤ 3 * Real.sqrt 3 * (‖p‖ + 1 / r₁) := by positivity
        linarith
      have h3 : (2 * Real.sqrt C * M) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      calc 4 * C * M ^ 2 = (2 * Real.sqrt C * M) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hC]; ring
        _ ≤ τ ^ 2 := h3
    obtain ⟨ϱ₁, hϱ₁m, hϱ₁b, hϱ₁e⟩ := sph_cgo_exists he hw hew hr₁ hM hτ hτq hq₁ hq₁_bd
      (contDiff_planeWave ξ) (fun y => flatTransport_planeWave hξe hξw y)
    obtain ⟨ϱ₂, hϱ₂m, hϱ₂b, hϱ₂e⟩ := sph_cgo_exists he' hw' hew' hr₁ hM hτ hτq hq₂ hq₂_bd
      contDiff_const (fun y => flatTransport_const (-e) (-w) 1 y)
    have hu₁ := isSphWeakSol_cgo he hr₁ hτ0.le (contDiff_planeWave ξ).continuous hϱ₁m hϱ₁e
    have hu₂ := isSphWeakSol_cgo he' hr₁ hτ0.le continuous_const hϱ₂m hϱ₂e
    set u₁ : E3 → ℂ := fun x => sphExp p e w τ x * (sphAmp p (planeWave ξ) x + ϱ₁ x) with hu₁_def
    set u₂ : E3 → ℂ := fun x => sphExp p (-e) (-w) τ x * (sphAmp p (fun _ => 1) x + ϱ₂ x)
      with hu₂_def
    have h0 := horth u₁ u₂ hu₁ hu₂
    rw [integral_odd_mul_odd_split hΩ hρ hΩc hcΩ hd hdΩ hGA hQm hQM hu₁.1 hu₂.1] at h0
    -- remainder sizes
    have hε₁ : l2n μ ϱ₁ ≤ D₁ / τ := by
      have := sqrt_le_of_le_four_mul hτ0 hC (integral_nonneg fun _ => sq_nonneg _) hϱ₁b
      calc l2n μ ϱ₁ ≤ (2 * Real.sqrt C / τ) * N₁ := this
        _ = D₁ / τ := by rw [hD₁]; ring
    have hε₂ : l2n μ ϱ₂ ≤ D₂ / τ := by
      have := sqrt_le_of_le_four_mul hτ0 hC (integral_nonneg fun _ => sq_nonneg _) hϱ₂b
      calc l2n μ ϱ₂ ≤ (2 * Real.sqrt C / τ) * N₂ := this
        _ = D₂ / τ := by rw [hD₂]; ring
    -- main term
    have hM_eq : ∫ x in A, Qt x * u₁ x * u₂ x =
        ∫ x, Qt x * (a₁ x + ϱ₁ x) * (a₂ x + ϱ₂ x) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have h1 := sphExp_mul_neg p e w τ x
      simp only [hu₁_def, hu₂_def, ha₁, ha₂]
      linear_combination (Qt x * (sphAmp p (planeWave ξ) x + ϱ₁ x) *
        (sphAmp p (fun _ => 1) x + ϱ₂ x)) * h1
    have bM := norm_integral_bilinear_sub_le hMQ'0 hQtm.aestronglyMeasurable
      (Filter.Eventually.of_forall hQtb) ha₁m hϱ₁m ha₂m hϱ₂m
    -- first cross term
    have hX₁_eq : ∫ x in Ω, (Q x : ℂ) * u₁ x * kOddC c ρ u₂ x =
        ∫ x, (crossPhase₁ c ρ p e w τ x * (Q x : ℂ)) * (a₁ x + ϱ₁ x) *
          (b₂ x + kOddC c ρ ϱ₂ x) ∂μΩ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hu₁_def, hu₂_def, ha₁, hb₂, ha₂, kOddC, crossPhase₁]
      ring
    have bX₁ := norm_integral_bilinear_sub_le hMQ
      ((measurable_crossPhase₁ c ρ p e w τ).mul
        (Complex.measurable_ofReal.comp hQm)).aestronglyMeasurable
      (hθb _ (hφ₁ τ)) (rΩ ha₁m) (rΩ hϱ₁m) (kΩ ha₂m) (kΩ hϱ₂m)
    -- second cross term
    have hX₂_eq : ∫ x in Ω, (Q x : ℂ) * kOddC c ρ u₁ x * u₂ x =
        ∫ x, (crossPhase₂ c ρ p e w τ x * (Q x : ℂ)) * (b₁ x + kOddC c ρ ϱ₁ x) *
          (a₂ x + ϱ₂ x) ∂μΩ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hu₁_def, hu₂_def, ha₁, hb₁, ha₂, kOddC, crossPhase₂]
      ring
    have bX₂ := norm_integral_bilinear_sub_le hMQ
      ((measurable_crossPhase₂ c ρ p e w τ).mul
        (Complex.measurable_ofReal.comp hQm)).aestronglyMeasurable
      (hθb _ (hφ₂ τ)) (kΩ ha₁m) (kΩ hϱ₁m) (rΩ ha₂m) (rΩ hϱ₂m)
    rw [hM_eq, hX₁_eq, hX₂_eq] at h0
    -- the three `O(1/τ)` estimates
    have t1 := tri_bound hMQ'0 (l2n_nonneg μ a₁) (l2n_nonneg μ a₂) (l2n_nonneg μ ϱ₂) hD₁0 hD₂0
      hτ1 hε₁ hε₂
    have t2 := tri_bound hMQ (l2n_nonneg μΩ a₁) (l2n_nonneg μΩ b₂)
      (l2n_nonneg μΩ (kOddC c ρ ϱ₂)) hD₁0 hD₂0
      hτ1 ((lΩ hϱ₁m).trans hε₁) ((lK hϱ₂m).trans hε₂)
    have t3 := tri_bound hMQ (l2n_nonneg μΩ b₁) (l2n_nonneg μΩ a₂) (l2n_nonneg μΩ ϱ₂)
      hD₁0 hD₂0 hτ1 ((lK hϱ₁m).trans hε₁) ((lΩ hϱ₂m).trans hε₂)
    -- the monotonicity in the non-remainder factors is absorbed by `tri_bound`'s statement
    have hsum : I = -(S₁ τ + S₂ τ) -
        ((∫ x, Qt x * (a₁ x + ϱ₁ x) * (a₂ x + ϱ₂ x) ∂μ - I) +
          (∫ x, (crossPhase₁ c ρ p e w τ x * (Q x : ℂ)) * (a₁ x + ϱ₁ x) *
            (b₂ x + kOddC c ρ ϱ₂ x) ∂μΩ - S₁ τ) +
          (∫ x, (crossPhase₂ c ρ p e w τ x * (Q x : ℂ)) * (b₁ x + kOddC c ρ ϱ₁ x) *
            (a₂ x + ϱ₂ x) ∂μΩ - S₂ τ)) := by
      linear_combination h0
    rw [hsum]
    have hn := norm_sub_le (-(S₁ τ + S₂ τ)) ((∫ x, Qt x * (a₁ x + ϱ₁ x) * (a₂ x + ϱ₂ x) ∂μ - I) +
          (∫ x, (crossPhase₁ c ρ p e w τ x * (Q x : ℂ)) * (a₁ x + ϱ₁ x) *
            (b₂ x + kOddC c ρ ϱ₂ x) ∂μΩ - S₁ τ) +
          (∫ x, (crossPhase₂ c ρ p e w τ x * (Q x : ℂ)) * (b₁ x + kOddC c ρ ϱ₁ x) *
            (a₂ x + ϱ₂ x) ∂μΩ - S₂ τ))
    have hn2 := norm_add₃_le (a := ∫ x, Qt x * (a₁ x + ϱ₁ x) * (a₂ x + ϱ₂ x) ∂μ - I)
      (b := ∫ x, (crossPhase₁ c ρ p e w τ x * (Q x : ℂ)) * (a₁ x + ϱ₁ x) *
            (b₂ x + kOddC c ρ ϱ₂ x) ∂μΩ - S₁ τ)
      (c := ∫ x, (crossPhase₂ c ρ p e w τ x * (Q x : ℂ)) * (b₁ x + kOddC c ρ ϱ₁ x) *
            (a₂ x + ϱ₂ x) ∂μΩ - S₂ τ)
    have hn3 : ‖-(S₁ τ + S₂ τ)‖ ≤ ‖S₁ τ‖ + ‖S₂ τ‖ := by
      rw [norm_neg]; exact norm_add_le _ _
    have hKc_eq : Kc / τ = MQ' * (l2n μ a₁ * D₂ + D₁ * l2n μ a₂ + D₁ * D₂) / τ +
        MQ * (l2n μΩ a₁ * D₂ + D₁ * l2n μΩ b₂ + D₁ * D₂) / τ +
        MQ * (l2n μΩ b₁ * D₂ + D₁ * l2n μΩ a₂ + D₁ * D₂) / τ := by
      rw [hKc]; ring
    -- `tri_bound` was stated with the remainder norms in the right slots
    have bM' : ‖∫ x, Qt x * (a₁ x + ϱ₁ x) * (a₂ x + ϱ₂ x) ∂μ - I‖ ≤
        MQ' * (l2n μ a₁ * D₂ + D₁ * l2n μ a₂ + D₁ * D₂) / τ := by
      refine bM.trans (le_trans ?_ t1)
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hMQ'0
      ring
    have bX₁' : ‖∫ x, (crossPhase₁ c ρ p e w τ x * (Q x : ℂ)) * (a₁ x + ϱ₁ x) *
            (b₂ x + kOddC c ρ ϱ₂ x) ∂μΩ - S₁ τ‖ ≤
        MQ * (l2n μΩ a₁ * D₂ + D₁ * l2n μΩ b₂ + D₁ * D₂) / τ := by
      refine bX₁.trans (le_trans ?_ t2)
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hMQ
      ring
    have bX₂' : ‖∫ x, (crossPhase₂ c ρ p e w τ x * (Q x : ℂ)) * (b₁ x + kOddC c ρ ϱ₁ x) *
            (a₂ x + ϱ₂ x) ∂μΩ - S₂ τ‖ ≤
        MQ * (l2n μΩ b₁ * D₂ + D₁ * l2n μΩ a₂ + D₁ * D₂) / τ := by
      refine bX₂.trans (le_trans ?_ t3)
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hMQ
      ring
    rw [hKc_eq]
    linarith
  -- pass to the limit
  have hlim : Tendsto (fun τ => ‖S₁ τ‖ + ‖S₂ τ‖ + Kc / τ) atTop (𝓝 0) := by
    have h1 : Tendsto S₁ atTop (𝓝 0) := by
      have h := tendsto_crossPhase₁ (c := c) (ρ := ρ) (p := p) (e := e) (w := w) hρ hp het hwn
        (Ω.indicator fun x => (Q x : ℂ) * a₁ x * b₂ x)
      refine h.congr fun τ => ?_
      change _ = ∫ x in Ω, (crossPhase₁ c ρ p e w τ x * (Q x : ℂ)) * a₁ x * b₂ x
      rw [← integral_indicator hΩ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Ω
      · simp only [Set.indicator_of_mem hx]; ring
      · simp only [Set.indicator_of_notMem hx, zero_mul]
    have h2 : Tendsto S₂ atTop (𝓝 0) := by
      have h := tendsto_crossPhase₂ (c := c) (ρ := ρ) (p := p) (e := e) (w := w) hρ hp het hwn
        (Ω.indicator fun x => (Q x : ℂ) * b₁ x * a₂ x)
      refine h.congr fun τ => ?_
      change _ = ∫ x in Ω, (crossPhase₂ c ρ p e w τ x * (Q x : ℂ)) * b₁ x * a₂ x
      rw [← integral_indicator hΩ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Ω
      · simp only [Set.indicator_of_mem hx]; ring
      · simp only [Set.indicator_of_notMem hx, zero_mul]
    have h3 : Tendsto (fun τ : ℝ => Kc / τ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((h1.norm.add h2.norm).add h3)
  have hI0 : ‖I‖ ≤ 0 := ge_of_tendsto hlim ((eventually_ge_atTop T).mono hbound)
  have hI : I = 0 := norm_le_zero_iff.1 hI0
  rw [← hI, hI_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hQt, ha₁, ha₂, sphAmp]
  push_cast; ring

end Limit

/-! ## Section 6 — Directions: a tangent frame for almost every `ξ` -/

section Frame

/-- If `n ⊥ e₀, w₀` and `ξ ⊥ e₀, w₀` with `e₀, w₀` orthonormal and `ξ ≠ 0`, then `n` is a
multiple of `ξ` (dimension count in `ℝ³`). -/
lemma eq_smul_of_perp_frame {n ξ e₀ w₀ : E3} (he₀ : ‖e₀‖ = 1) (hw₀ : ‖w₀‖ = 1)
    (hew : ⟪e₀, w₀⟫ = 0) (hξe : ⟪ξ, e₀⟫ = 0) (hξw : ⟪ξ, w₀⟫ = 0) (hξ : ξ ≠ 0)
    (hne : ⟪n, e₀⟫ = 0) (hnw : ⟪n, w₀⟫ = 0) :
    ‖ξ‖ ^ 2 • n - ⟪n, ξ⟫ • ξ = 0 := by
  set v := ‖ξ‖ ^ 2 • n - ⟪n, ξ⟫ • ξ with hv
  have he0 : e₀ ≠ 0 := fun h => by rw [h, norm_zero] at he₀; exact zero_ne_one he₀
  have hw0 : w₀ ≠ 0 := fun h => by rw [h, norm_zero] at hw₀; exact zero_ne_one hw₀
  set fam : Fin 3 → E3 := ![e₀, w₀, ξ] with hfam
  have hli : LinearIndependent ℝ fam := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) (fun i j hij => ?_)
    · fin_cases i <;> simp [hfam, he0, hw0, hξ]
    · fin_cases i <;> fin_cases j <;>
        simp_all [real_inner_comm]
  have hspan : Submodule.span ℝ (Set.range fam) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have hperp : ∀ i, ⟪v, fam i⟫ = 0 := by
    intro i
    fin_cases i
    · simp [hfam, hv, inner_sub_left, inner_smul_left, hne, hξe]
    · simp [hfam, hv, inner_sub_left, inner_smul_left, hnw, hξw]
    · change ⟪v, ξ⟫ = 0
      simp only [hv, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
      rw [real_inner_comm ξ n]; ring
  have hle : Submodule.span ℝ (Set.range fam) ≤ (ℝ ∙ v)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hperp i
  have hvv : v ∈ (ℝ ∙ v)ᗮ := by
    rw [hspan] at hle; exact hle Submodule.mem_top
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq] at hvv
  exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hvv)

/-- **Tangent frame.** Fix `n ≠ 0` and `m ⊥ n`. For every `ξ` with `⟨ξ, m⟩ ≠ 0` there are
orthonormal `e, w ⊥ ξ` with `e ⊥ n` and `⟨n, w⟩ ≠ 0`. -/
theorem exists_tangent_frame {n m ξ : E3} (hn : n ≠ 0) (hm : ⟪n, m⟫ = 0) (hξm : ⟪ξ, m⟫ ≠ 0) :
    ∃ e w : E3, ‖e‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪e, w⟫ = 0 ∧ ⟪ξ, e⟫ = 0 ∧ ⟪ξ, w⟫ = 0 ∧
      ⟪n, e⟫ = 0 ∧ ⟪n, w⟫ ≠ 0 := by
  have hξ : ξ ≠ 0 := fun h => by rw [h, inner_zero_left] at hξm; exact hξm rfl
  obtain ⟨e₀, w₀, he₀, hw₀, hew, hξe, hξw⟩ := exists_orthonormal_perp ξ
  set a := ⟪n, e₀⟫ with ha
  set b := ⟪n, w₀⟫ with hb
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra hcon
    have h0 : a ^ 2 + b ^ 2 = 0 := le_antisymm (not_lt.1 hcon) (by positivity)
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hv := eq_smul_of_perp_frame he₀ hw₀ hew hξe hξw hξ ha0 hb0
    have hvm := congrArg (fun z => ⟪z, m⟫) hv
    simp only [inner_sub_left, inner_smul_left, hm, conj_trivial, mul_zero, zero_sub,
      inner_zero_left, neg_eq_zero, mul_eq_zero] at hvm
    rcases hvm with h | h
    · rw [h, zero_smul, sub_zero, smul_eq_zero] at hv
      rcases hv with h' | h'
      · exact hξ (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h'))
      · exact hn h'
    · exact hξm h
  set s := Real.sqrt (a ^ 2 + b ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hab
  have hs2 : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab.le
  have hee : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀]; norm_num
  have hww : ⟪w₀, w₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw₀]; norm_num
  have hwe : ⟪w₀, e₀⟫ = 0 := by rw [real_inner_comm]; exact hew
  set e := s⁻¹ • (b • e₀ - a • w₀) with he_def
  set w := s⁻¹ • (a • e₀ + b • w₀) with hw_def
  have hnorm : ∀ z : E3, ⟪z, z⟫ = 1 → ‖z‖ = 1 := fun z hz => by
    rw [norm_eq_sqrt_real_inner, hz, Real.sqrt_one]
  refine ⟨e, w, hnorm e ?_, hnorm w ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [he_def, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      hee, hww, hew, hwe, conj_trivial]
    field_simp; nlinarith [hs2]
  · simp only [hw_def, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      hee, hww, hew, hwe, conj_trivial]
    field_simp; nlinarith [hs2]
  · simp only [he_def, hw_def, inner_smul_left, inner_smul_right, inner_sub_left,
      inner_add_right, hee, hww, hew, hwe, conj_trivial]
    ring
  · simp only [he_def, inner_smul_right, inner_sub_right, hξe, hξw]; ring
  · simp only [hw_def, inner_smul_right, inner_add_right, hξe, hξw]; ring
  · simp only [he_def, inner_smul_right, inner_sub_right, ← ha, ← hb]; ring
  · simp only [hw_def, inner_smul_right, inner_add_right, ← ha, ← hb]
    rw [show s⁻¹ * (a * a + b * b) = s by field_simp; nlinarith [hs2]]
    exact hs0.ne'

end Frame

/-! ## Section 7 — All frequencies, then Fourier -/

section Uniqueness

/-- **All frequencies.** Under the hypotheses of `integral_oddGlue_kAmp_sq_planeWave`, the
weighted Kelvin–Fourier integral of the glued `Q̃` vanishes for **every** `ξ`. -/
theorem integral_oddGlue_kAmp_sq_planeWave_all {Ω : Set E3} (hΩ : MeasurableSet Ω) {c p : E3}
    {ρ : ℝ} (hρ : 0 < ρ) (hp : ‖p - c‖ = ρ) (hΩc : Ω ⊆ Metric.ball c ρ) (hcΩ : c ∉ Ω)
    {d : ℝ} (hd : 0 < d) (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - c‖)
    {r₁ r₂ M MQ : ℝ} (hr₁ : 0 < r₁) (hM : 0 ≤ M) (hMQ : 0 ≤ MQ)
    (hGA : Ω ∪ kelvin c ρ ⁻¹' Ω ⊆ sphAnnulus p r₁ r₂)
    {q₁ q₂ : E3 → ℂ} (hq₁ : AEStronglyMeasurable q₁ volume) (hq₂ : AEStronglyMeasurable q₂ volume)
    (hq₁_bd : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q₁ x‖ ≤ M)
    (hq₂_bd : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q₂ x‖ ≤ M)
    {Q : E3 → ℝ} (hQm : Measurable Q) (hQM : ∀ x ∈ Ω, |Q x| ≤ MQ)
    (horth : ∀ u₁ u₂, IsSphWeakSol p r₁ r₂ q₁ u₁ → IsSphWeakSol p r₁ r₂ q₂ u₂ →
      ∫ x in Ω, (Q x : ℂ) * (u₁ x + kOddC c ρ u₁ x) * (u₂ x + kOddC c ρ u₂ x) = 0)
    (ξ : E3) :
    ∫ x in sphAnnulus p r₁ r₂, ((oddGlue Ω c ρ Q (qKel c ρ Q) x : ℝ) : ℂ) *
      ((kAmp p x ^ 2 : ℝ) : ℂ) * planeWave ξ (kelvin p 1 x) = 0 := by
  set n := p - c with hn_def
  have hn : n ≠ 0 := fun h => by
    rw [h, norm_zero] at hp; linarith
  obtain ⟨m, -, hm1, -, -, hm, -⟩ := exists_orthonormal_perp n
  set A := sphAnnulus p r₁ r₂
  have hA : MeasurableSet A := measurableSet_sphAnnulus p r₁ r₂
  set g : E3 → ℂ := fun x => ((oddGlue Ω c ρ Q (qKel c ρ Q) x : ℝ) : ℂ) * ((kAmp p x ^ 2 : ℝ) : ℂ)
    with hg
  set J : E3 → ℂ := fun ζ => ∫ x in A, g x * planeWave ζ (kelvin p 1 x) with hJ
  have hgood : ∀ ζ : E3, ⟪ζ, m⟫ ≠ 0 → J ζ = 0 := fun ζ hζ => by
    obtain ⟨e, w, he, hw, hew, hζe, hζw, het, hwn⟩ := exists_tangent_frame hn hm hζ
    exact integral_oddGlue_kAmp_sq_planeWave hΩ hρ hp hΩc hcΩ hd hdΩ hr₁ hM hMQ hGA hq₁ hq₂
      hq₁_bd hq₂_bd hQm hQM horth he hw hew hζe hζw het hwn
  -- continuity of `J`
  have hK' : MeasurableSet (kelvin c ρ ⁻¹' Ω) := measurableSet_kelvin_preimage hΩ c ρ
  have hgm : Measurable g := (Complex.measurable_ofReal.comp
    ((hQm.indicator hΩ).add ((measurable_qKel c ρ hQm).indicator hK'))).mul
    (Complex.measurable_ofReal.comp
      ((MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.measurable_kAmp p).pow_const 2))
  have hgb : ∀ x ∈ A, ‖g x‖ ≤ max MQ 0 * (1 / r₁) ^ 2 := fun x hx => by
    rw [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
    have hk0 : 0 ≤ kAmp p x := inv_nonneg.2 (norm_nonneg _)
    rw [abs_of_nonneg (pow_nonneg hk0 2)]
    exact mul_le_mul (abs_oddGlue_qKel_le hρ hΩc hcΩ hQM x)
      (pow_le_pow_left₀ hk0 (kAmp_le hr₁ hx.1) 2) (by positivity) (le_max_right _ _)
  have hAfin : volume A < ⊤ := by
    have hr₂ : A ⊆ Metric.closedBall p r₂ := fun x hx => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.2
    exact (measure_mono hr₂).trans_lt measure_closedBall_lt_top
  have hgi : Integrable (fun x => ‖g x‖) (volume.restrict A) := by
    have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hAfin.ne
    refine Integrable.of_bound hgm.norm.aestronglyMeasurable (max MQ 0 * (1 / r₁) ^ 2) ?_
    filter_upwards [ae_restrict_mem hA] with x hx
    rw [norm_norm]; exact hgb x hx
  have hJc : Continuous J := by
    refine continuous_of_dominated (bound := fun x => ‖g x‖) (fun ζ => ?_) (fun ζ => ?_) hgi ?_
    · exact (hgm.mul ((contDiff_planeWave ζ).continuous.measurable.comp
        (MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.measurable_kelvin p 1))
        ).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [norm_mul, norm_planeWave, mul_one]
    · exact Filter.Eventually.of_forall fun x =>
        continuous_const.mul (by unfold planeWave; fun_prop)
  -- density
  by_cases hξ : ⟪ξ, m⟫ ≠ 0
  · exact hgood ξ hξ
  · simp only [ne_eq, not_not] at hξ
    have hmm : ⟪m, m⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq, hm1]; norm_num
    set ζ : ℕ → E3 := fun k => ξ + (1 / ((k : ℝ) + 1)) • m with hζ
    have hζt : Tendsto ζ atTop (𝓝 ξ) := by
      have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const m).const_add ξ
      simpa [hζ] using h
    have hζg : ∀ k, J (ζ k) = 0 := fun k => hgood _ (by
      rw [hζ]; dsimp only
      rw [inner_add_left, hξ, zero_add, real_inner_smul_left]
      exact mul_ne_zero (by positivity) hmm)
    have hclosed : IsClosed {ζ : E3 | J ζ = 0} := isClosed_eq hJc continuous_const
    exact hclosed.mem_of_tendsto hζt (Filter.Eventually.of_forall hζg)

/-- **AH80 rung 7c (R4): partial-data Calderón uniqueness with a spherical inaccessible part.**
See the module docstring for the assumptions in words. -/
theorem spherical_isakov_partial_data_uniqueness {Ω : Set E3} {hΩ : MeasurableSet Ω}
    (hb : Bornology.IsBounded Ω) {c p : E3} {ρ : ℝ} (hρ : 0 < ρ)
    (hΩc : Ω ⊆ Metric.ball c ρ) (hcΩ : c ∉ closure Ω)
    (hpS : p ∈ Metric.sphere c ρ) (hpΩ : p ∉ closure Ω)
    {q₁ q₂ : E3 → ℝ} {M : ℝ} (hq₁m : Measurable q₁) (hq₂m : Measurable q₂)
    (hq₁M : ∀ x ∈ Ω, |q₁ x| ≤ M) (hq₂M : ∀ x ∈ Ω, |q₂ x| ≤ M)
    {q₁L q₂L : Lp ℝ ∞ (μDom Ω)} (hq₁L : q₁L =ᵐ[μDom Ω] q₁) (hq₂L : q₂L =ᵐ[μDom Ω] q₂)
    {hB₁ : SchrodWellPosedDom hΩ q₁L} {hB₂ : SchrodWellPosedDom hΩ q₂L}
    (hEq : HasEqualWeakH1DtNDomOn hB₁ hB₂ (H10DomOff hb (Metric.sphere c ρ))) :
    q₁ =ᵐ[μDom Ω] q₂ := by
  rcases Ω.eq_empty_or_nonempty with hempty | hne
  · filter_upwards [ae_restrict_mem hΩ] with x hx
    exact absurd (hempty ▸ hx) (Set.notMem_empty x)
  have hp : ‖p - c‖ = ρ := by rw [← dist_eq_norm]; exact hpS
  have hcΩ' : c ∉ Ω := fun h => hcΩ (subset_closure h)
  obtain ⟨d, r₁, r₂, δ, hd, hdΩ, hr₁, hδ, hGA⟩ :=
    exists_annulus_of_pole hρ hΩc hcΩ hp hpΩ hne
  have hGA' := subset_sphAnnulus_of_cthickening hGA
  obtain ⟨x₀, hx₀⟩ := hne
  have hM : 0 ≤ M := (abs_nonneg _).trans (hq₁M x₀ hx₀)
  set q₁t : E3 → ℂ := fun x => ((oddGlue Ω c ρ q₁ (qKel c ρ q₁) x : ℝ) : ℂ)
  set q₂t : E3 → ℂ := fun x => ((oddGlue Ω c ρ q₂ (qKel c ρ q₂) x : ℝ) : ℂ)
  have hK' : MeasurableSet (kelvin c ρ ⁻¹' Ω) := measurableSet_kelvin_preimage hΩ c ρ
  have hq₁t : AEStronglyMeasurable q₁t volume := (Complex.measurable_ofReal.comp
    ((hq₁m.indicator hΩ).add ((measurable_qKel c ρ hq₁m).indicator hK'))).aestronglyMeasurable
  have hq₂t : AEStronglyMeasurable q₂t volume := (Complex.measurable_ofReal.comp
    ((hq₂m.indicator hΩ).add ((measurable_qKel c ρ hq₂m).indicator hK'))).aestronglyMeasurable
  have hq₁tb : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q₁t x‖ ≤ max M 0 := fun x _ _ => by
    simp only [q₁t, Complex.norm_real, Real.norm_eq_abs]
    exact abs_oddGlue_qKel_le hρ hΩc hcΩ' hq₁M x
  have hq₂tb : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q₂t x‖ ≤ max M 0 := fun x _ _ => by
    simp only [q₂t, Complex.norm_real, Real.norm_eq_abs]
    exact abs_oddGlue_qKel_le hρ hΩc hcΩ' hq₂M x
  set Q : E3 → ℝ := fun x => q₁ x - q₂ x with hQ
  have hQm : Measurable Q := hq₁m.sub hq₂m
  have hQM : ∀ x ∈ Ω, |Q x| ≤ 2 * M := fun x hx =>
    (abs_sub _ _).trans (by linarith [hq₁M x hx, hq₂M x hx])
  have horth : ∀ u₁ u₂, IsSphWeakSol p r₁ r₂ q₁t u₁ → IsSphWeakSol p r₁ r₂ q₂t u₂ →
      ∫ x in Ω, (Q x : ℂ) * (u₁ x + kOddC c ρ u₁ x) * (u₂ x + kOddC c ρ u₂ x) = 0 :=
    fun u₁ u₂ hu₁ hu₂ => integral_sub_mul_odd_mul_odd_eq_zero hb hρ hΩc hcΩ' hd hdΩ hδ hGA hq₁m
      hq₂m hq₁M hq₂M hq₁L hq₂L hEq hu₁ hu₂
  have hall := integral_oddGlue_kAmp_sq_planeWave_all hΩ hρ hp hΩc hcΩ' hd hdΩ hr₁
    (le_max_right M 0) (by positivity : (0 : ℝ) ≤ 2 * M) hGA' hq₁t hq₂t hq₁tb hq₂tb hQm hQM horth
  have hQtm : AEStronglyMeasurable (fun x => ((oddGlue Ω c ρ Q (qKel c ρ Q) x : ℝ) : ℂ))
      (volume.restrict (sphAnnulus p r₁ r₂)) :=
    (Complex.measurable_ofReal.comp ((hQm.indicator hΩ).add
      ((measurable_qKel c ρ hQm).indicator hK'))).aestronglyMeasurable
  have hz := ae_eq_zero_of_kelvin_fourier hr₁ hQtm (MQ := max (2 * M) 0)
    (fun x _ => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_oddGlue_qKel_le hρ hΩc hcΩ' hQM x) hall
  have hzΩ := ae_restrict_of_ae_restrict_of_subset (Set.subset_union_left.trans hGA') hz
  have hdisj := disjoint_kelvin_preimage hρ hΩc hcΩ'
  filter_upwards [hzΩ, ae_restrict_mem hΩ] with x hx hxΩ
  rw [oddGlue_of_mem hdisj _ _ hxΩ, Complex.ofReal_eq_zero, hQ] at hx
  exact sub_eq_zero.1 hx

end Uniqueness

end MathlibExt.Analysis.Scattering.SphericalIsakovUniqueness3D
