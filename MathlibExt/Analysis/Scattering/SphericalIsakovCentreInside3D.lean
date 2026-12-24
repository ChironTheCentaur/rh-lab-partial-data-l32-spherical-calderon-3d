/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalKelvinDataTransport3D
public import MathlibExt.Analysis.Scattering.SphericalIsakovUniqueness3D

/-!
# AH80 rung 7c, R5: one-sphere partial-data Calderón uniqueness, centre allowed inside (ℝ³)

`spherical_isakov_partial_data_uniqueness_full` is `spherical_isakov_partial_data_uniqueness`
(rung 7c R4) without the hypothesis `c ∉ closure Ω`: the centre of the sphere may lie in `Ω`.

## Route

Pick `t > 1`, put `a = c + t (p - c)` (on the ray from `c` through the pole `p`, outside the
ball) and `R² = (t² - 1) ρ²`, so the inversion sphere `∂B(a, R)` is orthogonal to
`S = ∂B(c, ρ)`. Then (`norm_kelvin_sub_centre_sq`)
`‖I x - c‖² - ρ² = (R² / ‖x - a‖²) (‖x - c‖² - ρ²)`, so `I⁻¹ S = S` and `I⁻¹Ω ⊆ B(c, ρ)`.
`I c = c + (p - c)/t → p` as `t ↓ 1`, so for `t` close to `1`, `I c ∉ closure Ω`, that is
`c ∉ closure (I⁻¹Ω)`; the new pole `I p ∈ S` is outside `closure (I⁻¹Ω)` because `I (I p) = p`.
The data transport of piece T3a carries the well-posedness and the partial DtN data from
`(Ω, q)` to `(I⁻¹Ω, q̃ = (R/‖· - a‖)⁴ q ∘ I)`; rung 7c R4 on `I⁻¹Ω` gives `q̃₁ = q̃₂`, hence
`q₁ = q₂` a.e. on `Ω`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalIsakovCentreInside3D

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D
open MathlibExt.Analysis.Scattering.SphericalKelvinDataTransport3D
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
  (kelvin kelvin_kelvin kelvin_ne contDiffAt_kelvin)
open MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D (qKel kelvin_center)
open MathlibExt.Analysis.Scattering.SphericalKelvinOddPairing3D (measurable_qKel)
open MathlibExt.Analysis.Scattering.SphericalIsakovPartialData3D (HasEqualWeakH1DtNDomOn)
open MathlibExt.Analysis.Scattering.SphericalIsakovUniqueness3D
  (spherical_isakov_partial_data_uniqueness)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1 — Geometry of an inversion orthogonal to the sphere -/

section Geometry

variable {a c : E3} {R ρ : ℝ}

/-- **Orthogonal inversion identity.** If `R² = ‖a - c‖² - ρ²`, then for `x ≠ a`
`‖I x - c‖² - ρ² = (R² / ‖x - a‖²) (‖x - c‖² - ρ²)`. -/
theorem norm_kelvin_sub_centre_sq (hR2 : R ^ 2 = ‖a - c‖ ^ 2 - ρ ^ 2) {x : E3} (hx : x ≠ a) :
    ‖kelvin a R x - c‖ ^ 2 - ρ ^ 2 = R ^ 2 / ‖x - a‖ ^ 2 * (‖x - c‖ ^ 2 - ρ ^ 2) := by
  have hn : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  set l := R ^ 2 / ‖x - a‖ ^ 2 with hl
  have hlx : l * ‖x - a‖ ^ 2 = R ^ 2 := by rw [hl]; field_simp
  have e1 : kelvin a R x - c = (a - c) + l • (x - a) := by simp only [kelvin, hl]; abel
  have e2 : x - c = (x - a) + (a - c) := by abel
  have hl0 : 0 ≤ l := by positivity
  rw [e1, e2, norm_add_sq_real, norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs,
    abs_of_nonneg hl0, real_inner_comm (a - c) (x - a)]
  linear_combination (l - 1) * hR2 + (l - 1) * hlx

/-- **`I⁻¹ S = S`** for the sphere `S = ∂B(c, ρ)` orthogonal to the inversion sphere. -/
theorem kelvin_preimage_sphere (hR : R ≠ 0) (hρ : 0 < ρ) (hR2 : R ^ 2 = ‖a - c‖ ^ 2 - ρ ^ 2)
    (ha : ‖a - c‖ ≠ ρ) : kelvin a R ⁻¹' Metric.sphere c ρ = Metric.sphere c ρ := by
  ext x
  simp only [Set.mem_preimage, mem_sphere_iff_norm]
  by_cases hxa : x = a
  · subst hxa; rw [kelvin_center]
  · have key := norm_kelvin_sub_centre_sq hR2 hxa
    have hn : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hxa)
    have hpos : 0 < R ^ 2 / ‖x - a‖ ^ 2 := by positivity
    constructor
    · intro h1
      rw [h1, sub_self] at key
      have h2 : ‖x - c‖ ^ 2 - ρ ^ 2 = 0 := (mul_eq_zero.1 key.symm).resolve_left hpos.ne'
      exact (sq_eq_sq₀ (norm_nonneg _) hρ.le).1 (by linarith)
    · intro h1
      rw [h1, sub_self, mul_zero] at key
      exact (sq_eq_sq₀ (norm_nonneg _) hρ.le).1 (by linarith)

/-- The inversion preimage of a subset of the open ball stays in the open ball. -/
theorem kelvin_preimage_subset_ball (hR : R ≠ 0) (hR2 : R ^ 2 = ‖a - c‖ ^ 2 - ρ ^ 2)
    {Ω : Set E3} (hΩc : Ω ⊆ Metric.ball c ρ) (haΩ : a ∉ Ω) :
    kelvin a R ⁻¹' Ω ⊆ Metric.ball c ρ := by
  intro y hy
  have hya : y ≠ a := fun e => haΩ (by rw [e] at hy; simpa [kelvin_center] using hy)
  have h1 := hΩc hy
  rw [mem_ball_iff_norm] at h1 ⊢
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt h1
  have key := norm_kelvin_sub_centre_sq hR2 hya
  have hn : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hya)
  have hpos : 0 < R ^ 2 / ‖y - a‖ ^ 2 := by positivity
  have hlt : ‖kelvin a R y - c‖ ^ 2 - ρ ^ 2 < 0 := by
    nlinarith [norm_nonneg (kelvin a R y - c)]
  rw [key] at hlt
  have h3 : ‖y - c‖ ^ 2 - ρ ^ 2 < 0 := by
    by_contra hc
    nlinarith [mul_nonneg hpos.le (not_lt.1 hc)]
  nlinarith [norm_nonneg (y - c)]

/-- If `I x ∉ closure Ω` (and `x ≠ a`), then `x ∉ closure (I⁻¹ Ω)`. -/
theorem notMem_closure_preimage {Ω : Set E3} {x : E3} (hx : x ≠ a)
    (hIx : kelvin a R x ∉ closure Ω) : x ∉ closure (kelvin a R ⁻¹' Ω) := by
  have hc : ContinuousAt (kelvin a R) x := (contDiffAt_kelvin (n := 0) R hx).continuousAt
  have hU : kelvin a R ⁻¹' (closure Ω)ᶜ ∈ 𝓝 x :=
    hc.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hIx)
  intro hmem
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hmem _ hU
  exact hy1 (subset_closure hy2)

/-- `I c = c + (p - c)/t` for `a = c + t (p - c)`, `R² = (t² - 1) ρ²`, `‖p - c‖ = ρ`. -/
theorem kelvin_centre_eq (hρ : 0 < ρ) {p : E3} {t : ℝ} (ht : 0 < t) (hp : ‖p - c‖ = ρ)
    (ha : a = c + t • (p - c)) (hR2 : R ^ 2 = (t ^ 2 - 1) * ρ ^ 2) :
    kelvin a R c = c + (1 / t) • (p - c) := by
  subst ha
  have e1 : c - (c + t • (p - c)) = (-t) • (p - c) := by rw [neg_smul]; abel
  have hn : ‖c - (c + t • (p - c))‖ = t * ρ := by
    rw [e1, norm_smul, hp, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
  simp only [kelvin]
  rw [hn, e1, smul_smul, add_assoc, ← add_smul]
  congr 1
  congr 1
  rw [hR2]
  field_simp
  ring

/-- For `t > 1` close to `1`, the point `c + (p - c)/t` avoids `closure Ω`. -/
theorem exists_t_centre {Ω : Set E3} (hρ : 0 < ρ) {p : E3} (hp : ‖p - c‖ = ρ)
    (hpΩ : p ∉ closure Ω) : ∃ t : ℝ, 1 < t ∧ c + (1 / t) • (p - c) ∉ closure Ω := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 (isClosed_closure.isOpen_compl.mem_nhds hpΩ)
  have hε2 : 0 < ε / (2 * ρ) := div_pos hε (by positivity)
  refine ⟨1 + ε / (2 * ρ), by linarith, fun hm => hsub ?_ hm⟩
  set t := 1 + ε / (2 * ρ) with ht
  have ht1 : 1 < t := by linarith
  rw [Metric.mem_ball, dist_eq_norm]
  have e : c + (1 / t) • (p - c) - p = (1 / t - 1) • (p - c) := by
    rw [sub_smul, one_smul]; abel
  have h1t : 1 / t ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h2t : 2 - t ≤ 1 / t := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (t - 1)]
  rw [e, norm_smul, hp, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  have h3 := mul_le_mul_of_nonneg_right (show -(1 / t - 1) ≤ t - 1 by linarith) hρ.le
  have h4 : (t - 1) * ρ = ε / 2 := by rw [ht]; field_simp; ring
  linarith

end Geometry

/-! ## Section 2 — The theorem -/

section Uniqueness

/-- **AH80 rung 7c (R5): one-sphere partial-data Calderón uniqueness, centre allowed in `Ω`.**
Let `Ω ⊆ B(c, ρ)` be bounded and measurable and `p ∈ ∂B(c, ρ)` with `p ∉ closure Ω`. If two
bounded measurable potentials with well-posed Dirichlet problems have equal weak DtN pairings
on Dirichlet data vanishing on the sphere (`H10DomOff hb (sphere c ρ)`), they agree a.e. on `Ω`.
This is `spherical_isakov_partial_data_uniqueness` without `c ∉ closure Ω`. -/
theorem spherical_isakov_partial_data_uniqueness_full {Ω : Set E3} {hΩ : MeasurableSet Ω}
    (hb : Bornology.IsBounded Ω) {c p : E3} {ρ : ℝ} (hρ : 0 < ρ)
    (hΩc : Ω ⊆ Metric.ball c ρ)
    (hpS : p ∈ Metric.sphere c ρ) (hpΩ : p ∉ closure Ω)
    {q₁ q₂ : E3 → ℝ} {M : ℝ} (hq₁m : Measurable q₁) (hq₂m : Measurable q₂)
    (hq₁M : ∀ x ∈ Ω, |q₁ x| ≤ M) (hq₂M : ∀ x ∈ Ω, |q₂ x| ≤ M)
    {q₁L q₂L : Lp ℝ ∞ (μDom Ω)} (hq₁L : q₁L =ᵐ[μDom Ω] q₁) (hq₂L : q₂L =ᵐ[μDom Ω] q₂)
    {hB₁ : SchrodWellPosedDom hΩ q₁L} {hB₂ : SchrodWellPosedDom hΩ q₂L}
    (hEq : HasEqualWeakH1DtNDomOn hB₁ hB₂ (H10DomOff hb (Metric.sphere c ρ))) :
    q₁ =ᵐ[μDom Ω] q₂ := by
  have hp : ‖p - c‖ = ρ := by rw [← dist_eq_norm]; exact hpS
  obtain ⟨t, ht1, hIc⟩ := exists_t_centre hρ hp hpΩ
  obtain ⟨a, ha⟩ : ∃ a : E3, a = c + t • (p - c) := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = ρ * Real.sqrt (t ^ 2 - 1) := ⟨_, rfl⟩
  have ht2 : 0 < t ^ 2 - 1 := by nlinarith
  have hac : ‖a - c‖ = t * ρ := by
    rw [ha, add_sub_cancel_left, norm_smul, hp, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hR2' : R ^ 2 = (t ^ 2 - 1) * ρ ^ 2 := by
    rw [hRdef, mul_pow, Real.sq_sqrt ht2.le]; ring
  have hR2 : R ^ 2 = ‖a - c‖ ^ 2 - ρ ^ 2 := by rw [hR2', hac]; ring
  have hR : R ≠ 0 := by
    rw [hRdef]; exact mul_ne_zero hρ.ne' (Real.sqrt_pos.2 ht2).ne'
  have haρ : ‖a - c‖ ≠ ρ := by rw [hac]; intro h; nlinarith
  -- the inversion data
  have hK : KelvinDom a R Ω := by
    refine ⟨hR, hΩ, (t - 1) * ρ, t * ρ + ρ, by nlinarith, fun x hx => ?_, fun x hx => ?_⟩
    · have h1 := hΩc hx
      rw [mem_ball_iff_norm] at h1
      have h2 := norm_sub_norm_le (a - c) (x - c)
      rw [show a - c - (x - c) = -(x - a) by abel, norm_neg, hac] at h2
      nlinarith
    · have h1 := hΩc hx
      rw [mem_ball_iff_norm] at h1
      have h2 := norm_sub_le_norm_sub_add_norm_sub x c a
      rw [norm_sub_rev c a, hac] at h2
      linarith
  have hb' : Bornology.IsBounded (kelvin a R ⁻¹' Ω) := isBounded_of_kelvinDom hK.preimage
  have hS := kelvin_preimage_sphere hR hρ hR2 haρ
  have haS : a ∉ Metric.sphere c ρ := by rw [mem_sphere_iff_norm]; exact haρ
  -- geometry of `I⁻¹ Ω`
  have hΩ'c : kelvin a R ⁻¹' Ω ⊆ Metric.ball c ρ :=
    kelvin_preimage_subset_ball hR hR2 hΩc hK.notMem
  have hca : c ≠ a := by
    intro h; rw [h, sub_self, norm_zero] at hac; nlinarith
  have hcΩ' : c ∉ closure (kelvin a R ⁻¹' Ω) := notMem_closure_preimage hca
    (by rw [kelvin_centre_eq hρ (by linarith) hp ha hR2']; exact hIc)
  have hpa : p ≠ a := by intro h; rw [h, hac] at hp; nlinarith
  have hp'S : kelvin a R p ∈ Metric.sphere c ρ := by
    have : kelvin a R p ∈ kelvin a R ⁻¹' Metric.sphere c ρ := by
      rw [Set.mem_preimage, kelvin_kelvin hR hpa]; exact hpS
    rwa [hS] at this
  have hp'Ω : kelvin a R p ∉ closure (kelvin a R ⁻¹' Ω) :=
    notMem_closure_preimage (kelvin_ne hR hpa) (by rw [kelvin_kelvin hR hpa]; exact hpΩ)
  -- the transported potentials
  obtain ⟨d', D', hd', hdΩ', -⟩ := hK.preimage.bdd
  have hbound : ∀ {q : E3 → ℝ}, (∀ x ∈ Ω, |q x| ≤ M) →
      ∀ y ∈ kelvin a R ⁻¹' Ω, |qKel a R q y| ≤ (R ^ 2 / d' ^ 2) ^ 2 * M := by
    intro q hqM y hy
    have hn := hdΩ' y hy
    have hn0 : 0 < ‖y - a‖ := hd'.trans_le hn
    have hq := hqM _ hy
    have e : (R / ‖y - a‖) ^ 4 = (R ^ 2 / ‖y - a‖ ^ 2) ^ 2 := by ring
    have hle : R ^ 2 / ‖y - a‖ ^ 2 ≤ R ^ 2 / d' ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hd'.le hn 2)
    unfold qKel
    rw [abs_mul, e, abs_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hle 2) hq (abs_nonneg _) (by positivity)
  have hmem : ∀ {q : E3 → ℝ}, Measurable q → (∀ x ∈ Ω, |q x| ≤ M) →
      MemLp (qKel a R q) ∞ (μDom (kelvin a R ⁻¹' Ω)) := fun hqm hqM =>
    memLp_top_of_bound (measurable_qKel a R hqm).aestronglyMeasurable _
      (by
        filter_upwards [ae_restrict_mem hK.measurableSet_preimage] with y hy
        rw [Real.norm_eq_abs]; exact hbound hqM y hy)
  have h₁K := (hmem hq₁m hq₁M).coeFn_toLp
  have h₂K := (hmem hq₂m hq₂M).coeFn_toLp
  have hB₁' := schrodWellPosedDom_kelvin hK hq₁L h₁K hB₁
  have hB₂' := schrodWellPosedDom_kelvin hK hq₂L h₂K hB₂
  have hEq' := hasEqualWeakH1DtNDomOn_kelvin hK hb hb' hS haS hq₁L hq₂L h₁K h₂K hB₁' hB₂' hEq
  have hz := spherical_isakov_partial_data_uniqueness hb' hρ hΩ'c hcΩ' hp'S hp'Ω
    (measurable_qKel a R hq₁m) (measurable_qKel a R hq₂m) (hbound hq₁M) (hbound hq₂M) h₁K h₂K
    hEq'
  -- back to `Ω`
  have qm := quasiMeasurePreserving_kelvin (a := a) hR hK.measurableSet_preimage
  have h2 := qm.ae hz
  rw [kelvin_preimage_preimage hR hK.notMem] at h2
  filter_upwards [h2, ae_restrict_mem hΩ] with x hx hxΩ
  have hxa := hK.ne_of_mem hxΩ
  simp only [qKel, kelvin_kelvin hR hxa] at hx
  have hne : (R / ‖kelvin a R x - a‖) ^ 4 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero hR (norm_ne_zero_iff.2 (sub_ne_zero.2 (kelvin_ne hR hxa))))
  exact mul_left_cancel₀ hne hx

end Uniqueness

end MathlibExt.Analysis.Scattering.SphericalIsakovCentreInside3D
