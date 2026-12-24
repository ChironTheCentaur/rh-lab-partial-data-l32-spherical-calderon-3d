/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalIsakovPartialData3D

/-!
# AH80 rung 7c, part R2: odd Kelvin reflection of tests and solutions (ℝ³)

Let `K = kelvin c ρ` be the inversion in the sphere `‖x - c‖ = ρ` and write
`K♯u(y) = -(ρ / ‖y - c‖) u(K y)` for the **odd Kelvin transform** (`kOdd c ρ u`). In three
dimensions the weights are: amplitude power `1`, potential power `4`, Jacobian power `6`.

* **`integral_kelvin_rad`**: `∫ g = ∫ (ρ / ‖y - c‖)⁶ g(K y)` (any `g`, any `ρ ≠ 0`).
* **`setIntegral_kelvin_preimage`**: `∫_{K⁻¹Ω} F = ∫_Ω (ρ / ‖x - c‖)⁶ F(K x)` when `c ∉ Ω`.
* **`laplacian_kOdd`**: `Δ(K♯u)(x) = -ρ⁵ ‖x - c‖⁻⁵ (Δu)(K x)`.
* **`contDiff_kOdd`**: for a compactly supported `C²` function `φ`, `K♯φ` is `C²` on all of
  `ℝ³` (it vanishes near the centre).
* **`kOdd_of_norm_eq`**: `K♯φ = -φ` on the sphere, so `φ + K♯φ` vanishes there.
* **`schrodinger_kOdd_pullback`**: the pointwise transport identity
  `w (-Δ + q)(K♯φ)(x) = (ρ/‖x-c‖)⁶ · (K♯w)(Kx) · ((-Δ + q^K) φ)(Kx)`,
  `q^K(y) = (ρ/‖y - c‖)⁴ q(K y)` (`qKel`).
* **`odd_kelvin_weak_identity`** (the main result): if `w ∈ H¹₀(Ω)` satisfies the partial-data
  equation `S_q(w, g) = ∫_Ω f g` for all `g ∈ H10DomOff hb (sphere c ρ)` (no condition on the
  accessible part of `∂Ω`), then for every compactly supported `C²` function `φ` on `ℝ³`
  ```
  ∫_Ω w (-Δφ + qφ) + ∫_{K⁻¹Ω} (K♯w)(-Δφ + q^K φ) = ∫_Ω f φ + ∫_{K⁻¹Ω} (ρ/‖y-c‖)⁴ (K♯f) φ.
  ```
  That is, the odd extension `W = w` on `Ω`, `K♯w` on `K(Ω)` is a distributional solution on
  all of `ℝ³` of `(-Δ + q̃) W = F̃` with the glued potential `q̃` and the odd source `F̃`.
  The test used is `χ (φ + K♯φ)` with a bump `χ = 1` near `Ω`; it vanishes on the sphere, so
  R1's `embH1Dom_mem_H10DomOff_sphere` puts it in the data space.

Only `c ∉ Ω` is needed here (not `Ω ⊆ ball c ρ`); the two integrals are kept separate so no
disjointness of `Ω` and `K(Ω)` is used.

Plan of the whole rung: `/mnt/project-files/board-1215-sidework/AH80-spherical-kelvin/r7c/PLAN.md`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
  (kelvin kAmp kelvin_kelvin norm_kelvin_sub contDiffAt_kelvin contDiffAt_kAmp laplacian_kelvin
    iteratedFDeriv_two_diag d2 kelvin_eq_self_iff ne_of_norm_eq)
open MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D
  (lapR bE bE_eq_single schrodFormDom_embH1Dom_eq_integral embH1Dom_val_ae memLp_mul_of_bound
    memLp_h1ValDom continuous_lapR hasCompactSupport_lapR)
open MathlibExt.Analysis.Scattering.SphericalIsakovPartialData3D (embH1Dom_mem_H10DomOff_sphere)
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (gradVec)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1 — Change of variables through the inversion in `‖x - c‖ = ρ` -/

lemma kelvin_center (c : E3) (ρ : ℝ) : kelvin c ρ c = c := by simp [kelvin]

lemma kelvin_eq_inversion (c : E3) (ρ : ℝ) : kelvin c ρ = EuclideanGeometry.inversion c ρ := by
  funext x
  simp only [kelvin, EuclideanGeometry.inversion, dist_eq_norm, div_pow, vsub_eq_sub,
    vadd_eq_add]
  abel

lemma measurable_kelvin (c : E3) (ρ : ℝ) : Measurable (kelvin c ρ) := by
  unfold kelvin; fun_prop

lemma kelvin_image_compl (c : E3) {ρ : ℝ} (hρ : ρ ≠ 0) :
    EuclideanGeometry.inversion c ρ '' {c}ᶜ = {c}ᶜ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact fun h => hx ((EuclideanGeometry.inversion_eq_center hρ).1 h)
  · intro hy
    refine ⟨EuclideanGeometry.inversion c ρ y, fun h => hy ?_,
      EuclideanGeometry.inversion_inversion c hρ y⟩
    exact (EuclideanGeometry.inversion_eq_center hρ).1 h

lemma abs_det_inversion_fderiv_rad (c y : E3) (ρ : ℝ) :
    |((ρ / dist y c) ^ 2 • ((ℝ ∙ (y - c))ᗮ.reflection : E3 →L[ℝ] E3)).det| =
      (ρ / ‖y - c‖) ^ 6 := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin]
  erw [Submodule.det_reflection]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, dist_eq_norm]
  rw [← pow_mul, ← abs_pow, abs_of_nonneg (Even.pow_nonneg (by decide) _)]

/-- **Change of variables through the inversion in `‖x - c‖ = ρ`:**
`∫ g = ∫ (ρ / ‖y - c‖)⁶ g(K y)`. -/
theorem integral_kelvin_rad (c : E3) {ρ : ℝ} (hρ : ρ ≠ 0) (g : E3 → ℝ) :
    ∫ x, g x = ∫ y, (ρ / ‖y - c‖) ^ 6 * g (kelvin c ρ y) := by
  set inv := EuclideanGeometry.inversion c ρ
  set D : E3 → E3 →L[ℝ] E3 := fun x =>
    (ρ / dist x c) ^ 2 • ((ℝ ∙ (x - c))ᗮ.reflection : E3 →L[ℝ] E3)
  have hD : ∀ x ∈ ({c}ᶜ : Set E3), HasFDerivWithinAt inv (D x) {c}ᶜ x := fun x hx =>
    (EuclideanGeometry.hasFDerivAt_inversion (R := ρ) hx).hasFDerivWithinAt
  have hinj : Set.InjOn inv {c}ᶜ :=
    (EuclideanGeometry.inversion_involutive c hρ).injective.injOn
  have hcompl : ∀ f : E3 → ℝ, ∫ x in ({c}ᶜ : Set E3), f x = ∫ x, f x := fun f => by
    have h : ({c}ᶜ : Set E3) =ᵐ[volume] (Set.univ : Set E3) :=
      ae_eq_univ.2 (by rw [compl_compl]; exact measure_singleton c)
    rw [setIntegral_congr_set h, setIntegral_univ]
  rw [← hcompl, ← kelvin_image_compl c hρ,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_singleton c).compl
      hD hinj, ← hcompl]
  refine setIntegral_congr_fun (measurableSet_singleton c).compl fun y _ => ?_
  simp only [D, smul_eq_mul, kelvin_eq_inversion, inv]
  rw [abs_det_inversion_fderiv_rad c y ρ]

/-- **Set form.** For `c ∉ Ω`: `∫_{K⁻¹Ω} F = ∫_Ω (ρ / ‖x - c‖)⁶ F(K x)`. -/
theorem setIntegral_kelvin_preimage {Ω : Set E3} (hΩ : MeasurableSet Ω) {c : E3} (hcΩ : c ∉ Ω)
    {ρ : ℝ} (hρ : ρ ≠ 0) (F : E3 → ℝ) :
    ∫ y in kelvin c ρ ⁻¹' Ω, F y = ∫ x in Ω, (ρ / ‖x - c‖) ^ 6 * F (kelvin c ρ x) := by
  have hK : MeasurableSet (kelvin c ρ ⁻¹' Ω) := measurable_kelvin c ρ hΩ
  rw [← integral_indicator hK, ← integral_indicator hΩ, integral_kelvin_rad c hρ]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y = c
  · subst hy
    have h1 : kelvin y ρ y ∉ kelvin y ρ ⁻¹' Ω := by
      simp only [Set.mem_preimage, kelvin_center]; exact hcΩ
    simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem hcΩ]
  · by_cases hyΩ : y ∈ Ω
    · have h1 : kelvin c ρ y ∈ kelvin c ρ ⁻¹' Ω := by
        simp only [Set.mem_preimage, kelvin_kelvin hρ hy]; exact hyΩ
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem hyΩ]
    · have h1 : kelvin c ρ y ∉ kelvin c ρ ⁻¹' Ω := by
        simp only [Set.mem_preimage, kelvin_kelvin hρ hy]; exact hyΩ
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem hyΩ]

/-! ## Section 2 — The odd Kelvin transform -/

/-- The odd Kelvin transform `K♯u(y) = -(ρ / ‖y - c‖) u(K y)`. -/
def kOdd (c : E3) (ρ : ℝ) (u : E3 → ℝ) (y : E3) : ℝ := -(ρ / ‖y - c‖) * u (kelvin c ρ y)

/-- The Kelvin-transformed potential `q^K(y) = (ρ / ‖y - c‖)⁴ q(K y)`. -/
def qKel (c : E3) (ρ : ℝ) (q : E3 → ℝ) (y : E3) : ℝ := (ρ / ‖y - c‖) ^ 4 * q (kelvin c ρ y)

lemma kOdd_eq (c : E3) (ρ : ℝ) (u : E3 → ℝ) :
    kOdd c ρ u = (-ρ) • fun y => kAmp c y * u (kelvin c ρ y) := by
  funext y; simp only [kOdd, kAmp, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

/-- `‖y - c‖⁻¹ = kAmp`. -/
lemma lapR_eq_laplacian {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) :
    lapR f x = Laplacian.laplacian f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ bE]
  simp only [iteratedFDeriv_two_diag hf, lapR, gradVec, d2, bE_eq_single]

lemma contDiffAt_kOdd {c x : E3} (ρ : ℝ) (hx : x ≠ c) {u : E3 → ℝ}
    (hu : ContDiffAt ℝ 2 u (kelvin c ρ x)) : ContDiffAt ℝ 2 (kOdd c ρ u) x := by
  rw [kOdd_eq]
  exact ((contDiffAt_kAmp hx).mul (hu.comp x (contDiffAt_kelvin ρ hx))).const_smul (-ρ : ℝ)

/-- `Δ(K♯u)(x) = -ρ⁵ ‖x - c‖⁻⁵ (Δu)(K x)`. -/
theorem laplacian_kOdd {c x : E3} (ρ : ℝ) (hx : x ≠ c) {u : E3 → ℝ}
    (hu : ContDiffAt ℝ 2 u (kelvin c ρ x)) :
    Laplacian.laplacian (kOdd c ρ u) x =
      -ρ ^ 5 * kAmp c x ^ 5 * Laplacian.laplacian u (kelvin c ρ x) := by
  have hf : ContDiffAt ℝ 2 (fun y => kAmp c y * u (kelvin c ρ y)) x :=
    (contDiffAt_kAmp hx).mul (hu.comp x (contDiffAt_kelvin ρ hx))
  rw [kOdd_eq, InnerProductSpace.laplacian_smul (-ρ : ℝ) hf,
    laplacian_kelvin ρ hx hu, smul_eq_mul]
  ring

/-- On the sphere, `K♯u = -u`. -/
lemma kOdd_of_norm_eq {c y : E3} {ρ : ℝ} (hρ : 0 < ρ) (hy : ‖y - c‖ = ρ) (u : E3 → ℝ) :
    kOdd c ρ u y = -u y := by
  have hyc : y ≠ c := ne_of_norm_eq hρ hy
  rw [kOdd, (kelvin_eq_self_iff hρ hyc).2 hy, hy, div_self hρ.ne']
  ring

/-- A compactly supported `C²` function has a `C²` odd Kelvin transform on all of `ℝ³`: it
vanishes near the centre. -/
theorem contDiff_kOdd {c : E3} {ρ : ℝ} (hρ : 0 < ρ) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) : ContDiff ℝ 2 (kOdd c ρ φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = c
  · subst hx
    obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall x
    set R' : ℝ := max R 0 + 1
    have hR' : 0 < R' := by positivity
    have hev : kOdd x ρ φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds x (show 0 < ρ ^ 2 / R' by positivity)] with y hy
      by_cases hyx : y = x
      · subst hyx; simp [kOdd]
      · have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
        rw [Metric.mem_ball, dist_eq_norm] at hy
        have hfar : R' < ‖kelvin x ρ y - x‖ := by
          rw [norm_kelvin_sub hyx, lt_div_iff₀ hpos]
          rwa [lt_div_iff₀ hR', mul_comm] at hy
        have hnot : kelvin x ρ y ∉ tsupport φ := fun hm => by
          have := hR hm
          rw [Metric.mem_closedBall, dist_eq_norm] at this
          have : R ≤ max R 0 := le_max_left _ _
          linarith
        simp [kOdd, image_eq_zero_of_notMem_tsupport hnot]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact contDiffAt_kOdd ρ hx hφ.contDiffAt

/-! ## Section 3 — The pointwise transport identity -/

/-- **Transport identity.** For `x ≠ c` and `u` `C²` at `K x`:
`w(x) · (-Δ + q)(K♯u)(x) = (ρ/‖x-c‖)⁶ · (K♯w)(K x) · (-Δu + q^K u)(K x)`. -/
theorem schrodinger_kOdd_pullback {c x : E3} {ρ : ℝ} (hρ : ρ ≠ 0) (hx : x ≠ c) {u : E3 → ℝ}
    (hu : ContDiffAt ℝ 2 u (kelvin c ρ x)) (q w : E3 → ℝ) :
    w x * (-Laplacian.laplacian (kOdd c ρ u) x + q x * kOdd c ρ u x) =
      (ρ / ‖x - c‖) ^ 6 * (kOdd c ρ w (kelvin c ρ x) *
        (-Laplacian.laplacian u (kelvin c ρ x) +
          qKel c ρ q (kelvin c ρ x) * u (kelvin c ρ x))) := by
  have hr : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  rw [laplacian_kOdd ρ hx hu]
  simp only [kOdd, qKel, kelvin_kelvin hρ hx, norm_kelvin_sub hx, kAmp]
  field_simp
  ring

/-- **Source identity.** `f(x) · (K♯u)(x) = (ρ/‖x-c‖)⁶ · (ρ/‖Kx-c‖)⁴ (K♯f)(K x) · u(K x)`. -/
theorem source_kOdd_pullback {c x : E3} {ρ : ℝ} (hρ : ρ ≠ 0) (hx : x ≠ c) (u f : E3 → ℝ) :
    f x * kOdd c ρ u x =
      (ρ / ‖x - c‖) ^ 6 * ((ρ / ‖kelvin c ρ x - c‖) ^ 4 * kOdd c ρ f (kelvin c ρ x) *
        u (kelvin c ρ x)) := by
  have hr : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  simp only [kOdd, kelvin_kelvin hρ hx, norm_kelvin_sub hx]
  field_simp

/-! ## Section 4 — The odd Kelvin extension of a partial-data solution -/

/-- **Odd Kelvin reflection of a partial-data solution.** Let `w ∈ H¹₀(Ω)` satisfy
`S_q(w, g) = ∫_Ω f g` for every `g ∈ H10DomOff hb (sphere c ρ)`, with `c ∉ Ω`. Then for every
compactly supported `C²` function `φ` on `ℝ³`,
`∫_Ω w (-Δφ + qφ) + ∫_{K⁻¹Ω} (K♯w)(-Δφ + q^K φ) = ∫_Ω f φ + ∫_{K⁻¹Ω} (ρ/‖y-c‖)⁴ (K♯f) φ`. -/
theorem odd_kelvin_weak_identity {Ω : Set E3} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {c : E3} (hcΩ : c ∉ Ω) {ρ : ℝ} (hρ : 0 < ρ) {q : E3 → ℝ}
    {M : ℝ} (hqm : AEStronglyMeasurable q (μDom Ω)) (hqM : ∀ x ∈ Ω, |q x| ≤ M)
    {qL : Lp ℝ ∞ (μDom Ω)} (hqL : qL =ᵐ[μDom Ω] q) {w : H1Dom Ω} (hw : w ∈ H10Dom hΩ)
    {f : E3 → ℝ} (hf : MemLp f 2 (μDom Ω))
    (hwf : ∀ g ∈ H10DomOff hb (Metric.sphere c ρ),
      schrodFormDom Ω qL w g = ∫ x in Ω, f x * (g.1 x : EuclideanSpace ℝ (Fin 4)) 0)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x in Ω, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (-lapR φ x + q x * φ x)) +
        ∫ y in kelvin c ρ ⁻¹' Ω,
          kOdd c ρ (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0) y *
            (-lapR φ y + qKel c ρ q y * φ y) =
      (∫ x in Ω, f x * φ x) + ∫ y in kelvin c ρ ⁻¹' Ω, (ρ / ‖y - c‖) ^ 4 * kOdd c ρ f y * φ y := by
  set wf : E3 → ℝ := fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 with hwf_def
  set ψ := kOdd c ρ φ with hψ_def
  have hψ : ContDiff ℝ 2 ψ := contDiff_kOdd hρ hφ hφc
  -- the cutoff
  obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall c
  set R : ℝ := max R₀ 0
  set χb : ContDiffBump c := ⟨R + 1, R + 2, by positivity, by linarith⟩
  have hΩball : ∀ x ∈ Ω, x ∈ Metric.ball c (R + 1) := fun x hx => by
    have := hR₀ hx
    rw [Metric.mem_closedBall] at this
    rw [Metric.mem_ball]
    have : R₀ ≤ R := le_max_left _ _
    linarith
  have hχ1 : ∀ y ∈ Metric.ball c (R + 1), χb y = 1 := fun y hy =>
    χb.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  set h : E3 → ℝ := fun x => χb x * (φ x + ψ x) with hh_def
  have hh : ContDiff ℝ 2 h := χb.contDiff.mul (hφ.add hψ)
  have hhc : HasCompactSupport h := χb.hasCompactSupport.mul_right
  have hvan : ∀ y, ‖y - c‖ = ρ → h y = 0 := fun y hy => by
    simp only [hh_def, hψ_def, kOdd_of_norm_eq hρ hy, add_neg_cancel, mul_zero]
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  set g := embH1Dom h hh1 (memLp_jet4_of_hasCompactSupport Ω hh1 hhc) with hg_def
  have hgV : g ∈ H10DomOff hb (Metric.sphere c ρ) := embH1Dom_mem_H10DomOff_sphere hb hρ hh hvan
  have h1 := hwf g hgV
  rw [schrodFormDom_embH1Dom_eq_integral hΩ hqm hqM hqL hw hh hhc] at h1
  -- the right side only sees `h` on `Ω`
  have hRHS : ∫ x in Ω, f x * (g.1 x : EuclideanSpace ℝ (Fin 4)) 0 = ∫ x in Ω, f x * h x := by
    refine integral_congr_ae ?_
    filter_upwards [embH1Dom_val_ae hh1 (memLp_jet4_of_hasCompactSupport Ω hh1 hhc)] with x hx
    rw [hx]
  rw [hRHS] at h1
  -- on `Ω`, `h = φ + ψ` to second order
  have hxc : ∀ x ∈ Ω, x ≠ c := fun x hx hxc => hcΩ (hxc ▸ hx)
  have hloc : ∀ x ∈ Ω, h =ᶠ[𝓝 x] (φ + ψ) := fun x hx => by
    filter_upwards [Metric.isOpen_ball.mem_nhds (hΩball x hx)] with y hy
    simp [hh_def, hχ1 y hy]
  have hhΩ : ∀ x ∈ Ω, h x = φ x + ψ x := fun x hx => (hloc x hx).self_of_nhds
  have hlapΩ : ∀ x ∈ Ω, lapR h x = lapR φ x + Laplacian.laplacian ψ x := fun x hx => by
    rw [lapR_eq_laplacian hh.contDiffAt,
      (InnerProductSpace.laplacian_congr_nhds (hloc x hx)).self_of_nhds,
      hφ.contDiffAt.laplacian_add hψ.contDiffAt, lapR_eq_laplacian hφ.contDiffAt]
  -- integrability
  have hw2 : MemLp wf 2 (μDom Ω) := memLp_h1ValDom Ω w
  have hT : ∀ {u : E3 → ℝ}, ContDiff ℝ 2 u → HasCompactSupport u →
      MemLp (fun x => -lapR u x + q x * u x) 2 (μDom Ω) := fun {u} hu huc =>
    ((continuous_lapR hu).memLp_of_hasCompactSupport (hasCompactSupport_lapR huc)).neg.add
      (memLp_mul_of_bound hΩ hqm hqM (hu.continuous.memLp_of_hasCompactSupport huc))
  have hIφ : Integrable (fun x => wf x * (-lapR φ x + q x * φ x)) (μDom Ω) :=
    hw2.integrable_mul (hT hφ hφc)
  have hIh : Integrable (fun x => wf x * (-lapR h x + q x * h x)) (μDom Ω) :=
    hw2.integrable_mul (hT hh hhc)
  have hJφ : Integrable (fun x => f x * φ x) (μDom Ω) :=
    hf.integrable_mul (hφ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μDom Ω) hφc)
  have hJh : Integrable (fun x => f x * h x) (μDom Ω) :=
    hf.integrable_mul (hh.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μDom Ω) hhc)
  -- the reflected pieces, pulled back to `Ω`
  have e1 : ∫ x in Ω, (wf x * (-lapR h x + q x * h x) - wf x * (-lapR φ x + q x * φ x)) =
      ∫ x in Ω, (ρ / ‖x - c‖) ^ 6 * (kOdd c ρ wf (kelvin c ρ x) *
        (-lapR φ (kelvin c ρ x) + qKel c ρ q (kelvin c ρ x) * φ (kelvin c ρ x))) := by
    refine setIntegral_congr_fun hΩ fun x hx => ?_
    have pb := schrodinger_kOdd_pullback hρ.ne' (hxc x hx) hφ.contDiffAt q wf
    rw [hlapΩ x hx, hhΩ x hx, lapR_eq_laplacian (x := kelvin c ρ x) hφ.contDiffAt, ← pb]
    ring
  have e2 : ∫ x in Ω, (f x * h x - f x * φ x) =
      ∫ x in Ω, (ρ / ‖x - c‖) ^ 6 * ((ρ / ‖kelvin c ρ x - c‖) ^ 4 * kOdd c ρ f (kelvin c ρ x) *
        φ (kelvin c ρ x)) := by
    refine setIntegral_congr_fun hΩ fun x hx => ?_
    rw [hhΩ x hx, ← source_kOdd_pullback hρ.ne' (hxc x hx) φ f, hψ_def]
    ring
  have hA := setIntegral_kelvin_preimage hΩ hcΩ hρ.ne'
    (fun y => kOdd c ρ wf y * (-lapR φ y + qKel c ρ q y * φ y))
  have hB := setIntegral_kelvin_preimage hΩ hcΩ hρ.ne'
    (fun y => (ρ / ‖y - c‖) ^ 4 * kOdd c ρ f y * φ y)
  rw [hA, hB, ← e1, ← e2, integral_sub hIh hIφ, integral_sub hJh hJφ, h1]
  ring

end MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D
