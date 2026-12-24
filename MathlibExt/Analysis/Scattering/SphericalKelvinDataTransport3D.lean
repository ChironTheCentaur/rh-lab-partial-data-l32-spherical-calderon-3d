/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalKelvinFormIdentity3D

/-!
# AH80 rung 7c, R5 piece T3a: Dirichlet data under a Kelvin inversion (ℝ³)

With `T = kelvinH1 h : H¹(Ω) → H¹(I⁻¹Ω)` (piece T1) and `q̃ = qKel a R q = (R/‖· - a‖)⁴ q ∘ I`:

* `T` maps `H¹₀(Ω)` onto `H¹₀(I⁻¹Ω)` (`kelvinH1_mem_H10Dom`, `kelvinH1Inv_mem_H10Dom`);
* `T` maps `H10DomOff Ω S` onto `H10DomOff (I⁻¹Ω) S` whenever `I⁻¹ S = S` and `a ∉ S`
  (`kelvinH1_mem_H10DomOff`, `kelvinH1Inv_mem_H10DomOff`);
* well-posedness of the Dirichlet problem passes from `q` to `q̃` (`schrodWellPosedDom_kelvin`);
* `T` commutes with the weak Dirichlet lift (`kelvinH1_lift`);
* `⟨Λ_{q̃} T g, T h⟩ = ⟨Λ_q g, h⟩ + D(g, h)` with `D = gradDefect` independent of `q`
  (`weakDtNPairingDom_kelvin`), so equal partial DtN data on `H10DomOff Ω S` give equal partial
  DtN data on `H10DomOff (I⁻¹Ω) S` (`hasEqualWeakH1DtNDomOn_kelvin`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalKelvinDataTransport3D

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D
open MathlibExt.Analysis.Scattering.SphericalKelvinFormIdentity3D
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
  (kelvin kAmp kelvin_kelvin kelvin_ne norm_kelvin_sub contDiffAt_kelvin)
open MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D (qKel)
open MathlibExt.Analysis.Scattering.SphericalIsakovPartialData3D (HasEqualWeakH1DtNDomOn)
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (gradVec)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D (jet4)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1 — `H¹₀` is preserved -/

section H10

variable {a : E3} {R : ℝ} {Ω : Set E3}

/-- `φ̃ = k · φ ∘ I`, the transported test function. -/
def phiT (a : E3) (R : ℝ) (φ : E3 → ℝ) (z : E3) : ℝ := kel a R z * φ (kelvin a R z)

theorem test_center_zero (h : KelvinDom a R Ω) {φ : E3 → ℝ} (hT : IsDomTest Ω φ) : φ a = 0 :=
  image_eq_zero_of_notMem_tsupport fun ha => h.notMem (hT.2 ha)

theorem contDiff_phiT (hR : R ≠ 0) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφa : φ a = 0) : ContDiff ℝ 2 (phiT a R φ) :=
  contDiff_mul_comp_kelvin hR (fun _ hz => contDiffAt_kel hz) hφ hφc hφa

theorem isDomTest_phiT (h : KelvinDom a R Ω) {φ : E3 → ℝ} (hT : IsDomTest Ω φ) :
    IsDomTest (kelvin a R ⁻¹' Ω) (phiT a R φ) := by
  have haφ : a ∉ tsupport φ := fun ha => h.notMem (hT.2 ha)
  obtain ⟨hc, hs⟩ := tsupport_subset_kelvin_image h.hR hT.1 haφ (f := phiT a R φ)
    (fun x hx => by simp only [phiT, hx, mul_zero])
  refine ⟨hc, hs.trans ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change kelvin a R (kelvin a R x) ∈ Ω
  rw [kelvin_kelvin h.hR (h.ne_of_mem (hT.2 hx))]
  exact hT.2 hx

/-- `T (emb φ) = emb φ̃` for a `C²` test `φ` on `Ω`. -/
theorem kelvinH1_embT (h : KelvinDom a R Ω) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hT : IsDomTest Ω φ) :
    kelvinH1 h (embT Ω hφ hT) = embT _ (contDiff_phiT h.hR hφ hT.1 (test_center_zero h hT))
      (isDomTest_phiT h hT) := by
  have qm := quasiMeasurePreserving_kelvin (a := a) h.hR h.hΩ
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [kelvinH1_coeFn h (embT Ω hφ hT), qm.ae (embT_coeFn Ω hφ hT),
    embT_coeFn _ (contDiff_phiT h.hR hφ hT.1 (test_center_zero h hT)) (isDomTest_phiT h hT),
    ae_restrict_mem h.measurableSet_preimage] with y e1 e2 e3 hy
  rw [e1, e3, e2, jet_kel_comp (hφ.of_le (by norm_num)) (h.preimage.ne_of_mem hy)]
  rfl

/-- **`T` maps `H¹₀(Ω)` into `H¹₀(I⁻¹Ω)`.** -/
theorem kelvinH1_mem_H10Dom (h : KelvinDom a R Ω) {u : H1Dom Ω} (hu : u ∈ H10Dom h.hΩ) :
    kelvinH1 h u ∈ H10Dom h.measurableSet_preimage := by
  have hle : h10PreDom Ω ≤
      (H10Dom h.measurableSet_preimage).comap (kelvinH1 h : H1Dom Ω →ₗ[ℝ] _) := by
    rintro _ ⟨e, he, hT, rfl⟩
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    change kelvinH1 h (embT Ω he hT) ∈ _
    rw [kelvinH1_embT h he hT]
    exact embH1Dom_mem_H10Dom _ (contDiff_phiT h.hR he hT.1 (test_center_zero h hT))
      (isDomTest_phiT h hT) _
  exact Submodule.topologicalClosure_minimal _ hle
    ((isClosed_H10Dom _).preimage (kelvinH1 h).continuous) hu

theorem castH1_mem_H10Dom {S S' : Set E3} (e : S = S') {hS : MeasurableSet S}
    (hS' : MeasurableSet S') {u : H1Dom S} (hu : u ∈ H10Dom hS) : castH1 e u ∈ H10Dom hS' := by
  subst e; exact hu

theorem castH1_mem_H10DomOff {S S' : Set E3} (e : S = S') {hb : Bornology.IsBounded S}
    (hb' : Bornology.IsBounded S') {Γ : Set E3} {u : H1Dom S} (hu : u ∈ H10DomOff hb Γ) :
    castH1 e u ∈ H10DomOff hb' Γ := by
  subst e; exact hu

/-- **`T⁻¹` maps `H¹₀(I⁻¹Ω)` into `H¹₀(Ω)`.** -/
theorem kelvinH1Inv_mem_H10Dom (h : KelvinDom a R Ω) {w : H1Dom (kelvin a R ⁻¹' Ω)}
    (hw : w ∈ H10Dom h.measurableSet_preimage) : kelvinH1Inv h w ∈ H10Dom h.hΩ :=
  castH1_mem_H10Dom _ h.hΩ (kelvinH1_mem_H10Dom h.preimage hw)

end H10

/-! ## Section 2 — Zero trace on an inversion-invariant set is preserved -/

section Off

variable {a : E3} {R : ℝ} {Ω : Set E3}

theorem isBounded_of_kelvinDom (h : KelvinDom a R Ω) : Bornology.IsBounded Ω := by
  obtain ⟨d, D, -, -, hD⟩ := h.bdd
  exact (Metric.isBounded_closedBall (x := a) (r := D)).subset fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hD x hx

/-- A smooth cut-off, `0` near `a` and `1` on `{r ≤ ‖· - a‖}`. -/
def cutT (a : E3) {r : ℝ} (hr : 0 < r) (y : E3) : ℝ :=
  1 - (⟨r / 4, r / 2, by positivity, by linarith⟩ : ContDiffBump a) y

theorem contDiff_cutT {r : ℝ} (hr : 0 < r) : ContDiff ℝ 2 (cutT a hr) :=
  contDiff_const.sub (ContDiffBump.contDiff _)

theorem cutT_eventually_zero {r : ℝ} (hr : 0 < r) : cutT a hr =ᶠ[𝓝 a] fun _ => 0 := by
  filter_upwards [Metric.ball_mem_nhds a (by positivity : 0 < r / 4)] with y hy
  simp only [cutT]
  rw [ContDiffBump.one_of_mem_closedBall _ (Metric.ball_subset_closedBall hy), sub_self]

theorem cutT_eventually_one {r : ℝ} (hr : 0 < r) {y : E3} (hy : r ≤ ‖y - a‖) :
    cutT a hr =ᶠ[𝓝 y] fun _ => 1 := by
  have ho : IsOpen {z : E3 | r / 2 < ‖z - a‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  filter_upwards [ho.mem_nhds (show r / 2 < ‖y - a‖ by linarith)] with z hz
  simp only [cutT]
  rw [ContDiffBump.zero_of_le_dist _ (by rw [dist_eq_norm]; exact le_of_lt hz), sub_zero]

theorem embH1Dom_coeFn' (S : Set E3) {u : E3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hm : MemLp (jet4 u) 2 (μDom S)) : (embH1Dom u hu hm).1 =ᵐ[μDom S] jet4 u := by
  unfold embH1Dom; exact hm.coeFn_toLp

theorem jet4_congr {f g : E3 → ℝ} {y : E3} (hev : f =ᶠ[𝓝 y] g) : jet4 f y = jet4 g y := by
  simp only [jet4, gradVec, hev.eq_of_nhds, hev.fderiv_eq (𝕜 := ℝ)]

/-- **`T` maps `H10DomOff Ω S` into `H10DomOff (I⁻¹Ω) S`** when `I⁻¹ S = S` and `a ∉ S`. -/
theorem kelvinH1_mem_H10DomOff (h : KelvinDom a R Ω) (hb : Bornology.IsBounded Ω)
    (hb' : Bornology.IsBounded (kelvin a R ⁻¹' Ω)) {S : Set E3} (hS : kelvin a R ⁻¹' S = S)
    (haS : a ∉ S) {u : H1Dom Ω} (hu : u ∈ H10DomOff hb S) : kelvinH1 h u ∈ H10DomOff hb' S := by
  obtain ⟨d, D, hd, hdΩ, -⟩ := h.preimage.bdd
  have qm := quasiMeasurePreserving_kelvin (a := a) h.hR h.hΩ
  suffices key : H10DomOff hb S ≤ (H10DomOff hb' S).comap (kelvinH1 h : H1Dom Ω →ₗ[ℝ] _) from
    key hu
  refine Submodule.topologicalClosure_minimal _ ?_
    ((isClosed_H10DomOff hb' S).preimage (kelvinH1 h).continuous)
  rw [Submodule.span_le]
  rintro _ ⟨e, he, hdisj, rfl⟩
  set f : E3 → ℝ := fun z => cutT a hd z * phiT a R e z with hfdef
  have hf : ContDiff ℝ 2 f := by
    refine contDiff_of_eventually_zero (fun x hx => ((contDiff_cutT hd).contDiffAt).mul
      ((contDiffAt_kel hx).mul (he.contDiffAt.comp x (contDiffAt_kelvin R hx)))) ?_
    filter_upwards [cutT_eventually_zero (a := a) hd] with y hy
    simp only [hfdef, hy, zero_mul]
  have hfS : Disjoint (tsupport f) S := by
    rw [Set.disjoint_right]
    intro x hxS hxf
    have hxa : x ≠ a := fun e => haS (e ▸ hxS)
    have hIx : kelvin a R x ∈ S := by
      have : x ∈ kelvin a R ⁻¹' S := by rw [hS]; exact hxS
      exact this
    have hev : e =ᶠ[𝓝 (kelvin a R x)] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 (Set.disjoint_right.1 hdisj hIx)
    have hev' := ((contDiffAt_kelvin (n := 0) R hxa).continuousAt).eventually hev
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hxf
    filter_upwards [hev'] with y hy
    simp only [hfdef, phiT, Pi.zero_apply] at hy ⊢
    rw [hy, mul_zero, mul_zero]
  have hjet : ∀ y ∈ kelvin a R ⁻¹' Ω, jet4 f y = jet4 (phiT a R e) y := fun y hy => by
    refine jet4_congr ?_
    filter_upwards [cutT_eventually_one hd (hdΩ y hy)] with z hz
    simp only [hfdef, hz, one_mul]
  rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
  have hm' := memLp_jet4_of_isBounded hb' (hf.of_le (by norm_num))
  convert embH1Dom_mem_H10DomOff hb' hf hfS hm' using 1
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [kelvinH1_coeFn h (embH1Dom e (he.of_le (by norm_num))
      (memLp_jet4_of_isBounded hb (he.of_le (by norm_num)))),
    qm.ae (embH1Dom_coeFn' Ω (he.of_le (by norm_num))
      (memLp_jet4_of_isBounded hb (he.of_le (by norm_num)))),
    embH1Dom_coeFn' _ (hf.of_le (by norm_num)) hm',
    ae_restrict_mem h.measurableSet_preimage] with y e1 e2 e3 hy
  rw [e1, e3, e2, jet_kel_comp (he.of_le (by norm_num)) (h.preimage.ne_of_mem hy), hjet y hy]
  rfl

/-- **`T⁻¹` maps `H10DomOff (I⁻¹Ω) S` into `H10DomOff Ω S`.** -/
theorem kelvinH1Inv_mem_H10DomOff (h : KelvinDom a R Ω) (hb : Bornology.IsBounded Ω)
    (hb' : Bornology.IsBounded (kelvin a R ⁻¹' Ω)) {S : Set E3} (hS : kelvin a R ⁻¹' S = S)
    (haS : a ∉ S) {w : H1Dom (kelvin a R ⁻¹' Ω)} (hw : w ∈ H10DomOff hb' S) :
    kelvinH1Inv h w ∈ H10DomOff hb S :=
  castH1_mem_H10DomOff _ hb
    (kelvinH1_mem_H10DomOff h.preimage hb' (isBounded_of_kelvinDom h.preimage.preimage) hS haS hw)

end Off

/-! ## Section 3 — Well-posedness, lifts and DtN data -/

section Data

variable {a : E3} {R : ℝ} {Ω : Set E3} {q : E3 → ℝ} {qL : Lp ℝ ∞ (μDom Ω)}
  {qKL : Lp ℝ ∞ (μDom (kelvin a R ⁻¹' Ω))}

/-- The forms agree on `T × T` when one argument is in `H¹₀`. -/
theorem schrodFormDom_kelvinH1_of_mem (h : KelvinDom a R Ω) (hqL : qL =ᵐ[μDom Ω] q)
    (hqKL : qKL =ᵐ[μDom (kelvin a R ⁻¹' Ω)] qKel a R q) (u : H1Dom Ω) {v : H1Dom Ω}
    (hv : v ∈ H10Dom h.hΩ) :
    schrodFormDom _ qKL (kelvinH1 h u) (kelvinH1 h v) = schrodFormDom Ω qL u v := by
  rw [schrodFormDom_kelvinH1 h hqL hqKL, gradDefect_eq_zero_of_mem_right h u hv, add_zero]

/-- Abstract transport of well-posedness along `T0 : H¹₀(Ω) → H¹₀(Ω')` with a right inverse,
when `B' (T0 u) (T0 v) = B u v`. -/
theorem isDomWellPosedForm_transport {Ω Ω' : Set E3} {hΩ : MeasurableSet Ω}
    {hΩ' : MeasurableSet Ω'} {B : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ}
    {B' : H1Dom Ω' →L[ℝ] H1Dom Ω' →L[ℝ] ℝ} (hsym : ∀ u v, B' u v = B' v u)
    (T0 : H10Dom hΩ →L[ℝ] H10Dom hΩ') (S0 : H10Dom hΩ' →L[ℝ] H10Dom hΩ)
    (hTS : ∀ w, T0 (S0 w) = w) (hform : ∀ u v, B' (T0 u).1 (T0 v).1 = B u.1 v.1)
    (hB : IsDomWellPosedForm hΩ B) : IsDomWellPosedForm hΩ' B' := by
  refine ⟨hsym, fun ℓ' => ?_⟩
  obtain ⟨w, hw, huniq⟩ := hB.2 (ℓ'.comp T0)
  refine ⟨T0 w, fun v' => ?_, fun w' hw' => ?_⟩
  · rw [← hTS v', hform]; exact hw (S0 v')
  · have hS : S0 w' = w := by
      refine huniq (S0 w') fun v => ?_
      rw [← hform, hTS]; exact hw' (T0 v)
    rw [← hS, hTS]

/-- **Well-posedness transports:** if `0` is not a Dirichlet eigenvalue of `-Δ + q` on `Ω`, it is
not one of `-Δ + q̃` on `I⁻¹Ω`. -/
theorem schrodWellPosedDom_kelvin (h : KelvinDom a R Ω) (hqL : qL =ᵐ[μDom Ω] q)
    (hqKL : qKL =ᵐ[μDom (kelvin a R ⁻¹' Ω)] qKel a R q) (hB : SchrodWellPosedDom h.hΩ qL) :
    SchrodWellPosedDom h.measurableSet_preimage qKL :=
  isDomWellPosedForm_transport (schrodFormDom_symm _ qKL)
    (((kelvinH1 h).comp (H10Dom h.hΩ).subtypeL).codRestrict _
      (fun u => kelvinH1_mem_H10Dom h u.2))
    (((kelvinH1Inv h).comp (H10Dom h.measurableSet_preimage).subtypeL).codRestrict _
      (fun w => kelvinH1Inv_mem_H10Dom h w.2))
    (fun w => Subtype.ext (kelvinH1_kelvinH1Inv h w.1))
    (fun u v => schrodFormDom_kelvinH1_of_mem h hqL hqKL u.1 v.2) hB

/-- **`T` commutes with the weak Dirichlet lift.** -/
theorem kelvinH1_lift (h : KelvinDom a R Ω) (hqL : qL =ᵐ[μDom Ω] q)
    (hqKL : qKL =ᵐ[μDom (kelvin a R ⁻¹' Ω)] qKel a R q) (hB : SchrodWellPosedDom h.hΩ qL)
    (hB' : SchrodWellPosedDom h.measurableSet_preimage qKL) (g : H1Dom Ω) :
    weakDirichletLiftDom hB' (kelvinH1 h g) = kelvinH1 h (weakDirichletLiftDom hB g) := by
  refine (weakDirichletLiftDom_unique hB' ?_ fun e' he' => ?_).symm
  · rw [← map_sub]; exact kelvinH1_mem_H10Dom h (weakDirichletLiftDom_sub_mem hB g)
  · rw [← kelvinH1_kelvinH1Inv h e',
      schrodFormDom_kelvinH1_of_mem h hqL hqKL _ (kelvinH1Inv_mem_H10Dom h he')]
    exact weakDirichletLiftDom_harmonic hB g _ (kelvinH1Inv_mem_H10Dom h he')

/-- **DtN data transport:** `⟨Λ_{q̃} T g, T k⟩ = ⟨Λ_q g, k⟩ + D(g, k)`, with `D` independent of
`q`. -/
theorem weakDtNPairingDom_kelvin (h : KelvinDom a R Ω) (hqL : qL =ᵐ[μDom Ω] q)
    (hqKL : qKL =ᵐ[μDom (kelvin a R ⁻¹' Ω)] qKel a R q) (hB : SchrodWellPosedDom h.hΩ qL)
    (hB' : SchrodWellPosedDom h.measurableSet_preimage qKL) (g k : H1Dom Ω) :
    weakDtNPairingDom hB' (kelvinH1 h g) (kelvinH1 h k) =
      weakDtNPairingDom hB g k + gradDefect h g k := by
  unfold weakDtNPairingDom
  rw [kelvinH1_lift h hqL hqKL hB hB', kelvinH1_lift h hqL hqKL hB hB',
    schrodFormDom_kelvinH1 h hqL hqKL]
  have e1 := gradDefect_sub_left h (weakDirichletLiftDom hB g) g (weakDirichletLiftDom hB k)
  rw [gradDefect_eq_zero_of_mem h (weakDirichletLiftDom_sub_mem hB g)] at e1
  have e2 := gradDefect_sub_left h (weakDirichletLiftDom hB k) k g
  rw [gradDefect_eq_zero_of_mem h (weakDirichletLiftDom_sub_mem hB k),
    gradDefect_comm h (weakDirichletLiftDom hB k) g, gradDefect_comm h k g] at e2
  linarith

/-- **Partial DtN data transport.** Equal DtN pairings on `H10DomOff Ω S` give equal DtN pairings
on `H10DomOff (I⁻¹Ω) S` for the transported potentials, when `I⁻¹ S = S` and `a ∉ S`. -/
theorem hasEqualWeakH1DtNDomOn_kelvin (h : KelvinDom a R Ω) (hb : Bornology.IsBounded Ω)
    (hb' : Bornology.IsBounded (kelvin a R ⁻¹' Ω)) {S : Set E3} (hS : kelvin a R ⁻¹' S = S)
    (haS : a ∉ S) {q₁ q₂ : E3 → ℝ} {q₁L q₂L : Lp ℝ ∞ (μDom Ω)}
    {q₁K q₂K : Lp ℝ ∞ (μDom (kelvin a R ⁻¹' Ω))} (h₁L : q₁L =ᵐ[μDom Ω] q₁)
    (h₂L : q₂L =ᵐ[μDom Ω] q₂) (h₁K : q₁K =ᵐ[μDom (kelvin a R ⁻¹' Ω)] qKel a R q₁)
    (h₂K : q₂K =ᵐ[μDom (kelvin a R ⁻¹' Ω)] qKel a R q₂)
    {hB₁ : SchrodWellPosedDom h.hΩ q₁L} {hB₂ : SchrodWellPosedDom h.hΩ q₂L}
    (hB₁' : SchrodWellPosedDom h.measurableSet_preimage q₁K)
    (hB₂' : SchrodWellPosedDom h.measurableSet_preimage q₂K)
    (hEq : HasEqualWeakH1DtNDomOn hB₁ hB₂ (H10DomOff hb S)) :
    HasEqualWeakH1DtNDomOn hB₁' hB₂' (H10DomOff hb' S) := by
  intro g' hg' k' hk'
  rw [← kelvinH1_kelvinH1Inv h g', ← kelvinH1_kelvinH1Inv h k',
    weakDtNPairingDom_kelvin h h₁L h₁K hB₁ hB₁', weakDtNPairingDom_kelvin h h₂L h₂K hB₂ hB₂',
    hEq _ (kelvinH1Inv_mem_H10DomOff h hb hb' hS haS hg') _
      (kelvinH1Inv_mem_H10DomOff h hb hb' hS haS hk')]

end Data

end MathlibExt.Analysis.Scattering.SphericalKelvinDataTransport3D
