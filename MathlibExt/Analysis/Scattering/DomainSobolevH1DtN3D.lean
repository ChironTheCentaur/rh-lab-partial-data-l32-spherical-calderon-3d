/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Weak `H¹` theory and the weak DtN pairing on a general bounded domain in `ℝ³` (`AH94`)

The box files (`BoxSobolevH1DtN3D`, `BoxSobolevH1DtNMeasurable3D`) build `H¹(Q_L)`, `H¹₀(Q_L)`,
the Dirichlet lift and the weak DtN pairing on the cube `Q_L` only. The tiny-patch line (`AH88N`,
the notched `AH90` data predicate, `AH91-F` rung 2) needs them on the notched cube
`Q_L \ B̄_ρ(c)` and on the Kelvin-glued domain `G`. This file does it once, for any set `Ω`.

## Definitions (the interface for the consumers)

* `μDom Ω = volume.restrict Ω`, `H1DomAmbient Ω = L²(Ω; ℝ⁴)` carrying `(u, ∂₀u, ∂₁u, ∂₂u)`.
* `IsDomTest Ω φ`: `φ` has compact support and `tsupport φ ⊆ Ω`.
* `H1Dom Ω`: tuples with `∫_Ω (u ∂_j φ + g_j φ) = 0` for every `C²` test `φ` with
  `IsDomTest Ω φ` (the distributional weak gradient on the open set `Ω`).
* `embH1Dom u hu hm`: a `C¹` function `u : ℝ³ → ℝ` with `jet4 u ∈ L²(Ω)` (`hm`), as an element
  of `H1Dom Ω`. `memLp_jet4_of_isBounded` gives `hm` for bounded `Ω`,
  `memLp_jet4_of_hasCompactSupport` for compactly supported `u`.
* `H10Dom Ω`: the closure of `{embH1Dom Ω e | e ∈ C², IsDomTest Ω e}` (zero trace on all of
  `∂Ω`).

## Results

* `h10Dom_poincare`: for `Ω ⊆ openCube3 L`, `‖u‖²_{L²(Ω)} ≤ (L²/12) ‖∇u‖²_{L²(Ω)}` on
  `H10Dom Ω`, by zero extension of each test to `H¹₀(Q_L)` (`embH1_mem_H10Box3`) and the box
  Poincaré inequality `h10_poincare_ineq`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D

open MeasureTheory Filter Topology Real Function
open scoped BigOperators RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D

/-! ## Section 1: `H¹(Ω)` and `H¹₀(Ω)` on an arbitrary set `Ω ⊆ ℝ³` -/

/-- Restricted Lebesgue measure on `Ω`. -/
noncomputable abbrev μDom (Ω : Set R3) : Measure R3 := volume.restrict Ω

/-- Ambient `L²(Ω; ℝ⁴)` carrying `(u, ∂₀u, ∂₁u, ∂₂u)`. -/
noncomputable abbrev H1DomAmbient (Ω : Set R3) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μDom Ω)

/-- Test functions on `Ω`: compact support inside `Ω`. -/
def IsDomTest (Ω : Set R3) (φ : R3 → ℝ) : Prop := HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- The open cube `(-L/2, L/2)³`, in the coordinates `⟪b3 j, x⟫ = x j`. -/
def openCube3 (L : ℝ) : Set R3 := {x | ∀ j : Fin 3, -L / 2 < x j ∧ x j < L / 2}

theorem isOpen_openCube3 (L : ℝ) : IsOpen (openCube3 L) := by
  have : openCube3 L = ⋂ j : Fin 3, ({x : R3 | -L / 2 < x j} ∩ {x : R3 | x j < L / 2}) := by
    ext x; simp [openCube3]
  rw [this]
  refine isOpen_iInter_of_finite fun j => IsOpen.inter ?_ ?_
  · exact isOpen_lt continuous_const (by fun_prop)
  · exact isOpen_lt (by fun_prop) continuous_const

theorem openCube3_subset_boxSetND (L : ℝ) : openCube3 L ⊆ boxSetND b3 L := by
  intro x hx j
  have hj : ⟪b3 j, x⟫ = x j := by
    simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [hj]
  exact ⟨(hx j).1, (hx j).2.le⟩

/-- The gradient part of `jet4 u` vanishes off `tsupport u`. -/
lemma gradVec_eq_zero_of_notMem_tsupport {u : R3 → ℝ} {x : R3} (hx : x ∉ tsupport u)
    (j : Fin 3) : gradVec u x j = 0 := by
  have h : fderiv ℝ u x = 0 := by
    by_contra hne
    exact hx (support_fderiv_subset (𝕜 := ℝ) hne)
  simp [gradVec, h]

lemma jet4_eq_zero_of_notMem_tsupport {u : R3 → ℝ} {x : R3} (hx : x ∉ tsupport u) :
    jet4 u x = 0 := by
  have hu : u x = 0 := image_eq_zero_of_notMem_tsupport hx
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [jet4, hu]
  · simp [jet4, gradVec_eq_zero_of_notMem_tsupport hx j]

lemma ibpTestVec_eq_zero_of_notMem_tsupport {φ : R3 → ℝ} {x : R3} (hx : x ∉ tsupport φ)
    (j : Fin 3) : ibpTestVec φ j x = 0 := by
  have hφ : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  ext k
  simp [ibpTestVec, hφ, gradVec_eq_zero_of_notMem_tsupport hx j]

lemma hasCompactSupport_ibpTestVec {φ : R3 → ℝ} (hc : HasCompactSupport φ) (j : Fin 3) :
    HasCompactSupport (ibpTestVec φ j) :=
  hc.mono' fun x hx => by
    by_contra h
    exact hx (ibpTestVec_eq_zero_of_notMem_tsupport h j)

lemma hasCompactSupport_jet4 {u : R3 → ℝ} (hc : HasCompactSupport u) :
    HasCompactSupport (jet4 u) :=
  hc.mono' fun x hx => by
    by_contra h
    exact hx (jet4_eq_zero_of_notMem_tsupport h)

/-- `L²(Ω; ℝ⁴)` element of the integration-by-parts test `(∂_j φ, φ e_j)`. -/
noncomputable def ibpTestLpDom (Ω : Set R3) (φ : R3 → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (j : Fin 3) : H1DomAmbient Ω :=
  ((continuous_ibpTestVec hφ j).memLp_of_hasCompactSupport
    (μ := μDom Ω) (hasCompactSupport_ibpTestVec hc j)).toLp (ibpTestVec φ j)

/-- **`H¹(Ω)`:** `L²(Ω; ℝ⁴)` tuples `(u, g₀, g₁, g₂)` with `∫_Ω (u ∂_j φ + g_j φ) = 0` for every
`C²` test `φ` compactly supported in `Ω` and every axis `j`. -/
def H1Dom (Ω : Set R3) : Submodule ℝ (H1DomAmbient Ω) where
  carrier := { U : H1DomAmbient Ω |
    ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ) (hT : IsDomTest Ω φ) (j : Fin 3),
      ⟪U, ibpTestLpDom Ω φ (hφ.of_le (by norm_num)) hT.1 j⟫ = 0 }
  add_mem' {U V} hU hV φ hφ hT j := by
    rw [inner_add_left, hU φ hφ hT j, hV φ hφ hT j, add_zero]
  zero_mem' φ hφ hT j := by simp
  smul_mem' c {U} hU φ hφ hT j := by
    rw [inner_smul_left, hU φ hφ hT j, mul_zero]

theorem isClosed_H1Dom (Ω : Set R3) : IsClosed (H1Dom Ω : Set (H1DomAmbient Ω)) := by
  have hset : (H1Dom Ω : Set (H1DomAmbient Ω)) =
      ⋂ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ) (hT : IsDomTest Ω φ) (j : Fin 3),
        { U : H1DomAmbient Ω | ⟪U, ibpTestLpDom Ω φ (hφ.of_le (by norm_num)) hT.1 j⟫ = 0 } := by
    ext U; simp [H1Dom]
  rw [hset]
  refine isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun _ =>
    isClosed_iInter fun j => ?_
  exact isClosed_eq (continuous_id.inner continuous_const) continuous_const

instance completeSpace_H1Dom (Ω : Set R3) : CompleteSpace (H1Dom Ω) :=
  (isClosed_H1Dom Ω).completeSpace_coe

private lemma inner_jet4_ibpTestVec_dom (u φ : R3 → ℝ) (j : Fin 3) (x : R3) :
    ⟪jet4 u x, ibpTestVec φ j x⟫ = u x * gradVec φ x j + gradVec u x j * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four, jet4, ibpTestVec,
    WithLp.ofLp_toLp, h1, h2, h3, Fin.cases_zero, Fin.cases_succ]
  fin_cases j <;> simp [Fin.succ] <;> ring

/-- Integration by parts on `ℝ³` against a compactly supported test: the integrand
`u ∂_j φ + ∂_j u φ` integrates to zero over any `Ω ⊇ tsupport φ`. -/
theorem integral_ibp_dom_eq_zero {Ω : Set R3} {u φ : R3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ) (hT : IsDomTest Ω φ) (j : Fin 3) :
    ∫ x in Ω, (u x * gradVec φ x j + gradVec u x j * φ x) = 0 := by
  have hzero : ∀ x ∉ Ω, u x * gradVec φ x j + gradVec u x j * φ x = 0 := fun x hx => by
    have hx' : x ∉ tsupport φ := fun h => hx (hT.2 h)
    rw [gradVec_eq_zero_of_notMem_tsupport hx' j, image_eq_zero_of_notMem_tsupport hx']
    ring
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  set v : R3 := EuclideanSpace.single j (1 : ℝ)
  have hgv : ∀ w : R3 → ℝ, ∀ x, gradVec w x j = fderiv ℝ w x v := fun _ _ => rfl
  simp only [hgv]
  have hcφ := hT.1
  have hdu : Continuous fun x => fderiv ℝ u x v :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdφ : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable (fun x => fderiv ℝ u x v * φ x) :=
    (hdu.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have i2 : Integrable (fun x => u x * fderiv ℝ φ x v) :=
    (hu.continuous.mul hdφ).integrable_of_hasCompactSupport
      (((HasCompactSupport.fderiv ℝ hcφ).comp_left (g := fun T : R3 →L[ℝ] ℝ => T v)
        (by simp)).mul_left)
  have i3 : Integrable (fun x => u x * φ x) :=
    (hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) i1 i2 i3
    (fun x _ => hu.differentiable one_ne_zero x) (fun x _ => hφ.differentiable one_ne_zero x)
  rw [integral_add i2 i1, hibp]
  ring

/-- `jet4 u ∈ L²(Ω)` for a `C¹` function `u` on a bounded set `Ω`. -/
theorem memLp_jet4_of_isBounded {Ω : Set R3} (hΩ : Bornology.IsBounded Ω) {u : R3 → ℝ}
    (hu : ContDiff ℝ 1 u) : MemLp (jet4 u) 2 (μDom Ω) := by
  have hK : IsCompact (closure Ω) := hΩ.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_jet4 hu).continuousOn
  have : IsFiniteMeasure (μDom Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  refine MemLp.of_bound (continuous_jet4 hu).aestronglyMeasurable C ?_
  exact ae_restrict_of_ae_restrict_of_subset subset_closure
    (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC)

/-- `jet4 u ∈ L²(Ω)` for a compactly supported `C¹` function `u`. -/
theorem memLp_jet4_of_hasCompactSupport (Ω : Set R3) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) : MemLp (jet4 u) 2 (μDom Ω) :=
  (continuous_jet4 hu).memLp_of_hasCompactSupport (hasCompactSupport_jet4 hc)

/-- A `C¹` function `u` with `jet4 u ∈ L²(Ω)`, as an element of `H1Dom Ω`. -/
noncomputable def embH1Dom {Ω : Set R3} (u : R3 → ℝ)
    (hu : ContDiff ℝ 1 u) (hm : MemLp (jet4 u) 2 (μDom Ω)) : H1Dom Ω :=
  ⟨hm.toLp (jet4 u), by
    intro φ hφ hT j
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x => ⟪(hm.toLp (jet4 u)) x,
        (ibpTestLpDom Ω φ (hφ.of_le (by norm_num)) hT.1 j) x⟫) =ᵐ[μDom Ω]
        (fun x => u x * gradVec φ x j + gradVec u x j * φ x) := by
      filter_upwards [hm.coeFn_toLp,
        ((continuous_ibpTestVec (hφ.of_le (by norm_num)) j).memLp_of_hasCompactSupport
          (μ := μDom Ω) (hasCompactSupport_ibpTestVec hT.1 j)).coeFn_toLp] with x hx1 hx2
      dsimp only [ibpTestLpDom]
      rw [hx1, hx2, inner_jet4_ibpTestVec_dom]
    rw [integral_congr_ae hae]
    exact integral_ibp_dom_eq_zero hu (hφ.of_le (by norm_num)) hT j⟩

private lemma jet4_add_dom {u v : R3 → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (x : R3) : jet4 (u + v) x = jet4 u x + jet4 v x := by
  ext k
  refine Fin.cases (by simp [jet4]) (fun j => ?_) k
  have h1 := (hu.differentiable one_ne_zero x).hasFDerivAt
  have h2 := (hv.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (u + v) x (EuclideanSpace.single j 1) =
    fderiv ℝ u x (EuclideanSpace.single j 1) + fderiv ℝ v x (EuclideanSpace.single j 1)
  rw [(h1.add h2).fderiv, h1.fderiv, h2.fderiv]; rfl

private lemma jet4_smul_dom (c : ℝ) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (x : R3) :
    jet4 (c • u) x = c • jet4 u x := by
  ext k
  refine Fin.cases (by simp [jet4]) (fun j => ?_) k
  have h1 := (hu.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (c • u) x (EuclideanSpace.single j 1) =
    c * fderiv ℝ u x (EuclideanSpace.single j 1)
  rw [(h1.const_smul c).fderiv, h1.fderiv]; rfl

theorem embH1Dom_add {Ω : Set R3} {u v : R3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hmu : MemLp (jet4 u) 2 (μDom Ω))
    (hmv : MemLp (jet4 v) 2 (μDom Ω)) (hmuv : MemLp (jet4 (u + v)) 2 (μDom Ω)) :
    embH1Dom (u + v) (hu.add hv) hmuv = embH1Dom u hu hmu + embH1Dom v hv hmv := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hmuv.coeFn_toLp, Lp.coeFn_add (embH1Dom u hu hmu).1 (embH1Dom v hv hmv).1,
    hmu.coeFn_toLp, hmv.coeFn_toLp] with x h1 h2 h3 h4
  change hmuv.toLp _ x = ((embH1Dom u hu hmu).1 + (embH1Dom v hv hmv).1) x
  rw [h1, h2, Pi.add_apply]
  change jet4 (u + v) x = hmu.toLp (jet4 u) x + hmv.toLp (jet4 v) x
  rw [h3, h4, jet4_add_dom hu hv x]

theorem embH1Dom_smul {Ω : Set R3} (c : ℝ) {u : R3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hmu : MemLp (jet4 u) 2 (μDom Ω))
    (hmcu : MemLp (jet4 (c • u)) 2 (μDom Ω)) :
    embH1Dom (c • u) (hu.const_smul c) hmcu = c • embH1Dom u hu hmu := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hmcu.coeFn_toLp, Lp.coeFn_smul c (embH1Dom u hu hmu).1,
    hmu.coeFn_toLp] with x h1 h2 h3
  change hmcu.toLp _ x = (c • (embH1Dom u hu hmu).1) x
  rw [h1, h2, Pi.smul_apply]
  change jet4 (c • u) x = c • hmu.toLp (jet4 u) x
  rw [h3, jet4_smul_dom c hu x]

theorem embH1Dom_zero {Ω : Set R3}
    (hm : MemLp (jet4 (0 : R3 → ℝ)) 2 (μDom Ω)) :
    embH1Dom (0 : R3 → ℝ) contDiff_const hm = 0 := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hm.coeFn_toLp, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 4)) 2 (μDom Ω)]
    with x h1 h2
  change hm.toLp _ x = (0 : H1DomAmbient Ω) x
  rw [h1, h2]
  exact jet4_eq_zero_of_notMem_tsupport (by simp)

/-- Pre-Hilbert subspace of `C²` test functions on `Ω`, embedded in `H1Dom Ω`. -/
def h10PreDom (Ω : Set R3) : Submodule ℝ (H1Dom Ω) where
  carrier := { U : H1Dom Ω |
    ∃ (e : R3 → ℝ) (he : ContDiff ℝ 2 e) (hT : IsDomTest Ω e),
      U = embH1Dom e (he.of_le (by norm_num))
        (memLp_jet4_of_hasCompactSupport Ω (he.of_le (by norm_num)) hT.1) }
  zero_mem' := ⟨0, contDiff_const, ⟨HasCompactSupport.zero, by simp⟩,
    (embH1Dom_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨e₁, he₁, hT₁, rfl⟩ ⟨e₂, he₂, hT₂, rfl⟩
    exact ⟨e₁ + e₂, he₁.add he₂, ⟨hT₁.1.add hT₂.1,
      (tsupport_add e₁ e₂).trans (Set.union_subset hT₁.2 hT₂.2)⟩, (embH1Dom_add _ _ _ _ _).symm⟩
  smul_mem' := by
    rintro c _ ⟨e, he, hT, rfl⟩
    exact ⟨c • e, he.const_smul c,
      ⟨hT.1.smul_left, (closure_mono (Function.support_const_smul_subset c e)).trans hT.2⟩,
      (embH1Dom_smul c _ _ _).symm⟩

/-- **`H¹₀(Ω)`:** the closure in `H¹(Ω)` of the `C²` functions compactly supported in `Ω`.
The measurability argument is carried only so that every consumer names one domain datum. -/
noncomputable def H10Dom {Ω : Set R3} (_hΩ : MeasurableSet Ω) : Submodule ℝ (H1Dom Ω) :=
  (h10PreDom Ω).topologicalClosure

noncomputable instance normedAddCommGroup_H1Dom (Ω : Set R3) : NormedAddCommGroup (H1Dom Ω) :=
  Submodule.normedAddCommGroup (H1Dom Ω)

noncomputable instance innerProductSpace_H1Dom (Ω : Set R3) : InnerProductSpace ℝ (H1Dom Ω) :=
  Submodule.innerProductSpace (H1Dom Ω)

noncomputable instance normedSpace_H1Dom (Ω : Set R3) : NormedSpace ℝ (H1Dom Ω) :=
  InnerProductSpace.toNormedSpace

noncomputable instance normedAddCommGroup_H10Dom {Ω : Set R3} (hΩ : MeasurableSet Ω) :
    NormedAddCommGroup (H10Dom hΩ) :=
  Submodule.normedAddCommGroup (H10Dom hΩ)

noncomputable instance innerProductSpace_H10Dom {Ω : Set R3} (hΩ : MeasurableSet Ω) :
    InnerProductSpace ℝ (H10Dom hΩ) :=
  Submodule.innerProductSpace (H10Dom hΩ)

theorem isClosed_H10Dom {Ω : Set R3} (hΩ : MeasurableSet Ω) :
    IsClosed (H10Dom hΩ : Set (H1Dom Ω)) :=
  Submodule.isClosed_topologicalClosure _

instance completeSpace_H10Dom {Ω : Set R3} (hΩ : MeasurableSet Ω) :
    CompleteSpace (H10Dom hΩ) :=
  (isClosed_H10Dom hΩ).completeSpace_coe

/-- Every `C²` test function on `Ω` lies in `H10Dom`. -/
theorem embH1Dom_mem_H10Dom {Ω : Set R3} (hΩ : MeasurableSet Ω) {e : R3 → ℝ}
    (he : ContDiff ℝ 2 e) (hT : IsDomTest Ω e) (hm : MemLp (jet4 e) 2 (μDom Ω)) :
    embH1Dom e (he.of_le (by norm_num)) hm ∈ H10Dom hΩ :=
  Submodule.le_topologicalClosure _ ⟨e, he, hT, rfl⟩

/-- Density induction on `H10Dom`: a closed property of the `C²` tests holds on `H10Dom`. -/
theorem H10Dom_closed_prop {Ω : Set R3} (hΩ : MeasurableSet Ω) {P : H1Dom Ω → Prop}
    (hclosed : IsClosed { u : H1Dom Ω | P u })
    (hpre : ∀ (e : R3 → ℝ) (he : ContDiff ℝ 2 e) (hT : IsDomTest Ω e),
      P (embH1Dom e (he.of_le (by norm_num))
        (memLp_jet4_of_hasCompactSupport Ω (he.of_le (by norm_num)) hT.1))) :
    ∀ u ∈ H10Dom hΩ, P u := by
  have hsub : (h10PreDom Ω : Set (H1Dom Ω)) ⊆ { u : H1Dom Ω | P u } := by
    rintro _ ⟨e, he, hT, rfl⟩
    exact hpre e he hT
  exact fun u hu => closure_minimal hsub hclosed hu

/-! ## Section 2: Value and gradient components, the Poincaré inequality on `H¹₀(Ω)` -/

/-- Value `L²(Ω)` component. -/
noncomputable def h1ValLpDom (Ω : Set R3) : H1Dom Ω →L[ℝ] Lp ℝ 2 (μDom Ω) :=
  (valProjCLM.compLpL 2 (μDom Ω)).comp (H1Dom Ω).subtypeL

/-- Weak gradient `L²(Ω; ℝ³)` component. -/
noncomputable def h1GradLpDom (Ω : Set R3) :
    H1Dom Ω →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (μDom Ω) :=
  (gradProjCLM.compLpL 2 (μDom Ω)).comp (H1Dom Ω).subtypeL

/-- `‖u‖²_{L²(Ω)}`. -/
noncomputable def h1ValNormSqDom (Ω : Set R3) (u : H1Dom Ω) : ℝ := ‖h1ValLpDom Ω u‖ ^ 2

/-- `‖∇u‖²_{L²(Ω)}`. -/
noncomputable def h1GradNormSqDom (Ω : Set R3) (u : H1Dom Ω) : ℝ := ‖h1GradLpDom Ω u‖ ^ 2

theorem continuous_h1ValNormSqDom (Ω : Set R3) : Continuous (h1ValNormSqDom Ω) :=
  ((h1ValLpDom Ω).continuous.norm).pow 2

theorem continuous_h1GradNormSqDom (Ω : Set R3) : Continuous (h1GradNormSqDom Ω) :=
  ((h1GradLpDom Ω).continuous.norm).pow 2

theorem integrable_val_sq_dom (Ω : Set R3) (u : H1Dom Ω) :
    Integrable (fun x => ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2) (μDom Ω) := by
  have h1 := L2.integrable_inner (𝕜 := ℝ) (h1ValLpDom Ω u) (h1ValLpDom Ω u)
  refine h1.congr ?_
  filter_upwards [valProjCLM.coeFn_compLp u.1] with x hx
  change inner ℝ ((valProjCLM.compLp u.1) x) ((valProjCLM.compLp u.1) x) = _
  rw [hx]; simp [valProjCLM, sq]

theorem integrable_grad_sq_dom (Ω : Set R3) (u : H1Dom Ω) :
    Integrable (fun x => ∑ i : Fin 3, ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2)
      (μDom Ω) := by
  have h1 := L2.integrable_inner (𝕜 := ℝ) (h1GradLpDom Ω u) (h1GradLpDom Ω u)
  refine h1.congr ?_
  filter_upwards [gradProjCLM.coeFn_compLp u.1] with x hx
  change inner ℝ ((gradProjCLM.compLp u.1) x) ((gradProjCLM.compLp u.1) x) = _
  rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [gradProjCLM, Real.norm_eq_abs, sq_abs]

theorem h1ValNormSqDom_eq_integral (Ω : Set R3) (u : H1Dom Ω) :
    h1ValNormSqDom Ω u = ∫ x, ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 ∂(μDom Ω) := by
  unfold h1ValNormSqDom
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [valProjCLM.coeFn_compLp u.1] with x hx
  change inner ℝ ((valProjCLM.compLp u.1) x) ((valProjCLM.compLp u.1) x) = _
  rw [hx]
  simp [valProjCLM, sq]

theorem h1GradNormSqDom_eq_integral (Ω : Set R3) (u : H1Dom Ω) :
    h1GradNormSqDom Ω u =
      ∫ x, ∑ i : Fin 3, ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2 ∂(μDom Ω) := by
  unfold h1GradNormSqDom
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gradProjCLM.coeFn_compLp u.1] with x hx
  change inner ℝ ((gradProjCLM.compLp u.1) x) ((gradProjCLM.compLp u.1) x) = _
  rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [gradProjCLM, Real.norm_eq_abs, sq_abs]

/-- `‖u‖²_{H¹(Ω)} = ‖u‖²_{L²(Ω)} + ‖∇u‖²_{L²(Ω)}`. -/
theorem h1Dom_norm_sq_eq (Ω : Set R3) (u : H1Dom Ω) :
    ‖u‖ ^ 2 = h1ValNormSqDom Ω u + h1GradNormSqDom Ω u := by
  have hnorm : ‖u‖ ^ 2 = ∫ x, ‖(u.1 x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ∂(μDom Ω) := by
    change ‖u.1‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)
  rw [hnorm, h1ValNormSqDom_eq_integral, h1GradNormSqDom_eq_integral,
    ← integral_add (integrable_val_sq_dom Ω u) (integrable_grad_sq_dom Ω u)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [Real.norm_eq_abs, sq_abs]

theorem h1GradNormSqDom_le (Ω : Set R3) (u : H1Dom Ω) : h1GradNormSqDom Ω u ≤ ‖u‖ ^ 2 := by
  rw [h1Dom_norm_sq_eq]; unfold h1ValNormSqDom; linarith [sq_nonneg ‖h1ValLpDom Ω u‖]

theorem h1ValNormSqDom_le (Ω : Set R3) (u : H1Dom Ω) : h1ValNormSqDom Ω u ≤ ‖u‖ ^ 2 := by
  rw [h1Dom_norm_sq_eq]; unfold h1GradNormSqDom; linarith [sq_nonneg ‖h1GradLpDom Ω u‖]

theorem h1ValNormSqDom_embH1Dom {Ω : Set R3} {u : R3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hm : MemLp (jet4 u) 2 (μDom Ω)) :
    h1ValNormSqDom Ω (embH1Dom u hu hm) = ∫ x in Ω, (u x) ^ 2 := by
  rw [h1ValNormSqDom_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  change (hm.toLp (jet4 u) x 0) ^ 2 = _
  rw [hx]; simp [jet4]

theorem h1GradNormSqDom_embH1Dom {Ω : Set R3} {u : R3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hm : MemLp (jet4 u) 2 (μDom Ω)) :
    h1GradNormSqDom Ω (embH1Dom u hu hm) = ∫ x in Ω, ∑ i : Fin 3, (gradVec u x i) ^ 2 := by
  rw [h1GradNormSqDom_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with x hx
  change (∑ i : Fin 3, (hm.toLp (jet4 u) x i.succ) ^ 2) = _
  rw [hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [jet4]

/-- **Zero extension of a test to the cube:** a `C²` test on `Ω ⊆ (-L/2, L/2)³` vanishes on
`∂Q_L`, so it is an `H¹₀(Q_L)` test (`embH1_mem_H10Box3`). -/
theorem vanishesBoxBdryR_of_isDomTest {Ω : Set R3} {L : ℝ} (hΩL : Ω ⊆ openCube3 L)
    {e : R3 → ℝ} (hT : IsDomTest Ω e) : VanishesBoxBdryR L e := by
  intro j y _
  have hcoord : ∀ t, (boxPoint b3 j t y) j = t := fun t => by
    simp [boxPoint, boxCoordEquiv_apply, b3, EuclideanSpace.basisFun, LinearIsometryEquiv.refl,
      LinearIsometryEquiv.symm]
  have hout : ∀ t, (t = L / 2 ∨ t = -L / 2) → boxPoint b3 j t y ∉ tsupport e := by
    intro t ht hmem
    have hc := (hΩL (hT.2 hmem)) j
    rw [hcoord] at hc
    rcases ht with rfl | rfl <;> linarith [hc.1, hc.2]
  exact ⟨image_eq_zero_of_notMem_tsupport (hout _ (Or.inl rfl)),
    image_eq_zero_of_notMem_tsupport (hout _ (Or.inr rfl))⟩

/-- **Poincaré inequality on `H¹₀(Ω)`:** for `Ω ⊆ (-L/2, L/2)³`,
`‖u‖²_{L²(Ω)} ≤ (L²/12) ‖∇u‖²_{L²(Ω)}` for every `u ∈ H¹₀(Ω)`. The constant is the cube's,
by zero extension of each test function. -/
theorem h10Dom_poincare {Ω : Set R3} (hΩ : MeasurableSet Ω) {L : ℝ} (hL : 0 < L)
    (hΩL : Ω ⊆ openCube3 L) {u : H1Dom Ω} (hu : u ∈ H10Dom hΩ) :
    h1ValNormSqDom Ω u ≤ (L ^ 2 / 12) * h1GradNormSqDom Ω u := by
  refine H10Dom_closed_prop hΩ (isClosed_le (continuous_h1ValNormSqDom Ω)
    (continuous_const.mul (continuous_h1GradNormSqDom Ω))) (fun e he hT => ?_) u hu
  change h1ValNormSqDom Ω (embH1Dom e _ _) ≤ (L ^ 2 / 12) * h1GradNormSqDom Ω (embH1Dom e _ _)
  rw [h1ValNormSqDom_embH1Dom, h1GradNormSqDom_embH1Dom]
  have hb := vanishesBoxBdryR_of_isDomTest hΩL hT
  have hbox := h10_poincare_ineq hL (embH1_mem_H10Box3 hL he hb)
  rw [h1ValNormSq_embH1, h1GradNormSq_embH1] at hbox
  have hΩB : Ω ⊆ boxSetND b3 L := hΩL.trans (openCube3_subset_boxSetND L)
  have hsame : ∀ F : R3 → ℝ, (∀ x ∉ tsupport e, F x = 0) →
      ∫ x in Ω, F x = ∫ x in boxSetND b3 L, F x := fun F hF => by
    have h1 : ∀ x ∉ Ω, F x = 0 := fun x hx => hF x fun h => hx (hT.2 h)
    have h2 : ∀ x ∉ boxSetND b3 L, F x = 0 := fun x hx => hF x fun h => hx (hΩB (hT.2 h))
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
      setIntegral_eq_integral_of_forall_compl_eq_zero h2]
  rw [hsame (fun x => (e x) ^ 2) (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]),
    hsame (fun x => ∑ i : Fin 3, (gradVec e x i) ^ 2) (fun x hx => by
      simp [gradVec_eq_zero_of_notMem_tsupport hx])]
  exact hbox

/-- `H¹(Ω)` norm coercivity from the gradient seminorm on `H¹₀(Ω)`. -/
theorem h10Dom_norm_sq_le_grad {Ω : Set R3} (hΩ : MeasurableSet Ω) {L : ℝ} (hL : 0 < L)
    (hΩL : Ω ⊆ openCube3 L) {u : H1Dom Ω} (hu : u ∈ H10Dom hΩ) :
    ‖u‖ ^ 2 ≤ (1 + L ^ 2 / 12) * h1GradNormSqDom Ω u := by
  rw [h1Dom_norm_sq_eq]
  linarith [h10Dom_poincare hΩ hL hΩL hu]

/-! ## Section 3: Dirichlet lift and weak DtN pairing for any symmetric coercive form

`B : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ` is any bounded bilinear form (conductivity, Schrödinger,
...). `IsDomCoerciveForm hΩ B` asks that `B` be symmetric and coercive on `H¹₀(Ω)`. -/

/-- `B` is symmetric, and coercive on `H¹₀(Ω)` with some constant `α > 0`. -/
def IsDomCoerciveForm {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (B : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ) : Prop :=
  (∀ u v : H1Dom Ω, B u v = B v u) ∧
    ∃ α : ℝ, 0 < α ∧ ∀ u ∈ H10Dom hΩ, α * ‖u‖ ^ 2 ≤ B u u

/-- `B` is symmetric and the Dirichlet problem on `H¹₀(Ω)` is well posed: for every bounded
functional `ℓ` on `H¹₀(Ω)` there is a unique `w ∈ H¹₀(Ω)` with `B w v = ℓ v` for all
`v ∈ H¹₀(Ω)`. This is "`0` is not a Dirichlet eigenvalue" in the form the lift needs; it does
not need coercivity (`IsDomCoerciveForm.wellPosed`). -/
def IsDomWellPosedForm {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (B : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ) : Prop :=
  (∀ u v : H1Dom Ω, B u v = B v u) ∧
    ∀ ℓ : StrongDual ℝ (H10Dom hΩ), ∃! w : H10Dom hΩ, ∀ v : H10Dom hΩ, B w.1 v.1 = ℓ v

/-- **Lax–Milgram:** a symmetric form coercive on `H¹₀(Ω)` gives a well-posed Dirichlet
problem. -/
theorem IsDomCoerciveForm.wellPosed {Ω : Set R3} {hΩ : MeasurableSet Ω}
    {B : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ} (hB : IsDomCoerciveForm hΩ B) :
    IsDomWellPosedForm hΩ B := by
  obtain ⟨hsym, α, hα, hcoerc⟩ := hB
  refine ⟨hsym, fun ℓ => ?_⟩
  let ι : H10Dom hΩ →L[ℝ] H1Dom Ω := (H10Dom hΩ).subtypeL
  let B₀ : H10Dom hΩ →L[ℝ] H10Dom hΩ →L[ℝ] ℝ := (B.comp ι).flip.comp ι |>.flip
  have hB₀ : ∀ u v : H10Dom hΩ, B₀ u v = B u.1 v.1 := fun _ _ => rfl
  have hM : 0 < ‖B‖ + 1 := by positivity
  have hbd : ∀ u v : H10Dom hΩ, |B₀ u v| ≤ (‖B‖ + 1) * ‖u‖ * ‖v‖ := fun u v => by
    rw [hB₀, ← Real.norm_eq_abs]
    calc ‖B u.1 v.1‖ ≤ ‖B‖ * ‖u.1‖ * ‖v.1‖ := B.le_opNorm₂ u.1 v.1
      _ ≤ (‖B‖ + 1) * ‖u‖ * ‖v‖ := by
        change _ ≤ _ * ‖u.1‖ * ‖v.1‖
        gcongr; linarith
  have hco : ∀ u : H10Dom hΩ, α * ‖u‖ ^ 2 ≤ B₀ u u := fun u => hcoerc u.1 u.2
  exact hilbert_lax_milgram_exists_unique hα hM B₀ hbd hco ℓ

/-- **Existence and uniqueness of the weak Dirichlet lift on `Ω`:** for every `g ∈ H¹(Ω)` there
is a unique `u ∈ H¹(Ω)` with `u - g ∈ H¹₀(Ω)` and `B u e = 0` for every `e ∈ H¹₀(Ω)`. -/
theorem exists_unique_weakDirichletLiftDom {Ω : Set R3} {hΩ : MeasurableSet Ω}
    {B : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ} (hB : IsDomWellPosedForm hΩ B) (g : H1Dom Ω) :
    ∃! u : H1Dom Ω, u - g ∈ H10Dom hΩ ∧ ∀ e ∈ H10Dom hΩ, B u e = 0 := by
  let ι : H10Dom hΩ →L[ℝ] H1Dom Ω := (H10Dom hΩ).subtypeL
  let ℓ : StrongDual ℝ (H10Dom hΩ) := -((B g).comp ι)
  have hℓ : ∀ v : H10Dom hΩ, ℓ v = -B g v.1 := fun _ => rfl
  obtain ⟨w, hw, hw_uniq⟩ := hB.2 ℓ
  refine ⟨g + w.1, ⟨by simp, fun e he => ?_⟩, ?_⟩
  · have := hw ⟨e, he⟩
    rw [hℓ] at this
    rw [map_add, add_apply]
    change B g e + B w.1 e = 0
    linarith
  · rintro u ⟨hu_tr, hu_h⟩
    have hsol : ∀ v : H10Dom hΩ, B (⟨u - g, hu_tr⟩ : H10Dom hΩ).1 v.1 = ℓ v := fun v => by
      rw [hℓ]
      change B (u - g) v.1 = _
      rw [map_sub, sub_apply, hu_h v.1 v.2]; ring
    have heq := hw_uniq ⟨u - g, hu_tr⟩ hsol
    have hval : u - g = w.1 := congrArg Subtype.val heq
    rw [← hval]; abel

/-- The weak Dirichlet lift `u_g ∈ g + H¹₀(Ω)` of `g ∈ H¹(Ω)` for the form `B`. -/
noncomputable def weakDirichletLiftDom {Ω : Set R3} {hΩ : MeasurableSet Ω}
    {B : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ} (hB : IsDomWellPosedForm hΩ B) (g : H1Dom Ω) :
    H1Dom Ω :=
  (exists_unique_weakDirichletLiftDom hB g).choose

section Lift

variable {Ω : Set R3} {hΩ : MeasurableSet Ω} {B : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ}

theorem weakDirichletLiftDom_sub_mem (hB : IsDomWellPosedForm hΩ B) (g : H1Dom Ω) :
    weakDirichletLiftDom hB g - g ∈ H10Dom hΩ :=
  (exists_unique_weakDirichletLiftDom hB g).choose_spec.1.1

theorem weakDirichletLiftDom_harmonic (hB : IsDomWellPosedForm hΩ B) (g : H1Dom Ω) :
    ∀ e ∈ H10Dom hΩ, B (weakDirichletLiftDom hB g) e = 0 :=
  (exists_unique_weakDirichletLiftDom hB g).choose_spec.1.2

theorem weakDirichletLiftDom_unique (hB : IsDomWellPosedForm hΩ B) {g u : H1Dom Ω}
    (htr : u - g ∈ H10Dom hΩ) (hharm : ∀ e ∈ H10Dom hΩ, B u e = 0) :
    u = weakDirichletLiftDom hB g :=
  (exists_unique_weakDirichletLiftDom hB g).choose_spec.2 u ⟨htr, hharm⟩

/-- A weak `B`-solution is its own Dirichlet lift. -/
theorem weakDirichletLiftDom_eq_self (hB : IsDomWellPosedForm hΩ B) {u : H1Dom Ω}
    (hharm : ∀ e ∈ H10Dom hΩ, B u e = 0) : weakDirichletLiftDom hB u = u :=
  (weakDirichletLiftDom_unique hB (by simp) hharm).symm

theorem weakDirichletLiftDom_congr_trace (hB : IsDomWellPosedForm hΩ B) {g₁ g₂ : H1Dom Ω}
    (htr : g₁ - g₂ ∈ H10Dom hΩ) :
    weakDirichletLiftDom hB g₁ = weakDirichletLiftDom hB g₂ := by
  refine weakDirichletLiftDom_unique hB ?_ (weakDirichletLiftDom_harmonic hB g₁)
  have hsplit : weakDirichletLiftDom hB g₁ - g₂ =
      (weakDirichletLiftDom hB g₁ - g₁) + (g₁ - g₂) := by abel
  rw [hsplit]
  exact (H10Dom hΩ).add_mem (weakDirichletLiftDom_sub_mem hB g₁) htr

theorem weakDirichletLiftDom_add (hB : IsDomWellPosedForm hΩ B) (g₁ g₂ : H1Dom Ω) :
    weakDirichletLiftDom hB (g₁ + g₂) = weakDirichletLiftDom hB g₁ + weakDirichletLiftDom hB g₂ :=
  (weakDirichletLiftDom_unique hB (by
    have : weakDirichletLiftDom hB g₁ + weakDirichletLiftDom hB g₂ - (g₁ + g₂) =
        (weakDirichletLiftDom hB g₁ - g₁) + (weakDirichletLiftDom hB g₂ - g₂) := by abel
    rw [this]
    exact (H10Dom hΩ).add_mem (weakDirichletLiftDom_sub_mem hB g₁)
      (weakDirichletLiftDom_sub_mem hB g₂))
    fun e he => by
      rw [map_add, add_apply, weakDirichletLiftDom_harmonic hB g₁ e he,
        weakDirichletLiftDom_harmonic hB g₂ e he, add_zero]).symm

theorem weakDirichletLiftDom_smul (hB : IsDomWellPosedForm hΩ B) (c : ℝ) (g : H1Dom Ω) :
    weakDirichletLiftDom hB (c • g) = c • weakDirichletLiftDom hB g :=
  (weakDirichletLiftDom_unique hB (by
    have h := (H10Dom hΩ).smul_mem c (weakDirichletLiftDom_sub_mem hB g)
    rwa [smul_sub] at h)
    fun e he => by
      rw [map_smul, smul_apply, weakDirichletLiftDom_harmonic hB g e he,
        smul_zero]).symm

/-- **Weak DtN pairing on `Ω`:** `⟨Λ_B g, h⟩ := B(u_g, u_h)`. -/
noncomputable def weakDtNPairingDom (hB : IsDomWellPosedForm hΩ B) (g h : H1Dom Ω) : ℝ :=
  B (weakDirichletLiftDom hB g) (weakDirichletLiftDom hB h)

/-- `⟨Λ_B g, h⟩ = B(u_g, h)`: only one lift is needed. -/
theorem weakDtNPairingDom_eq_left (hB : IsDomWellPosedForm hΩ B) (g h : H1Dom Ω) :
    weakDtNPairingDom hB g h = B (weakDirichletLiftDom hB g) h := by
  unfold weakDtNPairingDom
  have h0 := weakDirichletLiftDom_harmonic hB g _ (weakDirichletLiftDom_sub_mem hB h)
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- **Symmetry of the weak DtN pairing on `Ω`.** -/
theorem weakDtNPairingDom_symm (hB : IsDomWellPosedForm hΩ B) (g h : H1Dom Ω) :
    weakDtNPairingDom hB g h = weakDtNPairingDom hB h g := by
  unfold weakDtNPairingDom; exact hB.1 _ _

/-- The pairing depends only on the trace classes in `H¹(Ω) / H¹₀(Ω)`. -/
theorem weakDtNPairingDom_congr_trace (hB : IsDomWellPosedForm hΩ B) {g₁ g₂ h₁ h₂ : H1Dom Ω}
    (hg : g₁ - g₂ ∈ H10Dom hΩ) (hh : h₁ - h₂ ∈ H10Dom hΩ) :
    weakDtNPairingDom hB g₁ h₁ = weakDtNPairingDom hB g₂ h₂ := by
  unfold weakDtNPairingDom
  rw [weakDirichletLiftDom_congr_trace hB hg, weakDirichletLiftDom_congr_trace hB hh]

theorem weakDtNPairingDom_add_left (hB : IsDomWellPosedForm hΩ B) (g₁ g₂ h : H1Dom Ω) :
    weakDtNPairingDom hB (g₁ + g₂) h = weakDtNPairingDom hB g₁ h + weakDtNPairingDom hB g₂ h := by
  simp only [weakDtNPairingDom_eq_left, weakDirichletLiftDom_add, map_add,
    add_apply]

theorem weakDtNPairingDom_add_right (hB : IsDomWellPosedForm hΩ B) (g h₁ h₂ : H1Dom Ω) :
    weakDtNPairingDom hB g (h₁ + h₂) = weakDtNPairingDom hB g h₁ + weakDtNPairingDom hB g h₂ := by
  simp only [weakDtNPairingDom_eq_left, map_add]

theorem weakDtNPairingDom_smul_left (hB : IsDomWellPosedForm hΩ B) (c : ℝ) (g h : H1Dom Ω) :
    weakDtNPairingDom hB (c • g) h = c * weakDtNPairingDom hB g h := by
  simp only [weakDtNPairingDom_eq_left, weakDirichletLiftDom_smul, map_smul,
    smul_apply, smul_eq_mul]

theorem weakDtNPairingDom_smul_right (hB : IsDomWellPosedForm hΩ B) (c : ℝ) (g h : H1Dom Ω) :
    weakDtNPairingDom hB g (c • h) = c * weakDtNPairingDom hB g h := by
  simp only [weakDtNPairingDom_eq_left, map_smul, smul_eq_mul]

/-- The weak DtN pairing vanishes on `H¹₀(Ω)` data. -/
theorem weakDtNPairingDom_eq_zero_of_mem_H10 (hB : IsDomWellPosedForm hΩ B) {g : H1Dom Ω}
    (h : H1Dom Ω) (hg : g ∈ H10Dom hΩ) : weakDtNPairingDom hB g h = 0 := by
  rw [weakDtNPairingDom_congr_trace hB (g₂ := 0) (h₂ := h) (by simpa using hg) (by simp)]
  unfold weakDtNPairingDom
  rw [show weakDirichletLiftDom hB 0 = 0 from by
    simpa using weakDirichletLiftDom_smul hB 0 0]
  simp

end Lift

/-- **Weak Alessandrini identity on `Ω`:** for two coercive symmetric forms `B₁, B₂`,
`⟨Λ₁ g, h⟩ - ⟨Λ₂ g, h⟩ = (B₁ - B₂)(u¹_g, u²_h)`, with `u¹_g` the `B₁`-lift of `g` and `u²_h` the
`B₂`-lift of `h`. -/
theorem weakDtNPairingDom_alessandrini {Ω : Set R3} {hΩ : MeasurableSet Ω}
    {B₁ B₂ : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ}
    (hB₁ : IsDomWellPosedForm hΩ B₁) (hB₂ : IsDomWellPosedForm hΩ B₂) (g h : H1Dom Ω) :
    weakDtNPairingDom hB₁ g h - weakDtNPairingDom hB₂ g h =
      B₁ (weakDirichletLiftDom hB₁ g) (weakDirichletLiftDom hB₂ h) -
        B₂ (weakDirichletLiftDom hB₁ g) (weakDirichletLiftDom hB₂ h) := by
  have h1 : weakDtNPairingDom hB₁ g h =
      B₁ (weakDirichletLiftDom hB₁ g) (weakDirichletLiftDom hB₂ h) := by
    rw [weakDtNPairingDom_eq_left]
    have h0 := weakDirichletLiftDom_harmonic hB₁ g _ (weakDirichletLiftDom_sub_mem hB₂ h)
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have h2 : weakDtNPairingDom hB₂ g h =
      B₂ (weakDirichletLiftDom hB₁ g) (weakDirichletLiftDom hB₂ h) := by
    rw [weakDtNPairingDom_symm, weakDtNPairingDom_eq_left]
    have h0 := weakDirichletLiftDom_harmonic hB₂ h _ (weakDirichletLiftDom_sub_mem hB₁ g)
    rw [map_sub, sub_eq_zero] at h0
    rw [hB₂.1 (weakDirichletLiftDom hB₁ g)]; exact h0.symm
  rw [h1, h2]

/-- **Equal weak DtN maps on `Ω`** (all data in `H¹(Ω)`). -/
def HasEqualWeakH1DtNDom {Ω : Set R3} {hΩ : MeasurableSet Ω}
    {B₁ B₂ : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ}
    (hB₁ : IsDomWellPosedForm hΩ B₁) (hB₂ : IsDomWellPosedForm hΩ B₂) : Prop :=
  ∀ g h : H1Dom Ω, weakDtNPairingDom hB₁ g h = weakDtNPairingDom hB₂ g h

/-- Equal DtN maps make `(B₁ - B₂)(u¹_g, u²_h) = 0` for all data (the Alessandrini
orthogonality on `Ω`). -/
theorem alessandrini_zero_of_hasEqualWeakH1DtNDom {Ω : Set R3} {hΩ : MeasurableSet Ω}
    {B₁ B₂ : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ}
    {hB₁ : IsDomWellPosedForm hΩ B₁} {hB₂ : IsDomWellPosedForm hΩ B₂}
    (hEq : HasEqualWeakH1DtNDom hB₁ hB₂) (g h : H1Dom Ω) :
    B₁ (weakDirichletLiftDom hB₁ g) (weakDirichletLiftDom hB₂ h) =
      B₂ (weakDirichletLiftDom hB₁ g) (weakDirichletLiftDom hB₂ h) := by
  have := weakDtNPairingDom_alessandrini hB₁ hB₂ g h
  rw [hEq g h, sub_self] at this
  linarith

/-- Alessandrini for weak solutions: if `u₁` is a weak `B₁`-solution and `u₂` a weak
`B₂`-solution on `Ω` and the DtN maps agree, then `B₁ u₁ u₂ = B₂ u₁ u₂`. -/
theorem alessandrini_solutions_of_hasEqualWeakH1DtNDom {Ω : Set R3} {hΩ : MeasurableSet Ω}
    {B₁ B₂ : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ}
    {hB₁ : IsDomWellPosedForm hΩ B₁} {hB₂ : IsDomWellPosedForm hΩ B₂}
    (hEq : HasEqualWeakH1DtNDom hB₁ hB₂) {u₁ u₂ : H1Dom Ω}
    (h₁ : ∀ e ∈ H10Dom hΩ, B₁ u₁ e = 0) (h₂ : ∀ e ∈ H10Dom hΩ, B₂ u₂ e = 0) :
    B₁ u₁ u₂ = B₂ u₁ u₂ := by
  have := alessandrini_zero_of_hasEqualWeakH1DtNDom hEq u₁ u₂
  rwa [weakDirichletLiftDom_eq_self hB₁ h₁, weakDirichletLiftDom_eq_self hB₂ h₂] at this

/-! ## Section 4: The conductivity and Schrödinger forms on `Ω` -/

/-- Multiplication by an `L∞(Ω)` function, as a bounded operator on `L²(Ω)`. -/
noncomputable def mulLinfCLM {μ : Measure R3} (f : Lp ℝ ∞ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g => f • g
      map_add' := fun g₁ g₂ => Lp.add_smul f g₁ g₂
      map_smul' := fun c g => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_lpSMul (r := 2) f (c • g), Lp.coeFn_smul c (f • g : Lp ℝ 2 μ),
          Lp.coeFn_smul c g, Lp.coeFn_lpSMul (r := 2) f g] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply', h3, Pi.smul_apply, Pi.smul_apply, h4, Pi.smul_apply']
        simp only [smul_eq_mul]; ring }
    ‖f‖ fun g => Lp.norm_smul_le f g

theorem mulLinfCLM_coeFn {μ : Measure R3} (f : Lp ℝ ∞ μ) (g : Lp ℝ 2 μ) :
    mulLinfCLM f g =ᵐ[μ] fun x => f x * g x :=
  Lp.coeFn_lpSMul (r := 2) f g

/-- The bilinear form `(u, v) ↦ ⟪P u, Q v⟫` for two bounded maps into a Hilbert space. -/
noncomputable def pairCLM {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P Q : H →L[ℝ] E) : H →L[ℝ] H →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ H E ℝ).flip Q).comp ((innerSL ℝ).comp P)

theorem pairCLM_apply {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P Q : H →L[ℝ] E) (u v : H) :
    pairCLM P Q u v = ⟪P u, Q v⟫ := rfl

/-- The weak partial derivative `∂_i u ∈ L²(Ω)`. -/
noncomputable def h1PartialLpDom (Ω : Set R3) (i : Fin 3) : H1Dom Ω →L[ℝ] Lp ℝ 2 (μDom Ω) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i.succ).compLpL 2 (μDom Ω)).comp
    (H1Dom Ω).subtypeL

theorem h1PartialLpDom_coeFn (Ω : Set R3) (i : Fin 3) (u : H1Dom Ω) :
    h1PartialLpDom Ω i u =ᵐ[μDom Ω] fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i.succ).coeFn_compLp u.1

theorem h1ValLpDom_coeFn (Ω : Set R3) (u : H1Dom Ω) :
    h1ValLpDom Ω u =ᵐ[μDom Ω] fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 :=
  valProjCLM.coeFn_compLp u.1

/-- Uniformly elliptic symmetric measurable `L∞` conductivity on `Ω` (the box predicate
`IsMeasurableAnisoElliptic` with `μBox3 L` replaced by `μDom Ω`). -/
def IsMeasurableAnisoEllipticDom (Ω : Set R3) (c_min C_max : ℝ) (A : AnisoMatR 3) : Prop :=
  (∀ i j : Fin 3, AEStronglyMeasurable (fun x => A x i j) (μDom Ω)) ∧
  (∀ᵐ x ∂(μDom Ω), (A x).IsSymm ∧
    ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
      dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))

/-- A box conductivity restricts to any `Ω ⊆ Q_L`. -/
theorem IsMeasurableAnisoElliptic.dom {L c_min C_max : ℝ} {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) {Ω : Set R3} (hΩL : Ω ⊆ boxSetND b3 L) :
    IsMeasurableAnisoEllipticDom Ω c_min C_max A :=
  ⟨fun i j => (hE.1 i j).mono_measure (Measure.restrict_mono hΩL le_rfl),
    ae_restrict_of_ae_restrict_of_subset hΩL hE.2⟩

private lemma abs_entry_le {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ, c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M.mulVec v) ∧
      dotProduct v (M.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2)) (i j : Fin 3) :
    |M i j| ≤ C_max := by
  have h := abs_aniso_quad_le_meas hc_min hM_sym hM_ell (Pi.single i 1) (Pi.single j 1)
  have hs : ∀ k : Fin 3, ∑ l : Fin 3, (Pi.single k (1 : ℝ) : Fin 3 → ℝ) l ^ 2 = 1 := fun k => by
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [hs, hs, Real.sqrt_one, mul_one, mul_one] at h
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h

/-- The entry `A_ij` as an element of `L∞(Ω)`. -/
noncomputable def anisoEntryLinf {Ω : Set R3} {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoEllipticDom Ω c_min C_max A) (i j : Fin 3) :
    Lp ℝ ∞ (μDom Ω) :=
  (memLp_top_of_bound (hE.1 i j) C_max (by
    filter_upwards [hE.2] with x hx
    rw [Real.norm_eq_abs]
    exact abs_entry_le hc_min hx.1 hx.2 i j)).toLp _

theorem anisoEntryLinf_coeFn {Ω : Set R3} {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoEllipticDom Ω c_min C_max A) (i j : Fin 3) :
    anisoEntryLinf hc_min hE i j =ᵐ[μDom Ω] fun x => A x i j :=
  MemLp.coeFn_toLp _

/-- **The conductivity form on `Ω`:** `B_A(u, v) = ∑_{i,j} ⟪∂_i u, A_ij ∂_j v⟫_{L²(Ω)}`. -/
noncomputable def anisoFormDom {Ω : Set R3} {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoEllipticDom Ω c_min C_max A) :
    H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    pairCLM (h1PartialLpDom Ω i) ((mulLinfCLM (anisoEntryLinf hc_min hE i j)).comp
      (h1PartialLpDom Ω j))

/-- Pointwise form: `B_A(u, v) = ∫_Ω (∇u)ᵀ A (∇v)`. -/
theorem anisoFormDom_apply {Ω : Set R3} {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoEllipticDom Ω c_min C_max A) (u v : H1Dom Ω) :
    anisoFormDom hc_min hE u v =
      ∫ x, dotProduct (fun i => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
        ((A x).mulVec fun j => (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) ∂(μDom Ω) := by
  have hterm : ∀ i j : Fin 3,
      pairCLM (h1PartialLpDom Ω i) ((mulLinfCLM (anisoEntryLinf hc_min hE i j)).comp
        (h1PartialLpDom Ω j)) u v =
      ∫ x, (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
        (A x i j * (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) ∂(μDom Ω) := fun i j => by
    rw [pairCLM_apply, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1PartialLpDom_coeFn Ω i u, h1PartialLpDom_coeFn Ω j v,
      mulLinfCLM_coeFn (anisoEntryLinf hc_min hE i j) (h1PartialLpDom Ω j v),
      anisoEntryLinf_coeFn hc_min hE i j] with x h1 h2 h3 h4
    change ⟪(h1PartialLpDom Ω i u) x, (mulLinfCLM _ (h1PartialLpDom Ω j v)) x⟫ = _
    rw [h3, h1, h2, h4, real_inner_eq_re_inner, RCLike.inner_apply]
    simp [mul_comm]
  have hint : ∀ i j : Fin 3, Integrable (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
      (A x i j * (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)) (μDom Ω) := fun i j => by
    have h := L2.integrable_inner (𝕜 := ℝ) (h1PartialLpDom Ω i u)
      ((mulLinfCLM (anisoEntryLinf hc_min hE i j)) (h1PartialLpDom Ω j v))
    refine h.congr ?_
    filter_upwards [h1PartialLpDom_coeFn Ω i u, h1PartialLpDom_coeFn Ω j v,
      mulLinfCLM_coeFn (anisoEntryLinf hc_min hE i j) (h1PartialLpDom Ω j v),
      anisoEntryLinf_coeFn hc_min hE i j] with x h1 h2 h3 h4
    rw [h3, h1, h2, h4, real_inner_eq_re_inner, RCLike.inner_apply]
    simp [mul_comm]
  simp only [anisoFormDom, sum_apply, hterm]
  rw [Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hint i j).symm,
    ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- The gradient vector of `u ∈ H1Dom Ω` at `x` (a representative). -/
noncomputable def gradRep {Ω : Set R3} (u : H1Dom Ω) (x : R3) : Fin 3 → ℝ :=
  fun i => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ

theorem h1GradNormSqDom_eq_integral_gradRep (Ω : Set R3) (u : H1Dom Ω) :
    h1GradNormSqDom Ω u = ∫ x, ∑ i : Fin 3, gradRep u x i ^ 2 ∂(μDom Ω) :=
  h1GradNormSqDom_eq_integral Ω u

theorem anisoFormDom_symm {Ω : Set R3} {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoEllipticDom Ω c_min C_max A) (u v : H1Dom Ω) :
    anisoFormDom hc_min hE u v = anisoFormDom hc_min hE v u := by
  rw [anisoFormDom_apply, anisoFormDom_apply]
  refine integral_congr_ae ?_
  filter_upwards [hE.2] with x hx
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hx.1.eq, dotProduct_comm]

theorem anisoFormDom_ge {Ω : Set R3} {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoEllipticDom Ω c_min C_max A) (u : H1Dom Ω) :
    c_min * h1GradNormSqDom Ω u ≤ anisoFormDom hc_min hE u u := by
  rw [anisoFormDom_apply, h1GradNormSqDom_eq_integral, ← integral_const_mul]
  refine integral_mono_ae ((integrable_grad_sq_dom Ω u).const_mul c_min) ?_ ?_
  · have hsum : Integrable (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
        (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
          (A x i j * (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)) (μDom Ω) := by
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      have h2 := L2.integrable_inner (𝕜 := ℝ) (h1PartialLpDom Ω i u)
        ((mulLinfCLM (anisoEntryLinf hc_min hE i j)) (h1PartialLpDom Ω j u))
      refine h2.congr ?_
      filter_upwards [h1PartialLpDom_coeFn Ω i u, h1PartialLpDom_coeFn Ω j u,
        mulLinfCLM_coeFn (anisoEntryLinf hc_min hE i j) (h1PartialLpDom Ω j u),
        anisoEntryLinf_coeFn hc_min hE i j] with x h1 h2 h3 h4
      rw [h3, h1, h2, h4, real_inner_eq_re_inner, RCLike.inner_apply]
      simp [mul_comm]
    refine hsum.congr (Eventually.of_forall fun x => ?_)
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  · filter_upwards [hE.2] with x hx
    exact (hx.2 _).1

/-- **The conductivity form is coercive on `H¹₀(Ω)`** for `Ω ⊆ (-L/2, L/2)³`. -/
theorem isDomCoerciveForm_aniso {Ω : Set R3} (hΩ : MeasurableSet Ω) {L : ℝ} (hL : 0 < L)
    (hΩL : Ω ⊆ openCube3 L) {c_min C_max : ℝ} (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoEllipticDom Ω c_min C_max A) :
    IsDomCoerciveForm hΩ (anisoFormDom hc_min hE) := by
  refine ⟨anisoFormDom_symm hc_min hE, c_min / (1 + L ^ 2 / 12), by positivity, fun u hu => ?_⟩
  have hp := h10Dom_norm_sq_le_grad hΩ hL hΩL hu
  have hg := anisoFormDom_ge hc_min hE u
  have hpos : 0 < 1 + L ^ 2 / 12 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith

/-- **The Schrödinger form on `Ω`:** `S_q(u, v) = ⟪∇u, ∇v⟫_{L²(Ω)} + ⟪u, q v⟫_{L²(Ω)}`, for a
potential `q ∈ L∞(Ω)` (the weak form of `-Δ + q`). -/
noncomputable def schrodFormDom (Ω : Set R3) (q : Lp ℝ ∞ (μDom Ω)) :
    H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ :=
  pairCLM (h1GradLpDom Ω) (h1GradLpDom Ω) +
    pairCLM (h1ValLpDom Ω) ((mulLinfCLM q).comp (h1ValLpDom Ω))

theorem schrodFormDom_apply (Ω : Set R3) (q : Lp ℝ ∞ (μDom Ω)) (u v : H1Dom Ω) :
    schrodFormDom Ω q u v = ⟪h1GradLpDom Ω u, h1GradLpDom Ω v⟫ +
      ∫ x, (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (q x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0)
        ∂(μDom Ω) := by
  simp only [schrodFormDom, add_apply, pairCLM_apply]
  congr 1
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h1ValLpDom_coeFn Ω u, h1ValLpDom_coeFn Ω v,
    mulLinfCLM_coeFn q (h1ValLpDom Ω v)] with x h1 h2 h3
  change ⟪(h1ValLpDom Ω u) x, (mulLinfCLM q (h1ValLpDom Ω v)) x⟫ = _
  rw [h3, h1, h2, real_inner_eq_re_inner, RCLike.inner_apply]
  simp [mul_comm]

theorem schrodFormDom_symm (Ω : Set R3) (q : Lp ℝ ∞ (μDom Ω)) (u v : H1Dom Ω) :
    schrodFormDom Ω q u v = schrodFormDom Ω q v u := by
  rw [schrodFormDom_apply, schrodFormDom_apply, real_inner_comm]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

/-- **The Schrödinger form is coercive on `H¹₀(Ω)`** when `q ≥ -κ` a.e. with
`κ · L² / 12 < 1`, for `Ω ⊆ (-L/2, L/2)³` (in particular for every `q ≥ 0`). -/
theorem isDomCoerciveForm_schrod {Ω : Set R3} (hΩ : MeasurableSet Ω) {L : ℝ} (hL : 0 < L)
    (hΩL : Ω ⊆ openCube3 L) (q : Lp ℝ ∞ (μDom Ω)) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : κ * (L ^ 2 / 12) < 1) (hq : ∀ᵐ x ∂(μDom Ω), -κ ≤ q x) :
    IsDomCoerciveForm hΩ (schrodFormDom Ω q) := by
  refine ⟨schrodFormDom_symm Ω q, (1 - κ * (L ^ 2 / 12)) / (1 + L ^ 2 / 12),
    div_pos (by linarith) (by positivity), fun u hu => ?_⟩
  have hp := h10Dom_poincare hΩ hL hΩL hu
  have hn := h10Dom_norm_sq_le_grad hΩ hL hΩL hu
  have hmass : -κ * h1ValNormSqDom Ω u ≤
      ∫ x, (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (q x * (u.1 x : EuclideanSpace ℝ (Fin 4)) 0)
        ∂(μDom Ω) := by
    rw [h1ValNormSqDom_eq_integral, ← integral_const_mul]
    have hint : Integrable (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
        (q x * (u.1 x : EuclideanSpace ℝ (Fin 4)) 0)) (μDom Ω) := by
      have h := L2.integrable_inner (𝕜 := ℝ) (h1ValLpDom Ω u)
        ((mulLinfCLM q) (h1ValLpDom Ω u))
      refine h.congr ?_
      filter_upwards [h1ValLpDom_coeFn Ω u, mulLinfCLM_coeFn q (h1ValLpDom Ω u)] with x h1 h3
      rw [h3, h1, real_inner_eq_re_inner, RCLike.inner_apply]
      simp [mul_comm]
    refine integral_mono_ae ((integrable_val_sq_dom Ω u).const_mul _) hint ?_
    filter_upwards [hq] with x hx
    nlinarith [sq_nonneg ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0)]
  rw [schrodFormDom_apply, real_inner_self_eq_norm_sq]
  change _ ≤ h1GradNormSqDom Ω u + _
  have hpos : 0 < 1 + L ^ 2 / 12 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have hG := sq_nonneg ‖h1GradLpDom Ω u‖
  change 0 ≤ h1GradNormSqDom Ω u at hG
  have hc : 0 < 1 - κ * (L ^ 2 / 12) := by linarith
  have h1 : -κ * h1ValNormSqDom Ω u ≥ -κ * ((L ^ 2 / 12) * h1GradNormSqDom Ω u) := by
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hn hc.le
  nlinarith

/-- The Schrödinger form of `q` on `Ω` is coercive on `H¹₀(Ω)`. -/
def SchrodCoerciveDom {Ω : Set R3} (hΩ : MeasurableSet Ω) (q : Lp ℝ ∞ (μDom Ω)) : Prop :=
  IsDomCoerciveForm hΩ (schrodFormDom Ω q)

/-- The Dirichlet problem for `-Δ + q` on `Ω` is well posed (`0` is not a Dirichlet
eigenvalue, in the form the lift needs). -/
def SchrodWellPosedDom {Ω : Set R3} (hΩ : MeasurableSet Ω) (q : Lp ℝ ∞ (μDom Ω)) : Prop :=
  IsDomWellPosedForm hΩ (schrodFormDom Ω q)

theorem SchrodCoerciveDom.wellPosed {Ω : Set R3} {hΩ : MeasurableSet Ω}
    {q : Lp ℝ ∞ (μDom Ω)} (h : SchrodCoerciveDom hΩ q) : SchrodWellPosedDom hΩ q :=
  IsDomCoerciveForm.wellPosed h

/-! ## Section 5: The notched cube and bounded domains -/

/-- The notched cube `(-L/2, L/2)³ \ B̄_ρ(c)` (same body as `WedgeSphereNotchGeometry3D.notchedCube`
in `AH91`, so the two agree by `rfl`). -/
def notchedCubeDom (L ρ : ℝ) (c : R3) : Set R3 :=
  {x | (∀ i : Fin 3, -L / 2 < x i ∧ x i < L / 2) ∧ ρ < ‖x - c‖}

theorem notchedCubeDom_subset_openCube3 (L ρ : ℝ) (c : R3) :
    notchedCubeDom L ρ c ⊆ openCube3 L := fun _ hx => hx.1

theorem isOpen_notchedCubeDom (L ρ : ℝ) (c : R3) : IsOpen (notchedCubeDom L ρ c) := by
  have : notchedCubeDom L ρ c = openCube3 L ∩ {x | ρ < ‖x - c‖} := rfl
  rw [this]
  exact (isOpen_openCube3 L).inter (isOpen_lt continuous_const (by fun_prop))

theorem measurableSet_notchedCubeDom (L ρ : ℝ) (c : R3) :
    MeasurableSet (notchedCubeDom L ρ c) :=
  (isOpen_notchedCubeDom L ρ c).measurableSet

theorem isBounded_openCube3 (L : ℝ) : Bornology.IsBounded (openCube3 L) :=
  (isCompact_closedBox3 L).isBounded.subset
    ((openCube3_subset_boxSetND L).trans (boxSetND_subset_closedBox3 L))

/-- Any bounded set lies in some open cube `(-L/2, L/2)³` with `L > 0`. -/
theorem exists_subset_openCube3 {Ω : Set R3} (hΩ : Bornology.IsBounded Ω) :
    ∃ L : ℝ, 0 < L ∧ Ω ⊆ openCube3 L := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
  refine ⟨2 * (|R| + 1), by positivity, fun x hx j => ?_⟩
  have hn : ‖x‖ ≤ R := by simpa using hR hx
  have hj : |x j| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hR' : R ≤ |R| := le_abs_self R
  have h := abs_le.mp (hj.trans hn)
  constructor <;> linarith [h.1, h.2]

/-- **Non-vacuity on the notched cube:** for every measurable elliptic conductivity on the
notched cube, every `C¹` datum `g` has a unique weak Dirichlet lift. -/
theorem notchedCube_dirichlet_solvable {L ρ c_min C_max : ℝ} (hL : 0 < L) {c : R3}
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoEllipticDom (notchedCubeDom L ρ c) c_min C_max A)
    {g : R3 → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃! u : H1Dom (notchedCubeDom L ρ c),
      u - embH1Dom g hg
          (memLp_jet4_of_isBounded ((isBounded_openCube3 L).subset
            (notchedCubeDom_subset_openCube3 L ρ c)) hg) ∈
        H10Dom (measurableSet_notchedCubeDom L ρ c) ∧
      ∀ e ∈ H10Dom (measurableSet_notchedCubeDom L ρ c), anisoFormDom hc_min hE u e = 0 :=
  exists_unique_weakDirichletLiftDom
    (isDomCoerciveForm_aniso _ hL (notchedCubeDom_subset_openCube3 L ρ c) hc_min hE).wellPosed _

/-- The image of `H¹₀(Q_L)` in the ambient `L²(Q_L; ℝ⁴)`. -/
def H10BoxAmb (L : ℝ) (hL : 0 < L) : Set (H1Ambient L) :=
  {V | ∃ W ∈ H10Box3 L hL, (W : H1Box3 L).1 = V}

theorem isClosed_H10BoxAmb {L : ℝ} (hL : 0 < L) : IsClosed (H10BoxAmb L hL) := by
  have h1 : Topology.IsClosedEmbedding (Subtype.val : H1Box3 L → H1Ambient L) :=
    (isClosed_H1Box3 L).isClosedEmbedding_subtypeVal
  have himg : H10BoxAmb L hL = Subtype.val '' (H10Box3 L hL : Set (H1Box3 L)) := by
    ext V; simp [H10BoxAmb]
  rw [himg]
  exact h1.isClosedMap _ (isClosed_H10Box3 L hL)

/-! ## Section 6: Zero extension `H¹₀(Ω) → H¹₀(Q_L)` for `Ω ⊆ (-L/2, L/2)³` -/

section ZeroExt

variable {Ω : Set R3} (hΩ : MeasurableSet Ω) {L : ℝ}
include hΩ

theorem restrict_μBox3_eq_μDom (hΩB : Ω ⊆ boxSetND b3 L) : (μBox3 L).restrict Ω = μDom Ω := by
  rw [Measure.restrict_restrict hΩ, Set.inter_eq_left.mpr hΩB]

theorem memLp_indicator_zeroExt (hΩB : Ω ⊆ boxSetND b3 L) (F : H1DomAmbient Ω) :
    MemLp (Ω.indicator F) 2 (μBox3 L) :=
  (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr
    (by rw [restrict_μBox3_eq_μDom hΩ hΩB]; exact Lp.memLp F)

/-- Zero extension `L²(Ω; ℝ⁴) → L²(Q_L; ℝ⁴)`. -/
noncomputable def zeroExtLp (hΩB : Ω ⊆ boxSetND b3 L) (F : H1DomAmbient Ω) : H1Ambient L :=
  (memLp_indicator_zeroExt hΩ hΩB F).toLp _

theorem zeroExtLp_coeFn (hΩB : Ω ⊆ boxSetND b3 L) (F : H1DomAmbient Ω) :
    zeroExtLp hΩ hΩB F =ᵐ[μBox3 L] Ω.indicator F :=
  MemLp.coeFn_toLp _

theorem zeroExtLp_add (hΩB : Ω ⊆ boxSetND b3 L) (F G : H1DomAmbient Ω) :
    zeroExtLp hΩ hΩB (F + G) = zeroExtLp hΩ hΩB F + zeroExtLp hΩ hΩB G := by
  apply Lp.ext
  have hFG : (⇑(F + G) : R3 → _) =ᵐ[(μBox3 L).restrict Ω] ⇑F + ⇑G := by
    rw [restrict_μBox3_eq_μDom hΩ hΩB]; exact Lp.coeFn_add F G
  have hind := (ae_eq_restrict_iff_indicator_ae_eq hΩ).mp hFG
  filter_upwards [zeroExtLp_coeFn hΩ hΩB (F + G), zeroExtLp_coeFn hΩ hΩB F,
    zeroExtLp_coeFn hΩ hΩB G, Lp.coeFn_add (zeroExtLp hΩ hΩB F) (zeroExtLp hΩ hΩB G), hind]
    with x h1 h2 h3 h4 h5
  rw [h4, Pi.add_apply, h1, h2, h3, h5]
  by_cases hx : x ∈ Ω <;> simp [hx]

theorem zeroExtLp_smul (hΩB : Ω ⊆ boxSetND b3 L) (c : ℝ) (F : H1DomAmbient Ω) :
    zeroExtLp hΩ hΩB (c • F) = c • zeroExtLp hΩ hΩB F := by
  apply Lp.ext
  have hcF : (⇑(c • F) : R3 → _) =ᵐ[(μBox3 L).restrict Ω] c • ⇑F := by
    rw [restrict_μBox3_eq_μDom hΩ hΩB]; exact Lp.coeFn_smul c F
  have hind := (ae_eq_restrict_iff_indicator_ae_eq hΩ).mp hcF
  filter_upwards [zeroExtLp_coeFn hΩ hΩB (c • F), zeroExtLp_coeFn hΩ hΩB F,
    Lp.coeFn_smul c (zeroExtLp hΩ hΩB F), hind] with x h1 h2 h3 h5
  rw [h3, Pi.smul_apply, h1, h2, h5]
  by_cases hx : x ∈ Ω <;> simp [hx]

theorem norm_zeroExtLp (hΩB : Ω ⊆ boxSetND b3 L) (F : H1DomAmbient Ω) :
    ‖zeroExtLp hΩ hΩB F‖ = ‖F‖ := by
  rw [zeroExtLp, Lp.norm_toLp, Lp.norm_def,
    eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet, restrict_μBox3_eq_μDom hΩ hΩB]

/-- Zero extension as a linear isometry `L²(Ω; ℝ⁴) → L²(Q_L; ℝ⁴)`. -/
noncomputable def zeroExtLI (hΩB : Ω ⊆ boxSetND b3 L) : H1DomAmbient Ω →ₗᵢ[ℝ] H1Ambient L where
  toFun := zeroExtLp hΩ hΩB
  map_add' := zeroExtLp_add hΩ hΩB
  map_smul' := zeroExtLp_smul hΩ hΩB
  norm_map' := norm_zeroExtLp hΩ hΩB

/-- The zero extension of an embedded `C²` test is the box embedding of the same function. -/
theorem zeroExtLp_embH1Dom (hL : 0 < L) (hΩL : Ω ⊆ openCube3 L) {e : R3 → ℝ}
    (he : ContDiff ℝ 2 e) (hT : IsDomTest Ω e) (hm : MemLp (jet4 e) 2 (μDom Ω)) :
    zeroExtLp hΩ (hΩL.trans (openCube3_subset_boxSetND L))
        (embH1Dom e (he.of_le (by norm_num)) hm).1 =
      (embH1 L hL e (he.of_le (by norm_num))).1 := by
  have hΩB := hΩL.trans (openCube3_subset_boxSetND L)
  apply Lp.ext
  have hrep : (⇑(hm.toLp (jet4 e)) : R3 → _) =ᵐ[(μBox3 L).restrict Ω] jet4 e := by
    rw [restrict_μBox3_eq_μDom hΩ hΩB]; exact hm.coeFn_toLp
  have hind := (ae_eq_restrict_iff_indicator_ae_eq hΩ).mp hrep
  filter_upwards [zeroExtLp_coeFn hΩ hΩB (embH1Dom e (he.of_le (by norm_num)) hm).1, hind,
    (memLp_two_μBox3_of_continuous L
      (continuous_jet4 (he.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))).coeFn_toLp]
    with x h1 h2 h3
  rw [h1]
  change Ω.indicator (⇑(hm.toLp (jet4 e))) x = _
  rw [h2]
  change _ = (memLp_two_μBox3_of_continuous L
    (continuous_jet4 (he.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))).toLp (jet4 e) x
  rw [h3]
  by_cases hx : x ∈ Ω
  · simp [hx]
  · rw [Set.indicator_of_notMem hx]
    exact (jet4_eq_zero_of_notMem_tsupport fun h => hx (hT.2 h)).symm

theorem zeroExtLp_mem_H10BoxAmb (hL : 0 < L) (hΩL : Ω ⊆ openCube3 L) {U : H1Dom Ω}
    (hU : U ∈ H10Dom hΩ) :
    zeroExtLp hΩ (hΩL.trans (openCube3_subset_boxSetND L)) U.1 ∈ H10BoxAmb L hL := by
  have hΩB := hΩL.trans (openCube3_subset_boxSetND L)
  refine H10Dom_closed_prop hΩ (P := fun U => zeroExtLp hΩ hΩB U.1 ∈ H10BoxAmb L hL) ?_
    (fun e he hT => ?_) U hU
  · exact (isClosed_H10BoxAmb hL).preimage
      ((zeroExtLI hΩ hΩB).continuous.comp continuous_subtype_val)
  · refine ⟨embH1 L hL e (he.of_le (by norm_num)), embH1_mem_H10Box3 hL he
      (vanishesBoxBdryR_of_isDomTest hΩL hT), ?_⟩
    exact (zeroExtLp_embH1Dom hΩ hL hΩL he hT _).symm

/-- **Zero extension `H¹₀(Ω) → H¹₀(Q_L)`** for `Ω ⊆ (-L/2, L/2)³`. -/
noncomputable def zeroExtH10 (hL : 0 < L) (hΩL : Ω ⊆ openCube3 L) (U : H10Dom hΩ) :
    H10Box3 L hL :=
  ⟨(zeroExtLp_mem_H10BoxAmb hΩ hL hΩL U.2).choose,
    (zeroExtLp_mem_H10BoxAmb hΩ hL hΩL U.2).choose_spec.1⟩

theorem zeroExtH10_val (hL : 0 < L) (hΩL : Ω ⊆ openCube3 L) (U : H10Dom hΩ) :
    ((zeroExtH10 hΩ hL hΩL U : H1Box3 L) : H1Ambient L) =
      zeroExtLp hΩ (hΩL.trans (openCube3_subset_boxSetND L)) U.1.1 :=
  (zeroExtLp_mem_H10BoxAmb hΩ hL hΩL U.2).choose_spec.2

/-- a.e. form of the zero extension: `ext U = U` on `Ω`, `0` on `Q_L \ Ω`. -/
theorem zeroExtH10_coeFn (hL : 0 < L) (hΩL : Ω ⊆ openCube3 L) (U : H10Dom hΩ) :
    (((zeroExtH10 hΩ hL hΩL U : H1Box3 L) : H1Ambient L) : R3 → EuclideanSpace ℝ (Fin 4))
      =ᵐ[μBox3 L] Ω.indicator (U.1.1 : R3 → EuclideanSpace ℝ (Fin 4)) := by
  rw [zeroExtH10_val]
  exact zeroExtLp_coeFn hΩ _ U.1.1

theorem norm_zeroExtH10 (hL : 0 < L) (hΩL : Ω ⊆ openCube3 L) (U : H10Dom hΩ) :
    ‖(zeroExtH10 hΩ hL hΩL U : H1Box3 L)‖ = ‖(U : H1Dom Ω)‖ := by
  change ‖((zeroExtH10 hΩ hL hΩL U : H1Box3 L) : H1Ambient L)‖ = ‖U.1.1‖
  rw [zeroExtH10_val, norm_zeroExtLp]

/-- The zero extension of an embedded test is its box embedding. -/
theorem zeroExtH10_embH1Dom (hL : 0 < L) (hΩL : Ω ⊆ openCube3 L) {e : R3 → ℝ}
    (he : ContDiff ℝ 2 e) (hT : IsDomTest Ω e) (hm : MemLp (jet4 e) 2 (μDom Ω)) :
    (zeroExtH10 hΩ hL hΩL ⟨embH1Dom e (he.of_le (by norm_num)) hm,
        embH1Dom_mem_H10Dom hΩ he hT hm⟩ : H1Box3 L) = embH1 L hL e (he.of_le (by norm_num)) :=
  Subtype.ext ((zeroExtH10_val hΩ hL hΩL _).trans (zeroExtLp_embH1Dom hΩ hL hΩL he hT hm))

/-- **Energy of the zero extension:** for every matrix field `A` and every `v ∈ H¹(Q_L)`,
`h1AnisoBilin L A (ext U) v = ∫_Ω (∇U)ᵀ A (∇v)`. -/
theorem h1AnisoBilin_zeroExtH10 (hL : 0 < L) (hΩL : Ω ⊆ openCube3 L) (A : AnisoMatR 3)
    (U : H10Dom hΩ) (v : H1Box3 L) :
    h1AnisoBilin L A (zeroExtH10 hΩ hL hΩL U) v =
      ∫ x in Ω, dotProduct (fun i : Fin 3 => (U.1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
        ((A x).mulVec (fun j : Fin 3 => (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ))
        ∂(μBox3 L) := by
  unfold h1AnisoBilin
  rw [← integral_indicator hΩ]
  refine integral_congr_ae ?_
  filter_upwards [zeroExtH10_coeFn hΩ hL hΩL U] with x hx
  change dotProduct (fun i : Fin 3 => (((zeroExtH10 hΩ hL hΩL U : H1Box3 L) : H1Ambient L) x :
    EuclideanSpace ℝ (Fin 4)) i.succ) _ = _
  rw [hx]
  by_cases hxΩ : x ∈ Ω
  · simp [hxΩ]
  · simp [hxΩ]

end ZeroExt

/-! ## Section 7: Zero trace on part of the boundary -/

/-- `H¹` functions on a bounded `Ω` with zero trace on `Γ` (e.g. the wedge faces and the notch
sphere): the closure of the span of `C²` functions whose support misses `Γ`. -/
noncomputable def H10DomOff {Ω : Set R3} (hb : Bornology.IsBounded Ω)
    (Γ : Set R3) : Submodule ℝ (H1Dom Ω) :=
  (Submodule.span ℝ {U : H1Dom Ω | ∃ (e : R3 → ℝ) (he : ContDiff ℝ 2 e),
    Disjoint (tsupport e) Γ ∧
      U = embH1Dom e (he.of_le (by norm_num))
        (memLp_jet4_of_isBounded hb (he.of_le (by norm_num)))}).topologicalClosure

theorem isClosed_H10DomOff {Ω : Set R3} (hb : Bornology.IsBounded Ω)
    (Γ : Set R3) : IsClosed (H10DomOff hb Γ : Set (H1Dom Ω)) :=
  Submodule.isClosed_topologicalClosure _

theorem embH1Dom_mem_H10DomOff {Ω : Set R3} (hb : Bornology.IsBounded Ω)
    {Γ : Set R3} {e : R3 → ℝ} (he : ContDiff ℝ 2 e) (hΓ : Disjoint (tsupport e) Γ)
    (hm : MemLp (jet4 e) 2 (μDom Ω)) :
    embH1Dom e (he.of_le (by norm_num)) hm ∈ H10DomOff hb Γ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨e, he, hΓ, rfl⟩)

/-- Full zero trace implies zero trace on any `Γ` disjoint from `Ω` (for instance any part of
`∂Ω` when `Ω` is open). -/
theorem H10Dom_le_H10DomOff {Ω : Set R3} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω)
    {Γ : Set R3} (hΓ : Disjoint Ω Γ) : H10Dom hΩ ≤ H10DomOff hb Γ := by
  intro U hU
  refine H10Dom_closed_prop hΩ (P := fun U => U ∈ H10DomOff hb Γ)
    (isClosed_H10DomOff hb Γ) (fun e he hT => ?_) U hU
  exact embH1Dom_mem_H10DomOff hb he (hΓ.mono_left hT.2) _

end MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
