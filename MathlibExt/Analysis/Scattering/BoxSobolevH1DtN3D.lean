/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.Contracting
public import MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
public import MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D

/-!
# Non-Vacuous Sobolev `H¹(Q_L)` Dirichlet Solver and Weak Conormal DtN Pairing (AH51)

Constructs the genuine complete Hilbert Sobolev space `H¹(Q_L)` and its zero-trace closed subspace
`H¹₀(Q_L)` on the 3D cube `Q_L = [-L/2, L/2]³`, and proves unconditionally:

1. **Concrete Hilbert Sobolev Spaces (`Section 1`):**
   - `H1Ambient L := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)` carrying `(u, ∂₀u, ∂₁u, ∂₂u)`.
   - `H1Box3 L : Submodule ℝ (H1Ambient L)` — weak distributional gradient space, proved closed
     and hence a complete real Hilbert space.
   - `embH1 L hL u hu : H1Box3 L` — canonical embedding of any `ContDiff ℝ 1` function `u : R3 → ℝ`.
   - `H10Box3 L hL : Submodule ℝ (H1Box3 L)` — topological closure of `C²` functions vanishing on
     `∂Q_L`, proved closed and hence a complete real Hilbert space.
2. **Sharp Poincaré Inequality & Proved Lax–Milgram Weak Dirichlet Solver (`Section 2`):**
   - `h10_poincare_ineq`: `‖u‖_{L²}² ≤ (L² / 12) ‖∇u‖_{L²}²` for every `u ∈ H10Box3 L hL`.
   - `hilbert_lax_milgram_exists_unique`: general Banach-contraction Lax–Milgram theorem on any
     complete real inner product space.
   - `weakAnisoDirichletLift`: for EVERY `g ∈ H1Box3 L` and EVERY continuous uniformly elliptic
     symmetric `A : AnisoMatR 3`, constructs the **UNIQUE** `u_g ∈ H1Box3 L` with
     `u_g - g ∈ H10Box3 L hL` and `∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u_g e = 0`.
   - `corner_trace_dirichlet_solvable`: explicit non-vacuity witness showing that the corner trace
     `g(x) = ‖x - (L/2, L/2, L/2)‖²` (which admits NO globally `C²` solution on the cube!) admits
     a unique weak `A`-harmonic `H¹(Q_L)` solution.
3. **Weak Conormal DtN Pairing, Variational Minimization, Weak Alessandrini & Tartar Invariance
   (`Section 3`):**
   - `weakAnisoDtNPairing`: proved well-defined on `H¹(Q_L) / H¹₀(Q_L)`, symmetric, bilinear,
     continuous, and equal to `inf_{e ∈ C²₀} B_A(g + e, g + e)` on the diagonal.
   - `weak_aniso_dirichlet_energy_gap_H1` and `weak_aniso_alessandrini_H1`.
   - Complexified `H1Box3C L := H1Box3 L × H1Box3 L`, weak `H¹` a priori PDE estimate
     `aniso_box_H1_apriori_est_weak`, and bilinear perturbation bound
     `aniso_bilinear_perturbation_bound_H1`.
   - `hasEqualWeakH1AnisoDtN_pushforward`: Tartar diffeomorphism gauge invariance
     `HasEqualWeakH1AnisoDtN L (Φ_* A) A` for any boundary-fixing `C²` diffeomorphism `Φ` of `Q_L`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D

/-! ## Section 1: Concrete Hilbert Sobolev Spaces `H¹(Q_L)` and `H¹₀(Q_L)` -/

/-- Restricted Lebesgue measure on the 3D cube `Q_L = boxSetND b3 L`. -/
noncomputable abbrev μBox3 (L : ℝ) : Measure R3 :=
  volume.restrict (boxSetND b3 L)

/-- Ambient `L²(Q_L; ℝ⁴)` Hilbert space carrying `(u, ∂₀u, ∂₁u, ∂₂u)`. -/
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

/-- Compact closed cube containing `boxSetND b3 L`. -/
noncomputable def closedBox3 (L : ℝ) : Set R3 :=
  boxCoordEquiv b3 '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))

lemma boxSetND_subset_closedBox3 (L : ℝ) : boxSetND b3 L ⊆ closedBox3 L := by
  intro x hx
  refine ⟨fun j => ⟪b3 j, x⟫, fun j _ => Set.Ioc_subset_Icc_self (hx j), ?_⟩
  rw [boxCoordEquiv_apply]
  have hrepr : WithLp.toLp 2 (fun j => ⟪b3 j, x⟫) = b3.repr x := by
    ext j; rw [b3.repr_apply_apply]
  rw [hrepr, LinearIsometryEquiv.symm_apply_apply]

lemma isCompact_closedBox3 (L : ℝ) : IsCompact (closedBox3 L) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).image
    (b3.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)))

instance isFiniteMeasure_μBox3 (L : ℝ) : IsFiniteMeasure (μBox3 L) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono (boxSetND_subset_closedBox3 L))
    (isCompact_closedBox3 L).measure_lt_top

/-- Any continuous function `R3 → E` belongs to `L²(μBox3 L)`. -/
theorem memLp_two_μBox3_of_continuous {E : Type*} [NormedAddCommGroup E] (L : ℝ)
    {f : R3 → E} (hf : Continuous f) : MemLp f 2 (μBox3 L) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
  exact Eventually.of_forall fun x hx => hC x (boxSetND_subset_closedBox3 L hx)

/-- Pointwise jet vector `(u(x), ∂₀u(x), ∂₁u(x), ∂₂u(x)) ∈ ℝ⁴`. -/
noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 =>
    Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)

/-- Pointwise integration-by-parts test vector in `ℝ⁴` for direction `j : Fin 3`:
component `0` is `∂_j φ(x)`, component `j.succ` is `φ(x)`, and all other components are `0`. -/
noncomputable def ibpTestVec (φ : R3 → ℝ) (j : Fin 3) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 =>
    if k = 0 then gradVec φ x j else if k = j.succ then φ x else 0)

lemma continuous_gradVec_coord_h1 {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin 3) :
    Continuous (fun x => gradVec u x i) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp
    (hu.continuous_fderiv one_ne_zero)

lemma continuous_jet4 {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (jet4 u) := by
  unfold jet4
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  refine Fin.cases hu.continuous (fun j => continuous_gradVec_coord_h1 hu j) k

lemma continuous_ibpTestVec {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (j : Fin 3) :
    Continuous (ibpTestVec φ j) := by
  unfold ibpTestVec
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  by_cases hk0 : k = 0
  · simp [hk0, continuous_gradVec_coord_h1 hφ j]
  · by_cases hkj : k = j.succ
    · simp [hkj, hφ.continuous]
    · simp [hk0, hkj, continuous_const]

/-- `L²(Q_L; ℝ⁴)` element representing the integration-by-parts test `(∂_j φ, φ e_j)`. -/
noncomputable def ibpTestLp (L : ℝ) (φ : R3 → ℝ) (hφ : ContDiff ℝ 1 φ) (j : Fin 3) :
    H1Ambient L :=
  (memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hφ j)).toLp (ibpTestVec φ j)

/-- Concrete Hilbert Sobolev space `H¹(Q_L)` on the 3D cube `Q_L = [-L/2, L/2]³`:
the submodule of `L²(Q_L; ℝ⁴)` tuples `(u, g₀, g₁, g₂)` satisfying the distributional weak
gradient identity `∫_{Q_L} (u ∂_j φ + g_j φ) dx = 0` for every `C²` test `φ` vanishing on `∂Q_L`
and every axis `j : Fin 3`. -/
def H1Box3 (L : ℝ) : Submodule ℝ (H1Ambient L) where
  carrier := { U : H1Ambient L |
    ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ⟪U, ibpTestLp L φ (hφ.of_le (by norm_num)) j⟫ = 0 }
  add_mem' {U V} hU hV φ hφ hb j := by
    rw [inner_add_left, hU φ hφ hb j, hV φ hφ hb j, add_zero]
  zero_mem' φ hφ hb j := by simp
  smul_mem' c {U} hU φ hφ hb j := by
    rw [inner_smul_left, hU φ hφ hb j, mul_zero]

/-- `H1Box3 L` is a closed subspace of the Hilbert space `H1Ambient L`. -/
theorem isClosed_H1Box3 (L : ℝ) : IsClosed (H1Box3 L : Set (H1Ambient L)) := by
  have hset : (H1Box3 L : Set (H1Ambient L)) =
      ⋂ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ) (_ : VanishesBoxBdryR L φ) (j : Fin 3),
        { U : H1Ambient L | ⟪U, ibpTestLp L φ (hφ.of_le (by norm_num)) j⟫ = 0 } := by
    ext U; simp [H1Box3]
  rw [hset]
  refine isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun _ =>
    isClosed_iInter fun j => ?_
  exact isClosed_eq (continuous_id.inner continuous_const) continuous_const

/-- `H¹(Q_L)` is a complete real Hilbert space. -/
instance completeSpace_H1Box3 (L : ℝ) : CompleteSpace (H1Box3 L) :=
  (isClosed_H1Box3 L).completeSpace_coe

/-- Pointwise inner product of `jet4 u x` with `ibpTestVec φ j x`. -/
private lemma inner_jet4_ibpTestVec (u φ : R3 → ℝ) (j : Fin 3) (x : R3) :
    ⟪jet4 u x, ibpTestVec φ j x⟫ = u x * gradVec φ x j + gradVec u x j * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four, jet4, ibpTestVec,
    WithLp.ofLp_toLp, h1, h2, h3, Fin.cases_zero, Fin.cases_succ]
  fin_cases j <;> simp [Fin.succ] <;> ring

/-- 1D integration by parts on the 3D box `Q_L` for real `C¹` functions when `φ|_{∂Q_L} = 0`. -/
private lemma box_ibp_real_zero_bdry {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {u φ : R3 → ℝ} (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ)
    (hφ_bdry : VanishesBoxBdryR L φ) :
    ∫ x in boxSetND b3 L, (u x * gradVec φ x j + gradVec u x j * φ x) = 0 := by
  have hcont : Continuous (fun x : R3 => u x * gradVec φ x j + gradVec u x j * φ x) :=
    (hu.continuous.mul (continuous_gradVec_coord_h1 hφ j)).add
      ((continuous_gradVec_coord_h1 hu j).mul hφ.continuous)
  have hiter := integral_boxSetND_eq_iterated b3 hL j (Complex.continuous_ofReal.comp hcont)
  have hre : ∫ x in boxSetND b3 L, (u x * gradVec φ x j + gradVec u x j * φ x) =
      (∫ x in boxSetND b3 L,
        (Complex.ofReal ∘ fun x => u x * gradVec φ x j + gradVec u x j * φ x) x).re := by
    change _ = (∫ x in boxSetND b3 L, ((u x * gradVec φ x j + gradVec u x j * φ x : ℝ) : ℂ)).re
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [hre, hiter]
  have hzero : ∫ y in boxCube 2 L,
      (∫ t in (-L / 2)..(L / 2),
        ((u (boxPoint b3 j t y) * gradVec φ (boxPoint b3 j t y) j +
          gradVec u (boxPoint b3 j t y) j * φ (boxPoint b3 j t y) : ℝ) : ℂ)) = 0 := by
    have hb3_eq : b3 j = EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [b3, EuclideanSpace.basisFun_apply]
    have hdir_c : ∀ {w : R3 → ℝ}, ContDiff ℝ 1 w → ∀ z,
        dirDeriv b3 j (fun p => (w p : ℂ)) z = (gradVec w z j : ℂ) := fun {w} hw z => by
      unfold dirDeriv gradVec
      have hd := (hw.differentiable one_ne_zero z).hasFDerivAt
      have hc := Complex.ofRealCLM.hasFDerivAt.comp z hd
      change (fderiv ℝ (Complex.ofRealCLM ∘ w) z) (b3 j) = _
      rw [hc.fderiv, ContinuousLinearMap.comp_apply, hd.fderiv, hb3_eq]; rfl
    have huc : ContDiff ℝ 1 (fun p => (u p : ℂ)) := Complex.ofRealCLM.contDiff.comp hu
    have hφc : ContDiff ℝ 1 (fun p => (φ p : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    let F : ℝ → ℂ := fun t => (u (boxPoint b3 j t y) : ℂ) * (φ (boxPoint b3 j t y) : ℂ)
    let F' : ℝ → ℂ := fun t =>
      ((u (boxPoint b3 j t y) * gradVec φ (boxPoint b3 j t y) j +
        gradVec u (boxPoint b3 j t y) j * φ (boxPoint b3 j t y) : ℝ) : ℂ)
    have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt F (F' t) t := fun t _ => by
      have hu_d :=
        ((huc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_boxPoint b3 j y t)).congr_deriv (hdir_c hu _)
      have hφ_d :=
        ((hφc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_boxPoint b3 j y t)).congr_deriv (hdir_c hφ _)
      exact (hu_d.mul hφ_d).congr_deriv (by dsimp only [F', Function.comp_apply]; push_cast; ring)
    have hF'_cont : Continuous F' := by
      have hbp : Continuous (fun t : ℝ => boxPoint b3 j t y) := by
        have hfun : (fun t : ℝ => boxPoint b3 j t y) = fun t => boxPoint b3 j 0 y + t • b3 j :=
          funext fun t => boxPoint_eq_add_smul b3 j t y
        rw [hfun]; fun_prop
      exact (Complex.continuous_ofReal.comp hcont).comp hbp
    have hintC : ∫ t in (-L / 2)..(L / 2), F' t = F (L / 2) - F (-L / 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hF'_cont.intervalIntegrable _ _)
    obtain ⟨hp, hn⟩ := hφ_bdry j y hy
    simpa [F, F', hp, hn] using hintC
  dsimp only [Function.comp_apply]
  rw [hzero, Complex.zero_re]

/-- Canonical embedding of any `C¹` function `u : R3 → ℝ` into the Hilbert Sobolev space
`H1Box3 L`. -/
noncomputable def embH1 (L : ℝ) (hL : 0 < L) (u : R3 → ℝ) (hu : ContDiff ℝ 1 u) : H1Box3 L :=
  ⟨(memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).toLp (jet4 u), by
    intro φ hφ hφ_bdry j
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x => ⟪((memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).toLp (jet4 u)) x,
        (ibpTestLp L φ (hφ.of_le (by norm_num)) j) x⟫) =ᵐ[μBox3 L]
        (fun x => u x * gradVec φ x j + gradVec u x j * φ x) := by
      filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L
          (continuous_ibpTestVec (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx1 hx2
      dsimp only [ibpTestLp]
      rw [hx1, hx2, inner_jet4_ibpTestVec]
    rw [integral_congr_ae hae]
    exact box_ibp_real_zero_bdry hL j hu (hφ.of_le (by norm_num)) hφ_bdry⟩

private lemma jet4_add {u v : R3 → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x : R3) :
    jet4 (u + v) x = jet4 u x + jet4 v x := by
  ext k
  refine Fin.cases (by simp [jet4]) (fun j => ?_) k
  have h1 := (hu.differentiable one_ne_zero x).hasFDerivAt
  have h2 := (hv.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (u + v) x (EuclideanSpace.single j 1) =
    fderiv ℝ u x (EuclideanSpace.single j 1) + fderiv ℝ v x (EuclideanSpace.single j 1)
  rw [(h1.add h2).fderiv, h1.fderiv, h2.fderiv]; rfl

private lemma jet4_smul (c : ℝ) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) (x : R3) :
    jet4 (c • u) x = c • jet4 u x := by
  ext k
  refine Fin.cases (by simp [jet4]) (fun j => ?_) k
  have h1 := (hu.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (c • u) x (EuclideanSpace.single j 1) =
    c * fderiv ℝ u x (EuclideanSpace.single j 1)
  rw [(h1.const_smul c).fderiv, h1.fderiv]; rfl

private lemma jet4_zero (x : R3) : jet4 (0 : R3 → ℝ) x = 0 := by
  ext k
  refine Fin.cases (by simp [jet4]) (fun j => ?_) k
  change fderiv ℝ (fun _ : R3 => (0 : ℝ)) x (EuclideanSpace.single j 1) = 0
  simp

theorem embH1_zero (L : ℝ) (hL : 0 < L) :
    embH1 L hL (0 : R3 → ℝ) contDiff_const = 0 := by
  apply Subtype.ext
  apply Lp.ext
  have hc0 : ContDiff ℝ 1 (0 : R3 → ℝ) := contDiff_const
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hc0)).coeFn_toLp,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)] with x hx1 hx2
  change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hc0)).toLp (jet4 0)) x =
    (0 : H1Ambient L) x
  rw [hx1, hx2, jet4_zero]; rfl

theorem embH1_add {L : ℝ} (hL : 0 < L) {u v : R3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    embH1 L hL (u + v) (hu.add hv) = embH1 L hL u hu + embH1 L hL v hv := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 (hu.add hv))).coeFn_toLp,
    Lp.coeFn_add (embH1 L hL u hu).1 (embH1 L hL v hv).1,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hv)).coeFn_toLp] with x h1 h2 h3 h4
  change ((memLp_two_μBox3_of_continuous L (continuous_jet4 (hu.add hv))).toLp _ x) =
    ((embH1 L hL u hu).1 + (embH1 L hL v hv).1) x
  rw [h1, h2, Pi.add_apply]
  change jet4 (u + v) x =
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).toLp (jet4 u) x +
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hv)).toLp (jet4 v) x
  rw [h3, h4, jet4_add hu hv x]

theorem embH1_smul {L : ℝ} (hL : 0 < L) (c : ℝ) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    embH1 L hL (c • u) (hu.const_smul c) = c • embH1 L hL u hu := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 (hu.const_smul c))).coeFn_toLp,
    Lp.coeFn_smul c (embH1 L hL u hu).1,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp] with x h1 h2 h3
  change ((memLp_two_μBox3_of_continuous L (continuous_jet4 (hu.const_smul c))).toLp _ x) =
    (c • (embH1 L hL u hu).1) x
  rw [h1, h2, Pi.smul_apply]
  change jet4 (c • u) x =
    c • (memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).toLp (jet4 u) x
  rw [h3, jet4_smul c hu x]

theorem embH1_sub {L : ℝ} (hL : 0 < L) {u v : R3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    embH1 L hL (u - v) (hu.sub hv) = embH1 L hL u hu - embH1 L hL v hv := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 (hu.sub hv))).coeFn_toLp,
    Lp.coeFn_sub (embH1 L hL u hu).1 (embH1 L hL v hv).1,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hv)).coeFn_toLp] with x hx1 hx2 hxu hxv
  change (memLp_two_μBox3_of_continuous L (continuous_jet4 (hu.sub hv))).toLp _ x =
    ((embH1 L hL u hu).1 - (embH1 L hL v hv).1) x
  rw [hx1, hx2, Pi.sub_apply]
  change jet4 (u - v) x =
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).toLp (jet4 u) x -
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hv)).toLp (jet4 v) x
  rw [hxu, hxv]
  ext k
  refine Fin.cases (by simp [jet4]) (fun j => ?_) k
  change fderiv ℝ (u - v) x (EuclideanSpace.single j 1) =
    fderiv ℝ u x (EuclideanSpace.single j 1) - fderiv ℝ v x (EuclideanSpace.single j 1)
  rw [fderiv_sub (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)]
  rfl

/-- Pre-Hilbert subspace of `C²` functions vanishing on `∂Q_L`, embedded in `H1Box3 L`. -/
def h10Pre (L : ℝ) (hL : 0 < L) : Submodule ℝ (H1Box3 L) where
  carrier := { U : H1Box3 L |
    ∃ (e : R3 → ℝ) (he : ContDiff ℝ 2 e),
      VanishesBoxBdryR L e ∧ U = embH1 L hL e (he.of_le (by norm_num)) }
  zero_mem' := ⟨0, contDiff_const, fun _ _ _ => ⟨rfl, rfl⟩, (embH1_zero L hL).symm⟩
  add_mem' := by
    rintro _ _ ⟨e₁, he₁, hb₁, rfl⟩ ⟨e₂, he₂, hb₂, rfl⟩
    refine ⟨e₁ + e₂, he₁.add he₂, fun j y hy => ?_, (embH1_add hL _ _).symm⟩
    obtain ⟨hp1, hn1⟩ := hb₁ j y hy
    obtain ⟨hp2, hn2⟩ := hb₂ j y hy
    exact ⟨by simp [hp1, hp2], by simp [hn1, hn2]⟩
  smul_mem' := by
    rintro c _ ⟨e, he, hb, rfl⟩
    refine ⟨c • e, he.const_smul c, fun j y hy => ?_, (embH1_smul hL c _).symm⟩
    obtain ⟨hp, hn⟩ := hb j y hy
    exact ⟨by simp [hp], by simp [hn]⟩

/-- Zero-trace Sobolev space `H¹₀(Q_L)`: the topological closure in `H¹(Q_L)` of `C²` functions
vanishing on all 6 faces of `∂Q_L`. -/
noncomputable def H10Box3 (L : ℝ) (hL : 0 < L) : Submodule ℝ (H1Box3 L) :=
  (h10Pre L hL).topologicalClosure

theorem isClosed_H10Box3 (L : ℝ) (hL : 0 < L) :
    IsClosed (H10Box3 L hL : Set (H1Box3 L)) :=
  Submodule.isClosed_topologicalClosure _

noncomputable instance normedAddCommGroup_H1Box3 (L : ℝ) : NormedAddCommGroup (H1Box3 L) :=
  Submodule.normedAddCommGroup (H1Box3 L)

noncomputable instance innerProductSpace_H1Box3 (L : ℝ) : InnerProductSpace ℝ (H1Box3 L) :=
  Submodule.innerProductSpace (H1Box3 L)

noncomputable instance normedAddCommGroup_H10Box3 (L : ℝ) (hL : 0 < L) :
    NormedAddCommGroup (H10Box3 L hL) :=
  Submodule.normedAddCommGroup (H10Box3 L hL)

noncomputable instance innerProductSpace_H10Box3 (L : ℝ) (hL : 0 < L) :
    InnerProductSpace ℝ (H10Box3 L hL) :=
  Submodule.innerProductSpace (H10Box3 L hL)

instance completeSpace_H10Box3 (L : ℝ) (hL : 0 < L) : CompleteSpace (H10Box3 L hL) :=
  (isClosed_H10Box3 L hL).completeSpace_coe

/-- Every `C²` function vanishing on `∂Q_L` lies in `H10Box3 L hL`. -/
theorem embH1_mem_H10Box3 {L : ℝ} (hL : 0 < L) {e : R3 → ℝ}
    (he : ContDiff ℝ 2 e) (hb : VanishesBoxBdryR L e) :
    embH1 L hL e (he.of_le (by norm_num)) ∈ H10Box3 L hL :=
  Submodule.le_topologicalClosure (h10Pre L hL) ⟨e, he, hb, rfl⟩

/-- Any two `C²` functions sharing boundary traces on `∂Q_L` differ by an element of
`H10Box3 L hL`. -/
theorem embH1_sub_mem_H10Box3_of_sameBdryTrace {L : ℝ} (hL : 0 < L) {u v : R3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (htr : HasSameBdryTraceR L u v) :
    embH1 L hL u (hu.of_le (by norm_num)) - embH1 L hL v (hv.of_le (by norm_num)) ∈
      H10Box3 L hL := by
  rw [← embH1_sub hL (hu.of_le (by norm_num)) (hv.of_le (by norm_num))]
  exact embH1_mem_H10Box3 hL (hu.sub hv) fun j y hy => by
    obtain ⟨hp, hn⟩ := htr j y hy
    exact ⟨sub_eq_zero.mpr hp, sub_eq_zero.mpr hn⟩

/-- **Density Induction Principle on `H¹₀(Q_L)`:** any closed predicate on `H1Box3 L` that holds on
every embedded `C²` zero-boundary function holds on all of `H10Box3 L hL`. -/
theorem H10Box3_closed_prop {L : ℝ} (hL : 0 < L) {P : H1Box3 L → Prop}
    (hclosed : IsClosed { u : H1Box3 L | P u })
    (hpre : ∀ (e : R3 → ℝ) (he : ContDiff ℝ 2 e), VanishesBoxBdryR L e →
      P (embH1 L hL e (he.of_le (by norm_num)))) :
    ∀ u ∈ H10Box3 L hL, P u := by
  have hsub : (h10Pre L hL : Set (H1Box3 L)) ⊆ { u : H1Box3 L | P u } := by
    rintro _ ⟨e, he, hb, rfl⟩
    exact hpre e he hb
  exact fun u hu => closure_minimal hsub hclosed hu

/-! ## Section 2: `L²` Seminorms, Sharp Poincaré Inequality & Lax–Milgram Weak Solver -/

/-- Continuous linear map projecting `ℝ⁴` onto its value coordinate `0`. -/
noncomputable def valProjCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 4)

/-- Continuous linear map projecting `ℝ⁴` onto its 3 gradient coordinates `(1, 2, 3)`. -/
noncomputable def gradProjCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin 3 => EuclideanSpace.proj j.succ)

/-- Value `L²` component of an element of `H1Box3 L`. -/
noncomputable def h1ValLp (L : ℝ) : H1Box3 L →L[ℝ] Lp ℝ 2 (μBox3 L) :=
  (valProjCLM.compLpL 2 (μBox3 L)).comp (H1Box3 L).subtypeL

/-- Weak gradient `L²` component of an element of `H1Box3 L`. -/
noncomputable def h1GradLp (L : ℝ) : H1Box3 L →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L) :=
  (gradProjCLM.compLpL 2 (μBox3 L)).comp (H1Box3 L).subtypeL

/-- Squared `L²(Q_L)` norm of the value component `u`. -/
noncomputable def h1ValNormSq (L : ℝ) (u : H1Box3 L) : ℝ := ‖h1ValLp L u‖ ^ 2

/-- Squared `L²(Q_L)` norm of the weak gradient `∇u`. -/
noncomputable def h1GradNormSq (L : ℝ) (u : H1Box3 L) : ℝ := ‖h1GradLp L u‖ ^ 2

theorem continuous_h1ValNormSq (L : ℝ) : Continuous (h1ValNormSq L) :=
  ((h1ValLp L).continuous.norm).pow 2

theorem continuous_h1GradNormSq (L : ℝ) : Continuous (h1GradNormSq L) :=
  ((h1GradLp L).continuous.norm).pow 2

private lemma h1ValNormSq_eq_integral (L : ℝ) (u : H1Box3 L) :
    h1ValNormSq L u = ∫ x, ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 ∂(μBox3 L) := by
  unfold h1ValNormSq
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [valProjCLM.coeFn_compLp u.1] with x hx
  change inner ℝ ((valProjCLM.compLp u.1) x) ((valProjCLM.compLp u.1) x) = _
  rw [hx]
  simp [valProjCLM, sq]

private lemma h1GradNormSq_eq_integral (L : ℝ) (u : H1Box3 L) :
    h1GradNormSq L u =
      ∫ x, ∑ i : Fin 3, ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2 ∂(μBox3 L) := by
  unfold h1GradNormSq
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gradProjCLM.coeFn_compLp u.1] with x hx
  change inner ℝ ((gradProjCLM.compLp u.1) x) ((gradProjCLM.compLp u.1) x) = _
  rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [gradProjCLM, Real.norm_eq_abs, sq_abs]

/-- Exact Pythagorean splitting `‖u‖_{H¹}² = ‖u‖_{L²}² + ‖∇u‖_{L²}²`. -/
theorem h1_norm_sq_eq (L : ℝ) (u : H1Box3 L) :
    ‖u‖ ^ 2 = h1ValNormSq L u + h1GradNormSq L u := by
  have hnorm : ‖u‖ ^ 2 = ∫ x, ‖(u.1 x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ∂(μBox3 L) := by
    change ‖u.1‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)
  have hint_v : Integrable (fun x => ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2) (μBox3 L) := by
    have h1 := L2.integrable_inner (𝕜 := ℝ) (h1ValLp L u) (h1ValLp L u)
    refine h1.congr ?_
    filter_upwards [valProjCLM.coeFn_compLp u.1] with x hx
    change inner ℝ ((valProjCLM.compLp u.1) x) ((valProjCLM.compLp u.1) x) = _
    rw [hx]; simp [valProjCLM, sq]
  have hint_g : Integrable
      (fun x => ∑ i : Fin 3, ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2) (μBox3 L) := by
    have h1 := L2.integrable_inner (𝕜 := ℝ) (h1GradLp L u) (h1GradLp L u)
    refine h1.congr ?_
    filter_upwards [gradProjCLM.coeFn_compLp u.1] with x hx
    change inner ℝ ((gradProjCLM.compLp u.1) x) ((gradProjCLM.compLp u.1) x) = _
    rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [gradProjCLM, Real.norm_eq_abs, sq_abs]
  rw [hnorm, h1ValNormSq_eq_integral, h1GradNormSq_eq_integral, ← integral_add hint_v hint_g]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [Real.norm_eq_abs, sq_abs]

theorem h1ValNormSq_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    h1ValNormSq L (embH1 L hL u hu) = ∫ x in boxSetND b3 L, (u x) ^ 2 := by
  rw [h1ValNormSq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp] with x hx
  change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).toLp (jet4 u) x 0) ^ 2 = _
  rw [hx]; simp [jet4]

theorem h1GradNormSq_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    h1GradNormSq L (embH1 L hL u hu) =
      ∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec u x i) ^ 2 := by
  rw [h1GradNormSq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp] with x hx
  change (∑ i : Fin 3,
    ((memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).toLp (jet4 u) x i.succ) ^ 2) = _
  rw [hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [jet4]

/-- **Sharp `H¹₀(Q_L)` Poincaré Inequality:**
For EVERY `u ∈ H10Box3 L hL`,
`‖u‖_{L²(Q_L)}² ≤ (L² / 12) * ‖∇u‖_{L²(Q_L)}²`. -/
theorem h10_poincare_ineq {L : ℝ} (hL : 0 < L) {u : H1Box3 L} (hu : u ∈ H10Box3 L hL) :
    h1ValNormSq L u ≤ (L ^ 2 / 12) * h1GradNormSq L u := by
  refine H10Box3_closed_prop hL
    (isClosed_le (continuous_h1ValNormSq L) (continuous_const.mul (continuous_h1GradNormSq L)))
    (fun e he hb => ?_) u hu
  change h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num))) ≤
    (L ^ 2 / 12) * h1GradNormSq L (embH1 L hL e (he.of_le (by norm_num)))
  rw [h1ValNormSq_embH1 hL (he.of_le (by norm_num)),
    h1GradNormSq_embH1 hL (he.of_le (by norm_num))]
  have hp := box_poincare_ineq_ND b3 hL he hb
  have h12 : (4 * ((2 + 1 : ℕ) : ℝ)) = 12 := by norm_num
  rw [h12] at hp
  have hgrad : (∫ x in boxSetND b3 L, ∑ j : Fin 3, (fderiv ℝ e x (b3 j)) ^ 2) =
      ∫ x in boxSetND b3 L, ∑ i : Fin 3, (gradVec e x i) ^ 2 := by
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
      Finset.sum_congr rfl fun j _ => ?_
    have hb3 : b3 j = EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [b3, EuclideanSpace.basisFun_apply]
    simp [gradVec, hb3]
  rwa [hgrad] at hp

/-- `H¹(Q_L)` norm coercivity from the gradient seminorm on `H¹₀(Q_L)`. -/
theorem h10_norm_sq_le_grad {L : ℝ} (hL : 0 < L) {u : H1Box3 L} (hu : u ∈ H10Box3 L hL) :
    ‖u‖ ^ 2 ≤ (1 + L ^ 2 / 12) * h1GradNormSq L u := by
  rw [h1_norm_sq_eq]
  linarith [h10_poincare_ineq hL hu]

/-- Pointwise symmetric positive-definite Cauchy–Schwarz for an elliptic matrix `A x`. -/
private lemma abs_aniso_quad_le {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ, c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M.mulVec v) ∧
      dotProduct v (M.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    (v w : Fin 3 → ℝ) :
    |dotProduct v (M.mulVec w)| ≤
      C_max * Real.sqrt (∑ i : Fin 3, v i ^ 2) * Real.sqrt (∑ i : Fin 3, w i ^ 2) := by
  have hQnn : ∀ z : Fin 3 → ℝ, 0 ≤ dotProduct z (M.mulVec z) := fun z =>
    le_trans (mul_nonneg hc_min.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hM_ell z).1
  have hsym : ∀ a b : Fin 3 → ℝ,
      dotProduct a (M.mulVec b) = dotProduct b (M.mulVec a) := fun a b => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_sym.eq, dotProduct_comm]
  have hcs_sq : (dotProduct v (M.mulVec w)) ^ 2 ≤
      dotProduct v (M.mulVec v) * dotProduct w (M.mulVec w) := by
    by_cases hw0 : dotProduct w (M.mulVec w) = 0
    · have hdisc : ∀ t : ℝ, 0 ≤ dotProduct v (M.mulVec v) + 2 * t * dotProduct v (M.mulVec w) := by
        intro t
        have hnn := hQnn (v + t • w)
        have hexp : dotProduct (v + t • w) (M.mulVec (v + t • w)) =
            dotProduct v (M.mulVec v) + 2 * t * dotProduct v (M.mulVec w) +
              t ^ 2 * dotProduct w (M.mulVec w) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
            hsym w v]
          simp only [smul_eq_mul]; ring
        rw [hexp, hw0, mul_zero, add_zero] at hnn
        exact hnn
      have hvw0 : dotProduct v (M.mulVec w) = 0 := by
        by_contra hne
        have h1 := hdisc (-(dotProduct v (M.mulVec v) + 1) / (2 * dotProduct v (M.mulVec w)))
        have hmul : 2 * (-(dotProduct v (M.mulVec v) + 1) / (2 * dotProduct v (M.mulVec w))) *
            dotProduct v (M.mulVec w) = -(dotProduct v (M.mulVec v) + 1) := by
          field_simp [hne]
        linarith
      rw [hvw0, hw0]; norm_num
    · have hwp : 0 < dotProduct w (M.mulVec w) := lt_of_le_of_ne (hQnn w) (Ne.symm hw0)
      set t : ℝ := -dotProduct v (M.mulVec w) / dotProduct w (M.mulVec w)
      have hnn := hQnn (v + t • w)
      have hexp : dotProduct (v + t • w) (M.mulVec (v + t • w)) =
          dotProduct v (M.mulVec v) + 2 * t * dotProduct v (M.mulVec w) +
            t ^ 2 * dotProduct w (M.mulVec w) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
          hsym w v]
        simp only [smul_eq_mul]; ring
      rw [hexp] at hnn
      have hmul := mul_nonneg hnn hwp.le
      have hsimp : (dotProduct v (M.mulVec v) + 2 * t * dotProduct v (M.mulVec w) +
          t ^ 2 * dotProduct w (M.mulVec w)) * dotProduct w (M.mulVec w) =
          dotProduct v (M.mulVec v) * dotProduct w (M.mulVec w) -
            (dotProduct v (M.mulVec w)) ^ 2 := by
        dsimp only [t]; field_simp [hwp.ne']; ring
      linarith
  have hCnn : 0 ≤ C_max := by
    have h1 := (hM_ell ![1, 0, 0]).1; have h2 := (hM_ell ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2; linarith
  have hle_sq : (dotProduct v (M.mulVec w)) ^ 2 ≤
      (C_max * Real.sqrt (∑ i : Fin 3, v i ^ 2) * Real.sqrt (∑ i : Fin 3, w i ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc (dotProduct v (M.mulVec w)) ^ 2
        ≤ dotProduct v (M.mulVec v) * dotProduct w (M.mulVec w) := hcs_sq
      _ ≤ (C_max * ∑ i : Fin 3, v i ^ 2) * (C_max * ∑ i : Fin 3, w i ^ 2) :=
          mul_le_mul (hM_ell v).2 (hM_ell w).2 (hQnn w)
            (mul_nonneg hCnn (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = C_max ^ 2 * (∑ i : Fin 3, v i ^ 2) * (∑ i : Fin 3, w i ^ 2) := by ring
  have hrhsnn : 0 ≤ C_max * Real.sqrt (∑ i : Fin 3, v i ^ 2) * Real.sqrt (∑ i : Fin 3, w i ^ 2) :=
    mul_nonneg (mul_nonneg hCnn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [← sq_abs] at hle_sq
  nlinarith [abs_nonneg (dotProduct v (M.mulVec w))]

/-- Pointwise operator norm bound `‖A x · v‖ ≤ C_max ‖v‖` for symmetric uniformly elliptic `A`. -/
private lemma norm_mulVec_le_of_elliptic {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ, c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M.mulVec v) ∧
      dotProduct v (M.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(WithLp.toLp 2 (M.mulVec v.ofLp) : EuclideanSpace ℝ (Fin 3))‖ ≤ C_max * ‖v‖ := by
  set w : Fin 3 → ℝ := M.mulVec v.ofLp
  have hCnn : 0 ≤ C_max := by
    have h1 := (hM_ell ![1, 0, 0]).1; have h2 := (hM_ell ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2; linarith
  have hw_sq : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ∑ i : Fin 3, w i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hdot : dotProduct w (M.mulVec v.ofLp) = ∑ i : Fin 3, w i ^ 2 := by
    simp [dotProduct, w, sq]
  have hcs := abs_aniso_quad_le hc_min hM_sym hM_ell w v.ofLp
  rw [hdot, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← hw_sq, ← hv_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hcs
  by_cases h0 : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 3))‖ = 0
  · rw [h0]; exact mul_nonneg hCnn (norm_nonneg _)
  · have hp : 0 < ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 3))‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Pointwise multiplication of an `L²(Q_L; ℝ³)` vector field by a continuous uniformly elliptic
matrix field `A : AnisoMatR 3`, as a bounded linear operator on `L²(Q_L; ℝ³)`. -/
private noncomputable def mulAnisoLp {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) :
    Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L) →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L) := by
  have hCnn : 0 ≤ C_max := by
    have h1 := ((hE 0).2 ![1, 0, 0]).1; have h2 := ((hE 0).2 ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2; linarith
  have hmeas : ∀ g : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L),
      AEStronglyMeasurable
        (fun x => (WithLp.toLp 2 ((A x).mulVec (g x).ofLp) : EuclideanSpace ℝ (Fin 3)))
        (μBox3 L) := fun g => by
    have h1 : AEStronglyMeasurable (fun x => (g x).ofLp) (μBox3 L) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g)
    have hcomp : ∀ i : Fin 3, AEStronglyMeasurable
        (fun x => ∑ j : Fin 3, A x i j * (g x) j) (μBox3 L) := fun i =>
      Finset.aestronglyMeasurable_sum Finset.univ fun j _ =>
        (hA_cont i j).aestronglyMeasurable.mul
          ((continuous_apply j).comp_aestronglyMeasurable h1)
    have hsum_eq : (fun x => (WithLp.toLp 2 ((A x).mulVec (g x).ofLp) :
          EuclideanSpace ℝ (Fin 3))) =
        fun x => ∑ i : Fin 3,
          (∑ j : Fin 3, A x i j * (g x) j) • EuclideanSpace.single i (1 : ℝ) := by
      funext x; ext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
    rw [hsum_eq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
      (hcomp i).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hmem : ∀ g : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L),
      MemLp (fun x => (WithLp.toLp 2 ((A x).mulVec (g x).ofLp) : EuclideanSpace ℝ (Fin 3)))
        2 (μBox3 L) := fun g => by
    refine ((Lp.memLp g).norm.const_mul C_max).mono' (hmeas g) (Eventually.of_forall fun x => ?_)
    exact norm_mulVec_le_of_elliptic hc_min (hE x).1 (hE x).2 (g x)
  refine LinearMap.mkContinuous
    { toFun := fun g => (hmem g).toLp _
      map_add' := fun g₁ g₂ => by
        apply Lp.ext
        filter_upwards [(hmem (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((hmem g₁).toLp _) ((hmem g₂).toLp _),
          (hmem g₁).coeFn_toLp, (hmem g₂).coeFn_toLp, Lp.coeFn_add g₁ g₂] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
        ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c g => by
        apply Lp.ext
        filter_upwards [(hmem (c • g)).coeFn_toLp, Lp.coeFn_smul c ((hmem g).toLp _),
          (hmem g).coeFn_toLp, Lp.coeFn_smul c g] with x h1 h2 h3 h4
        dsimp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
        ext i; simp [Matrix.mulVec_smul] }
    C_max fun g => by
      have hnorm : ‖(hmem g).toLp _‖ ≤ ‖C_max • g‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        have he : eLpNorm ((hmem g).toLp _) 2 (μBox3 L) ≤ eLpNorm (C_max • g) 2 (μBox3 L) := by
          refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
          filter_upwards [(hmem g).coeFn_toLp, Lp.coeFn_smul C_max g] with x h1 h2
          rw [h1, h2, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hCnn]
          exact norm_mulVec_le_of_elliptic hc_min (hE x).1 (hE x).2 (g x)
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (C_max • g)) he
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hCnn] using hnorm

private lemma mulAnisoLp_coeFn {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)) :
    (mulAnisoLp hc_min hA_cont hE g) =ᵐ[μBox3 L]
      (fun x => (WithLp.toLp 2 ((A x).mulVec (g x).ofLp) : EuclideanSpace ℝ (Fin 3))) := by
  unfold mulAnisoLp
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

private lemma mulAnisoLp_norm_le {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)) :
    ‖mulAnisoLp hc_min hA_cont hE g‖ ≤ C_max * ‖g‖ := by
  have hCnn : 0 ≤ C_max := by
    have h1 := ((hE 0).2 ![1, 0, 0]).1; have h2 := ((hE 0).2 ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2; linarith
  have hnorm : ‖mulAnisoLp hc_min hA_cont hE g‖ ≤ ‖C_max • g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    have he : eLpNorm (mulAnisoLp hc_min hA_cont hE g) 2 (μBox3 L) ≤
        eLpNorm (C_max • g) 2 (μBox3 L) := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [mulAnisoLp_coeFn hc_min hA_cont hE g, Lp.coeFn_smul C_max g] with x h1 h2
      rw [h1, h2, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hCnn]
      exact norm_mulVec_le_of_elliptic hc_min (hE x).1 (hE x).2 (g x)
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (C_max • g)) he
  simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hCnn] using hnorm

private lemma h1GradLp_coeFn (L : ℝ) (u : H1Box3 L) :
    (h1GradLp L u) =ᵐ[μBox3 L] fun x => gradProjCLM (u.1 x) :=
  gradProjCLM.coeFn_compLp u.1

private lemma gradProjCLM_ofLp_eq (v : EuclideanSpace ℝ (Fin 4)) :
    (gradProjCLM v).ofLp = fun i : Fin 3 => v i.succ := rfl

private lemma inner_gradProjCLM_mulVec (a b : EuclideanSpace ℝ (Fin 4))
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    inner ℝ (gradProjCLM a) (WithLp.toLp 2 (M.mulVec (gradProjCLM b).ofLp) :
      EuclideanSpace ℝ (Fin 3)) =
    dotProduct (fun i : Fin 3 => a i.succ) (M.mulVec (fun j : Fin 3 => b j.succ)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [star_trivial, gradProjCLM_ofLp_eq]

/-- Weak anisotropic energy bilinear form on `H¹(Q_L)`:
`h1AnisoBilin L A u v := ∫_{Q_L} (∇u(x))ᵀ A(x) (∇v(x)) dx`. -/
noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (u v : H1Box3 L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

/-- Representation of `h1AnisoBilin` as an `L²` inner product via `mulAnisoLp`. -/
private lemma h1AnisoBilin_eq_inner {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (u v : H1Box3 L) :
    h1AnisoBilin L A u v =
      ⟪h1GradLp L u, mulAnisoLp hc_min hA_cont hE (h1GradLp L v)⟫ := by
  rw [MeasureTheory.L2.inner_def]
  unfold h1AnisoBilin
  refine integral_congr_ae ?_
  have hmem_v := mulAnisoLp_coeFn hc_min hA_cont hE (h1GradLp L v)
  filter_upwards [h1GradLp_coeFn L u, h1GradLp_coeFn L v, hmem_v] with x hu hv hmv
  rw [hmv, hu, hv, inner_gradProjCLM_mulVec]

/-- `h1AnisoBilin` agrees with the classical weak integral `anisoWeakBilin` on embedded `C¹`
functions. -/
theorem h1AnisoBilin_embH1 {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3)
    {u v : R3 → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    h1AnisoBilin L A (embH1 L hL u hu) (embH1 L hL v hv) = anisoWeakBilin L A u v := by
  unfold h1AnisoBilin anisoWeakBilin anisoWeakEnergy
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hv)).coeFn_toLp] with x h1 h2
  change dotProduct (fun i : Fin 3 =>
      ((memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).toLp (jet4 u) x) i.succ)
    ((A x).mulVec (fun j : Fin 3 =>
      ((memLp_two_μBox3_of_continuous L (continuous_jet4 hv)).toLp (jet4 v) x) j.succ)) = _
  rw [h1, h2]
  simp [jet4]

theorem h1AnisoBilin_symm {L : ℝ} {A : AnisoMatR 3} (hS : ∀ x, (A x).IsSymm)
    (u v : H1Box3 L) : h1AnisoBilin L A u v = h1AnisoBilin L A v u := by
  unfold h1AnisoBilin
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hS x).eq, dotProduct_comm]

theorem h1AnisoBilin_add_left {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (u₁ u₂ v : H1Box3 L) :
    h1AnisoBilin L A (u₁ + u₂) v = h1AnisoBilin L A u₁ v + h1AnisoBilin L A u₂ v := by
  simp only [h1AnisoBilin_eq_inner hc_min hA_cont hE, map_add, inner_add_left]

theorem h1AnisoBilin_add_right {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (u v₁ v₂ : H1Box3 L) :
    h1AnisoBilin L A u (v₁ + v₂) = h1AnisoBilin L A u v₁ + h1AnisoBilin L A u v₂ := by
  simp only [h1AnisoBilin_eq_inner hc_min hA_cont hE, map_add, inner_add_right]

theorem h1AnisoBilin_sub_left {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (u₁ u₂ v : H1Box3 L) :
    h1AnisoBilin L A (u₁ - u₂) v = h1AnisoBilin L A u₁ v - h1AnisoBilin L A u₂ v := by
  simp only [h1AnisoBilin_eq_inner hc_min hA_cont hE, map_sub, inner_sub_left]

theorem h1AnisoBilin_sub_right {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (u v₁ v₂ : H1Box3 L) :
    h1AnisoBilin L A u (v₁ - v₂) = h1AnisoBilin L A u v₁ - h1AnisoBilin L A u v₂ := by
  simp only [h1AnisoBilin_eq_inner hc_min hA_cont hE, map_sub, inner_sub_right]

theorem h1AnisoBilin_smul_left {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (c : ℝ) (u v : H1Box3 L) :
    h1AnisoBilin L A (c • u) v = c * h1AnisoBilin L A u v := by
  simp only [h1AnisoBilin_eq_inner hc_min hA_cont hE, map_smul, inner_smul_left,
    RCLike.conj_to_real]

theorem h1AnisoBilin_smul_right {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (c : ℝ) (u v : H1Box3 L) :
    h1AnisoBilin L A u (c • v) = c * h1AnisoBilin L A u v := by
  simp only [h1AnisoBilin_eq_inner hc_min hA_cont hE, map_smul, inner_smul_right]

/-- Gradient Cauchy–Schwarz bound on `h1AnisoBilin`. -/
theorem abs_h1AnisoBilin_le {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (u v : H1Box3 L) :
    |h1AnisoBilin L A u v| ≤
      C_max * Real.sqrt (h1GradNormSq L u) * Real.sqrt (h1GradNormSq L v) := by
  rw [h1AnisoBilin_eq_inner hc_min hA_cont hE]
  have hCnn : 0 ≤ C_max := by
    have h1 := ((hE 0).2 ![1, 0, 0]).1; have h2 := ((hE 0).2 ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2; linarith
  have h1 : |⟪h1GradLp L u, mulAnisoLp hc_min hA_cont hE (h1GradLp L v)⟫| ≤
      ‖h1GradLp L u‖ * ‖mulAnisoLp hc_min hA_cont hE (h1GradLp L v)‖ :=
    abs_real_inner_le_norm _ _
  have h2 : ‖mulAnisoLp hc_min hA_cont hE (h1GradLp L v)‖ ≤ C_max * ‖h1GradLp L v‖ :=
    mulAnisoLp_norm_le hc_min hA_cont hE (h1GradLp L v)
  unfold h1GradNormSq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  calc |⟪h1GradLp L u, mulAnisoLp hc_min hA_cont hE (h1GradLp L v)⟫|
      ≤ ‖h1GradLp L u‖ * (C_max * ‖h1GradLp L v‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ = C_max * ‖h1GradLp L u‖ * ‖h1GradLp L v‖ := by ring

/-- Lower ellipticity bound `c_min * ‖∇u‖_{L²}² ≤ h1AnisoBilin L A u u`. -/
theorem h1AnisoBilin_ge_elliptic {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (u : H1Box3 L) :
    c_min * h1GradNormSq L u ≤ h1AnisoBilin L A u u := by
  rw [h1GradNormSq_eq_integral, ← integral_const_mul]
  have hint_l : Integrable
      (fun x => c_min * ∑ i : Fin 3,
        ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2) (μBox3 L) := by
    have h1 := L2.integrable_inner (𝕜 := ℝ) (h1GradLp L u) (h1GradLp L u)
    refine (h1.const_mul c_min).congr ?_
    filter_upwards [gradProjCLM.coeFn_compLp u.1] with x hx
    change c_min * inner ℝ ((gradProjCLM.compLp u.1) x) ((gradProjCLM.compLp u.1) x) = _
    rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    simp [gradProjCLM, Real.norm_eq_abs, sq_abs]
  have hint_r : Integrable (fun x =>
      dotProduct (fun i : Fin 3 => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
        ((A x).mulVec (fun j : Fin 3 => (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ))) (μBox3 L) := by
    have h1 := L2.integrable_inner (𝕜 := ℝ) (h1GradLp L u)
      (mulAnisoLp hc_min hA_cont hE (h1GradLp L u))
    refine h1.congr ?_
    have hmem := mulAnisoLp_coeFn hc_min hA_cont hE (h1GradLp L u)
    filter_upwards [h1GradLp_coeFn L u, hmem] with x hu hm
    rw [hm, hu, inner_gradProjCLM_mulVec]
  refine integral_mono_ae hint_l hint_r (Eventually.of_forall fun x => ?_)
  exact ((hE x).2 (fun i : Fin 3 => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)).1

/-- Continuity of `v ↦ h1AnisoBilin L A u v` on `H1Box3 L`. -/
theorem continuous_h1AnisoBilin_right {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (u : H1Box3 L) :
    Continuous (fun v : H1Box3 L => h1AnisoBilin L A u v) := by
  have heq : (fun v : H1Box3 L => h1AnisoBilin L A u v) =
      fun v => ⟪h1GradLp L u, mulAnisoLp hc_min hA_cont hE (h1GradLp L v)⟫ :=
    funext fun v => h1AnisoBilin_eq_inner hc_min hA_cont hE u v
  rw [heq]
  exact continuous_const.inner
    ((mulAnisoLp hc_min hA_cont hE).continuous.comp (h1GradLp L).continuous)

/-- **General Real Hilbert-Space Lax–Milgram Theorem (via Riesz + Banach Contraction):**
On ANY complete real inner product space `H`, for any bounded coercive bilinear form `B`
(`|B u v| ≤ M ‖u‖ ‖v‖`, `α ‖u‖² ≤ B u u` with `0 < α`) and any continuous linear functional
`ℓ : StrongDual ℝ H`, there exists a **UNIQUE** `u : H` satisfying `∀ v : H, B u v = ℓ v`. -/
theorem hilbert_lax_milgram_exists_unique {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {α M : ℝ} (hα : 0 < α) (hM : 0 < M)
    (B : H →L[ℝ] H →L[ℝ] ℝ)
    (hB_bd : ∀ u v : H, |B u v| ≤ M * ‖u‖ * ‖v‖)
    (hB_coerc : ∀ u : H, α * ‖u‖ ^ 2 ≤ B u u)
    (ℓ : StrongDual ℝ H) :
    ∃! u : H, ∀ v : H, B u v = ℓ v := by
  -- Riesz operator T : H →L[ℝ] H with ⟪T u, v⟫ = B u v, and f : H with ⟪f, v⟫ = ℓ v.
  let toD := InnerProductSpace.toDual ℝ H
  let T : H →L[ℝ] H := toD.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp B
  let f : H := toD.symm ℓ
  have hT_inner : ∀ u v : H, ⟪T u, v⟫ = B u v := fun u v => by
    have h1 : toD (T u) v = ⟪T u, v⟫ := rfl
    rw [← h1]
    change toD (toD.symm (B u)) v = B u v
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hf_inner : ∀ v : H, ⟪f, v⟫ = ℓ v := fun v => by
    have h1 : toD f v = ⟪f, v⟫ := rfl
    rw [← h1]
    change toD (toD.symm ℓ) v = ℓ v
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hT_norm : ∀ u : H, ‖T u‖ ≤ M * ‖u‖ := fun u => by
    have h1 : ‖T u‖ = ‖B u‖ := toD.symm.norm_map (B u)
    rw [h1]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM.le (norm_nonneg u)) fun v => ?_
    rw [Real.norm_eq_abs]; exact hB_bd u v
  -- Step size τ = α / (M² + α²) guarantees contraction factor √(1 - α² / (M² + α²)) < 1!
  let M' : ℝ := Real.sqrt (M ^ 2 + α ^ 2)
  have hM'_pos : 0 < M' := Real.sqrt_pos.mpr (by positivity)
  have hM_le_M' : M ≤ M' := by
    rw [← Real.sqrt_sq hM.le]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg α])
  have hα_lt_M' : α < M' := by
    rw [← Real.sqrt_sq hα.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg α) (by linarith [sq_pos_of_pos hM])
  let τ : ℝ := α / M' ^ 2
  have hτ_pos : 0 < τ := div_pos hα (sq_pos_of_pos hM'_pos)
  let q_sq : ℝ := 1 - α ^ 2 / M' ^ 2
  have hq_sq_pos : 0 < q_sq := by
    dsimp only [q_sq]
    have hlt : α ^ 2 / M' ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hM'_pos)).mpr
      (sq_lt_sq' (by linarith) hα_lt_M')
    linarith
  have hq_lt_one : Real.sqrt q_sq < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    dsimp only [q_sq]
    have hpos : 0 < α ^ 2 / M' ^ 2 := div_pos (sq_pos_of_pos hα) (sq_pos_of_pos hM'_pos)
    linarith
  let K : NNReal := ⟨Real.sqrt q_sq, Real.sqrt_nonneg _⟩
  have hK : K < 1 := hq_lt_one
  let S : H → H := fun u => u - τ • (T u - f)
  have hS_contr : ContractingWith K S := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    set w : H := u - v
    have hSw : S u - S v = w - τ • T w := by
      dsimp only [S, w]; rw [map_sub]; abel_nf; module
    rw [hSw]
    have hsq : ‖w - τ • T w‖ ^ 2 ≤ q_sq * ‖w‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hτ_pos, mul_pow,
        inner_smul_right, real_inner_comm (T w) w, hT_inner w w]
      have h1 : α * ‖w‖ ^ 2 ≤ B w w := hB_coerc w
      have h2 : ‖T w‖ ^ 2 ≤ M' ^ 2 * ‖w‖ ^ 2 := by
        have htw := (hT_norm w).trans (mul_le_mul_of_nonneg_right hM_le_M' (norm_nonneg w))
        have := pow_le_pow_left₀ (norm_nonneg _) htw 2
        simpa [mul_pow] using this
      have hcalc : ‖w‖ ^ 2 - 2 * (τ * B w w) + τ ^ 2 * ‖T w‖ ^ 2 ≤
          ‖w‖ ^ 2 - 2 * τ * (α * ‖w‖ ^ 2) + τ ^ 2 * (M' ^ 2 * ‖w‖ ^ 2) := by
        nlinarith [sq_nonneg τ]
      have hid : ‖w‖ ^ 2 - 2 * τ * (α * ‖w‖ ^ 2) + τ ^ 2 * (M' ^ 2 * ‖w‖ ^ 2) =
          q_sq * ‖w‖ ^ 2 := by
        dsimp only [τ, q_sq]; field_simp [hM'_pos.ne']; ring
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hq_sq_pos.le,
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt
  obtain ⟨u, hu_fix, _, _⟩ := hS_contr.exists_fixedPoint 0 (edist_ne_top _ _)
  have hu_sol : ∀ v : H, B u v = ℓ v := fun v => by
    have hTu : T u - f = 0 := by
      have hsub : τ • (T u - f) = 0 := by
        have hfix : u - τ • (T u - f) = u := hu_fix
        have := sub_eq_zero.mpr hfix
        simpa using this
      exact (smul_eq_zero.mp hsub).resolve_left hτ_pos.ne'
    have hTeq : T u = f := sub_eq_zero.mp hTu
    rw [← hT_inner, hTeq, hf_inner]
  refine ⟨u, hu_sol, fun u' hu' => ?_⟩
  have hdiff : B (u' - u) (u' - u) = 0 := by
    rw [map_sub B u' u, sub_apply, hu', hu_sol, sub_self]
  have hcoerc := hB_coerc (u' - u)
  rw [hdiff] at hcoerc
  have hn0 : ‖u' - u‖ = 0 := by
    have : ‖u' - u‖ ^ 2 ≤ 0 := by nlinarith
    have hsq0 : ‖u' - u‖ ^ 2 = 0 := le_antisymm this (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  exact sub_eq_zero.mp (norm_eq_zero.mp hn0)

/-- The bilinear form `h1AnisoBilin` packaged as a continuous bilinear map on `H10Box3 L hL`. -/
private noncomputable def h10AnisoBilinCLM {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) :
    H10Box3 L hL →L[ℝ] H10Box3 L hL →L[ℝ] ℝ := by
  have hCnn : 0 ≤ C_max := by
    have h1 := ((hE 0).2 ![1, 0, 0]).1; have h2 := ((hE 0).2 ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2; linarith
  have hgrad_le : ∀ u : H1Box3 L, Real.sqrt (h1GradNormSq L u) ≤ ‖u‖ := fun u => by
    have hsq : h1GradNormSq L u ≤ ‖u‖ ^ 2 := by
      rw [h1_norm_sq_eq]; unfold h1ValNormSq; linarith [sq_nonneg ‖h1ValLp L u‖]
    simpa [Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_le_sqrt hsq
  let B_lin : H10Box3 L hL →ₗ[ℝ] H10Box3 L hL →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => h1AnisoBilin L A u.1 v.1
          map_add' := fun v₁ v₂ => h1AnisoBilin_add_right hc_min hA_cont hE u.1 v₁.1 v₂.1
          map_smul' := fun c v => h1AnisoBilin_smul_right hc_min hA_cont hE c u.1 v.1 }
      map_add' := fun u₁ u₂ => by
        ext v; exact h1AnisoBilin_add_left hc_min hA_cont hE u₁.1 u₂.1 v.1
      map_smul' := fun c u => by
        ext v; exact h1AnisoBilin_smul_left hc_min hA_cont hE c u.1 v.1 }
  refine LinearMap.mkContinuous₂ B_lin
    C_max fun u v => by
      change |h1AnisoBilin L A u.1 v.1| ≤ C_max * ‖u.1‖ * ‖v.1‖
      exact (abs_h1AnisoBilin_le hc_min hA_cont hE u.1 v.1).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hgrad_le u.1) hCnn) (hgrad_le v.1)
          (Real.sqrt_nonneg _) (mul_nonneg hCnn (norm_nonneg u.1)))

/-- Linear functional `v ↦ h1AnisoBilin L A g v` on `H10Box3 L hL`. -/
private noncomputable def h10BdryFuncCLM {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g : H1Box3 L) :
    StrongDual ℝ (H10Box3 L hL) := by
  have hCnn : 0 ≤ C_max := by
    have h1 := ((hE 0).2 ![1, 0, 0]).1; have h2 := ((hE 0).2 ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2; linarith
  have hgrad_le : ∀ u : H1Box3 L, Real.sqrt (h1GradNormSq L u) ≤ ‖u‖ := fun u => by
    have hsq : h1GradNormSq L u ≤ ‖u‖ ^ 2 := by
      rw [h1_norm_sq_eq]; unfold h1ValNormSq; linarith [sq_nonneg ‖h1ValLp L u‖]
    simpa [Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_le_sqrt hsq
  refine LinearMap.mkContinuous
    { toFun := fun v : H10Box3 L hL => h1AnisoBilin L A g v.1
      map_add' := fun v₁ v₂ => h1AnisoBilin_add_right hc_min hA_cont hE g v₁.1 v₂.1
      map_smul' := fun c v => h1AnisoBilin_smul_right hc_min hA_cont hE c g v.1 }
    (C_max * ‖g‖) fun v => by
      change |h1AnisoBilin L A g v.1| ≤ C_max * ‖g‖ * ‖v.1‖
      exact (abs_h1AnisoBilin_le hc_min hA_cont hE g v.1).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hgrad_le g) hCnn) (hgrad_le v.1)
          (Real.sqrt_nonneg _) (mul_nonneg hCnn (norm_nonneg g)))

/-- **Existence and Uniqueness of the Weak `H¹(Q_L)` Anisotropic Dirichlet Solution:**
For EVERY `L > 0`, EVERY continuous uniformly elliptic symmetric matrix field `A : AnisoMatR 3`,
and EVERY boundary datum `g ∈ H¹(Q_L)` (with ZERO smoothness required on `A` or `u`), there
exists a **UNIQUE** `u ∈ H¹(Q_L)` such that `u - g ∈ H¹₀(Q_L)` and
`∀ e ∈ H¹₀(Q_L), ∫_{Q_L} (∇u)ᵀ A (∇e) dx = 0`. -/
theorem exists_unique_weakAnisoDirichletLift {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g : H1Box3 L) :
    ∃! u : H1Box3 L, u - g ∈ H10Box3 L hL ∧
      ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0 := by
  have hCpos : 0 < C_max := by
    have h1 := ((hE 0).2 ![1, 0, 0]).1; have h2 := ((hE 0).2 ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2; linarith
  have hgrad_le : ∀ u : H1Box3 L, Real.sqrt (h1GradNormSq L u) ≤ ‖u‖ := fun u => by
    have hsq : h1GradNormSq L u ≤ ‖u‖ ^ 2 := by
      rw [h1_norm_sq_eq]; unfold h1ValNormSq; linarith [sq_nonneg ‖h1ValLp L u‖]
    simpa [Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_le_sqrt hsq
  let α : ℝ := c_min / (1 + L ^ 2 / 12)
  have hα : 0 < α := div_pos hc_min (by positivity)
  have hB_bd : ∀ u v : H10Box3 L hL,
      |h10AnisoBilinCLM hL hc_min hA_cont hE u v| ≤ C_max * ‖u‖ * ‖v‖ := fun u v => by
    change |h1AnisoBilin L A u.1 v.1| ≤ C_max * ‖u.1‖ * ‖v.1‖
    exact (abs_h1AnisoBilin_le hc_min hA_cont hE u.1 v.1).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hgrad_le u.1) hCpos.le) (hgrad_le v.1)
        (Real.sqrt_nonneg _) (mul_nonneg hCpos.le (norm_nonneg u.1)))
  have hB_coerc : ∀ u : H10Box3 L hL,
      α * ‖u‖ ^ 2 ≤ h10AnisoBilinCLM hL hc_min hA_cont hE u u := fun u => by
    change α * ‖u.1‖ ^ 2 ≤ h1AnisoBilin L A u.1 u.1
    have hp := h10_norm_sq_le_grad hL u.2
    have hell := h1AnisoBilin_ge_elliptic hc_min hA_cont hE u.1
    have hpos : 0 < 1 + L ^ 2 / 12 := by positivity
    have hstep : α * ‖u.1‖ ^ 2 ≤ c_min * h1GradNormSq L u.1 := by
      dsimp only [α]
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    exact hstep.trans hell
  obtain ⟨e₀, he₀, he₀_uniq⟩ := hilbert_lax_milgram_exists_unique hα hCpos
    (h10AnisoBilinCLM hL hc_min hA_cont hE) hB_bd hB_coerc
    (h10BdryFuncCLM hL hc_min hA_cont hE g)
  refine ⟨g - e₀.1, ⟨?_, ?_⟩, ?_⟩
  · have hsub : (g - e₀.1) - g = -e₀.1 := by abel
    rw [hsub]; exact (H10Box3 L hL).neg_mem e₀.2
  · intro e he
    rw [h1AnisoBilin_sub_left hc_min hA_cont hE]
    have h1 : h1AnisoBilin L A e₀.1 e = h1AnisoBilin L A g e := he₀ ⟨e, he⟩
    linarith
  · intro u ⟨hu_tr, hu_harm⟩
    have hge : g - u ∈ H10Box3 L hL := by
      have : g - u = -(u - g) := by abel
      rw [this]; exact (H10Box3 L hL).neg_mem hu_tr
    have hsol : ∀ v : H10Box3 L hL,
        h10AnisoBilinCLM hL hc_min hA_cont hE ⟨g - u, hge⟩ v =
          h10BdryFuncCLM hL hc_min hA_cont hE g v := fun v => by
      change h1AnisoBilin L A (g - u) v.1 = h1AnisoBilin L A g v.1
      rw [h1AnisoBilin_sub_left hc_min hA_cont hE, hu_harm v.1 v.2, sub_zero]
    have heq : (⟨g - u, hge⟩ : H10Box3 L hL) = e₀ := he₀_uniq ⟨g - u, hge⟩ hsol
    have hval : g - u = e₀.1 := congrArg Subtype.val heq
    have : u = g - (g - u) := by abel
    rw [this, hval]

/-- The unique weak `A`-harmonic `H¹(Q_L)` Dirichlet lift `u_g ∈ g + H¹₀(Q_L)`. -/
noncomputable def weakAnisoDirichletLift {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g : H1Box3 L) : H1Box3 L :=
  (exists_unique_weakAnisoDirichletLift hL hc_min hA_cont hE g).choose

theorem weakAnisoDirichletLift_sub_mem {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g : H1Box3 L) :
    weakAnisoDirichletLift hL hc_min hA_cont hE g - g ∈ H10Box3 L hL :=
  (exists_unique_weakAnisoDirichletLift hL hc_min hA_cont hE g).choose_spec.1.1

theorem weakAnisoDirichletLift_harmonic {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g : H1Box3 L) :
    ∀ e ∈ H10Box3 L hL,
      h1AnisoBilin L A (weakAnisoDirichletLift hL hc_min hA_cont hE g) e = 0 :=
  (exists_unique_weakAnisoDirichletLift hL hc_min hA_cont hE g).choose_spec.1.2

theorem weakAnisoDirichletLift_unique {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) {g u : H1Box3 L}
    (htr : u - g ∈ H10Box3 L hL)
    (hharm : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0) :
    u = weakAnisoDirichletLift hL hc_min hA_cont hE g :=
  (exists_unique_weakAnisoDirichletLift hL hc_min hA_cont hE g).choose_spec.2 u ⟨htr, hharm⟩

theorem weakAnisoDirichletLift_congr_trace {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) {g₁ g₂ : H1Box3 L}
    (htr : g₁ - g₂ ∈ H10Box3 L hL) :
    weakAnisoDirichletLift hL hc_min hA_cont hE g₁ =
      weakAnisoDirichletLift hL hc_min hA_cont hE g₂ := by
  refine weakAnisoDirichletLift_unique hL hc_min hA_cont hE ?_
    (weakAnisoDirichletLift_harmonic hL hc_min hA_cont hE g₁)
  have hsplit : weakAnisoDirichletLift hL hc_min hA_cont hE g₁ - g₂ =
      (weakAnisoDirichletLift hL hc_min hA_cont hE g₁ - g₁) + (g₁ - g₂) := by abel
  rw [hsplit]
  exact (H10Box3 L hL).add_mem (weakAnisoDirichletLift_sub_mem hL hc_min hA_cont hE g₁) htr

/-- The smooth upper-corner squared-distance trace `g(x) = ‖x - (L/2, L/2, L/2)‖²` on `Q_L`,
which admits NO globally `C²` harmonic extension on the cube. -/
noncomputable def cornerSqTrace (L : ℝ) (x : R3) : ℝ :=
  ‖x - WithLp.toLp 2 ![L / 2, L / 2, L / 2]‖ ^ 2

theorem contDiff_cornerSqTrace (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cornerSqTrace L) := by
  unfold cornerSqTrace
  have heq : (fun x : R3 => ‖x - WithLp.toLp 2 ![L / 2, L / 2, L / 2]‖ ^ 2) =
      fun x => ∑ i : Fin 3, (x i - (![L / 2, L / 2, L / 2] : Fin 3 → ℝ) i) ^ 2 := by
    funext x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun i _ =>
    (((EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ).contDiff).sub contDiff_const).pow 2

/-- **Explicit Non-Vacuity Witness on the Corner Trace:**
For EVERY `L > 0` and EVERY continuous uniformly elliptic symmetric matrix field `A`, the corner
trace `cornerSqTrace L` embeds into `H¹(Q_L)` and admits a **UNIQUE** weak `A`-harmonic `H¹(Q_L)`
Dirichlet solution. -/
theorem corner_trace_dirichlet_solvable {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) :
    ∃! u : H1Box3 L,
      u - embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by simp)) ∈ H10Box3 L hL ∧
      ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0 :=
  exists_unique_weakAnisoDirichletLift hL hc_min hA_cont hE
    (embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by simp)))

/-! ## Section 3: Weak Conormal DtN Pairing, Minimization, Alessandrini & Tartar Invariance -/

/-- **Weak Conormal Dirichlet-to-Neumann Pairing on `H¹(Q_L)`:**
`⟨Λ_A g, h⟩ := ∫_{Q_L} (∇u_g)ᵀ A (∇h) dx`, where `u_g ∈ g + H¹₀(Q_L)` is the unique proved weak
`A`-harmonic Dirichlet lift of `g`. -/
noncomputable def weakAnisoDtNPairing {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g h : H1Box3 L) : ℝ :=
  h1AnisoBilin L A (weakAnisoDirichletLift hL hc_min hA_cont hE g) h

/-- The weak conormal DtN pairing equals the Dirichlet energy pairing `B_A(u_g, u_h)`. -/
theorem weakAnisoDtNPairing_eq_energy {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g h : H1Box3 L) :
    weakAnisoDtNPairing hL hc_min hA_cont hE g h =
      h1AnisoBilin L A (weakAnisoDirichletLift hL hc_min hA_cont hE g)
        (weakAnisoDirichletLift hL hc_min hA_cont hE h) := by
  unfold weakAnisoDtNPairing
  set ug := weakAnisoDirichletLift hL hc_min hA_cont hE g
  set uh := weakAnisoDirichletLift hL hc_min hA_cont hE h
  have hdiff : h1AnisoBilin L A ug (uh - h) = 0 :=
    weakAnisoDirichletLift_harmonic hL hc_min hA_cont hE g (uh - h)
      (weakAnisoDirichletLift_sub_mem hL hc_min hA_cont hE h)
  rw [h1AnisoBilin_sub_right hc_min hA_cont hE] at hdiff
  linarith

/-- Symmetry of the weak conormal DtN pairing: `⟨Λ_A g, h⟩ = ⟨Λ_A h, g⟩`. -/
theorem weakAnisoDtNPairing_symm {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g h : H1Box3 L) :
    weakAnisoDtNPairing hL hc_min hA_cont hE g h =
      weakAnisoDtNPairing hL hc_min hA_cont hE h g := by
  rw [weakAnisoDtNPairing_eq_energy, weakAnisoDtNPairing_eq_energy,
    h1AnisoBilin_symm (fun x => (hE x).1)]

/-- Trace well-definedness: `⟨Λ_A g, h⟩` depends ONLY on the boundary trace classes of `g, h`
in `H¹(Q_L) / H¹₀(Q_L)`. -/
theorem weakAnisoDtNPairing_congr_trace {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) {g₁ g₂ h₁ h₂ : H1Box3 L}
    (hg : g₁ - g₂ ∈ H10Box3 L hL) (hh : h₁ - h₂ ∈ H10Box3 L hL) :
    weakAnisoDtNPairing hL hc_min hA_cont hE g₁ h₁ =
      weakAnisoDtNPairing hL hc_min hA_cont hE g₂ h₂ := by
  rw [weakAnisoDtNPairing_eq_energy, weakAnisoDtNPairing_eq_energy,
    weakAnisoDirichletLift_congr_trace hL hc_min hA_cont hE hg,
    weakAnisoDirichletLift_congr_trace hL hc_min hA_cont hE hh]

/-- Linearity of `weakAnisoDirichletLift`. -/
theorem weakAnisoDirichletLift_add {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g₁ g₂ : H1Box3 L) :
    weakAnisoDirichletLift hL hc_min hA_cont hE (g₁ + g₂) =
      weakAnisoDirichletLift hL hc_min hA_cont hE g₁ +
        weakAnisoDirichletLift hL hc_min hA_cont hE g₂ := by
  symm
  refine weakAnisoDirichletLift_unique hL hc_min hA_cont hE ?_ ?_
  · have hsplit : (weakAnisoDirichletLift hL hc_min hA_cont hE g₁ +
        weakAnisoDirichletLift hL hc_min hA_cont hE g₂) - (g₁ + g₂) =
        (weakAnisoDirichletLift hL hc_min hA_cont hE g₁ - g₁) +
          (weakAnisoDirichletLift hL hc_min hA_cont hE g₂ - g₂) := by abel
    rw [hsplit]
    exact (H10Box3 L hL).add_mem
      (weakAnisoDirichletLift_sub_mem hL hc_min hA_cont hE g₁)
      (weakAnisoDirichletLift_sub_mem hL hc_min hA_cont hE g₂)
  · intro e he
    rw [h1AnisoBilin_add_left hc_min hA_cont hE,
      weakAnisoDirichletLift_harmonic hL hc_min hA_cont hE g₁ e he,
      weakAnisoDirichletLift_harmonic hL hc_min hA_cont hE g₂ e he, add_zero]

theorem weakAnisoDirichletLift_sub {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g₁ g₂ : H1Box3 L) :
    weakAnisoDirichletLift hL hc_min hA_cont hE (g₁ - g₂) =
      weakAnisoDirichletLift hL hc_min hA_cont hE g₁ -
        weakAnisoDirichletLift hL hc_min hA_cont hE g₂ := by
  symm
  refine weakAnisoDirichletLift_unique hL hc_min hA_cont hE ?_ ?_
  · have hsplit : (weakAnisoDirichletLift hL hc_min hA_cont hE g₁ -
        weakAnisoDirichletLift hL hc_min hA_cont hE g₂) - (g₁ - g₂) =
        (weakAnisoDirichletLift hL hc_min hA_cont hE g₁ - g₁) -
          (weakAnisoDirichletLift hL hc_min hA_cont hE g₂ - g₂) := by abel
    rw [hsplit]
    exact (H10Box3 L hL).sub_mem
      (weakAnisoDirichletLift_sub_mem hL hc_min hA_cont hE g₁)
      (weakAnisoDirichletLift_sub_mem hL hc_min hA_cont hE g₂)
  · intro e he
    rw [h1AnisoBilin_sub_left hc_min hA_cont hE,
      weakAnisoDirichletLift_harmonic hL hc_min hA_cont hE g₁ e he,
      weakAnisoDirichletLift_harmonic hL hc_min hA_cont hE g₂ e he, sub_zero]

/-- Polarization identity for the weak conormal DtN pairing. -/
theorem weakAnisoDtNPairing_polarize {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g h : H1Box3 L) :
    4 * weakAnisoDtNPairing hL hc_min hA_cont hE g h =
      weakAnisoDtNPairing hL hc_min hA_cont hE (g + h) (g + h) -
        weakAnisoDtNPairing hL hc_min hA_cont hE (g - h) (g - h) := by
  unfold weakAnisoDtNPairing
  rw [weakAnisoDirichletLift_add, weakAnisoDirichletLift_sub,
    h1AnisoBilin_add_left hc_min hA_cont hE, h1AnisoBilin_add_right hc_min hA_cont hE,
    h1AnisoBilin_add_right hc_min hA_cont hE, h1AnisoBilin_sub_left hc_min hA_cont hE,
    h1AnisoBilin_sub_right hc_min hA_cont hE, h1AnisoBilin_sub_right hc_min hA_cont hE]
  have hsym := weakAnisoDtNPairing_symm hL hc_min hA_cont hE g h
  unfold weakAnisoDtNPairing at hsym
  linarith

/-- **Exact `H¹(Q_L)` Dirichlet Energy Gap / Minimization Identity (Zero Smoothness on `u, A`):**
For ANY `w, g ∈ H¹(Q_L)` with `w - g ∈ H¹₀(Q_L)` and `u_g := weakAnisoDirichletLift A g`:
`B_A(w, w) - ⟨Λ_A g, g⟩ = B_A(w - u_g, w - u_g) = B_A(w, w - u_g)`. -/
theorem weak_aniso_dirichlet_energy_gap_H1 {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) {g w : H1Box3 L}
    (htr : w - g ∈ H10Box3 L hL) :
    let ug := weakAnisoDirichletLift hL hc_min hA_cont hE g
    h1AnisoBilin L A w w - weakAnisoDtNPairing hL hc_min hA_cont hE g g =
        h1AnisoBilin L A (w - ug) (w - ug) ∧
      h1AnisoBilin L A (w - ug) (w - ug) = h1AnisoBilin L A w (w - ug) := by
  intro ug
  have he_mem : w - ug ∈ H10Box3 L hL := by
    have hsplit : w - ug = (w - g) - (ug - g) := by abel
    rw [hsplit]
    exact (H10Box3 L hL).sub_mem htr (weakAnisoDirichletLift_sub_mem hL hc_min hA_cont hE g)
  have h0 : h1AnisoBilin L A ug (w - ug) = 0 :=
    weakAnisoDirichletLift_harmonic hL hc_min hA_cont hE g (w - ug) he_mem
  have h0' : h1AnisoBilin L A (w - ug) ug = 0 := by
    rw [h1AnisoBilin_symm (fun x => (hE x).1)]; exact h0
  have hwe : h1AnisoBilin L A (w - ug) (w - ug) = h1AnisoBilin L A w (w - ug) := by
    rw [h1AnisoBilin_sub_left hc_min hA_cont hE, h0, sub_zero]
  have hgap : h1AnisoBilin L A w w - weakAnisoDtNPairing hL hc_min hA_cont hE g g =
      h1AnisoBilin L A (w - ug) (w - ug) := by
    rw [weakAnisoDtNPairing_eq_energy]
    have hw_eq : w = ug + (w - ug) := by abel
    conv_lhs => rw [hw_eq]
    rw [h1AnisoBilin_add_left hc_min hA_cont hE, h1AnisoBilin_add_right hc_min hA_cont hE,
      h1AnisoBilin_add_right hc_min hA_cont hE, h0, h0']
    ring
  exact ⟨hgap, hwe⟩

/-- **Variational Dirichlet Infimum Characterization over Smooth `C²₀(Q_L)` Admissible Tests:**
For EVERY `C²` boundary datum `g : R3 → ℝ`,
`⟨Λ_A g, g⟩ = sInf { anisoWeakBilin L A (g + e) (g + e) | e ∈ C², e|_{∂Q_L} = 0 }`. -/
theorem weakAnisoDtNQuad_eq_sInf_smooth {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) :
    weakAnisoDtNPairing hL hc_min hA_cont hE
        (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL g (hg.of_le (by norm_num))) =
      sInf { E : ℝ | ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧
        E = anisoWeakBilin L A (g + e) (g + e) } := by
  set G : H1Box3 L := embH1 L hL g (hg.of_le (by norm_num))
  set ug : H1Box3 L := weakAnisoDirichletLift hL hc_min hA_cont hE G
  set S : Set ℝ := { E : ℝ | ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧
    E = anisoWeakBilin L A (g + e) (g + e) }
  have hS_ne : S.Nonempty := ⟨anisoWeakBilin L A (g + 0) (g + 0), 0, contDiff_const,
    fun _ _ _ => ⟨rfl, rfl⟩, rfl⟩
  have hlb : ∀ E ∈ S, weakAnisoDtNPairing hL hc_min hA_cont hE G G ≤ E := by
    rintro _ ⟨e, he, hb, rfl⟩
    set W : H1Box3 L := embH1 L hL (g + e) ((hg.add he).of_le (by norm_num))
    have htr : W - G ∈ H10Box3 L hL := by
      rw [show W = G + embH1 L hL e (he.of_le (by norm_num)) from
        embH1_add hL (hg.of_le (by norm_num)) (he.of_le (by norm_num))]
      simpa using embH1_mem_H10Box3 hL he hb
    have hgap := (weak_aniso_dirichlet_energy_gap_H1 hL hc_min hA_cont hE htr).1
    have hnn : 0 ≤ h1AnisoBilin L A (W - ug) (W - ug) :=
      le_trans (mul_nonneg hc_min.le (sq_nonneg _))
        (h1AnisoBilin_ge_elliptic hc_min hA_cont hE (W - ug))
    have hW_eq : h1AnisoBilin L A W W = anisoWeakBilin L A (g + e) (g + e) :=
      h1AnisoBilin_embH1 hL A ((hg.add he).of_le (by norm_num)) ((hg.add he).of_le (by norm_num))
    rw [hW_eq] at hgap
    linarith
  have hbdd : BddBelow S := ⟨weakAnisoDtNPairing hL hc_min hA_cont hE G G, hlb⟩
  refine le_antisymm (le_csInf hS_ne hlb) ?_
  -- Density: approximate ug - G ∈ H10Box3 L hL by e ∈ C²₀(Q_L)!
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hCpos : 0 < C_max := by
    have h1 := ((hE 0).2 ![1, 0, 0]).1; have h2 := ((hE 0).2 ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2; linarith
  set δ : ℝ := Real.sqrt (ε / C_max)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hCpos)
  have hmem_cl : ug - G ∈ closure (h10Pre L hL : Set (H1Box3 L)) :=
    weakAnisoDirichletLift_sub_mem hL hc_min hA_cont hE G
  obtain ⟨E₀, ⟨e, he, hb, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem_cl δ hδ
  set W : H1Box3 L := embH1 L hL (g + e) ((hg.add he).of_le (by norm_num))
  have htr : W - G ∈ H10Box3 L hL := by
    rw [show W = G + embH1 L hL e (he.of_le (by norm_num)) from
      embH1_add hL (hg.of_le (by norm_num)) (he.of_le (by norm_num))]
    simpa using embH1_mem_H10Box3 hL he hb
  have hgap := (weak_aniso_dirichlet_energy_gap_H1 hL hc_min hA_cont hE htr).1
  have hW_sub : W - ug = embH1 L hL e (he.of_le (by norm_num)) - (ug - G) := by
    have hW_eq : W = G + embH1 L hL e (he.of_le (by norm_num)) :=
      embH1_add hL (hg.of_le (by norm_num)) (he.of_le (by norm_num))
    rw [hW_eq]; abel
  have hnorm_lt : ‖W - ug‖ < δ := by
    rw [hW_sub, ← dist_eq_norm, dist_comm]; exact hdist
  have hgrad_le : Real.sqrt (h1GradNormSq L (W - ug)) ≤ ‖W - ug‖ := by
    have hsq : h1GradNormSq L (W - ug) ≤ ‖W - ug‖ ^ 2 := by
      rw [h1_norm_sq_eq]; unfold h1ValNormSq; linarith [sq_nonneg ‖h1ValLp L (W - ug)‖]
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  have herr : h1AnisoBilin L A (W - ug) (W - ug) ≤ ε := by
    have h1 := (le_abs_self _).trans (abs_h1AnisoBilin_le hc_min hA_cont hE (W - ug) (W - ug))
    have h2 : C_max * Real.sqrt (h1GradNormSq L (W - ug)) * Real.sqrt (h1GradNormSq L (W - ug)) ≤
        C_max * ‖W - ug‖ ^ 2 := by
      have := mul_le_mul hgrad_le hgrad_le (Real.sqrt_nonneg _) (norm_nonneg _)
      nlinarith
    have h3 : ‖W - ug‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_lt.le 2
    have hδ2 : C_max * δ ^ 2 = ε := by
      dsimp only [δ]; rw [Real.sq_sqrt (div_nonneg hε.le hCpos.le)]; field_simp [hCpos.ne']
    nlinarith
  have hmemS : anisoWeakBilin L A (g + e) (g + e) ∈ S := ⟨e, he, hb, rfl⟩
  have hsInf_le : sInf S ≤ anisoWeakBilin L A (g + e) (g + e) := csInf_le hbdd hmemS
  have hW_eq : h1AnisoBilin L A W W = anisoWeakBilin L A (g + e) (g + e) :=
    h1AnisoBilin_embH1 hL A ((hg.add he).of_le (by norm_num)) ((hg.add he).of_le (by norm_num))
  rw [hW_eq] at hgap
  linarith

/-- **Non-Vacuous Weak Conormal `H¹(Q_L)` DtN Equality (`Λ_{A₁} = Λ_{A₂}`):**
Two continuous uniformly elliptic symmetric conductivity fields `A₁, A₂` on `Q_L` have equal weak
Dirichlet-to-Neumann maps if their proved `H¹(Q_L)` weak conormal pairings agree on all `C²`
boundary traces `g, h`. (Requires ZERO `C²` regularity of solutions; satisfied identically for
`A₁ = A₂` and for every Tartar boundary-fixing diffeomorphism pushforward `A₁ = Φ_* A₂`!) -/
def HasEqualWeakH1AnisoDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    weakAnisoDtNPairing hL hc_min hA₁_cont hE₁
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) =
    weakAnisoDtNPairing hL hc_min hA₂_cont hE₂
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))

theorem hasEqualWeakH1AnisoDtN_refl {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) :
    HasEqualWeakH1AnisoDtN hL hc_min hA_cont hA_cont hE hE :=
  fun _ _ _ _ => rfl

theorem hasEqualWeakH1AnisoDtN_symm {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    {hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)}
    {hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)}
    {hE₁ : IsAnisoElliptic c_min C_max A₁} {hE₂ : IsAnisoElliptic c_min C_max A₂}
    (h : HasEqualWeakH1AnisoDtN hL hc_min hA₁ hA₂ hE₁ hE₂) :
    HasEqualWeakH1AnisoDtN hL hc_min hA₂ hA₁ hE₂ hE₁ :=
  fun g h' hg hh => (h g h' hg hh).symm

theorem hasEqualWeakH1AnisoDtN_trans {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ A₃ : AnisoMatR 3}
    {hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)}
    {hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)}
    {hA₃ : ∀ i j : Fin 3, Continuous (fun x => A₃ x i j)}
    {hE₁ : IsAnisoElliptic c_min C_max A₁} {hE₂ : IsAnisoElliptic c_min C_max A₂}
    {hE₃ : IsAnisoElliptic c_min C_max A₃}
    (h12 : HasEqualWeakH1AnisoDtN hL hc_min hA₁ hA₂ hE₁ hE₂)
    (h23 : HasEqualWeakH1AnisoDtN hL hc_min hA₂ hA₃ hE₂ hE₃) :
    HasEqualWeakH1AnisoDtN hL hc_min hA₁ hA₃ hE₁ hE₃ :=
  fun g h' hg hh => (h12 g h' hg hh).trans (h23 g h' hg hh)

/-- **Exact Weak `H¹(Q_L)` Alessandrini Identity (Zero Smoothness on `A₁, A₂` or `u₁, u₂`):**
For ANY `g, h ∈ H¹(Q_L)`,
`⟨Λ_{A₁} g, h⟩ - ⟨Λ_{A₂} g, h⟩ = ∫_{Q_L} (∇u₂)ᵀ (A₁ - A₂) (∇u₁) dx`,
where `u₁ = weakAnisoDirichletLift A₁ g` and `u₂ = weakAnisoDirichletLift A₂ h`. -/
theorem weak_aniso_alessandrini_H1 {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (g h : H1Box3 L) :
    weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ g h -
      weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ g h =
      h1AnisoBilin L (fun x => A₁ x - A₂ x)
        (weakAnisoDirichletLift hL hc_min hA₂_cont hE₂ h)
        (weakAnisoDirichletLift hL hc_min hA₁_cont hE₁ g) := by
  set u₁ := weakAnisoDirichletLift hL hc_min hA₁_cont hE₁ g
  set u₂ := weakAnisoDirichletLift hL hc_min hA₂_cont hE₂ h
  have h1 : weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ g h = h1AnisoBilin L A₁ u₂ u₁ := by
    unfold weakAnisoDtNPairing
    have h0 : h1AnisoBilin L A₁ u₁ (u₂ - h) = 0 :=
      weakAnisoDirichletLift_harmonic hL hc_min hA₁_cont hE₁ g (u₂ - h)
        (weakAnisoDirichletLift_sub_mem hL hc_min hA₂_cont hE₂ h)
    rw [h1AnisoBilin_sub_right hc_min hA₁_cont hE₁] at h0
    rw [h1AnisoBilin_symm (fun x => (hE₁ x).1) u₂ u₁]
    linarith
  have h2 : weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ g h = h1AnisoBilin L A₂ u₂ u₁ := by
    rw [weakAnisoDtNPairing_symm hL hc_min hA₂_cont hE₂ g h]
    unfold weakAnisoDtNPairing
    have h0 : h1AnisoBilin L A₂ u₂ (u₁ - g) = 0 :=
      weakAnisoDirichletLift_harmonic hL hc_min hA₂_cont hE₂ h (u₁ - g)
        (weakAnisoDirichletLift_sub_mem hL hc_min hA₁_cont hE₁ g)
    rw [h1AnisoBilin_sub_right hc_min hA₂_cont hE₂] at h0
    linarith
  rw [h1, h2]
  have hint : ∀ {A : AnisoMatR 3},
      (∀ i j : Fin 3, Continuous (fun x => A x i j)) → IsAnisoElliptic c_min C_max A →
      Integrable (fun x => dotProduct (fun i : Fin 3 => (u₂.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
        ((A x).mulVec (fun j : Fin 3 => (u₁.1 x : EuclideanSpace ℝ (Fin 4)) j.succ))) (μBox3 L) :=
    fun {A} hAc hE => by
      have hi := L2.integrable_inner (𝕜 := ℝ) (h1GradLp L u₂)
        (mulAnisoLp hc_min hAc hE (h1GradLp L u₁))
      refine hi.congr ?_
      have hmem := mulAnisoLp_coeFn hc_min hAc hE (h1GradLp L u₁)
      filter_upwards [h1GradLp_coeFn L u₂, h1GradLp_coeFn L u₁, hmem] with x hu2 hu1 hm
      rw [hm, hu2, hu1, inner_gradProjCLM_mulVec]
  unfold h1AnisoBilin
  rw [← integral_sub (hint hA₁_cont hE₁) (hint hA₂_cont hE₂)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Matrix.sub_mulVec, dotProduct_sub]

/-- **Tartar Diffeomorphism Invariance of `HasEqualWeakH1AnisoDtN` (Non-Vacuity Witness):**
For any `C²` boundary-fixing diffeomorphism `Φ : Q_L → Q_L` with `C²` inverse `Ψ`, the pushed
anisotropic conductivity `Φ_* A` and `A` have the EXACT SAME weak `H¹(Q_L)` conormal DtN map! -/
theorem hasEqualWeakH1AnisoDtN_pushforward {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A)
    {Φ Ψ : R3 → R3} (hΦ : ContDiff ℝ 2 Φ) (hΨ : ContDiff ℝ 2 Ψ)
    (himg : Φ '' boxSetND b3 L = boxSetND b3 L) (hinj : Set.InjOn Φ (boxSetND b3 L))
    (hleft : ∀ x ∈ boxSetND b3 L, Ψ (Φ x) = x)
    (_hright : ∀ x ∈ boxSetND b3 L, Φ (Ψ x) = x)
    (hdet : ∀ x ∈ boxSetND b3 L, (fderiv ℝ Φ x).det ≠ 0)
    (hfixΦ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Φ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Φ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    (hfixΨ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Ψ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
      Ψ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y)
    {Atilde : AnisoMatR 3}
    (hAtilde_eq : Atilde = pushforwardAniso Ψ (fun z => clmToMat (fderiv ℝ Φ z)) A)
    (hAtilde_cont : ∀ i j : Fin 3, Continuous (fun x => Atilde x i j))
    (hE_tilde : IsAnisoElliptic c_min C_max Atilde) :
    HasEqualWeakH1AnisoDtN hL hc_min hAtilde_cont hA_cont hE_tilde hE := by
  have hquad : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      weakAnisoDtNPairing hL hc_min hAtilde_cont hE_tilde
        (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL g (hg.of_le (by norm_num))) =
      weakAnisoDtNPairing hL hc_min hA_cont hE
        (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL g (hg.of_le (by norm_num))) := by
    intro g hg
    rw [weakAnisoDtNQuad_eq_sInf_smooth hL hc_min hAtilde_cont hE_tilde hg,
      weakAnisoDtNQuad_eq_sInf_smooth hL hc_min hA_cont hE hg]
    congr 1
    ext E
    constructor
    · rintro ⟨e, he, hb, rfl⟩
      refine ⟨(g + e) ∘ Φ - g, ((hg.add he).comp hΦ).sub hg, fun j y hy => ?_, ?_⟩
      · obtain ⟨hpΦ, hnΦ⟩ := hfixΦ j y hy
        obtain ⟨hpe, hne⟩ := hb j y hy
        exact ⟨by simp [hpΦ, hpe], by simp [hnΦ, hne]⟩
      · have hsum : g + ((g + e) ∘ Φ - g) = (g + e) ∘ Φ := by ext x; simp
        rw [hsum, hAtilde_eq]
        exact tartar_gauge_invariance_ND (measurableSet_boxSetND b3 L) himg hinj hleft
          (fun x _ => hΦ.differentiable (by norm_num) x) hdet
          (fun x _ => (hg.add he).differentiable (by norm_num) (Φ x))
          (fun x _ => (hg.add he).differentiable (by norm_num) (Φ x))
    · rintro ⟨e, he, hb, rfl⟩
      refine ⟨(g + e) ∘ Ψ - g, ((hg.add he).comp hΨ).sub hg, fun j y hy => ?_, ?_⟩
      · obtain ⟨hpΨ, hnΨ⟩ := hfixΨ j y hy
        obtain ⟨hpe, hne⟩ := hb j y hy
        exact ⟨by simp [hpΨ, hpe], by simp [hnΨ, hne]⟩
      · have hsum : g + ((g + e) ∘ Ψ - g) = (g + e) ∘ Ψ := by ext x; simp
        rw [hsum, hAtilde_eq]
        have htart : anisoWeakEnergy (boxSetND b3 L)
            (pushforwardAniso Ψ (fun z => clmToMat (fderiv ℝ Φ z)) A)
            ((g + e) ∘ Ψ) ((g + e) ∘ Ψ) =
            anisoWeakEnergy (boxSetND b3 L) A (((g + e) ∘ Ψ) ∘ Φ) (((g + e) ∘ Ψ) ∘ Φ) :=
          tartar_gauge_invariance_ND (A := A) (measurableSet_boxSetND b3 L) himg hinj
            hleft (fun x _ => hΦ.differentiable (by norm_num) x) hdet
            (fun x _ => ((hg.add he).comp hΨ).differentiable (by norm_num) (Φ x))
            (fun x _ => ((hg.add he).comp hΨ).differentiable (by norm_num) (Φ x))
        unfold anisoWeakBilin
        rw [htart]
        unfold anisoWeakEnergy
        let openBox3 : Set R3 := {x : R3 | ∀ j : Fin 3, -L / 2 < ⟪b3 j, x⟫ ∧ ⟪b3 j, x⟫ < L / 2}
        have hopen : IsOpen openBox3 := by
          have heq : openBox3 = ⋂ j : Fin 3, {x : R3 | -L / 2 < ⟪b3 j, x⟫} ∩
              {x : R3 | ⟪b3 j, x⟫ < L / 2} := by ext x; simp [openBox3]
          rw [heq]
          refine isOpen_iInter_of_finite fun j =>
            (isOpen_lt continuous_const (continuous_const.inner continuous_id)).inter
              (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
        have hsub_open : openBox3 ⊆ boxSetND b3 L := fun x hx j =>
          ⟨(hx j).1, (hx j).2.le⟩
        have hdiff_zero : volume (boxSetND b3 L \ openBox3) = 0 := by
          have hsub_faces : boxSetND b3 L \ openBox3 ⊆
              ⋃ j : Fin 3, {x : R3 | ⟪b3 j, x⟫ = L / 2} := by
            intro x ⟨hx_box, hx_not⟩
            simp only [openBox3, Set.mem_ofPred_eq, not_forall, not_and_or, not_lt] at hx_not
            obtain ⟨j, hj⟩ := hx_not
            refine Set.mem_iUnion.mpr ⟨j, ?_⟩
            rcases hj with hle | hge
            · exfalso; linarith [(hx_box j).1]
            · exact le_antisymm (hx_box j).2 hge
          refine measure_mono_null hsub_faces (measure_iUnion_null fun j => ?_)
          have hface_meas : MeasurableSet {x : R3 | ⟪b3 j, x⟫ = L / 2} :=
            (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
          have hpre : boxCoordEquiv b3 ⁻¹' {x : R3 | ⟪b3 j, x⟫ = L / 2} =
              {c : Fin 3 → ℝ | c j = L / 2} := by
            ext c
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, boxCoordEquiv_inner]
          rw [← (measurePreserving_boxCoordEquiv b3).measure_preimage hface_meas.nullMeasurableSet,
            hpre]
          have hset : {c : Fin 3 → ℝ | c j = L / 2} =
              Set.univ.pi (fun k : Fin 3 => if k = j then {L / 2} else Set.univ) := by
            ext c; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
            constructor
            · intro hc k; by_cases hkj : k = j <;> simp [hkj, hc]
            · intro h; simpa using h j
          rw [hset, volume_pi_pi]
          have hzero_j : volume (if j = j then ({L / 2} : Set ℝ) else Set.univ) = 0 := by simp
          exact Finset.prod_eq_zero (Finset.mem_univ j) hzero_j
        have hae_eq : (boxSetND b3 L : Set R3) =ᵐ[volume] openBox3 :=
          ae_eq_set.mpr ⟨hdiff_zero, by
            rw [Set.sdiff_eq_empty.mpr hsub_open]; exact measure_empty⟩
        rw [setIntegral_congr_set hae_eq, setIntegral_congr_set hae_eq]
        refine setIntegral_congr_fun hopen.measurableSet fun x hx => ?_
        have hloc : (((g + e) ∘ Ψ) ∘ Φ) =ᶠ[𝓝 x] (g + e) :=
          Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz => by
            simp only [Function.comp_apply, hleft z (hsub_open hz)]
        have hgrad_eq : gradVec (((g + e) ∘ Ψ) ∘ Φ) x = gradVec (g + e) x := by
          ext i; unfold gradVec; rw [hloc.fderiv_eq]
        rw [hgrad_eq]
  intro g h hg hh
  have hp1 := weakAnisoDtNPairing_polarize hL hc_min hAtilde_cont hE_tilde
    (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
  have hp2 := weakAnisoDtNPairing_polarize hL hc_min hA_cont hE
    (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
  rw [← embH1_add hL (hg.of_le (by norm_num)) (hh.of_le (by norm_num)),
    ← embH1_sub hL (hg.of_le (by norm_num)) (hh.of_le (by norm_num))] at hp1 hp2
  have hqp := hquad (g + h) (hg.add hh)
  have hqm := hquad (g - h) (hg.sub hh)
  linarith

/-! ## Section 4: Weak Green's Identity, Complexified `H¹(Q_L; ℂ)` & `H¹` Perturbation Bounds -/

/-- Real anisotropic divergence operator `div(A ∇v)` on `ℝ³`. -/
noncomputable def divAnisoOpR (A : AnisoMatR 3) (v : R3 → ℝ) (x : R3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    fderiv ℝ (fun z => A z i j * gradVec v z j) x (EuclideanSpace.single i 1)

/-- Compatibility of `divAnisoOpR` with the complex operator `divAnisoOpND b3 (anisoRealToC A)`. -/
private lemma continuous_divAnisoOpR {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    {v : R3 → ℝ} (hv : ContDiff ℝ 2 v) : Continuous (divAnisoOpR A v) := by
  unfold divAnisoOpR
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have h1 : ContDiff ℝ 1 (fun z => A z i j) := (hA i j).of_le (by norm_num)
  have h2 : ContDiff ℝ 1 (fun z => gradVec v z j) := by
    have hv' : ContDiff ℝ 1 (fun z => fderiv ℝ v z) := by
      simpa [Nat.cast_one] using (contDiff_succ_iff_fderiv.mp hv).2.2
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.comp hv'
  have hprod : ContDiff ℝ 1 (fun z => A z i j * gradVec v z j) := h1.mul h2
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
    (hprod.continuous_fderiv one_ne_zero)

theorem divAnisoOpND_ofReal_eq {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => A x i j))
    {v : R3 → ℝ} (hv : ContDiff ℝ 2 v) (x : R3) :
    divAnisoOpND b3 (anisoRealToC A) (fun z => (v z : ℂ)) x = (divAnisoOpR A v x : ℂ) := by
  have hb3 : ∀ i : Fin 3, b3 i = EuclideanSpace.single i (1 : ℝ) := fun i => by
    ext k; simp [b3, EuclideanSpace.basisFun_apply]
  have hgrad_c : ∀ j : Fin 3, dirDeriv b3 j (fun z => (v z : ℂ)) =
      fun z => (gradVec v z j : ℂ) := fun j => by
    funext z; unfold dirDeriv gradVec
    have hd := (hv.differentiable (by norm_num) z).hasFDerivAt
    have hc := Complex.ofRealCLM.hasFDerivAt.comp z hd
    change (fderiv ℝ (Complex.ofRealCLM ∘ v) z) (b3 j) = _
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, hd.fderiv, hb3 j]
    rfl
  unfold divAnisoOpND divAnisoOpR
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd_term : ∀ j : Fin 3, DifferentiableAt ℝ (fun z => A z i j * gradVec v z j) x := fun j => by
    have h1 := (hA i j).differentiable one_ne_zero x
    have h2 : DifferentiableAt ℝ (fun z => gradVec v z j) x := by
      have hv' : ContDiff ℝ 1 (fun z => fderiv ℝ v z) := by
        simpa [Nat.cast_one] using (contDiff_succ_iff_fderiv.mp hv).2.2
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).differentiableAt.comp x
        (hv'.differentiable one_ne_zero x))
    exact h1.mul h2
  have hsum_eq : (fun y => ∑ j : Fin 3, anisoRealToC A y i j *
        dirDeriv b3 j (fun w => (v w : ℂ)) y) =
      fun y => ∑ j : Fin 3, ((A y i j * gradVec v y j : ℝ) : ℂ) := by
    funext y; refine Finset.sum_congr rfl fun j _ => ?_
    rw [hgrad_c j]; simp [anisoRealToC]
  rw [hsum_eq]
  unfold dirDeriv
  have hdd : ∀ j : Fin 3, DifferentiableAt ℝ (fun y => ((A y i j * gradVec v y j : ℝ) : ℂ)) x :=
    fun j => Complex.ofRealCLM.differentiableAt.comp x (hd_term j)
  rw [fderiv_fun_sum (fun j _ => hdd j), sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x (hd_term j).hasFDerivAt
  change (fderiv ℝ (Complex.ofRealCLM ∘ fun z => A z i j * gradVec v z j) x) (b3 i) = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, hb3 i]
  rfl

/-- **Weak Green's First Identity on `H¹₀(Q_L)`:**
For `C¹` uniformly elliptic `A`, `C²` function `v : R3 → ℝ`, and EVERY `e ∈ H¹₀(Q_L)`:
`h1AnisoBilin L A (embH1 v) e = -∫_{Q_L} divAnisoOpR A v(x) * e₀(x) dx`. -/
theorem h1AnisoBilin_embH1_eq_neg_div {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A)
    {v : R3 → ℝ} (hv : ContDiff ℝ 2 v) {e : H1Box3 L} (he : e ∈ H10Box3 L hL) :
    h1AnisoBilin L A (embH1 L hL v (hv.of_le (by norm_num))) e =
      -∫ x, divAnisoOpR A v x * ((e.1 x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L) := by
  have hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j) := fun i j => (hA i j).continuous
  have hdiv_cont : Continuous (divAnisoOpR A v) := continuous_divAnisoOpR hA hv
  let divLp : Lp ℝ 2 (μBox3 L) := (memLp_two_μBox3_of_continuous L hdiv_cont).toLp (divAnisoOpR A v)
  have hrhs_inner : ∀ u : H1Box3 L,
      (-∫ x, divAnisoOpR A v x * ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L)) =
        -⟪divLp, h1ValLp L u⟫ := fun u => by
    rw [MeasureTheory.L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L hdiv_cont).coeFn_toLp,
      valProjCLM.coeFn_compLp u.1] with x h1 h2
    change divAnisoOpR A v x * (u.1 x 0) = inner ℝ (divLp x) ((valProjCLM.compLp u.1) x)
    rw [h1, h2]
    simp [valProjCLM, mul_comm]
  have hP_closed : IsClosed { u : H1Box3 L |
      h1AnisoBilin L A (embH1 L hL v (hv.of_le (by norm_num))) u =
        -∫ x, divAnisoOpR A v x * ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L) } := by
    have hset : { u : H1Box3 L |
        h1AnisoBilin L A (embH1 L hL v (hv.of_le (by norm_num))) u =
          -∫ x, divAnisoOpR A v x * ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L) } =
        { u : H1Box3 L |
          h1AnisoBilin L A (embH1 L hL v (hv.of_le (by norm_num))) u =
            -⟪divLp, h1ValLp L u⟫ } := by
      ext u; simp [hrhs_inner u]
    rw [hset]
    exact isClosed_eq (continuous_h1AnisoBilin_right hc_min hA_cont hE _)
      (continuous_const.inner (h1ValLp L).continuous).neg
  refine H10Box3_closed_prop hL hP_closed (fun f hf hfb => ?_) e he
  rw [h1AnisoBilin_embH1 hL A (hv.of_le (by norm_num)) (hf.of_le (by norm_num))]
  have hAc : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => anisoRealToC A x i j) := fun i j =>
    Complex.ofRealCLM.contDiff.comp (hA i j)
  have hg := box_aniso_greens_first_identity_ND b3 hL hAc
    (Complex.ofRealCLM.contDiff.comp hf) (Complex.ofRealCLM.contDiff.comp hv)
  have hfc : (Complex.ofRealCLM ∘ f) = fun z => (f z : ℂ) := rfl
  have hvc : (Complex.ofRealCLM ∘ v) = fun z => (v z : ℂ) := rfl
  rw [hfc, hvc] at hg
  have hflux0 : boxAnisoOutwardFluxND b3 L (anisoRealToC A)
      (fun z => (f z : ℂ)) (fun z => (v z : ℂ)) = 0 := by
    unfold boxAnisoOutwardFluxND
    refine Finset.sum_eq_zero fun j _ =>
      setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    obtain ⟨hp, hn⟩ := hfb j y hy
    simp [hp, hn]
  rw [hflux0] at hg
  have hre := congrArg Complex.re hg
  simp only [Complex.zero_re] at hre
  have hre_int : (∫ x in boxSetND b3 L,
      ((f x : ℂ) * divAnisoOpND b3 (anisoRealToC A) (fun z => (v z : ℂ)) x +
        ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC A x i j * dirDeriv b3 i (fun z => (f z : ℂ)) x *
            dirDeriv b3 j (fun z => (v z : ℂ)) x)).re =
      ∫ x in boxSetND b3 L,
        (divAnisoOpR A v x * f x + dotProduct (gradVec v x) ((A x).mulVec (gradVec f x))) := by
    have hb3 : ∀ i : Fin 3, b3 i = EuclideanSpace.single i (1 : ℝ) := fun i => by
      ext k; simp [b3, EuclideanSpace.basisFun_apply]
    have hdc : ∀ {w : R3 → ℝ}, ContDiff ℝ 1 w → ∀ i x,
        dirDeriv b3 i (fun z => (w z : ℂ)) x = (gradVec w x i : ℂ) := fun {w} hw i x => by
      unfold dirDeriv gradVec
      have hd := (hw.differentiable one_ne_zero x).hasFDerivAt
      have hc := Complex.ofRealCLM.hasFDerivAt.comp x hd
      change (fderiv ℝ (Complex.ofRealCLM ∘ w) x) (b3 i) = _
      rw [hc.fderiv, ContinuousLinearMap.comp_apply, hd.fderiv, hb3 i]; rfl
    have heq_fn : (fun x =>
        ((f x : ℂ) * divAnisoOpND b3 (anisoRealToC A) (fun z => (v z : ℂ)) x +
          ∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC A x i j * dirDeriv b3 i (fun z => (f z : ℂ)) x *
              dirDeriv b3 j (fun z => (v z : ℂ)) x)) =
        fun x => ((divAnisoOpR A v x * f x +
          dotProduct (gradVec v x) ((A x).mulVec (gradVec f x)) : ℝ) : ℂ) := by
      funext x
      rw [divAnisoOpND_ofReal_eq (fun i j => (hA i j).of_le (by norm_num)) hv x]
      simp_rw [hdc (hf.of_le (by norm_num)), hdc (hv.of_le (by norm_num))]
      have hsym : ∀ i j, A x i j = A x j i := fun i j => by
        have := congrFun (congrFun (hE x).1 j) i; simpa [Matrix.transpose_apply] using this
      simp only [anisoRealToC, dotProduct, Matrix.mulVec, Finset.mul_sum]
      push_cast
      rw [Finset.sum_comm]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hsym i j]; ring
    rw [heq_fn, integral_complex_ofReal, Complex.ofReal_re]
  rw [hre_int] at hre
  have hi1 : Integrable (fun x => divAnisoOpR A v x * f x) (μBox3 L) :=
    (memLp_two_μBox3_of_continuous L hdiv_cont).integrable_mul
      (memLp_two_μBox3_of_continuous L hf.continuous)
  have hi2 : Integrable (fun x => dotProduct (gradVec v x) ((A x).mulVec (gradVec f x)))
      (μBox3 L) := by
    have hc : Continuous (fun x => dotProduct (gradVec v x) ((A x).mulVec (gradVec f x))) := by
      have : (fun x => dotProduct (gradVec v x) ((A x).mulVec (gradVec f x))) =
          fun x => ∑ i : Fin 3, ∑ j : Fin 3, gradVec v x i * (A x i j * gradVec f x j) := by
        funext x; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [this]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_gradVec_coord_h1 (hv.of_le (by norm_num)) i).mul
          ((hA_cont i j).mul (continuous_gradVec_coord_h1 (hf.of_le (by norm_num)) j))
    exact (memLp_two_μBox3_of_continuous L hc).integrable one_le_two
  rw [integral_add hi1 hi2] at hre
  have he_ae : (∫ x, divAnisoOpR A v x *
        (((embH1 L hL f (hf.of_le (by norm_num))).1 x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μBox3 L)) =
      ∫ x in boxSetND b3 L, divAnisoOpR A v x * f x := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_jet4 (hf.of_le (by norm_num)))).coeFn_toLp] with x hx
    change divAnisoOpR A v x *
      (((memLp_two_μBox3_of_continuous L
        (continuous_jet4 (hf.of_le (by norm_num)))).toLp (jet4 f) x) 0) = _
    rw [hx]; simp [jet4]
  rw [he_ae]
  unfold anisoWeakBilin anisoWeakEnergy
  linarith

/-- **Proved Weak `H¹(Q_L)` A Priori PDE Estimate (Zero `C²` Assumption on `u`):**
For `C²` uniformly elliptic `A`, smooth quasimode `v : R3 → ℝ`, and its proved weak `A`-harmonic
Dirichlet lift `u := weakAnisoDirichletLift A (embH1 v)`:
`‖∇(u - v)‖_{L²(Q_L)}² ≤ (L² / (12 c_min²)) * ∫_{Q_L} (div(A ∇v))² dx`. -/
theorem aniso_box_H1_apriori_est_weak {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A)
    {v : R3 → ℝ} (hv : ContDiff ℝ 2 v) :
    let u := weakAnisoDirichletLift hL hc_min (fun i j => (hA i j).continuous) hE
      (embH1 L hL v (hv.of_le (by norm_num)))
    h1GradNormSq L (u - embH1 L hL v (hv.of_le (by norm_num))) ≤
      (L ^ 2 / (12 * c_min ^ 2)) * ∫ x in boxSetND b3 L, (divAnisoOpR A v x) ^ 2 := by
  intro u
  have hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j) := fun i j => (hA i j).continuous
  set V : H1Box3 L := embH1 L hL v (hv.of_le (by norm_num))
  set w : H1Box3 L := u - V
  have hw_mem : w ∈ H10Box3 L hL := weakAnisoDirichletLift_sub_mem hL hc_min hA_cont hE V
  have hharm : h1AnisoBilin L A u w = 0 :=
    weakAnisoDirichletLift_harmonic hL hc_min hA_cont hE V w hw_mem
  have hBw : h1AnisoBilin L A w w = -h1AnisoBilin L A V w := by
    have : h1AnisoBilin L A w w = h1AnisoBilin L A u w - h1AnisoBilin L A V w :=
      h1AnisoBilin_sub_left hc_min hA_cont hE u V w
    linarith
  have hdiv_cont : Continuous (divAnisoOpR A v) := continuous_divAnisoOpR hA hv
  let divLp : Lp ℝ 2 (μBox3 L) := (memLp_two_μBox3_of_continuous L hdiv_cont).toLp (divAnisoOpR A v)
  have hgreen := h1AnisoBilin_embH1_eq_neg_div hL hc_min hA hE hv hw_mem
  have hBw_eq : h1AnisoBilin L A w w = ⟪divLp, h1ValLp L w⟫ := by
    rw [hBw, hgreen, neg_neg, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L hdiv_cont).coeFn_toLp,
      valProjCLM.coeFn_compLp w.1] with x h1 h2
    change divAnisoOpR A v x * (w.1 x 0) = inner ℝ (divLp x) ((valProjCLM.compLp w.1) x)
    rw [h1, h2]; simp [valProjCLM, mul_comm]
  have hdiv_norm_sq : ‖divLp‖ ^ 2 = ∫ x in boxSetND b3 L, (divAnisoOpR A v x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L hdiv_cont).coeFn_toLp] with x hx
    change inner ℝ (divLp x) (divLp x) = _
    rw [hx]; simp [sq]
  have hell := h1AnisoBilin_ge_elliptic hc_min hA_cont hE w
  have hcs : h1AnisoBilin L A w w ≤ ‖divLp‖ * ‖h1ValLp L w‖ := by
    rw [hBw_eq]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hpoin := h10_poincare_ineq hL hw_mem
  have hval_le : ‖h1ValLp L w‖ ≤ (L / Real.sqrt 12) * ‖h1GradLp L w‖ := by
    have hsq : ‖h1ValLp L w‖ ^ 2 ≤ ((L / Real.sqrt 12) * ‖h1GradLp L w‖) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      exact hpoin
    have hrhs_nn : 0 ≤ (L / Real.sqrt 12) * ‖h1GradLp L w‖ := by positivity
    nlinarith [norm_nonneg (h1ValLp L w)]
  have hlin : c_min * ‖h1GradLp L w‖ ^ 2 ≤ ‖divLp‖ * ((L / Real.sqrt 12) * ‖h1GradLp L w‖) := by
    have h1 : c_min * ‖h1GradLp L w‖ ^ 2 ≤ ‖divLp‖ * ‖h1ValLp L w‖ := hell.trans hcs
    exact h1.trans (mul_le_mul_of_nonneg_left hval_le (norm_nonneg _))
  by_cases hg0 : ‖h1GradLp L w‖ = 0
  · unfold h1GradNormSq; rw [hg0, zero_pow two_ne_zero]
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _)
  · have hgp : 0 < ‖h1GradLp L w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
    have hdiv_lin : ‖h1GradLp L w‖ ≤ (L / (Real.sqrt 12 * c_min)) * ‖divLp‖ := by
      have hmul : c_min * ‖h1GradLp L w‖ ≤ ‖divLp‖ * (L / Real.sqrt 12) := by nlinarith
      have hc_ne : c_min ≠ 0 := hc_min.ne'
      have hs12_pos : 0 < Real.sqrt 12 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hs12_pos hc_min)]
      have hmul2 : ‖h1GradLp L w‖ * (Real.sqrt 12 * c_min) =
          Real.sqrt 12 * (c_min * ‖h1GradLp L w‖) := by ring
      rw [hmul2]
      have : Real.sqrt 12 * (‖divLp‖ * (L / Real.sqrt 12)) = L * ‖divLp‖ := by
        field_simp [hs12_pos.ne']
      nlinarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdiv_lin 2
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12), hdiv_norm_sq] at hsq
    unfold h1GradNormSq
    exact hsq

/-- **Extension of `roughWkb_const_pde_Hinv_bound` from `C²₀(Q_L)` to ALL `e ∈ H¹₀(Q_L)`:**
By density of `C²₀(Q_L)` in `H¹₀(Q_L)` and continuity of `h1AnisoBilin` and `h1GradNormSq`, the
exact closed-form `H⁻¹` constant-coefficient residual bound holds for EVERY `e ∈ H¹₀(Q_L)`! -/
theorem roughWkb_const_pde_Hinv_bound_H10 {L r₀ s c_min C_max ρ : ℝ}
    (hL : 0 < L) (hr₀ : 0 < r₀) (hs : 0 < s) (hs1 : s ≤ 1)
    (hc_min : 0 < c_min) (hρ : 0 < ρ)
    {M₀ : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M₀.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ, c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M₀.mulVec v) ∧
      dotProduct v (M₀.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    (hM02 : M₀ 0 2 = 0) (hM12 : M₀ 1 2 = 0)
    {x₀ ξ : R2} (hx0 : |x₀ 0| + s < L / 2) (hx1 : |x₀ 1| + s < L / 2)
    (heik : M₀ 2 2 * ρ ^ 2 =
      M₀ 0 0 * ξ 0 ^ 2 + 2 * M₀ 0 1 * ξ 0 * ξ 1 + M₀ 1 1 * ξ 1 ^ 2)
    {wc ws : H1Box3 L}
    (hwc : wc = embH1 L hL (roughWkbCos L r₀ x₀ ξ s ρ)
      ((contDiff_roughWkbCos L r₀ x₀ ξ s ρ).of_le (by norm_num)))
    (hws : ws = embH1 L hL (roughWkbSin L r₀ x₀ ξ s ρ)
      ((contDiff_roughWkbSin L r₀ x₀ ξ s ρ).of_le (by norm_num)))
    {e : H1Box3 L} (he : e ∈ H10Box3 L hL) :
    |h1AnisoBilin L (fun _ => M₀) wc e| ≤
        roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s * Real.sqrt (h1GradNormSq L e) ∧
    |h1AnisoBilin L (fun _ => M₀) ws e| ≤
        roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s * Real.sqrt (h1GradNormSq L e) := by
  have hE0 : IsAnisoElliptic c_min C_max (fun _ => M₀) := fun _ => ⟨hM_sym, hM_ell⟩
  have hcont0 : ∀ i j : Fin 3, Continuous (fun _ : R3 => M₀ i j) := fun _ _ => continuous_const
  have hcl : IsClosed { u : H1Box3 L |
      |h1AnisoBilin L (fun _ => M₀) wc u| ≤
        roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s * Real.sqrt (h1GradNormSq L u) ∧
      |h1AnisoBilin L (fun _ => M₀) ws u| ≤
        roughPdeHinvC L r₀ C_max ρ ‖ξ‖ * s * Real.sqrt (h1GradNormSq L u) } :=
    (isClosed_le (continuous_abs.comp (continuous_h1AnisoBilin_right hc_min hcont0 hE0 wc))
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_h1GradNormSq L)))).inter
    (isClosed_le (continuous_abs.comp (continuous_h1AnisoBilin_right hc_min hcont0 hE0 ws))
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_h1GradNormSq L))))
  refine H10Box3_closed_prop hL hcl (fun f hf hfb => ?_) e he
  rw [hwc, hws,
    h1AnisoBilin_embH1 hL (fun _ => M₀) _ (hf.of_le (by norm_num)),
    h1AnisoBilin_embH1 hL (fun _ => M₀) _ (hf.of_le (by norm_num)),
    h1GradNormSq_embH1 hL (hf.of_le (by norm_num))]
  exact roughWkb_const_pde_Hinv_bound hL hr₀ hs hs1 hc_min hρ hM_sym hM_ell hM02 hM12
    hx0 hx1 heik hf hfb

/-- Matrix subtraction splits `h1AnisoBilin` for uniformly elliptic continuous fields `A₁, A₂`. -/
theorem h1AnisoBilin_sub_mat {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (u v : H1Box3 L) :
    h1AnisoBilin L (fun x => A₁ x - A₂ x) u v =
      h1AnisoBilin L A₁ u v - h1AnisoBilin L A₂ u v := by
  have hint : ∀ {A : AnisoMatR 3},
      (∀ i j : Fin 3, Continuous (fun x => A x i j)) → IsAnisoElliptic c_min C_max A →
      Integrable (fun x => dotProduct (fun i : Fin 3 => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
        ((A x).mulVec (fun j : Fin 3 => (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ))) (μBox3 L) :=
    fun {A} hAc hE => by
      have hi := L2.integrable_inner (𝕜 := ℝ) (h1GradLp L u)
        (mulAnisoLp hc_min hAc hE (h1GradLp L v))
      refine hi.congr ?_
      have hmem := mulAnisoLp_coeFn hc_min hAc hE (h1GradLp L v)
      filter_upwards [h1GradLp_coeFn L u, h1GradLp_coeFn L v, hmem] with x hu hv hm
      rw [hm, hu, hv, inner_gradProjCLM_mulVec]
  unfold h1AnisoBilin
  rw [← integral_sub (hint hA₁_cont hE₁) (hint hA₂_cont hE₂)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Matrix.sub_mulVec, dotProduct_sub]

/-- **Extension of `roughWkb_holder_bilin_err` from `C¹` to ALL `e ∈ H¹₀(Q_L)`:** -/
theorem roughWkb_holder_bilin_err_H10 {L r₀ s α c_min C_max L_A ρ : ℝ}
    (hL : 0 < L) (hr₀ : 0 < r₀) (hs : 0 < s) (hs1 : s ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hc_min : 0 < c_min) (hLA : 0 ≤ L_A) (hρ : 0 < ρ)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A)
    {x₀ ξ : R2} (hx0 : |x₀ 0| + s < L / 2) (hx1 : |x₀ 1| + s < L / 2)
    (hA_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A x i j - A (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    {wc ws : H1Box3 L}
    (hwc : wc = embH1 L hL (roughWkbCos L r₀ x₀ ξ s ρ)
      ((contDiff_roughWkbCos L r₀ x₀ ξ s ρ).of_le (by norm_num)))
    (hws : ws = embH1 L hL (roughWkbSin L r₀ x₀ ξ s ρ)
      ((contDiff_roughWkbSin L r₀ x₀ ξ s ρ).of_le (by norm_num)))
    {e : H1Box3 L} (he : e ∈ H10Box3 L hL) :
    let p₀ := pt3 x₀ (-L / 2)
    |h1AnisoBilin L (fun x => A x - A p₀) wc e| ≤
        roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α * Real.sqrt (h1GradNormSq L e) ∧
    |h1AnisoBilin L (fun x => A x - A p₀) ws e| ≤
        roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α * Real.sqrt (h1GradNormSq L e) := by
  intro p₀
  have hE0 : IsAnisoElliptic c_min C_max (fun _ => A p₀) := fun _ => hE p₀
  have hcont0 : ∀ i j : Fin 3, Continuous (fun _ : R3 => A p₀ i j) := fun _ _ => continuous_const
  have hcont_sub : ∀ w : H1Box3 L, Continuous (fun u : H1Box3 L =>
      h1AnisoBilin L (fun x => A x - A p₀) w u) := fun w => by
    have heq : (fun u : H1Box3 L => h1AnisoBilin L (fun x => A x - A p₀) w u) =
        fun u => h1AnisoBilin L A w u - h1AnisoBilin L (fun _ => A p₀) w u :=
      funext fun u => h1AnisoBilin_sub_mat hc_min hA_cont hcont0 hE hE0 w u
    rw [heq]
    exact (continuous_h1AnisoBilin_right hc_min hA_cont hE w).sub
      (continuous_h1AnisoBilin_right hc_min hcont0 hE0 w)
  have hcl : IsClosed { u : H1Box3 L |
      |h1AnisoBilin L (fun x => A x - A p₀) wc u| ≤
        roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α * Real.sqrt (h1GradNormSq L u) ∧
      |h1AnisoBilin L (fun x => A x - A p₀) ws u| ≤
        roughHolderBilinC r₀ ρ ‖ξ‖ * L_A * s ^ α * Real.sqrt (h1GradNormSq L u) } :=
    (isClosed_le (continuous_abs.comp (hcont_sub wc))
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_h1GradNormSq L)))).inter
    (isClosed_le (continuous_abs.comp (hcont_sub ws))
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_h1GradNormSq L))))
  refine H10Box3_closed_prop hL hcl (fun f hf _ => ?_) e he
  rw [hwc, hws,
    h1AnisoBilin_embH1 hL (fun x => A x - A p₀) _ (hf.of_le (by norm_num)),
    h1AnisoBilin_embH1 hL (fun x => A x - A p₀) _ (hf.of_le (by norm_num)),
    h1GradNormSq_embH1 hL (hf.of_le (by norm_num))]
  exact roughWkb_holder_bilin_err hL hr₀ hs hs1 hα0 hα1 hLA hρ hA_cont hx0 hx1 hA_hol
    (hf.of_le (by norm_num))

/-- Complexified `H¹(Q_L; ℂ)` space as real/imaginary pairs `H1Box3 L × H1Box3 L`. -/
abbrev H1Box3C (L : ℝ) := H1Box3 L × H1Box3 L

/-- Canonical embedding of a `C¹` complex function `u : R3 → ℂ` into `H1Box3C L`. -/
noncomputable def embH1C (L : ℝ) (hL : 0 < L) (u : R3 → ℂ) (hu : ContDiff ℝ 1 u) : H1Box3C L :=
  (embH1 L hL (fun x => (u x).re) (Complex.reCLM.contDiff.comp hu),
   embH1 L hL (fun x => (u x).im) (Complex.imCLM.contDiff.comp hu))

/-- Complexified unique weak `A`-harmonic Dirichlet lift on `H¹(Q_L; ℂ)`. -/
noncomputable def weakAnisoDirichletLiftC {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g : H1Box3C L) : H1Box3C L :=
  (weakAnisoDirichletLift hL hc_min hA_cont hE g.1,
   weakAnisoDirichletLift hL hc_min hA_cont hE g.2)

/-- Complex bilinear anisotropic form `∫_{Q_L} ∑ i j, B_{ij} (∇u)_i (∇v)_j dx` on `H¹(Q_L; ℂ)`
(bilinear, matching `RealAnalyticAnisotropicCalderon3D`). -/
noncomputable def h1AnisoBilinC (L : ℝ) (B : AnisoMatR 3) (u v : H1Box3C L) : ℂ :=
  ((h1AnisoBilin L B u.1 v.1 - h1AnisoBilin L B u.2 v.2 : ℝ) : ℂ) +
    Complex.I * ((h1AnisoBilin L B u.1 v.2 + h1AnisoBilin L B u.2 v.1 : ℝ) : ℂ)

/-- Complex `L²` gradient norm squared on `H¹(Q_L; ℂ)`. -/
noncomputable def h1GradNormSqC (L : ℝ) (u : H1Box3C L) : ℝ :=
  h1GradNormSq L u.1 + h1GradNormSq L u.2

/-- **Complex Weak Alessandrini Orthogonality from `HasEqualWeakH1AnisoDtN`:**
If `A₁, A₂` share their weak `H¹(Q_L)` conormal DtN map, then for EVERY pair of `C²` complex
boundary traces `g₁, g₂` with proved weak `H¹(Q_L; ℂ)` lifts `u₁ = lift(A₁, g₁)` and
`u₂ = lift(A₂, g₂)`, `h1AnisoBilinC L (A₁ - A₂) u₂ u₁ = 0`! -/
theorem hasEqualWeakH1AnisoDtN_alessandrini_zero_C {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min hA₁_cont hA₂_cont hE₁ hE₂)
    {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) :
    h1AnisoBilinC L (fun x => A₁ x - A₂ x)
      (weakAnisoDirichletLiftC hL hc_min hA₂_cont hE₂ (embH1C L hL g₂ (hg₂.of_le (by norm_num))))
      (weakAnisoDirichletLiftC hL hc_min hA₁_cont hE₁ (embH1C L hL g₁ (hg₁.of_le (by norm_num)))) =
      0 := by
  have hg1r : ContDiff ℝ 2 (fun x => (g₁ x).re) := Complex.reCLM.contDiff.comp hg₁
  have hg1i : ContDiff ℝ 2 (fun x => (g₁ x).im) := Complex.imCLM.contDiff.comp hg₁
  have hg2r : ContDiff ℝ 2 (fun x => (g₂ x).re) := Complex.reCLM.contDiff.comp hg₂
  have hg2i : ContDiff ℝ 2 (fun x => (g₂ x).im) := Complex.imCLM.contDiff.comp hg₂
  have hz : ∀ (a b : R3 → ℝ) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b),
      h1AnisoBilin L (fun x => A₁ x - A₂ x)
        (weakAnisoDirichletLift hL hc_min hA₂_cont hE₂ (embH1 L hL b (hb.of_le (by norm_num))))
        (weakAnisoDirichletLift hL hc_min hA₁_cont hE₁
          (embH1 L hL a (ha.of_le (by norm_num)))) = 0 :=
    fun a b ha hb => by
      rw [← weak_aniso_alessandrini_H1 hL hc_min hA₁_cont hA₂_cont hE₁ hE₂,
        hdtn a b ha hb, sub_self]
  unfold h1AnisoBilinC weakAnisoDirichletLiftC embH1C
  simp only [hz _ _ hg1r hg2r, hz _ _ hg1i hg2i, hz _ _ hg1i hg2r, hz _ _ hg1r hg2i,
    sub_self, add_zero, Complex.ofReal_zero, mul_zero, add_zero]

/-- **Complex Weak `H¹` A Priori Estimate (Zero `C²` Assumption on `u`):** -/
theorem aniso_box_H1_apriori_est_weak_C {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A)
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) :
    let V := embH1C L hL v (hv.of_le (by norm_num))
    let u := weakAnisoDirichletLiftC hL hc_min (fun i j => (hA i j).continuous) hE V
    h1GradNormSqC L (u.1 - V.1, u.2 - V.2) ≤
      (L ^ 2 / (12 * c_min ^ 2)) *
        ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ^ 2 := by
  intro V u
  have hvr : ContDiff ℝ 2 (fun x => (v x).re) := Complex.reCLM.contDiff.comp hv
  have hvi : ContDiff ℝ 2 (fun x => (v x).im) := Complex.imCLM.contDiff.comp hv
  have hr := aniso_box_H1_apriori_est_weak hL hc_min hA hE hvr
  have hi := aniso_box_H1_apriori_est_weak hL hc_min hA hE hvi
  have hsplit_div : ∀ x, divAnisoOpND b3 (anisoRealToC A) v x =
      (divAnisoOpR A (fun z => (v z).re) x : ℂ) +
        Complex.I * (divAnisoOpR A (fun z => (v z).im) x : ℂ) := fun x => by
    have hvr_c : ContDiff ℝ 2 (fun z => ((v z).re : ℂ)) := Complex.ofRealCLM.contDiff.comp hvr
    have hvi_c : ContDiff ℝ 2 (fun z => ((v z).im : ℂ)) := Complex.ofRealCLM.contDiff.comp hvi
    have hAc : ∀ i j : Fin 3, ContDiff ℝ 1 (fun z => anisoRealToC A z i j) := fun i j =>
      (Complex.ofRealCLM.contDiff.comp (hA i j)).of_le (by norm_num)
    have hdir_v : ∀ j : Fin 3, dirDeriv b3 j v =
        fun z => dirDeriv b3 j (fun w => ((v w).re : ℂ)) z +
          Complex.I * dirDeriv b3 j (fun w => ((v w).im : ℂ)) z := fun j => by
      funext z; unfold dirDeriv
      have hv_eq : v = (fun w => ((v w).re : ℂ)) + (Complex.I • fun w => ((v w).im : ℂ)) :=
        funext fun w => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [mul_comm Complex.I, Complex.re_add_im]
      rw [hv_eq, fderiv_add (hvr_c.differentiable (by norm_num) z)
        ((hvi_c.differentiable (by norm_num) z).const_smul Complex.I),
        fderiv_const_smul (hvi_c.differentiable (by norm_num) z)]
      simp [smul_eq_mul]
    have hterm_c : ∀ (w : R3 → ℂ), ContDiff ℝ 2 w → ∀ i : Fin 3,
        DifferentiableAt ℝ (fun y => ∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j w y) x :=
      fun w hw i => DifferentiableAt.fun_sum fun j _ =>
        ((hAc i j).differentiable one_ne_zero x).mul
          ((ContinuousLinearMap.apply ℝ ℂ (b3 j)).differentiableAt.comp x
            (((contDiff_succ_iff_fderiv.mp hw).2.2).differentiable one_ne_zero x))
    rw [← divAnisoOpND_ofReal_eq (fun i j => (hA i j).of_le (by norm_num)) hvr x,
      ← divAnisoOpND_ofReal_eq (fun i j => (hA i j).of_le (by norm_num)) hvi x]
    unfold divAnisoOpND
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : (fun y => ∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j v y) =
        (fun y => ∑ j : Fin 3, anisoRealToC A y i j *
          dirDeriv b3 j (fun w => ((v w).re : ℂ)) y) +
        Complex.I • (fun y => ∑ j : Fin 3, anisoRealToC A y i j *
          dirDeriv b3 j (fun w => ((v w).im : ℂ)) y) := by
      funext y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hdir_v j]; ring
    rw [hinner]
    change (fderiv ℝ ((fun y => ∑ j : Fin 3, anisoRealToC A y i j *
        dirDeriv b3 j (fun w => ((v w).re : ℂ)) y) +
      Complex.I • (fun y => ∑ j : Fin 3, anisoRealToC A y i j *
        dirDeriv b3 j (fun w => ((v w).im : ℂ)) y)) x) (b3 i) = _
    rw [fderiv_add (hterm_c _ hvr_c i) ((hterm_c _ hvi_c i).const_smul Complex.I),
      fderiv_const_smul (hterm_c _ hvi_c i)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rfl
  have hnorm_sq : ∀ x, ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ^ 2 =
      (divAnisoOpR A (fun z => (v z).re) x) ^ 2 + (divAnisoOpR A (fun z => (v z).im) x) ^ 2 :=
    fun x => by
      rw [hsplit_div x, Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
  have hdiv_cont : ∀ {w : R3 → ℝ}, ContDiff ℝ 2 w → Continuous (divAnisoOpR A w) :=
    fun hw => continuous_divAnisoOpR hA hw
  have hint_r : IntegrableOn (fun x => (divAnisoOpR A (fun z => (v z).re) x) ^ 2)
      (boxSetND b3 L) volume :=
    (memLp_two_μBox3_of_continuous L ((hdiv_cont hvr).pow 2)).integrable one_le_two
  have hint_i : IntegrableOn (fun x => (divAnisoOpR A (fun z => (v z).im) x) ^ 2)
      (boxSetND b3 L) volume :=
    (memLp_two_μBox3_of_continuous L ((hdiv_cont hvi).pow 2)).integrable one_le_two
  have hint_sum : (∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ^ 2) =
      (∫ x in boxSetND b3 L, (divAnisoOpR A (fun z => (v z).re) x) ^ 2) +
        (∫ x in boxSetND b3 L, (divAnisoOpR A (fun z => (v z).im) x) ^ 2) := by
    rw [← integral_add hint_r hint_i]
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hnorm_sq x
  unfold h1GradNormSqC
  rw [hint_sum, mul_add]
  exact add_le_add hr hi

/-- Compatibility of `h1AnisoBilinC` with the classical complex bilinear integral on embedded `C¹`
complex functions. -/
theorem h1AnisoBilinC_embH1C {L : ℝ} (hL : 0 < L) {B : AnisoMatR 3}
    (hB_cont : ∀ i j : Fin 3, Continuous (fun x => B x i j))
    {u v : R3 → ℂ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    h1AnisoBilinC L B (embH1C L hL u hu) (embH1C L hL v hv) =
      ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC B x i j * dirDeriv b3 i u x * dirDeriv b3 j v x := by
  have hur : ContDiff ℝ 1 (fun x => (u x).re) := Complex.reCLM.contDiff.comp hu
  have hui : ContDiff ℝ 1 (fun x => (u x).im) := Complex.imCLM.contDiff.comp hu
  have hvr : ContDiff ℝ 1 (fun x => (v x).re) := Complex.reCLM.contDiff.comp hv
  have hvi : ContDiff ℝ 1 (fun x => (v x).im) := Complex.imCLM.contDiff.comp hv
  have hb3 : ∀ i : Fin 3, b3 i = EuclideanSpace.single i (1 : ℝ) := fun i => by
    ext k; simp [b3, EuclideanSpace.basisFun_apply]
  have hdu : ∀ i x, dirDeriv b3 i u x =
      (gradVec (fun z => (u z).re) x i : ℂ) +
        Complex.I * (gradVec (fun z => (u z).im) x i : ℂ) := fun i x => by
    unfold dirDeriv gradVec
    have hd := (hu.differentiable one_ne_zero x).hasFDerivAt
    have hdr : fderiv ℝ (fun z => (u z).re) x = Complex.reCLM.comp (fderiv ℝ u x) :=
      (Complex.reCLM.hasFDerivAt.comp x hd).fderiv
    have hdi : fderiv ℝ (fun z => (u z).im) x = Complex.imCLM.comp (fderiv ℝ u x) :=
      (Complex.imCLM.hasFDerivAt.comp x hd).fderiv
    rw [hdr, hdi, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hb3 i]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hdv : ∀ j x, dirDeriv b3 j v x =
      (gradVec (fun z => (v z).re) x j : ℂ) +
        Complex.I * (gradVec (fun z => (v z).im) x j : ℂ) := fun j x => by
    unfold dirDeriv gradVec
    have hd := (hv.differentiable one_ne_zero x).hasFDerivAt
    have hdr : fderiv ℝ (fun z => (v z).re) x = Complex.reCLM.comp (fderiv ℝ v x) :=
      (Complex.reCLM.hasFDerivAt.comp x hd).fderiv
    have hdi : fderiv ℝ (fun z => (v z).im) x = Complex.imCLM.comp (fderiv ℝ v x) :=
      (Complex.imCLM.hasFDerivAt.comp x hd).fderiv
    rw [hdr, hdi, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hb3 j]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hbilin_c : ∀ {a b : R3 → ℝ}, ContDiff ℝ 1 a → ContDiff ℝ 1 b →
      IntegrableOn (fun x => dotProduct (gradVec a x) ((B x).mulVec (gradVec b x)))
        (boxSetND b3 L) volume := fun {a b} ha hb => by
    have hc : Continuous (fun x => dotProduct (gradVec a x) ((B x).mulVec (gradVec b x))) := by
      have : (fun x => dotProduct (gradVec a x) ((B x).mulVec (gradVec b x))) =
          fun x => ∑ i : Fin 3, ∑ j : Fin 3, gradVec a x i * (B x i j * gradVec b x j) := by
        funext x; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [this]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (continuous_gradVec_coord_h1 ha i).mul
          ((hB_cont i j).mul (continuous_gradVec_coord_h1 hb j))
    exact (memLp_two_μBox3_of_continuous L hc).integrable one_le_two
  unfold h1AnisoBilinC embH1C
  rw [h1AnisoBilin_embH1 hL B hur hvr, h1AnisoBilin_embH1 hL B hui hvi,
    h1AnisoBilin_embH1 hL B hur hvi, h1AnisoBilin_embH1 hL B hui hvr]
  unfold anisoWeakBilin anisoWeakEnergy
  have hi_re : IntegrableOn
      (fun x => ((dotProduct (gradVec (fun x => (u x).re) x)
          ((B x).mulVec (gradVec (fun x => (v x).re) x)) -
        dotProduct (gradVec (fun x => (u x).im) x)
          ((B x).mulVec (gradVec (fun x => (v x).im) x)) : ℝ) : ℂ))
      (boxSetND b3 L) volume :=
    Complex.ofRealCLM.integrable_comp ((hbilin_c hur hvr).sub (hbilin_c hui hvi))
  have hi_im : IntegrableOn
      (fun x => Complex.I * ((dotProduct (gradVec (fun x => (u x).re) x)
          ((B x).mulVec (gradVec (fun x => (v x).im) x)) +
        dotProduct (gradVec (fun x => (u x).im) x)
          ((B x).mulVec (gradVec (fun x => (v x).re) x)) : ℝ) : ℂ))
      (boxSetND b3 L) volume :=
    (Complex.ofRealCLM.integrable_comp ((hbilin_c hur hvi).add (hbilin_c hui hvr))).const_mul _
  rw [← integral_sub (hbilin_c hur hvr) (hbilin_c hui hvi),
    ← integral_add (hbilin_c hur hvi) (hbilin_c hui hvr),
    ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add hi_re hi_im]
  refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
  simp only [hdu, hdv, anisoRealToC, dotProduct, Matrix.mulVec, Finset.mul_sum]
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Integrability of `∇f(x)ᵀ B(x) ∇g(x)` on `μBox3 L` for continuous bounded `B`. -/
private lemma h1Bilin_mat_integrable {L M_B : ℝ} (hMB_nn : 0 ≤ M_B) {B : AnisoMatR 3}
    (hB_cont : ∀ i j : Fin 3, Continuous (fun x => B x i j))
    (hB_bd : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |B x i j| ≤ M_B) (f g : H1Box3 L) :
    Integrable (fun x => dotProduct (fun i : Fin 3 => (f.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
      ((B x).mulVec (fun j : Fin 3 => (g.1 x : EuclideanSpace ℝ (Fin 4)) j.succ))) (μBox3 L) := by
  have hmeas : AEStronglyMeasurable
      (fun x => dotProduct (fun i : Fin 3 => (f.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
        ((B x).mulVec (fun j : Fin 3 =>
          (g.1 x : EuclideanSpace ℝ (Fin 4)) j.succ))) (μBox3 L) := by
    have hrew : (fun x => dotProduct
        (fun i : Fin 3 => (f.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
        ((B x).mulVec (fun j : Fin 3 => (g.1 x : EuclideanSpace ℝ (Fin 4)) j.succ))) =
        fun x => ∑ i : Fin 3, ∑ j : Fin 3,
          (f.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
            (B x i j * (g.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) := by
      funext x; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hrew]
    have hfx : AEStronglyMeasurable (fun x => (f.1 x : EuclideanSpace ℝ (Fin 4)).ofLp) (μBox3 L) :=
      (EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable f.1)
    have hgx : AEStronglyMeasurable (fun x => (g.1 x : EuclideanSpace ℝ (Fin 4)).ofLp) (μBox3 L) :=
      (EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g.1)
    have hs := Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin 3)) fun i _ =>
      Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin 3)) fun j _ =>
        ((continuous_apply i.succ).comp_aestronglyMeasurable hfx).mul
          ((hB_cont i j).aestronglyMeasurable.mul
            ((continuous_apply j.succ).comp_aestronglyMeasurable hgx))
    refine hs.congr (Eventually.of_forall fun x => ?_)
    simp [Finset.sum_apply]
  have hdom : Integrable (fun x => 3 * M_B * (‖(h1GradLp L f) x‖ * ‖(h1GradLp L g) x‖))
      (μBox3 L) :=
    ((Lp.memLp (h1GradLp L f)).norm.integrable_mul (Lp.memLp (h1GradLp L g)).norm).const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L),
    gradProjCLM.coeFn_compLp f.1, gradProjCLM.coeFn_compLp g.1] with x hx hfg hgg
  let a : Fin 3 → ℝ := fun i => (f.1 x : EuclideanSpace ℝ (Fin 4)) i.succ
  let b : Fin 3 → ℝ := fun j => (g.1 x : EuclideanSpace ℝ (Fin 4)) j.succ
  have h1 : |dotProduct a ((B x).mulVec b)| ≤
      M_B * (∑ i : Fin 3, |a i|) * (∑ j : Fin 3, |b j|) := by
    have hsum : dotProduct a ((B x).mulVec b) =
        ∑ i : Fin 3, ∑ j : Fin 3, a i * (B x i j * b j) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hsum]
    calc |∑ i : Fin 3, ∑ j : Fin 3, a i * (B x i j * b j)|
        ≤ ∑ i : Fin 3, |∑ j : Fin 3, a i * (B x i j * b j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |a i * (B x i j * b j)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |a i| * (M_B * |b j|) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hB_bd x hx i j) (abs_nonneg _)) (abs_nonneg _)
      _ = M_B * (∑ i : Fin 3, |a i|) * (∑ j : Fin 3, |b j|) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hcs : ∀ v : Fin 3 → ℝ,
      (∑ i : Fin 3, |v i|) ≤ Real.sqrt 3 * Real.sqrt (∑ i : Fin 3, v i ^ 2) := fun v => by
    have hsq : (∑ i : Fin 3, |v i|) ^ 2 ≤ 3 * ∑ i : Fin 3, v i ^ 2 := by
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (|v 0| - |v 1|), sq_nonneg (|v 0| - |v 2|),
        sq_nonneg (|v 1| - |v 2|), sq_abs (v 0), sq_abs (v 1), sq_abs (v 2)]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt hsq)
  have hna : Real.sqrt (∑ i : Fin 3, a i ^ 2) = ‖(h1GradLp L f) x‖ := by
    change _ = ‖(gradProjCLM.compLp f.1) x‖
    rw [hfg, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [gradProjCLM, a, Real.norm_eq_abs, sq_abs]
  have hnb : Real.sqrt (∑ j : Fin 3, b j ^ 2) = ‖(h1GradLp L g) x‖ := by
    change _ = ‖(gradProjCLM.compLp g.1) x‖
    rw [hgg, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by simp [gradProjCLM, b, Real.norm_eq_abs, sq_abs]
  have ha_le : ∑ i : Fin 3, |a i| ≤ Real.sqrt 3 * ‖(h1GradLp L f) x‖ := by rw [← hna]; exact hcs a
  have hb_le : ∑ j : Fin 3, |b j| ≤ Real.sqrt 3 * ‖(h1GradLp L g) x‖ := by rw [← hnb]; exact hcs b
  rw [Real.norm_eq_abs]
  calc |dotProduct a ((B x).mulVec b)|
      ≤ M_B * (∑ i : Fin 3, |a i|) * (∑ j : Fin 3, |b j|) := h1
    _ ≤ M_B * (Real.sqrt 3 * ‖(h1GradLp L f) x‖) * (Real.sqrt 3 * ‖(h1GradLp L g) x‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha_le hMB_nn) hb_le
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (mul_nonneg hMB_nn (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    _ = (Real.sqrt 3 * Real.sqrt 3) * M_B * (‖(h1GradLp L f) x‖ * ‖(h1GradLp L g) x‖) := by ring
    _ = 3 * M_B * (‖(h1GradLp L f) x‖ * ‖(h1GradLp L g) x‖) := by
        rw [Real.mul_self_sqrt (by norm_num)]

/-- Additivity in the first slot for `h1AnisoBilin L B` when `B` is continuous and bounded. -/
private lemma h1AnisoBilin_mat_add_left {L M_B : ℝ} (hMB_nn : 0 ≤ M_B) {B : AnisoMatR 3}
    (hB_cont : ∀ i j : Fin 3, Continuous (fun x => B x i j))
    (hB_bd : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |B x i j| ≤ M_B)
    (f₁ f₂ g : H1Box3 L) :
    h1AnisoBilin L B (f₁ + f₂) g = h1AnisoBilin L B f₁ g + h1AnisoBilin L B f₂ g := by
  unfold h1AnisoBilin
  rw [← integral_add (h1Bilin_mat_integrable hMB_nn hB_cont hB_bd f₁ g)
    (h1Bilin_mat_integrable hMB_nn hB_cont hB_bd f₂ g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f₁.1 f₂.1] with x hx
  change dotProduct (fun i : Fin 3 => ((f₁.1 + f₂.1) x : EuclideanSpace ℝ (Fin 4)) i.succ) _ = _
  rw [hx]
  simp only [Pi.add_apply, PiLp.add_apply, dotProduct, Finset.sum_add_distrib, add_mul]

/-- Additivity in the second slot for `h1AnisoBilin L B` when `B` is continuous and bounded. -/
private lemma h1AnisoBilin_mat_add_right {L M_B : ℝ} (hMB_nn : 0 ≤ M_B) {B : AnisoMatR 3}
    (hB_cont : ∀ i j : Fin 3, Continuous (fun x => B x i j))
    (hB_bd : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |B x i j| ≤ M_B)
    (f g₁ g₂ : H1Box3 L) :
    h1AnisoBilin L B f (g₁ + g₂) = h1AnisoBilin L B f g₁ + h1AnisoBilin L B f g₂ := by
  unfold h1AnisoBilin
  rw [← integral_add (h1Bilin_mat_integrable hMB_nn hB_cont hB_bd f g₁)
    (h1Bilin_mat_integrable hMB_nn hB_cont hB_bd f g₂)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add g₁.1 g₂.1] with x hx
  change dotProduct _ ((B x).mulVec (fun j : Fin 3 =>
    ((g₁.1 + g₂.1) x : EuclideanSpace ℝ (Fin 4)) j.succ)) = _
  rw [hx]
  simp only [Pi.add_apply, PiLp.add_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_add_distrib, mul_add]

/-- Cauchy–Schwarz for `MemLp 2` real functions on `μBox3 L`. -/
private lemma integral_mul_le_sqrt_mul_sqrt {L : ℝ} {f g : R3 → ℝ}
    (hf : MemLp f 2 (μBox3 L)) (hg : MemLp g 2 (μBox3 L)) :
    ∫ x, f x * g x ∂(μBox3 L) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂(μBox3 L)) * Real.sqrt (∫ x, g x ^ 2 ∂(μBox3 L)) := by
  have hinner := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  have hlhs : ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂(μBox3 L) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  have hnorm_eq : ∀ {h : R3 → ℝ} (hh : MemLp h 2 (μBox3 L)),
      ‖hh.toLp h‖ = Real.sqrt (∫ x, h x ^ 2 ∂(μBox3 L)) := fun {h} hh => by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hlhs, hnorm_eq hf, hnorm_eq hg] at hinner
  exact (le_abs_self _).trans hinner

/-- Direct complex Cauchy–Schwarz bound on `h1AnisoBilinC L B F G` with exact constant `3 * M_B`. -/
private lemma h1AnisoBilinC_bound_3MB {L M_B : ℝ} (hMB_nn : 0 ≤ M_B) {B : AnisoMatR 3}
    (hB_cont : ∀ i j : Fin 3, Continuous (fun x => B x i j))
    (hB_bd : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |B x i j| ≤ M_B)
    (F G : H1Box3C L) :
    ‖h1AnisoBilinC L B F G‖ ≤
      3 * M_B * (Real.sqrt (h1GradNormSqC L F) * Real.sqrt (h1GradNormSqC L G)) := by
  have hint := h1Bilin_mat_integrable hMB_nn hB_cont hB_bd
  let gF : R3 → Fin 3 → ℂ := fun x i =>
    (((F.1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ : ℝ) : ℂ) +
      Complex.I * (((F.2.1 x : EuclideanSpace ℝ (Fin 4)) i.succ : ℝ) : ℂ)
  let gG : R3 → Fin 3 → ℂ := fun x j =>
    (((G.1.1 x : EuclideanSpace ℝ (Fin 4)) j.succ : ℝ) : ℂ) +
      Complex.I * (((G.2.1 x : EuclideanSpace ℝ (Fin 4)) j.succ : ℝ) : ℂ)
  let nF : R3 → ℝ := fun x => Real.sqrt (∑ i : Fin 3, ‖gF x i‖ ^ 2)
  let nG : R3 → ℝ := fun x => Real.sqrt (∑ j : Fin 3, ‖gG x j‖ ^ 2)
  have hcs3 : ∀ (a : Fin 3 → ℂ),
      ∑ i : Fin 3, ‖a i‖ ≤ Real.sqrt 3 * Real.sqrt (∑ i : Fin 3, ‖a i‖ ^ 2) := fun a => by
    have hsq : (∑ i : Fin 3, ‖a i‖) ^ 2 ≤ 3 * ∑ i : Fin 3, ‖a i‖ ^ 2 := by
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (‖a 0‖ - ‖a 1‖), sq_nonneg (‖a 0‖ - ‖a 2‖),
        sq_nonneg (‖a 1‖ - ‖a 2‖)]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt hsq)
  have hpt : ∀ x ∈ boxSetND b3 L,
      ‖∑ i : Fin 3, ∑ j : Fin 3, (B x i j : ℂ) * gF x i * gG x j‖ ≤
        3 * M_B * (nF x * nG x) := fun x hx => by
    have h1 : ‖∑ i : Fin 3, ∑ j : Fin 3, (B x i j : ℂ) * gF x i * gG x j‖ ≤
        M_B * (∑ i : Fin 3, ‖gF x i‖) * (∑ j : Fin 3, ‖gG x j‖) := by
      calc ‖∑ i : Fin 3, ∑ j : Fin 3, (B x i j : ℂ) * gF x i * gG x j‖
          ≤ ∑ i : Fin 3, ‖∑ j : Fin 3, (B x i j : ℂ) * gF x i * gG x j‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖(B x i j : ℂ) * gF x i * gG x j‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, M_B * ‖gF x i‖ * ‖gG x j‖ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hB_bd x hx i j) (norm_nonneg _)) (norm_nonneg _)
        _ = M_B * (∑ i : Fin 3, ‖gF x i‖) * (∑ j : Fin 3, ‖gG x j‖) := by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    calc ‖∑ i : Fin 3, ∑ j : Fin 3, (B x i j : ℂ) * gF x i * gG x j‖
        ≤ M_B * (∑ i : Fin 3, ‖gF x i‖) * (∑ j : Fin 3, ‖gG x j‖) := h1
      _ ≤ M_B * (Real.sqrt 3 * nF x) * (Real.sqrt 3 * nG x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hcs3 (gF x)) hMB_nn) (hcs3 (gG x))
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (mul_nonneg hMB_nn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      _ = (Real.sqrt 3 * Real.sqrt 3) * M_B * (nF x * nG x) := by ring
      _ = 3 * M_B * (nF x * nG x) := by rw [Real.mul_self_sqrt (by norm_num)]
  have hmeas_g : ∀ (U : H1Box3C L) (i : Fin 3),
      AEStronglyMeasurable (fun x => (((U.1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ : ℝ) : ℂ) +
        Complex.I * (((U.2.1 x : EuclideanSpace ℝ (Fin 4)) i.succ : ℝ) : ℂ)) (μBox3 L) :=
    fun U i => by
      have h1 := (EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable U.1.1)
      have h2 := (EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable U.2.1)
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((continuous_apply i.succ).comp_aestronglyMeasurable h1)).add
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((continuous_apply i.succ).comp_aestronglyMeasurable h2)).const_mul Complex.I)
  have hmem_n : ∀ (U : H1Box3C L),
      let gU : R3 → Fin 3 → ℂ := fun x i =>
        (((U.1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ : ℝ) : ℂ) +
          Complex.I * (((U.2.1 x : EuclideanSpace ℝ (Fin 4)) i.succ : ℝ) : ℂ)
      let nU : R3 → ℝ := fun x => Real.sqrt (∑ i : Fin 3, ‖gU x i‖ ^ 2)
      MemLp nU 2 (μBox3 L) ∧ ∫ x, (nU x) ^ 2 ∂(μBox3 L) = h1GradNormSqC L U := fun U => by
    intro gU nU
    have hsq_eq : ∀ x, nU x ^ 2 =
        ∑ i : Fin 3, (((U.1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2 +
          ((U.2.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2) := fun x => by
      dsimp only [nU]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [gU]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hmeas_n : AEStronglyMeasurable nU (μBox3 L) := by
      have hs := Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin 3)) fun i _ =>
        ((hmeas_g U i).norm).pow 2
      exact Real.continuous_sqrt.comp_aestronglyMeasurable
        (hs.congr (Eventually.of_forall fun x => by simp [Finset.sum_apply, gU]))
    have hint_part : ∀ (u : H1Box3 L),
        Integrable (fun x => ∑ i : Fin 3, ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2)
          (μBox3 L) := fun u => by
      refine (L2.integrable_inner (𝕜 := ℝ) (h1GradLp L u) (h1GradLp L u)).congr ?_
      filter_upwards [gradProjCLM.coeFn_compLp u.1] with x hx
      change inner ℝ ((gradProjCLM.compLp u.1) x) ((gradProjCLM.compLp u.1) x) = _
      rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by simp [gradProjCLM, Real.norm_eq_abs, sq_abs]
    have hmem : MemLp nU 2 (μBox3 L) := by
      refine ((Lp.memLp (h1GradLp L U.1)).norm.add (Lp.memLp (h1GradLp L U.2)).norm).mono'
        hmeas_n ?_
      filter_upwards [gradProjCLM.coeFn_compLp U.1.1, gradProjCLM.coeFn_compLp U.2.1] with x h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have heq1 : ∑ i : Fin 3, ((U.1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2 =
          ‖(h1GradLp L U.1) x‖ ^ 2 := by
        change _ = ‖(gradProjCLM.compLp U.1.1) x‖ ^ 2
        rw [h1, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by simp [gradProjCLM, Real.norm_eq_abs, sq_abs]
      have heq2 : ∑ i : Fin 3, ((U.2.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2 =
          ‖(h1GradLp L U.2) x‖ ^ 2 := by
        change _ = ‖(gradProjCLM.compLp U.2.1) x‖ ^ 2
        rw [h2, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => by simp [gradProjCLM, Real.norm_eq_abs, sq_abs]
      have hsq : nU x ^ 2 ≤ (‖(h1GradLp L U.1) x‖ + ‖(h1GradLp L U.2) x‖) ^ 2 := by
        rw [hsq_eq x, Finset.sum_add_distrib, heq1, heq2]
        nlinarith [norm_nonneg ((h1GradLp L U.1) x), norm_nonneg ((h1GradLp L U.2) x)]
      calc nU x = Real.sqrt (nU x ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
        _ ≤ Real.sqrt ((‖(h1GradLp L U.1) x‖ + ‖(h1GradLp L U.2) x‖) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖(h1GradLp L U.1) x‖ + ‖(h1GradLp L U.2) x‖ := Real.sqrt_sq (by positivity)
    refine ⟨hmem, ?_⟩
    have hrew : (fun x => (nU x) ^ 2) = fun x =>
        (∑ i : Fin 3, ((U.1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2) +
        (∑ i : Fin 3, ((U.2.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2) :=
      funext fun x => by rw [hsq_eq x, Finset.sum_add_distrib]
    rw [hrew, integral_add (hint_part U.1) (hint_part U.2), ← h1GradNormSq_eq_integral,
      ← h1GradNormSq_eq_integral]
    rfl
  obtain ⟨hmem_nF, hint_nF⟩ := hmem_n F
  obtain ⟨hmem_nG, hint_nG⟩ := hmem_n G
  have hbilin_eq : h1AnisoBilinC L B F G =
      ∫ x, (∑ i : Fin 3, ∑ j : Fin 3, (B x i j : ℂ) * gF x i * gG x j) ∂(μBox3 L) := by
    unfold h1AnisoBilinC h1AnisoBilin
    have hi_re : Integrable (fun x =>
        (((fun i : Fin 3 => (F.1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ⬝ᵥ
            (B x).mulVec (fun j : Fin 3 => (G.1.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) -
          (fun i : Fin 3 => (F.2.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ⬝ᵥ
            (B x).mulVec (fun j : Fin 3 => (G.2.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) : ℝ) : ℂ))
        (μBox3 L) :=
      Complex.ofRealCLM.integrable_comp ((hint F.1 G.1).sub (hint F.2 G.2))
    have hi_im : Integrable (fun x =>
        Complex.I * (((fun i : Fin 3 => (F.1.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ⬝ᵥ
            (B x).mulVec (fun j : Fin 3 => (G.2.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) +
          (fun i : Fin 3 => (F.2.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ⬝ᵥ
            (B x).mulVec (fun j : Fin 3 => (G.1.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) : ℝ) : ℂ))
        (μBox3 L) :=
      (Complex.ofRealCLM.integrable_comp ((hint F.1 G.2).add (hint F.2 G.1))).const_mul _
    rw [← integral_sub (hint F.1 G.1) (hint F.2 G.2),
      ← integral_add (hint F.1 G.2) (hint F.2 G.1),
      ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
      ← integral_add hi_re hi_im]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [gF, gG, dotProduct, Matrix.mulVec, Finset.mul_sum]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring_nf; simp [Complex.I_sq]; ring
  rw [hbilin_eq]
  have hint_prod : Integrable (fun x => nF x * nG x) (μBox3 L) := hmem_nF.integrable_mul hmem_nG
  have hnorm_le :
      ‖∫ x, (∑ i : Fin 3, ∑ j : Fin 3, (B x i j : ℂ) * gF x i * gG x j) ∂(μBox3 L)‖ ≤
      ∫ x, 3 * M_B * (nF x * nG x) ∂(μBox3 L) := by
    calc ‖∫ x, (∑ i : Fin 3, ∑ j : Fin 3, (B x i j : ℂ) * gF x i * gG x j) ∂(μBox3 L)‖
        ≤ ∫ x, ‖∑ i : Fin 3, ∑ j : Fin 3, (B x i j : ℂ) * gF x i * gG x j‖ ∂(μBox3 L) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, 3 * M_B * (nF x * nG x) ∂(μBox3 L) := by
          refine integral_mono_ae ?_ (hint_prod.const_mul (3 * M_B)) ?_
          · have hmeas_c : AEStronglyMeasurable
                (fun x => ∑ i : Fin 3, ∑ j : Fin 3, (B x i j : ℂ) * gF x i * gG x j)
                (μBox3 L) := by
              have hs := Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin 3)) fun i _ =>
                Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin 3)) fun j _ =>
                  ((Complex.continuous_ofReal.comp (hB_cont i j)).aestronglyMeasurable.mul
                    (hmeas_g F i)).mul (hmeas_g G j)
              exact hs.congr (Eventually.of_forall fun x => by simp [Finset.sum_apply, gF, gG])
            refine (hint_prod.const_mul (3 * M_B)).mono' hmeas_c.norm ?_
            filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            exact hpt x hx
          · filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
            exact hpt x hx
  have hcs_int : ∫ x, nF x * nG x ∂(μBox3 L) ≤
      Real.sqrt (h1GradNormSqC L F) * Real.sqrt (h1GradNormSqC L G) := by
    rw [← hint_nF, ← hint_nG]
    exact integral_mul_le_sqrt_mul_sqrt hmem_nF hmem_nG
  calc ‖∫ x, (∑ i : Fin 3, ∑ j : Fin 3, (B x i j : ℂ) * gF x i * gG x j) ∂(μBox3 L)‖
      ≤ ∫ x, 3 * M_B * (nF x * nG x) ∂(μBox3 L) := hnorm_le
    _ = 3 * M_B * ∫ x, nF x * nG x ∂(μBox3 L) := integral_const_mul _ _
    _ ≤ 3 * M_B * (Real.sqrt (h1GradNormSqC L F) * Real.sqrt (h1GradNormSqC L G)) :=
        mul_le_mul_of_nonneg_left hcs_int (by positivity)

/-- **Weak `H¹(Q_L; ℂ)` Bilinear Perturbation Bound (Zero `C²` Assumption on `u₁, u₂`):**
Replaces exact weak `H¹` solutions `(u₁, u₂)` by smooth quasimodes `(v₁, v₂)` with the same
boundary trace, controlled unconditionally by `aniso_box_H1_apriori_est_weak_C`. -/
theorem aniso_bilinear_perturbation_bound_H1 {L c_min C_max M_B : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hMB_nn : 0 ≤ M_B)
    {A₁ A₂ B : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => A₂ x i j))
    (hB_cont : ∀ i j : Fin 3, Continuous (fun x => B x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hB_bd : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |B x i j| ≤ M_B)
    {v₁ v₂ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂)
    {G₁ G₂ R₁ R₂ : ℝ} (_hG₁_nn : 0 ≤ G₁) (_hG₂_nn : 0 ≤ G₂)
    (_hR₁_nn : 0 ≤ R₁) (_hR₂_nn : 0 ≤ R₂)
    (hGv1 : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v₁ x‖ ^ 2 ≤ G₁)
    (hGv2 : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v₂ x‖ ^ 2 ≤ G₂)
    (hRes1 : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A₁) v₁ x‖ ^ 2 ≤ R₁)
    (hRes2 : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A₂) v₂ x‖ ^ 2 ≤ R₂) :
    let u₁ := weakAnisoDirichletLiftC hL hc_min (fun i j => (hA₁ i j).continuous) hE₁
      (embH1C L hL v₁ (hv₁.of_le (by norm_num)))
    let u₂ := weakAnisoDirichletLiftC hL hc_min (fun i j => (hA₂ i j).continuous) hE₂
      (embH1C L hL v₂ (hv₂.of_le (by norm_num)))
    ‖h1AnisoBilinC L B u₂ u₁ -
      (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC B x i j * dirDeriv b3 i v₂ x * dirDeriv b3 j v₁ x)‖ ≤
      3 * M_B * (Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * R₂) * Real.sqrt G₁ +
        Real.sqrt G₂ * Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * R₁) +
        Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * R₂) *
          Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * R₁)) := by
  intro u₁ u₂
  set V₁ : H1Box3C L := embH1C L hL v₁ (hv₁.of_le (by norm_num))
  set V₂ : H1Box3C L := embH1C L hL v₂ (hv₂.of_le (by norm_num))
  set W₁ : H1Box3C L := (u₁.1 - V₁.1, u₁.2 - V₁.2)
  set W₂ : H1Box3C L := (u₂.1 - V₂.1, u₂.2 - V₂.2)
  have hadd_l := h1AnisoBilin_mat_add_left hMB_nn hB_cont hB_bd
  have hadd_r := h1AnisoBilin_mat_add_right hMB_nn hB_cont hB_bd
  have hcomp_bd := h1AnisoBilinC_bound_3MB hMB_nn hB_cont hB_bd
  have hsplit : h1AnisoBilinC L B u₂ u₁ - h1AnisoBilinC L B V₂ V₁ =
      h1AnisoBilinC L B W₂ V₁ + h1AnisoBilinC L B V₂ W₁ + h1AnisoBilinC L B W₂ W₁ := by
    have hu1_1 : u₁.1 = V₁.1 + W₁.1 := by dsimp only [W₁]; abel
    have hu1_2 : u₁.2 = V₁.2 + W₁.2 := by dsimp only [W₁]; abel
    have hu2_1 : u₂.1 = V₂.1 + W₂.1 := by dsimp only [W₂]; abel
    have hu2_2 : u₂.2 = V₂.2 + W₂.2 := by dsimp only [W₂]; abel
    unfold h1AnisoBilinC
    rw [hu1_1, hu1_2, hu2_1, hu2_2]
    simp only [hadd_l, hadd_r]
    push_cast; ring
  have hV_eq : h1AnisoBilinC L B V₂ V₁ =
      ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC B x i j * dirDeriv b3 i v₂ x * dirDeriv b3 j v₁ x :=
    h1AnisoBilinC_embH1C hL hB_cont (hv₂.of_le (by norm_num)) (hv₁.of_le (by norm_num))
  have hgradV : ∀ {v : R3 → ℂ} (hv : ContDiff ℝ 2 v),
      h1GradNormSqC L (embH1C L hL v (hv.of_le (by norm_num))) =
        ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2 := fun {v} hv => by
    have hvr : ContDiff ℝ 1 (fun x => (v x).re) :=
      (Complex.reCLM.contDiff.comp hv).of_le (by norm_num)
    have hvi : ContDiff ℝ 1 (fun x => (v x).im) :=
      (Complex.imCLM.contDiff.comp hv).of_le (by norm_num)
    have hb3 : ∀ i : Fin 3, b3 i = EuclideanSpace.single i (1 : ℝ) := fun i => by
      ext k; simp [b3, EuclideanSpace.basisFun_apply]
    have hd_sq : ∀ x j, ‖dirDeriv b3 j v x‖ ^ 2 =
        (gradVec (fun z => (v z).re) x j) ^ 2 + (gradVec (fun z => (v z).im) x j) ^ 2 :=
      fun x j => by
        unfold dirDeriv gradVec
        have hd := (hv.differentiable (by norm_num) x).hasFDerivAt
        have hdr : fderiv ℝ (fun z => (v z).re) x = Complex.reCLM.comp (fderiv ℝ v x) :=
          (Complex.reCLM.hasFDerivAt.comp x hd).fderiv
        have hdi : fderiv ℝ (fun z => (v z).im) x = Complex.imCLM.comp (fderiv ℝ v x) :=
          (Complex.imCLM.hasFDerivAt.comp x hd).fderiv
        rw [hdr, hdi, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hb3 j,
          Complex.sq_norm, Complex.normSq_apply]
        simp [sq]
    unfold h1GradNormSqC embH1C
    rw [h1GradNormSq_embH1 hL hvr, h1GradNormSq_embH1 hL hvi]
    have hi1 : IntegrableOn (fun x => ∑ j : Fin 3, (gradVec (fun z => (v z).re) x j) ^ 2)
        (boxSetND b3 L) volume :=
      (memLp_two_μBox3_of_continuous L (continuous_finsetSum _ fun j _ =>
        (continuous_gradVec_coord_h1 hvr j).pow 2)).integrable one_le_two
    have hi2 : IntegrableOn (fun x => ∑ j : Fin 3, (gradVec (fun z => (v z).im) x j) ^ 2)
        (boxSetND b3 L) volume :=
      (memLp_two_μBox3_of_continuous L (continuous_finsetSum _ fun j _ =>
        (continuous_gradVec_coord_h1 hvi j).pow 2)).integrable one_le_two
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (hd_sq x j).symm
  have hGW1 : h1GradNormSqC L W₁ ≤ L ^ 2 / (12 * c_min ^ 2) * R₁ :=
    (aniso_box_H1_apriori_est_weak_C hL hc_min hA₁ hE₁ hv₁).trans
      (mul_le_mul_of_nonneg_left hRes1 (by positivity))
  have hGW2 : h1GradNormSqC L W₂ ≤ L ^ 2 / (12 * c_min ^ 2) * R₂ :=
    (aniso_box_H1_apriori_est_weak_C hL hc_min hA₂ hE₂ hv₂).trans
      (mul_le_mul_of_nonneg_left hRes2 (by positivity))
  have hGV1 : h1GradNormSqC L V₁ ≤ G₁ := (hgradV hv₁).le.trans hGv1
  have hGV2 : h1GradNormSqC L V₂ ≤ G₂ := (hgradV hv₂).le.trans hGv2
  have hb1 : ‖h1AnisoBilinC L B W₂ V₁‖ ≤
      3 * M_B * (Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * R₂) * Real.sqrt G₁) :=
    (hcomp_bd W₂ V₁).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt hGW2) (Real.sqrt_le_sqrt hGV1)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity))
  have hb2 : ‖h1AnisoBilinC L B V₂ W₁‖ ≤
      3 * M_B * (Real.sqrt G₂ * Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * R₁)) :=
    (hcomp_bd V₂ W₁).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt hGV2) (Real.sqrt_le_sqrt hGW1)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity))
  have hb3 : ‖h1AnisoBilinC L B W₂ W₁‖ ≤
      3 * M_B * (Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * R₂) *
        Real.sqrt (L ^ 2 / (12 * c_min ^ 2) * R₁)) :=
    (hcomp_bd W₂ W₁).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt hGW2) (Real.sqrt_le_sqrt hGW1)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity))
  rw [← hV_eq, hsplit]
  exact ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hb1 hb2)) hb3)).trans_eq (by ring)

/-- Complex boundary trace congruence: two `C²` complex functions sharing `HasSameBdryTrace L`
produce identical weak `H¹(Q_L; ℂ)` Dirichlet lifts. -/
theorem weakAnisoDirichletLiftC_congr_sameBdryTrace {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) {g₁ g₂ : R3 → ℂ}
    (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (htr : HasSameBdryTrace L g₁ g₂) :
    weakAnisoDirichletLiftC hL hc_min hA_cont hE (embH1C L hL g₁ (hg₁.of_le (by norm_num))) =
      weakAnisoDirichletLiftC hL hc_min hA_cont hE (embH1C L hL g₂ (hg₂.of_le (by norm_num))) := by
  have htr_re : HasSameBdryTraceR L (fun x => (g₁ x).re) (fun x => (g₂ x).re) := fun j y hy => by
    obtain ⟨hp, hn⟩ := htr j y hy
    exact ⟨congrArg Complex.re hp, congrArg Complex.re hn⟩
  have htr_im : HasSameBdryTraceR L (fun x => (g₁ x).im) (fun x => (g₂ x).im) := fun j y hy => by
    obtain ⟨hp, hn⟩ := htr j y hy
    exact ⟨congrArg Complex.im hp, congrArg Complex.im hn⟩
  unfold weakAnisoDirichletLiftC embH1C
  exact Prod.ext
    (weakAnisoDirichletLift_congr_trace hL hc_min hA_cont hE
      (embH1_sub_mem_H10Box3_of_sameBdryTrace hL (Complex.reCLM.contDiff.comp hg₁)
        (Complex.reCLM.contDiff.comp hg₂) htr_re))
    (weakAnisoDirichletLift_congr_trace hL hc_min hA_cont hE
      (embH1_sub_mem_H10Box3_of_sameBdryTrace hL (Complex.imCLM.contDiff.comp hg₁)
        (Complex.imCLM.contDiff.comp hg₂) htr_im))

/-- Equal weak `H¹(Q_L)` conormal DtN maps imply equal complex bilinear Dirichlet energies for
weak `H¹(Q_L; ℂ)` lifts of any pair of `C²` complex boundary traces. -/
theorem hasEqualWeakH1AnisoDtN_energy_eq_C {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min hA₁_cont hA₂_cont hE₁ hE₂)
    {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) :
    h1AnisoBilinC L A₁
        (weakAnisoDirichletLiftC hL hc_min hA₁_cont hE₁ (embH1C L hL g₂ (hg₂.of_le (by norm_num))))
        (weakAnisoDirichletLiftC hL hc_min hA₁_cont hE₁
          (embH1C L hL g₁ (hg₁.of_le (by norm_num)))) =
      h1AnisoBilinC L A₂
        (weakAnisoDirichletLiftC hL hc_min hA₂_cont hE₂ (embH1C L hL g₂ (hg₂.of_le (by norm_num))))
        (weakAnisoDirichletLiftC hL hc_min hA₂_cont hE₂
          (embH1C L hL g₁ (hg₁.of_le (by norm_num)))) := by
  have heq : ∀ (a b : R3 → ℝ) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b),
      h1AnisoBilin L A₁
          (weakAnisoDirichletLift hL hc_min hA₁_cont hE₁ (embH1 L hL a (ha.of_le (by norm_num))))
          (weakAnisoDirichletLift hL hc_min hA₁_cont hE₁ (embH1 L hL b (hb.of_le (by norm_num)))) =
        h1AnisoBilin L A₂
          (weakAnisoDirichletLift hL hc_min hA₂_cont hE₂ (embH1 L hL a (ha.of_le (by norm_num))))
          (weakAnisoDirichletLift hL hc_min hA₂_cont hE₂ (embH1 L hL b (hb.of_le (by norm_num)))) :=
    fun a b ha hb => by
      rw [← weakAnisoDtNPairing_eq_energy, ← weakAnisoDtNPairing_eq_energy]
      exact hdtn a b ha hb
  have hg1r : ContDiff ℝ 2 (fun x => (g₁ x).re) := Complex.reCLM.contDiff.comp hg₁
  have hg1i : ContDiff ℝ 2 (fun x => (g₁ x).im) := Complex.imCLM.contDiff.comp hg₁
  have hg2r : ContDiff ℝ 2 (fun x => (g₂ x).re) := Complex.reCLM.contDiff.comp hg₂
  have hg2i : ContDiff ℝ 2 (fun x => (g₂ x).im) := Complex.imCLM.contDiff.comp hg₂
  unfold h1AnisoBilinC weakAnisoDirichletLiftC embH1C
  rw [heq _ _ hg2r hg1r, heq _ _ hg2i hg1i, heq _ _ hg2r hg1i, heq _ _ hg2i hg1r]

/-- **AH51 Capstone:** Non-vacuous Sobolev `H¹(Q_L)` Dirichlet solvability (including explicit
solvability on the cube corner trace `‖x - (L/2, L/2, L/2)‖²`), sharp `H¹₀(Q_L)` Poincaré
inequality, weak conormal DtN symmetry & trace well-definedness, and exact weak Alessandrini
identity on `H¹(Q_L)`. -/
theorem box_sobolev_h1_dtn_3D_capstone :
    (∀ {L : ℝ} (hL : 0 < L) {u : H1Box3 L}, u ∈ H10Box3 L hL →
      h1ValNormSq L u ≤ (L ^ 2 / 12) * h1GradNormSq L u) ∧
    (∀ {L c_min C_max : ℝ} (hL : 0 < L), 0 < c_min → ∀ {A : AnisoMatR 3},
      (∀ i j : Fin 3, Continuous (fun x => A x i j)) →
      IsAnisoElliptic c_min C_max A →
      ∃! u : H1Box3 L,
        u - embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by simp)) ∈
          H10Box3 L hL ∧
        ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0) ∧
    (∀ {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
      (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
      (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
      (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
      (g h : H1Box3 L),
      weakAnisoDtNPairing hL hc_min hA₁_cont hE₁ g h -
        weakAnisoDtNPairing hL hc_min hA₂_cont hE₂ g h =
        h1AnisoBilin L (fun x => A₁ x - A₂ x)
          (weakAnisoDirichletLift hL hc_min hA₂_cont hE₂ h)
          (weakAnisoDirichletLift hL hc_min hA₁_cont hE₁ g)) :=
  ⟨fun hL _ hu => h10_poincare_ineq hL hu,
   fun hL hc_min _ hA_cont hE => corner_trace_dirichlet_solvable hL hc_min hA_cont hE,
   fun hL hc_min _ _ hA₁_cont hA₂_cont hE₁ hE₂ g h =>
     weak_aniso_alessandrini_H1 hL hc_min hA₁_cont hA₂_cont hE₁ hE₂ g h⟩

end MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
