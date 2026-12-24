/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalKelvinCGOUniqueness3D
public import MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
public import MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D

/-!
# AH80 rung 7b: from equal weak DtN data to orthogonality of spherical CGO products (ℝ³)

Rung 7a (`sph_eq_of_products_orthogonal`) needs `∫_A (q₁ - q₂) u₁ u₂ = 0` for **all** weak
solutions `u₁, u₂ ∈ L²(A)` of `(-Δ + q_i) u = 0` on a spherical annulus `A` (the CGO
remainders of rung 6 are only `L²`). The AH94 Alessandrini identity
(`alessandrini_solutions_of_hasEqualWeakH1DtNDom`) gives the orthogonality only for `H¹(Ω)`
solutions. This file closes the gap without any interior regularity theory:

* **`integral_weakSol_mul_source_eq_zero`** (pairing lemma): if `w ∈ L²(Ω)` solves
  `(-Δ + q) w = f` distributionally on all of `ℝ³` (`w, f` extended by zero, `Ω` at distance
  `δ > 0` inside the open annulus) and `u ∈ L²(A)` is a weak solution of `(-Δ + q) u = 0`, then
  `∫_Ω u f = 0`. Proof: mollify `w`; `ρ ⋆ w` is a `C^∞_c` test inside the annulus with
  `-Δ(ρ ⋆ w) = ρ ⋆ (f - q w)`, and both mollifications converge in `L²`.
* **`schrodFormDom_embH1Dom_eq_integral`**: every `w ∈ H¹₀(Ω)` is such a distributional solution,
  `S_q(w, φ) = ∫_Ω w (-Δφ + q φ)` for every compactly supported `C²` function `φ` on `ℝ³`.
* **`integral_weakSol_mul_sub_mul_solution_eq_zero`** (step A): equal DtN maps make the `H¹₀`
  function `u¹_v - v` a distributional solution with source `(q₂ - q₁) v`, so
  `∫_Ω u₁ (q₂ - q₁) v = 0` for every annulus weak solution `u₁` and `H¹(Ω)` solution `v`.
* **`integral_weakSol_mul_eq_zero_of_orth`** (step B): a source `f ∈ L²(Ω)` orthogonal to all
  `H¹(Ω)` solutions of `q₂` is `(-Δ + q₂) z` for a `z ∈ H¹₀(Ω)` with zero Neumann data, so
  `∫_Ω u₂ f = 0` for every annulus weak solution `u₂`.
* **`sph_products_orthogonal_of_hasEqualWeakH1DtNDom`**: the 7a hypothesis, on the annulus, for
  `Q = 1_Ω (q₁ - q₂)`, from `HasEqualWeakH1DtNDom` on `Ω`.
* **`sph_calderon_eq_of_hasEqualWeakH1DtNDom`**: equal weak DtN data on `Ω` force `q₁ = q₂` a.e.
  on `Ω`.
* **`calderon_eq_of_hasEqualWeakH1DtNDom_of_isBounded`**: the same for every bounded measurable
  `Ω ⊆ ℝ³` and bounded real potentials (the annulus is chosen around a far pole).

Potentials are real (the AH94 forms are real); solutions may be complex. Well-posedness of the
Dirichlet problems (`SchrodWellPosedDom`) is a hypothesis, as in AH94.

Not here: data on part of `∂Ω` with an inaccessible spherical piece (Kelvin-reflected CGOs as
annulus weak solutions; rung 7c).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D

open MeasureTheory Filter Topology Real Laplacian
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D
  (sphAnnulus sphAnnulusOpen norm_integral_mul_le)
open MathlibExt.Analysis.Scattering.SphericalKelvinCGOUniqueness3D
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D (jet4 valProjCLM gradProjCLM)
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (gradVec)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
  (dirDeriv dirDeriv2 laplacian_eq_sum_dirDeriv2)
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT (dirDeriv_dirDeriv)
open MathlibExt.Analysis.Scattering.RoughContrastBoxDuality
  (mollify mollifyTest contDiff_mollify mollify_apply_eq_integral support_mollifyTest_subset)
open MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D
  (laplacian_mollify_eq_integral_laplacian_mollifyTest exists_mollify_L2_sub_le mollify_L2_le_L2)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1 — The real Laplacian -/

/-- The standard orthonormal basis of `ℝ³`. -/
abbrev bE : OrthonormalBasis (Fin 3) ℝ E3 := EuclideanSpace.basisFun (Fin 3) ℝ

lemma bE_eq_single (j : Fin 3) : bE j = EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [bE, EuclideanSpace.basisFun_apply]

/-- The Laplacian of a real function, as the sum of the iterated coordinate derivatives. -/
def lapR (f : E3 → ℝ) (x : E3) : ℝ := ∑ j : Fin 3, gradVec (fun z => gradVec f z j) x j

lemma contDiff_gradVec {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (j : Fin 3) :
    ContDiff ℝ 1 (fun z => gradVec f z j) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
    (contDiff_succ_iff_fderiv.mp hf).2.2

lemma continuous_gradVec {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) :
    Continuous (fun z => gradVec f z j) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma continuous_lapR {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (lapR f) :=
  continuous_finsetSum _ fun j _ => continuous_gradVec (contDiff_gradVec hf j) j

lemma support_gradVec_subset (f : E3 → ℝ) (j : Fin 3) :
    Function.support (fun z => gradVec f z j) ⊆ tsupport f := fun x hx => by
  by_contra h
  exact hx (gradVec_eq_zero_of_notMem_tsupport h j)

lemma hasCompactSupport_gradVec {f : E3 → ℝ} (hc : HasCompactSupport f) (j : Fin 3) :
    HasCompactSupport (fun z => gradVec f z j) :=
  hc.mono' (support_gradVec_subset f j)

lemma hasCompactSupport_lapR {f : E3 → ℝ} (hc : HasCompactSupport f) :
    HasCompactSupport (lapR f) := by
  refine hc.mono' fun x hx => ?_
  by_contra h
  apply hx
  refine Finset.sum_eq_zero fun j _ => ?_
  refine gradVec_eq_zero_of_notMem_tsupport (fun hx' => h ?_) j
  exact (closure_minimal (support_gradVec_subset f j) (isClosed_tsupport f)) hx'

lemma dirDeriv_ofReal {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) (x : E3) :
    dirDeriv bE j (fun z => (f z : ℂ)) x = ((gradVec f x j : ℝ) : ℂ) := by
  unfold dirDeriv gradVec
  have hd := (hf.differentiable one_ne_zero x).hasFDerivAt
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hd
  change fderiv ℝ (Complex.ofRealCLM ∘ f) x (bE j) = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, hd.fderiv, bE_eq_single]; rfl

/-- The complex Laplacian of a real `C²` function is its real Laplacian. -/
lemma laplacian_ofReal {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (x : E3) :
    laplacian (fun z => (f z : ℂ)) x = ((lapR f x : ℝ) : ℂ) := by
  rw [laplacian_eq_sum_dirDeriv2 bE, lapR, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfc : ContDiff ℝ 2 (fun z => (f z : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  rw [← dirDeriv_dirDeriv bE j hfc x]
  have hfun : dirDeriv bE j (fun z => (f z : ℂ)) = fun z => ((gradVec f z j : ℝ) : ℂ) :=
    funext fun z => dirDeriv_ofReal (hf.of_le (by norm_num)) j z
  rw [hfun]
  exact dirDeriv_ofReal (contDiff_gradVec hf j) j x

/-! ## Section 2 — Small `L²` helpers -/

lemma memLp_mul_of_bound {μ : Measure E3} {q w : E3 → ℝ} {M : ℝ} {S : Set E3}
    (hS : MeasurableSet S) (hqm : AEStronglyMeasurable q (μ.restrict S))
    (hqM : ∀ x ∈ S, |q x| ≤ M) (hw : MemLp w 2 (μ.restrict S)) :
    MemLp (fun x => q x * w x) 2 (μ.restrict S) := by
  refine hw.of_le_mul (c := M) (hqm.mul hw.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hqM x hx) (abs_nonneg _)

lemma memLp_mul_of_bound_c {μ : Measure E3} {q : E3 → ℝ} {w : E3 → ℂ} {M : ℝ} {S : Set E3}
    (hS : MeasurableSet S) (hqm : AEStronglyMeasurable q (μ.restrict S))
    (hqM : ∀ x ∈ S, |q x| ≤ M) (hw : MemLp w 2 (μ.restrict S)) :
    MemLp (fun x => (q x : ℂ) * w x) 2 (μ.restrict S) := by
  refine hw.of_le_mul (c := M)
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hqm).mul hw.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hqM x hx) (norm_nonneg _)

lemma memLp_ofReal {μ : Measure E3} {f : E3 → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun x => (f x : ℂ)) 2 μ :=
  Complex.ofRealCLM.comp_memLp' hf

lemma memLp_h1ValDom (Ω : Set E3) (z : H1Dom Ω) :
    MemLp (fun x => (z.1 x : EuclideanSpace ℝ (Fin 4)) 0) 2 (μDom Ω) :=
  (Lp.memLp (h1ValLpDom Ω z)).ae_eq (h1ValLpDom_coeFn Ω z)

/-- `⟪f, z₀⟫_{L²(Ω)} = ∫_Ω f z₀`. -/
lemma inner_toLp_h1ValLpDom {Ω : Set E3} {f : E3 → ℝ} (hf : MemLp f 2 (μDom Ω))
    (z : H1Dom Ω) :
    ⟪hf.toLp f, h1ValLpDom Ω z⟫ = ∫ x in Ω, f x * (z.1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, h1ValLpDom_coeFn Ω z] with x h1 h2
  rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply]
  simp [mul_comm]

/-- The value of the embedding of a `C¹` function is the function. -/
lemma embH1Dom_val_ae {Ω : Set E3} {u : E3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hm : MemLp (jet4 u) 2 (μDom Ω)) :
    ∀ᵐ x ∂(μDom Ω), ((embH1Dom u hu hm).1 x : EuclideanSpace ℝ (Fin 4)) 0 = u x := by
  filter_upwards [hm.coeFn_toLp] with x hx
  change (hm.toLp (jet4 u) x) 0 = _
  rw [hx]; simp [jet4]

/-- The difference of two Schrödinger forms is the potential difference. -/
lemma schrodFormDom_sub {Ω : Set E3} {q₁ q₂ : E3 → ℝ} {q₁L q₂L : Lp ℝ ∞ (μDom Ω)}
    (hq₁L : q₁L =ᵐ[μDom Ω] q₁) (hq₂L : q₂L =ᵐ[μDom Ω] q₂) {M : ℝ} (hΩ : MeasurableSet Ω)
    (hq₁m : AEStronglyMeasurable q₁ (μDom Ω)) (hq₂m : AEStronglyMeasurable q₂ (μDom Ω))
    (hq₁M : ∀ x ∈ Ω, |q₁ x| ≤ M) (hq₂M : ∀ x ∈ Ω, |q₂ x| ≤ M) (v g : H1Dom Ω) :
    schrodFormDom Ω q₂L v g - schrodFormDom Ω q₁L v g =
      ∫ x in Ω, ((q₂ x - q₁ x) * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
        (g.1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
  rw [schrodFormDom_apply, schrodFormDom_apply, add_sub_add_left_eq_sub]
  have hv := memLp_h1ValDom Ω v
  have hg := memLp_h1ValDom Ω g
  have i₁ : Integrable (fun x => (q₂ x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
      (g.1 x : EuclideanSpace ℝ (Fin 4)) 0) (μDom Ω) :=
    (memLp_mul_of_bound hΩ hq₂m hq₂M hv).integrable_mul hg
  have i₂ : Integrable (fun x => (q₁ x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
      (g.1 x : EuclideanSpace ℝ (Fin 4)) 0) (μDom Ω) :=
    (memLp_mul_of_bound hΩ hq₁m hq₁M hv).integrable_mul hg
  have e₁ : ∫ x, (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (q₂L x *
      (g.1 x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μDom Ω) =
      ∫ x, (q₂ x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
        (g.1 x : EuclideanSpace ℝ (Fin 4)) 0 ∂(μDom Ω) := by
    refine integral_congr_ae ?_
    filter_upwards [hq₂L] with x hx
    rw [hx]; ring
  have e₂ : ∫ x, (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (q₁L x *
      (g.1 x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μDom Ω) =
      ∫ x, (q₁ x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
        (g.1 x : EuclideanSpace ℝ (Fin 4)) 0 ∂(μDom Ω) := by
    refine integral_congr_ae ?_
    filter_upwards [hq₁L] with x hx
    rw [hx]; ring
  rw [e₁, e₂, ← integral_sub i₁ i₂]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

/-! ## Section 3 — `H¹₀(Ω)` functions are distributional solutions on `ℝ³` -/

/-- For `w ∈ H¹₀(Ω)` and every compactly supported `C²` function `φ` on `ℝ³` (not only tests
inside `Ω`): `S_q(w, φ) = ∫_Ω w (-Δφ + q φ)`. -/
theorem schrodFormDom_embH1Dom_eq_integral {Ω : Set E3} (hΩ : MeasurableSet Ω) {q : E3 → ℝ}
    {M : ℝ} (hqm : AEStronglyMeasurable q (μDom Ω)) (hqM : ∀ x ∈ Ω, |q x| ≤ M)
    {qL : Lp ℝ ∞ (μDom Ω)} (hqL : qL =ᵐ[μDom Ω] q) {w : H1Dom Ω} (hw : w ∈ H10Dom hΩ)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    schrodFormDom Ω qL w (embH1Dom φ (hφ.of_le (by norm_num))
      (memLp_jet4_of_hasCompactSupport Ω (hφ.of_le (by norm_num)) hφc)) =
      ∫ x in Ω, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (-lapR φ x + q x * φ x) := by
  set φh := embH1Dom φ (hφ.of_le (by norm_num))
    (memLp_jet4_of_hasCompactSupport Ω (hφ.of_le (by norm_num)) hφc)
  have hlap2 : MemLp (lapR φ) 2 (μDom Ω) :=
    (continuous_lapR hφ).memLp_of_hasCompactSupport (hasCompactSupport_lapR hφc)
  have hφ2 : MemLp φ 2 (μDom Ω) := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hψ : MemLp (fun x => -lapR φ x + q x * φ x) 2 (μDom Ω) :=
    hlap2.neg.add (memLp_mul_of_bound hΩ hqm hqM hφ2)
  -- the closed property
  have hP : ∀ z ∈ H10Dom hΩ, schrodFormDom Ω qL z φh = ⟪hψ.toLp _, h1ValLpDom Ω z⟫ := by
    refine H10Dom_closed_prop hΩ ?_ ?_
    · exact isClosed_eq ((schrodFormDom Ω qL).continuous.clm_apply continuous_const)
        (continuous_const.inner (h1ValLpDom Ω).continuous)
    · intro e he hT
      set eh := embH1Dom e (he.of_le (by norm_num))
        (memLp_jet4_of_hasCompactSupport Ω (he.of_le (by norm_num)) hT.1)
      rw [inner_toLp_h1ValLpDom, schrodFormDom_apply]
      have hme := memLp_jet4_of_hasCompactSupport Ω (he.of_le (by norm_num)) hT.1
      have hmφ := memLp_jet4_of_hasCompactSupport Ω (hφ.of_le (by norm_num)) hφc
      -- gradient part
      have hgrad : ⟪h1GradLpDom Ω eh, h1GradLpDom Ω φh⟫ =
          ∫ x in Ω, ∑ i : Fin 3, gradVec e x i * gradVec φ x i := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [gradProjCLM.coeFn_compLp eh.1, gradProjCLM.coeFn_compLp φh.1,
          hme.coeFn_toLp, hmφ.coeFn_toLp] with x h1 h2 h3 h4
        change inner ℝ ((gradProjCLM.compLp eh.1) x) ((gradProjCLM.compLp φh.1) x) = _
        rw [h1, h2]
        change inner ℝ (gradProjCLM (hme.toLp (jet4 e) x)) (gradProjCLM (hmφ.toLp (jet4 φ) x)) = _
        rw [h3, h4, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [gradProjCLM, jet4, mul_comm]
      -- integration by parts against the test `e ⊂ Ω`
      have hibp : ∫ x in Ω, ∑ i : Fin 3, gradVec e x i * gradVec φ x i =
          -∫ x in Ω, e x * lapR φ x := by
        have hint : ∀ i : Fin 3, Integrable (fun x => gradVec φ x i * gradVec e x i +
            gradVec (fun z => gradVec φ z i) x i * e x) (μDom Ω) := fun i => by
          refine Continuous.integrable_of_hasCompactSupport ?_ ?_
          · exact ((continuous_gradVec (hφ.of_le (by norm_num)) i).mul
              (continuous_gradVec (he.of_le (by norm_num)) i)).add
              ((continuous_gradVec (contDiff_gradVec hφ i) i).mul he.continuous)
          · exact (hasCompactSupport_gradVec hT.1 i).mul_left.add hT.1.mul_left
        have hsum : ∫ x in Ω, ∑ i : Fin 3, (gradVec φ x i * gradVec e x i +
            gradVec (fun z => gradVec φ z i) x i * e x) = 0 := by
          rw [integral_finsetSum _ fun i _ => hint i]
          exact Finset.sum_eq_zero fun i _ =>
            integral_ibp_dom_eq_zero (contDiff_gradVec hφ i) (he.of_le (by norm_num)) hT i
        have hA : Integrable (fun x => ∑ i : Fin 3, gradVec e x i * gradVec φ x i) (μDom Ω) :=
          integrable_finsetSum _ fun i _ =>
            Continuous.integrable_of_hasCompactSupport
              ((continuous_gradVec (he.of_le (by norm_num)) i).mul
                (continuous_gradVec (hφ.of_le (by norm_num)) i))
              (hasCompactSupport_gradVec hT.1 i).mul_right
        have hB : Integrable (fun x => e x * lapR φ x) (μDom Ω) :=
          Continuous.integrable_of_hasCompactSupport (he.continuous.mul (continuous_lapR hφ))
            hT.1.mul_right
        have hsplit : (fun x => ∑ i : Fin 3, (gradVec φ x i * gradVec e x i +
            gradVec (fun z => gradVec φ z i) x i * e x)) =
            fun x => (∑ i : Fin 3, gradVec e x i * gradVec φ x i) + e x * lapR φ x := by
          funext x
          rw [Finset.sum_add_distrib, lapR, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
          · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hsplit, integral_add hA hB] at hsum
        linarith
      -- value part
      have hval : ∫ x, (eh.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
          (qL x * (φh.1 x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μDom Ω) =
          ∫ x in Ω, e x * (q x * φ x) := by
        refine integral_congr_ae ?_
        filter_upwards [embH1Dom_val_ae (he.of_le (by norm_num)) hme,
          embH1Dom_val_ae (hφ.of_le (by norm_num)) hmφ, hqL] with x h1 h2 h3
        rw [h1, h2, h3]
      have hR : ∫ x in Ω, (fun x => -lapR φ x + q x * φ x) x *
          (eh.1 x : EuclideanSpace ℝ (Fin 4)) 0 =
          -(∫ x in Ω, e x * lapR φ x) + ∫ x in Ω, e x * (q x * φ x) := by
        have hC : Integrable (fun x => e x * (q x * φ x)) (μDom Ω) :=
          (he.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μDom Ω) hT.1).integrable_mul
            (memLp_mul_of_bound hΩ hqm hqM hφ2)
        have hB : Integrable (fun x => e x * lapR φ x) (μDom Ω) :=
          Continuous.integrable_of_hasCompactSupport (he.continuous.mul (continuous_lapR hφ))
            hT.1.mul_right
        have h3 := integral_add (μ := (volume.restrict Ω : Measure E3)) hB.neg hC
        simp only [Pi.neg_apply, integral_neg] at h3
        rw [← h3]
        refine integral_congr_ae ?_
        filter_upwards [embH1Dom_val_ae (he.of_le (by norm_num)) hme] with x h1
        rw [h1]; ring
      rw [hgrad, hibp, hval, hR]
  rw [hP w hw, inner_toLp_h1ValLpDom]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; ring

/-! ## Section 4 — The mollifier pairing lemma -/

lemma le_zero_of_forall_le_mul {a C : ℝ} (hC : 0 ≤ C) (h : ∀ η > 0, a ≤ C * η) : a ≤ 0 := by
  by_contra ha
  push Not at ha
  have h1 := h (a / (2 * (C + 1))) (by positivity)
  have h2 : C * (a / (2 * (C + 1))) < a := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

lemma memLp_mollify (φb : ContDiffBump (0 : E3)) {g : E3 → ℂ} (hg : MemLp g 2 volume) :
    MemLp (mollify φb g) 2 volume :=
  (memLp_two_iff_integrable_sq_norm
    ((contDiff_mollify φb (hg.locallyIntegrable (by norm_num)) (n := 0)).continuous
      |>.aestronglyMeasurable)).2 (mollify_L2_le_L2 φb hg).1

lemma mollify_indicator_eq_zero {Ω : Set E3} (φb : ContDiffBump (0 : E3)) (g : E3 → ℂ)
    {x : E3} (hx : x ∉ Metric.cthickening φb.rOut Ω) : mollify φb (Ω.indicator g) x = 0 := by
  rw [mollify_apply_eq_integral]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Metric.closedBall x φb.rOut
  · have hyΩ : y ∉ Ω := fun h => hx (Metric.mem_cthickening_of_dist_le x y _ Ω h
      (by rw [dist_comm]; exact Metric.mem_closedBall.1 hy))
    simp [Set.indicator_of_notMem hyΩ]
  · have : mollifyTest φb x y = 0 := by
      by_contra h; exact hy (support_mollifyTest_subset φb x h)
    simp [this]

/-- **Pairing lemma.** Let `Ω` lie at distance `δ > 0` inside the open annulus, `q` real and
bounded on the closed annulus, `u` a weak solution of `(-Δ + q) u = 0` on the annulus, and
`w, f ∈ L²(Ω)` with `∫_Ω w (-Δφ + qφ) = ∫_Ω f φ` for every compactly supported `C²` function `φ`
on `ℝ³` (i.e. `(-Δ + q)(1_Ω w) = 1_Ω f` in `𝒟'(ℝ³)`). Then `∫_Ω u f = 0`. -/
theorem integral_weakSol_mul_source_eq_zero {p : E3} {r₁ r₂ M δ : ℝ} (hδ : 0 < δ)
    {Ω : Set E3} (hΩ : MeasurableSet Ω)
    (hΩA : Metric.cthickening δ Ω ⊆ sphAnnulusOpen p r₁ r₂)
    {q : E3 → ℝ} (hqm : AEStronglyMeasurable q volume)
    (hqM : ∀ x ∈ sphAnnulus p r₁ r₂, |q x| ≤ M)
    {u : E3 → ℂ} (hu : IsSphWeakSol p r₁ r₂ (fun x => (q x : ℂ)) u)
    {w f : E3 → ℝ} (hw : MemLp w 2 (μDom Ω)) (hf : MemLp f 2 (μDom Ω))
    (hdist : ∀ φ : E3 → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x in Ω, w x * (-lapR φ x + q x * φ x) = ∫ x in Ω, f x * φ x) :
    ∫ x in Ω, u x * (f x : ℂ) = 0 := by
  set A := sphAnnulus p r₁ r₂ with hA_def
  have hAm : MeasurableSet A :=
    (MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.isClosed_sphAnnulus p r₁ r₂).measurableSet
  have hOA : sphAnnulusOpen p r₁ r₂ ⊆ A := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hΩA' : Ω ⊆ A := (Metric.self_subset_cthickening Ω).trans (hΩA.trans hOA)
  have hqMΩ : ∀ x ∈ Ω, |q x| ≤ M := fun x hx => hqM x (hΩA' hx)
  have hb : Bornology.IsBounded (Metric.cthickening δ Ω) :=
    (Metric.isBounded_closedBall (x := p) (r := r₂)).subset fun x hx =>
      Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact (hΩA hx).2.le)
  set W : E3 → ℂ := Ω.indicator (fun x => (w x : ℂ)) with hW_def
  set G : E3 → ℂ := Ω.indicator (fun x => ((f x - q x * w x : ℝ) : ℂ)) with hG_def
  have hqmΩ : AEStronglyMeasurable q (μDom Ω) := hqm.restrict
  have hW : MemLp W 2 volume :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 (memLp_ofReal hw)
  have hG : MemLp G 2 volume := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2
    (memLp_ofReal (hf.sub (memLp_mul_of_bound hΩ hqmΩ hqMΩ hw)))
  have hWloc : LocallyIntegrable W volume := hW.locallyIntegrable (by norm_num)
  -- `Δ(ρ ⋆ W) = -(ρ ⋆ G)` everywhere
  have hlap : ∀ (φb : ContDiffBump (0 : E3)) (x : E3),
      laplacian (mollify φb W) x = -mollify φb G x := by
    intro φb x
    set ρ : E3 → ℝ := fun y => φb.normed volume (x - y) with hρ_def
    have hρ : ContDiff ℝ 2 ρ :=
      (φb.contDiff_normed (μ := volume)).comp (contDiff_const.sub contDiff_id)
    have hρc : HasCompactSupport ρ :=
      (φb.hasCompactSupport_normed (μ := volume)).comp_homeomorph (Homeomorph.subLeft x)
    have hρ2 : MemLp ρ 2 (μDom Ω) := hρ.continuous.memLp_of_hasCompactSupport hρc
    have hl2 : MemLp (lapR ρ) 2 (μDom Ω) :=
      (continuous_lapR hρ).memLp_of_hasCompactSupport (hasCompactSupport_lapR hρc)
    have hd := hdist ρ hρ hρc
    have hmt : mollifyTest φb x = fun y => ((ρ y : ℝ) : ℂ) := rfl
    rw [laplacian_mollify_eq_integral_laplacian_mollifyTest φb hWloc x,
      mollify_apply_eq_integral, hmt]
    simp_rw [laplacian_ofReal hρ]
    have e1 : ∫ y, W y * ((lapR ρ y : ℝ) : ℂ) = ((∫ y in Ω, w y * lapR ρ y : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, ← integral_indicator hΩ]
      congr 1; funext y
      by_cases hy : y ∈ Ω <;> simp [hW_def, hy]
    have e2 : ∫ y, G y * ((ρ y : ℝ) : ℂ) =
        ((∫ y in Ω, (f y - q y * w y) * ρ y : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal, ← integral_indicator hΩ]
      congr 1; funext y
      by_cases hy : y ∈ Ω <;> simp [hG_def, hy]
    rw [e1, e2, ← Complex.ofReal_neg]
    congr 1
    have i1 : Integrable (fun y => w y * lapR ρ y) (μDom Ω) := hw.integrable_mul hl2
    have i2 : Integrable (fun y => (f y - q y * w y) * ρ y) (μDom Ω) :=
      (hf.sub (memLp_mul_of_bound hΩ hqmΩ hqMΩ hw)).integrable_mul hρ2
    have i3 : Integrable (fun y => w y * (-lapR ρ y + q y * ρ y)) (μDom Ω) :=
      hw.integrable_mul (hl2.neg.add (memLp_mul_of_bound hΩ hqmΩ hqMΩ hρ2))
    have i4 : Integrable (fun y => f y * ρ y) (μDom Ω) := hf.integrable_mul hρ2
    have hsum : (∫ y in Ω, w y * lapR ρ y) + ∫ y in Ω, (f y - q y * w y) * ρ y = 0 := by
      have hadd := integral_add (μ := (volume.restrict Ω : Measure E3)) i1 i2
      have hsub := integral_sub (μ := (volume.restrict Ω : Measure E3)) i3 i4
      have hneg : (∫ y in Ω, (w y * lapR ρ y + (f y - q y * w y) * ρ y)) =
          -(∫ y in Ω, (w y * (-lapR ρ y + q y * ρ y) - f y * ρ y)) := by
        rw [← integral_neg]; congr 1; funext y; ring
      linarith [hd]
    linarith
  -- the mollification is a test function in the annulus
  have htest : ∀ φb : ContDiffBump (0 : E3), φb.rOut ≤ δ →
      ∫ x in A, u x * (mollify φb G x + (q x : ℂ) * mollify φb W x) = 0 := by
    intro φb hr
    have hχ : ContDiff ℝ 2 (mollify φb W) := contDiff_mollify φb hWloc
    have hsupp : Function.support (mollify φb W) ⊆ Metric.cthickening δ Ω := fun x hx => by
      by_contra h
      exact hx (mollify_indicator_eq_zero φb _ fun h' => h (Metric.cthickening_mono hr Ω h'))
    have hts : tsupport (mollify φb W) ⊆ Metric.cthickening δ Ω :=
      closure_minimal hsupp Metric.isClosed_cthickening
    have hcs : HasCompactSupport (mollify φb W) :=
      HasCompactSupport.of_support_subset_isCompact
        (Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hb) hsupp
    have h0 := hu.2 (mollify φb W) hχ hcs (hts.trans hΩA)
    rw [← h0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hlap φb x, neg_neg]
  -- the target as an integral over the annulus
  have hT : ∫ x in Ω, u x * (f x : ℂ) = ∫ x in A, u x * (G x + (q x : ℂ) * W x) := by
    have hpt : ∀ x, u x * (G x + (q x : ℂ) * W x) =
        Ω.indicator (fun x => u x * (f x : ℂ)) x := by
      intro x
      by_cases hx : x ∈ Ω
      · simp only [hG_def, hW_def, Set.indicator_of_mem hx]
        push_cast; ring
      · simp [hG_def, hW_def, hx]
    simp_rw [hpt]
    rw [setIntegral_indicator hΩ, Set.inter_eq_right.2 hΩA']
  set T := ∫ x in Ω, u x * (f x : ℂ)
  set μA := volume.restrict A
  have hu2 : MemLp u 2 μA := hu.1
  set U := Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μA)
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hqmA : AEStronglyMeasurable q μA := hqm.restrict
  have key : ∀ η > 0, ‖T‖ ^ 2 ≤ (U ^ 2 * (2 + 2 * M ^ 2)) * η := by
    intro η hη
    obtain ⟨d₁, hd₁, hG₁⟩ := exists_mollify_L2_sub_le hG hη
    obtain ⟨d₂, hd₂, hW₁⟩ := exists_mollify_L2_sub_le hW hη
    set r := min δ (min d₁ d₂)
    have hr : 0 < r := lt_min hδ (lt_min hd₁ hd₂)
    set φb : ContDiffBump (0 : E3) := ⟨r / 2, r, by positivity, by linarith⟩
    have hrO : φb.rOut = r := rfl
    have hmG := memLp_mollify φb hG
    have hmW := memLp_mollify φb hW
    set D : E3 → ℂ := fun x => (G x - mollify φb G x) + (q x : ℂ) * (W x - mollify φb W x)
    have hD : MemLp D 2 μA :=
      (hG.sub hmG).restrict A |>.add (memLp_mul_of_bound_c hAm hqmA hqM ((hW.sub hmW).restrict A))
    have hS1 : MemLp (fun x => G x + (q x : ℂ) * W x) 2 μA :=
      hG.restrict A |>.add (memLp_mul_of_bound_c hAm hqmA hqM (hW.restrict A))
    have hS2 : MemLp (fun x => mollify φb G x + (q x : ℂ) * mollify φb W x) 2 μA :=
      hmG.restrict A |>.add (memLp_mul_of_bound_c hAm hqmA hqM (hmW.restrict A))
    have hTD : T = ∫ x, u x * D x ∂μA := by
      have h0 := htest φb (by rw [hrO]; exact min_le_left _ _)
      have hs := integral_sub (μ := μA) (f := fun x => u x * (G x + (q x : ℂ) * W x))
        (g := fun x => u x * (mollify φb G x + (q x : ℂ) * mollify φb W x))
        (hu2.integrable_mul hS1) (hu2.integrable_mul hS2)
      rw [hT, ← sub_zero (∫ x in A, u x * (G x + (q x : ℂ) * W x)), ← h0, ← hs]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [D]; ring
    have hcs := norm_integral_mul_le hu2 hD
    rw [← hTD] at hcs
    -- `L²(A)` size of `D`
    have hgG := (memLp_two_iff_integrable_sq_norm (hmG.sub hG).aestronglyMeasurable).1 (hmG.sub hG)
    have hgW := (memLp_two_iff_integrable_sq_norm (hmW.sub hW).aestronglyMeasurable).1 (hmW.sub hW)
    have hDb : ∫ x, ‖D x‖ ^ 2 ∂μA ≤ (2 + 2 * M ^ 2) * η := by
      have hpt : ∀ᵐ x ∂μA, ‖D x‖ ^ 2 ≤ 2 * ‖(mollify φb G - G) x‖ ^ 2 +
          2 * M ^ 2 * ‖(mollify φb W - W) x‖ ^ 2 := by
        filter_upwards [ae_restrict_mem hAm] with x hx
        have h1 : ‖D x‖ ≤ ‖(mollify φb G - G) x‖ + M * ‖(mollify φb W - W) x‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [Pi.sub_apply, norm_sub_rev]
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Pi.sub_apply, norm_sub_rev]
            exact mul_le_mul_of_nonneg_right (hqM x hx) (norm_nonneg _)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖(mollify φb G - G) x‖ - M * ‖(mollify φb W - W) x‖),
          norm_nonneg (D x)]
      have hint : Integrable (fun x => 2 * ‖(mollify φb G - G) x‖ ^ 2 +
          2 * M ^ 2 * ‖(mollify φb W - W) x‖ ^ 2) μA :=
        ((hgG.const_mul 2).add (hgW.const_mul (2 * M ^ 2))).restrict
      have hDi := (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).1 hD
      refine (integral_mono_ae hDi hint hpt).trans ?_
      rw [integral_add (hgG.const_mul 2).restrict (hgW.const_mul (2 * M ^ 2)).restrict,
        integral_const_mul, integral_const_mul]
      have hG₂ : ∫ x, ‖(mollify φb G - G) x‖ ^ 2 ∂μA ≤ η :=
        (setIntegral_le_integral hgG (Eventually.of_forall fun x => by positivity)).trans
          (hG₁ φb (by rw [hrO]; exact (min_le_right _ _).trans (min_le_left _ _)))
      have hW₂ : ∫ x, ‖(mollify φb W - W) x‖ ^ 2 ∂μA ≤ η :=
        (setIntegral_le_integral hgW (Eventually.of_forall fun x => by positivity)).trans
          (hW₁ φb (by rw [hrO]; exact (min_le_right _ _).trans (min_le_right _ _)))
      have hM2 : 0 ≤ 2 * M ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hW₂ hM2]
    have hsq : Real.sqrt (∫ x, ‖D x‖ ^ 2 ∂μA) ^ 2 ≤ (2 + 2 * M ^ 2) * η := by
      rw [Real.sq_sqrt (integral_nonneg fun x => by positivity)]; exact hDb
    have hTn := norm_nonneg T
    calc ‖T‖ ^ 2 ≤ (U * Real.sqrt (∫ x, ‖D x‖ ^ 2 ∂μA)) ^ 2 :=
          pow_le_pow_left₀ hTn hcs 2
      _ = U ^ 2 * Real.sqrt (∫ x, ‖D x‖ ^ 2 ∂μA) ^ 2 := by ring
      _ ≤ U ^ 2 * ((2 + 2 * M ^ 2) * η) := mul_le_mul_of_nonneg_left hsq (sq_nonneg U)
      _ = _ := by ring
  have h0 := le_zero_of_forall_le_mul (by positivity) key
  have : ‖T‖ = 0 := by nlinarith [norm_nonneg T]
  exact norm_eq_zero.1 this

/-! ## Section 5 — From equal DtN maps to orthogonality -/

section DtN

variable {Ω : Set E3} {hΩ : MeasurableSet Ω} {q₁L q₂L : Lp ℝ ∞ (μDom Ω)}

/-- With equal DtN maps, `u¹_v - v ∈ H¹₀(Ω)` (the `q₁`-lift of a `q₂`-solution `v`, minus `v`)
satisfies `S₁(u¹_v - v, g) = S₂(v, g) - S₁(v, g)` for every `g ∈ H¹(Ω)`. -/
theorem schrodFormDom_lift_sub_of_hasEqualWeakH1DtNDom (hB₁ : SchrodWellPosedDom hΩ q₁L)
    (hB₂ : SchrodWellPosedDom hΩ q₂L) (hEq : HasEqualWeakH1DtNDom hB₁ hB₂) {v : H1Dom Ω}
    (hv : ∀ e ∈ H10Dom hΩ, schrodFormDom Ω q₂L v e = 0) (g : H1Dom Ω) :
    schrodFormDom Ω q₁L (weakDirichletLiftDom hB₁ v - v) g =
      schrodFormDom Ω q₂L v g - schrodFormDom Ω q₁L v g := by
  rw [map_sub, sub_apply]
  congr 1
  rw [← weakDtNPairingDom_eq_left hB₁, hEq v g, weakDtNPairingDom_eq_left hB₂,
    weakDirichletLiftDom_eq_self hB₂ hv]

/-- **Step A.** Equal DtN maps on `Ω`: for every weak solution `u₁` of `(-Δ + q₁) u = 0` on the
annulus and every `H¹(Ω)` solution `v` of `q₂`, `∫_Ω u₁ (q₂ - q₁) v = 0`. -/
theorem integral_weakSol_mul_sub_mul_solution_eq_zero {p : E3} {r₁ r₂ M δ : ℝ}
    (hδ : 0 < δ) (hΩA : Metric.cthickening δ Ω ⊆ sphAnnulusOpen p r₁ r₂)
    {q₁ q₂ : E3 → ℝ} (hq₁m : AEStronglyMeasurable q₁ volume)
    (hq₂m : AEStronglyMeasurable q₂ volume)
    (hq₁M : ∀ x ∈ sphAnnulus p r₁ r₂, |q₁ x| ≤ M) (hq₂M : ∀ x ∈ sphAnnulus p r₁ r₂, |q₂ x| ≤ M)
    (hq₁L : q₁L =ᵐ[μDom Ω] q₁) (hq₂L : q₂L =ᵐ[μDom Ω] q₂)
    (hB₁ : SchrodWellPosedDom hΩ q₁L) (hB₂ : SchrodWellPosedDom hΩ q₂L)
    (hEq : HasEqualWeakH1DtNDom hB₁ hB₂)
    {u₁ : E3 → ℂ} (hu₁ : IsSphWeakSol p r₁ r₂ (fun x => (q₁ x : ℂ)) u₁)
    {v : H1Dom Ω} (hv : ∀ e ∈ H10Dom hΩ, schrodFormDom Ω q₂L v e = 0) :
    ∫ x in Ω, u₁ x * (((q₂ x - q₁ x) * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) = 0 := by
  have hΩA' : Ω ⊆ sphAnnulus p r₁ r₂ := (Metric.self_subset_cthickening Ω).trans
    (hΩA.trans fun x hx => ⟨hx.1.le, hx.2.le⟩)
  have hq₁Ω : ∀ x ∈ Ω, |q₁ x| ≤ M := fun x hx => hq₁M x (hΩA' hx)
  have hq₂Ω : ∀ x ∈ Ω, |q₂ x| ≤ M := fun x hx => hq₂M x (hΩA' hx)
  set z := weakDirichletLiftDom hB₁ v - v
  have hz : z ∈ H10Dom hΩ := weakDirichletLiftDom_sub_mem hB₁ v
  have hdiff : AEStronglyMeasurable (fun x => q₂ x - q₁ x) (μDom Ω) :=
    hq₂m.restrict.sub hq₁m.restrict
  have hdM : ∀ x ∈ Ω, |q₂ x - q₁ x| ≤ 2 * M := fun x hx =>
    (abs_sub _ _).trans (by linarith [hq₁Ω x hx, hq₂Ω x hx])
  refine integral_weakSol_mul_source_eq_zero hδ hΩ hΩA hq₁m hq₁M hu₁
    (memLp_h1ValDom Ω z) (memLp_mul_of_bound hΩ hdiff hdM (memLp_h1ValDom Ω v)) ?_
  intro φ hφ hφc
  have hm := memLp_jet4_of_hasCompactSupport Ω (hφ.of_le (by norm_num)) hφc
  rw [← schrodFormDom_embH1Dom_eq_integral hΩ hq₁m.restrict hq₁Ω hq₁L hz hφ hφc,
    schrodFormDom_lift_sub_of_hasEqualWeakH1DtNDom hB₁ hB₂ hEq hv,
    schrodFormDom_sub hq₁L hq₂L hΩ hq₁m.restrict hq₂m.restrict hq₁Ω hq₂Ω]
  refine integral_congr_ae ?_
  filter_upwards [embH1Dom_val_ae (hφ.of_le (by norm_num)) hm] with x hx
  rw [hx]

/-- **Step B.** If `f ∈ L²(Ω)` is orthogonal to every `H¹(Ω)` solution of `q₂`, then
`∫_Ω u₂ f = 0` for every weak solution `u₂` of `(-Δ + q₂) u = 0` on the annulus. -/
theorem integral_weakSol_mul_eq_zero_of_orth {p : E3} {r₁ r₂ M δ : ℝ}
    (hδ : 0 < δ) (hΩA : Metric.cthickening δ Ω ⊆ sphAnnulusOpen p r₁ r₂)
    {q₂ : E3 → ℝ} (hq₂m : AEStronglyMeasurable q₂ volume)
    (hq₂M : ∀ x ∈ sphAnnulus p r₁ r₂, |q₂ x| ≤ M) (hq₂L : q₂L =ᵐ[μDom Ω] q₂)
    (hB₂ : SchrodWellPosedDom hΩ q₂L)
    {f : E3 → ℝ} (hf : MemLp f 2 (μDom Ω))
    (horth : ∀ v : H1Dom Ω, (∀ e ∈ H10Dom hΩ, schrodFormDom Ω q₂L v e = 0) →
      ∫ x in Ω, f x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0)
    {u₂ : E3 → ℂ} (hu₂ : IsSphWeakSol p r₁ r₂ (fun x => (q₂ x : ℂ)) u₂) :
    ∫ x in Ω, u₂ x * (f x : ℂ) = 0 := by
  have hΩA' : Ω ⊆ sphAnnulus p r₁ r₂ := (Metric.self_subset_cthickening Ω).trans
    (hΩA.trans fun x hx => ⟨hx.1.le, hx.2.le⟩)
  have hq₂Ω : ∀ x ∈ Ω, |q₂ x| ≤ M := fun x hx => hq₂M x (hΩA' hx)
  set ℓ : StrongDual ℝ (H10Dom hΩ) :=
    (innerSL ℝ (hf.toLp f)).comp ((h1ValLpDom Ω).comp (H10Dom hΩ).subtypeL)
  have hℓ : ∀ e : H10Dom hΩ, ℓ e = ⟪hf.toLp f, h1ValLpDom Ω e.1⟫ := fun _ => rfl
  obtain ⟨z, hz, -⟩ := hB₂.2 ℓ
  -- `z` is a distributional solution with source `f`
  refine integral_weakSol_mul_source_eq_zero hδ hΩ hΩA hq₂m hq₂M hu₂
    (memLp_h1ValDom Ω z.1) hf ?_
  intro φ hφ hφc
  have hm := memLp_jet4_of_hasCompactSupport Ω (hφ.of_le (by norm_num)) hφc
  set φh := embH1Dom φ (hφ.of_le (by norm_num)) hm
  set h := weakDirichletLiftDom hB₂ φh
  have hmem : φh - h ∈ H10Dom hΩ := by
    have := (H10Dom hΩ).neg_mem (weakDirichletLiftDom_sub_mem hB₂ φh)
    simpa [h] using this
  have hzh : schrodFormDom Ω q₂L z.1 h = 0 := by
    rw [hB₂.1]; exact weakDirichletLiftDom_harmonic hB₂ φh z.1 z.2
  have hfh : ⟪hf.toLp f, h1ValLpDom Ω h⟫ = 0 := by
    rw [inner_toLp_h1ValLpDom]; exact horth h (weakDirichletLiftDom_harmonic hB₂ φh)
  have hS : schrodFormDom Ω q₂L z.1 φh = ⟪hf.toLp f, h1ValLpDom Ω φh⟫ := by
    have h1 := hz ⟨φh - h, hmem⟩
    rw [hℓ] at h1
    change schrodFormDom Ω q₂L z.1 (φh - h) = ⟪hf.toLp f, h1ValLpDom Ω (φh - h)⟫ at h1
    rw [map_sub, map_sub, inner_sub_right, hzh, hfh, sub_zero, sub_zero] at h1
    exact h1
  rw [← schrodFormDom_embH1Dom_eq_integral hΩ hq₂m.restrict hq₂Ω hq₂L z.2 hφ hφc]
  change schrodFormDom Ω q₂L z.1 φh = _
  rw [hS, inner_toLp_h1ValLpDom]
  refine integral_congr_ae ?_
  filter_upwards [embH1Dom_val_ae (hφ.of_le (by norm_num)) hm] with x hx
  rw [hx]

/-- **Alessandrini orthogonality for annulus weak solutions.** Equal weak DtN maps on `Ω` give
`∫_Ω (q₁ - q₂) u₁ u₂ = 0` for **all** weak solutions `u₁, u₂ ∈ L²` of `(-Δ + q_i) u = 0` on the
annulus (no `H¹` regularity of `u_i` is needed). -/
theorem integral_sub_mul_mul_eq_zero_of_hasEqualWeakH1DtNDom {p : E3} {r₁ r₂ M δ : ℝ}
    (hδ : 0 < δ) (hΩA : Metric.cthickening δ Ω ⊆ sphAnnulusOpen p r₁ r₂)
    {q₁ q₂ : E3 → ℝ} (hq₁m : AEStronglyMeasurable q₁ volume)
    (hq₂m : AEStronglyMeasurable q₂ volume)
    (hq₁M : ∀ x ∈ sphAnnulus p r₁ r₂, |q₁ x| ≤ M) (hq₂M : ∀ x ∈ sphAnnulus p r₁ r₂, |q₂ x| ≤ M)
    (hq₁L : q₁L =ᵐ[μDom Ω] q₁) (hq₂L : q₂L =ᵐ[μDom Ω] q₂)
    (hB₁ : SchrodWellPosedDom hΩ q₁L) (hB₂ : SchrodWellPosedDom hΩ q₂L)
    (hEq : HasEqualWeakH1DtNDom hB₁ hB₂)
    {u₁ u₂ : E3 → ℂ} (hu₁ : IsSphWeakSol p r₁ r₂ (fun x => (q₁ x : ℂ)) u₁)
    (hu₂ : IsSphWeakSol p r₁ r₂ (fun x => (q₂ x : ℂ)) u₂) :
    ∫ x in Ω, ((q₁ x - q₂ x : ℝ) : ℂ) * u₁ x * u₂ x = 0 := by
  have hΩA' : Ω ⊆ sphAnnulus p r₁ r₂ := (Metric.self_subset_cthickening Ω).trans
    (hΩA.trans fun x hx => ⟨hx.1.le, hx.2.le⟩)
  have hq₁Ω : ∀ x ∈ Ω, |q₁ x| ≤ M := fun x hx => hq₁M x (hΩA' hx)
  have hq₂Ω : ∀ x ∈ Ω, |q₂ x| ≤ M := fun x hx => hq₂M x (hΩA' hx)
  have hdiff : AEStronglyMeasurable (fun x => q₂ x - q₁ x) (μDom Ω) :=
    hq₂m.restrict.sub hq₁m.restrict
  have hdM : ∀ x ∈ Ω, |q₂ x - q₁ x| ≤ 2 * M := fun x hx =>
    (abs_sub _ _).trans (by linarith [hq₁Ω x hx, hq₂Ω x hx])
  have hu₁Ω : MemLp u₁ 2 (μDom Ω) := hu₁.1.mono_measure (Measure.restrict_mono hΩA' le_rfl)
  have hu₂Ω : MemLp u₂ 2 (μDom Ω) := hu₂.1.mono_measure (Measure.restrict_mono hΩA' le_rfl)
  set a : E3 → ℝ := fun x => (u₁ x).re
  set b : E3 → ℝ := fun x => (u₁ x).im
  have ha : MemLp a 2 (μDom Ω) := Complex.reCLM.comp_memLp' hu₁Ω
  have hb : MemLp b 2 (μDom Ω) := Complex.imCLM.comp_memLp' hu₁Ω
  have hfa := memLp_mul_of_bound hΩ hdiff hdM ha
  have hfb := memLp_mul_of_bound hΩ hdiff hdM hb
  -- step A, split into real and imaginary parts
  have hA : ∀ v : H1Dom Ω, (∀ e ∈ H10Dom hΩ, schrodFormDom Ω q₂L v e = 0) →
      (∫ x in Ω, ((q₂ x - q₁ x) * a x) * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧
       ∫ x in Ω, ((q₂ x - q₁ x) * b x) * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0) := by
    intro v hv
    have h0 := integral_weakSol_mul_sub_mul_solution_eq_zero hδ hΩA hq₁m hq₂m hq₁M hq₂M
      hq₁L hq₂L hB₁ hB₂ hEq hu₁ hv
    have hint : Integrable (fun x => u₁ x *
        (((q₂ x - q₁ x) * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) (μDom Ω) :=
      hu₁Ω.integrable_mul (memLp_ofReal (memLp_mul_of_bound hΩ hdiff hdM (memLp_h1ValDom Ω v)))
    have hre := integral_re hint
    have him := integral_im hint
    rw [h0] at hre him
    constructor
    · rw [map_zero] at hre
      rw [← hre]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, a]
      ring
    · rw [map_zero] at him
      rw [← him]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, b]
      ring
  -- step B for both parts
  have hBa := integral_weakSol_mul_eq_zero_of_orth hδ hΩA hq₂m hq₂M hq₂L hB₂ hfa
    (fun v hv => (hA v hv).1) hu₂
  have hBb := integral_weakSol_mul_eq_zero_of_orth hδ hΩA hq₂m hq₂M hq₂L hB₂ hfb
    (fun v hv => (hA v hv).2) hu₂
  have ia : Integrable (fun x => u₂ x * (((q₂ x - q₁ x) * a x : ℝ) : ℂ)) (μDom Ω) :=
    hu₂Ω.integrable_mul (memLp_ofReal hfa)
  have ib : Integrable (fun x => u₂ x * (((q₂ x - q₁ x) * b x : ℝ) : ℂ)) (μDom Ω) :=
    hu₂Ω.integrable_mul (memLp_ofReal hfb)
  have hpt : (fun x => ((q₁ x - q₂ x : ℝ) : ℂ) * u₁ x * u₂ x) = fun x =>
      -(u₂ x * (((q₂ x - q₁ x) * a x : ℝ) : ℂ) +
        Complex.I * (u₂ x * (((q₂ x - q₁ x) * b x : ℝ) : ℂ))) := by
    funext x
    have hx : u₁ x = (a x : ℂ) + (b x : ℂ) * Complex.I := (Complex.re_add_im (u₁ x)).symm
    rw [hx]; push_cast; ring
  rw [hpt, integral_neg, integral_add ia (ib.const_mul _), integral_const_mul, hBa, hBb]
  simp

end DtN

/-! ## Section 6 — Uniqueness -/

/-- **AH80 rung 7b: spherical-CGO Calderón uniqueness from weak DtN data.** Let `Ω` lie at
distance `δ > 0` inside the open spherical annulus `r₁ < ‖x - p‖ < r₂`, and let `q₁, q₂` be real
potentials bounded on the closed annulus, with well-posed Dirichlet problems on `Ω`. If the weak
DtN maps of `-Δ + q₁` and `-Δ + q₂` on `Ω` agree, then `q₁ = q₂` a.e. on `Ω`. -/
theorem sph_calderon_eq_of_hasEqualWeakH1DtNDom {p : E3} {r₁ r₂ M δ : ℝ} (hr₁ : 0 < r₁)
    (hM : 0 ≤ M) (hδ : 0 < δ) {Ω : Set E3} {hΩ : MeasurableSet Ω}
    (hΩA : Metric.cthickening δ Ω ⊆ sphAnnulusOpen p r₁ r₂)
    {q₁ q₂ : E3 → ℝ} (hq₁m : AEStronglyMeasurable q₁ volume)
    (hq₂m : AEStronglyMeasurable q₂ volume)
    (hq₁M : ∀ x ∈ sphAnnulus p r₁ r₂, |q₁ x| ≤ M) (hq₂M : ∀ x ∈ sphAnnulus p r₁ r₂, |q₂ x| ≤ M)
    {q₁L q₂L : Lp ℝ ∞ (μDom Ω)} (hq₁L : q₁L =ᵐ[μDom Ω] q₁) (hq₂L : q₂L =ᵐ[μDom Ω] q₂)
    (hB₁ : SchrodWellPosedDom hΩ q₁L) (hB₂ : SchrodWellPosedDom hΩ q₂L)
    (hEq : HasEqualWeakH1DtNDom hB₁ hB₂) :
    q₁ =ᵐ[volume.restrict Ω] q₂ := by
  have hAm : MeasurableSet (sphAnnulus p r₁ r₂) :=
    (MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D.isClosed_sphAnnulus p r₁ r₂).measurableSet
  have hΩA' : Ω ⊆ sphAnnulus p r₁ r₂ := (Metric.self_subset_cthickening Ω).trans
    (hΩA.trans fun x hx => ⟨hx.1.le, hx.2.le⟩)
  set Q : E3 → ℂ := Ω.indicator (fun x => ((q₁ x - q₂ x : ℝ) : ℂ)) with hQ_def
  have hcm : ∀ {g : E3 → ℝ}, AEStronglyMeasurable g volume →
      AEStronglyMeasurable (fun x => (g x : ℂ)) volume := fun hg =>
    Complex.continuous_ofReal.comp_aestronglyMeasurable hg
  have hbd : ∀ {g : E3 → ℝ}, (∀ x ∈ sphAnnulus p r₁ r₂, |g x| ≤ M) →
      ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖(g x : ℂ)‖ ≤ M := fun hg x h1 h2 => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hg x ⟨h1, h2⟩
  have hQm : AEStronglyMeasurable Q (volume.restrict (sphAnnulus p r₁ r₂)) :=
    ((hcm (hq₁m.sub hq₂m)).indicator hΩ).restrict
  have hQb : ∀ x ∈ sphAnnulus p r₁ r₂, ‖Q x‖ ≤ 2 * M := fun x hx => by
    by_cases hxΩ : x ∈ Ω
    · rw [hQ_def, Set.indicator_of_mem hxΩ, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hq₁M x hx, hq₂M x hx])
    · rw [hQ_def, Set.indicator_of_notMem hxΩ, norm_zero]; positivity
  have h := sph_eq_zero_of_products_orthogonal (Q := Q) (MQ := 2 * M) hr₁ hM (by positivity)
    (hcm hq₁m) (hcm hq₂m) (hbd hq₁M) (hbd hq₂M) hQm hQb fun u₁ u₂ hu₁ hu₂ => by
      have hpt : ∀ x, Q x * u₁ x * u₂ x =
          Ω.indicator (fun x => ((q₁ x - q₂ x : ℝ) : ℂ) * u₁ x * u₂ x) x := fun x => by
        by_cases hx : x ∈ Ω <;> simp [hQ_def, hx]
      simp_rw [hpt]
      rw [setIntegral_indicator hΩ, Set.inter_eq_right.2 hΩA']
      exact integral_sub_mul_mul_eq_zero_of_hasEqualWeakH1DtNDom hδ hΩA hq₁m hq₂m hq₁M hq₂M
        hq₁L hq₂L hB₁ hB₂ hEq hu₁ hu₂
  have h' : ∀ᵐ x ∂(volume.restrict Ω), Q x = 0 := ae_restrict_of_ae_restrict_of_subset hΩA' h
  filter_upwards [h', ae_restrict_mem hΩ] with x hx hxΩ
  rw [hQ_def, Set.indicator_of_mem hxΩ, Complex.ofReal_eq_zero, sub_eq_zero] at hx
  exact hx

/-- **Full-data Calderón for bounded real potentials on any bounded domain (via spherical
CGOs).** For a bounded measurable `Ω ⊆ ℝ³` and real potentials bounded on `ℝ³` with well-posed
Dirichlet problems on `Ω`, equal weak DtN maps force `q₁ = q₂` a.e. on `Ω`. -/
theorem calderon_eq_of_hasEqualWeakH1DtNDom_of_isBounded {Ω : Set E3} {hΩ : MeasurableSet Ω}
    (hb : Bornology.IsBounded Ω) {M : ℝ} (hM : 0 ≤ M)
    {q₁ q₂ : E3 → ℝ} (hq₁m : AEStronglyMeasurable q₁ volume)
    (hq₂m : AEStronglyMeasurable q₂ volume)
    (hq₁M : ∀ x, |q₁ x| ≤ M) (hq₂M : ∀ x, |q₂ x| ≤ M)
    {q₁L q₂L : Lp ℝ ∞ (μDom Ω)} (hq₁L : q₁L =ᵐ[μDom Ω] q₁) (hq₂L : q₂L =ᵐ[μDom Ω] q₂)
    (hB₁ : SchrodWellPosedDom hΩ q₁L) (hB₂ : SchrodWellPosedDom hΩ q₂L)
    (hEq : HasEqualWeakH1DtNDom hB₁ hB₂) :
    q₁ =ᵐ[volume.restrict Ω] q₂ := by
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 ≤ R ∧ Ω ⊆ Metric.closedBall (0 : E3) R := by
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    exact ⟨max R 0, le_max_right _ _, hR.trans (Metric.closedBall_subset_closedBall
      (le_max_left _ _))⟩
  obtain ⟨p, hp⟩ := exists_norm_eq E3 (show (0 : ℝ) ≤ 3 * R + 3 by positivity)
  have hΩA : Metric.cthickening 1 Ω ⊆ sphAnnulusOpen p (R + 1) (5 * R + 5) := by
    intro x hx
    have hx' : x ∈ Metric.cthickening 1 (Metric.closedBall (0 : E3) R) :=
      Metric.cthickening_subset_of_subset 1 hR hx
    rw [cthickening_closedBall zero_le_one hR0] at hx'
    have hxn : ‖x‖ ≤ 1 + R := by simpa [dist_zero_right] using hx'
    have h1 : ‖p‖ - ‖x‖ ≤ ‖x - p‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le p x
    have h2 : ‖x - p‖ ≤ ‖x‖ + ‖p‖ := norm_sub_le x p
    exact ⟨by linarith, by linarith⟩
  exact sph_calderon_eq_of_hasEqualWeakH1DtNDom (by positivity) hM one_pos hΩA hq₁m hq₂m
    (fun x _ => hq₁M x) (fun x _ => hq₂M x) hq₁L hq₂L hB₁ hB₂ hEq

end MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D
