/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
public import MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
public import MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D
public import MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann

/-!
# Non-Vacuous Half-Boundary Partial-Data 3D Calderón Uniqueness in `H¹(Q_L)` (AH57)

Upgrades the Bukhgeim–Uhlmann (2002) half-boundary partial-data 3D Calderón uniqueness theorem
(`PartialDataCalderon3DBukhgeimUhlmann`, AH39) to the **non-vacuous Hilbert Sobolev space
`H¹(Q_L)`** with weak conormal Dirichlet-to-Neumann pairing (`BoxSobolevH1DtN3D`, AH51):
- **ZERO** assumed globally `C²` Dirichlet solutions on the cube `Q_L`,
- **ZERO** assumed `C²` CGO solution families,
- **ZERO** measurements on the 3 unmeasured back faces `Γ_- = ⋃_{j=0}^2 {x_j = -L/2}`:
  the partial-data hypothesis `HasEqualWeakH1FrontFaceDtN` equates weak conormal DtN pairings
  `⟨Λ_{γ₁} g, φ⟩ = ⟨Λ_{γ₂} g, φ⟩` ONLY for test functions `φ` vanishing on `Γ_-`.

## Architecture
1. **Section 1 (Front-Half Weak `H¹` DtN Data & Weak Liouville Equation):**
   - `VanishesBackFaces3D`, `HasEqualWeakH1FrontFaceDtN`, smooth `H¹` multiplier `h1MulSmooth`,
     `C¹` compact-support weak IBP via `mollify3D`, and the exact weak Liouville identity
     `∫_{Q_L} (∇u · ∇φ + q u φ) = ⟨Λ_γ g, φ⟩` for arbitrary `φ ∈ C²(ℝ³)`.
2. **Section 2 (3D Dirichlet Sine Eigenbasis, Spectral Approximants `w_N` & Front-Face Limit):**
   - Exact orthonormal 3D Dirichlet sine eigenbasis `sineMode3D`, proved complete in `L²(Q_L)` via
     3D 8-octant odd reflection to `UnitAddTorus.mFourierBasis`.
   - Finite spectral approximants `w_N ∈ C^∞_0(Q_L)` solving `-Δ w_N → F` in `L²(Q_L)` and
     `w_N → w` in `H¹₀(Q_L)`, with `frontFaceBdryNormSq L w_N → 0` proved directly from
     `HasEqualWeakH1FrontFaceDtN` via front-face test functions `φ_{j, k}` and a telescoping
     `O(L / π²)` Cauchy–Schwarz tail bound.
3. **Section 3 (Rotated `ω`-Aligned Smooth CGO Quasimodes & 1D Face-Trace Bound):**
   - Explicit orthogonal rotation `cgoRotIso` aligning the Faddeev growth axis with any unit
     `ω ⊥ ζ` (`ω_j ≥ 1/20`), lifting `AH54`'s signed torus Faddeev solver to smooth quasimodes
     with `|e^{i ζ₂·x}| = e^{-β ⟪ω, x⟫}`, `|e^{i ζ₁·x}| = e^{+β ⟪ω, x⟫}`, `‖ψ_j‖_{L²} = O(1/s)`,
     and `‖∇ψ_j‖_{L²} = O(1)` uniformly, plus a 1D trace bound on `∫_{Γ_-} |ψ₁|²`.
4. **Section 4 (Non-Vacuous Bukhgeim–Uhlmann Half-Boundary Uniqueness, Witness & Capstone):**
   - Applies `bukhgeim_uhlmann_carleman_estimate_3D_complex` (`AH39`) to `w_N`, passes
     `N → ∞`, `ε → 0`, `s → ∞` to kill `boxFourier3D L (q₂ - q₁)` on the illuminated cone balls
     `B((R, -R, 0), R/2)`, propagates to all `ξ ∈ ℝ³` via
     `conical_hadamard_fourier_propagation_3D`, and concludes `γ₁ = γ₂` everywhere on `ℝ³`
     (`nonvacuous_partial_data_calderon_uniqueness_3D_H1`).
   - Explicit non-constant smooth witness + corner-trace solvability
     (`nonvacuous_partial_data_calderon_3D_witness`) and capstone
     (`nonvacuous_partial_data_calderon_3D_capstone`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D

open MeasureTheory Filter Topology Real Matrix Laplacian
open scoped BigOperators RealInnerProductSpace ENNReal Matrix ComplexConjugate FourierTransform

open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann

/-! ## Section 1: Front-Half Weak `H¹(Q_L)` DtN Data & Weak Liouville Equation -/

section WeakFrontFaceDtNAndLiouville

/-- A real test function `φ : R3 → ℝ` vanishes on the 3 **unmeasured back faces**
`Γ_- = ⋃_{j=0}^2 {x_j = -L/2}` of the cube `Q_L = [-L/2, L/2]³`. -/
def VanishesBackFaces3D (L : ℝ) (φ : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
    φ (boxPoint b3 j (-L / 2) y) = 0

/-- **Non-Vacuous Half-Boundary Front-Face Weak `H¹(Q_L)` DtN Equality:**
For every smooth boundary datum `g ∈ C²(ℝ³, ℝ)` (including corner traces admitting no `C²`
solution!) and every smooth test `φ ∈ C²(ℝ³, ℝ)` vanishing on the 3 unmeasured back faces `Γ_-`,
the weak conormal DtN pairings `⟨Λ_{γ₁} g, φ⟩` and `⟨Λ_{γ₂} g, φ⟩` agree. Zero measurements are
taken on the 3 back faces `Γ_-`! -/
def HasEqualWeakH1FrontFaceDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) : Prop :=
  ∀ (g φ : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ),
    VanishesBackFaces3D L φ →
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hbnd₁)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num))) =
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hbnd₂)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num)))

private lemma b3_eq_single_pd (j : Fin 3) : b3 j = EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [b3, EuclideanSpace.basisFun_apply]

private lemma mem_boxSetND_b3_iff_pd {L : ℝ} {x : R3} :
    x ∈ boxSetND b3 L ↔ ∀ j : Fin 3, x j ∈ Set.Ioc (-L / 2) (L / 2) := by
  constructor
  · intro hx j
    have hj := hx j
    rwa [show ⟪b3 j, x⟫ = x j by simp [b3, EuclideanSpace.inner_single_left]] at hj
  · intro hx j
    rw [show ⟪b3 j, x⟫ = x j by simp [b3, EuclideanSpace.inner_single_left]]
    exact hx j

private lemma gradVec_eq_fderiv_b3 (f : R3 → ℝ) (x : R3) (j : Fin 3) :
    gradVec f x j = fderiv ℝ f x (b3 j) := by
  unfold gradVec; rw [b3_eq_single_pd]

private lemma gradVec_mul_pd {a b : R3 → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (x : R3) (j : Fin 3) :
    gradVec (fun z => a z * b z) x j = a x * gradVec b x j + gradVec a x j * b x := by
  unfold gradVec
  have h1 := (ha.differentiable one_ne_zero x).hasFDerivAt
  have h2 := (hb.differentiable one_ne_zero x).hasFDerivAt
  have hm : HasFDerivAt (fun z => a z * b z) (a x • fderiv ℝ b x + b x • fderiv ℝ a x) x :=
    h1.mul h2
  rw [hm.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private lemma continuous_finsetSum_pd {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sum_mul_le_sqrt_3 (u v : Fin 3 → ℝ) :
    ∑ j : Fin 3, |u j| * |v j| ≤
      Real.sqrt (∑ j : Fin 3, (u j) ^ 2) * Real.sqrt (∑ j : Fin 3, (v j) ^ 2) := by
  have hnn_u : 0 ≤ ∑ j : Fin 3, (u j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn_v : 0 ≤ ∑ j : Fin 3, (v j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (∑ j : Fin 3, |u j| * |v j|) ^ 2 ≤
      (∑ j : Fin 3, (u j) ^ 2) * (∑ j : Fin 3, (v j) ^ 2) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    have h0 : |u 0| ^ 2 = (u 0) ^ 2 := sq_abs _
    have h1 : |u 1| ^ 2 = (u 1) ^ 2 := sq_abs _
    have h2 : |u 2| ^ 2 = (u 2) ^ 2 := sq_abs _
    have k0 : |v 0| ^ 2 = (v 0) ^ 2 := sq_abs _
    have k1 : |v 1| ^ 2 = (v 1) ^ 2 := sq_abs _
    have k2 : |v 2| ^ 2 = (v 2) ^ 2 := sq_abs _
    nlinarith [h0, h1, h2, k0, k1, k2,
      sq_nonneg (|u 0| * |v 1| - |u 1| * |v 0|),
      sq_nonneg (|u 0| * |v 2| - |u 2| * |v 0|),
      sq_nonneg (|u 1| * |v 2| - |u 2| * |v 1|)]
  have hL_nn : 0 ≤ ∑ j : Fin 3, |u j| * |v j| :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hR_nn : 0 ≤ Real.sqrt (∑ j : Fin 3, (u j) ^ 2) * Real.sqrt (∑ j : Fin 3, (v j) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsqR : (Real.sqrt (∑ j : Fin 3, (u j) ^ 2) * Real.sqrt (∑ j : Fin 3, (v j) ^ 2)) ^ 2 =
      (∑ j : Fin 3, (u j) ^ 2) * (∑ j : Fin 3, (v j) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hnn_u, Real.sq_sqrt hnn_v]
  nlinarith

/-- Pointwise multiplication of an `ℝ⁴` Sobolev jet `(u, ∂₀u, ∂₁u, ∂₂u)` by a `C¹` scalar
multiplier `a` (implementing the product rule `(a u, a ∂_j u + u ∂_j a)`). -/
noncomputable def jet4Mul (a : R3 → ℝ) (x : R3) (v : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 =>
    Fin.cases (a x * v 0) (fun j : Fin 3 => a x * v j.succ + v 0 * gradVec a x j) k)

private lemma norm_jet4Mul_le (a : R3 → ℝ) (x : R3) (v : EuclideanSpace ℝ (Fin 4)) :
    ‖jet4Mul a x v‖ ≤ (|a x| + Real.sqrt (∑ j : Fin 3, (gradVec a x j) ^ 2)) * ‖v‖ := by
  set M_g := Real.sqrt (∑ j : Fin 3, (gradVec a x j) ^ 2)
  have hMg_nn : 0 ≤ M_g := Real.sqrt_nonneg _
  have hsq_v : ‖v‖ ^ 2 = (v 0) ^ 2 + ∑ j : Fin 3, (v j.succ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [Real.norm_eq_abs, sq_abs]
  have hv0_le : |v 0| ≤ ‖v‖ := by
    have h1 : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hsq_v]
      linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 3)))
        fun j _ => sq_nonneg (v j.succ)]
    rw [← sq_abs] at h1; nlinarith [abs_nonneg (v 0), norm_nonneg v]
  have hsq_lhs : ‖jet4Mul a x v‖ ^ 2 ≤ (|a x| + M_g) ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [jet4Mul, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ, Real.norm_eq_abs, sq_abs]
    have hcs : ∑ j : Fin 3, |v j.succ| * |gradVec a x j| ≤ M_g * ‖v‖ := by
      have h1 := sum_mul_le_sqrt_3 (fun j : Fin 3 => v j.succ) (fun j : Fin 3 => gradVec a x j)
      have h2 : ∑ j : Fin 3, (v j.succ) ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [hsq_v]; linarith [sq_nonneg (v 0)]
      have h3 : Real.sqrt (∑ j : Fin 3, (v j.succ) ^ 2) ≤ ‖v‖ :=
        (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (norm_nonneg v))
      exact h1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h3 hMg_nn)
    have hsum_exp : ∑ j : Fin 3, (a x * v j.succ + v 0 * gradVec a x j) ^ 2 =
        (a x) ^ 2 * (∑ j : Fin 3, (v j.succ) ^ 2) +
        2 * a x * v 0 * (∑ j : Fin 3, v j.succ * gradVec a x j) +
        (v 0) ^ 2 * (∑ j : Fin 3, (gradVec a x j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_exp]
    have hcross : 2 * a x * v 0 * (∑ j : Fin 3, v j.succ * gradVec a x j) ≤
        2 * |a x| * M_g * ‖v‖ ^ 2 := by
      have habs : |2 * a x * v 0 * (∑ j : Fin 3, v j.succ * gradVec a x j)| ≤
          2 * |a x| * M_g * ‖v‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hs1 : |∑ j : Fin 3, v j.succ * gradVec a x j| ≤
            ∑ j : Fin 3, |v j.succ| * |gradVec a x j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun j _ => abs_mul _ _
        have hm1 : |v 0| * |∑ j : Fin 3, v j.succ * gradVec a x j| ≤ ‖v‖ * (M_g * ‖v‖) :=
          mul_le_mul hv0_le (hs1.trans hcs) (abs_nonneg _) (norm_nonneg v)
        have hm2 := mul_le_mul_of_nonneg_left hm1
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (a x)))
        linarith
      exact (le_abs_self _).trans habs
    have hterm3 : (v 0) ^ 2 * (∑ j : Fin 3, (gradVec a x j) ^ 2) ≤ M_g ^ 2 * ‖v‖ ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hv02 : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv0_le 2
      exact (mul_le_mul_of_nonneg_right hv02
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq (mul_comm _ _)
    have hterm1 : (a x * v 0) ^ 2 + (a x) ^ 2 * (∑ j : Fin 3, (v j.succ) ^ 2) =
        |a x| ^ 2 * ‖v‖ ^ 2 := by
      rw [hsq_v, sq_abs]; ring
    nlinarith [hterm1, hcross, hterm3]
  have hnn : 0 ≤ (|a x| + M_g) * ‖v‖ :=
    mul_nonneg (add_nonneg (abs_nonneg _) hMg_nn) (norm_nonneg v)
  rw [← mul_pow] at hsq_lhs
  nlinarith [norm_nonneg (jet4Mul a x v)]

lemma memLp_jet4Mul {L : ℝ} {a : R3 → ℝ} (ha : ContDiff ℝ 1 a) (U : H1Ambient L) :
    MemLp (fun x => jet4Mul a x (U x)) 2 (μBox3 L) := by
  have hcont_bd : Continuous (fun x : R3 =>
      |a x| + Real.sqrt (∑ j : Fin 3, (gradVec a x j) ^ 2)) :=
    ha.continuous.abs.add ((continuous_finsetSum_pd _ fun j _ =>
      (continuous_gradVec_coord_h1 ha j).pow 2).sqrt)
  obtain ⟨B, hB⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hcont_bd.continuousOn
  set C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hmeas : AEStronglyMeasurable (fun x => jet4Mul a x (U x)) (μBox3 L) := by
    have hU := (Lp.memLp U).aestronglyMeasurable
    have h0 : AEStronglyMeasurable (fun x : R3 => (U x : EuclideanSpace ℝ (Fin 4)) 0) (μBox3 L) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp_aestronglyMeasurable hU
    have hj : ∀ j : Fin 3,
        AEStronglyMeasurable (fun x : R3 => (U x : EuclideanSpace ℝ (Fin 4)) j.succ) (μBox3 L) :=
      fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) j.succ).continuous.comp_aestronglyMeasurable hU
    have hpi : AEStronglyMeasurable (fun x : R3 => fun k : Fin 4 =>
        Fin.cases (motive := fun _ => ℝ) (a x * (U x : EuclideanSpace ℝ (Fin 4)) 0)
          (fun j : Fin 3 => a x * (U x : EuclideanSpace ℝ (Fin 4)) j.succ +
            (U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec a x j) k) (μBox3 L) := by
      refine (aemeasurable_pi_iff.mpr fun k => ?_).aestronglyMeasurable
      cases k using Fin.cases with
      | zero => exact (ha.continuous.aestronglyMeasurable.mul h0).aemeasurable
      | succ j =>
        exact ((ha.continuous.aestronglyMeasurable.mul (hj j)).add
          (h0.mul (continuous_gradVec_coord_h1 ha j).aestronglyMeasurable)).aemeasurable
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp_aestronglyMeasurable hpi
  refine ((Lp.memLp U).norm.const_mul C).mono' hmeas ?_
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
  refine Eventually.of_forall fun x hx => ?_
  have hbx : |a x| + Real.sqrt (∑ j : Fin 3, (gradVec a x j) ^ 2) ≤ C := by
    have h1 := hB x (boxSetND_subset_closedBox3 L hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))] at h1
    exact h1.trans (le_max_left _ _)
  exact (norm_jet4Mul_le a x (U x)).trans (mul_le_mul_of_nonneg_right hbx (norm_nonneg _))

/-- Smooth multiplier `u ↦ a · u` on the Hilbert Sobolev space `H¹(Q_L)` for `a ∈ C²(ℝ³, ℝ)`. -/
noncomputable def h1MulSmooth (L : ℝ) {a : R3 → ℝ} (ha : ContDiff ℝ 2 a) (u : H1Box3 L) :
    H1Box3 L :=
  ⟨(memLp_jet4Mul (ha.of_le (by norm_num)) u.1).toLp (fun x => jet4Mul a x (u.1 x)), by
    intro φ hφ hφ_bdry j
    have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have haφ : ContDiff ℝ 2 (fun x => a x * φ x) := ha.mul hφ
    have haφ_bdry : VanishesBoxBdryR L (fun x => a x * φ x) := fun k y hy => by
      obtain ⟨h1, h2⟩ := hφ_bdry k y hy
      simp [h1, h2]
    have hu_ibp := u.2 (fun x => a x * φ x) haφ haφ_bdry j
    rw [MeasureTheory.L2.inner_def] at hu_ibp ⊢
    rw [← hu_ibp]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_jet4Mul ha1 u.1).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hφ1 j)).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L
        (continuous_ibpTestVec (haφ.of_le (by norm_num)) j)).coeFn_toLp] with x h1 h2 h3
    change ⟪(memLp_jet4Mul ha1 u.1).toLp (fun z => jet4Mul a z (u.1 z)) x,
        (memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hφ1 j)).toLp
          (ibpTestVec φ j) x⟫ =
      ⟪u.1 x, (memLp_two_μBox3_of_continuous L
        (continuous_ibpTestVec (haφ.of_le (by norm_num)) j)).toLp
          (ibpTestVec (fun z => a z * φ z) j) x⟫
    rw [h1, h2, h3]
    have h1_4 : (1 : Fin 4) = Fin.succ 0 := rfl
    have h2_4 : (2 : Fin 4) = Fin.succ 1 := rfl
    have h3_4 : (3 : Fin 4) = Fin.succ 2 := rfl
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_four, jet4Mul, ibpTestVec,
      WithLp.ofLp_toLp, h1_4, h2_4, h3_4, Fin.cases_zero, Fin.cases_succ,
      gradVec_mul_pd ha1 hφ1 x j]
    fin_cases j <;> simp [Fin.succ] <;> ring⟩

lemma h1MulSmooth_coeFn_ae (L : ℝ) {a : R3 → ℝ} (ha : ContDiff ℝ 2 a) (u : H1Box3 L) :
    ((h1MulSmooth L ha u).1 : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L]
      fun x => jet4Mul a x (u.1 x) :=
  (memLp_jet4Mul (ha.of_le (by norm_num)) u.1).coeFn_toLp

lemma h1MulSmooth_embH1 {L : ℝ} (hL : 0 < L) {a u : R3 → ℝ}
    (ha : ContDiff ℝ 2 a) (hu : ContDiff ℝ 1 u) :
    h1MulSmooth L ha (embH1 L hL u hu) =
      embH1 L hL (fun x => a x * u x) ((ha.of_le (by norm_num)).mul hu) := by
  apply Subtype.ext; apply Lp.ext
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  filter_upwards [h1MulSmooth_coeFn_ae L ha (embH1 L hL u hu),
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 (ha1.mul hu))).coeFn_toLp] with x h1 h2 h3
  change ((h1MulSmooth L ha (embH1 L hL u hu)).1 : R3 → EuclideanSpace ℝ (Fin 4)) x =
    ((memLp_two_μBox3_of_continuous L (continuous_jet4 (ha1.mul hu))).toLp
      (jet4 (fun z => a z * u z))) x
  rw [h1, h3]
  change jet4Mul a x ((memLp_two_μBox3_of_continuous L (continuous_jet4 hu)).toLp (jet4 u) x) = _
  rw [h2]
  ext k
  cases k using Fin.cases with
  | zero => simp [jet4Mul, jet4]
  | succ j => simp [jet4Mul, jet4, gradVec_mul_pd ha1 hu x j]; ring

lemma h1MulSmooth_sub (L : ℝ) {a : R3 → ℝ} (ha : ContDiff ℝ 2 a) (u v : H1Box3 L) :
    h1MulSmooth L ha (u - v) = h1MulSmooth L ha u - h1MulSmooth L ha v := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [h1MulSmooth_coeFn_ae L ha (u - v),
    Lp.coeFn_sub (h1MulSmooth L ha u).1 (h1MulSmooth L ha v).1,
    h1MulSmooth_coeFn_ae L ha u, h1MulSmooth_coeFn_ae L ha v,
    Lp.coeFn_sub u.1 v.1] with x h1 h2 h3 h4 h5
  change ((h1MulSmooth L ha (u - v)).1 : R3 → EuclideanSpace ℝ (Fin 4)) x =
    ((h1MulSmooth L ha u).1 - (h1MulSmooth L ha v).1) x
  rw [h1, h2, Pi.sub_apply, h3, h4]
  change jet4Mul a x ((u.1 - v.1) x) = _
  rw [h5, Pi.sub_apply]
  ext k
  cases k using Fin.cases with
  | zero => simp [jet4Mul]; ring
  | succ j => simp [jet4Mul]; ring

lemma continuous_h1MulSmooth (L : ℝ) {a : R3 → ℝ} (ha : ContDiff ℝ 2 a) :
    Continuous (h1MulSmooth L ha) := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by norm_num)
  have hcont_bd : Continuous (fun x : R3 =>
      |a x| + Real.sqrt (∑ j : Fin 3, (gradVec a x j) ^ 2)) :=
    ha.continuous.abs.add ((continuous_finsetSum_pd _ fun j _ =>
      (continuous_gradVec_coord_h1 ha1 j).pow 2).sqrt)
  obtain ⟨B, hB⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hcont_bd.continuousOn
  set C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hnorm_le : ∀ w : H1Box3 L, ‖h1MulSmooth L ha w‖ ≤ C * ‖w‖ := fun w => by
    change ‖(h1MulSmooth L ha w).1‖ ≤ C * ‖w.1‖
    have hnorm : ‖(h1MulSmooth L ha w).1‖ ≤ ‖C • w.1‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top (C • w.1)) ?_
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [h1MulSmooth_coeFn_ae L ha w, ae_restrict_mem (measurableSet_boxSetND b3 L),
        Lp.coeFn_smul C w.1] with x hx hxin hs
      rw [hx, hs, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
      have hbx : |a x| + Real.sqrt (∑ j : Fin 3, (gradVec a x j) ^ 2) ≤ C := by
        have h1 := hB x (boxSetND_subset_closedBox3 L hxin)
        rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))] at h1
        exact h1.trans (le_max_left _ _)
      exact (norm_jet4Mul_le a x (w.1 x)).trans (mul_le_mul_of_nonneg_right hbx (norm_nonneg _))
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC] using hnorm
  refine Metric.continuous_iff.mpr fun u ε hε => ⟨ε / (C + 1), by positivity, fun v hv => ?_⟩
  rw [dist_eq_norm] at hv ⊢
  rw [← h1MulSmooth_sub L ha v u]
  calc ‖h1MulSmooth L ha (v - u)‖ ≤ C * ‖v - u‖ := hnorm_le (v - u)
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hv.le hC
    _ < (C + 1) * (ε / (C + 1)) := by nlinarith [div_pos hε (by linarith : 0 < C + 1)]
    _ = ε := mul_div_cancel₀ ε (by linarith)

lemma h1MulSmooth_mem_H10 {L : ℝ} (hL : 0 < L) {a : R3 → ℝ} (ha : ContDiff ℝ 2 a)
    {u : H1Box3 L} (hu : u ∈ H10Box3 L hL) : h1MulSmooth L ha u ∈ H10Box3 L hL := by
  refine H10Box3_closed_prop hL
    ((isClosed_H10Box3 L hL).preimage (continuous_h1MulSmooth L ha)) (fun e he hb => ?_) u hu
  change h1MulSmooth L ha (embH1 L hL e (he.of_le (by norm_num))) ∈ H10Box3 L hL
  rw [h1MulSmooth_embH1 hL ha (he.of_le (by norm_num))]
  exact embH1_mem_H10Box3 hL (ha.mul he) fun j y hy => by
    obtain ⟨h1, h2⟩ := hb j y hy; simp [h1, h2]

/-- Uniform `C¹` mollification approximation for a compactly supported `C¹` function `η` vanishing
outside `closedBall 0 R` (`2 R < L`). -/
private lemma mollify3D_uniform_approx_C1 {L R δ : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (hδ : 0 < δ)
    {η : R3 → ℝ} (hη : ContDiff ℝ 1 η)
    (hsupp : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → η x = 0) (j : Fin 3) :
    ∃ (ηh : R3 → ℝ), ContDiff ℝ 2 ηh ∧ VanishesBoxBdryR L ηh ∧
      (∀ x : R3, |ηh x - η x| ≤ δ) ∧ (∀ x : R3, |gradVec ηh x j - gradVec η x j| ≤ δ) := by
  have hK_cs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R)
      fun x hx => by by_contra hn; exact hx (hsupp x hn)
  have hη_uc : UniformContinuous η := hK_cs.uniformContinuous_of_continuous hη.continuous
  have hη_fd_cs : HasCompactSupport (fun x => gradVec η x j) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R)
      fun x hx => by
        by_contra hn
        have hev : η =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hn)
            fun z hz => hsupp z hz
        have h0 : gradVec η x j = 0 := by unfold gradVec; rw [hev.fderiv_eq]; simp
        exact hx h0
  have hdη_uc : UniformContinuous (fun x => gradVec η x j) :=
    hη_fd_cs.uniformContinuous_of_continuous (continuous_gradVec_coord_h1 hη j)
  obtain ⟨Cη, hCη⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    hη.continuous.continuousOn
  have hη_bd : ∀ x : R3, |η x| ≤ max Cη 0 := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · have h1 : |η x| ≤ Cη := by simpa [Real.norm_eq_abs] using hCη x hx
      exact h1.trans (le_max_left _ _)
    · rw [hsupp x hx, abs_zero]; exact le_max_right _ _
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (hη.continuous_fderiv one_ne_zero).continuousOn
  have hfd_bd : ∀ x : R3, ‖fderiv ℝ η x‖ ≤ max M₁ 0 := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · exact (hM₁ x hx).trans (le_max_left _ _)
    · have hev : η =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx)
          fun z hz => hsupp z hz
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact le_max_right _ _
  obtain ⟨r₁, hr₁, huc₁⟩ := Metric.uniformContinuous_iff.mp hη_uc δ hδ
  obtain ⟨r₂, hr₂, huc₂⟩ := Metric.uniformContinuous_iff.mp hdη_uc δ hδ
  set h : ℝ := min (min r₁ r₂) ((L / 2 - R) / 2) / 4
  have hh_pos : 0 < h := by
    have hLR : 0 < L / 2 - R := by linarith
    have : 0 < min (min r₁ r₂) ((L / 2 - R) / 2) := lt_min (lt_min hr₁ hr₂) (by linarith)
    positivity
  have hs3 : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have h3h_r1 : Real.sqrt 3 * h < r₁ := by
    have h1 : h ≤ r₁ / 4 := div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    nlinarith
  have h3h_r2 : Real.sqrt 3 * h < r₂ := by
    have h1 : h ≤ r₂ / 4 := div_le_div_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    nlinarith
  have h3h_gap : Real.sqrt 3 * h < L / 2 - R := by
    have h1 : h ≤ (L / 2 - R) / 8 := by
      have hmin : min (min r₁ r₂) ((L / 2 - R) / 2) ≤ (L / 2 - R) / 2 := min_le_right _ _
      dsimp only [h]; linarith
    nlinarith
  refine ⟨mollify3D h η,
    (contDiff_mollify3D_two hh_pos (le_max_right Cη 0) hη.continuous.aestronglyMeasurable hη_bd).1,
    ?_, ?_, ?_⟩
  · intro k y _
    have hzero : ∀ s : ℝ, |s| = L / 2 → mollify3D h η (boxPoint b3 k s y) = 0 := fun s hs => by
      unfold mollify3D
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      change polyMollifier3D h z * η (boxPoint b3 k s y - z) = 0
      by_cases hz : Real.sqrt 3 * h < ‖z‖
      · rw [polyMollifier3D_eq_zero_of_norm_gt hh_pos hz, zero_mul]
      · push Not at hz
        have hnx : L / 2 ≤ ‖boxPoint b3 k s y‖ := by
          have h1 : |⟪b3 k, boxPoint b3 k s y⟫| ≤ ‖b3 k‖ * ‖boxPoint b3 k s y‖ :=
            abs_real_inner_le_norm _ _
          rw [boxPoint_inner_same, hs, b3.orthonormal.1 k, one_mul] at h1; exact h1
        have hgt : R < ‖boxPoint b3 k s y - z‖ := by
          have htri := norm_sub_norm_le (boxPoint b3 k s y) z; linarith
        rw [hsupp _ (by rw [Metric.mem_closedBall, dist_zero_right]; linarith), mul_zero]
    exact ⟨hzero (L / 2) (abs_of_pos (by linarith)),
      hzero (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩
  · intro x
    have hphi := integrable_polyMollifier3D hh_pos
    have h1 := integral_polyMollifier3D_eq_one hh_pos
    have hsub_eq : mollify3D h η x - η x = ∫ z : R3, polyMollifier3D h z * (η (x - z) - η x) := by
      unfold mollify3D
      have hconst : η x = ∫ z : R3, polyMollifier3D h z * η x := by
        rw [integral_mul_const, h1, one_mul]
      conv_lhs => rhs; rw [hconst]
      have hi1 : Integrable (fun z : R3 => polyMollifier3D h z * η (x - z)) volume := by
        refine (hphi.mul_const (max Cη 0)).mono'
          (hphi.aestronglyMeasurable.mul
            (hη.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh_pos z)]
            exact mul_le_mul_of_nonneg_left (hη_bd _) (polyMollifier3D_nonneg hh_pos z))
      rw [← integral_sub hi1 (hphi.mul_const (η x))]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [hsub_eq]
    calc |∫ z : R3, polyMollifier3D h z * (η (x - z) - η x)|
        ≤ ∫ z : R3, |polyMollifier3D h z * (η (x - z) - η x)| := abs_integral_le_integral_abs
      _ ≤ ∫ z : R3, polyMollifier3D h z * δ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (hphi.mul_const δ) (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh_pos z)]
          by_cases hz : Real.sqrt 3 * h < ‖z‖
          · rw [polyMollifier3D_eq_zero_of_norm_gt hh_pos hz, zero_mul, zero_mul]
          · push Not at hz
            have hdist : dist (x - z) x < r₁ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
            exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (huc₁ hdist).le)
              (polyMollifier3D_nonneg hh_pos z)
      _ = δ := by rw [integral_mul_const, h1, one_mul]
  · intro x
    have hcomm : gradVec (mollify3D h η) x j = mollify3D h (fun z => gradVec η z j) x := by
      rw [gradVec_eq_fderiv_b3]
      have hc := fderiv_mollify3D_comm_C1 hh_pos (le_max_right Cη 0) (le_max_right M₁ 0)
        hη hη_bd hfd_bd j x
      rw [hc]; unfold mollify3D; congr 1; ext z; dsimp only; rw [gradVec_eq_fderiv_b3]
    rw [hcomm]
    have hphi := integrable_polyMollifier3D hh_pos
    have h1 := integral_polyMollifier3D_eq_one hh_pos
    have hgd_bd : ∀ z : R3, |gradVec η z j| ≤ max M₁ 0 := fun z => by
      rw [gradVec_eq_fderiv_b3]
      have h1' := ContinuousLinearMap.le_opNorm (fderiv ℝ η z) (b3 j)
      rw [b3.orthonormal.1 j, mul_one, Real.norm_eq_abs] at h1'
      exact h1'.trans (hfd_bd z)
    have hsub_eq : mollify3D h (fun z => gradVec η z j) x - gradVec η x j =
        ∫ z : R3, polyMollifier3D h z * (gradVec η (x - z) j - gradVec η x j) := by
      unfold mollify3D
      have hconst : gradVec η x j = ∫ z : R3, polyMollifier3D h z * gradVec η x j := by
        rw [integral_mul_const, h1, one_mul]
      conv_lhs => rhs; rw [hconst]
      have hi1 : Integrable (fun z : R3 => polyMollifier3D h z * gradVec η (x - z) j) volume := by
        refine (hphi.mul_const (max M₁ 0)).mono'
          (hphi.aestronglyMeasurable.mul
            ((continuous_gradVec_coord_h1 hη j).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh_pos z)]
            exact mul_le_mul_of_nonneg_left (hgd_bd _) (polyMollifier3D_nonneg hh_pos z))
      rw [← integral_sub hi1 (hphi.mul_const (gradVec η x j))]
      exact integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [hsub_eq]
    calc |∫ z : R3, polyMollifier3D h z * (gradVec η (x - z) j - gradVec η x j)|
        ≤ ∫ z : R3, |polyMollifier3D h z * (gradVec η (x - z) j - gradVec η x j)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z : R3, polyMollifier3D h z * δ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (hphi.mul_const δ) (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh_pos z)]
          by_cases hz : Real.sqrt 3 * h < ‖z‖
          · rw [polyMollifier3D_eq_zero_of_norm_gt hh_pos hz, zero_mul, zero_mul]
          · push Not at hz
            have hdist : dist (x - z) x < r₂ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
            exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (huc₂ hdist).le)
              (polyMollifier3D_nonneg hh_pos z)
      _ = δ := by rw [integral_mul_const, h1, one_mul]

/-- **Weak Integration by Parts in `H¹(Q_L)` for Compactly Supported `C¹` Tests:**
Upgrades `H1Box3`'s `C²` test-function identity to ANY `C¹` function `η` vanishing outside
`closedBall 0 R` (`2 R < L`). -/
theorem h1_ibp_c1_compact_supp {L R : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    (u : H1Box3 L) {η : R3 → ℝ} (hη : ContDiff ℝ 1 η)
    (hsupp : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → η x = 0) (j : Fin 3) :
    ∫ x in boxSetND b3 L,
      ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec η x j +
        (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * η x) = 0 := by
  have htarget_eq : ∫ x in boxSetND b3 L,
      ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec η x j +
        (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * η x) =
      ⟪u.1, ibpTestLp L η hη j⟫ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_ibpTestVec hη j)).coeFn_toLp] with x h3
    change (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec η x j +
        (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * η x =
      ⟪u.1 x, (memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hη j)).toLp
        (ibpTestVec η j) x⟫
    rw [h3, EuclideanSpace.inner_eq_star_dotProduct]
    have h1_4 : (1 : Fin 4) = Fin.succ 0 := rfl
    have h2_4 : (2 : Fin 4) = Fin.succ 1 := rfl
    have h3_4 : (3 : Fin 4) = Fin.succ 2 := rfl
    simp only [star_trivial, dotProduct, Fin.sum_univ_four, ibpTestVec, WithLp.ofLp_toLp,
      h1_4, h2_4, h3_4]
    fin_cases j <;> simp [Fin.succ] <;> ring
  rw [htarget_eq]
  by_contra hne
  set I := |⟪u.1, ibpTestLp L η hη j⟫|
  have hI : 0 < I := abs_pos.mpr hne
  set vol := Real.sqrt (L ^ 3)
  have hvol_pos : 0 < vol := Real.sqrt_pos.mpr (pow_pos hL 3)
  set δ : ℝ := I / (4 * (‖u.1‖ + 1) * vol)
  have hδ : 0 < δ := by positivity
  obtain ⟨ηh, hηh_c2, hηh_bdry, hval_diff, hgrad_diff⟩ :=
    mollify3D_uniform_approx_C1 hL hRL hδ hη hsupp j
  have hηh_zero : ⟪u.1, ibpTestLp L ηh (hηh_c2.of_le (by norm_num)) j⟫ = 0 :=
    u.2 ηh hηh_c2 hηh_bdry j
  set diffLp : H1Ambient L := ibpTestLp L η hη j - ibpTestLp L ηh (hηh_c2.of_le (by norm_num)) j
  have hvol_eq : (μBox3 L Set.univ).toReal = L ^ 3 := by
    rw [Measure.restrict_apply_univ]
    have hmp := measurePreserving_boxCoordEquiv b3
    have hpre : volume (boxSetND b3 L) = volume (boxCube 3 L) := by
      rw [← preimage_boxCoordEquiv_boxSetND b3 L]
      exact (hmp.measure_preimage (measurableSet_boxSetND b3 L).nullMeasurableSet).symm
    rw [hpre, volume_boxCube 3 hL.le, ENNReal.toReal_ofReal (by positivity)]
  have hnorm_diff_sq : ‖diffLp‖ ^ 2 ≤ (2 * δ * vol) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hpt : ∀ᵐ x ∂(μBox3 L), ⟪diffLp x, diffLp x⟫ ≤ (2 * δ) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (ibpTestLp L η hη j)
          (ibpTestLp L ηh (hηh_c2.of_le (by norm_num)) j),
        (memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hη j)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L
          (continuous_ibpTestVec (hηh_c2.of_le (by norm_num)) j)).coeFn_toLp] with x hsub h1 h2
      have hdx : diffLp x = ibpTestVec η j x - ibpTestVec ηh j x := by
        dsimp only [diffLp]; rw [hsub, Pi.sub_apply]
        change (memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hη j)).toLp _ x -
          (memLp_two_μBox3_of_continuous L
            (continuous_ibpTestVec (hηh_c2.of_le (by norm_num)) j)).toLp _ x = _
        rw [h1, h2]
      rw [hdx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have h1_4 : (1 : Fin 4) = Fin.succ 0 := rfl
      have h2_4 : (2 : Fin 4) = Fin.succ 1 := rfl
      have h3_4 : (3 : Fin 4) = Fin.succ 2 := rfl
      have hs1 : (gradVec η x j - gradVec ηh x j) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) (hgrad_diff x) 2
      have hs0 : (η x - ηh x) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) (hval_diff x) 2
      simp only [ibpTestVec, WithLp.ofLp_sub, Pi.sub_apply,
        Real.norm_eq_abs, sq_abs, h1_4, h2_4, h3_4]
      fin_cases j <;> simp [Fin.succ] at hs1 ⊢ <;> nlinarith [hs1, hs0, sq_nonneg δ]
    have hle := integral_mono_ae (MeasureTheory.L2.integrable_inner diffLp diffLp)
      (integrable_const ((2 * δ) ^ 2)) hpt
    rw [integral_const, smul_eq_mul, Measure.real_def, hvol_eq] at hle
    have hrhs : L ^ 3 * (2 * δ) ^ 2 = (2 * δ * vol) ^ 2 := by
      dsimp only [vol]; rw [mul_pow, mul_pow, Real.sq_sqrt (pow_nonneg hL.le 3)]; ring
    linarith
  have hnorm_diff : ‖diffLp‖ ≤ 2 * δ * vol := by
    nlinarith [norm_nonneg diffLp, mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * δ) hvol_pos.le]
  have hI_le : I ≤ ‖u.1‖ * (2 * δ * vol) := by
    dsimp only [I]
    have hsub : ⟪u.1, ibpTestLp L η hη j⟫ = ⟪u.1, diffLp⟫ := by
      dsimp only [diffLp]; rw [inner_sub_right, hηh_zero, sub_zero]
    rw [hsub]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg u.1))
  have hlt : ‖u.1‖ * (2 * δ * vol) < I := by
    have h1 : ‖u.1‖ * (2 * δ * vol) ≤ (‖u.1‖ + 1) * (2 * δ * vol) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (‖u.1‖ + 1) * (2 * δ * vol) = I / 2 := by
      dsimp only [δ]; field_simp [(by positivity : ‖u.1‖ + 1 ≠ 0), hvol_pos.ne']; ring
    linarith
  linarith

/-- Real-valued Liouville potential `q_γ(x) = Δ(√γ)(x) / √γ(x)` for a positive `C²` conductivity. -/
noncomputable def liouvillePotentialR (γ : R3 → ℝ) (x : R3) : ℝ :=
  (∑ k : Fin 3, gradVec (fun z => gradVec (fun y => Real.sqrt (γ y)) z k) x k) /
    Real.sqrt (γ x)

lemma liouvillePotentialReal_eq_ofReal_R {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hγpos : ∀ x, 0 < γ x) (x : R3) :
    liouvillePotentialReal γ x = (liouvillePotentialR γ x : ℂ) := by
  unfold liouvillePotentialReal liouvillePotential liouvillePotentialR realCondSqrt
  rw [Complex.ofReal_div]
  congr 1
  rw [laplacian_eq_sum_dirDeriv2 b3, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs : ContDiff ℝ 2 (fun y => Real.sqrt (γ y)) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact ContDiffAt.sqrt hγ.contDiffAt (hγpos z).ne'
  have h1 : ∀ z, dirDeriv b3 k (fun y => ((Real.sqrt (γ y) : ℝ) : ℂ)) z =
      ((gradVec (fun y => Real.sqrt (γ y)) z k : ℝ) : ℂ) := fun z => by
    unfold dirDeriv gradVec
    have hd := (hs.differentiable (by norm_num) z).hasFDerivAt
    have hc := Complex.ofRealCLM.hasFDerivAt.comp z hd
    change fderiv ℝ (Complex.ofRealCLM ∘ fun y => Real.sqrt (γ y)) z (b3 k) = _
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, hd.fderiv, b3_eq_single_pd]; rfl
  have hsc : ContDiff ℝ 2 (fun y => ((Real.sqrt (γ y) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hs
  rw [← dirDeriv_dirDeriv b3 k hsc x]
  have hfun : dirDeriv b3 k (fun y => ((Real.sqrt (γ y) : ℝ) : ℂ)) =
      fun z => ((gradVec (fun y => Real.sqrt (γ y)) z k : ℝ) : ℂ) := funext h1
  rw [hfun]
  have hdk : ContDiff ℝ 1 (fun z => gradVec (fun y => Real.sqrt (γ y)) z k) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
      (contDiff_succ_iff_fderiv.mp hs).2.2
  unfold dirDeriv gradVec
  have hd := (hdk.differentiable one_ne_zero x).hasFDerivAt
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hd
  change fderiv ℝ (Complex.ofRealCLM ∘ fun z => gradVec (fun y => Real.sqrt (γ y)) z k) x (b3 k)
    = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, hd.fderiv, b3_eq_single_pd]; rfl

private lemma memLp_h1_coord (L : ℝ) (u : H1Box3 L) (k : Fin 4) :
    MemLp (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) k) 2 (μBox3 L) :=
  (Lp.memLp ((EuclideanSpace.proj (𝕜 := ℝ) k).compLpL 2 (μBox3 L) u.1)).ae_eq
    ((EuclideanSpace.proj (𝕜 := ℝ) k).coeFn_compLp u.1)

/-- **Exact Weak `H¹` Liouville Identity for Arbitrary `C²` Test Functions (Zero Boundary
Vanishing Required on `φ`!):**
If `γ ∈ C²(ℝ³, ℝ)` satisfies `c_min ≤ γ ≤ C_max` and `γ = 1` outside `X ⊆ closedBall 0 R`
(`2 R < L`), `U := weakAnisoDirichletLift γ g`, and `u := h1MulSmooth (√γ) U`, then for EVERY
`φ ∈ C²(ℝ³, ℝ)`:
`∫_{Q_L} (∇u · ∇φ + q_γ u φ) dx = weakAnisoDtNPairing γ g φ`! -/
theorem weak_liouville_pairing_H1 {X : Set R3} {R L c_min C_max : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L) (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hsupp : tsupport (fun x => γ x - 1) ⊆ X)
    (g : H1Box3 L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) :
    let hγpos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
    let s : R3 → ℝ := fun x => Real.sqrt (γ x)
    let hs : ContDiff ℝ 2 s := by
      rw [contDiff_iff_contDiffAt]; intro z; exact ContDiffAt.sqrt hγ.contDiffAt (hγpos z).ne'
    let U := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ.continuous)
      (isAnisoElliptic_isoMat3 hbnd) g
    let u := h1MulSmooth L hs U
    (∫ x in boxSetND b3 L,
        ∑ k : Fin 3, (u.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) +
      (∫ x in boxSetND b3 L,
        liouvillePotentialR γ x * (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) =
      weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ.continuous)
        (isAnisoElliptic_isoMat3 hbnd) g (embH1 L hL φ (hφ.of_le (by norm_num))) := by
  intro hγpos s hs U u
  have hspos : ∀ x, 0 < s x := fun x => Real.sqrt_pos.mpr (hγpos x)
  have hs1 : ContDiff ℝ 1 s := hs.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  let ψ : R3 → ℝ := fun x => (s x)⁻¹ * φ x
  have hsinv : ContDiff ℝ 2 (fun x => (s x)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (hspos z).ne').comp z hs.contDiffAt
  have hψ : ContDiff ℝ 2 ψ := hsinv.mul hφ
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hs_out : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → s x = 1 := fun x hx => by
    have h0 : γ x - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z => γ z - 1) fun h => hx (hXsub (hsupp h))
    have h1 : γ x = 1 := by linarith
    simp [s, h1]
  have hds_out : ∀ (k : Fin 3) (x : R3), x ∉ Metric.closedBall (0 : R3) R → gradVec s x k = 0 :=
    fun k x hx => by
      have hev : s =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx)
          fun z hz => hs_out z hz
      unfold gradVec; rw [hev.fderiv_eq]; simp
  have hψφ_bdry : VanishesBoxBdryR L (fun x => ψ x - φ x) := fun j y _ => by
    have hzero : ∀ t : ℝ, |t| = L / 2 → ψ (boxPoint b3 j t y) - φ (boxPoint b3 j t y) = 0 :=
      fun t ht => by
        have hnot : boxPoint b3 j t y ∉ Metric.closedBall (0 : R3) R := fun hmem => by
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          have h1 : |⟪b3 j, boxPoint b3 j t y⟫| ≤ ‖b3 j‖ * ‖boxPoint b3 j t y‖ :=
            abs_real_inner_le_norm _ _
          rw [boxPoint_inner_same, ht, b3.orthonormal.1 j, one_mul] at h1; linarith
        dsimp only [ψ]; rw [hs_out _ hnot, inv_one, one_mul, sub_self]
    exact ⟨hzero (L / 2) (abs_of_pos (by linarith)),
      hzero (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩
  have hψφ_H10 : embH1 L hL ψ hψ1 - embH1 L hL φ hφ1 ∈ H10Box3 L hL := by
    rw [← embH1_sub hL hψ1 hφ1]
    exact embH1_mem_H10Box3 hL (hψ.sub hφ) hψφ_bdry
  have hdtn_eq : weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ.continuous)
      (isAnisoElliptic_isoMat3 hbnd) g (embH1 L hL φ hφ1) =
      h1AnisoBilin L (isoMat3 γ) U (embH1 L hL ψ hψ1) := by
    unfold weakAnisoDtNPairing
    have h0 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ.continuous)
      (isAnisoElliptic_isoMat3 hbnd) g _ hψφ_H10
    rw [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγ.continuous)
      (isAnisoElliptic_isoMat3 hbnd)] at h0
    linarith
  have hbilin_eq : h1AnisoBilin L (isoMat3 γ) U (embH1 L hL ψ hψ1) =
      ∫ x in boxSetND b3 L, ∑ k : Fin 3,
        γ x * (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec ψ x k := by
    unfold h1AnisoBilin
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hψ1)).coeFn_toLp] with x hx
    change dotProduct (fun i : Fin 3 => (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
      ((isoMat3 γ x).mulVec (fun j : Fin 3 =>
        ((memLp_two_μBox3_of_continuous L (continuous_jet4 hψ1)).toLp (jet4 ψ) x) j.succ)) = _
    rw [hx]
    simp only [dotProduct, Matrix.mulVec, isoMat3, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, jet4, WithLp.ofLp_toLp, Fin.cases_succ]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hgrad_ψ : ∀ (x : R3) (k : Fin 3),
      gradVec ψ x k = (s x)⁻¹ * gradVec φ x k - (s x)⁻¹ ^ 2 * gradVec s x k * φ x := fun x k => by
    have hd_inv : gradVec (fun z => (s z)⁻¹) x k = -(s x)⁻¹ ^ 2 * gradVec s x k := by
      unfold gradVec
      have h1 := (hs1.differentiable one_ne_zero x).hasFDerivAt
      have h2 := (hasDerivAt_inv (hspos x).ne').comp_hasFDerivAt x h1
      change fderiv ℝ ((fun y => y⁻¹) ∘ s) x (EuclideanSpace.single k 1) = _
      rw [h2.fderiv, smul_apply, smul_eq_mul]; ring
    have hmul := gradVec_mul_pd (hsinv.of_le (by norm_num)) hφ1 x k
    rw [hd_inv] at hmul; dsimp only [ψ]; linarith
  have hibp_k : ∀ k : Fin 3,
      ∫ x in boxSetND b3 L,
        ((U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * (φ x * gradVec s x k) +
          (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (gradVec φ x k * gradVec s x k)) =
      -(∫ x in boxSetND b3 L,
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x * gradVec (fun z => gradVec s z k) x k) := by
    intro k
    have hdsk : ContDiff ℝ 1 (fun z => gradVec s z k) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
        (contDiff_succ_iff_fderiv.mp hs).2.2
    let η : R3 → ℝ := fun z => φ z * gradVec s z k
    have hη_c1 : ContDiff ℝ 1 η := hφ1.mul hdsk
    have hη_supp : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → η x = 0 := fun x hx => by
      dsimp only [η]; rw [hds_out k x hx, mul_zero]
    have h0 := h1_ibp_c1_compact_supp hL hRL U hη_c1 hη_supp k
    have hi1 : IntegrableOn
        (fun x => (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * η x) (boxSetND b3 L) volume :=
      (memLp_h1_coord L U k.succ).integrable_mul
        (memLp_two_μBox3_of_continuous L hη_c1.continuous)
    have hi2 : IntegrableOn
        (fun x => (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (gradVec φ x k * gradVec s x k))
        (boxSetND b3 L) volume :=
      (memLp_h1_coord L U 0).integrable_mul (memLp_two_μBox3_of_continuous L
        ((continuous_gradVec_coord_h1 hφ1 k).mul hdsk.continuous))
    have hi12 : IntegrableOn
        (fun x => (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * η x +
          (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (gradVec φ x k * gradVec s x k))
        (boxSetND b3 L) volume := hi1.add hi2
    have hi3 : IntegrableOn
        (fun x => (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
          (φ x * gradVec (fun z => gradVec s z k) x k)) (boxSetND b3 L) volume :=
      (memLp_h1_coord L U 0).integrable_mul (memLp_two_μBox3_of_continuous L
        (hφ.continuous.mul (continuous_gradVec_coord_h1 hdsk k)))
    have hsplit : ∫ x in boxSetND b3 L,
        ((U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec η x k +
          (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * η x) =
        (∫ x in boxSetND b3 L,
          ((U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * η x +
            (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (gradVec φ x k * gradVec s x k))) +
        (∫ x in boxSetND b3 L,
          (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
            (φ x * gradVec (fun z => gradVec s z k) x k)) := by
      rw [← integral_add hi12 hi3]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      have hgm := gradVec_mul_pd hφ1 hdsk x k
      dsimp only [η] at hgm ⊢; rw [hgm]; ring
    rw [hsplit] at h0
    have hrhs_eq : ∫ x in boxSetND b3 L,
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (φ x * gradVec (fun z => gradVec s z k) x k) =
        ∫ x in boxSetND b3 L,
          (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x * gradVec (fun z => gradVec s z k) x k :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun _ _ => by ring
    rw [hrhs_eq] at h0; linarith
  rw [hdtn_eq, hbilin_eq]
  have hint_u_grad : IntegrableOn (fun x => ∑ k : Fin 3,
      (u.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) (boxSetND b3 L) volume :=
    integrable_finsetSum _ fun k _ => (memLp_h1_coord L u k.succ).integrable_mul
      (memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 hφ1 k))
  have hint_U_bilin : IntegrableOn (fun x => ∑ k : Fin 3,
      γ x * (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec ψ x k) (boxSetND b3 L) volume :=
    integrable_finsetSum _ fun k _ =>
      ((memLp_h1_coord L U k.succ).integrable_mul (memLp_two_μBox3_of_continuous L
        (hγ.continuous.mul (continuous_gradVec_coord_h1 hψ1 k)))).congr
          (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have hdiff_grad : (∫ x in boxSetND b3 L, ∑ k : Fin 3,
        (u.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) -
      (∫ x in boxSetND b3 L, ∑ k : Fin 3,
        γ x * (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec ψ x k) =
      ∑ k : Fin 3, ∫ x in boxSetND b3 L,
        ((U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * (φ x * gradVec s x k) +
          (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (gradVec φ x k * gradVec s x k)) := by
    rw [← integral_sub hint_u_grad hint_U_bilin]
    have hint_k : ∀ k : Fin 3, IntegrableOn (fun x =>
        (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * (φ x * gradVec s x k) +
          (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (gradVec φ x k * gradVec s x k))
        (boxSetND b3 L) volume := fun k =>
      ((memLp_h1_coord L U k.succ).integrable_mul (memLp_two_μBox3_of_continuous L
        (hφ.continuous.mul (continuous_gradVec_coord_h1 hs1 k)))).add
      ((memLp_h1_coord L U 0).integrable_mul (memLp_two_μBox3_of_continuous L
        ((continuous_gradVec_coord_h1 hφ1 k).mul (continuous_gradVec_coord_h1 hs1 k))))
    rw [← integral_finsetSum _ fun k _ => hint_k k]
    refine integral_congr_ae ?_
    filter_upwards [h1MulSmooth_coeFn_ae L hs U] with x hux
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have huk : (u.1 x : EuclideanSpace ℝ (Fin 4)) k.succ =
        s x * (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ +
          (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec s x k := by
      change ((h1MulSmooth L hs U).1 : R3 → EuclideanSpace ℝ (Fin 4)) x k.succ = _
      rw [hux]; simp [jet4Mul]
    rw [huk, hgrad_ψ x k]
    have hs2 : γ x = s x ^ 2 := (Real.sq_sqrt (hγpos x).le).symm
    have hne : s x ≠ 0 := (hspos x).ne'
    rw [hs2]; field_simp [hne]; ring
  have hpot_eq : ∫ x in boxSetND b3 L,
      liouvillePotentialR γ x * (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x =
      ∑ k : Fin 3, ∫ x in boxSetND b3 L,
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x * gradVec (fun z => gradVec s z k) x k := by
    have hdsk_c : ∀ k : Fin 3, Continuous (fun x => gradVec (fun z => gradVec s z k) x k) :=
      fun k => continuous_gradVec_coord_h1
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
          (contDiff_succ_iff_fderiv.mp hs).2.2) k
    have hint_k : ∀ k : Fin 3, IntegrableOn (fun x =>
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x * gradVec (fun z => gradVec s z k) x k)
        (boxSetND b3 L) volume := fun k =>
      ((memLp_h1_coord L U 0).integrable_mul (memLp_two_μBox3_of_continuous L
        (hφ.continuous.mul (hdsk_c k)))).congr
        (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
    rw [← integral_finsetSum _ fun k _ => hint_k k]
    refine integral_congr_ae ?_
    filter_upwards [h1MulSmooth_coeFn_ae L hs U] with x hux
    have hu0 : (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 =
        s x * (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
      change ((h1MulSmooth L hs U).1 : R3 → EuclideanSpace ℝ (Fin 4)) x 0 = _
      rw [hux]; simp [jet4Mul]
    rw [hu0]; unfold liouvillePotentialR
    have hne : s x ≠ 0 := (hspos x).ne'
    have hsum_f : ∑ k : Fin 3,
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x * gradVec (fun z => gradVec s z k) x k =
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x *
          ∑ k : Fin 3, gradVec (fun z => gradVec s z k) x k := by rw [← Finset.mul_sum]
    rw [hsum_f]
    change ((∑ k : Fin 3, gradVec (fun z => gradVec s z k) x k) / s x) *
      (s x * (U.1 x : EuclideanSpace ℝ (Fin 4)) 0) * φ x = _
    field_simp [hne]
  simp_rw [hibp_k, Finset.sum_neg_distrib] at hdiff_grad
  linarith

end WeakFrontFaceDtNAndLiouville

/-! ## Section 2: 3D Dirichlet Sine Eigenbasis, Spectral Approximants & Front-Face Limit -/

section DirichletSineEigenbasis3D

/-- 1D `L²`-orthonormal Dirichlet sine mode on `[-L/2, L/2]`:
`s_k(t) = √(2 / L) sin(π (k + 1) / L · (t + L / 2))` for `k : ℕ`. -/
noncomputable def sineMode1D (L : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin (Real.pi * ((k : ℝ) + 1) / L * (t + L / 2))

/-- 3D `L²`-orthonormal Dirichlet sine eigenfunction on `Q_L = [-L/2, L/2]³`:
`e_m(x) = ∏_{j=0}^2 s_{m j}(x j)` for `m : Fin 3 → ℕ`. -/
noncomputable def sineMode3D (L : ℝ) (m : Fin 3 → ℕ) (x : R3) : ℝ :=
  ∏ j : Fin 3, sineMode1D L (m j) (x j)

/-- Dirichlet Laplacian eigenvalue `λ_m = ∑_{j=0}^2 (π (m j + 1) / L)² > 0` of `sineMode3D L m`. -/
noncomputable def sineEig3D (L : ℝ) (m : Fin 3 → ℕ) : ℝ :=
  ∑ j : Fin 3, (Real.pi * ((m j : ℝ) + 1) / L) ^ 2

lemma sineEig3D_pos {L : ℝ} (hL : 0 < L) (m : Fin 3 → ℕ) : 0 < sineEig3D L m := by
  unfold sineEig3D; rw [Fin.sum_univ_three]; positivity

lemma contDiff_sineMode1D (L : ℝ) (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (sineMode1D L k) := by
  unfold sineMode1D
  exact contDiff_const.mul (Real.contDiff_sin.comp
    (contDiff_const.mul (contDiff_id.add contDiff_const)))

lemma contDiff_sineMode3D (L : ℝ) (m : Fin 3 → ℕ) : ContDiff ℝ (⊤ : ℕ∞) (sineMode3D L m) := by
  have heq : sineMode3D L m = fun x : R3 =>
      sineMode1D L (m 0) (x 0) * sineMode1D L (m 1) (x 1) * sineMode1D L (m 2) (x 2) := by
    funext x; unfold sineMode3D; rw [Fin.prod_univ_three]
  rw [heq]
  have h0 := (contDiff_sineMode1D L (m 0)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 := (contDiff_sineMode1D L (m 1)).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 := (contDiff_sineMode1D L (m 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h0.mul h1).mul h2

lemma sineMode1D_neg_half (L : ℝ) (k : ℕ) : sineMode1D L k (-L / 2) = 0 := by
  unfold sineMode1D
  rw [show -L / 2 + L / 2 = 0 by ring, mul_zero, Real.sin_zero, mul_zero]

lemma sineMode1D_pos_half {L : ℝ} (hL : 0 < L) (k : ℕ) : sineMode1D L k (L / 2) = 0 := by
  unfold sineMode1D
  have h1 : Real.pi * ((k : ℝ) + 1) / L * (L / 2 + L / 2) = ((k + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast; field_simp [hL.ne']; ring
  rw [h1, Real.sin_nat_mul_pi, mul_zero]

lemma hasDerivAt_sineMode1D (L : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (sineMode1D L k)
      (Real.sqrt (2 / L) * (Real.pi * ((k : ℝ) + 1) / L) *
        Real.cos (Real.pi * ((k : ℝ) + 1) / L * (t + L / 2))) t := by
  unfold sineMode1D
  have hlin : HasDerivAt (fun u : ℝ => Real.pi * ((k : ℝ) + 1) / L * (u + L / 2))
      (Real.pi * ((k : ℝ) + 1) / L) t := by
    simpa [mul_one] using ((hasDerivAt_id t).add_const (L / 2)).const_mul
      (Real.pi * ((k : ℝ) + 1) / L)
  exact (hlin.sin.const_mul (Real.sqrt (2 / L))).congr_deriv (by ring)

lemma hasDerivAt_deriv_sineMode1D (L : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun u => Real.sqrt (2 / L) * (Real.pi * ((k : ℝ) + 1) / L) *
        Real.cos (Real.pi * ((k : ℝ) + 1) / L * (u + L / 2)))
      (-(Real.pi * ((k : ℝ) + 1) / L) ^ 2 * sineMode1D L k t) t := by
  have hlin : HasDerivAt (fun u : ℝ => Real.pi * ((k : ℝ) + 1) / L * (u + L / 2))
      (Real.pi * ((k : ℝ) + 1) / L) t := by
    simpa [mul_one] using ((hasDerivAt_id t).add_const (L / 2)).const_mul
      (Real.pi * ((k : ℝ) + 1) / L)
  exact (hlin.cos.const_mul (Real.sqrt (2 / L) * (Real.pi * ((k : ℝ) + 1) / L))).congr_deriv
    (by unfold sineMode1D; ring)

lemma sineMode1D_deriv_pos_half {L : ℝ} (hL : 0 < L) (k : ℕ) :
    deriv (sineMode1D L k) (L / 2) =
      (-1 : ℝ) ^ (k + 1) * Real.sqrt (2 / L) * (Real.pi * ((k : ℝ) + 1) / L) := by
  rw [(hasDerivAt_sineMode1D L k (L / 2)).deriv]
  have h1 : Real.pi * ((k : ℝ) + 1) / L * (L / 2 + L / 2) = ((k + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast; field_simp [hL.ne']; ring
  rw [h1, Real.cos_nat_mul_pi]; ring

lemma vanishesBoxBdryR_sineMode3D {L : ℝ} (hL : 0 < L) (m : Fin 3 → ℕ) :
    VanishesBoxBdryR L (sineMode3D L m) := fun j y _ => by
  have hcoord : ∀ s : ℝ, boxPoint b3 j s y j = s := fun s => by
    have h := boxPoint_inner_same b3 j s y
    rwa [show ⟪b3 j, boxPoint b3 j s y⟫ = boxPoint b3 j s y j by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  exact ⟨Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hcoord, sineMode1D_pos_half hL]),
    Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hcoord, sineMode1D_neg_half])⟩

lemma vanishesOnBoxBdry3D_sineMode3D {L : ℝ} (hL : 0 < L) (m : Fin 3 → ℕ) :
    VanishesOnBoxBdry3D L (fun x => (sineMode3D L m x : ℂ)) := fun j y hy => by
  have hcoord : ∀ s : ℝ, boxPoint e3 j s y j = s := fun s => by
    have h := boxPoint_inner_same e3 j s y; rwa [inner_e3_right] at h
  exact ⟨by simp only [sineMode3D, Complex.ofReal_eq_zero]
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hcoord, sineMode1D_pos_half hL]),
    by simp only [sineMode3D, Complex.ofReal_eq_zero]
       exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hcoord, sineMode1D_neg_half])⟩

lemma gradVec_sineMode3D (L : ℝ) (m : Fin 3 → ℕ) (x : R3) (j : Fin 3) :
    gradVec (sineMode3D L m) x j =
      deriv (sineMode1D L (m j)) (x j) *
        ∏ i ∈ Finset.univ.erase j, sineMode1D L (m i) (x i) := by
  have hline : HasDerivAt (fun t : ℝ => sineMode3D L m (x + t • EuclideanSpace.single j (1 : ℝ)))
      (gradVec (sineMode3D L m) x j) 0 := by
    have hl : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
    have hfd : HasFDerivAt (sineMode3D L m) (fderiv ℝ (sineMode3D L m) x)
        (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_sineMode3D L m).differentiable (by simp) x).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hl
  have hfun : (fun t : ℝ => sineMode3D L m (x + t • EuclideanSpace.single j (1 : ℝ))) =
      fun t => sineMode1D L (m j) (x j + t) *
        ∏ i ∈ Finset.univ.erase j, sineMode1D L (m i) (x i) := by
    funext t; unfold sineMode3D
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · congr 1
      change (x + t • EuclideanSpace.single j (1 : ℝ)) j = x j + t
      simp [PiLp.add_apply, PiLp.smul_apply]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      congr 1
      change (x + t • EuclideanSpace.single j (1 : ℝ)) i = x i
      simp [PiLp.add_apply, PiLp.smul_apply, hij]
  have hd2 : HasDerivAt (fun t : ℝ => sineMode1D L (m j) (x j + t) *
        ∏ i ∈ Finset.univ.erase j, sineMode1D L (m i) (x i))
      (deriv (sineMode1D L (m j)) (x j) *
        ∏ i ∈ Finset.univ.erase j, sineMode1D L (m i) (x i)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => sineMode1D L (m j) (x j + t))
        (deriv (sineMode1D L (m j)) (x j)) 0 := by
      have hshift : HasDerivAt (fun t : ℝ => x j + t) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x j)
      have hm : HasDerivAt (sineMode1D L (m j)) (deriv (sineMode1D L (m j)) (x j)) (x j + 0) := by
        rw [add_zero]
        exact (hasDerivAt_sineMode1D L (m j) (x j)).deriv ▸ hasDerivAt_sineMode1D L (m j) (x j)
      exact (hm.comp (0 : ℝ) hshift).congr_deriv (mul_one _)
    exact h1.mul_const (∏ i ∈ Finset.univ.erase j, sineMode1D L (m i) (x i))
  rw [hfun] at hline
  exact hline.unique hd2

lemma laplacian_sineMode3D_complex (L : ℝ) (m : Fin 3 → ℕ) (x : R3) :
    laplacian (fun z => (sineMode3D L m z : ℂ)) x =
      -((sineEig3D L m : ℝ) : ℂ) * (sineMode3D L m x : ℂ) := by
  rw [laplacian_eq_sum_dirDeriv2 b3]
  have hcd : ContDiff ℝ 2 (fun z => (sineMode3D L m z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_sineMode3D L m).of_le (by simp))
  have hterm : ∀ j : Fin 3, dirDeriv2 b3 j (fun z => (sineMode3D L m z : ℂ)) x =
      -(((Real.pi * ((m j : ℝ) + 1) / L) ^ 2 : ℝ) : ℂ) * (sineMode3D L m x : ℂ) := fun j => by
    rw [← dirDeriv_dirDeriv b3 j hcd x]
    have hd1 : dirDeriv b3 j (fun z => (sineMode3D L m z : ℂ)) =
        fun z => ((gradVec (sineMode3D L m) z j : ℝ) : ℂ) := by
      funext z; unfold dirDeriv gradVec
      have hfd := ((contDiff_sineMode3D L m).differentiable (by simp) z).hasFDerivAt
      have hc := Complex.ofRealCLM.hasFDerivAt.comp z hfd
      change fderiv ℝ (Complex.ofRealCLM ∘ sineMode3D L m) z (b3 j) = _
      rw [hc.fderiv, ContinuousLinearMap.comp_apply, hfd.fderiv, b3_eq_single_pd]; rfl
    rw [hd1]
    have hg_eq : ∀ z : R3, gradVec (sineMode3D L m) z j =
        (Real.sqrt (2 / L) * (Real.pi * ((m j : ℝ) + 1) / L) *
          Real.cos (Real.pi * ((m j : ℝ) + 1) / L * (z j + L / 2))) *
          ∏ i ∈ Finset.univ.erase j, sineMode1D L (m i) (z i) := fun z => by
      rw [gradVec_sineMode3D, (hasDerivAt_sineMode1D L (m j) (z j)).deriv]
    have hline : HasDerivAt
        (fun t : ℝ => ((gradVec (sineMode3D L m) (x + t • b3 j) j : ℝ) : ℂ))
        (dirDeriv b3 j (fun z => ((gradVec (sineMode3D L m) z j : ℝ) : ℂ)) x) 0 := by
      have hg_c1 : ContDiff ℝ 1 (fun z => ((gradVec (sineMode3D L m) z j : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
            (contDiff_succ_iff_fderiv.mp ((contDiff_sineMode3D L m).of_le (by simp))).2.2)
      have hl : HasDerivAt (fun t : ℝ => x + t • b3 j) (b3 j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 j)).const_add x
      have hfd : HasFDerivAt (fun z => ((gradVec (sineMode3D L m) z j : ℝ) : ℂ))
          (fderiv ℝ (fun z => ((gradVec (sineMode3D L m) z j : ℝ) : ℂ)) x)
          (x + (0 : ℝ) • b3 j) := by
        rw [zero_smul, add_zero]; exact (hg_c1.differentiable one_ne_zero x).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hl
    have hfun : (fun t : ℝ => gradVec (sineMode3D L m) (x + t • b3 j) j) =
        fun t => (Real.sqrt (2 / L) * (Real.pi * ((m j : ℝ) + 1) / L) *
          Real.cos (Real.pi * ((m j : ℝ) + 1) / L * ((x j + t) + L / 2))) *
          ∏ i ∈ Finset.univ.erase j, sineMode1D L (m i) (x i) := by
      funext t; rw [hg_eq, b3_eq_single_pd]
      congr 1
      · congr 4
        change (x + t • EuclideanSpace.single j (1 : ℝ)) j = x j + t
        simp [PiLp.add_apply, PiLp.smul_apply]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        congr 1
        change (x + t • EuclideanSpace.single j (1 : ℝ)) i = x i
        simp [PiLp.add_apply, PiLp.smul_apply, hij]
    have hd2r : HasDerivAt (fun t : ℝ => gradVec (sineMode3D L m) (x + t • b3 j) j)
        (-(Real.pi * ((m j : ℝ) + 1) / L) ^ 2 * sineMode3D L m x) 0 := by
      rw [hfun]
      have hshift : HasDerivAt (fun t : ℝ => x j + t) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x j)
      have hd_at : HasDerivAt
          (fun u => Real.sqrt (2 / L) * (Real.pi * ((m j : ℝ) + 1) / L) *
            Real.cos (Real.pi * ((m j : ℝ) + 1) / L * (u + L / 2)))
          (-(Real.pi * ((m j : ℝ) + 1) / L) ^ 2 * sineMode1D L (m j) (x j)) (x j + (0 : ℝ)) := by
        rw [add_zero]; exact hasDerivAt_deriv_sineMode1D L (m j) (x j)
      have h1 := (hd_at.comp (0 : ℝ) hshift).mul_const
        (∏ i ∈ Finset.univ.erase j, sineMode1D L (m i) (x i))
      refine h1.congr_deriv ?_
      unfold sineMode3D
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; ring
    have hd2c := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd2r
    have heq := hline.unique hd2c
    rw [heq]; simp only [Complex.ofRealCLM_apply]; push_cast; ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
  unfold sineEig3D; simp

/-- Exact 1D orthonormality of `sineMode1D L k` on `[-L/2, L/2]`. -/
lemma integral_sineMode1D_mul {L : ℝ} (hL : 0 < L) (j k : ℕ) :
    ∫ t in (-L / 2)..(L / 2), sineMode1D L j t * sineMode1D L k t = if j = k then 1 else 0 := by
  have hshift : ∫ t in (-L / 2)..(L / 2), sineMode1D L j t * sineMode1D L k t =
      (2 / L) * ∫ u in (0 : ℝ)..L,
        Real.sin (Real.pi * ((j : ℝ) + 1) / L * u) *
          Real.sin (Real.pi * ((k : ℝ) + 1) / L * u) := by
    have h1 := intervalIntegral.integral_comp_add_right
      (fun u : ℝ => Real.sqrt (2 / L) * Real.sin (Real.pi * ((j : ℝ) + 1) / L * u) *
        (Real.sqrt (2 / L) * Real.sin (Real.pi * ((k : ℝ) + 1) / L * u)))
      (L / 2) (a := -L / 2) (b := L / 2)
    rw [show -L / 2 + L / 2 = 0 by ring, show L / 2 + L / 2 = L by ring] at h1
    unfold sineMode1D
    rw [h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
      Real.mul_self_sqrt (by positivity)
    calc Real.sqrt (2 / L) * Real.sin (Real.pi * ((j : ℝ) + 1) / L * u) *
          (Real.sqrt (2 / L) * Real.sin (Real.pi * ((k : ℝ) + 1) / L * u))
        = (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
            (Real.sin (Real.pi * ((j : ℝ) + 1) / L * u) *
              Real.sin (Real.pi * ((k : ℝ) + 1) / L * u)) := by ring
      _ = _ := by rw [hsq]
  rw [hshift]
  set a : ℝ := Real.pi * ((j : ℝ) + 1) / L
  set b : ℝ := Real.pi * ((k : ℝ) + 1) / L
  have hcos_int : ∀ n : ℤ, n ≠ 0 →
      ∫ u in (0 : ℝ)..L, Real.cos (Real.pi * (n : ℝ) / L * u) = 0 := fun n hn => by
    set c : ℝ := Real.pi * (n : ℝ) / L
    have hc : c ≠ 0 := by
      have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      exact div_ne_zero (mul_ne_zero Real.pi_ne_zero hn') hL.ne'
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t => Real.sin (c * t) / c) (Real.cos (c * u)) u := fun u _ => by
      have h1 : HasDerivAt (fun t => c * t) c u := by
        simpa [mul_one] using (hasDerivAt_id u).const_mul c
      exact (h1.sin.div_const c).congr_deriv (by field_simp [hc])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L)]
    have hcL : c * L = (n : ℝ) * Real.pi := by dsimp only [c]; field_simp [hL.ne']
    rw [hcL, mul_zero, Real.sin_zero, Real.sin_int_mul_pi]; simp
  have hprod : (fun u : ℝ => Real.sin (a * u) * Real.sin (b * u)) =
      fun u => (Real.cos ((a - b) * u) - Real.cos ((a + b) * u)) / 2 := by
    funext u
    have h := Real.cos_sub (a * u) (b * u)
    have h' := Real.cos_add (a * u) (b * u)
    rw [show (a - b) * u = a * u - b * u by ring, show (a + b) * u = a * u + b * u by ring]
    linarith
  rw [hprod]
  have hi1 : IntervalIntegrable (fun u => Real.cos ((a - b) * u)) volume 0 L :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L
  have hi2 : IntervalIntegrable (fun u => Real.cos ((a + b) * u)) volume 0 L :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2]
  have hab : a + b = Real.pi * (((j + k + 2 : ℕ) : ℤ) : ℝ) / L := by
    dsimp only [a, b]; push_cast; ring
  have hint_add : ∫ u in (0 : ℝ)..L, Real.cos ((a + b) * u) = 0 := by
    rw [hab]; exact hcos_int ((j + k + 2 : ℕ) : ℤ) (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _))
  rw [hint_add, sub_zero]
  by_cases hjk : j = k
  · subst hjk
    dsimp only [a, b]
    simp only [↓reduceIte, sub_self, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    field_simp [hL.ne']
  · simp only [hjk, ↓reduceIte]
    have hsub : a - b = Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / L := by
      dsimp only [a, b]; push_cast; ring
    have hint_sub : ∫ u in (0 : ℝ)..L, Real.cos ((a - b) * u) = 0 := by
      rw [hsub]
      exact hcos_int ((j : ℤ) - (k : ℤ)) (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hjk))
    rw [hint_sub]; ring

/-- Measurable equivalence `(ℝ × ℝ × ℝ) ≃ᵐ R3` preserving 3D Lebesgue measure. -/
private noncomputable def eBox3 : (ℝ × ℝ × ℝ) ≃ᵐ R3 where
  toFun p := WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv x := by ext j; fin_cases j <;> rfl
  measurable_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j => by fin_cases j <;> fun_prop)
  measurable_invFun :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.measurable.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable)

private lemma eBox3_apply (a b c : ℝ) : eBox3 (a, b, c) = WithLp.toLp 2 ![a, b, c] := rfl

private lemma measurePreserving_eBox3 : MeasurePreserving eBox3 volume volume := by
  have h1 := measurePreserving_boxCoordEquiv b3
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow.symm) volume volume :=
    (volume_preserving_finTwoArrow (α := ℝ)).symm
  let eq3 : (ℝ × ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow.symm)).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have heq : (eBox3 : (ℝ × ℝ × ℝ) → R3) = fun p => boxCoordEquiv b3 (eq3 p) := by
    funext ⟨a, b, c⟩; ext j
    have hinner := boxCoordEquiv_inner b3 (eq3 (a, b, c)) j
    rw [show ⟪b3 j, boxCoordEquiv b3 (eq3 (a, b, c))⟫ =
      boxCoordEquiv b3 (eq3 (a, b, c)) j by simp [b3, EuclideanSpace.inner_single_left]] at hinner
    rw [hinner, eBox3_apply]
    fin_cases j
    · rfl
    · rfl
    · rfl
  have hmp_eq3 : MeasurePreserving eq3 volume volume :=
    ((MeasurePreserving.id volume).prod h2).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have hcomp := h1.comp hmp_eq3
  simpa [Function.comp_def, ← heq] using hcomp

private lemma preimage_eBox3_boxSetND (L : ℝ) :
    eBox3 ⁻¹' boxSetND b3 L =
      Set.Ioc (-L / 2) (L / 2) ×ˢ (Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2)) := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_preimage, Set.mem_prod, mem_boxSetND_b3_iff_pd, eBox3_apply]
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
  · rintro ⟨h0, h1, h2⟩ j
    fin_cases j <;> simpa

/-- Exact 3D separable product integral over `Q_L = boxSetND b3 L`. -/
lemma integral_boxSetND_sep3_pd {L : ℝ} (hL : 0 < L) (f0 f1 f2 : ℝ → ℝ) :
    ∫ x in boxSetND b3 L, f0 (x 0) * f1 (x 1) * f2 (x 2) =
      (∫ t in (-L / 2)..(L / 2), f0 t) * (∫ t in (-L / 2)..(L / 2), f1 t) *
        (∫ t in (-L / 2)..(L / 2), f2 t) := by
  let K : Set ℝ := Set.Ioc (-L / 2) (L / 2)
  rw [← measurePreserving_eBox3.setIntegral_preimage_emb eBox3.measurableEmbedding
    (g := fun x : R3 => f0 (x 0) * f1 (x 1) * f2 (x 2)), preimage_eBox3_boxSetND L]
  have hfun : (fun p : ℝ × ℝ × ℝ => f0 (eBox3 p 0) * f1 (eBox3 p 1) * f2 (eBox3 p 2)) =
      fun p => f0 p.1 * (f1 p.2.1 * f2 p.2.2) := by
    funext ⟨a, b, c⟩; rw [eBox3_apply]; simp [mul_assoc]
  rw [hfun]
  change ∫ p, f0 p.1 * (f1 p.2.1 * f2 p.2.2)
      ∂((volume : Measure (ℝ × ℝ × ℝ)).restrict (K ×ˢ (K ×ˢ K))) = _
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod,
    ← Measure.prod_restrict, ← Measure.prod_restrict]
  rw [MeasureTheory.integral_prod_mul (f := f0) (g := fun q : ℝ × ℝ => f1 q.1 * f2 q.2),
    MeasureTheory.integral_prod_mul (f := f1) (g := f2)]
  dsimp only [K]
  simp only [← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
  ring

/-- Exact 3D orthonormality of `sineMode3D L m` on `Q_L`. -/
lemma integral_sineMode3D_mul {L : ℝ} (hL : 0 < L) (m m' : Fin 3 → ℕ) :
    ∫ x in boxSetND b3 L, sineMode3D L m x * sineMode3D L m' x = if m = m' then 1 else 0 := by
  have hsep : (fun x : R3 => sineMode3D L m x * sineMode3D L m' x) =
      fun x => (sineMode1D L (m 0) (x 0) * sineMode1D L (m' 0) (x 0)) *
        (sineMode1D L (m 1) (x 1) * sineMode1D L (m' 1) (x 1)) *
        (sineMode1D L (m 2) (x 2) * sineMode1D L (m' 2) (x 2)) := by
    funext x; unfold sineMode3D; rw [Fin.prod_univ_three, Fin.prod_univ_three]; ring
  rw [hsep, integral_boxSetND_sep3_pd hL
    (f0 := fun t => sineMode1D L (m 0) t * sineMode1D L (m' 0) t)
    (f1 := fun t => sineMode1D L (m 1) t * sineMode1D L (m' 1) t)
    (f2 := fun t => sineMode1D L (m 2) t * sineMode1D L (m' 2) t),
    integral_sineMode1D_mul hL, integral_sineMode1D_mul hL, integral_sineMode1D_mul hL]
  by_cases hm : m = m'
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have hex : ∃ j : Fin 3, m j ≠ m' j := by
      by_contra hall; push Not at hall; exact hm (funext hall)
    obtain ⟨j, hj⟩ := hex
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue] at hj; simp [hj]
    · simp only [Fin.mk_one, Fin.isValue] at hj; simp [hj]
    · simp only [Fin.reduceFinMk, Fin.isValue] at hj; simp [hj]

/-- Complex `L²(μBox3 L)` embedding of the 3D Dirichlet sine eigenfunction `sineMode3D L m`. -/
noncomputable def sineModeLp (L : ℝ) (m : Fin 3 → ℕ) : Lp ℂ 2 (μBox3 L) :=
  (memLp_two_μBox3_of_continuous L
    (Complex.continuous_ofReal.comp (contDiff_sineMode3D L m).continuous)).toLp
      (fun x => (sineMode3D L m x : ℂ))

lemma orthonormal_sineModeLp {L : ℝ} (hL : 0 < L) :
    Orthonormal ℂ (sineModeLp L) := by
  rw [orthonormal_iff_ite]
  intro m m'
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x => inner ℂ ((sineModeLp L m : R3 → ℂ) x) ((sineModeLp L m' : R3 → ℂ) x)) =ᵐ[
      μBox3 L] fun x => ((sineMode3D L m x * sineMode3D L m' x : ℝ) : ℂ) := by
    filter_upwards [(memLp_two_μBox3_of_continuous L
        (Complex.continuous_ofReal.comp (contDiff_sineMode3D L m).continuous)).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L
        (Complex.continuous_ofReal.comp (contDiff_sineMode3D L m').continuous)).coeFn_toLp]
      with x h1 h2
    have hm1 : (sineModeLp L m : R3 → ℂ) x = (sineMode3D L m x : ℂ) := h1
    have hm2 : (sineModeLp L m' : R3 → ℂ) x = (sineMode3D L m' x : ℂ) := h2
    rw [hm1, hm2]
    simp [RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  rw [integral_congr_ae hae, integral_complex_ofReal, integral_sineMode3D_mul hL]
  by_cases h : m = m' <;> simp [h]

/-- **Completeness of the 3D Dirichlet Sine Eigenbasis in `L²(Q_L)` (via 3D 8-Octant Odd Reflection
to `UnitAddTorus.mFourierBasis`):**
If `h ∈ L²(μBox3 L)` is orthogonal to every 3D Dirichlet sine eigenfunction `sineModeLp L m`,
then `h = 0` in `L²(μBox3 L)`! -/
theorem sineModeLp_complete_L2 {L : ℝ} (hL : 0 < L) :
    (Submodule.span ℂ (Set.range (sineModeLp L)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro h hh
  have horth : ∀ m : Fin 3 → ℕ,
      ∫ x in boxSetND b3 L, ((sineMode3D L m x : ℝ) : ℂ) * (h : R3 → ℂ) x = 0 := fun m => by
    have h0 := hh (sineModeLp L m) (Submodule.subset_span ⟨m, rfl⟩)
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L
        (Complex.continuous_ofReal.comp (contDiff_sineMode3D L m).continuous)).coeFn_toLp]
      with x hx
    have hm1 : (sineModeLp L m : R3 → ℂ) x = (sineMode3D L m x : ℂ) := hx
    rw [hm1]
    simp [RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  let J : Set ℝ := Set.Ioc (0 : ℝ) (1 / 2)
  let Jneg : Set ℝ := Set.Ioc (-1 / 2 : ℝ) 0
  let I : Set ℝ := Set.Ioc (-1 / 2 : ℝ) (1 / 2)
  let K : Set ℝ := Set.Ioc (-L / 2) (L / 2)
  have hI_eq : I = Jneg ∪ J := (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hJ_disj : Disjoint Jneg J := Set.Ioc_disjoint_Ioc_of_le le_rfl
  let h0 : R3 → ℂ := (boxSetND b3 L).indicator (h : R3 → ℂ)
  let aff : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (2 * L * p.1 - L / 2, 2 * L * p.2.1 - L / 2, 2 * L * p.2.2 - L / 2)
  let g : ℝ × ℝ × ℝ → ℂ := fun p => h0 (eBox3 (aff p))
  let sgn : ℝ → ℂ := fun t => ((if t < 0 then (-1 : ℝ) else 1 : ℝ) : ℂ)
  let G : ℝ × ℝ × ℝ → ℂ := fun p =>
    sgn p.1 * sgn p.2.1 * sgn p.2.2 * g (|p.1|, |p.2.1|, |p.2.2|)
  have haff_map : Measure.map aff
        ((volume : Measure (ℝ × ℝ × ℝ)).restrict (J ×ˢ (J ×ˢ J))) =
      ENNReal.ofReal ((2 * L)⁻¹ ^ 3) •
        (volume : Measure (ℝ × ℝ × ℝ)).restrict (K ×ˢ (K ×ˢ K)) := by
    have h1d : Measure.map (fun y : ℝ => 2 * L * y - L / 2) ((volume : Measure ℝ).restrict J) =
        ENNReal.ofReal (2 * L)⁻¹ • (volume : Measure ℝ).restrict K := by
      have h2L : (0 : ℝ) < 2 * L := by positivity
      have hm1 : MeasurePreserving (fun x : ℝ => x - L / 2) volume volume :=
        measurePreserving_sub_right volume (L / 2)
      have hsc : Measure.map (fun y : ℝ => 2 * L * y) volume =
          ENNReal.ofReal (2 * L)⁻¹ • (volume : Measure ℝ) := by
        rw [Real.map_volume_mul_left h2L.ne', abs_of_pos (inv_pos.mpr h2L)]
      have hpre : (fun y : ℝ => 2 * L * y - L / 2) ⁻¹' K = J := by
        ext y; simp only [Set.mem_preimage, K, J, Set.mem_Ioc]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith
      rw [← hpre, ← Measure.restrict_map (f := fun y : ℝ => 2 * L * y - L / 2)
        (by fun_prop) measurableSet_Ioc]
      have hcomp : Measure.map (fun y : ℝ => 2 * L * y - L / 2) volume =
          ENNReal.ofReal (2 * L)⁻¹ • (volume : Measure ℝ) := by
        have h1 : (fun y : ℝ => 2 * L * y - L / 2) =
            (fun x : ℝ => x - L / 2) ∘ (fun y : ℝ => 2 * L * y) := rfl
        rw [h1, ← Measure.map_map (by fun_prop : Measurable fun x : ℝ => x - L / 2)
          (by fun_prop : Measurable fun y : ℝ => 2 * L * y), hsc,
          Measure.map_smul _ (by fun_prop), hm1.map_eq]
      rw [hcomp, Measure.restrict_smul]
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod,
      ← Measure.prod_restrict, ← Measure.prod_restrict,
      ← Measure.prod_restrict, ← Measure.prod_restrict]
    have hprod2 := (Measure.map_prod_map ((volume : Measure ℝ).restrict J)
      ((volume : Measure ℝ).restrict J)
      (f := fun y : ℝ => 2 * L * y - L / 2) (g := fun y : ℝ => 2 * L * y - L / 2)
      (by fun_prop) (by fun_prop)).symm
    have hprod3 := (Measure.map_prod_map ((volume : Measure ℝ).restrict J)
      (((volume : Measure ℝ).restrict J).prod ((volume : Measure ℝ).restrict J))
      (f := fun y : ℝ => 2 * L * y - L / 2)
      (g := Prod.map (fun y : ℝ => 2 * L * y - L / 2) (fun y : ℝ => 2 * L * y - L / 2))
      (by fun_prop) (by fun_prop)).symm
    change Measure.map (Prod.map (fun y => 2 * L * y - L / 2)
        (Prod.map (fun y => 2 * L * y - L / 2) (fun y => 2 * L * y - L / 2))) _ = _
    rw [hprod3, hprod2, h1d]
    have hfinK : IsFiniteMeasure ((volume : Measure ℝ).restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hprod_smul_right : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
        (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
        (c : ENNReal), c ≠ ⊤ → μ.prod (c • ν) = c • μ.prod ν := by
      intro α β _ _ μ ν _ _ c hc
      have : IsFiniteMeasure (c • ν) :=
        ⟨by rw [smul_apply, smul_eq_mul]
            exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top ν _)⟩
      refine Measure.ext_prod fun _ _ => ?_
      rw [Measure.prod_prod, smul_apply, smul_apply, Measure.prod_prod,
        smul_eq_mul, smul_eq_mul, mul_left_comm]
    set cK := ENNReal.ofReal (2 * L)⁻¹
    set μK := (volume : Measure ℝ).restrict K
    rw [Measure.prod_smul_left, Measure.prod_smul_left,
      hprod_smul_right (α := ℝ) (β := ℝ) μK μK cK ENNReal.ofReal_ne_top, smul_smul,
      hprod_smul_right (α := ℝ) (β := ℝ × ℝ) μK (μK.prod μK) (cK * cK)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      smul_smul]
    rw [show cK * (cK * cK) = ENNReal.ofReal ((2 * L)⁻¹ ^ 3) by
      dsimp only [cK]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring]
  have hg_memLp : MemLp g 2 ((volume : Measure (ℝ × ℝ × ℝ)).restrict (J ×ˢ (J ×ˢ J))) := by
    have hh_box : MemLp (fun q : ℝ × ℝ × ℝ => h0 (eBox3 q)) 2
        ((volume : Measure (ℝ × ℝ × ℝ)).restrict (K ×ˢ (K ×ˢ K))) := by
      have h1 : MemLp h0 2 (μBox3 L) :=
        (Lp.memLp h).ae_eq (by
          filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
          exact (Set.indicator_of_mem hx _).symm)
      rw [← preimage_eBox3_boxSetND L]
      exact h1.comp_measurePreserving
        (measurePreserving_eBox3.restrict_preimage (measurableSet_boxSetND b3 L))
    have hmap_lp : MemLp (fun q : ℝ × ℝ × ℝ => h0 (eBox3 q)) 2
        (Measure.map aff ((volume : Measure (ℝ × ℝ × ℝ)).restrict (J ×ˢ (J ×ˢ J)))) := by
      rw [haff_map]; exact hh_box.smul_measure ENNReal.ofReal_ne_top
    exact (memLp_map_measure_iff hmap_lp.aestronglyMeasurable
      (by fun_prop : Measurable aff).aemeasurable).mp hmap_lp
  let oct1 : Bool → Set ℝ := fun b => if b then J else Jneg
  let ref1 : Bool → ℝ → ℝ := fun b t => if b then t else -t
  have href1_mp : ∀ b : Bool, MeasurePreserving (ref1 b)
      ((volume : Measure ℝ).restrict J) ((volume : Measure ℝ).restrict (oct1 b)) := fun b => by
    cases b
    · simp only [oct1, ref1, Bool.false_eq_true, ↓reduceIte]
      have hneg_ae : (volume : Measure ℝ).restrict Jneg =
          Measure.map Neg.neg ((volume : Measure ℝ).restrict J) := by
        have hmap : Measure.map Neg.neg ((volume : Measure ℝ).restrict J) =
            (volume : Measure ℝ).restrict (Set.Ico (-1 / 2 : ℝ) 0) := by
          have hpre : Neg.neg ⁻¹' Set.Ico (-1 / 2 : ℝ) 0 = J := by
            ext t
            simp only [Set.mem_preimage, Set.mem_Ico, J, Set.mem_Ioc]
            constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
          rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Ico,
            Measure.map_neg_eq_self]
        rw [hmap]
        have h1 : Jneg \ Set.Ico (-1 / 2 : ℝ) 0 ⊆ {(0 : ℝ)} := by
          intro t ⟨ht1, ht2⟩
          simp only [Jneg, Set.mem_Ioc, Set.mem_Ico, not_and, not_lt] at ht1 ht2
          exact Set.mem_singleton_iff.mpr (le_antisymm ht1.2 (ht2 ht1.1.le))
        have h2 : Set.Ico (-1 / 2 : ℝ) 0 \ Jneg ⊆ {(-1 / 2 : ℝ)} := by
          intro t ⟨ht1, ht2⟩
          simp only [Jneg, Set.mem_Ioc, Set.mem_Ico, not_and, not_le] at ht1 ht2
          by_contra hne'
          linarith [ht2 (lt_of_le_of_ne ht1.1 (Ne.symm hne'))]
        exact Measure.restrict_congr_set
          (MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null h1 (by simp),
            measure_mono_null h2 (by simp)⟩)
      exact ⟨measurable_neg, hneg_ae.symm⟩
    · simp only [oct1, ref1, ↓reduceIte]; exact MeasurePreserving.id _
  let oct3 : Bool → Bool → Bool → Set (ℝ × ℝ × ℝ) := fun b0 b1 b2 =>
    oct1 b0 ×ˢ (oct1 b1 ×ˢ oct1 b2)
  let ref3 : Bool → Bool → Bool → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun b0 b1 b2 p =>
    (ref1 b0 p.1, ref1 b1 p.2.1, ref1 b2 p.2.2)
  have href3_mp : ∀ b0 b1 b2 : Bool, MeasurePreserving (ref3 b0 b1 b2)
      ((volume : Measure (ℝ × ℝ × ℝ)).restrict (J ×ˢ (J ×ˢ J)))
      ((volume : Measure (ℝ × ℝ × ℝ)).restrict (oct3 b0 b1 b2)) := fun b0 b1 b2 => by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod,
      ← Measure.prod_restrict, ← Measure.prod_restrict,
      ← Measure.prod_restrict, ← Measure.prod_restrict]
    exact (href1_mp b0).prod ((href1_mp b1).prod (href1_mp b2))
  have href3_abs : ∀ b0 b1 b2 p, p ∈ J ×ˢ (J ×ˢ J) →
      (|(ref3 b0 b1 b2 p).1|, |(ref3 b0 b1 b2 p).2.1|, |(ref3 b0 b1 b2 p).2.2|) = p := by
    intro b0 b1 b2 ⟨y0, y1, y2⟩ ⟨hy0, hy1, hy2⟩
    have h1 : ∀ (b : Bool) {t : ℝ}, 0 < t → |ref1 b t| = t := fun b {t} ht => by
      cases b <;> simp [ref1, abs_of_pos ht]
    ext <;> simp [ref3, h1 b0 hy0.1, h1 b1 hy1.1, h1 b2 hy2.1]
  have hmeas_sgn : Measurable sgn :=
    Complex.continuous_ofReal.measurable.comp
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const)
  have hG_oct : ∀ b0 b1 b2 : Bool, MemLp G 2
      ((volume : Measure (ℝ × ℝ × ℝ)).restrict (oct3 b0 b1 b2)) := fun b0 b1 b2 => by
    have hcomp_ref : MeasurePreserving (fun p : ℝ × ℝ × ℝ => (|p.1|, |p.2.1|, |p.2.2|))
        ((volume : Measure (ℝ × ℝ × ℝ)).restrict (oct3 b0 b1 b2))
        ((volume : Measure (ℝ × ℝ × ℝ)).restrict (J ×ˢ (J ×ˢ J))) := by
      refine ⟨by fun_prop, ?_⟩
      rw [← (href3_mp b0 b1 b2).map_eq,
        Measure.map_map (by fun_prop) (href3_mp b0 b1 b2).measurable]
      have hae : ((fun p : ℝ × ℝ × ℝ => (|p.1|, |p.2.1|, |p.2.2|)) ∘ ref3 b0 b1 b2) =ᵐ[
          (volume : Measure (ℝ × ℝ × ℝ)).restrict (J ×ˢ (J ×ˢ J))] id :=
        ae_restrict_of_forall_mem
          (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)) (href3_abs b0 b1 b2)
      rw [Measure.map_congr hae, Measure.map_id]
    have hcomp := hg_memLp.comp_measurePreserving hcomp_ref
    refine hcomp.norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((((hmeas_sgn.comp measurable_fst).mul
        (hmeas_sgn.comp (measurable_fst.comp measurable_snd))).mul
        (hmeas_sgn.comp (measurable_snd.comp measurable_snd))).aestronglyMeasurable).mul
        hcomp.aestronglyMeasurable
    · dsimp only [G, sgn, Function.comp_apply]
      rw [norm_mul, norm_mul, norm_mul]
      have hs1 : ∀ t : ℝ, ‖((if t < 0 then (-1 : ℝ) else 1 : ℝ) : ℂ)‖ = 1 := fun t => by
        split_ifs <;> simp
      rw [hs1, hs1, hs1, one_mul, one_mul, one_mul]
  have hG_memLp : MemLp G 2 ((volume : Measure (ℝ × ℝ × ℝ)).restrict (I ×ˢ (I ×ˢ I))) := by
    have h2 : ∀ b0 b1 : Bool, MemLp G 2
        ((volume : Measure (ℝ × ℝ × ℝ)).restrict (oct1 b0 ×ˢ (oct1 b1 ×ˢ I))) := fun b0 b1 => by
      rw [show oct1 b0 ×ˢ (oct1 b1 ×ˢ I) = oct3 b0 b1 false ∪ oct3 b0 b1 true by
        ext ⟨a, b, c⟩; simp only [oct3, oct1, Bool.false_eq_true, ↓reduceIte, hI_eq, Set.mem_prod,
          Set.mem_union]; tauto]
      exact ((hG_oct b0 b1 false).add_measure (hG_oct b0 b1 true)).mono_measure
        (Measure.restrict_union_le _ _)
    have h1 : ∀ b0 : Bool, MemLp G 2
        ((volume : Measure (ℝ × ℝ × ℝ)).restrict (oct1 b0 ×ˢ (I ×ˢ I))) := fun b0 => by
      rw [show oct1 b0 ×ˢ (I ×ˢ I) =
          (oct1 b0 ×ˢ (oct1 false ×ˢ I)) ∪ (oct1 b0 ×ˢ (oct1 true ×ˢ I)) by
        ext ⟨a, b, c⟩; simp only [oct1, Bool.false_eq_true, ↓reduceIte, hI_eq, Set.mem_prod,
          Set.mem_union]; tauto]
      exact ((h2 b0 false).add_measure (h2 b0 true)).mono_measure (Measure.restrict_union_le _ _)
    rw [show I ×ˢ (I ×ˢ I) = (oct1 false ×ˢ (I ×ˢ I)) ∪ (oct1 true ×ˢ (I ×ˢ I)) by
      ext ⟨a, b, c⟩; simp only [oct1, Bool.false_eq_true, ↓reduceIte, hI_eq, Set.mem_prod,
        Set.mem_union]; tauto]
    exact ((h1 false).add_measure (h1 true)).mono_measure (Measure.restrict_union_le _ _)
  let b0 : Fin 3 → ℝ := fun _ => (-1 / 2 : ℝ)
  let eqTor : UnitAddTorus (Fin 3) → ℝ × ℝ × ℝ := fun τ => eBox3.symm (torusToBoxND b3 1 τ)
  have heqTor_meas : Measurable eqTor :=
    eBox3.symm.measurable.comp (measurable_torusToBoxND b3 1)
  have heqTor_coord : ∀ τ : UnitAddTorus (Fin 3),
      eqTor τ = ((UnitAddTorus.measurableEquivPiIoc b0 τ).1 0,
        (UnitAddTorus.measurableEquivPiIoc b0 τ).1 1,
        (UnitAddTorus.measurableEquivPiIoc b0 τ).1 2) := fun τ => by
    have hcoord : ∀ j : Fin 3, torusToBoxND b3 1 τ j =
        (UnitAddTorus.measurableEquivPiIoc b0 τ).1 j := fun j => by
      have h2 : ⟪b3 j, torusToBoxND b3 1 τ⟫ = torusToBoxND b3 1 τ j := by
        simp [b3, EuclideanSpace.inner_single_left]
      rw [← h2]; unfold torusToBoxND
      rw [← b3.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]; simp [b0]
    dsimp only [eqTor]
    change (torusToBoxND b3 1 τ 0, torusToBoxND b3 1 τ 1, torusToBoxND b3 1 τ 2) = _
    rw [hcoord 0, hcoord 1, hcoord 2]
  have heqTor_mp : MeasurePreserving eqTor (torusMeasureND 3)
      ((volume : Measure (ℝ × ℝ × ℝ)).restrict (I ×ˢ (I ×ˢ I))) := by
    refine ⟨heqTor_meas, ?_⟩
    have hmap1 := map_torusToBoxND_eq b3 (L := 1) one_pos
    simp only [one_pow, inv_one, ENNReal.ofReal_one, one_smul] at hmap1
    change Measure.map (eBox3.symm ∘ torusToBoxND b3 1) (torusMeasureND 3) = _
    rw [← Measure.map_map eBox3.symm.measurable (measurable_torusToBoxND b3 1), hmap1]
    have hpre : eBox3.symm ⁻¹' (I ×ˢ (I ×ˢ I)) = boxSetND b3 1 := by
      have h1 := preimage_eBox3_boxSetND 1
      have hI1 : Set.Ioc (-(1 : ℝ) / 2) (1 / 2) = I := rfl
      rw [hI1] at h1
      ext x
      simp only [Set.mem_preimage]
      rw [← h1, Set.mem_preimage, eBox3.apply_symm_apply]
    rw [← hpre, ← Measure.restrict_map eBox3.symm.measurable
      (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)),
      measurePreserving_eBox3.symm.map_eq]
  have hG_torus_memLp : MemLp (fun τ => G (eqTor τ)) 2 (torusMeasureND 3) :=
    hG_memLp.comp_measurePreserving heqTor_mp
  let G_tor : L2TorusND 3 := hG_torus_memLp.toLp (fun τ => G (eqTor τ))
  have hoct_sub : ∀ b0 b1 b2 : Bool, oct3 b0 b1 b2 ⊆ I ×ˢ (I ×ˢ I) := fun b0 b1 b2 => by
    have h1 : ∀ b : Bool, oct1 b ⊆ I := fun b => by
      cases b <;> simp only [oct1, Bool.false_eq_true, ↓reduceIte, hI_eq]
      · exact Set.subset_union_left
      · exact Set.subset_union_right
    exact Set.prod_mono (h1 b0) (Set.prod_mono (h1 b1) (h1 b2))
  have hoct_meas : ∀ b : Bool, MeasurableSet (oct1 b) := fun b => by
    cases b <;> exact measurableSet_Ioc
  have hG_four_zero : ∀ k : Fin 3 → ℤ,
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_tor k = 0 := fun k => by
    rw [HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis, MeasureTheory.L2.inner_def]
    let E_k : ℝ × ℝ × ℝ → ℂ := fun p =>
      Complex.exp (-2 * Real.pi * Complex.I * (k 0 : ℂ) * (p.1 : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (k 1 : ℂ) * (p.2.1 : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (k 2 : ℂ) * (p.2.2 : ℂ))
    have hae : (fun τ => inner ℂ ((UnitAddTorus.mFourierLp (d := Fin 3) 2 k :
          UnitAddTorus (Fin 3) → ℂ) τ) ((G_tor : UnitAddTorus (Fin 3) → ℂ) τ)) =ᵐ[torusMeasureND 3]
        fun τ => E_k (eqTor τ) * G (eqTor τ) := by
      filter_upwards [UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 k,
        hG_torus_memLp.coeFn_toLp] with τ h1 h2
      have hm1 : (UnitAddTorus.mFourierLp (d := Fin 3) 2 k : UnitAddTorus (Fin 3) → ℂ) τ =
          UnitAddTorus.mFourier k τ := h1
      have hm2 : (G_tor : UnitAddTorus (Fin 3) → ℂ) τ = G (eqTor τ) := h2
      rw [hm1, hm2, RCLike.inner_apply, mul_comm]; dsimp only [E_k]
      congr 1
      have hτ : (fun j : Fin 3 => (((UnitAddTorus.measurableEquivPiIoc b0 τ).1 j : ℝ) :
          UnitAddCircle)) = τ := by
        simpa only [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] using
          (UnitAddTorus.measurableEquivPiIoc b0).symm_apply_apply τ
      conv_lhs => rw [← hτ]
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
        Fin.prod_univ_three, map_mul, ← Complex.exp_conj, heqTor_coord τ]
      congr 1
      · congr 1
        · congr 1; simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        · congr 1; simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      · congr 1; simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    have hE_norm : ∀ p : ℝ × ℝ × ℝ, ‖E_k p‖ = 1 := fun p => by
      dsimp only [E_k]; rw [norm_mul, norm_mul]
      have h1 : ∀ (n : ℤ) (t : ℝ),
          ‖Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖ = 1 := fun n t => by
        rw [show -2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) =
          ((-2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [h1, h1, h1, one_mul, one_mul]
    have hE_cont : Continuous E_k := by dsimp only [E_k]; fun_prop
    have hEG_int : IntegrableOn (fun p => E_k p * G p) (I ×ˢ (I ×ˢ I)) volume := by
      have : IsFiniteMeasure ((volume : Measure (ℝ × ℝ × ℝ)).restrict (I ×ˢ (I ×ˢ I))) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.volume_eq_prod,
          Measure.prod_prod, Measure.prod_prod, Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      have hGi := hG_memLp.integrable one_le_two
      refine hGi.norm.mono' (hE_cont.aestronglyMeasurable.mul hGi.aestronglyMeasurable)
        (Eventually.of_forall fun p => by rw [norm_mul, hE_norm p, one_mul])
    have himap_EG : ∫ τ, E_k (eqTor τ) * G (eqTor τ) ∂(torusMeasureND 3) =
        ∫ p in I ×ˢ (I ×ˢ I), E_k p * G p := by
      rw [← heqTor_mp.map_eq, integral_map heqTor_meas.aemeasurable
        (by rw [heqTor_mp.map_eq]; exact hEG_int.aestronglyMeasurable)]
    change ∫ τ, inner ℂ ((UnitAddTorus.mFourierLp (d := Fin 3) 2 k :
          UnitAddTorus (Fin 3) → ℂ) τ) ((G_tor : UnitAddTorus (Fin 3) → ℂ) τ)
        ∂(torusMeasureND 3) = 0
    rw [integral_congr_ae hae, himap_EG]
    have hsum8 : ∫ p in I ×ˢ (I ×ˢ I), E_k p * G p =
        ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∫ p in oct3 b0 b1 b2, E_k p * G p := by
      have hs_inner : ∀ b0 b1 : Bool, ∫ p in oct1 b0 ×ˢ (oct1 b1 ×ˢ I), E_k p * G p =
          ∑ b2 : Bool, ∫ p in oct3 b0 b1 b2, E_k p * G p := fun b0 b1 => by
        rw [show oct1 b0 ×ˢ (oct1 b1 ×ˢ I) = oct3 b0 b1 false ∪ oct3 b0 b1 true by
          ext ⟨a, b, c⟩; simp only [oct3, oct1, Bool.false_eq_true, ↓reduceIte, hI_eq, Set.mem_prod,
            Set.mem_union]; tauto]
        have hdisj : Disjoint (oct3 b0 b1 false) (oct3 b0 b1 true) :=
          Set.disjoint_left.mpr fun p hp1 hp2 => Set.disjoint_left.mp hJ_disj hp1.2.2 hp2.2.2
        rw [setIntegral_union hdisj
          ((hoct_meas b0).prod ((hoct_meas b1).prod measurableSet_Ioc))
          (hEG_int.mono_set (hoct_sub b0 b1 false))
          (hEG_int.mono_set (hoct_sub b0 b1 true)), Fintype.sum_bool, add_comm]
      have hs_mid : ∀ b0 : Bool, ∫ p in oct1 b0 ×ˢ (I ×ˢ I), E_k p * G p =
          ∑ b1 : Bool, ∑ b2 : Bool, ∫ p in oct3 b0 b1 b2, E_k p * G p := fun b0 => by
        have hsub_f : oct1 b0 ×ˢ (Jneg ×ˢ I) ⊆ I ×ˢ (I ×ˢ I) := by
          rw [hI_eq]; exact Set.prod_mono
            (by cases b0 <;> [exact Set.subset_union_left; exact Set.subset_union_right])
            (Set.prod_mono Set.subset_union_left Set.Subset.rfl)
        have hsub_t : oct1 b0 ×ˢ (J ×ˢ I) ⊆ I ×ˢ (I ×ˢ I) := by
          rw [hI_eq]; exact Set.prod_mono
            (by cases b0 <;> [exact Set.subset_union_left; exact Set.subset_union_right])
            (Set.prod_mono Set.subset_union_right Set.Subset.rfl)
        rw [show oct1 b0 ×ˢ (I ×ˢ I) = oct1 b0 ×ˢ (Jneg ×ˢ I) ∪ oct1 b0 ×ˢ (J ×ˢ I) by
          ext ⟨a, b, c⟩; simp only [hI_eq, Set.mem_prod, Set.mem_union]; tauto]
        have hdisj : Disjoint (oct1 b0 ×ˢ (Jneg ×ˢ I)) (oct1 b0 ×ˢ (J ×ˢ I)) :=
          Set.disjoint_left.mpr fun p hp1 hp2 => Set.disjoint_left.mp hJ_disj hp1.2.1 hp2.2.1
        rw [setIntegral_union hdisj
          ((hoct_meas b0).prod (measurableSet_Ioc.prod measurableSet_Ioc))
          (hEG_int.mono_set hsub_f) (hEG_int.mono_set hsub_t)]
        have hf := hs_inner b0 false; have ht := hs_inner b0 true
        simp only [oct1, Bool.false_eq_true, ↓reduceIte] at hf ht
        rw [hf, ht]; conv_rhs => rw [Fintype.sum_bool]
        rw [add_comm]
      have hsub_f : Jneg ×ˢ (I ×ˢ I) ⊆ I ×ˢ (I ×ˢ I) :=
        Set.prod_mono (by rw [hI_eq]; exact Set.subset_union_left) Set.Subset.rfl
      have hsub_t : J ×ˢ (I ×ˢ I) ⊆ I ×ˢ (I ×ˢ I) :=
        Set.prod_mono (by rw [hI_eq]; exact Set.subset_union_right) Set.Subset.rfl
      rw [show I ×ˢ (I ×ˢ I) = Jneg ×ˢ (I ×ˢ I) ∪ J ×ˢ (I ×ˢ I) by
        ext ⟨a, b, c⟩; simp only [hI_eq, Set.mem_prod, Set.mem_union]; tauto]
      have hdisj : Disjoint (Jneg ×ˢ (I ×ˢ I)) (J ×ˢ (I ×ˢ I)) :=
        Set.disjoint_left.mpr fun p hp1 hp2 => Set.disjoint_left.mp hJ_disj hp1.1 hp2.1
      rw [setIntegral_union hdisj
        (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
        (hEG_int.mono_set hsub_f) (hEG_int.mono_set hsub_t)]
      have hf := hs_mid false; have ht := hs_mid true
      simp only [oct1, Bool.false_eq_true, ↓reduceIte] at hf ht
      rw [hf, ht]; conv_rhs => rw [Fintype.sum_bool]
      rw [add_comm]
    rw [hsum8]
    have hterm_oct : ∀ b0 b1 b2 : Bool,
        ∫ p in oct3 b0 b1 b2, E_k p * G p =
          ∫ p in J ×ˢ (J ×ˢ J), E_k (ref3 b0 b1 b2 p) * G (ref3 b0 b1 b2 p) := fun b0 b1 b2 => by
      have hm := (href3_mp b0 b1 b2).map_eq
      change ∫ p, E_k p * G p ∂((volume : Measure (ℝ × ℝ × ℝ)).restrict (oct3 b0 b1 b2)) = _
      rw [← hm, integral_map (href3_mp b0 b1 b2).measurable.aemeasurable
        (by rw [hm]; exact (hEG_int.mono_set (hoct_sub b0 b1 b2)).aestronglyMeasurable)]
    have hint_oct : ∀ b0 b1 b2 : Bool, IntegrableOn
        (fun p => E_k (ref3 b0 b1 b2 p) * G (ref3 b0 b1 b2 p)) (J ×ˢ (J ×ˢ J)) volume :=
      fun b0 b1 b2 => (href3_mp b0 b1 b2).integrable_comp_of_integrable
        (hEG_int.mono_set (hoct_sub b0 b1 b2))
    simp_rw [hterm_oct]
    have hsum_int :
        (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
          ∫ p in J ×ˢ (J ×ˢ J), E_k (ref3 b0 b1 b2 p) * G (ref3 b0 b1 b2 p)) =
        ∫ p in J ×ˢ (J ×ˢ J),
          ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, E_k (ref3 b0 b1 b2 p) * G (ref3 b0 b1 b2 p) := by
      have h2 : ∀ b0 b1 : Bool,
          (∑ b2 : Bool, ∫ p in J ×ˢ (J ×ˢ J), E_k (ref3 b0 b1 b2 p) * G (ref3 b0 b1 b2 p)) =
          ∫ p in J ×ˢ (J ×ˢ J), ∑ b2 : Bool, E_k (ref3 b0 b1 b2 p) * G (ref3 b0 b1 b2 p) :=
        fun b0 b1 => (integral_finsetSum _ fun b2 _ => hint_oct b0 b1 b2).symm
      have h1 : ∀ b0 : Bool,
          (∑ b1 : Bool, ∫ p in J ×ˢ (J ×ˢ J),
            ∑ b2 : Bool, E_k (ref3 b0 b1 b2 p) * G (ref3 b0 b1 b2 p)) =
          ∫ p in J ×ˢ (J ×ˢ J),
            ∑ b1 : Bool, ∑ b2 : Bool, E_k (ref3 b0 b1 b2 p) * G (ref3 b0 b1 b2 p) :=
        fun b0 => (integral_finsetSum _ fun b1 _ =>
          integrable_finsetSum _ fun b2 _ => hint_oct b0 b1 b2).symm
      simp_rw [h2, h1]
      exact (integral_finsetSum _ fun b0 _ =>
        integrable_finsetSum _ fun b1 _ =>
          integrable_finsetSum _ fun b2 _ => hint_oct b0 b1 b2).symm
    rw [hsum_int]
    have hfact_sin : ∀ p ∈ J ×ˢ (J ×ˢ J),
        (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, E_k (ref3 b0 b1 b2 p) * G (ref3 b0 b1 b2 p)) =
        (-2 * Complex.I) ^ 3 *
          (((Real.sin (2 * Real.pi * (k 0 : ℝ) * p.1) : ℝ) : ℂ) *
           ((Real.sin (2 * Real.pi * (k 1 : ℝ) * p.2.1) : ℝ) : ℂ) *
           ((Real.sin (2 * Real.pi * (k 2 : ℝ) * p.2.2) : ℝ) : ℂ)) * g p := fun p hp => by
      have hsgn_pos : ∀ {t : ℝ}, 0 < t → sgn t = 1 := fun ht => by
        simp [sgn, not_lt.mpr ht.le]
      have hsgn_neg : ∀ {t : ℝ}, 0 < t → sgn (-t) = -1 := fun ht => by
        simp [sgn, neg_lt_zero.mpr ht]
      have hterm_eq : ∀ b0 b1 b2 : Bool,
          E_k (ref3 b0 b1 b2 p) * G (ref3 b0 b1 b2 p) =
            ((if b0 then Complex.exp (-2 * Real.pi * Complex.I * (k 0 : ℂ) * (p.1 : ℂ))
              else -Complex.exp (2 * Real.pi * Complex.I * (k 0 : ℂ) * (p.1 : ℂ))) *
             (if b1 then Complex.exp (-2 * Real.pi * Complex.I * (k 1 : ℂ) * (p.2.1 : ℂ))
              else -Complex.exp (2 * Real.pi * Complex.I * (k 1 : ℂ) * (p.2.1 : ℂ))) *
             (if b2 then Complex.exp (-2 * Real.pi * Complex.I * (k 2 : ℂ) * (p.2.2 : ℂ))
              else -Complex.exp (2 * Real.pi * Complex.I * (k 2 : ℂ) * (p.2.2 : ℂ)))) * g p := by
        intro b0 b1 b2
        have habs := href3_abs b0 b1 b2 p hp
        dsimp only [E_k, G, ref3]
        rw [show (|ref1 b0 p.1|, |ref1 b1 p.2.1|, |ref1 b2 p.2.2|) = p from habs]
        have hf : ∀ (n : ℤ) (b : Bool) {t : ℝ}, 0 < t →
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (ref1 b t : ℂ)) * sgn (ref1 b t) =
              if b then Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))
              else -Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) :=
            fun n b {t} ht => by
          cases b
          · simp only [ref1, Bool.false_eq_true, ↓reduceIte, hsgn_neg ht, Complex.ofReal_neg,
              mul_neg_one]
            congr 2; ring
          · simp only [ref1, ↓reduceIte, hsgn_pos ht, mul_one]
        have f0 := hf (k 0) b0 hp.1.1; have f1 := hf (k 1) b1 hp.2.1.1
        have f2 := hf (k 2) b2 hp.2.2.1
        calc _ = (Complex.exp (-2 * Real.pi * Complex.I * (k 0 : ℂ) * (ref1 b0 p.1 : ℂ)) *
                  sgn (ref1 b0 p.1)) *
                 (Complex.exp (-2 * Real.pi * Complex.I * (k 1 : ℂ) * (ref1 b1 p.2.1 : ℂ)) *
                  sgn (ref1 b1 p.2.1)) *
                 (Complex.exp (-2 * Real.pi * Complex.I * (k 2 : ℂ) * (ref1 b2 p.2.2 : ℂ)) *
                  sgn (ref1 b2 p.2.2)) * g p := by ring
          _ = _ := by rw [f0, f1, f2]
      simp_rw [hterm_eq]
      have h1d_sin : ∀ (n : ℤ) (t : ℝ),
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) +
            (-Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))) =
          (-2 * Complex.I) * ((Real.sin (2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ) := fun n t => by
        rw [Complex.ofReal_sin, Complex.sin]
        have h1 : (((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ)) * Complex.I =
            2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) := by push_cast; ring
        have h2 : -(((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ)) * Complex.I =
            -2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ) := by push_cast; ring
        rw [h1, h2]
        have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
        field_simp [h2I]; rw [Complex.I_sq]; ring
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      have s0 := h1d_sin (k 0) p.1; have s1 := h1d_sin (k 1) p.2.1; have s2 := h1d_sin (k 2) p.2.2
      linear_combination
        (Complex.exp (-2 * Real.pi * Complex.I * (k 1 : ℂ) * (p.2.1 : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (k 1 : ℂ) * (p.2.1 : ℂ))) *
        (Complex.exp (-2 * Real.pi * Complex.I * (k 2 : ℂ) * (p.2.2 : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (k 2 : ℂ) * (p.2.2 : ℂ))) * g p * s0 +
        (-2 * Complex.I) * ((Real.sin (2 * Real.pi * (k 0 : ℝ) * p.1) : ℝ) : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (k 2 : ℂ) * (p.2.2 : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (k 2 : ℂ) * (p.2.2 : ℂ))) * g p * s1 +
        (-2 * Complex.I) ^ 2 * ((Real.sin (2 * Real.pi * (k 0 : ℝ) * p.1) : ℝ) : ℂ) *
          ((Real.sin (2 * Real.pi * (k 1 : ℝ) * p.2.1) : ℝ) : ℂ) * g p * s2
    rw [setIntegral_congr_fun
      (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)) hfact_sin]
    by_cases hz : k 0 = 0 ∨ k 1 = 0 ∨ k 2 = 0
    · refine setIntegral_eq_zero_of_forall_eq_zero fun p _ => ?_
      rcases hz with h0' | h1' | h2'
      · simp [h0']
      · simp [h1']
      · simp [h2']
    · push Not at hz
      obtain ⟨hk0, hk1, hk2⟩ := hz
      let m : Fin 3 → ℕ := fun j => (k j).natAbs - 1
      let sgK : Fin 3 → ℝ := fun j => if 0 < k j then 1 else -1
      have hsin_mode : ∀ (j : Fin 3) (y : ℝ),
          Real.sin (2 * Real.pi * (k j : ℝ) * y) =
            sgK j * Real.sqrt (L / 2) * sineMode1D L (m j) (2 * L * y - L / 2) := fun j y => by
        have hkn : k j ≠ 0 := by fin_cases j <;> assumption
        have hm1 : ((m j : ℝ) + 1) = ((k j).natAbs : ℝ) := by
          dsimp only [m]
          have := Nat.sub_add_cancel (Int.natAbs_pos.mpr hkn); exact_mod_cast this
        have harg : Real.pi * ((m j : ℝ) + 1) / L * ((2 * L * y - L / 2) + L / 2) =
            2 * Real.pi * ((k j).natAbs : ℝ) * y := by
          rw [hm1]; field_simp [hL.ne']; ring
        have hsq : Real.sqrt (L / 2) * Real.sqrt (2 / L) = 1 := by
          rw [← Real.sqrt_mul (by positivity), show L / 2 * (2 / L) = 1 by field_simp [hL.ne'],
            Real.sqrt_one]
        unfold sineMode1D
        rw [harg, ← mul_assoc, mul_assoc (sgK j), hsq, mul_one]
        dsimp only [sgK]
        split_ifs with hpos
        · have habs : ((k j).natAbs : ℝ) = (k j : ℝ) := by
            rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos.le]
          rw [habs, one_mul]
        · have hneg : k j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hkn
          have habs : ((k j).natAbs : ℝ) = -(k j : ℝ) := by
            rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg.le, Int.cast_neg]
          rw [habs, show 2 * Real.pi * -(k j : ℝ) * y = -(2 * Real.pi * (k j : ℝ) * y) by ring,
            Real.sin_neg]; ring
      let C_k : ℂ := (-2 * Complex.I) ^ 3 *
        (((sgK 0 * sgK 1 * sgK 2 * Real.sqrt (L / 2) ^ 3 : ℝ) : ℂ))
      have hrew : ∀ p : ℝ × ℝ × ℝ,
          (-2 * Complex.I) ^ 3 *
            (((Real.sin (2 * Real.pi * (k 0 : ℝ) * p.1) : ℝ) : ℂ) *
             ((Real.sin (2 * Real.pi * (k 1 : ℝ) * p.2.1) : ℝ) : ℂ) *
             ((Real.sin (2 * Real.pi * (k 2 : ℝ) * p.2.2) : ℝ) : ℂ)) * g p =
          C_k * (((sineMode3D L m (eBox3 (aff p)) : ℝ) : ℂ) * h0 (eBox3 (aff p))) := fun p => by
        rw [hsin_mode 0 p.1, hsin_mode 1 p.2.1, hsin_mode 2 p.2.2]
        have h3d : sineMode3D L m (eBox3 (aff p)) =
            sineMode1D L (m 0) (2 * L * p.1 - L / 2) *
            sineMode1D L (m 1) (2 * L * p.2.1 - L / 2) *
            sineMode1D L (m 2) (2 * L * p.2.2 - L / 2) := by
          unfold sineMode3D; rw [Fin.prod_univ_three]; rfl
        rw [h3d]; dsimp only [C_k, g]; push_cast; ring
      simp_rw [hrew, integral_const_mul]
      have hchange : ∫ p in J ×ˢ (J ×ˢ J),
            ((sineMode3D L m (eBox3 (aff p)) : ℝ) : ℂ) * h0 (eBox3 (aff p)) =
          (((2 * L)⁻¹ ^ 3 : ℝ) : ℂ) *
            ∫ x in boxSetND b3 L, ((sineMode3D L m x : ℝ) : ℂ) * (h : R3 → ℂ) x := by
        have hsm_box : AEStronglyMeasurable
            (fun q : ℝ × ℝ × ℝ => ((sineMode3D L m (eBox3 q) : ℝ) : ℂ) * h0 (eBox3 q))
            ((volume : Measure (ℝ × ℝ × ℝ)).restrict (K ×ˢ (K ×ˢ K))) := by
          have hh_lp : MemLp (fun q : ℝ × ℝ × ℝ => h0 (eBox3 q)) 2
              ((volume : Measure (ℝ × ℝ × ℝ)).restrict (K ×ˢ (K ×ˢ K))) := by
            have h1 : MemLp h0 2 (μBox3 L) :=
              (Lp.memLp h).ae_eq (by
                filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
                exact (Set.indicator_of_mem hx _).symm)
            rw [← preimage_eBox3_boxSetND L]
            exact h1.comp_measurePreserving
              (measurePreserving_eBox3.restrict_preimage (measurableSet_boxSetND b3 L))
          exact ((Complex.continuous_ofReal.comp
            (contDiff_sineMode3D L m).continuous).measurable.comp eBox3.measurable
            |>.aestronglyMeasurable).mul hh_lp.aestronglyMeasurable
        have himap := (integral_map (by fun_prop : Measurable aff).aemeasurable
          (by rw [haff_map]; exact hsm_box.smul_measure _)).symm
        change ∫ p, ((sineMode3D L m (eBox3 (aff p)) : ℝ) : ℂ) * h0 (eBox3 (aff p))
            ∂((volume : Measure (ℝ × ℝ × ℝ)).restrict (J ×ˢ (J ×ˢ J))) = _
        rw [himap, haff_map, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
          Complex.real_smul]
        congr 1
        rw [← preimage_eBox3_boxSetND L,
          measurePreserving_eBox3.setIntegral_preimage_emb eBox3.measurableEmbedding
            (g := fun x => ((sineMode3D L m x : ℝ) : ℂ) * h0 x)]
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_
        dsimp only [h0]; rw [Set.indicator_of_mem hx]
      rw [hchange, horth m, mul_zero, mul_zero]
  have hG_tor_zero : G_tor = 0 := by
    apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
    ext k; rw [map_zero]; exact hG_four_zero k
  have hG_int_zero : ∫ p in I ×ˢ (I ×ˢ I), ‖G p‖ ^ 2 = 0 := by
    have h0' : ∫ τ, ‖G (eqTor τ)‖ ^ 2 ∂(torusMeasureND 3) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hG_torus_memLp.coeFn_toLp, Lp.ext_iff.mp hG_tor_zero,
        Lp.coeFn_zero ℂ 2 (torusMeasureND 3)] with τ h1 h2 h3
      have hG0 : G (eqTor τ) = 0 := by rw [← h1, h2, h3]; rfl
      change ‖G (eqTor τ)‖ ^ 2 = 0
      rw [hG0, norm_zero, zero_pow two_ne_zero]
    change ∫ p, ‖G p‖ ^ 2 ∂((volume : Measure (ℝ × ℝ × ℝ)).restrict (I ×ˢ (I ×ˢ I))) = 0
    rw [← heqTor_mp.map_eq, integral_map heqTor_meas.aemeasurable
      (by rw [heqTor_mp.map_eq]; exact hG_memLp.norm.integrable_sq.aestronglyMeasurable), h0']
  have hg_int_zero : ∫ p in J ×ˢ (J ×ˢ J), ‖g p‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ∫ p in J ×ˢ (J ×ˢ J), ‖G p‖ ^ 2 :=
      setIntegral_nonneg (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
        fun _ _ => sq_nonneg _
    have hle : ∫ p in J ×ˢ (J ×ˢ J), ‖G p‖ ^ 2 ≤ ∫ p in I ×ˢ (I ×ˢ I), ‖G p‖ ^ 2 :=
      setIntegral_mono_set hG_memLp.norm.integrable_sq
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall (hoct_sub true true true))
    have hGJ : ∫ p in J ×ˢ (J ×ˢ J), ‖G p‖ ^ 2 = 0 := le_antisymm (hle.trans_eq hG_int_zero) hnn
    rw [← hGJ]
    refine setIntegral_congr_fun
      (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)) fun p hp => ?_
    have h1 : G p = g p := by
      dsimp only [G, sgn]
      simp only [not_lt.mpr hp.1.1.le, not_lt.mpr hp.2.1.1.le, not_lt.mpr hp.2.2.1.le,
        ↓reduceIte, abs_of_pos hp.1.1, abs_of_pos hp.2.1.1, abs_of_pos hp.2.2.1,
        Complex.ofReal_one, one_mul]
    rw [h1]
  have hh_sq_zero : ∫ x in boxSetND b3 L, ‖(h : R3 → ℂ) x‖ ^ 2 = 0 := by
    have hh_box_sm : AEStronglyMeasurable (fun q : ℝ × ℝ × ℝ => ‖h0 (eBox3 q)‖ ^ 2)
        ((volume : Measure (ℝ × ℝ × ℝ)).restrict (K ×ˢ (K ×ˢ K))) := by
      have h1 : MemLp h0 2 (μBox3 L) :=
        (Lp.memLp h).ae_eq (by
          filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
          exact (Set.indicator_of_mem hx _).symm)
      rw [← preimage_eBox3_boxSetND L]
      have h2 := (h1.comp_measurePreserving
        (measurePreserving_eBox3.restrict_preimage (measurableSet_boxSetND b3 L))).norm
      exact h2.integrable_sq.aestronglyMeasurable
    have himap := (integral_map (by fun_prop : Measurable aff).aemeasurable
      (by rw [haff_map]; exact hh_box_sm.smul_measure _)).symm
    change ∫ p, ‖h0 (eBox3 (aff p))‖ ^ 2
        ∂((volume : Measure (ℝ × ℝ × ℝ)).restrict (J ×ˢ (J ×ˢ J))) = 0 at hg_int_zero
    rw [himap, haff_map, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul] at hg_int_zero
    have hK_zero : ∫ q in K ×ˢ (K ×ˢ K), ‖h0 (eBox3 q)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hg_int_zero).resolve_left (by positivity)
    rw [← preimage_eBox3_boxSetND L,
      measurePreserving_eBox3.setIntegral_preimage_emb eBox3.measurableEmbedding
        (g := fun x => ‖h0 x‖ ^ 2)] at hK_zero
    rw [← hK_zero]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_
    dsimp only [h0]; rw [Set.indicator_of_mem hx]
  have hnorm_zero : ‖h‖ ^ 2 = 0 := by
    have h1 : ‖h‖ ^ 2 = RCLike.re (inner ℂ h h) :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) h
    rw [h1, MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner h h)]
    have hae : (fun x => RCLike.re (inner ℂ ((h : R3 → ℂ) x) ((h : R3 → ℂ) x))) =
        fun x => ‖(h : R3 → ℂ) x‖ ^ 2 := funext fun x =>
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) ((h : R3 → ℂ) x)).symm
    simpa only [hae] using hh_sq_zero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero)

/-- Complete `HilbertBasis` of `L²(Q_L; ℂ)` formed by the 3D Dirichlet sine eigenfunctions. -/
noncomputable def sineHilbertBasis3D {L : ℝ} (hL : 0 < L) :
    HilbertBasis (Fin 3 → ℕ) ℂ (Lp ℂ 2 (μBox3 L)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_sineModeLp hL) (sineModeLp_complete_L2 hL)

end DirichletSineEigenbasis3D

section SpectralApproximantsAndFrontFaceLimit3D

/-- Cubic index finset `[0, N)³ ⊆ (Fin 3 → ℕ)`. -/
def cubeFinset3 (N : ℕ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun _ : Fin 3 => Finset.range N

/-- Square index finset `[0, N)² ⊆ (Fin 2 → ℕ)`. -/
def cubeFinset2 (N : ℕ) : Finset (Fin 2 → ℕ) :=
  Fintype.piFinset fun _ : Fin 2 => Finset.range N

lemma mem_cubeFinset3_iff {N : ℕ} {m : Fin 3 → ℕ} :
    m ∈ cubeFinset3 N ↔ ∀ j : Fin 3, m j < N := by
  simp [cubeFinset3]

lemma mem_cubeFinset2_iff {N : ℕ} {k : Fin 2 → ℕ} :
    k ∈ cubeFinset2 N ↔ ∀ i : Fin 2, k i < N := by
  simp [cubeFinset2]

lemma cubeFinset3_mono {M N : ℕ} (h : M ≤ N) : cubeFinset3 M ⊆ cubeFinset3 N := by
  intro m hm
  rw [mem_cubeFinset3_iff] at hm ⊢
  exact fun j => lt_of_lt_of_le (hm j) h

lemma tendsto_cubeFinset3 : Tendsto cubeFinset3 atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro S
  rw [Filter.eventually_atTop]
  refine ⟨S.sup (fun m => max (m 0) (max (m 1) (m 2))) + 1, fun N hN => ?_⟩
  intro m hm
  rw [mem_cubeFinset3_iff]
  intro j
  have hle : m j ≤ S.sup (fun m => max (m 0) (max (m 1) (m 2))) := by
    refine le_trans ?_ (Finset.le_sup (f := fun m : Fin 3 → ℕ => max (m 0) (max (m 1) (m 2))) hm)
    fin_cases j
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  omega

private lemma integrableOn_boxSetND_R_of_continuous (L : ℝ) {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b3 L) volume :=
  (memLp_two_μBox3_of_continuous L hf).integrable one_le_two

private lemma volume_boxSetND_b3_eq {L : ℝ} (hL : 0 < L) :
    volume (boxSetND b3 L) = ENNReal.ofReal (L ^ 3) := by
  have hmp := measurePreserving_boxCoordEquiv b3
  have hpre : volume (boxSetND b3 L) = volume (boxCube 3 L) := by
    rw [← preimage_boxCoordEquiv_boxSetND b3 L]
    exact (hmp.measure_preimage (measurableSet_boxSetND b3 L).nullMeasurableSet).symm
  rw [hpre, volume_boxCube 3 hL.le]

private lemma vanishesBackFaces3D_sineMode3D (L : ℝ) (m : Fin 3 → ℕ) :
    VanishesBackFaces3D L (sineMode3D L m) := fun j y _ => by
  have hcoord : boxPoint b3 j (-L / 2) y j = -L / 2 := by
    have h := boxPoint_inner_same b3 j (-L / 2) y
    rwa [show ⟪b3 j, boxPoint b3 j (-L / 2) y⟫ = boxPoint b3 j (-L / 2) y j by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hcoord, sineMode1D_neg_half])

lemma sum_cubeFinset3_eq_sum_cubeFinset2 {α : Type*} [AddCommMonoid α]
    (j : Fin 3) (N : ℕ) (f : (Fin 3 → ℕ) → α) :
    ∑ m ∈ cubeFinset3 N, f m =
      ∑ k ∈ cubeFinset2 N, ∑ n ∈ Finset.range N, f (j.insertNth n k) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : (Fin 2 → ℕ) × ℕ => j.insertNth p.2 p.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    simp only [Finset.mem_product, mem_cubeFinset2_iff, Finset.mem_range] at hp
    rw [mem_cubeFinset3_iff]
    intro i
    refine Fin.succAboveCases j ?_ ?_ i
    · simpa using hp.2
    · intro r; simpa using hp.1 r
  · intro p₁ _ p₂ _ heq
    have hn : p₁.2 = p₂.2 := by
      have h := congr_fun heq j; simpa using h
    have hk : p₁.1 = p₂.1 := by
      funext r
      have h := congr_fun heq (j.succAbove r); simpa using h
    exact Prod.ext hk hn
  · intro m hm
    rw [Finset.mem_coe, mem_cubeFinset3_iff] at hm
    refine ⟨(fun r => m (j.succAbove r), m j), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, mem_cubeFinset2_iff, Finset.mem_range]
      exact ⟨fun r => hm (j.succAbove r), hm j⟩
    · funext i
      refine Fin.succAboveCases j ?_ ?_ i
      · simp
      · intro r; simp

/-- Real 3D Dirichlet sine Fourier coefficient `⟨e_m, F⟩_{L²(Q_L)}` for `F ∈ L²(Q_L; ℝ)`. -/
noncomputable def sineCoeffR (L : ℝ) (F : Lp ℝ 2 (μBox3 L)) (m : Fin 3 → ℕ) : ℝ :=
  ∫ x in boxSetND b3 L, sineMode3D L m x * (F : R3 → ℝ) x

/-- Real finite 3D Dirichlet sine partial sum `∑_{m ∈ [0, N)³} c_m e_m(x)`. -/
noncomputable def sinePartialSumR (L : ℝ) (c : (Fin 3 → ℕ) → ℝ) (N : ℕ) (x : R3) : ℝ :=
  ∑ m ∈ cubeFinset3 N, c m * sineMode3D L m x

lemma ofReal_sineCoeffR {L : ℝ} (hL : 0 < L) (F : Lp ℝ 2 (μBox3 L)) (m : Fin 3 → ℕ) :
    ((sineCoeffR L F m : ℝ) : ℂ) =
      (sineHilbertBasis3D hL).repr (Complex.ofRealCLM.compLpL 2 (μBox3 L) F) m := by
  rw [HilbertBasis.repr_apply_apply]
  have hcoe : (sineHilbertBasis3D hL m : Lp ℂ 2 (μBox3 L)) = sineModeLp L m := by
    unfold sineHilbertBasis3D; rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [hcoe, MeasureTheory.L2.inner_def]
  unfold sineCoeffR
  rw [← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L (Complex.continuous_ofReal.comp
      (contDiff_sineMode3D L m).continuous)).coeFn_toLp,
    Complex.ofRealCLM.coeFn_compLp F] with x h1 h2
  change ((sineMode3D L m x * (F : R3 → ℝ) x : ℝ) : ℂ) =
    inner ℂ ((sineModeLp L m : R3 → ℂ) x) ((Complex.ofRealCLM.compLp F : R3 → ℂ) x)
  have h1' : (sineModeLp L m : R3 → ℂ) x = (sineMode3D L m x : ℂ) := h1
  have h2' : (Complex.ofRealCLM.compLp F : R3 → ℂ) x = ((F : R3 → ℝ) x : ℂ) := h2
  rw [h1', h2', RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]

lemma summable_sq_sineCoeffR {L : ℝ} (hL : 0 < L) (F : Lp ℝ 2 (μBox3 L)) :
    Summable fun m : Fin 3 → ℕ => (sineCoeffR L F m) ^ 2 := by
  have h := ((sineHilbertBasis3D hL).repr (Complex.ofRealCLM.compLpL 2 (μBox3 L) F)).2.summable
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine h.congr fun m => ?_
  rw [← ofReal_sineCoeffR hL F m, Complex.norm_real, Real.norm_eq_abs]
  simp [sq_abs]

lemma eq_zero_of_sineCoeffR_eq_zero {L : ℝ} (hL : 0 < L) {F : Lp ℝ 2 (μBox3 L)}
    (h0 : ∀ m : Fin 3 → ℕ, sineCoeffR L F m = 0) : F = 0 := by
  have hC0 : Complex.ofRealCLM.compLpL 2 (μBox3 L) F = 0 := by
    apply (sineHilbertBasis3D hL).repr.injective
    ext m
    rw [map_zero, ← ofReal_sineCoeffR hL F m, h0 m, Complex.ofReal_zero]; rfl
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp F, Lp.ext_iff.mp hC0,
    Lp.coeFn_zero ℂ 2 (μBox3 L), Lp.coeFn_zero ℝ 2 (μBox3 L)] with x h1 h2 h3 h4
  have hcx : ((F : R3 → ℝ) x : ℂ) = 0 := by
    calc ((F : R3 → ℝ) x : ℂ) = (Complex.ofRealCLM.compLp F : R3 → ℂ) x := h1.symm
      _ = ((0 : Lp ℂ 2 (μBox3 L)) : R3 → ℂ) x := h2
      _ = 0 := h3
  rw [h4]; exact Complex.ofReal_eq_zero.mp hcx

lemma tendsto_sinePartialSumR_L2 {L : ℝ} (hL : 0 < L) (F : Lp ℝ 2 (μBox3 L)) :
    Tendsto (fun N => ∫ x in boxSetND b3 L,
        (sinePartialSumR L (sineCoeffR L F) N x - (F : R3 → ℝ) x) ^ 2) atTop (𝓝 0) := by
  let FC : Lp ℂ 2 (μBox3 L) := Complex.ofRealCLM.compLpL 2 (μBox3 L) F
  have hhas := (sineHilbertBasis3D hL).hasSum_repr FC
  have htend : Tendsto (fun N => ∑ m ∈ cubeFinset3 N,
      (sineHilbertBasis3D hL).repr FC m • sineHilbertBasis3D hL m) atTop (𝓝 FC) :=
    hhas.comp tendsto_cubeFinset3
  have htend_sq : Tendsto (fun N =>
      ‖(∑ m ∈ cubeFinset3 N, (sineHilbertBasis3D hL).repr FC m • sineHilbertBasis3D hL m) -
        FC‖ ^ 2) atTop (𝓝 0) := by
    have h1 := (htend.sub (tendsto_const_nhds (x := FC))).norm.pow 2
    simpa [sub_self] using h1
  refine htend_sq.congr fun N => ?_
  let sN : Lp ℂ 2 (μBox3 L) :=
    ∑ m ∈ cubeFinset3 N, (sineHilbertBasis3D hL).repr FC m • sineHilbertBasis3D hL m
  have hae_sN : (sN : R3 → ℂ) =ᵐ[μBox3 L]
      fun x => ((sinePartialSumR L (sineCoeffR L F) N x : ℝ) : ℂ) := by
    have hrec : ∀ S : Finset (Fin 3 → ℕ),
        ((∑ m ∈ S, (sineHilbertBasis3D hL).repr FC m • sineHilbertBasis3D hL m :
          Lp ℂ 2 (μBox3 L)) : R3 → ℂ) =ᵐ[μBox3 L]
        fun x => ∑ m ∈ S, ((sineCoeffR L F m : ℝ) : ℂ) * (sineMode3D L m x : ℂ) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℂ 2 (μBox3 L)
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hcoe_a : (sineHilbertBasis3D hL a : Lp ℂ 2 (μBox3 L)) = sineModeLp L a := by
          unfold sineHilbertBasis3D; rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
        filter_upwards [Lp.coeFn_add ((sineHilbertBasis3D hL).repr FC a • sineHilbertBasis3D hL a)
            (∑ m ∈ s, (sineHilbertBasis3D hL).repr FC m • sineHilbertBasis3D hL m),
          Lp.coeFn_smul ((sineHilbertBasis3D hL).repr FC a) (sineHilbertBasis3D hL a),
          (memLp_two_μBox3_of_continuous L (Complex.continuous_ofReal.comp
            (contDiff_sineMode3D L a).continuous)).coeFn_toLp,
          ih] with x hadd hsm hm hih
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm ⊢
        rw [hadd, hsm, hih, ← ofReal_sineCoeffR hL F a]
        have hma : ((sineHilbertBasis3D hL a : Lp ℂ 2 (μBox3 L)) : R3 → ℂ) x =
            (sineMode3D L a x : ℂ) := by rw [hcoe_a]; exact hm
        rw [hma]
    filter_upwards [hrec (cubeFinset3 N)] with x hx
    rw [hx]; unfold sinePartialSumR; push_cast; rfl
  have hnorm_eq : ‖sN - FC‖ ^ 2 = ∫ x in boxSetND b3 L, ‖((sN - FC : Lp ℂ 2 (μBox3 L)) :
      R3 → ℂ) x‖ ^ 2 := by
    have h1 : ‖sN - FC‖ ^ 2 = RCLike.re (inner ℂ (sN - FC) (sN - FC)) :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (sN - FC)
    rw [h1, MeasureTheory.L2.inner_def, ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hnorm_eq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub sN FC, hae_sN, Complex.ofRealCLM.coeFn_compLp F] with x hsub hs hf
  have hsub' : ((sN - FC : Lp ℂ 2 (μBox3 L)) : R3 → ℂ) x =
      (sN : R3 → ℂ) x - (FC : R3 → ℂ) x := hsub
  have hf' : (FC : R3 → ℂ) x = ((F : R3 → ℝ) x : ℂ) := hf
  rw [hsub', hs, hf', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma dirDeriv_ofReal_R3 {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) (x : R3) :
    dirDeriv b3 j (fun z => (f z : ℂ)) x = ((gradVec f x j : ℝ) : ℂ) := by
  unfold dirDeriv gradVec
  have hd := (hf.differentiable one_ne_zero x).hasFDerivAt
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hd
  change fderiv ℝ (Complex.ofRealCLM ∘ f) x (b3 j) = _
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, hd.fderiv, b3_eq_single_pd]; rfl

private lemma laplacian_ofReal_R3 {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (x : R3) :
    laplacian (fun z => (f z : ℂ)) x =
      ((∑ j : Fin 3, gradVec (fun z => gradVec f z j) x j : ℝ) : ℂ) := by
  rw [laplacian_eq_sum_dirDeriv2 b3, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfc : ContDiff ℝ 2 (fun z => (f z : ℂ)) := Complex.ofRealCLM.contDiff.comp hf
  rw [← dirDeriv_dirDeriv b3 j hfc x]
  have hfun : dirDeriv b3 j (fun z => (f z : ℂ)) =
      fun z => ((gradVec f z j : ℝ) : ℂ) := funext fun z =>
    dirDeriv_ofReal_R3 (hf.of_le (by norm_num)) j z
  rw [hfun]
  have hdj : ContDiff ℝ 1 (fun z => gradVec f z j) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
      (contDiff_succ_iff_fderiv.mp hf).2.2
  exact dirDeriv_ofReal_R3 hdj j x

/-- Real 3D Green's first identity on `Q_L`, lifted directly from `box_greens_first_identity_ND`. -/
lemma box_greens_first_identity_R3 {L : ℝ} (hL : 0 < L) {u v : R3 → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ∫ x in boxSetND b3 L, (u x * (∑ j : Fin 3, gradVec (fun z => gradVec v z j) x j) +
        ∑ j : Fin 3, gradVec u x j * gradVec v x j) =
      ∑ j : Fin 3, ∫ y in boxCube 2 L,
        (u (boxPoint b3 j (L / 2) y) * gradVec v (boxPoint b3 j (L / 2) y) j -
         u (boxPoint b3 j (-L / 2) y) * gradVec v (boxPoint b3 j (-L / 2) y) j) := by
  apply Complex.ofReal_injective
  have huc : ContDiff ℝ 2 (fun z => (u z : ℂ)) := Complex.ofRealCLM.contDiff.comp hu
  have hvc : ContDiff ℝ 2 (fun z => (v z : ℂ)) := Complex.ofRealCLM.contDiff.comp hv
  have hgr := box_greens_first_identity_ND b3 hL huc hvc
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  calc ∫ x in boxSetND b3 L,
        (((u x * (∑ j : Fin 3, gradVec (fun z => gradVec v z j) x j) +
          ∑ j : Fin 3, gradVec u x j * gradVec v x j : ℝ) : ℂ))
      = ∫ x in boxSetND b3 L, ((u x : ℂ) * laplacian (fun z => (v z : ℂ)) x +
          ∑ j : Fin 3, dirDeriv b3 j (fun z => (u z : ℂ)) x *
            dirDeriv b3 j (fun z => (v z : ℂ)) x) := by
          refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
          rw [laplacian_ofReal_R3 hv x]
          simp_rw [dirDeriv_ofReal_R3 (hu.of_le (by norm_num)),
            dirDeriv_ofReal_R3 (hv.of_le (by norm_num))]
          push_cast; rfl
    _ = boxOutwardFluxND b3 L (fun z => (u z : ℂ)) (fun z => (v z : ℂ)) := hgr
    _ = ∑ j : Fin 3, ((∫ y in boxCube 2 L,
          (u (boxPoint b3 j (L / 2) y) * gradVec v (boxPoint b3 j (L / 2) y) j -
           u (boxPoint b3 j (-L / 2) y) * gradVec v (boxPoint b3 j (-L / 2) y) j) : ℝ) : ℂ) := by
          unfold boxOutwardFluxND
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← integral_complex_ofReal]
          refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
          rw [dirDeriv_ofReal_R3 (hv.of_le (by norm_num)),
            dirDeriv_ofReal_R3 (hv.of_le (by norm_num))]
          push_cast; rfl

lemma laplacianR_sineMode3D (L : ℝ) (m : Fin 3 → ℕ) (x : R3) :
    ∑ j : Fin 3, gradVec (fun z => gradVec (sineMode3D L m) z j) x j =
      -sineEig3D L m * sineMode3D L m x := by
  apply Complex.ofReal_injective
  have h1 := laplacian_ofReal_R3 ((contDiff_sineMode3D L m).of_le (by simp)) x
  have h2 := laplacian_sineMode3D_complex L m x
  rw [h1] at h2
  simpa only [Complex.ofReal_mul, Complex.ofReal_neg] using h2

lemma integral_grad_sineMode3D_mul {L : ℝ} (hL : 0 < L) (m₁ m₂ : Fin 3 → ℕ) :
    ∫ x in boxSetND b3 L,
        ∑ j : Fin 3, gradVec (sineMode3D L m₁) x j * gradVec (sineMode3D L m₂) x j =
      if m₁ = m₂ then sineEig3D L m₁ else 0 := by
  have hm₁ : ContDiff ℝ 2 (sineMode3D L m₁) := (contDiff_sineMode3D L m₁).of_le (by simp)
  have hm₂ : ContDiff ℝ 2 (sineMode3D L m₂) := (contDiff_sineMode3D L m₂).of_le (by simp)
  have hgr := box_greens_first_identity_R3 hL hm₁ hm₂
  have hrhs0 : (∑ j : Fin 3, ∫ y in boxCube 2 L,
      (sineMode3D L m₁ (boxPoint b3 j (L / 2) y) *
          gradVec (sineMode3D L m₂) (boxPoint b3 j (L / 2) y) j -
       sineMode3D L m₁ (boxPoint b3 j (-L / 2) y) *
          gradVec (sineMode3D L m₂) (boxPoint b3 j (-L / 2) y) j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    obtain ⟨hp, hn⟩ := vanishesBoxBdryR_sineMode3D hL m₁ j y hy
    simp [hp, hn]
  rw [hrhs0] at hgr
  have hint_lap : IntegrableOn
      (fun x => sineMode3D L m₁ x * (-sineEig3D L m₂ * sineMode3D L m₂ x))
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_R_of_continuous L
      (hm₁.continuous.mul (continuous_const.mul hm₂.continuous))
  have hint_grad : IntegrableOn
      (fun x => ∑ j : Fin 3, gradVec (sineMode3D L m₁) x j * gradVec (sineMode3D L m₂) x j)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_R_of_continuous L
      (continuous_finsetSum_pd _ fun j _ =>
        (continuous_gradVec_coord_h1 (hm₁.of_le (by norm_num)) j).mul
          (continuous_gradVec_coord_h1 (hm₂.of_le (by norm_num)) j))
  have hlhs : ∫ x in boxSetND b3 L,
      (sineMode3D L m₁ x * (∑ j : Fin 3, gradVec (fun z => gradVec (sineMode3D L m₂) z j) x j) +
        ∑ j : Fin 3, gradVec (sineMode3D L m₁) x j * gradVec (sineMode3D L m₂) x j) =
      -(sineEig3D L m₂ * ∫ x in boxSetND b3 L, sineMode3D L m₁ x * sineMode3D L m₂ x) +
        ∫ x in boxSetND b3 L,
          ∑ j : Fin 3, gradVec (sineMode3D L m₁) x j * gradVec (sineMode3D L m₂) x j := by
    simp_rw [laplacianR_sineMode3D]
    rw [integral_add hint_lap hint_grad]
    congr 1
    rw [← neg_mul, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun _ _ => by ring
  rw [hlhs, integral_sineMode3D_mul hL m₁ m₂] at hgr
  split_ifs at hgr ⊢ with heq
  · subst heq; linarith
  · linarith

/-- Eigenfunction Green's identity on `H¹₀(Q_L)`: `∫ ∇u · ∇e_m = λ_m ∫ u e_m`. -/
lemma h10_grad_inner_sineMode3D {L : ℝ} (hL : 0 < L) {u : H1Box3 L} (hu : u ∈ H10Box3 L hL)
    (m : Fin 3 → ℕ) :
    ∫ x in boxSetND b3 L,
        ∑ j : Fin 3, (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec (sineMode3D L m) x j =
      sineEig3D L m * ∫ x in boxSetND b3 L,
        (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * sineMode3D L m x := by
  have hm2 : ContDiff ℝ 2 (sineMode3D L m) := (contDiff_sineMode3D L m).of_le (by simp)
  have hm1 : ContDiff ℝ 1 (sineMode3D L m) := hm2.of_le (by norm_num)
  let emH : H1Box3 L := embH1 L hL (sineMode3D L m) hm1
  have hlhs_inner : ∀ v : H1Box3 L,
      ∫ x in boxSetND b3 L,
          ∑ j : Fin 3, (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec (sineMode3D L m) x j =
        inner ℝ (h1GradLp L v) (h1GradLp L emH) := fun v => by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [gradProjCLM.coeFn_compLp v.1, gradProjCLM.coeFn_compLp emH.1,
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hm1)).coeFn_toLp] with x hv he hj
    change _ = inner ℝ ((gradProjCLM.compLp v.1) x) ((gradProjCLM.compLp emH.1) x)
    rw [hv, he, EuclideanSpace.inner_eq_star_dotProduct]
    have hjet : (emH.1 : R3 → EuclideanSpace ℝ (Fin 4)) x = jet4 (sineMode3D L m) x := hj
    simp only [star_trivial, dotProduct, gradProjCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hjet, jet4]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  have hrhs_inner : ∀ v : H1Box3 L,
      ∫ x in boxSetND b3 L, (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 * sineMode3D L m x =
        inner ℝ (h1ValLp L v) (h1ValLp L emH) := fun v => by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [valProjCLM.coeFn_compLp v.1, valProjCLM.coeFn_compLp emH.1,
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hm1)).coeFn_toLp] with x hv he hj
    change _ = inner ℝ ((valProjCLM.compLp v.1) x) ((valProjCLM.compLp emH.1) x)
    rw [hv, he]
    have hjet : (emH.1 : R3 → EuclideanSpace ℝ (Fin 4)) x = jet4 (sineMode3D L m) x := hj
    simp [valProjCLM, hjet, jet4, mul_comm]
  rw [hlhs_inner u, hrhs_inner u]
  have hcl : IsClosed { v : H1Box3 L |
      inner ℝ (h1GradLp L v) (h1GradLp L emH) =
        sineEig3D L m * inner ℝ (h1ValLp L v) (h1ValLp L emH) } :=
    isClosed_eq (((innerSL ℝ (h1GradLp L emH)).continuous.comp (h1GradLp L).continuous).congr
        fun v => by
          dsimp only [Function.comp_apply]; rw [innerSL_apply_apply]; exact real_inner_comm _ _)
      (continuous_const.mul (((innerSL ℝ (h1ValLp L emH)).continuous.comp (h1ValLp L).continuous
        ).congr fun v => by
          dsimp only [Function.comp_apply]; rw [innerSL_apply_apply]; exact real_inner_comm _ _))
  refine H10Box3_closed_prop hL hcl (fun e he hbdry => ?_) u hu
  change inner ℝ (h1GradLp L (embH1 L hL e (he.of_le (by norm_num)))) (h1GradLp L emH) =
    sineEig3D L m * inner ℝ (h1ValLp L (embH1 L hL e (he.of_le (by norm_num)))) (h1ValLp L emH)
  rw [← hlhs_inner, ← hrhs_inner]
  have he1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
  have h1 : ∫ x in boxSetND b3 L, ∑ j : Fin 3,
      ((embH1 L hL e he1).1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec (sineMode3D L m) x j =
      ∫ x in boxSetND b3 L, ∑ j : Fin 3, gradVec e x j * gradVec (sineMode3D L m) x j := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 he1)).coeFn_toLp] with x hx
    have hje : ((embH1 L hL e he1).1 : R3 → EuclideanSpace ℝ (Fin 4)) x = jet4 e x := hx
    simp [hje, jet4]
  have h2 : ∫ x in boxSetND b3 L,
      ((embH1 L hL e he1).1 x : EuclideanSpace ℝ (Fin 4)) 0 * sineMode3D L m x =
      ∫ x in boxSetND b3 L, e x * sineMode3D L m x := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 he1)).coeFn_toLp] with x hx
    have hje : ((embH1 L hL e he1).1 : R3 → EuclideanSpace ℝ (Fin 4)) x = jet4 e x := hx
    simp [hje, jet4]
  rw [h1, h2]
  have hgr := box_greens_first_identity_R3 hL he hm2
  have hrhs0 : (∑ j : Fin 3, ∫ y in boxCube 2 L,
      (e (boxPoint b3 j (L / 2) y) * gradVec (sineMode3D L m) (boxPoint b3 j (L / 2) y) j -
       e (boxPoint b3 j (-L / 2) y) * gradVec (sineMode3D L m) (boxPoint b3 j (-L / 2) y) j)) =
      0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    obtain ⟨hp, hn⟩ := hbdry j y hy
    simp [hp, hn]
  rw [hrhs0] at hgr
  simp_rw [laplacianR_sineMode3D] at hgr
  have hint_l : IntegrableOn (fun x => e x * (-sineEig3D L m * sineMode3D L m x))
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_R_of_continuous L
      (he.continuous.mul (continuous_const.mul hm2.continuous))
  have hint_g : IntegrableOn
      (fun x => ∑ j : Fin 3, gradVec e x j * gradVec (sineMode3D L m) x j)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_R_of_continuous L
      (continuous_finsetSum_pd _ fun j _ =>
        (continuous_gradVec_coord_h1 he1 j).mul (continuous_gradVec_coord_h1 hm1 j))
  rw [integral_add hint_l hint_g] at hgr
  have hfac : ∫ x in boxSetND b3 L, e x * (-sineEig3D L m * sineMode3D L m x) =
      -(sineEig3D L m * ∫ x in boxSetND b3 L, e x * sineMode3D L m x) := by
    rw [← neg_mul, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun _ _ => by ring
  rw [hfac] at hgr; linarith

/-- Uniqueness in `H¹₀(Q_L)` from orthogonality of gradients against all Dirichlet sine modes. -/
lemma h10_eq_zero_of_grad_inner_sineMode3D_zero {L : ℝ} (hL : 0 < L) {u : H1Box3 L}
    (hu : u ∈ H10Box3 L hL)
    (horth : ∀ m : Fin 3 → ℕ, ∫ x in boxSetND b3 L,
        ∑ j : Fin 3, (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec (sineMode3D L m) x j =
      0) : u = 0 := by
  have hval_zero : h1ValLp L u = 0 := by
    refine eq_zero_of_sineCoeffR_eq_zero hL fun m => ?_
    have h1 := h10_grad_inner_sineMode3D hL hu m
    rw [horth m] at h1
    have h0 : ∫ x in boxSetND b3 L,
        (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * sineMode3D L m x = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left (sineEig3D_pos hL m).ne'
    unfold sineCoeffR
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [valProjCLM.coeFn_compLp u.1] with x hx
    change sineMode3D L m x * (valProjCLM.compLp u.1) x = _
    rw [hx]; simp [valProjCLM, mul_comm]
  have hu0_ae : (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) 0) =ᵐ[μBox3 L] fun _ => (0 : ℝ) := by
    filter_upwards [valProjCLM.coeFn_compLp u.1, Lp.ext_iff.mp hval_zero,
      Lp.coeFn_zero ℝ 2 (μBox3 L)] with x h1 h2 h3
    calc (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 = (valProjCLM.compLp u.1) x := h1.symm
      _ = ((0 : Lp ℝ 2 (μBox3 L)) : R3 → ℝ) x := h2
      _ = 0 := h3
  have huj_ae : ∀ j : Fin 3,
      (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) =ᵐ[μBox3 L] fun _ => (0 : ℝ) := by
    intro j
    let uj : Lp ℝ 2 (μBox3 L) := (EuclideanSpace.proj (𝕜 := ℝ) j.succ).compLpL 2 (μBox3 L) u.1
    have huj0 : uj = 0 := by
      refine eq_zero_of_sineCoeffR_eq_zero hL fun m => ?_
      have hibp := u.2 (sineMode3D L m) ((contDiff_sineMode3D L m).of_le (by simp))
        (vanishesBoxBdryR_sineMode3D hL m) j
      rw [MeasureTheory.L2.inner_def] at hibp
      have h1_4 : (1 : Fin 4) = Fin.succ 0 := rfl
      have h2_4 : (2 : Fin 4) = Fin.succ 1 := rfl
      have h3_4 : (3 : Fin 4) = Fin.succ 2 := rfl
      have hzero : ∫ x in boxSetND b3 L,
          (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * sineMode3D L m x = 0 := by
        rw [← hibp]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_ibpTestVec
            ((contDiff_sineMode3D L m).of_le (by simp)) j)).coeFn_toLp, hu0_ae] with x ht hu0
        change (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * sineMode3D L m x =
          ⟪u.1 x, (memLp_two_μBox3_of_continuous L (continuous_ibpTestVec
            ((contDiff_sineMode3D L m).of_le (by simp)) j)).toLp
              (ibpTestVec (sineMode3D L m) j) x⟫
        rw [ht, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, Fin.sum_univ_four, ibpTestVec, WithLp.ofLp_toLp,
          h1_4, h2_4, h3_4, hu0, mul_zero, zero_add]
        fin_cases j <;> simp [Fin.succ] <;> ring
      unfold sineCoeffR
      rw [← hzero]
      refine integral_congr_ae ?_
      filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) j.succ).coeFn_compLp u.1] with x hx
      change sineMode3D L m x * ((EuclideanSpace.proj (𝕜 := ℝ) j.succ).compLp u.1) x = _
      rw [hx]; simp [mul_comm]
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) j.succ).coeFn_compLp u.1,
      Lp.ext_iff.mp huj0, Lp.coeFn_zero ℝ 2 (μBox3 L)] with x h1 h2 h3
    calc (u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ =
          ((EuclideanSpace.proj (𝕜 := ℝ) j.succ).compLp u.1) x := h1.symm
      _ = ((0 : Lp ℝ 2 (μBox3 L)) : R3 → ℝ) x := h2
      _ = 0 := h3
  apply Subtype.ext; apply Lp.ext
  filter_upwards [hu0_ae, huj_ae 0, huj_ae 1, huj_ae 2,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)] with x h0 h1 h2 h3 hz
  change (u.1 : R3 → EuclideanSpace ℝ (Fin 4)) x =
    ((0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)) : R3 → EuclideanSpace ℝ (Fin 4)) x
  rw [hz]; ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Real finite Dirichlet spectral approximant `w_N(x) = ∑_{m ∈ [0, N)³} (c_m / λ_m) e_m(x)`
solving `-Δ w_N = ∑ c_m e_m` with `w_N|_{∂Q_L} = 0`. -/
noncomputable def specApprox3DR (L : ℝ) (c : (Fin 3 → ℕ) → ℝ) (N : ℕ) (x : R3) : ℝ :=
  ∑ m ∈ cubeFinset3 N, (c m / sineEig3D L m) * sineMode3D L m x

lemma contDiff_specApprox3DR (L : ℝ) (c : (Fin 3 → ℕ) → ℝ) (N : ℕ) :
    ContDiff ℝ 2 (specApprox3DR L c N) := by
  unfold specApprox3DR
  exact ContDiff.sum fun m _ =>
    contDiff_const.mul ((contDiff_sineMode3D L m).of_le (by simp))

lemma vanishesBoxBdryR_specApprox3DR {L : ℝ} (hL : 0 < L) (c : (Fin 3 → ℕ) → ℝ) (N : ℕ) :
    VanishesBoxBdryR L (specApprox3DR L c N) := fun j y hy => by
  constructor
  · exact Finset.sum_eq_zero fun m _ => by
      rw [(vanishesBoxBdryR_sineMode3D hL m j y hy).1, mul_zero]
  · exact Finset.sum_eq_zero fun m _ => by
      rw [(vanishesBoxBdryR_sineMode3D hL m j y hy).2, mul_zero]

lemma gradVec_specApprox3DR (L : ℝ) (c : (Fin 3 → ℕ) → ℝ) (N : ℕ) (x : R3) (j : Fin 3) :
    gradVec (specApprox3DR L c N) x j =
      ∑ m ∈ cubeFinset3 N, (c m / sineEig3D L m) * gradVec (sineMode3D L m) x j := by
  unfold specApprox3DR gradVec
  rw [fderiv_fun_sum fun m _ =>
    ((contDiff_sineMode3D L m).differentiable (by simp) x).const_mul _,
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [fderiv_const_mul ((contDiff_sineMode3D L m).differentiable (by simp) x),
    smul_apply, smul_eq_mul]

lemma neg_laplacian_specApprox3DR_complex {L : ℝ} (hL : 0 < L) (c : (Fin 3 → ℕ) → ℝ)
    (N : ℕ) (x : R3) :
    -laplacian (fun z => (specApprox3DR L c N z : ℂ)) x =
      ((sinePartialSumR L c N x : ℝ) : ℂ) := by
  rw [laplacian_ofReal_R3 (contDiff_specApprox3DR L c N) x, ← Complex.ofReal_neg]
  congr 1
  have hterm : ∀ j : Fin 3,
      gradVec (fun z => gradVec (specApprox3DR L c N) z j) x j =
        ∑ m ∈ cubeFinset3 N,
          (c m / sineEig3D L m) * gradVec (fun z => gradVec (sineMode3D L m) z j) x j := by
    intro j
    have hfun : (fun z => gradVec (specApprox3DR L c N) z j) =
        fun z => ∑ m ∈ cubeFinset3 N, (c m / sineEig3D L m) * gradVec (sineMode3D L m) z j :=
      funext fun z => gradVec_specApprox3DR L c N z j
    rw [hfun]
    have hdm : ∀ m : Fin 3 → ℕ, DifferentiableAt ℝ (fun z => gradVec (sineMode3D L m) z j) x :=
      fun m =>
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
          (contDiff_succ_iff_fderiv.mp ((contDiff_sineMode3D L m).of_le (by simp))).2.2
            |>.differentiable one_ne_zero x)
    change fderiv ℝ (fun z => ∑ m ∈ cubeFinset3 N,
        (c m / sineEig3D L m) * gradVec (sineMode3D L m) z j) x (EuclideanSpace.single j (1 : ℝ)) =
      ∑ m ∈ cubeFinset3 N, (c m / sineEig3D L m) *
        fderiv ℝ (fun z => gradVec (sineMode3D L m) z j) x (EuclideanSpace.single j (1 : ℝ))
    rw [fderiv_fun_sum fun m _ => (hdm m).const_mul _, FunLike.coe_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [fderiv_const_mul (hdm m), smul_apply, smul_eq_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  unfold sinePartialSumR
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum, laplacianR_sineMode3D]
  have hne : sineEig3D L m ≠ 0 := (sineEig3D_pos hL m).ne'
  field_simp [hne]

lemma h1GradNormSq_specApprox3DR_sub_le {L : ℝ} (hL : 0 < L) (c : (Fin 3 → ℕ) → ℝ)
    {M N : ℕ} (hMN : M ≤ N) :
    let wM := embH1 L hL (specApprox3DR L c M) ((contDiff_specApprox3DR L c M).of_le (by norm_num))
    let wN := embH1 L hL (specApprox3DR L c N) ((contDiff_specApprox3DR L c N).of_le (by norm_num))
    h1GradNormSq L (wN - wM) ≤
      (L ^ 2 / (3 * Real.pi ^ 2)) * ∑ m ∈ cubeFinset3 N \ cubeFinset3 M, (c m) ^ 2 := by
  intro wM wN
  set S : Finset (Fin 3 → ℕ) := cubeFinset3 N \ cubeFinset3 M
  let d : R3 → ℝ := fun x => ∑ m ∈ S, (c m / sineEig3D L m) * sineMode3D L m x
  have hd_c2 : ContDiff ℝ 2 d := ContDiff.sum fun m _ =>
    contDiff_const.mul ((contDiff_sineMode3D L m).of_le (by simp))
  have hd_eq : ∀ x, specApprox3DR L c N x - specApprox3DR L c M x = d x := fun x => by
    unfold specApprox3DR d
    exact (Finset.sum_sdiff_eq_sub (cubeFinset3_mono hMN)).symm
  have hw_sub : wN - wM = embH1 L hL d (hd_c2.of_le (by norm_num)) := by
    dsimp only [wN, wM]
    rw [← embH1_sub hL]
    congr 1; funext x; exact hd_eq x
  rw [hw_sub, h1GradNormSq_embH1 hL (hd_c2.of_le (by norm_num))]
  have hgrad_d : ∀ (x : R3) (j : Fin 3),
      gradVec d x j = ∑ m ∈ S, (c m / sineEig3D L m) * gradVec (sineMode3D L m) x j := by
    intro x j; unfold d gradVec
    rw [fderiv_fun_sum fun m _ =>
      ((contDiff_sineMode3D L m).differentiable (by simp) x).const_mul _,
      FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [fderiv_const_mul ((contDiff_sineMode3D L m).differentiable (by simp) x),
      smul_apply, smul_eq_mul]
  have hexp : ∀ x : R3, ∑ j : Fin 3, (gradVec d x j) ^ 2 =
      ∑ m₁ ∈ S, ∑ m₂ ∈ S, (c m₁ / sineEig3D L m₁) * (c m₂ / sineEig3D L m₂) *
        (∑ j : Fin 3, gradVec (sineMode3D L m₁) x j * gradVec (sineMode3D L m₂) x j) := by
    intro x
    simp_rw [hgrad_d x, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    refine Finset.sum_congr rfl fun j _ => by ring
  have hint_pair : ∀ m₁ m₂ : Fin 3 → ℕ, IntegrableOn (fun x =>
      (c m₁ / sineEig3D L m₁) * (c m₂ / sineEig3D L m₂) *
        (∑ j : Fin 3, gradVec (sineMode3D L m₁) x j * gradVec (sineMode3D L m₂) x j))
      (boxSetND b3 L) volume := fun m₁ m₂ =>
    integrableOn_boxSetND_R_of_continuous L (continuous_const.mul
      (continuous_finsetSum_pd _ fun j _ =>
        (continuous_gradVec_coord_h1 ((contDiff_sineMode3D L m₁).of_le (by simp)) j).mul
          (continuous_gradVec_coord_h1 ((contDiff_sineMode3D L m₂).of_le (by simp)) j)))
  have heq_sum : ∫ x in boxSetND b3 L, ∑ j : Fin 3, (gradVec d x j) ^ 2 =
      ∑ m ∈ S, (c m) ^ 2 / sineEig3D L m := by
    simp_rw [hexp]
    rw [integral_finsetSum _ fun m₁ _ => integrable_finsetSum _ fun m₂ _ => hint_pair m₁ m₂]
    refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
    rw [integral_finsetSum _ fun m₂ _ => hint_pair m₁ m₂]
    simp_rw [integral_const_mul, integral_grad_sineMode3D_mul hL]
    have hdiag : ∑ m₂ ∈ S, (c m₁ / sineEig3D L m₁) * (c m₂ / sineEig3D L m₂) *
        (if m₁ = m₂ then sineEig3D L m₁ else 0) = (c m₁) ^ 2 / sineEig3D L m₁ := by
      rw [Finset.sum_eq_single m₁]
      · simp only [↓reduceIte]
        have hne : sineEig3D L m₁ ≠ 0 := (sineEig3D_pos hL m₁).ne'
        field_simp [hne]
      · intro m₂ _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hm₁ hnot
    exact hdiag
  rw [heq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  have hlam_ge : 3 * Real.pi ^ 2 / L ^ 2 ≤ sineEig3D L m := by
    unfold sineEig3D; rw [Fin.sum_univ_three]
    have h1 : ∀ k : ℕ, Real.pi ^ 2 / L ^ 2 ≤ (Real.pi * ((k : ℝ) + 1) / L) ^ 2 := fun k => by
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : Real.pi / L ≤ Real.pi * ((k : ℝ) + 1) / L := by
        rw [div_le_div_iff_of_pos_right hL]; nlinarith [Real.pi_pos]
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      simpa [div_pow] using h3
    have h3s : 3 * Real.pi ^ 2 / L ^ 2 =
        Real.pi ^ 2 / L ^ 2 + Real.pi ^ 2 / L ^ 2 + Real.pi ^ 2 / L ^ 2 := by ring
    linarith [h1 (m 0), h1 (m 1), h1 (m 2)]
  have hinv : (sineEig3D L m)⁻¹ ≤ L ^ 2 / (3 * Real.pi ^ 2) := by
    calc (sineEig3D L m)⁻¹ ≤ (3 * Real.pi ^ 2 / L ^ 2)⁻¹ := inv_anti₀ (by positivity) hlam_ge
      _ = L ^ 2 / (3 * Real.pi ^ 2) := by field_simp [hL.ne', Real.pi_pos.ne']
  rw [div_eq_mul_inv, mul_comm ((c m) ^ 2)]
  exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)

/-- Strong `H¹(Q_L)` convergence `embH1 (specApprox3DR L (sineCoeffR L F) N) → w` for any
`w ∈ H¹₀(Q_L)` solving the weak Poisson equation `∫ ∇w · ∇e_m = ∫ F e_m` against all sine modes. -/
theorem tendsto_embH1_specApprox3DR {L : ℝ} (hL : 0 < L) {w : H1Box3 L}
    (hw : w ∈ H10Box3 L hL) {F : Lp ℝ 2 (μBox3 L)}
    (hweak : ∀ m : Fin 3 → ℕ,
      (∫ x in boxSetND b3 L,
          ∑ j : Fin 3, (w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec (sineMode3D L m) x j) =
        ∫ x in boxSetND b3 L, (F : R3 → ℝ) x * sineMode3D L m x) :
    Tendsto (fun N => embH1 L hL (specApprox3DR L (sineCoeffR L F) N)
        ((contDiff_specApprox3DR L (sineCoeffR L F) N).of_le (by norm_num)))
      atTop (𝓝 w) := by
  let c := sineCoeffR L F
  let wSeq : ℕ → H10Box3 L hL := fun N =>
    ⟨embH1 L hL (specApprox3DR L c N) ((contDiff_specApprox3DR L c N).of_le (by norm_num)),
      embH1_mem_H10Box3 hL (contDiff_specApprox3DR L c N) (vanishesBoxBdryR_specApprox3DR hL c N)⟩
  have hcsum := summable_sq_sineCoeffR hL F
  have hcauchy : CauchySeq wSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set C0 : ℝ := (1 + L ^ 2 / 12) * (L ^ 2 / (3 * Real.pi ^ 2))
    have hC0 : 0 < C0 := by positivity
    have hhas : Tendsto (fun N => ∑ m ∈ cubeFinset3 N, (c m) ^ 2) atTop
        (𝓝 (∑' m : Fin 3 → ℕ, (c m) ^ 2)) :=
      hcsum.hasSum.comp tendsto_cubeFinset3
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hhas.cauchySeq (ε ^ 2 / (2 * C0)) (by positivity)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    have hdist_le : ∀ {a b : ℕ}, N₀ ≤ a → a ≤ b → dist (wSeq a) (wSeq b) < ε :=
        fun {a b} ha hab => by
      have h1 := h10_norm_sq_le_grad hL (Submodule.sub_mem (H10Box3 L hL) (wSeq b).2 (wSeq a).2)
      have h2 := h1GradNormSq_specApprox3DR_sub_le hL c hab
      have hdiff : ∑ k ∈ cubeFinset3 b \ cubeFinset3 a, (c k) ^ 2 < ε ^ 2 / (2 * C0) := by
        have hsd : ∑ k ∈ cubeFinset3 b \ cubeFinset3 a, (c k) ^ 2 =
            (∑ k ∈ cubeFinset3 b, (c k) ^ 2) - ∑ k ∈ cubeFinset3 a, (c k) ^ 2 :=
          Finset.sum_sdiff_eq_sub (cubeFinset3_mono hab)
        have hd := hN₀ b (le_trans ha hab) a ha
        rw [Real.dist_eq, ← hsd, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hd
        exact hd
      have hsq : ‖wSeq b - wSeq a‖ ^ 2 < ε ^ 2 := by
        have hnorm : ‖wSeq b - wSeq a‖ ^ 2 ≤
            C0 * ∑ k ∈ cubeFinset3 b \ cubeFinset3 a, (c k) ^ 2 := by
          change ‖(wSeq b).1 - (wSeq a).1‖ ^ 2 ≤ _
          calc ‖(wSeq b).1 - (wSeq a).1‖ ^ 2
              ≤ (1 + L ^ 2 / 12) * h1GradNormSq L ((wSeq b).1 - (wSeq a).1) := h1
            _ ≤ (1 + L ^ 2 / 12) * ((L ^ 2 / (3 * Real.pi ^ 2)) *
                  ∑ k ∈ cubeFinset3 b \ cubeFinset3 a, (c k) ^ 2) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = C0 * ∑ k ∈ cubeFinset3 b \ cubeFinset3 a, (c k) ^ 2 := by dsimp only [C0]; ring
        have hlt : C0 * ∑ k ∈ cubeFinset3 b \ cubeFinset3 a, (c k) ^ 2 < ε ^ 2 / 2 := by
          calc C0 * ∑ k ∈ cubeFinset3 b \ cubeFinset3 a, (c k) ^ 2
              < C0 * (ε ^ 2 / (2 * C0)) := mul_lt_mul_of_pos_left hdiff hC0
            _ = ε ^ 2 / 2 := by field_simp [hC0.ne']
        linarith [sq_pos_of_pos hε]
      rw [dist_comm, dist_eq_norm]
      nlinarith [norm_nonneg (wSeq b - wSeq a)]
    rcases le_total m n with hmn | hnm
    · exact hdist_le hm hmn
    · rw [dist_comm]; exact hdist_le hn hnm
  obtain ⟨wLim, hwLim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have htend_val : Tendsto (fun N => (wSeq N).1) atTop (𝓝 wLim.1) :=
    continuous_subtype_val.tendsto wLim |>.comp hwLim
  have hwLim_eq : wLim.1 = w := by
    have hdiff_zero : wLim.1 - w = 0 := by
      refine h10_eq_zero_of_grad_inner_sineMode3D_zero hL
        (Submodule.sub_mem (H10Box3 L hL) wLim.2 hw) fun m => ?_
      have hm1 : ContDiff ℝ 1 (sineMode3D L m) := (contDiff_sineMode3D L m).of_le (by simp)
      let emH : H1Box3 L := embH1 L hL (sineMode3D L m) hm1
      have hgrad_inner : ∀ v : H1Box3 L,
          ∫ x in boxSetND b3 L, ∑ j : Fin 3,
              (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec (sineMode3D L m) x j =
            inner ℝ (h1GradLp L v) (h1GradLp L emH) := fun v => by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [gradProjCLM.coeFn_compLp v.1, gradProjCLM.coeFn_compLp emH.1,
          (memLp_two_μBox3_of_continuous L (continuous_jet4 hm1)).coeFn_toLp] with x hv he hj
        change _ = inner ℝ ((gradProjCLM.compLp v.1) x) ((gradProjCLM.compLp emH.1) x)
        rw [hv, he, EuclideanSpace.inner_eq_star_dotProduct]
        have hjet : (emH.1 : R3 → EuclideanSpace ℝ (Fin 4)) x = jet4 (sineMode3D L m) x := hj
        simp only [star_trivial, dotProduct, gradProjCLM, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, hjet, jet4]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_comm]
      rw [hgrad_inner (wLim.1 - w), map_sub, inner_sub_left]
      have hcont : Continuous (fun v : H1Box3 L => inner ℝ (h1GradLp L v) (h1GradLp L emH)) :=
        ((innerSL ℝ (h1GradLp L emH)).continuous.comp (h1GradLp L).continuous).congr
          fun v => by
            dsimp only [Function.comp_apply]; rw [innerSL_apply_apply]; exact real_inner_comm _ _
      have ht1 : Tendsto (fun N => inner ℝ (h1GradLp L (wSeq N).1) (h1GradLp L emH))
          atTop (𝓝 (inner ℝ (h1GradLp L wLim.1) (h1GradLp L emH))) :=
        (hcont.tendsto wLim.1).comp htend_val
      have hev : ∀ᶠ N in atTop, inner ℝ (h1GradLp L (wSeq N).1) (h1GradLp L emH) = c m := by
        refine Filter.eventually_atTop.mpr ⟨max (m 0) (max (m 1) (m 2)) + 1, fun N hN => ?_⟩
        rw [← hgrad_inner (wSeq N).1]
        have hmN : m ∈ cubeFinset3 N := by
          rw [mem_cubeFinset3_iff]; intro j
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> omega
        have heq_i : ∫ x in boxSetND b3 L, ∑ j : Fin 3,
            ((wSeq N).1.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec (sineMode3D L m) x j =
            ∫ x in boxSetND b3 L, ∑ j : Fin 3,
              gradVec (specApprox3DR L c N) x j * gradVec (sineMode3D L m) x j := by
          refine integral_congr_ae ?_
          filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4
            ((contDiff_specApprox3DR L c N).of_le (by norm_num)))).coeFn_toLp] with x hx
          have hjx : ((wSeq N).1.1 : R3 → EuclideanSpace ℝ (Fin 4)) x =
              jet4 (specApprox3DR L c N) x := hx
          simp [hjx, jet4]
        rw [heq_i]
        simp_rw [gradVec_specApprox3DR, Finset.sum_mul]
        have hint_k : ∀ k : Fin 3 → ℕ, IntegrableOn (fun x =>
            (c k / sineEig3D L k) * ∑ j : Fin 3,
              gradVec (sineMode3D L k) x j * gradVec (sineMode3D L m) x j)
            (boxSetND b3 L) volume := fun k =>
          integrableOn_boxSetND_R_of_continuous L (continuous_const.mul
            (continuous_finsetSum_pd _ fun j _ =>
              (continuous_gradVec_coord_h1 ((contDiff_sineMode3D L k).of_le (by simp)) j).mul
                (continuous_gradVec_coord_h1 hm1 j)))
        have hrew : ∀ x : R3,
            ∑ j : Fin 3, ∑ k ∈ cubeFinset3 N,
              (c k / sineEig3D L k) * gradVec (sineMode3D L k) x j * gradVec (sineMode3D L m) x j =
            ∑ k ∈ cubeFinset3 N, (c k / sineEig3D L k) *
              ∑ j : Fin 3, gradVec (sineMode3D L k) x j * gradVec (sineMode3D L m) x j := by
          intro x
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hrew]
        rw [integral_finsetSum _ fun k _ => hint_k k]
        simp_rw [integral_const_mul, integral_grad_sineMode3D_mul hL]
        rw [Finset.sum_eq_single m]
        · simp only [↓reduceIte]
          exact div_mul_cancel₀ (c m) (sineEig3D_pos hL m).ne'
        · intro k _ hne; simp [hne]
        · intro hnot; exact absurd hmN hnot
      have hlim_c : inner ℝ (h1GradLp L wLim.1) (h1GradLp L emH) = c m :=
        tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      have hw_c : inner ℝ (h1GradLp L w) (h1GradLp L emH) = c m := by
        rw [← hgrad_inner w, hweak m]; unfold c sineCoeffR
        exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun _ _ => mul_comm _ _
      rw [hlim_c, hw_c, sub_self]
    exact sub_eq_zero.mp hdiff_zero
  simpa only [hwLim_eq] using htend_val

/-- 2D front-face sine mode coefficient of `∂_j w_N` on face `{x_j = +L/2}`. -/
noncomputable def frontCoeffR (L : ℝ) (c : (Fin 3 → ℕ) → ℝ) (N : ℕ) (j : Fin 3)
    (k : Fin 2 → ℕ) : ℝ :=
  ∑ n ∈ Finset.range N,
    (c (j.insertNth n k) / sineEig3D L (j.insertNth n k)) * deriv (sineMode1D L n) (L / 2)

private lemma boxPoint_b3_apply_same (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ) :
    boxPoint b3 j s y j = s := by
  have h := boxPoint_inner_same b3 j s y
  rwa [show ⟪b3 j, boxPoint b3 j s y⟫ = boxPoint b3 j s y j by
    simp [b3, EuclideanSpace.inner_single_left]] at h

private lemma boxPoint_b3_apply_succAbove (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ) (r : Fin 2) :
    boxPoint b3 j s y (j.succAbove r) = y r := by
  have h := boxPoint_inner_succAbove b3 j s y r
  rwa [show ⟪b3 (j.succAbove r), boxPoint b3 j s y⟫ = boxPoint b3 j s y (j.succAbove r) by
    simp [b3, EuclideanSpace.inner_single_left]] at h

lemma gradVec_specApprox3DR_frontFace (L : ℝ) (c : (Fin 3 → ℕ) → ℝ) (N : ℕ)
    (j : Fin 3) (y : Fin 2 → ℝ) :
    gradVec (specApprox3DR L c N) (boxPoint b3 j (L / 2) y) j =
      ∑ k ∈ cubeFinset2 N,
        frontCoeffR L c N j k * (sineMode1D L (k 0) (y 0) * sineMode1D L (k 1) (y 1)) := by
  rw [gradVec_specApprox3DR, sum_cubeFinset3_eq_sum_cubeFinset2 j N]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold frontCoeffR
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [gradVec_sineMode3D, Fin.insertNth_apply_same, boxPoint_b3_apply_same]
  let m : Fin 3 → ℕ := j.insertNth n k
  have hprod : ∏ i ∈ Finset.univ.erase j,
      sineMode1D L (m i) (boxPoint b3 j (L / 2) y i) =
      sineMode1D L (k 0) (y 0) * sineMode1D L (k 1) (y 1) := by
    have hbij : ∏ i ∈ Finset.univ.erase j,
        sineMode1D L (m i) (boxPoint b3 j (L / 2) y i) =
        ∏ r : Fin 2, sineMode1D L (m (j.succAbove r))
          (boxPoint b3 j (L / 2) y (j.succAbove r)) := by
      symm
      refine Finset.prod_nbij (fun r : Fin 2 => j.succAbove r) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j r, Finset.mem_univ _⟩
      · intro r₁ _ r₂ _ h; exact Fin.succAbove_right_injective h
      · intro i hi
        have hne : i ≠ j := (Finset.mem_erase.mp (Finset.mem_coe.mp hi)).1
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨r, Finset.mem_coe.mpr (Finset.mem_univ r), rfl⟩
    rw [hbij, Fin.prod_univ_two]
    simp [m, Fin.insertNth_apply_succAbove, boxPoint_b3_apply_succAbove]
  change (c m / sineEig3D L m) * (deriv (sineMode1D L n) (L / 2) *
      ∏ i ∈ Finset.univ.erase j, sineMode1D L (m i) (boxPoint b3 j (L / 2) y i)) = _
  rw [hprod]; ring

private lemma integral_boxCube2_sep {L : ℝ} (hL : 0 < L) {f0 f1 : ℝ → ℝ}
    (_h0 : Continuous f0) (_h1 : Continuous f1) :
    ∫ y in boxCube 2 L, f0 (y 0) * f1 (y 1) =
      (∫ t in (-L / 2)..(L / 2), f0 t) * (∫ t in (-L / 2)..(L / 2), f1 t) := by
  let e2 : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.finTwoArrow).symm
  have hmp2 : MeasurePreserving e2 volume volume := by
    have h := MeasureTheory.volume_preserving_finTwoArrow ℝ
    exact h.symm
  let K : Set ℝ := Set.Ioc (-L / 2) (L / 2)
  have hpre : e2 ⁻¹' boxCube 2 L = K ×ˢ K := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, boxCube, Set.mem_univ_pi, Set.mem_prod, K, e2,
      MeasurableEquiv.finTwoArrow_symm_apply]
    constructor
    · intro h; exact ⟨h 0, h 1⟩
    · intro ⟨ha, hb⟩ i; fin_cases i <;> assumption
  have hcomp : ∫ y in boxCube 2 L, f0 (y 0) * f1 (y 1) =
      ∫ p in K ×ˢ K, f0 p.1 * f1 p.2 := by
    rw [← hpre, ← hmp2.setIntegral_preimage_emb e2.measurableEmbedding
      (g := fun y : Fin 2 → ℝ => f0 (y 0) * f1 (y 1))]
    rfl
  rw [hcomp, Measure.volume_eq_prod, ← Measure.prod_restrict]
  change ∫ p : ℝ × ℝ, f0 p.1 * f1 p.2
      ∂(((volume : Measure ℝ).restrict K).prod ((volume : Measure ℝ).restrict K)) = _
  rw [MeasureTheory.integral_prod_mul (f := f0) (g := f1)]
  have hIoc : ∀ g : ℝ → ℝ, ∫ t in K, g t = ∫ t in (-L / 2)..(L / 2), g t := fun g => by
    rw [intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
  rw [hIoc f0, hIoc f1]

lemma frontFace_integral_specApprox3DR_eq_sum {L : ℝ} (hL : 0 < L) (c : (Fin 3 → ℕ) → ℝ)
    (N : ℕ) (j : Fin 3) :
    ∫ y in boxCube 2 L, (gradVec (specApprox3DR L c N) (boxPoint b3 j (L / 2) y) j) ^ 2 =
      ∑ k ∈ cubeFinset2 N, (frontCoeffR L c N j k) ^ 2 := by
  simp_rw [gradVec_specApprox3DR_frontFace]
  have hexp : ∀ y : Fin 2 → ℝ,
      (∑ k ∈ cubeFinset2 N,
        frontCoeffR L c N j k * (sineMode1D L (k 0) (y 0) * sineMode1D L (k 1) (y 1))) ^ 2 =
      ∑ k₁ ∈ cubeFinset2 N, ∑ k₂ ∈ cubeFinset2 N,
        (frontCoeffR L c N j k₁ * frontCoeffR L c N j k₂) *
          ((sineMode1D L (k₁ 0) (y 0) * sineMode1D L (k₂ 0) (y 0)) *
           (sineMode1D L (k₁ 1) (y 1) * sineMode1D L (k₂ 1) (y 1))) := fun y => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  simp_rw [hexp]
  have hint_pair : ∀ k₁ k₂ : Fin 2 → ℕ, IntegrableOn (fun y : Fin 2 → ℝ =>
      (frontCoeffR L c N j k₁ * frontCoeffR L c N j k₂) *
        ((sineMode1D L (k₁ 0) (y 0) * sineMode1D L (k₂ 0) (y 0)) *
         (sineMode1D L (k₁ 1) (y 1) * sineMode1D L (k₂ 1) (y 1)))) (boxCube 2 L) volume := by
    intro k₁ k₂
    have hcont : Continuous (fun y : Fin 2 → ℝ =>
        (frontCoeffR L c N j k₁ * frontCoeffR L c N j k₂) *
          ((sineMode1D L (k₁ 0) (y 0) * sineMode1D L (k₂ 0) (y 0)) *
           (sineMode1D L (k₁ 1) (y 1) * sineMode1D L (k₂ 1) (y 1)))) :=
      continuous_const.mul
        ((((contDiff_sineMode1D L (k₁ 0)).continuous.comp (continuous_apply 0)).mul
          ((contDiff_sineMode1D L (k₂ 0)).continuous.comp (continuous_apply 0))).mul
         (((contDiff_sineMode1D L (k₁ 1)).continuous.comp (continuous_apply 1)).mul
          ((contDiff_sineMode1D L (k₂ 1)).continuous.comp (continuous_apply 1))))
    have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
  rw [integral_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun k₂ _ => hint_pair k₁ k₂]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  rw [integral_finsetSum _ fun k₂ _ => hint_pair k₁ k₂]
  have hterm : ∀ k₂ : Fin 2 → ℕ,
      ∫ y in boxCube 2 L,
        (frontCoeffR L c N j k₁ * frontCoeffR L c N j k₂) *
          ((sineMode1D L (k₁ 0) (y 0) * sineMode1D L (k₂ 0) (y 0)) *
           (sineMode1D L (k₁ 1) (y 1) * sineMode1D L (k₂ 1) (y 1))) =
        if k₁ = k₂ then (frontCoeffR L c N j k₁) ^ 2 else 0 := fun k₂ => by
    rw [integral_const_mul, integral_boxCube2_sep hL
      (f0 := fun t => sineMode1D L (k₁ 0) t * sineMode1D L (k₂ 0) t)
      (f1 := fun t => sineMode1D L (k₁ 1) t * sineMode1D L (k₂ 1) t)
      ((contDiff_sineMode1D L (k₁ 0)).continuous.mul (contDiff_sineMode1D L (k₂ 0)).continuous)
      ((contDiff_sineMode1D L (k₁ 1)).continuous.mul (contDiff_sineMode1D L (k₂ 1)).continuous),
      integral_sineMode1D_mul hL, integral_sineMode1D_mul hL]
    by_cases heq : k₁ = k₂
    · subst heq; simp [sq]
    · have hne : k₁ 0 ≠ k₂ 0 ∨ k₁ 1 ≠ k₂ 1 := by
        by_contra h; push Not at h; exact heq (by funext i; fin_cases i <;> [exact h.1; exact h.2])
      rcases hne with h0 | h1
      · simp [heq, h0]
      · simp [heq, h1]
  simp_rw [hterm]
  rw [Finset.sum_eq_single k₁]
  · simp
  · intro k₂ _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd hk₁ hnot

private lemma sum_inv_sq_succ_le (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
  have haux : ∀ k : ℕ, 1 ≤ k →
      ∑ n ∈ Finset.range k, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ 2 - 1 / (k : ℝ) := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp; norm_num
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hstep := ih hm1
        rw [Finset.sum_range_succ]
        have hineq : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
          have h1 : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]; ring
          rw [h1, one_div_le_one_div (by positivity) (by positivity)]
          nlinarith
        push_cast; linarith
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have h := haux N (Nat.one_le_iff_ne_zero.mpr hN0)
    have hpos : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

lemma sq_frontCoeffR_le {L : ℝ} (hL : 0 < L) (c : (Fin 3 → ℕ) → ℝ) (N : ℕ)
    (j : Fin 3) (k : Fin 2 → ℕ) :
    (frontCoeffR L c N j k) ^ 2 ≤
      (4 * L / Real.pi ^ 2) * ∑ n ∈ Finset.range N, (c (j.insertNth n k)) ^ 2 := by
  unfold frontCoeffR
  have hrew : ∀ n : ℕ,
      (c (j.insertNth n k) / sineEig3D L (j.insertNth n k)) * deriv (sineMode1D L n) (L / 2) =
      c (j.insertNth n k) * (deriv (sineMode1D L n) (L / 2) / sineEig3D L (j.insertNth n k)) :=
    fun _ => by ring
  simp_rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
    (fun n => c (j.insertNth n k))
    (fun n => deriv (sineMode1D L n) (L / 2) / sineEig3D L (j.insertNth n k))
  have hratio : ∀ n : ℕ,
      (deriv (sineMode1D L n) (L / 2) / sineEig3D L (j.insertNth n k)) ^ 2 ≤
        (2 * L / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := fun n => by
    let m : Fin 3 → ℕ := j.insertNth n k
    have hlam_ge : (Real.pi * ((n : ℝ) + 1) / L) ^ 2 ≤ sineEig3D L m := by
      unfold sineEig3D
      have h1 := Finset.single_le_sum
        (f := fun i : Fin 3 => (Real.pi * ((m i : ℝ) + 1) / L) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      simpa only [m, Fin.insertNth_apply_same] using h1
    have hd_sq : (deriv (sineMode1D L n) (L / 2)) ^ 2 =
        (2 / L) * (Real.pi * ((n : ℝ) + 1) / L) ^ 2 := by
      rw [sineMode1D_deriv_pos_half hL n, mul_pow, mul_pow, ← pow_mul, mul_comm (n + 1) 2,
        pow_mul, neg_one_sq, one_pow, one_mul, Real.sq_sqrt (by positivity)]
    have hlam_sq : ((Real.pi * ((n : ℝ) + 1) / L) ^ 2) ^ 2 ≤
        (sineEig3D L m) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlam_ge 2
    change (deriv (sineMode1D L n) (L / 2) / sineEig3D L m) ^ 2 ≤ _
    rw [div_pow, hd_sq]
    calc (2 / L) * (Real.pi * ((n : ℝ) + 1) / L) ^ 2 / (sineEig3D L m) ^ 2
        ≤ (2 / L) * (Real.pi * ((n : ℝ) + 1) / L) ^ 2 /
            ((Real.pi * ((n : ℝ) + 1) / L) ^ 2) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlam_sq
      _ = (2 * L / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
          have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hL.ne', Real.pi_pos.ne', hne1]
  have hsum_r : ∑ n ∈ Finset.range N,
      (deriv (sineMode1D L n) (L / 2) / sineEig3D L (j.insertNth n k)) ^ 2 ≤
        4 * L / Real.pi ^ 2 := by
    calc ∑ n ∈ Finset.range N,
          (deriv (sineMode1D L n) (L / 2) / sineEig3D L (j.insertNth n k)) ^ 2
        ≤ ∑ n ∈ Finset.range N, (2 * L / Real.pi ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) :=
          Finset.sum_le_sum fun n _ => hratio n
      _ = (2 * L / Real.pi ^ 2) * ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1) ^ 2 :=
          (Finset.mul_sum ..).symm
      _ ≤ (2 * L / Real.pi ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_succ_le N) (by positivity)
      _ = 4 * L / Real.pi ^ 2 := by ring
  calc (∑ n ∈ Finset.range N,
          c (j.insertNth n k) *
            (deriv (sineMode1D L n) (L / 2) / sineEig3D L (j.insertNth n k))) ^ 2
      ≤ (∑ n ∈ Finset.range N, (c (j.insertNth n k)) ^ 2) *
          (∑ n ∈ Finset.range N,
            (deriv (sineMode1D L n) (L / 2) / sineEig3D L (j.insertNth n k)) ^ 2) := hcs
    _ ≤ (∑ n ∈ Finset.range N, (c (j.insertNth n k)) ^ 2) * (4 * L / Real.pi ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_r (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = (4 * L / Real.pi ^ 2) * ∑ n ∈ Finset.range N, (c (j.insertNth n k)) ^ 2 := mul_comm _ _

/-- Front-face test function `φ_{j, k}(x) = ((x_j + L/2)/L) s_{k₀}(x_{j₊₀}) s_{k₁}(x_{j₊₁})`.
Vanishes on ALL 3 unmeasured back faces `Γ_-` and the other 2 front faces, while isolating the
`(j, k)` front-face sine mode on `{x_j = +L/2}`! -/
noncomputable def frontTest3D (L : ℝ) (j : Fin 3) (k : Fin 2 → ℕ) (x : R3) : ℝ :=
  ((x j + L / 2) / L) *
    sineMode1D L (k 0) (x (j.succAbove 0)) *
    sineMode1D L (k 1) (x (j.succAbove 1))

lemma contDiff_frontTest3D (L : ℝ) (j : Fin 3) (k : Fin 2 → ℕ) :
    ContDiff ℝ 2 (frontTest3D L j k) := by
  unfold frontTest3D
  have hlin : ContDiff ℝ 2 (fun x : R3 => (x j + L / 2) / L) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.add contDiff_const).div_const L)
  have hs0 : ContDiff ℝ 2 (fun x : R3 => sineMode1D L (k 0) (x (j.succAbove 0))) :=
    ((contDiff_sineMode1D L (k 0)).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (j.succAbove 0)).contDiff
  have hs1 : ContDiff ℝ 2 (fun x : R3 => sineMode1D L (k 1) (x (j.succAbove 1))) :=
    ((contDiff_sineMode1D L (k 1)).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (j.succAbove 1)).contDiff
  exact (hlin.mul hs0).mul hs1

lemma vanishesBackFaces3D_frontTest3D (L : ℝ) (j : Fin 3) (k : Fin 2 → ℕ) :
    VanishesBackFaces3D L (frontTest3D L j k) := fun j' y _ => by
  unfold frontTest3D
  by_cases heq : j' = j
  · subst heq
    rw [boxPoint_b3_apply_same, show -L / 2 + L / 2 = 0 by ring, zero_div, zero_mul, zero_mul]
  · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq heq
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · rw [← hr, boxPoint_b3_apply_same, sineMode1D_neg_half, mul_zero, zero_mul]
    · rw [← hr, boxPoint_b3_apply_same, sineMode1D_neg_half, mul_zero]

lemma frontCoeffR_eq_bulk_diff {L : ℝ} (hL : 0 < L) (c : (Fin 3 → ℕ) → ℝ)
    {N : ℕ} {j : Fin 3} {k : Fin 2 → ℕ} (hk : k ∈ cubeFinset2 N) :
    frontCoeffR L c N j k =
      (∫ x in boxSetND b3 L, ∑ i : Fin 3,
          gradVec (specApprox3DR L c N) x i * gradVec (frontTest3D L j k) x i) -
        (∫ x in boxSetND b3 L, sinePartialSumR L c N x * frontTest3D L j k x) := by
  have hgr := box_greens_first_identity_R3 hL (contDiff_frontTest3D L j k)
    (contDiff_specApprox3DR L c N)
  have hflux_eq : (∑ j' : Fin 3, ∫ y in boxCube 2 L,
      (frontTest3D L j k (boxPoint b3 j' (L / 2) y) *
          gradVec (specApprox3DR L c N) (boxPoint b3 j' (L / 2) y) j' -
       frontTest3D L j k (boxPoint b3 j' (-L / 2) y) *
          gradVec (specApprox3DR L c N) (boxPoint b3 j' (-L / 2) y) j')) =
      frontCoeffR L c N j k := by
    rw [Finset.sum_eq_single j]
    · have hpt : ∀ y : Fin 2 → ℝ,
          frontTest3D L j k (boxPoint b3 j (L / 2) y) *
            gradVec (specApprox3DR L c N) (boxPoint b3 j (L / 2) y) j -
          frontTest3D L j k (boxPoint b3 j (-L / 2) y) *
            gradVec (specApprox3DR L c N) (boxPoint b3 j (-L / 2) y) j =
          ∑ k' ∈ cubeFinset2 N, frontCoeffR L c N j k' *
            ((sineMode1D L (k 0) (y 0) * sineMode1D L (k' 0) (y 0)) *
             (sineMode1D L (k 1) (y 1) * sineMode1D L (k' 1) (y 1))) := fun y => by
        have hback : frontTest3D L j k (boxPoint b3 j (-L / 2) y) = 0 := by
          unfold frontTest3D
          rw [boxPoint_b3_apply_same, show -L / 2 + L / 2 = 0 by ring, zero_div, zero_mul, zero_mul]
        have hfront : frontTest3D L j k (boxPoint b3 j (L / 2) y) =
            sineMode1D L (k 0) (y 0) * sineMode1D L (k 1) (y 1) := by
          unfold frontTest3D
          rw [boxPoint_b3_apply_same, boxPoint_b3_apply_succAbove, boxPoint_b3_apply_succAbove,
            show (L / 2 + L / 2) / L = 1 by field_simp [hL.ne']; ring, one_mul]
        rw [hback, zero_mul, sub_zero, hfront, gradVec_specApprox3DR_frontFace, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => by ring
      simp_rw [hpt]
      have hint_k' : ∀ k' : Fin 2 → ℕ, IntegrableOn (fun y : Fin 2 → ℝ =>
          frontCoeffR L c N j k' *
            ((sineMode1D L (k 0) (y 0) * sineMode1D L (k' 0) (y 0)) *
             (sineMode1D L (k 1) (y 1) * sineMode1D L (k' 1) (y 1)))) (boxCube 2 L) volume := by
        intro k'
        have hcont : Continuous (fun y : Fin 2 → ℝ =>
            frontCoeffR L c N j k' *
              ((sineMode1D L (k 0) (y 0) * sineMode1D L (k' 0) (y 0)) *
               (sineMode1D L (k 1) (y 1) * sineMode1D L (k' 1) (y 1)))) :=
          continuous_const.mul
            ((((contDiff_sineMode1D L (k 0)).continuous.comp (continuous_apply 0)).mul
              ((contDiff_sineMode1D L (k' 0)).continuous.comp (continuous_apply 0))).mul
             (((contDiff_sineMode1D L (k 1)).continuous.comp (continuous_apply 1)).mul
              ((contDiff_sineMode1D L (k' 1)).continuous.comp (continuous_apply 1))))
        have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
          fun y hy i _ => ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
        exact (hcont.continuousOn.integrableOn_compact
          (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
      rw [integral_finsetSum _ fun k' _ => hint_k' k']
      have hterm : ∀ k' : Fin 2 → ℕ,
          ∫ y in boxCube 2 L, frontCoeffR L c N j k' *
            ((sineMode1D L (k 0) (y 0) * sineMode1D L (k' 0) (y 0)) *
             (sineMode1D L (k 1) (y 1) * sineMode1D L (k' 1) (y 1))) =
          if k = k' then frontCoeffR L c N j k else 0 := fun k' => by
        rw [integral_const_mul, integral_boxCube2_sep hL
          (f0 := fun t => sineMode1D L (k 0) t * sineMode1D L (k' 0) t)
          (f1 := fun t => sineMode1D L (k 1) t * sineMode1D L (k' 1) t)
          ((contDiff_sineMode1D L (k 0)).continuous.mul (contDiff_sineMode1D L (k' 0)).continuous)
          ((contDiff_sineMode1D L (k 1)).continuous.mul (contDiff_sineMode1D L (k' 1)).continuous),
          integral_sineMode1D_mul hL, integral_sineMode1D_mul hL]
        by_cases heq : k = k'
        · subst heq; simp
        · have hne : k 0 ≠ k' 0 ∨ k 1 ≠ k' 1 := by
            by_contra h; push Not at h
            exact heq (by funext i; fin_cases i <;> [exact h.1; exact h.2])
          rcases hne with h0 | h1
          · simp [heq, h0]
          · simp [heq, h1]
      simp_rw [hterm]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd hk hnot
    · intro j' _ hne
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
      have hpos_0 : frontTest3D L j k (boxPoint b3 j' (L / 2) y) = 0 := by
        unfold frontTest3D
        rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
        · rw [← hr, boxPoint_b3_apply_same, sineMode1D_pos_half hL, mul_zero, zero_mul]
        · rw [← hr, boxPoint_b3_apply_same, sineMode1D_pos_half hL, mul_zero]
      have hneg_0 : frontTest3D L j k (boxPoint b3 j' (-L / 2) y) = 0 := by
        unfold frontTest3D
        rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
        · rw [← hr, boxPoint_b3_apply_same, sineMode1D_neg_half, mul_zero, zero_mul]
        · rw [← hr, boxPoint_b3_apply_same, sineMode1D_neg_half, mul_zero]
      simp [hpos_0, hneg_0]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  rw [hflux_eq] at hgr
  have hlap_eq : ∀ x : R3,
      ∑ i : Fin 3, gradVec (fun z => gradVec (specApprox3DR L c N) z i) x i =
        -sinePartialSumR L c N x := fun x => by
    apply Complex.ofReal_injective
    have h1 := laplacian_ofReal_R3 (contDiff_specApprox3DR L c N) x
    have h2 := neg_laplacian_specApprox3DR_complex hL c N x
    rw [h1] at h2
    simpa only [Complex.ofReal_neg] using neg_eq_iff_eq_neg.mp h2
  simp_rw [hlap_eq] at hgr
  have hint1 : IntegrableOn (fun x => frontTest3D L j k x * -sinePartialSumR L c N x)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_R_of_continuous L
      ((contDiff_frontTest3D L j k).continuous.mul
        ((continuous_finsetSum_pd _ fun m _ =>
          continuous_const.mul (contDiff_sineMode3D L m).continuous).neg))
  have hint2 : IntegrableOn (fun x => ∑ i : Fin 3,
      gradVec (frontTest3D L j k) x i * gradVec (specApprox3DR L c N) x i)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_R_of_continuous L (continuous_finsetSum_pd _ fun i _ =>
      (continuous_gradVec_coord_h1 ((contDiff_frontTest3D L j k).of_le (by norm_num)) i).mul
        (continuous_gradVec_coord_h1 ((contDiff_specApprox3DR L c N).of_le (by norm_num)) i))
  rw [integral_add hint1 hint2] at hgr
  have heq1 : ∫ x in boxSetND b3 L, frontTest3D L j k x * -sinePartialSumR L c N x =
      -(∫ x in boxSetND b3 L, sinePartialSumR L c N x * frontTest3D L j k x) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun _ _ => by ring
  have heq2 : ∫ x in boxSetND b3 L, ∑ i : Fin 3,
      gradVec (frontTest3D L j k) x i * gradVec (specApprox3DR L c N) x i =
      ∫ x in boxSetND b3 L, ∑ i : Fin 3,
        gradVec (specApprox3DR L c N) x i * gradVec (frontTest3D L j k) x i :=
    setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun _ _ =>
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [heq1, heq2] at hgr; linarith

private lemma tendsto_finset_sum_zero {ι : Type*} (S : Finset ι) (g : ι → ℕ → ℝ)
    (hg : ∀ i ∈ S, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ i ∈ S, g i N) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
    rw [add_zero] at h1
    exact h1.congr fun N => (Finset.sum_insert ha).symm

private lemma tendsto_frontCoeffR_zero {L : ℝ} (hL : 0 < L) {w : H1Box3 L}
    (hw : w ∈ H10Box3 L hL) {F : Lp ℝ 2 (μBox3 L)}
    (hweak : ∀ (φ : R3 → ℝ) (_hφ : ContDiff ℝ 2 φ), VanishesBackFaces3D L φ →
      (∫ x in boxSetND b3 L,
          ∑ i : Fin 3, (w.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
        ∫ x in boxSetND b3 L, (F : R3 → ℝ) x * φ x)
    (j : Fin 3) (k : Fin 2 → ℕ) :
    Tendsto (fun N => frontCoeffR L (sineCoeffR L F) N j k) atTop (𝓝 0) := by
  let c := sineCoeffR L F
  have hweak_mode : ∀ m : Fin 3 → ℕ,
      (∫ x in boxSetND b3 L,
          ∑ i : Fin 3, (w.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec (sineMode3D L m) x i) =
        ∫ x in boxSetND b3 L, (F : R3 → ℝ) x * sineMode3D L m x := fun m =>
    hweak (sineMode3D L m) ((contDiff_sineMode3D L m).of_le (by simp))
      (vanishesBackFaces3D_sineMode3D L m)
  have htend_H1 := tendsto_embH1_specApprox3DR hL hw hweak_mode
  have htend_F := tendsto_sinePartialSumR_L2 hL F
  let φ := frontTest3D L j k
  have hφ2 : ContDiff ℝ 2 φ := contDiff_frontTest3D L j k
  have hφ1 : ContDiff ℝ 1 φ := hφ2.of_le (by norm_num)
  let φH : H1Box3 L := embH1 L hL φ hφ1
  have hgrad_inner : ∀ v : H1Box3 L,
      ∫ x in boxSetND b3 L,
          ∑ i : Fin 3, (v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i =
        inner ℝ (h1GradLp L v) (h1GradLp L φH) := fun v => by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [gradProjCLM.coeFn_compLp v.1, gradProjCLM.coeFn_compLp φH.1,
      (memLp_two_μBox3_of_continuous L (continuous_jet4 hφ1)).coeFn_toLp] with x hv he hj
    change _ = inner ℝ ((gradProjCLM.compLp v.1) x) ((gradProjCLM.compLp φH.1) x)
    rw [hv, he, EuclideanSpace.inner_eq_star_dotProduct]
    have hjet : (φH.1 : R3 → EuclideanSpace ℝ (Fin 4)) x = jet4 φ x := hj
    simp only [star_trivial, dotProduct, gradProjCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hjet, jet4]
    refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have ht1 : Tendsto (fun N => ∫ x in boxSetND b3 L, ∑ i : Fin 3,
      gradVec (specApprox3DR L c N) x i * gradVec φ x i) atTop
      (𝓝 (∫ x in boxSetND b3 L,
        ∑ i : Fin 3, (w.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i)) := by
    have hcont : Continuous (fun v : H1Box3 L => inner ℝ (h1GradLp L v) (h1GradLp L φH)) :=
      ((innerSL ℝ (h1GradLp L φH)).continuous.comp (h1GradLp L).continuous).congr
        fun v => by
          dsimp only [Function.comp_apply]; rw [innerSL_apply_apply]; exact real_inner_comm _ _
    rw [hgrad_inner w]
    refine ((hcont.tendsto w).comp htend_H1).congr fun N => ?_
    dsimp only [Function.comp_apply]
    rw [← hgrad_inner]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4
      ((contDiff_specApprox3DR L c N).of_le (by norm_num)))).coeFn_toLp] with x hx
    have hjx : ((embH1 L hL (specApprox3DR L c N)
        ((contDiff_specApprox3DR L c N).of_le (by norm_num))).1 :
        R3 → EuclideanSpace ℝ (Fin 4)) x = jet4 (specApprox3DR L c N) x := hx
    change ∑ i : Fin 3, ((embH1 L hL (specApprox3DR L c N)
        ((contDiff_specApprox3DR L c N).of_le (by norm_num))).1 x :
        EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i = _
    simp [hjx, jet4]
  have ht2 : Tendsto (fun N => ∫ x in boxSetND b3 L, sinePartialSumR L c N x * φ x) atTop
      (𝓝 (∫ x in boxSetND b3 L, (F : R3 → ℝ) x * φ x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨B, hB⟩ :=
      (isCompact_closedBox3 L).exists_bound_of_continuousOn hφ2.continuous.continuousOn
    set Mφ : ℝ := max B 0 + 1
    have hMφ : 0 < Mφ := by positivity
    have hvol_pos : 0 < L ^ 3 := by positivity
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_F ((ε / (Mφ * Real.sqrt (L ^ 3))) ^ 2)
      (by positivity)
    refine ⟨N₀, fun N hN => ?_⟩
    have hdiff_le := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (measurableSet_boxSetND b3 L)
      fun _ _ => sq_nonneg _)] at hdiff_le
    have hφ_mem : MemLp φ 2 (μBox3 L) := memLp_two_μBox3_of_continuous L hφ2.continuous
    have hφ_norm : ‖hφ_mem.toLp φ‖ ≤ Mφ * Real.sqrt (L ^ 3) := by
      have hsq : ‖hφ_mem.toLp φ‖ ^ 2 ≤ (Mφ * Real.sqrt (L ^ 3)) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        have h1 : ∫ x, inner ℝ ((hφ_mem.toLp φ : R3 → ℝ) x) ((hφ_mem.toLp φ : R3 → ℝ) x)
            ∂(μBox3 L) = ∫ x in boxSetND b3 L, (φ x) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hφ_mem.coeFn_toLp] with x hx
          rw [hx]; simp [sq]
        rw [h1]
        have hpt : ∀ x ∈ boxSetND b3 L, (φ x) ^ 2 ≤ Mφ ^ 2 := fun x hx => by
          have hb := hB x (boxSetND_subset_closedBox3 L hx)
          rw [Real.norm_eq_abs] at hb
          have habs : |φ x| ≤ Mφ := hb.trans (by dsimp only [Mφ]; linarith [le_max_left B 0])
          nlinarith [sq_abs (φ x), abs_nonneg (φ x)]
        calc ∫ x in boxSetND b3 L, (φ x) ^ 2
            ≤ ∫ _x in boxSetND b3 L, Mφ ^ 2 :=
              setIntegral_mono_on (integrableOn_boxSetND_R_of_continuous L
                (hφ2.continuous.pow 2))
                (integrableOn_boxSetND_R_of_continuous L continuous_const)
                (measurableSet_boxSetND b3 L) hpt
          _ = Mφ ^ 2 * L ^ 3 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def,
                volume_boxSetND_b3_eq hL, ENNReal.toReal_ofReal (by positivity)]; ring
          _ = (Mφ * Real.sqrt (L ^ 3)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hvol_pos.le]
      nlinarith [norm_nonneg (hφ_mem.toLp φ), mul_nonneg hMφ.le (Real.sqrt_nonneg (L ^ 3))]
    have hs_mem : MemLp (sinePartialSumR L c N) 2 (μBox3 L) :=
      memLp_two_μBox3_of_continuous L (continuous_finsetSum_pd _ fun m _ =>
        continuous_const.mul (contDiff_sineMode3D L m).continuous)
    have hsub_norm : ‖hs_mem.toLp (sinePartialSumR L c N) - F‖ ^ 2 =
        ∫ x in boxSetND b3 L, (sinePartialSumR L c N x - (F : R3 → ℝ) x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hs_mem.toLp (sinePartialSumR L c N)) F,
        hs_mem.coeFn_toLp] with x h1 h2
      have h1' : ((hs_mem.toLp (sinePartialSumR L c N) - F : Lp ℝ 2 (μBox3 L)) : R3 → ℝ) x =
          (hs_mem.toLp (sinePartialSumR L c N) : R3 → ℝ) x - (F : R3 → ℝ) x := h1
      rw [h1', h2]; simp [sq]
    have hinner_eq : (∫ x in boxSetND b3 L, sinePartialSumR L c N x * φ x) -
        (∫ x in boxSetND b3 L, (F : R3 → ℝ) x * φ x) =
        inner ℝ (hs_mem.toLp (sinePartialSumR L c N) - F) (hφ_mem.toLp φ) := by
      have hi1 : Integrable (fun x => sinePartialSumR L c N x * φ x) (μBox3 L) :=
        hs_mem.integrable_mul hφ_mem
      have hi2 : Integrable (fun x => (F : R3 → ℝ) x * φ x) (μBox3 L) :=
        (Lp.memLp F).integrable_mul hφ_mem
      rw [← integral_sub hi1 hi2, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hs_mem.toLp (sinePartialSumR L c N)) F,
        hs_mem.coeFn_toLp, hφ_mem.coeFn_toLp] with x h1 h2 h3
      have h1' : ((hs_mem.toLp (sinePartialSumR L c N) - F : Lp ℝ 2 (μBox3 L)) : R3 → ℝ) x =
          (hs_mem.toLp (sinePartialSumR L c N) : R3 → ℝ) x - (F : R3 → ℝ) x := h1
      rw [h1', h2, h3]; simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [Real.dist_eq, hinner_eq]
    have hcs := abs_real_inner_le_norm (hs_mem.toLp (sinePartialSumR L c N) - F) (hφ_mem.toLp φ)
    have hnorm_lt : ‖hs_mem.toLp (sinePartialSumR L c N) - F‖ <
        ε / (Mφ * Real.sqrt (L ^ 3)) := by
      have hlt : ‖hs_mem.toLp (sinePartialSumR L c N) - F‖ ^ 2 <
          (ε / (Mφ * Real.sqrt (L ^ 3))) ^ 2 := by rwa [hsub_norm]
      nlinarith [norm_nonneg (hs_mem.toLp (sinePartialSumR L c N) - F),
        div_pos hε (mul_pos hMφ (Real.sqrt_pos.mpr hvol_pos))]
    calc |inner ℝ (hs_mem.toLp (sinePartialSumR L c N) - F) (hφ_mem.toLp φ)|
        ≤ ‖hs_mem.toLp (sinePartialSumR L c N) - F‖ * ‖hφ_mem.toLp φ‖ := hcs
      _ ≤ ‖hs_mem.toLp (sinePartialSumR L c N) - F‖ * (Mφ * Real.sqrt (L ^ 3)) :=
          mul_le_mul_of_nonneg_left hφ_norm (norm_nonneg _)
      _ < (ε / (Mφ * Real.sqrt (L ^ 3))) * (Mφ * Real.sqrt (L ^ 3)) :=
          mul_lt_mul_of_pos_right hnorm_lt (mul_pos hMφ (Real.sqrt_pos.mpr hvol_pos))
      _ = ε := div_mul_cancel₀ ε (mul_pos hMφ (Real.sqrt_pos.mpr hvol_pos)).ne'
  have ht_diff : Tendsto (fun N =>
      (∫ x in boxSetND b3 L, ∑ i : Fin 3, gradVec (specApprox3DR L c N) x i * gradVec φ x i) -
      (∫ x in boxSetND b3 L, sinePartialSumR L c N x * φ x)) atTop (𝓝 0) := by
    have h0 : (∫ x in boxSetND b3 L,
        ∑ i : Fin 3, (w.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) -
        (∫ x in boxSetND b3 L, (F : R3 → ℝ) x * φ x) = 0 :=
      sub_eq_zero.mpr (hweak φ hφ2 (vanishesBackFaces3D_frontTest3D L j k))
    rw [← h0]; exact ht1.sub ht2
  refine ht_diff.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨max (k 0) (k 1) + 1, fun N hN => ?_⟩
  have hkN : k ∈ cubeFinset2 N := by
    rw [mem_cubeFinset2_iff]; intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> omega
  exact (frontCoeffR_eq_bulk_diff hL c hkN).symm

/-- **Real Front-Face Trace Vanishing Theorem:**
If `w ∈ H¹₀(Q_L)` and `F ∈ L²(Q_L; ℝ)` satisfy the weak Poisson equation
`∫ ∇w · ∇φ = ∫ F φ` for EVERY `φ ∈ C²(ℝ³, ℝ)` vanishing on ONLY the 3 unmeasured back faces `Γ_-`,
then the real spectral approximants `w_N = specApprox3DR L (sineCoeffR L F) N` satisfy
`∑_{j=0}^2 ∫_{Γ_{j,+}} |∂_j w_N|² → 0` as `N → ∞`! -/
theorem tendsto_frontFace_sq_specApprox3DR_zero {L : ℝ} (hL : 0 < L) {w : H1Box3 L}
    (hw : w ∈ H10Box3 L hL) {F : Lp ℝ 2 (μBox3 L)}
    (hweak : ∀ (φ : R3 → ℝ) (_hφ : ContDiff ℝ 2 φ), VanishesBackFaces3D L φ →
      (∫ x in boxSetND b3 L,
          ∑ i : Fin 3, (w.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
        ∫ x in boxSetND b3 L, (F : R3 → ℝ) x * φ x) :
    Tendsto (fun N => ∑ j : Fin 3, ∫ y in boxCube 2 L,
        (gradVec (specApprox3DR L (sineCoeffR L F) N) (boxPoint b3 j (L / 2) y) j) ^ 2)
      atTop (𝓝 0) := by
  let c := sineCoeffR L F
  have hmode_zero : ∀ (j : Fin 3) (k : Fin 2 → ℕ),
      Tendsto (fun N => frontCoeffR L c N j k) atTop (𝓝 0) :=
    tendsto_frontCoeffR_zero hL hw hweak
  change Tendsto (fun N => ∑ j : Fin 3, ∫ y in boxCube 2 L,
      (gradVec (specApprox3DR L c N) (boxPoint b3 j (L / 2) y) j) ^ 2) atTop (𝓝 0)
  simp_rw [frontFace_integral_specApprox3DR_eq_sum hL c]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C_tail : ℝ := 3 * (4 * L / Real.pi ^ 2)
  have hCt : 0 < C_tail := by positivity
  have hcsum := summable_sq_sineCoeffR hL F
  have hhas : Tendsto (fun K => ∑ m ∈ cubeFinset3 K, (c m) ^ 2) atTop
      (𝓝 (∑' m : Fin 3 → ℕ, (c m) ^ 2)) :=
    hcsum.hasSum.comp tendsto_cubeFinset3
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hhas (ε / (2 * C_tail)) (by positivity)
  have htail_bd : ∀ N : ℕ, K ≤ N →
      ∑ m ∈ cubeFinset3 N \ cubeFinset3 K, (c m) ^ 2 < ε / (2 * C_tail) := fun N hKN => by
    have hK0 := hK K le_rfl
    have hleN : ∑ m ∈ cubeFinset3 N, (c m) ^ 2 ≤ ∑' m : Fin 3 → ℕ, (c m) ^ 2 :=
      hcsum.sum_le_tsum (cubeFinset3 N) (fun _ _ => sq_nonneg _)
    have hleK : ∑ m ∈ cubeFinset3 K, (c m) ^ 2 ≤ ∑' m : Fin 3 → ℕ, (c m) ^ 2 :=
      hcsum.sum_le_tsum (cubeFinset3 K) (fun _ _ => sq_nonneg _)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hleK), neg_sub] at hK0
    rw [Finset.sum_sdiff_eq_sub (cubeFinset3_mono hKN)]
    linarith
  have hhead_tend : Tendsto (fun N => ∑ j : Fin 3, ∑ k ∈ cubeFinset2 K,
      (frontCoeffR L c N j k) ^ 2) atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero Finset.univ
      (fun j N => ∑ k ∈ cubeFinset2 K, (frontCoeffR L c N j k) ^ 2)
      fun j _ => tendsto_finset_sum_zero (cubeFinset2 K)
        (fun k N => (frontCoeffR L c N j k) ^ 2) fun k _ => ?_
    have hsq := (hmode_zero j k).pow 2
    rwa [zero_pow (by norm_num : 2 ≠ 0)] at hsq
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hhead_tend (ε / 2) (by positivity)
  refine ⟨max K N₁, fun N hN => ?_⟩
  have hKN : K ≤ N := le_trans (le_max_left _ _) hN
  have hN1N : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hhead : ∑ j : Fin 3, ∑ k ∈ cubeFinset2 K, (frontCoeffR L c N j k) ^ 2 < ε / 2 := by
    have h := hN₁ N hN1N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
    exact h
  have hsub2 : cubeFinset2 K ⊆ cubeFinset2 N := fun k hk => by
    rw [mem_cubeFinset2_iff] at hk ⊢; exact fun i => lt_of_lt_of_le (hk i) hKN
  have hsplit_j : ∀ j : Fin 3,
      ∑ k ∈ cubeFinset2 N, (frontCoeffR L c N j k) ^ 2 =
        (∑ k ∈ cubeFinset2 K, (frontCoeffR L c N j k) ^ 2) +
        (∑ k ∈ cubeFinset2 N \ cubeFinset2 K, (frontCoeffR L c N j k) ^ 2) := fun j => by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub2]
  have htail_j : ∀ j : Fin 3,
      ∑ k ∈ cubeFinset2 N \ cubeFinset2 K, (frontCoeffR L c N j k) ^ 2 ≤
        (4 * L / Real.pi ^ 2) * ∑ m ∈ cubeFinset3 N \ cubeFinset3 K, (c m) ^ 2 := fun j => by
    calc ∑ k ∈ cubeFinset2 N \ cubeFinset2 K, (frontCoeffR L c N j k) ^ 2
        ≤ ∑ k ∈ cubeFinset2 N \ cubeFinset2 K,
            (4 * L / Real.pi ^ 2) * ∑ n ∈ Finset.range N, (c (j.insertNth n k)) ^ 2 :=
          Finset.sum_le_sum fun k _ => sq_frontCoeffR_le hL c N j k
      _ = (4 * L / Real.pi ^ 2) *
            ∑ k ∈ cubeFinset2 N \ cubeFinset2 K, ∑ n ∈ Finset.range N, (c (j.insertNth n k)) ^ 2 :=
          (Finset.mul_sum ..).symm
      _ ≤ (4 * L / Real.pi ^ 2) * ∑ m ∈ cubeFinset3 N \ cubeFinset3 K, (c m) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Finset.sum_product']
          have hinj : Set.InjOn (fun p : (Fin 2 → ℕ) × ℕ => j.insertNth (α := fun _ => ℕ) p.2 p.1)
              ↑((cubeFinset2 N \ cubeFinset2 K) ×ˢ Finset.range N) := by
            intro p₁ _ p₂ _ heq
            have hn : p₁.2 = p₂.2 := by have h := congr_fun heq j; simpa using h
            have hk : p₁.1 = p₂.1 := by
              funext r; have h := congr_fun heq (j.succAbove r); simpa using h
            exact Prod.ext hk hn
          rw [← Finset.sum_image (f := fun m : Fin 3 → ℕ => (c m) ^ 2) hinj]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨⟨k, n⟩, hkn, rfl⟩
          simp only [Finset.mem_product, Finset.mem_sdiff, mem_cubeFinset2_iff,
            Finset.mem_range] at hkn
          rw [Finset.mem_sdiff, mem_cubeFinset3_iff, mem_cubeFinset3_iff]
          refine ⟨fun i => ?_, fun hall => hkn.1.2 fun r => by simpa using hall (j.succAbove r)⟩
          refine Fin.succAboveCases j ?_ ?_ i
          · simpa using hkn.2
          · intro r; simpa using hkn.1.1 r
  have htail_sum : ∑ j : Fin 3, ∑ k ∈ cubeFinset2 N \ cubeFinset2 K, (frontCoeffR L c N j k) ^ 2 <
      ε / 2 := by
    calc ∑ j : Fin 3, ∑ k ∈ cubeFinset2 N \ cubeFinset2 K, (frontCoeffR L c N j k) ^ 2
        ≤ ∑ _j : Fin 3, (4 * L / Real.pi ^ 2) * ∑ m ∈ cubeFinset3 N \ cubeFinset3 K, (c m) ^ 2 :=
          Finset.sum_le_sum fun j _ => htail_j j
      _ = C_tail * ∑ m ∈ cubeFinset3 N \ cubeFinset3 K, (c m) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C_tail]
          push_cast; ring
      _ < C_tail * (ε / (2 * C_tail)) := mul_lt_mul_of_pos_left (htail_bd N hKN) hCt
      _ = ε / 2 := by field_simp [hCt.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [hsplit_j]
  rw [Finset.sum_add_distrib]
  linarith

/-- Complex spectral approximant built from real & imaginary `specApprox3DR` components. -/
noncomputable def specApprox3DC (L : ℝ) (cr ci : (Fin 3 → ℕ) → ℝ) (N : ℕ) (x : R3) : ℂ :=
  ((specApprox3DR L cr N x : ℝ) : ℂ) + Complex.I * ((specApprox3DR L ci N x : ℝ) : ℂ)

/-- **Complex Spectral Approximant Package for Bukhgeim–Uhlmann:**
Given `w_re, w_im ∈ H¹₀(Q_L)` and `F_re, F_im ∈ L²(Q_L; ℝ)` satisfying the weak Poisson equation
against every `φ ∈ C²(ℝ³, ℝ)` vanishing on ONLY the 3 unmeasured back faces `Γ_-`, the smooth
zero-boundary functions `w_N := specApprox3DC L (sineCoeffR L F_re) (sineCoeffR L F_im) N` satisfy:
1. `ContDiff ℝ 2 (w_N N)` and `VanishesOnBoxBdry3D L (w_N N)`,
2. `∫_{Q_L} ‖w_N - (w_re + i w_im)‖² → 0`,
3. `∫_{Q_L} ‖-Δ w_N - (F_re + i F_im)‖² → 0`,
4. `frontFaceBdryNormSq L (w_N N) → 0` as `N → ∞`! -/
theorem specApprox3DC_package {L : ℝ} (hL : 0 < L)
    {w_re w_im : H1Box3 L} (hw_re : w_re ∈ H10Box3 L hL) (hw_im : w_im ∈ H10Box3 L hL)
    {F_re F_im : Lp ℝ 2 (μBox3 L)}
    (hweak_re : ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBackFaces3D L φ →
      (∫ x in boxSetND b3 L,
          ∑ i : Fin 3, (w_re.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
        ∫ x in boxSetND b3 L, (F_re : R3 → ℝ) x * φ x)
    (hweak_im : ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBackFaces3D L φ →
      (∫ x in boxSetND b3 L,
          ∑ i : Fin 3, (w_im.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
        ∫ x in boxSetND b3 L, (F_im : R3 → ℝ) x * φ x) :
    let wN := specApprox3DC L (sineCoeffR L F_re) (sineCoeffR L F_im)
    (∀ N, ContDiff ℝ 2 (wN N)) ∧
    (∀ N, VanishesOnBoxBdry3D L (wN N)) ∧
    Tendsto (fun N => ∫ x in boxSetND e3 L,
        ‖wN N x - (((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) -
          Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun N => ∫ x in boxSetND e3 L,
        ‖-laplacian (wN N) x - ((((F_re : R3 → ℝ) x : ℝ) : ℂ) +
          Complex.I * (((F_im : R3 → ℝ) x : ℝ) : ℂ))‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun N => frontFaceBdryNormSq L (wN N)) atTop (𝓝 0) := by
  intro wN
  let cr := sineCoeffR L F_re
  let ci := sineCoeffR L F_im
  have hcd_re : ∀ N, ContDiff ℝ 2 (specApprox3DR L cr N) := fun N => contDiff_specApprox3DR L cr N
  have hcd_im : ∀ N, ContDiff ℝ 2 (specApprox3DR L ci N) := fun N => contDiff_specApprox3DR L ci N
  have hcd_wN : ∀ N, ContDiff ℝ 2 (wN N) := fun N =>
    (Complex.ofRealCLM.contDiff.comp (hcd_re N)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hcd_im N)))
  have hbd_wN : ∀ N, VanishesOnBoxBdry3D L (wN N) := fun N j y _ => by
    have hzero_r : ∀ (c : (Fin 3 → ℕ) → ℝ),
        specApprox3DR L c N (boxPoint b3 j (L / 2) y) = 0 ∧
        specApprox3DR L c N (boxPoint b3 j (-L / 2) y) = 0 := fun c => by
      constructor
      · refine Finset.sum_eq_zero fun m _ => ?_
        have hm0 : sineMode3D L m (boxPoint b3 j (L / 2) y) = 0 := by
          unfold sineMode3D
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by
            rw [boxPoint_b3_apply_same, sineMode1D_pos_half hL])
        rw [hm0, mul_zero]
      · refine Finset.sum_eq_zero fun m _ => ?_
        have hm0 : sineMode3D L m (boxPoint b3 j (-L / 2) y) = 0 := by
          unfold sineMode3D
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by
            rw [boxPoint_b3_apply_same, sineMode1D_neg_half])
        rw [hm0, mul_zero]
    obtain ⟨hrp, hrn⟩ := hzero_r cr
    obtain ⟨hip, hin⟩ := hzero_r ci
    exact ⟨by change ((specApprox3DR L cr N (boxPoint b3 j (L / 2) y) : ℝ) : ℂ) +
                Complex.I * ((specApprox3DR L ci N (boxPoint b3 j (L / 2) y) : ℝ) : ℂ) = 0
              rw [hrp, hip]; simp,
      by change ((specApprox3DR L cr N (boxPoint b3 j (-L / 2) y) : ℝ) : ℂ) +
                Complex.I * ((specApprox3DR L ci N (boxPoint b3 j (-L / 2) y) : ℝ) : ℂ) = 0
         rw [hrn, hin]; simp⟩
  refine ⟨hcd_wN, hbd_wN, ?_, ?_, ?_⟩
  · -- L² value convergence
    have hwm_re : ∀ m : Fin 3 → ℕ, (∫ x in boxSetND b3 L, ∑ i : Fin 3,
        (w_re.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec (sineMode3D L m) x i) =
        ∫ x in boxSetND b3 L, (F_re : R3 → ℝ) x * sineMode3D L m x := fun m =>
      hweak_re (sineMode3D L m) ((contDiff_sineMode3D L m).of_le (by simp))
        (vanishesBackFaces3D_sineMode3D L m)
    have hwm_im : ∀ m : Fin 3 → ℕ, (∫ x in boxSetND b3 L, ∑ i : Fin 3,
        (w_im.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec (sineMode3D L m) x i) =
        ∫ x in boxSetND b3 L, (F_im : R3 → ℝ) x * sineMode3D L m x := fun m =>
      hweak_im (sineMode3D L m) ((contDiff_sineMode3D L m).of_le (by simp))
        (vanishesBackFaces3D_sineMode3D L m)
    have ht_re := tendsto_embH1_specApprox3DR hL hw_re hwm_re
    have ht_im := tendsto_embH1_specApprox3DR hL hw_im hwm_im
    have h0_val : h1ValNormSq L 0 = 0 := by simp [h1ValNormSq]
    have hv_re : Tendsto (fun N =>
        h1ValNormSq L (embH1 L hL (specApprox3DR L cr N) ((hcd_re N).of_le (by norm_num)) - w_re))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun N =>
          embH1 L hL (specApprox3DR L cr N) ((hcd_re N).of_le (by norm_num)) - w_re)
          atTop (𝓝 0) := by
        simpa [sub_self] using ht_re.sub (tendsto_const_nhds (x := w_re))
      rw [← h0_val]
      exact ((continuous_h1ValNormSq L).tendsto 0).comp hsub
    have hv_im : Tendsto (fun N =>
        h1ValNormSq L (embH1 L hL (specApprox3DR L ci N) ((hcd_im N).of_le (by norm_num)) - w_im))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun N =>
          embH1 L hL (specApprox3DR L ci N) ((hcd_im N).of_le (by norm_num)) - w_im)
          atTop (𝓝 0) := by
        simpa [sub_self] using ht_im.sub (tendsto_const_nhds (x := w_im))
      rw [← h0_val]
      exact ((continuous_h1ValNormSq L).tendsto 0).comp hsub
    have hsum : Tendsto (fun N =>
        h1ValNormSq L (embH1 L hL (specApprox3DR L cr N) ((hcd_re N).of_le (by norm_num)) - w_re) +
        h1ValNormSq L (embH1 L hL (specApprox3DR L ci N) ((hcd_im N).of_le (by norm_num)) - w_im))
        atTop (𝓝 0) := by simpa using hv_re.add hv_im
    refine hsum.congr fun N => ?_
    have hval_int : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 1 g) (u : H1Box3 L),
        h1ValNormSq L (embH1 L hL g hg - u) =
          ∫ x in boxSetND b3 L, (g x - (u.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 := by
      intro g hg u
      unfold h1ValNormSq
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [valProjCLM.coeFn_compLp (embH1 L hL g hg - u).1,
        Lp.coeFn_sub (embH1 L hL g hg).1 u.1,
        (memLp_two_μBox3_of_continuous L (continuous_jet4 hg)).coeFn_toLp] with x h1 h2 h3
      change inner ℝ ((valProjCLM.compLp (embH1 L hL g hg - u).1) x)
        ((valProjCLM.compLp (embH1 L hL g hg - u).1) x) = _
      have h2' : ((embH1 L hL g hg - u).1 : R3 → EuclideanSpace ℝ (Fin 4)) x =
          (embH1 L hL g hg).1 x - u.1 x := h2
      have h3' : ((embH1 L hL g hg).1 : R3 → EuclideanSpace ℝ (Fin 4)) x = jet4 g x := h3
      rw [h1, h2', h3']; simp [valProjCLM, jet4, sq]
    rw [hval_int _ _ w_re, hval_int _ _ w_im]
    have hi_re : IntegrableOn (fun x =>
        (specApprox3DR L cr N x - (w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2)
        (boxSetND b3 L) volume :=
      ((memLp_two_μBox3_of_continuous L (hcd_re N).continuous).sub
        (memLp_h1_coord L w_re 0)).integrable_sq
    have hi_im : IntegrableOn (fun x =>
        (specApprox3DR L ci N x - (w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2)
        (boxSetND b3 L) volume :=
      ((memLp_two_μBox3_of_continuous L (hcd_im N).continuous).sub
        (memLp_h1_coord L w_im 0)).integrable_sq
    rw [← integral_add hi_re hi_im]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    dsimp only [wN, specApprox3DC]
    have hdiff : ((specApprox3DR L cr N x : ℝ) : ℂ) +
        Complex.I * ((specApprox3DR L ci N x : ℝ) : ℂ) -
        (((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) -
        Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) =
      ((specApprox3DR L cr N x - (w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
        ((specApprox3DR L ci N x -
          (w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hdiff, Complex.sq_norm, Complex.normSq_add_mul_I]
  · -- L² Laplacian convergence
    have ht_re := tendsto_sinePartialSumR_L2 hL F_re
    have ht_im := tendsto_sinePartialSumR_L2 hL F_im
    have hsum : Tendsto (fun N =>
        (∫ x in boxSetND b3 L, (sinePartialSumR L cr N x - (F_re : R3 → ℝ) x) ^ 2) +
        (∫ x in boxSetND b3 L, (sinePartialSumR L ci N x - (F_im : R3 → ℝ) x) ^ 2))
        atTop (𝓝 0) := by simpa using ht_re.add ht_im
    refine hsum.congr fun N => ?_
    have hlap_wN : ∀ x, -laplacian (wN N) x =
        ((sinePartialSumR L cr N x : ℝ) : ℂ) +
          Complex.I * ((sinePartialSumR L ci N x : ℝ) : ℂ) := fun x => by
      have hre_c : ContDiff ℝ 2 (fun z => (specApprox3DR L cr N z : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hcd_re N)
      have him_c : ContDiff ℝ 2 (fun z => (specApprox3DR L ci N z : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hcd_im N)
      have hlin : laplacian (wN N) x =
          laplacian (fun z => (specApprox3DR L cr N z : ℂ)) x +
            Complex.I * laplacian (fun z => (specApprox3DR L ci N z : ℂ)) x := by
        rw [laplacian_eq_sum_dirDeriv2 b3, laplacian_eq_sum_dirDeriv2 b3,
          laplacian_eq_sum_dirDeriv2 b3, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← dirDeriv_dirDeriv b3 j (hcd_wN N) x, ← dirDeriv_dirDeriv b3 j hre_c x,
          ← dirDeriv_dirDeriv b3 j him_c x]
        have hfun : dirDeriv b3 j (wN N) = fun z =>
            dirDeriv b3 j (fun y => (specApprox3DR L cr N y : ℂ)) z +
              Complex.I * dirDeriv b3 j (fun y => (specApprox3DR L ci N y : ℂ)) z := by
          funext z
          have hw_eq : wN N = fun y => ((specApprox3DR L cr N y : ℝ) : ℂ) +
              Complex.I * ((specApprox3DR L ci N y : ℝ) : ℂ) := rfl
          rw [hw_eq, dirDeriv_add b3 j (hre_c.differentiable (by norm_num) z)
              ((contDiff_const.mul him_c).differentiable (by norm_num) z),
            dirDeriv_const_mul b3 j Complex.I (him_c.differentiable (by norm_num) z)]
        rw [hfun]
        have hd1 : DifferentiableAt ℝ (dirDeriv b3 j (fun y => (specApprox3DR L cr N y : ℂ))) x :=
          (contDiff_dirDeriv b3 j hre_c).differentiable one_ne_zero x
        have hd2 : DifferentiableAt ℝ (dirDeriv b3 j (fun y => (specApprox3DR L ci N y : ℂ))) x :=
          (contDiff_dirDeriv b3 j him_c).differentiable one_ne_zero x
        rw [dirDeriv_add b3 j hd1 (hd2.const_mul Complex.I),
          dirDeriv_const_mul b3 j Complex.I hd2]
      rw [hlin]
      have hr := neg_laplacian_specApprox3DR_complex hL cr N x
      have hi := neg_laplacian_specApprox3DR_complex hL ci N x
      linear_combination hr + Complex.I * hi
    have hi_re : IntegrableOn (fun x => (sinePartialSumR L cr N x - (F_re : R3 → ℝ) x) ^ 2)
        (boxSetND b3 L) volume :=
      ((memLp_two_μBox3_of_continuous L (continuous_finsetSum_pd _ fun m _ =>
        continuous_const.mul (contDiff_sineMode3D L m).continuous)).sub
        (Lp.memLp F_re)).integrable_sq
    have hi_im : IntegrableOn (fun x => (sinePartialSumR L ci N x - (F_im : R3 → ℝ) x) ^ 2)
        (boxSetND b3 L) volume :=
      ((memLp_two_μBox3_of_continuous L (continuous_finsetSum_pd _ fun m _ =>
        continuous_const.mul (contDiff_sineMode3D L m).continuous)).sub
        (Lp.memLp F_im)).integrable_sq
    rw [← integral_add hi_re hi_im]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [hlap_wN x]
    have hdiff : ((sinePartialSumR L cr N x : ℝ) : ℂ) +
        Complex.I * ((sinePartialSumR L ci N x : ℝ) : ℂ) -
        ((((F_re : R3 → ℝ) x : ℝ) : ℂ) + Complex.I * (((F_im : R3 → ℝ) x : ℝ) : ℂ)) =
      ((sinePartialSumR L cr N x - (F_re : R3 → ℝ) x : ℝ) : ℂ) +
        ((sinePartialSumR L ci N x - (F_im : R3 → ℝ) x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hdiff, Complex.sq_norm, Complex.normSq_add_mul_I]
  · -- Front-face trace convergence to 0
    have ht_re := tendsto_frontFace_sq_specApprox3DR_zero hL hw_re hweak_re
    have ht_im := tendsto_frontFace_sq_specApprox3DR_zero hL hw_im hweak_im
    have hsum : Tendsto (fun N =>
        (∑ j : Fin 3, ∫ y in boxCube 2 L,
          (gradVec (specApprox3DR L cr N) (boxPoint b3 j (L / 2) y) j) ^ 2) +
        (∑ j : Fin 3, ∫ y in boxCube 2 L,
          (gradVec (specApprox3DR L ci N) (boxPoint b3 j (L / 2) y) j) ^ 2)) atTop (𝓝 0) := by
      simpa using ht_re.add ht_im
    refine hsum.congr fun N => ?_
    unfold frontFaceBdryNormSq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdir : ∀ x : R3, dirDeriv e3 j (wN N) x =
        ((gradVec (specApprox3DR L cr N) x j : ℝ) : ℂ) +
          ((gradVec (specApprox3DR L ci N) x j : ℝ) : ℂ) * Complex.I := fun x => by
      have hre_c : ContDiff ℝ 1 (fun z => (specApprox3DR L cr N z : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ((hcd_re N).of_le (by norm_num))
      have him_c : ContDiff ℝ 1 (fun z => (specApprox3DR L ci N z : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ((hcd_im N).of_le (by norm_num))
      have hw_eq : wN N = fun y => ((specApprox3DR L cr N y : ℝ) : ℂ) +
          Complex.I * ((specApprox3DR L ci N y : ℝ) : ℂ) := rfl
      rw [hw_eq, dirDeriv_add b3 j (hre_c.differentiable one_ne_zero x)
          ((contDiff_const.mul him_c).differentiable one_ne_zero x),
        dirDeriv_const_mul b3 j Complex.I (him_c.differentiable one_ne_zero x),
        dirDeriv_ofReal_R3 ((hcd_re N).of_le (by norm_num)) j x,
        dirDeriv_ofReal_R3 ((hcd_im N).of_le (by norm_num)) j x]
      ring
    have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
    have hbp_c : Continuous (fun y : Fin 2 → ℝ => boxPoint b3 j (L / 2) y) :=
      continuous_boxPoint b3 j (L / 2)
    have hi_re : IntegrableOn (fun y : Fin 2 → ℝ =>
        (gradVec (specApprox3DR L cr N) (boxPoint b3 j (L / 2) y) j) ^ 2) (boxCube 2 L) volume :=
      ((((continuous_gradVec_coord_h1 ((hcd_re N).of_le (by norm_num)) j).comp hbp_c).pow 2
        ).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
    have hi_im : IntegrableOn (fun y : Fin 2 → ℝ =>
        (gradVec (specApprox3DR L ci N) (boxPoint b3 j (L / 2) y) j) ^ 2) (boxCube 2 L) volume :=
      ((((continuous_gradVec_coord_h1 ((hcd_im N).of_le (by norm_num)) j).comp hbp_c).pow 2
        ).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
    rw [← integral_add hi_re hi_im]
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
    rw [hdir, Complex.sq_norm, Complex.normSq_add_mul_I]

end SpectralApproximantsAndFrontFaceLimit3D

/-! ## Section 3: Rotated `ω`-Aligned Smooth CGO Quasimodes & 1D Face Trace Bound -/

section RotatedCGOQuasimodesAndFaceTrace3D

/-- Standard 3D Euclidean cross product `u × v` on `R3`. -/
def cross3 (u v : R3) : R3 :=
  mkR3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

lemma inner_cross3_left (u v : R3) : ⟪cross3 u v, u⟫ = 0 := by
  rw [inner_R3_eq_sum, Fin.sum_univ_three]
  simp only [cross3, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]; ring

lemma inner_cross3_right (u v : R3) : ⟪cross3 u v, v⟫ = 0 := by
  rw [inner_R3_eq_sum, Fin.sum_univ_three]
  simp only [cross3, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]; ring

lemma norm_sq_cross3 (u v : R3) : ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [norm_sq_R3_eq_sum, norm_sq_R3_eq_sum, norm_sq_R3_eq_sum, inner_R3_eq_sum,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [cross3, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]; ring

/-- Orthonormal basis of `ℝ³` with `b 0 = -ζ / ‖ζ‖`, `b 1 = ω × (-ζ / ‖ζ‖)`, and `b 2 = ω`,
aligning the Faddeev CGO exponential direction (`idx2`) with ANY unit vector `ω ⊥ ζ`. -/
noncomputable def rotBasis3D {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0) :
    OrthonormalBasis (Fin 3) ℝ R3 := by
  let e0 : R3 := -(‖ζ‖⁻¹ • ζ)
  let e1 : R3 := cross3 ω e0
  let v : Fin 3 → R3 := ![e0, e1, ω]
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have he0_norm : ‖e0‖ = 1 := by
    dsimp only [e0]
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hζn),
      inv_mul_cancel₀ hζn.ne']
  have hωe0 : ⟪ω, e0⟫ = 0 := by
    dsimp only [e0]
    rw [inner_neg_right, real_inner_smul_right, horth, mul_zero, neg_zero]
  have he1_norm : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by
      dsimp only [e1]; rw [norm_sq_cross3, hω, he0_norm, hωe0]; ring
    nlinarith [norm_nonneg e1]
  have hv0 : v 0 = e0 := rfl
  have hv1 : v 1 = e1 := rfl
  have hv2 : v 2 = ω := rfl
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [hv0]; simp only [↓reduceIte, real_inner_self_eq_norm_sq, he0_norm, one_pow]
    · rw [hv0, hv1]; split_ifs with h
      · exact absurd h (by decide)
      · rw [real_inner_comm]; exact inner_cross3_right ω e0
    · rw [hv0, hv2]; split_ifs with h
      · exact absurd h (by decide)
      · rw [real_inner_comm]; exact hωe0
    · rw [hv1, hv0]; split_ifs with h
      · exact absurd h (by decide)
      · exact inner_cross3_right ω e0
    · rw [hv1]; simp only [↓reduceIte, real_inner_self_eq_norm_sq, he1_norm, one_pow]
    · rw [hv1, hv2]; split_ifs with h
      · exact absurd h (by decide)
      · exact inner_cross3_left ω e0
    · rw [hv2, hv0]; split_ifs with h
      · exact absurd h (by decide)
      · exact hωe0
    · rw [hv2, hv1]; split_ifs with h
      · exact absurd h (by decide)
      · rw [real_inner_comm]; exact inner_cross3_left ω e0
    · rw [hv2]; simp only [↓reduceIte, real_inner_self_eq_norm_sq, hω, one_pow]
  refine OrthonormalBasis.mk hon ?_
  rw [top_le_iff]
  exact hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)

lemma rotBasis3D_apply_0 {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0) :
    rotBasis3D hζ hω horth 0 = -(‖ζ‖⁻¹ • ζ) := by
  unfold rotBasis3D; simp

lemma rotBasis3D_apply_2 {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0) :
    rotBasis3D hζ hω horth 2 = ω := by
  unfold rotBasis3D; simp

/-- Linear isometry `T : R3 ≃ₗᵢ[ℝ] R3` mapping the canonical CGO frame `cgoFrameND hd3 (‖ζ‖ • b3 0)`
onto `rotBasis3D hζ hω horth`, sending `‖ζ‖ • b3 0 ↦ -ζ` and `idx2 ↦ ω`. -/
noncomputable def cgoRotIso {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0) :
    R3 ≃ₗᵢ[ℝ] R3 :=
  (cgoFrameND hd3 (‖ζ‖ • b3 0)).equiv (rotBasis3D hζ hω horth) (Equiv.refl (Fin 3))

lemma cgoRotIso_apply_xi0 {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0) :
    cgoRotIso hζ hω horth (‖ζ‖ • b3 0) = -ζ := by
  set ξ₀ : R3 := ‖ζ‖ • b3 0
  set b_src := cgoFrameND hd3 ξ₀
  have hζn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have hξ₀_norm : ‖ξ₀‖ = ‖ζ‖ := by
    dsimp only [ξ₀]; rw [norm_smul, b3.orthonormal.1 0, mul_one, Real.norm_of_nonneg hζn.le]
  have hξ₀_eq : ξ₀ = ‖ζ‖ • b_src 0 := by
    have hsum := (b_src.sum_repr' ξ₀).symm
    rw [Fin.sum_univ_three] at hsum
    have h0 : ⟪b_src 0, ξ₀⟫ = ‖ζ‖ := by
      rw [real_inner_comm]; exact (cgoFrameND_inner_zero hd3 ξ₀).trans hξ₀_norm
    have h1 : ⟪b_src 1, ξ₀⟫ = 0 := by
      rw [real_inner_comm]; exact cgoFrameND_inner_ne_zero hd3 ξ₀ (by decide)
    have h2 : ⟪b_src 2, ξ₀⟫ = 0 := by
      rw [real_inner_comm]; exact cgoFrameND_inner_ne_zero hd3 ξ₀ (by decide)
    rw [h0, h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hsum
    exact hsum
  conv_lhs => rw [hξ₀_eq]
  rw [map_smul]
  have hT0 : cgoRotIso hζ hω horth (b_src 0) = -(‖ζ‖⁻¹ • ζ) := by
    unfold cgoRotIso; dsimp only [b_src, ξ₀]; simp [rotBasis3D_apply_0]
  rw [hT0, smul_neg, smul_smul, mul_inv_cancel₀ hζn.ne', one_smul]

lemma cgoRotIso_apply_idx2 {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0) :
    cgoRotIso hζ hω horth (cgoFrameND hd3 (‖ζ‖ • b3 0) (idx2 hd3)) = ω := by
  unfold cgoRotIso; simp [idx2, rotBasis3D_apply_2]

/-- Rotated CGO plane wave `W(σ, x) = exp (i ⟨z(‖ζ‖ e₀, s, σ), T⁻¹ x⟩)`. -/
noncomputable def rotPlaneWave3D {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0)
    (s σ : ℝ) (x : R3) : ℂ :=
  cgoPlaneWaveND (cgoSignedVec3D (‖ζ‖ • b3 0) s σ) ((cgoRotIso hζ hω horth).symm x)

lemma norm_rotPlaneWave3D {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0)
    (s σ : ℝ) (x : R3) :
    ‖rotPlaneWave3D hζ hω horth s σ x‖ =
      Real.exp (-(σ * cgoBetaND (‖ζ‖ • b3 0) s) * ⟪ω, x⟫) := by
  unfold rotPlaneWave3D cgoPlaneWaveND
  rw [Complex.norm_exp]
  congr 1
  have hre : (Complex.I * evalRND (cgoSignedVec3D (‖ζ‖ • b3 0) s σ)
      ((cgoRotIso hζ hω horth).symm x)).re =
      -⟪(cgoSignedVec3D (‖ζ‖ • b3 0) s σ).im, (cgoRotIso hζ hω horth).symm x⟫ := by
    unfold evalRND; simp [Complex.mul_re]
  rw [hre]
  change -⟪(σ * cgoBetaND (‖ζ‖ • b3 0) s) • cgoFrameND hd3 (‖ζ‖ • b3 0) (idx2 hd3),
      (cgoRotIso hζ hω horth).symm x⟫ = _
  rw [real_inner_smul_left, ← (cgoRotIso hζ hω horth).inner_map_map,
    cgoRotIso_apply_idx2, LinearIsometryEquiv.apply_symm_apply]
  ring

lemma rotPlaneWave3D_mul {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0)
    (s : ℝ) (x : R3) :
    rotPlaneWave3D hζ hω horth s 1 x * rotPlaneWave3D hζ hω horth s (-1) x =
      Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) := by
  unfold rotPlaneWave3D
  rw [cgoPlaneWaveND_signed_mul]
  congr 1
  have hin : ⟪‖ζ‖ • b3 0, (cgoRotIso hζ hω horth).symm x⟫ = -⟪ζ, x⟫ := by
    rw [← (cgoRotIso hζ hω horth).inner_map_map, cgoRotIso_apply_xi0,
      LinearIsometryEquiv.apply_symm_apply, inner_neg_left]
  rw [hin]; push_cast; ring

lemma measurePreserving_iso3D (T : R3 ≃ₗᵢ[ℝ] R3) : MeasurePreserving T volume volume := by
  have hcomp : (T : R3 → R3) = (b3.map T).repr.symm ∘ b3.repr := by
    funext x
    apply (b3.map T).repr.injective
    simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    ext j
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.map_apply, T.inner_map_map]
  rw [hcomp]
  exact (b3.map T).measurePreserving_repr_symm.comp b3.measurePreserving_repr

lemma iso3D_boxSetND_subset {L : ℝ} (hL : 0 < L) (T : R3 ≃ₗᵢ[ℝ] R3) :
    T '' boxSetND b3 L ⊆ boxSetND b3 (2 * L) := by
  rintro _ ⟨x, hx, rfl⟩ j
  have hnx : ‖x‖ ≤ (Real.sqrt 3 / 2) * L := by
    have hsq : ‖x‖ ^ 2 ≤ ((Real.sqrt 3 / 2) * L) ^ 2 := by
      rw [norm_sq_R3_eq_sum]
      have ht : ∀ i : Fin 3, (x i) ^ 2 ≤ (L / 2) ^ 2 := fun i => by
        have hi := mem_boxSetND_b3_iff_pd.mp hx i
        have habs : |x i| ≤ L / 2 := abs_le.mpr ⟨by linarith [hi.1], hi.2⟩
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc ∑ i : Fin 3, (x i) ^ 2 ≤ ∑ _i : Fin 3, (L / 2) ^ 2 :=
            Finset.sum_le_sum fun i _ => ht i
        _ = 3 * (L / 2) ^ 2 := by simp
        _ = ((Real.sqrt 3 / 2) * L) ^ 2 := by
            symm; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    nlinarith [norm_nonneg x, show 0 ≤ (Real.sqrt 3 / 2) * L by positivity]
  have hsqrt3 : Real.sqrt 3 < 2 := by
    have h1 : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hT_lt : ‖T x‖ < L := by rw [T.norm_map]; nlinarith
  have hcs : |⟪b3 j, T x⟫| < L := by
    calc |⟪b3 j, T x⟫| ≤ ‖b3 j‖ * ‖T x‖ := abs_real_inner_le_norm _ _
      _ = ‖T x‖ := by rw [b3.orthonormal.1 j, one_mul]
      _ < L := hT_lt
  have hab := abs_lt.mp hcs
  constructor <;> linarith

lemma setIntegral_boxSetND_comp_iso_le {L : ℝ} (hL : 0 < L) (T : R3 ≃ₗᵢ[ℝ] R3)
    {f : R3 → ℝ} (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x) :
    ∫ x in boxSetND b3 L, f (T x) ≤ ∫ y in boxSetND b3 (2 * L), f y := by
  have hmp := measurePreserving_iso3D T
  rw [← hmp.setIntegral_image_emb T.toHomeomorph.measurableEmbedding f (boxSetND b3 L)]
  exact setIntegral_mono_set (integrableOn_boxSetND_R_of_continuous (2 * L) hf)
    (Eventually.of_forall hnn) (Eventually.of_forall (iso3D_boxSetND_subset hL T))

lemma dirDeriv_comp_iso (T : R3 ≃ₗᵢ[ℝ] R3) (j : Fin 3) {f : R3 → ℂ} (hf : ContDiff ℝ 1 f)
    (x : R3) :
    dirDeriv b3 j (fun z => f (T z)) x = dirDeriv (b3.map T) j f (T x) := by
  unfold dirDeriv
  have hfd : HasFDerivAt (fun z => f (T z))
      ((fderiv ℝ f (T x)).comp T.toContinuousLinearMap) x :=
    (hf.differentiable one_ne_zero (T x)).hasFDerivAt.comp x T.toContinuousLinearMap.hasFDerivAt
  rw [hfd.fderiv]; rfl

lemma laplacian_comp_iso (T : R3 ≃ₗᵢ[ℝ] R3) {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (x : R3) :
    laplacian (fun z => f (T z)) x = laplacian f (T x) := by
  have hfT : ContDiff ℝ 2 (fun z => f (T z)) := hf.comp T.toContinuousLinearMap.contDiff
  rw [laplacian_eq_sum_dirDeriv2 b3, laplacian_eq_sum_dirDeriv2 (b3.map T)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← dirDeriv_dirDeriv b3 j hfT x, ← dirDeriv_dirDeriv (b3.map T) j hf (T x)]
  have hfun : dirDeriv b3 j (fun z => f (T z)) = fun z => dirDeriv (b3.map T) j f (T z) :=
    funext fun z => dirDeriv_comp_iso T j (hf.of_le (by norm_num)) z
  rw [hfun]
  exact dirDeriv_comp_iso T j (contDiff_dirDeriv (b3.map T) j hf) x

lemma liouvillePotentialReal_comp_iso (T : R3 ≃ₗᵢ[ℝ] R3) {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hγpos : ∀ z, 0 < γ z) (x : R3) :
    liouvillePotentialReal (fun z => γ (T z)) x = liouvillePotentialReal γ (T x) := by
  unfold liouvillePotentialReal liouvillePotential
  have hsq : realCondSqrt (fun z => γ (T z)) = fun z => realCondSqrt γ (T z) := rfl
  rw [hsq, laplacian_comp_iso T (contDiff_realCondSqrt hγ hγpos) x]

lemma sum_sq_dirDeriv_comp_iso (T : R3 ≃ₗᵢ[ℝ] R3) {f : R3 → ℂ} (hf : ContDiff ℝ 1 f) (x : R3) :
    ∑ j : Fin 3, ‖dirDeriv b3 j (fun z => f (T z)) x‖ ^ 2 =
      ∑ j : Fin 3, ‖dirDeriv b3 j f (T x)‖ ^ 2 := by
  have h1 : ∀ j : Fin 3, dirDeriv b3 j (fun z => f (T z)) x = dirDeriv (b3.map T) j f (T x) :=
    fun j => dirDeriv_comp_iso T j hf x
  simp_rw [h1]
  exact sum_sq_norm_clm_orthonormal (b3.map T) b3 (fderiv ℝ f (T x))

/-- **1D Back-Face Trace Inequality on `Q_L`:**
For any `L > 0`, coordinate `j : Fin 3`, and `C¹` complex function `f : R3 → ℂ`:
`∫_{Γ_{j,-}} ‖f‖² ≤ (2 / L) ∫_{Q_L} ‖f‖² + 2 L ∫_{Q_L} ‖∂_j f‖²`. -/
theorem face_trace_L2_le_3D {L : ℝ} (hL : 0 < L) (j : Fin 3) {f : R3 → ℂ} (hf : ContDiff ℝ 1 f) :
    ∫ y in boxCube 2 L, ‖f (boxPoint e3 j (-L / 2) y)‖ ^ 2 ≤
      (2 / L) * (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) +
        2 * L * (∫ x in boxSetND e3 L, ‖dirDeriv e3 j f x‖ ^ 2) := by
  have hcd_df : Continuous (dirDeriv e3 j f) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hiter_R : ∀ (g : R3 → ℝ), Continuous g →
      ∫ x in boxSetND e3 L, g x =
        ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), g (boxPoint e3 j t y) := fun g hg => by
    apply Complex.ofReal_injective
    have hc := integral_boxSetND_eq_iterated e3 hL j (Complex.continuous_ofReal.comp hg)
    dsimp only [Function.comp_apply] at hc
    rw [integral_complex_ofReal] at hc
    rw [hc, ← integral_complex_ofReal]
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
    rw [intervalIntegral.integral_ofReal]
  have hpt_y : ∀ y : Fin 2 → ℝ,
      ‖f (boxPoint e3 j (-L / 2) y)‖ ^ 2 ≤
        (2 / L) * (∫ t in (-L / 2)..(L / 2), ‖f (boxPoint e3 j t y)‖ ^ 2) +
          2 * L * (∫ t in (-L / 2)..(L / 2), ‖dirDeriv e3 j f (boxPoint e3 j t y)‖ ^ 2) := by
    intro y
    let g : ℝ → ℂ := fun t => f (boxPoint e3 j t y)
    let g' : ℝ → ℂ := fun t => dirDeriv e3 j f (boxPoint e3 j t y)
    have hbp_t : Continuous (fun t : ℝ => boxPoint e3 j t y) := by
      have hlin : (fun t : ℝ => boxPoint e3 j t y) = fun t => boxPoint e3 j 0 y + t • e3 j := by
        funext t; apply e3.repr.injective; ext k
        rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
          inner_add_right, real_inner_smul_right]
        refine Fin.succAboveCases j ?_ ?_ k
        · rw [boxPoint_inner_same, boxPoint_inner_same, real_inner_self_eq_norm_sq,
            e3.orthonormal.1 j]; ring
        · intro r
          rw [boxPoint_inner_succAbove, boxPoint_inner_succAbove,
            e3.orthonormal.2 (Fin.succAbove_ne j r)]; ring
      rw [hlin]; fun_prop
    have hg_cont : Continuous g := hf.continuous.comp hbp_t
    have hg'_cont : Continuous g' := hcd_df.comp hbp_t
    have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t =>
      (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_boxPoint e3 j y t)
    set I_d : ℝ := ∫ τ in (-L / 2)..(L / 2), ‖g' τ‖ ^ 2
    have hId_nn : 0 ≤ I_d :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have hcs_1d : (∫ τ in (-L / 2)..(L / 2), ‖g' τ‖) ^ 2 ≤ L * I_d := by
      have hquad : ∀ α : ℝ,
          0 ≤ L * α ^ 2 + 2 * (∫ τ in (-L / 2)..(L / 2), ‖g' τ‖) * α + I_d := fun α => by
        have hnn : 0 ≤ ∫ τ in (-L / 2)..(L / 2), (α + ‖g' τ‖) ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
        have hexp : (fun τ : ℝ => (α + ‖g' τ‖) ^ 2) =
            fun τ => α ^ 2 + (2 * α) * ‖g' τ‖ + ‖g' τ‖ ^ 2 := funext fun τ => by ring
        have hi0 : IntervalIntegrable (fun _ : ℝ => α ^ 2) volume (-L / 2) (L / 2) :=
          intervalIntegrable_const
        have hi1 : IntervalIntegrable (fun τ : ℝ => (2 * α) * ‖g' τ‖) volume (-L / 2) (L / 2) :=
          (continuous_const.mul hg'_cont.norm).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun τ : ℝ => ‖g' τ‖ ^ 2) volume (-L / 2) (L / 2) :=
          (hg'_cont.norm.pow 2).intervalIntegrable _ _
        rw [hexp, intervalIntegral.integral_add (hi0.add hi1) hi2,
          intervalIntegral.integral_add hi0 hi1, intervalIntegral.integral_const,
          intervalIntegral.integral_const_mul, smul_eq_mul] at hnn
        have hsub : L / 2 - -L / 2 = L := by ring
        rw [hsub] at hnn; dsimp only [I_d]; linarith
      have hspec := hquad (-(∫ τ in (-L / 2)..(L / 2), ‖g' τ‖) / L)
      have hsimp : L * (-(∫ τ in (-L / 2)..(L / 2), ‖g' τ‖) / L) ^ 2 +
            2 * (∫ τ in (-L / 2)..(L / 2), ‖g' τ‖) *
              (-(∫ τ in (-L / 2)..(L / 2), ‖g' τ‖) / L) + I_d =
          I_d - (∫ τ in (-L / 2)..(L / 2), ‖g' τ‖) ^ 2 / L := by field_simp [hL.ne']; ring
      rw [hsimp] at hspec
      have hmul := mul_nonneg hL.le hspec
      have hsimp2 : L * (I_d - (∫ τ in (-L / 2)..(L / 2), ‖g' τ‖) ^ 2 / L) =
          L * I_d - (∫ τ in (-L / 2)..(L / 2), ‖g' τ‖) ^ 2 := by field_simp [hL.ne']
      linarith
    have hpt_t : ∀ t ∈ Set.Icc (-L / 2) (L / 2),
        ‖g (-L / 2)‖ ^ 2 ≤ 2 * ‖g t‖ ^ 2 + 2 * L * I_d := fun t ht => by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -L / 2) (b := t)
        (fun τ _ => hderiv τ) (hg'_cont.intervalIntegrable _ _)
      have hgeq : g (-L / 2) = g t - ∫ τ in (-L / 2)..t, g' τ := by linear_combination hftc
      have hnorm_le : ‖g (-L / 2)‖ ≤ ‖g t‖ + ∫ τ in (-L / 2)..(L / 2), ‖g' τ‖ := by
        rw [hgeq]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        have h1 : ‖∫ τ in (-L / 2)..t, g' τ‖ ≤ ∫ τ in (-L / 2)..t, ‖g' τ‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
        have h2 : ∫ τ in (-L / 2)..t, ‖g' τ‖ ≤ ∫ τ in (-L / 2)..(L / 2), ‖g' τ‖ := by
          rw [← intervalIntegral.integral_add_adjacent_intervals (a := -L / 2) (b := t) (c := L / 2)
            (hg'_cont.norm.intervalIntegrable _ _) (hg'_cont.norm.intervalIntegrable _ _)]
          linarith [intervalIntegral.integral_nonneg (μ := volume) ht.2
            fun τ _ => norm_nonneg (g' τ)]
        exact h1.trans h2
      have hsq1 : ‖g (-L / 2)‖ ^ 2 ≤ (‖g t‖ + ∫ τ in (-L / 2)..(L / 2), ‖g' τ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have hsq2 : (‖g t‖ + ∫ τ in (-L / 2)..(L / 2), ‖g' τ‖) ^ 2 ≤
          2 * ‖g t‖ ^ 2 + 2 * (∫ τ in (-L / 2)..(L / 2), ‖g' τ‖) ^ 2 := by
        nlinarith [sq_nonneg (‖g t‖ - ∫ τ in (-L / 2)..(L / 2), ‖g' τ‖)]
      nlinarith
    have hint_t : L * ‖g (-L / 2)‖ ^ 2 ≤
        2 * (∫ t in (-L / 2)..(L / 2), ‖g t‖ ^ 2) + 2 * L ^ 2 * I_d := by
      have hi_1 : IntervalIntegrable (fun u => 2 * ‖g u‖ ^ 2) volume (-L / 2) (L / 2) :=
        (continuous_const.mul (hg_cont.norm.pow 2)).intervalIntegrable _ _
      have hi_2 : IntervalIntegrable (fun _u : ℝ => 2 * L * I_d) volume (-L / 2) (L / 2) :=
        intervalIntegrable_const (μ := volume)
      have hi_12 : IntervalIntegrable (fun u => 2 * ‖g u‖ ^ 2 + 2 * L * I_d)
          volume (-L / 2) (L / 2) := hi_1.add hi_2
      have hmono := intervalIntegral.integral_mono_on (by linarith : -L / 2 ≤ L / 2)
        (intervalIntegrable_const (μ := volume)) hi_12 hpt_t
      rw [intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_add hi_1 hi_2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hsub : L / 2 - -L / 2 = L := by ring
      rw [hsub] at hmono; linarith
    have hdiv := div_le_div_of_nonneg_right hint_t hL.le
    have hlhs : L * ‖g (-L / 2)‖ ^ 2 / L = ‖g (-L / 2)‖ ^ 2 := by field_simp [hL.ne']
    have hrhs : (2 * (∫ t in (-L / 2)..(L / 2), ‖g t‖ ^ 2) + 2 * L ^ 2 * I_d) / L =
        (2 / L) * (∫ t in (-L / 2)..(L / 2), ‖g t‖ ^ 2) + 2 * L * I_d := by
      field_simp [hL.ne']
    rw [hlhs, hrhs] at hdiv; exact hdiv
  have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
    fun y hy i _ => ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
  have hcont_bp_prod : Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint e3 j p.2 p.1) := by
    have hlin : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint e3 j p.2 p.1) =
        fun p => boxPoint e3 j 0 p.1 + p.2 • e3 j := by
      funext p; apply e3.repr.injective; ext k
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
        inner_add_right, real_inner_smul_right]
      refine Fin.succAboveCases j ?_ ?_ k
      · rw [boxPoint_inner_same, boxPoint_inner_same, real_inner_self_eq_norm_sq,
          e3.orthonormal.1 j]; ring
      · intro r
        rw [boxPoint_inner_succAbove, boxPoint_inner_succAbove,
          e3.orthonormal.2 (Fin.succAbove_ne j r)]; ring
    rw [hlin]
    exact ((continuous_boxPoint e3 j 0).comp continuous_fst).add
      (continuous_snd.smul continuous_const)
  have hc1 : Continuous (fun y : Fin 2 → ℝ => ∫ t in (-L / 2)..(L / 2), ‖f (boxPoint e3 j t y)‖ ^ 2)
      := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((hf.continuous.comp hcont_bp_prod).norm.pow 2) (-L / 2) (L / 2)
  have hc2 : Continuous (fun y : Fin 2 → ℝ =>
      ∫ t in (-L / 2)..(L / 2), ‖dirDeriv e3 j f (boxPoint e3 j t y)‖ ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hcd_df.comp hcont_bp_prod).norm.pow 2) (-L / 2) (L / 2)
  have hint_lhs : IntegrableOn (fun y : Fin 2 → ℝ => ‖f (boxPoint e3 j (-L / 2) y)‖ ^ 2)
      (boxCube 2 L) volume :=
    (((hf.continuous.comp (continuous_boxPoint e3 j (-L / 2))).norm.pow 2
      ).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
  have hint_r1 : IntegrableOn (fun y : Fin 2 → ℝ =>
      (2 / L) * ∫ t in (-L / 2)..(L / 2), ‖f (boxPoint e3 j t y)‖ ^ 2) (boxCube 2 L) volume :=
    ((continuous_const.mul hc1).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
  have hint_r2 : IntegrableOn (fun y : Fin 2 → ℝ =>
      2 * L * ∫ t in (-L / 2)..(L / 2), ‖dirDeriv e3 j f (boxPoint e3 j t y)‖ ^ 2)
      (boxCube 2 L) volume :=
    ((continuous_const.mul hc2).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
  have hint_rhs : IntegrableOn (fun y : Fin 2 → ℝ =>
      (2 / L) * (∫ t in (-L / 2)..(L / 2), ‖f (boxPoint e3 j t y)‖ ^ 2) +
        2 * L * (∫ t in (-L / 2)..(L / 2), ‖dirDeriv e3 j f (boxPoint e3 j t y)‖ ^ 2))
      (boxCube 2 L) volume := hint_r1.add hint_r2
  have hmono := setIntegral_mono_on hint_lhs hint_rhs (measurableSet_boxCube 2 L)
    fun y _ => hpt_y y
  rw [integral_add hint_r1 hint_r2, integral_const_mul, integral_const_mul,
    ← hiter_R (fun x => ‖f x‖ ^ 2) (hf.continuous.norm.pow 2),
    ← hiter_R (fun x => ‖dirDeriv e3 j f x‖ ^ 2) (hcd_df.norm.pow 2)]
    at hmono
  exact hmono

/-- **Dual Smooth CGO Quasimode with `exp`-Free `H¹` Remainder Bound (`3D`):**
Constructs a finite-Fourier CGO wave `v = cgoFinWave3D ξ s (2 * L) σ F c` with remainder
`ψ = cgoFinRem3D ξ (2 * L) F c` satisfying:
1. `∫_{Q_L} ‖-Δ v + q_γ v‖² ≤ ε`,
2. `∫_{Q_L} ‖ψ‖² ≤ (2 * L)³ ρ_rem²`,
3. `∫_{Q_L} ∑ j, ‖∂_j ψ‖² ≤ (2 * L)³ G_mult² (M (1 + ρ_rem))²` (ZERO exponential growth in `s`!). -/
theorem cgo_dual_quasimode_H1_rem_3D {X : Set R3} (hX : MeasurableSet X)
    {R L M : ℝ} (_hR : 0 < R) (hRL : 2 * R < L) (hM : 0 ≤ M)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x)
    (hsupp : tsupport (fun x => γ x - 1) ⊆ X)
    (hq_le : ∀ x, ‖liouvillePotentialReal γ x‖ ≤ M)
    (ξ : R3) {s : ℝ} (hs : 0 < s) (hs_big : L * M / Real.pi < s)
    (σ : ℝ) (hσ : σ ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ),
      let v := cgoFinWave3D ξ s (2 * L) σ F c
      let ψ := cgoFinRem3D ξ (2 * L) F c
      let ρ_rem := L * M / (Real.pi * s - L * M)
      let G_mult := max (3 * L / Real.pi) (1 / cgoBetaND ξ s)
      (∫ x in boxSetND b3 L, ‖-laplacian v x + liouvillePotentialReal γ x * v x‖ ^ 2 ≤ ε) ∧
      (∫ x in boxSetND b3 L, ‖ψ x‖ ^ 2 ≤ (2 * L) ^ 3 * ρ_rem ^ 2) ∧
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j ψ x‖ ^ 2 ≤
        (2 * L) ^ 3 * G_mult ^ 2 * (M * (1 + ρ_rem)) ^ 2) := by
  have hL : 0 < L := by linarith
  have h2L : 0 < 2 * L := by positivity
  set b := cgoFrameND hd3 ξ
  set β := cgoBetaND ξ s
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  set ρ_rem := L * M / (Real.pi * s - L * M)
  have hden_pos : 0 < Real.pi * s - L * M := by
    have h1 := (div_lt_iff₀ Real.pi_pos).mp hs_big; linarith
  have hρ_nn : 0 ≤ ρ_rem := by positivity
  have hq_cont : Continuous (fun x => -liouvillePotentialReal γ x) := by
    have hs_cd := contDiff_realCondSqrt hγ hγpos
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt γ))]
      exact continuous_finsetSum_pd _ fun j _ => continuous_dirDeriv2 b3 j hs_cd
    exact (hl.div hs_cd.continuous (realCondSqrt_ne_zero hγpos)).neg
  have hq_mem : MemLp (fun x => -liouvillePotentialReal γ x) ⊤ (volume.restrict X) :=
    memLp_top_of_bound hq_cont.aestronglyMeasurable M (Eventually.of_forall fun x => by
      rw [norm_neg]; exact hq_le x)
  let qNeg : LInfRd 3 X := hq_mem.toLp _
  have hqNeg_norm : ‖qNeg‖ ≤ M := by
    rw [Lp.norm_toLp, eLpNorm_exponent_top]
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => by
          rw [norm_neg]; exact hq_le x))).trans_eq (ENNReal.toReal_ofReal hM)
    · exact hq_cont.aestronglyMeasurable
  have hqNeg_ae : (qNeg : R3 → ℂ) =ᵐ[volume.restrict X] fun x => -liouvillePotentialReal γ x :=
    hq_mem.coeFn_toLp
  let G_op := faddeevSignedTorusOp3D ξ hs h2L σ hσ
  let M_op := torusContrastMulCLMND 1 hX qNeg b h2L
  let T := G_op * M_op
  let src := torusSourceND hd3 1 hX qNeg b h2L
  have hT_le : ‖T‖ ≤ L * M / (Real.pi * s) := by
    calc ‖T‖ ≤ ‖G_op‖ * ‖M_op‖ := norm_mul_le G_op M_op
      _ ≤ (2 * L / (2 * Real.pi * s)) * (1 ^ 2 * ‖qNeg‖) :=
          mul_le_mul (norm_faddeevSignedTorusOp3D_le ξ hs h2L σ hσ)
            (norm_torusContrastMulCLMND_le 1 hX qNeg b h2L) (norm_nonneg _) (by positivity)
      _ ≤ (2 * L / (2 * Real.pi * s)) * M := by
          rw [one_pow, one_mul]
          exact mul_le_mul_of_nonneg_left hqNeg_norm (by positivity)
      _ = L * M / (Real.pi * s) := by field_simp [Real.pi_pos.ne', hs.ne']
  have hT_lt : ‖T‖ < 1 := hT_le.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  let r : L2TorusND 3 := neumannInverse T (G_op src)
  let f : L2TorusND 3 := M_op r + src
  have hr_eq : r = G_op f := by
    have hsol := neumannInverse_solves hT_lt (G_op src)
    change r - G_op (M_op r) = G_op src at hsol
    rw [map_add, ← hsol]; abel
  have hr_norm : ‖r‖ ≤ ρ_rem := by
    have hq_lt : L * M / (Real.pi * s) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h1q : 0 < 1 - L * M / (Real.pi * s) := sub_pos.mpr hq_lt
    have hsrc_le : ‖G_op src‖ ≤ L * M / (Real.pi * s) := by
      calc ‖G_op src‖ ≤ ‖G_op‖ * ‖src‖ := G_op.le_opNorm src
        _ ≤ (2 * L / (2 * Real.pi * s)) * (1 ^ 2 * ‖qNeg‖) :=
            mul_le_mul (norm_faddeevSignedTorusOp3D_le ξ hs h2L σ hσ)
              (norm_torusSourceND_le hd3 1 hX qNeg b h2L) (norm_nonneg _) (by positivity)
        _ ≤ (2 * L / (2 * Real.pi * s)) * M := by
            rw [one_pow, one_mul]
            exact mul_le_mul_of_nonneg_left hqNeg_norm (by positivity)
        _ = L * M / (Real.pi * s) := by field_simp [Real.pi_pos.ne', hs.ne']
    calc ‖r‖ ≤ ‖neumannInverse T‖ * ‖G_op src‖ := (neumannInverse T).le_opNorm _
      _ ≤ (1 - ‖T‖)⁻¹ * (L * M / (Real.pi * s)) :=
          mul_le_mul (norm_neumannInverse_le hT_lt) hsrc_le (norm_nonneg _)
            (inv_nonneg.mpr (sub_pos.mpr hT_lt).le)
      _ ≤ (1 - L * M / (Real.pi * s))⁻¹ * (L * M / (Real.pi * s)) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ h1q (by linarith)) (by positivity)
      _ = ρ_rem := by
          dsimp only [ρ_rem]
          field_simp [Real.pi_pos.ne', hs.ne', hden_pos.ne']
  have hf_norm : ‖f‖ ≤ M * (1 + ρ_rem) := by
    calc ‖f‖ ≤ ‖M_op r‖ + ‖src‖ := norm_add_le _ _
      _ ≤ ‖M_op‖ * ‖r‖ + 1 ^ 2 * ‖qNeg‖ :=
          add_le_add (M_op.le_opNorm r) (norm_torusSourceND_le hd3 1 hX qNeg b h2L)
      _ ≤ (1 ^ 2 * ‖qNeg‖) * ‖r‖ + 1 ^ 2 * ‖qNeg‖ :=
          add_le_add (mul_le_mul_of_nonneg_right
            (norm_torusContrastMulCLMND_le 1 hX qNeg b h2L) (norm_nonneg _)) le_rfl
      _ ≤ M * ρ_rem + M := by
          rw [one_pow, one_mul]
          exact add_le_add (mul_le_mul hqNeg_norm hr_norm (norm_nonneg _) hM) hqNeg_norm
      _ = M * (1 + ρ_rem) := by ring
  let c : (Fin 3 → ℤ) → ℂ := fun n => (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n
  let fh : (Fin 3 → ℤ) → ℂ := fun n => (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n
  have hcf : ∀ n : Fin 3 → ℤ, faddeevSignedEig3D ξ s (2 * L) σ n * c n = fh n := fun n => by
    have hlam_ne : faddeevSignedEig3D ξ s (2 * L) σ n ≠ 0 := by
      intro h0
      have hge := norm_faddeevSignedEig3D_ge_beta ξ hs h2L σ hσ n
      rw [h0, norm_zero] at hge
      have hpos : 0 < 2 * Real.pi * β / (2 * L) := by positivity
      linarith
    have hrep : c n = (faddeevSignedEig3D ξ s (2 * L) σ n)⁻¹ * fh n := by
      dsimp only [c, fh]; rw [hr_eq]; exact faddeevSignedTorusOp3D_repr ξ hs h2L σ hσ f n
    rw [hrep, ← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]
  set K_res : ℝ := Real.exp (Real.sqrt 3 * L * β) * (2 * L) ^ 3 * (2 * (1 + M ^ 2))
  have hK_pos : 0 < K_res := by positivity
  set δ : ℝ := Real.sqrt (ε / K_res)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hK_pos)
  obtain ⟨F₁, hF₁⟩ := Metric.tendsto_atTop.mp
    ((UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr r) δ hδ
  obtain ⟨F₂, hF₂⟩ := Metric.tendsto_atTop.mp
    ((UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr f) δ hδ
  classical
  let F : Finset (Fin 3 → ℤ) := F₁ ∪ F₂
  have hr_tail : ‖(∑ n ∈ F, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n) - r‖ < δ := by
    have h := hF₁ F Finset.subset_union_left
    rw [dist_eq_norm] at h; simpa [c, UnitAddTorus.coe_mFourierBasis] using h
  have hf_tail : ‖(∑ n ∈ F, fh n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n) - f‖ < δ := by
    have h := hF₂ F Finset.subset_union_right
    rw [dist_eq_norm] at h; simpa [fh, UnitAddTorus.coe_mFourierBasis] using h
  refine ⟨F, c, ?_, ?_, ?_⟩
  · -- Goal 1: ∫_{Q_L} ‖-Δ v + q v‖² ≤ ε
    let v := cgoFinWave3D ξ s (2 * L) σ F c
    have hv_sm : ContDiff ℝ 2 v := (contDiff_cgoFinWave3D ξ s (2 * L) σ F c).of_le (by simp)
    let rF : L2TorusND 3 := ∑ n ∈ F, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n
    let fF : L2TorusND 3 := ∑ n ∈ F, fh n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n
    have hres_pt : ∀ x ∈ boxSetND b3 L,
        ‖-laplacian v x + liouvillePotentialReal γ x * v x‖ ^ 2 ≤
          Real.exp (Real.sqrt 3 * L * β) *
            ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
              liouvillePotentialReal γ x * (1 + cgoFinRem3D ξ (2 * L) F c x)‖ ^ 2 := by
      intro x hx
      have hlap := laplacian_cgoFinWave3D ξ s (2 * L) σ hσ F c x
      simp_rw [hcf] at hlap
      have hfact : -laplacian v x + liouvillePotentialReal γ x * v x =
          -cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x *
            (-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
              liouvillePotentialReal γ x * (1 + cgoFinRem3D ξ (2 * L) F c x)) := by
        dsimp only [v] at hlap ⊢; rw [hlap]; unfold cgoFinWave3D; ring
      rw [hfact, norm_mul, norm_neg, mul_pow]
      have hw_sq : ‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ^ 2 ≤
          Real.exp (Real.sqrt 3 * L * β) := by
        have hw := norm_cgoSignedPlaneWave_le_on_box ξ hs hL σ hσ hx
        calc ‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ^ 2
            ≤ (Real.exp ((Real.sqrt 3 / 2) * L * β)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hw 2
          _ = Real.exp (Real.sqrt 3 * L * β) := by rw [← Real.exp_nat_mul]; congr 1; ring
      exact mul_le_mul_of_nonneg_right hw_sq (sq_nonneg _)
    have hqc : Continuous (liouvillePotentialReal γ) := by simpa using hq_cont.neg
    have hcont_lhs : Continuous (fun x => ‖-laplacian v x + liouvillePotentialReal γ x * v x‖ ^ 2)
        := by
      have hl : Continuous (laplacian v) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 b3 v)]
        exact continuous_finsetSum_pd _ fun j _ => continuous_dirDeriv2 b3 j hv_sm
      exact (hl.neg.add (hqc.mul hv_sm.continuous)).norm.pow 2
    have hcont_rem : Continuous (fun x =>
        ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
          liouvillePotentialReal γ x * (1 + cgoFinRem3D ξ (2 * L) F c x)‖ ^ 2) := by
      have h1 : Continuous (fun x => ∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) :=
        continuous_finsetSum_pd _ fun n _ =>
          continuous_const.mul (contDiff_shiftedModeND b (2 * L) n).continuous
      exact (h1.neg.sub (hqc.mul (continuous_const.add
        (contDiff_cgoFinRem3D ξ (2 * L) F c).continuous))).norm.pow 2
    have hstep1 : ∫ x in boxSetND b3 L, ‖-laplacian v x + liouvillePotentialReal γ x * v x‖ ^ 2 ≤
        Real.exp (Real.sqrt 3 * L * β) *
          ∫ x in boxSetND b3 L,
            ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
              liouvillePotentialReal γ x * (1 + cgoFinRem3D ξ (2 * L) F c x)‖ ^ 2 := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (integrableOn_boxSetND_R_of_continuous L hcont_lhs)
        (integrableOn_boxSetND_R_of_continuous L (continuous_const.mul hcont_rem))
        (measurableSet_boxSetND b3 L) hres_pt
    have hstep2 := setIntegral_boxSetND_b3_le_torus ξ hL hcont_rem (fun _ => sq_nonneg _)
    have hae_fin : ∀ (a : (Fin 3 → ℤ) → ℂ) (gF : L2TorusND 3),
        gF = ∑ n ∈ F, a n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n →
        (fun τ => (gF : UnitAddTorus (Fin 3) → ℂ) τ) =ᵐ[torusMeasureND 3]
          fun τ => ∑ n ∈ F, a n * UnitAddTorus.mFourier n τ := by
      intro a gF hgF; subst hgF
      induction F using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 (torusMeasureND 3)
      | @insert k s hk ih =>
        simp only [Finset.sum_insert hk] at ih ⊢
        filter_upwards [Lp.coeFn_add (a k • UnitAddTorus.mFourierLp (d := Fin 3) 2 k) _,
          Lp.coeFn_smul (a k) (UnitAddTorus.mFourierLp (d := Fin 3) 2 k),
          UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 k, ih] with τ ha hs hm hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs ⊢
        rw [ha, hs, hm, hi]
    have hae_rF := hae_fin c rF rfl
    have hae_fF := hae_fin fh fF rfl
    have hae_q_torus : ∀ᵐ τ ∂(torusMeasureND 3),
        torusContrastFunND 1 qNeg b (2 * L) τ =
          -liouvillePotentialReal γ (torusToBoxND b (2 * L) τ) := by
      have hmap := map_torusToBoxND_eq b h2L
      have hq_ae_box : ∀ᵐ x ∂((volume : Measure R3).restrict (boxSetND b (2 * L))),
          (((1 : ℝ) ^ 2 : ℝ) : ℂ) * X.indicator (qNeg : R3 → ℂ) x =
            -liouvillePotentialReal γ x := by
        have h1 : ∀ᵐ x ∂volume, x ∈ X → (qNeg : R3 → ℂ) x = -liouvillePotentialReal γ x :=
          (ae_restrict_iff' hX).mp hqNeg_ae
        refine ae_restrict_of_ae ?_
        filter_upwards [h1] with x hx
        by_cases hxX : x ∈ X
        · simp [hxX, hx hxX]
        · have h0 := liouvillePotentialReal_eq_zero_of_notMem_tsupport (fun h => hxX (hsupp h))
          simp [hxX, h0]
      have hq_ae_map : ∀ᵐ x ∂(Measure.map (torusToBoxND b (2 * L)) (torusMeasureND 3)),
          (((1 : ℝ) ^ 2 : ℝ) : ℂ) * X.indicator (qNeg : R3 → ℂ) x =
            -liouvillePotentialReal γ x := by
        rw [hmap, ae_iff, smul_apply, ae_iff.mp hq_ae_box, smul_zero]
      exact ae_of_ae_map (measurable_torusToBoxND b (2 * L)).aemeasurable hq_ae_map
    have hMr : (M_op r : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun τ => torusContrastFunND 1 qNeg b (2 * L) τ * (r : UnitAddTorus (Fin 3) → ℂ) τ :=
      (memLp_torusContrastFunND_mul 1 hX qNeg b h2L r).coeFn_toLp
    have hae_f_def : ∀ᵐ τ ∂(torusMeasureND 3),
        (f : UnitAddTorus (Fin 3) → ℂ) τ =
          torusContrastFunND 1 qNeg b (2 * L) τ * (r : UnitAddTorus (Fin 3) → ℂ) τ +
            conj (halfPhaseND hd3 b (2 * L) (torusToBoxND b (2 * L) τ)) *
              torusContrastFunND 1 qNeg b (2 * L) τ := by
      filter_upwards [Lp.coeFn_add (M_op r) src, hMr,
        (show (src : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
          fun τ => conj (halfPhaseND hd3 b (2 * L) (torusToBoxND b (2 * L) τ)) *
            torusContrastFunND 1 qNeg b (2 * L) τ from by
              dsimp only [src]; unfold torusSourceND; exact MemLp.coeFn_toLp _)] with τ h1 h2 h3
      simp only [Pi.add_apply] at h1; rw [h1, h2, h3]
    have htor_bound : ∫ τ,
        ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n (torusToBoxND b (2 * L) τ)) -
          liouvillePotentialReal γ (torusToBoxND b (2 * L) τ) *
            (1 + cgoFinRem3D ξ (2 * L) F c (torusToBoxND b (2 * L) τ))‖ ^ 2 ∂(torusMeasureND 3) ≤
        2 * (‖fF - f‖ ^ 2 + M ^ 2 * ‖rF - r‖ ^ 2) := by
      have hnorm_sq_L2 : ∀ g : L2TorusND 3,
          ∫ τ, ‖(g : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2 ∂(torusMeasureND 3) = ‖g‖ ^ 2 := fun g => by
        have h1 : ‖g‖ ^ 2 = RCLike.re (inner ℂ g g) :=
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) g
        rw [h1, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) g g)]
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (g τ)
      have hint_r : Integrable (fun τ =>
          ‖((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2) (torusMeasureND 3) :=
        (Lp.memLp (rF - r)).norm.integrable_sq
      have hint_f : Integrable (fun τ =>
          ‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2) (torusMeasureND 3) :=
        (Lp.memLp (fF - f)).norm.integrable_sq
      have hint_lhs : Integrable (fun τ =>
          ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n (torusToBoxND b (2 * L) τ)) -
            liouvillePotentialReal γ (torusToBoxND b (2 * L) τ) *
              (1 + cgoFinRem3D ξ (2 * L) F c (torusToBoxND b (2 * L) τ))‖ ^ 2)
          (torusMeasureND 3) := by
        have hsub_t : Set.range (torusToBoxND b (2 * L)) ⊆
            Metric.closedBall (0 : R3) (Real.sqrt 3 * (2 * L)) := by
          rintro _ ⟨τ, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          have hsq : ‖torusToBoxND b (2 * L) τ‖ ^ 2 ≤ (Real.sqrt 3 * (2 * L)) ^ 2 := by
            rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
            have ht : ∀ j : Fin 3, ‖b.repr (torusToBoxND b (2 * L) τ) j‖ ^ 2 ≤ (2 * L) ^ 2 :=
              fun j => by
                have hcoord : b.repr (torusToBoxND b (2 * L) τ) j =
                    (2 * L) * (UnitAddTorus.measurableEquivPiIoc
                      (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j := by
                  unfold torusToBoxND; rw [LinearIsometryEquiv.apply_symm_apply]
                rw [hcoord, Real.norm_eq_abs, sq_abs]
                have hI := (UnitAddTorus.measurableEquivPiIoc
                  (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).2 j
                have habs : |(UnitAddTorus.measurableEquivPiIoc
                    (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j| ≤ 1 :=
                  abs_le.mpr ⟨by linarith [hI.1], by linarith [hI.2]⟩
                have hsq1 : ((UnitAddTorus.measurableEquivPiIoc
                    (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j) ^ 2 ≤ 1 := by
                  rw [← sq_abs]
                  exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2)
                rw [mul_pow]
                exact (mul_le_mul_of_nonneg_left hsq1 (sq_nonneg (2 * L))).trans_eq (mul_one _)
            calc ∑ j : Fin 3, ‖b.repr (torusToBoxND b (2 * L) τ) j‖ ^ 2
                ≤ ∑ _j : Fin 3, (2 * L) ^ 2 := Finset.sum_le_sum fun j _ => ht j
              _ = 3 * (2 * L) ^ 2 := by simp
              _ = (Real.sqrt 3 * (2 * L)) ^ 2 := by
                  symm; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          have h1 := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
        obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : R3)
          (Real.sqrt 3 * (2 * L))).exists_bound_of_continuousOn hcont_rem.continuousOn
        exact (integrable_const (max B 0)).mono'
          (hcont_rem.aestronglyMeasurable.comp_measurable (measurable_torusToBoxND b (2 * L)))
          (Eventually.of_forall fun τ => (hB _ (hsub_t ⟨τ, rfl⟩)).trans (le_max_left _ _))
      have hint_rhs : Integrable (fun τ =>
          2 * (‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2 +
            M ^ 2 * ‖((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2))
          (torusMeasureND 3) := (hint_f.add (hint_r.const_mul (M ^ 2))).const_mul 2
      calc ∫ τ, ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n (torusToBoxND b (2 * L) τ)) -
              liouvillePotentialReal γ (torusToBoxND b (2 * L) τ) *
                (1 + cgoFinRem3D ξ (2 * L) F c (torusToBoxND b (2 * L) τ))‖ ^ 2 ∂(torusMeasureND 3)
          ≤ ∫ τ, (2 * (‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2 +
              M ^ 2 * ‖((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2))
                ∂(torusMeasureND 3) := by
            refine integral_mono_ae hint_lhs hint_rhs ?_
            filter_upwards [hae_rF, hae_fF, hae_q_torus, hae_f_def, Lp.coeFn_sub fF f,
              Lp.coeFn_sub rF r] with τ hrF hfF hqt hfdef hsf hsr
            set x := torusToBoxND b (2 * L) τ
            set hp := halfPhaseND hd3 b (2 * L) x
            have hhp_mul : hp * conj hp = 1 := by
              rw [Complex.mul_conj', ← Complex.ofReal_pow, norm_halfPhaseND]; norm_num
            have hfF_shift : ∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x =
                hp * (fF : UnitAddTorus (Fin 3) → ℂ) τ := by
              rw [hfF, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [shiftedModeND_torusToBoxND b h2L n τ]; ring
            have hrF_shift : cgoFinRem3D ξ (2 * L) F c x =
                hp * (rF : UnitAddTorus (Fin 3) → ℂ) τ := by
              unfold cgoFinRem3D; rw [hrF, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [shiftedModeND_torusToBoxND b h2L n τ]; ring
            have h1_id : -(hp * (fF : UnitAddTorus (Fin 3) → ℂ) τ) -
                liouvillePotentialReal γ x * (1 + hp * (rF : UnitAddTorus (Fin 3) → ℂ) τ) =
                -hp * (((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ +
                  liouvillePotentialReal γ x *
                    ((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ) := by
              simp only [Pi.sub_apply] at hsf hsr
              rw [hsf, hsr, hfdef, hqt]
              linear_combination (liouvillePotentialReal γ x) * hhp_mul
            rw [hfF_shift, hrF_shift, h1_id, norm_mul, norm_neg, norm_halfPhaseND, one_mul]
            have htri : ‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ +
                liouvillePotentialReal γ x *
                  ((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ≤
                ‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ +
                  M * ‖((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ := by
              refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hq_le x) (norm_nonneg _)
            have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
            nlinarith [sq_nonneg (‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ -
              M * ‖((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖)]
        _ = 2 * (‖fF - f‖ ^ 2 + M ^ 2 * ‖rF - r‖ ^ 2) := by
            rw [integral_const_mul, integral_add hint_f (hint_r.const_mul (M ^ 2)),
              integral_const_mul, hnorm_sq_L2 (fF - f), hnorm_sq_L2 (rF - r)]
    have htail_sq : 2 * (‖fF - f‖ ^ 2 + M ^ 2 * ‖rF - r‖ ^ 2) ≤ 2 * (1 + M ^ 2) * δ ^ 2 := by
      have hf2 : ‖fF - f‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf_tail.le 2
      have hr2 : ‖rF - r‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_tail.le 2
      nlinarith [sq_nonneg M]
    calc ∫ x in boxSetND b3 L, ‖-laplacian v x + liouvillePotentialReal γ x * v x‖ ^ 2
        ≤ Real.exp (Real.sqrt 3 * L * β) * ((2 * L) ^ 3 * (2 * (1 + M ^ 2) * δ ^ 2)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left
            (hstep2.trans (mul_le_mul_of_nonneg_left (htor_bound.trans htail_sq) (by positivity)))
            (by positivity))
      _ = K_res * δ ^ 2 := by dsimp only [K_res]; ring
      _ = ε := by
          dsimp only [δ]; rw [Real.sq_sqrt (div_nonneg hε.le hK_pos.le)]
          exact mul_div_cancel₀ ε hK_pos.ne'
  · -- Goal 2: ∫_{Q_L} ‖ψ‖² ≤ (2 * L)³ * ρ_rem²
    have hcont_rem : Continuous (fun x => ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) :=
      (contDiff_cgoFinRem3D ξ (2 * L) F c).continuous.norm.pow 2
    have h1 := setIntegral_boxSetND_b3_le_torus ξ hL hcont_rem (fun _ => sq_nonneg _)
    have h2 : ∫ τ, ‖cgoFinRem3D ξ (2 * L) F c (torusToBoxND b (2 * L) τ)‖ ^ 2 ∂(torusMeasureND 3) =
        ∑ n ∈ F, ‖c n‖ ^ 2 :=
      integral_norm_sq_finSum_shiftedMode_torus b h2L F c
    have hsum_le : ∑ n ∈ F, ‖c n‖ ^ 2 ≤ ‖r‖ ^ 2 := by
      have hrep := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map r
      rw [← hrep]
      have hsq : ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr r‖ ^ 2 =
          ∑' n : Fin 3 → ℤ, ‖c n‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r)
        simpa [c] using h
      rw [hsq]
      have hs_summ : Summable fun n : Fin 3 → ℤ => ‖c n‖ ^ 2 := by
        have h := ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r).2.summable
          (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        simpa [c] using h
      exact hs_summ.sum_le_tsum F (fun _ _ => sq_nonneg _)
    exact h1.trans (by
      rw [h2]
      exact mul_le_mul_of_nonneg_left
        (hsum_le.trans (pow_le_pow_left₀ (norm_nonneg _) hr_norm 2)) (by positivity))
  · -- Goal 3: exp-free H¹ remainder bound ∫_{Q_L} ∑ j, ‖∂_j ψ‖² ≤ (2 L)³ G_mult² (M (1 + ρ_rem))²
    let ψ := cgoFinRem3D ξ (2 * L) F c
    have hψ_sm : ContDiff ℝ 2 ψ := (contDiff_cgoFinRem3D ξ (2 * L) F c).of_le (by simp)
    have hgrad_eq : ∀ x : R3,
        ∑ j : Fin 3, ‖dirDeriv b3 j ψ x‖ ^ 2 = ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2 := fun x =>
      sum_sq_norm_clm_orthonormal b3 b (fderiv ℝ ψ x)
    change ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j ψ x‖ ^ 2 ≤ _
    simp_rw [hgrad_eq]
    have hcont_g : Continuous (fun x => ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2) :=
      continuous_finsetSum_pd _ fun j _ => (continuous_dirDeriv b j hψ_sm).norm.pow 2
    have htor_le := setIntegral_boxSetND_b3_le_torus ξ hL hcont_g
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hdir_ψ : ∀ (j : Fin 3) (x : R3),
        dirDeriv b j ψ x = ∑ n ∈ F, (Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) * c n) *
          shiftedModeND hd3 b (2 * L) n x := fun j x => by
      unfold ψ cgoFinRem3D dirDeriv
      rw [fderiv_fun_sum fun n _ => (contDiff_const.mul
        (contDiff_shiftedModeND b (2 * L) n)).differentiable (by simp) x,
        FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [fderiv_const_mul ((contDiff_shiftedModeND b (2 * L) n).differentiable (by simp) x),
        smul_apply, smul_eq_mul]
      have hd := dirDeriv_shiftedModeND b (2 * L) n j x
      unfold dirDeriv at hd; rw [hd]; ring
    have hmode_norm : ∀ (n : Fin 3 → ℤ) (τ : UnitAddTorus (Fin 3)),
        ‖shiftedModeND hd3 b (2 * L) n (torusToBoxND b (2 * L) τ)‖ = 1 := fun n τ => by
      unfold shiftedModeND
      rw [← Complex.ofReal_sum, mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hint_j : ∀ j : Fin 3,
        Integrable (fun τ => ‖dirDeriv b j ψ (torusToBoxND b (2 * L) τ)‖ ^ 2)
          (torusMeasureND 3) := fun j => by
      have hc : Continuous (fun x => ‖dirDeriv b j ψ x‖ ^ 2) :=
        (continuous_dirDeriv b j hψ_sm).norm.pow 2
      refine (integrable_const ((∑ n ∈ F, ‖Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) *
        c n‖) ^ 2)).mono'
        (hc.aestronglyMeasurable.comp_measurable (measurable_torusToBoxND b (2 * L)))
        (Eventually.of_forall fun τ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hdir_ψ j]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ =>
        ?_)) 2
      rw [norm_mul, hmode_norm n τ, mul_one]
    have hgrad_sum : ∑ n ∈ F, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2 ≤
        (max (3 * L / Real.pi) (1 / β)) ^ 2 * (M * (1 + ρ_rem)) ^ 2 := by
      have hinner : ∀ n ∈ F,
          ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2 ≤
            (max (3 * L / Real.pi) (1 / β)) ^ 2 * ‖fh n‖ ^ 2 := fun n _ => by
        have hmult := freq_div_norm_faddeevSignedEig3D_le ξ hs h2L σ hσ n
        have h3L : 3 * (2 * L) / (2 * Real.pi) = 3 * L / Real.pi := by
          field_simp [Real.pi_pos.ne']
        rw [h3L] at hmult
        have hlam_pos : 0 < ‖faddeevSignedEig3D ξ s (2 * L) σ n‖ :=
          lt_of_lt_of_le (by positivity) (norm_faddeevSignedEig3D_ge_beta ξ hs h2L σ hσ n)
        have h1 : ‖shiftedFreqVec3D ξ (2 * L) n‖ * ‖c n‖ ≤
            max (3 * L / Real.pi) (1 / β) * ‖fh n‖ := by
          have hmul := (div_le_iff₀ hlam_pos).mp hmult
          calc ‖shiftedFreqVec3D ξ (2 * L) n‖ * ‖c n‖
              ≤ (max (3 * L / Real.pi) (1 / β) * ‖faddeevSignedEig3D ξ s (2 * L) σ n‖) * ‖c n‖ :=
                mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
            _ = max (3 * L / Real.pi) (1 / β) * ‖faddeevSignedEig3D ξ s (2 * L) σ n * c n‖ := by
                rw [norm_mul]; ring
            _ = max (3 * L / Real.pi) (1 / β) * ‖fh n‖ := by rw [hcf n]
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        simpa [mul_pow] using h2
      have hsum_f : ∑ n ∈ F, ‖fh n‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        have hrep := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map f
        have hsq : ‖f‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖fh n‖ ^ 2 := by
          rw [← hrep]
          have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
            ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f)
          simpa [fh] using h
        have hs_summ : Summable fun n : Fin 3 → ℤ => ‖fh n‖ ^ 2 := by
          have h := ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f).2.summable
            (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          simpa [fh] using h
        exact (hs_summ.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans hsq.symm.le
      calc ∑ n ∈ F, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2
          ≤ ∑ n ∈ F, (max (3 * L / Real.pi) (1 / β)) ^ 2 * ‖fh n‖ ^ 2 :=
            Finset.sum_le_sum hinner
        _ = (max (3 * L / Real.pi) (1 / β)) ^ 2 * ∑ n ∈ F, ‖fh n‖ ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ (max (3 * L / Real.pi) (1 / β)) ^ 2 * (M * (1 + ρ_rem)) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (hsum_f.trans (pow_le_pow_left₀ (norm_nonneg _) hf_norm 2)) (sq_nonneg _)
    have htor_dψ : ∫ τ, ∑ j : Fin 3, ‖dirDeriv b j ψ (torusToBoxND b (2 * L) τ)‖ ^ 2
        ∂(torusMeasureND 3) ≤
        (max (3 * L / Real.pi) (1 / β)) ^ 2 * (M * (1 + ρ_rem)) ^ 2 := by
      rw [integral_finsetSum _ fun j _ => hint_j j]
      have hterm_j : ∀ j : Fin 3,
          ∫ τ, ‖dirDeriv b j ψ (torusToBoxND b (2 * L) τ)‖ ^ 2 ∂(torusMeasureND 3) =
            ∑ n ∈ F, (shiftedFreqND hd3 (2 * L) n j) ^ 2 * ‖c n‖ ^ 2 := fun j => by
        simp_rw [hdir_ψ j]
        rw [integral_norm_sq_finSum_shiftedMode_torus b h2L F]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs]
      simp_rw [hterm_j]
      rw [Finset.sum_comm]
      refine le_trans ?_ hgrad_sum
      refine Finset.sum_le_sum fun n _ => ?_
      rw [← Finset.sum_mul, ← norm_sq_shiftedFreqVec3D ξ (2 * L) n]
    exact htor_le.trans ((mul_le_mul_of_nonneg_left htor_dψ (by positivity)).trans_eq (by ring))

/-- **Rotated Forward Smooth CGO Quasimode (`σ = +1`, decaying `e^{-β ⟪ω, x⟫}`):**
For any `ζ ≠ 0`, unit `ω ⊥ ζ`, `s > 2 L M / π`, and `ε > 0`, constructs `C²` functions
`v₂, u₂, ψ₂` on `ℝ³` with `u₂ = (√γ₂)⁻¹ v₂` and `v₂ = rotPlaneWave3D (+1) * (1 + ψ₂)` such that
`∫_{Q_L} ‖div(γ₂ ∇ u₂)‖² ≤ ε` and `∫_{Q_L} ‖ψ₂‖² ≤ (4 L)³ ρ_rem²`. -/
theorem rotated_cgo_forward_exists_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) (hM : 0 ≤ M)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x)
    (hsupp : tsupport (fun x => γ x - 1) ⊆ X)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hq_le : ∀ x, ‖liouvillePotentialReal γ x‖ ≤ M)
    {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0)
    {s : ℝ} (hs : 0 < s) (hs_big : 2 * L * M / Real.pi < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v u ψ : R3 → ℂ),
      ContDiff ℝ 2 v ∧ ContDiff ℝ 2 u ∧ ContDiff ℝ 2 ψ ∧
      (∀ x, u x = (realCondSqrt γ x)⁻¹ * v x) ∧
      (∀ x, v x = rotPlaneWave3D hζ hω horth s 1 x * (1 + ψ x)) ∧
      (∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC (isoMat3 γ)) u x‖ ^ 2 ≤ ε) ∧
      (∫ x in boxSetND b3 L, ‖ψ x‖ ^ 2 ≤
        (4 * L) ^ 3 * (2 * L * M / (Real.pi * s - 2 * L * M)) ^ 2) := by
  have hL : 0 < L := by linarith
  let T := cgoRotIso hζ hω horth
  let X_r : Set R3 := T.symm '' X
  have hX_r : MeasurableSet X_r :=
    T.symm.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hX
  have hX_r_sub : X_r ⊆ Metric.closedBall (0 : R3) R := by
    rintro _ ⟨x, hx, rfl⟩
    have hb := hXsub hx
    rw [Metric.mem_closedBall, dist_zero_right] at hb ⊢
    rwa [T.symm.norm_map]
  let γ_r : R3 → ℝ := fun y => γ (T y)
  have hγ_r : ContDiff ℝ 2 γ_r := hγ.comp T.toContinuousLinearMap.contDiff
  have hγ_r_pos : ∀ y, 0 < γ_r y := fun y => hγpos (T y)
  have hsupp_r : tsupport (fun y => γ_r y - 1) ⊆ X_r := by
    intro y hy
    have hTy : T y ∈ tsupport (fun x => γ x - 1) :=
      T.toHomeomorph.continuous.closure_preimage_subset (Function.support (fun x => γ x - 1)) hy
    exact ⟨T y, hsupp hTy, T.symm_apply_apply y⟩
  have hq_r_le : ∀ y, ‖liouvillePotentialReal γ_r y‖ ≤ M := fun y => by
    rw [liouvillePotentialReal_comp_iso T hγ hγpos y]; exact hq_le (T y)
  obtain ⟨F, c, hres, hrem, _⟩ := cgo_fin_quasimode_exists_3D hX_r hR hX_r_sub
    (by linarith : 2 * R < 2 * L) hc_min hM hγ_r hγ_r_pos hsupp_r (fun y => hbnd (T y))
    hq_r_le (‖ζ‖ • b3 0) hs hs_big 1 (by norm_num) hε
  let v_r := cgoFinWave3D (‖ζ‖ • b3 0) s (2 * (2 * L)) 1 F c
  let ψ_r := cgoFinRem3D (‖ζ‖ • b3 0) (2 * (2 * L)) F c
  let v : R3 → ℂ := fun x => v_r (T.symm x)
  let u : R3 → ℂ := fun x => (realCondSqrt γ x)⁻¹ * v x
  let ψ : R3 → ℂ := fun x => ψ_r (T.symm x)
  have hv_r : ContDiff ℝ 2 v_r := (contDiff_cgoFinWave3D _ _ _ _ _ _).of_le (by simp)
  have hψ_r : ContDiff ℝ 2 ψ_r := (contDiff_cgoFinRem3D _ _ _ _).of_le (by simp)
  have hv : ContDiff ℝ 2 v := hv_r.comp T.symm.toContinuousLinearMap.contDiff
  have hψ : ContDiff ℝ 2 ψ := hψ_r.comp T.symm.toContinuousLinearMap.contDiff
  have hu : ContDiff ℝ 2 u := by
    have hsinv : ContDiff ℝ 2 (fun z => (realCondSqrt γ z)⁻¹) := by
      rw [contDiff_iff_contDiffAt]; intro z
      exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hγpos z)).comp z
        (contDiff_realCondSqrt hγ hγpos).contDiffAt
    exact hsinv.mul hv
  refine ⟨v, u, ψ, hv, hu, hψ, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · have hdiv_eq : ∀ x : R3,
        divAnisoOpND b3 (anisoRealToC (isoMat3 γ)) u x =
          divAnisoOpND b3 (anisoRealToC (isoMat3 γ_r))
            (fun y => (realCondSqrt γ_r y)⁻¹ * v_r y) (T.symm x) := fun x => by
      rw [divAnisoOpND_isoMat3_liouville hγ hγpos hv x,
        divAnisoOpND_isoMat3_liouville hγ_r hγ_r_pos hv_r (T.symm x),
        laplacian_comp_iso T.symm hv_r x,
        liouvillePotentialReal_comp_iso T hγ hγpos (T.symm x),
        LinearIsometryEquiv.apply_symm_apply]
      have hs_eq : realCondSqrt γ_r (T.symm x) = realCondSqrt γ x := by
        unfold realCondSqrt γ_r; rw [LinearIsometryEquiv.apply_symm_apply]
      rw [hs_eq]
    simp_rw [hdiv_eq]
    have hcont : Continuous (fun y =>
        ‖divAnisoOpND b3 (anisoRealToC (isoMat3 γ_r))
          (fun z => (realCondSqrt γ_r z)⁻¹ * v_r z) y‖ ^ 2) := by
      have h1 : divAnisoOpND b3 (anisoRealToC (isoMat3 γ_r))
          (fun z => (realCondSqrt γ_r z)⁻¹ * v_r z) =
          fun y => realCondSqrt γ_r y * (laplacian v_r y - liouvillePotentialReal γ_r y * v_r y) :=
        funext fun y => divAnisoOpND_isoMat3_liouville hγ_r hγ_r_pos hv_r y
      rw [h1]
      have hl : Continuous (laplacian v_r) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 b3 v_r)]
        exact continuous_finsetSum_pd _ fun j _ => continuous_dirDeriv2 b3 j hv_r
      have hqc : Continuous (liouvillePotentialReal γ_r) := by
        unfold liouvillePotentialReal liouvillePotential
        have hls : Continuous (laplacian (realCondSqrt γ_r)) := by
          rw [funext (laplacian_eq_sum_dirDeriv2 b3 _)]
          exact continuous_finsetSum_pd _ fun j _ =>
            continuous_dirDeriv2 b3 j (contDiff_realCondSqrt hγ_r hγ_r_pos)
        exact hls.div (contDiff_realCondSqrt hγ_r hγ_r_pos).continuous
          (realCondSqrt_ne_zero hγ_r_pos)
      exact ((contDiff_realCondSqrt hγ_r hγ_r_pos).continuous.mul
        (hl.sub (hqc.mul hv_r.continuous))).norm.pow 2
    exact (setIntegral_boxSetND_comp_iso_le hL T.symm hcont (fun _ => sq_nonneg _)).trans hres
  · have hle := setIntegral_boxSetND_comp_iso_le hL T.symm (hψ_r.continuous.norm.pow 2)
      (fun _ => sq_nonneg _)
    refine hle.trans (hrem.trans_eq ?_)
    ring

/-- **Rotated Dual Smooth CGO Quasimode (`σ = -1`, growing `e^{+β ⟪ω, x⟫}`) with `exp`-Free
`H¹` Remainder Bound:**
Constructs `C²` functions `v₁, ψ₁` with `v₁ = rotPlaneWave3D (-1) * (1 + ψ₁)` such that:
1. `∫_{Q_L} ‖-Δ v₁ + q₁ v₁‖² ≤ ε`,
2. `∫_{Q_L} ‖ψ₁‖² ≤ (4 L)³ ρ_rem²`,
3. `∫_{Q_L} ∑ j, ‖∂_j ψ₁‖² ≤ (4 L)³ G_mult² (M (1 + ρ_rem))²` (ZERO exponential growth!). -/
theorem rotated_cgo_dual_exists_3D {X : Set R3} (hX : MeasurableSet X)
    {R L M : ℝ} (hR : 0 < R) (_hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hM : 0 ≤ M)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x)
    (hsupp : tsupport (fun x => γ x - 1) ⊆ X)
    (hq_le : ∀ x, ‖liouvillePotentialReal γ x‖ ≤ M)
    {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0)
    {s : ℝ} (hs : 0 < s) (hs_big : 2 * L * M / Real.pi < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v ψ : R3 → ℂ),
      ContDiff ℝ 2 v ∧ ContDiff ℝ 2 ψ ∧
      (∀ x, v x = rotPlaneWave3D hζ hω horth s (-1) x * (1 + ψ x)) ∧
      (∫ x in boxSetND b3 L, ‖-laplacian v x + liouvillePotentialReal γ x * v x‖ ^ 2 ≤ ε) ∧
      (∫ x in boxSetND b3 L, ‖ψ x‖ ^ 2 ≤
        (4 * L) ^ 3 * (2 * L * M / (Real.pi * s - 2 * L * M)) ^ 2) ∧
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j ψ x‖ ^ 2 ≤
        (4 * L) ^ 3 * (max (6 * L / Real.pi) (1 / cgoBetaND (‖ζ‖ • b3 0) s)) ^ 2 *
          (M * (1 + 2 * L * M / (Real.pi * s - 2 * L * M))) ^ 2) := by
  have hL : 0 < L := by linarith
  let T := cgoRotIso hζ hω horth
  let X_r : Set R3 := T.symm '' X
  have hX_r : MeasurableSet X_r :=
    T.symm.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hX
  let γ_r : R3 → ℝ := fun y => γ (T y)
  have hγ_r : ContDiff ℝ 2 γ_r := hγ.comp T.toContinuousLinearMap.contDiff
  have hγ_r_pos : ∀ y, 0 < γ_r y := fun y => hγpos (T y)
  have hsupp_r : tsupport (fun y => γ_r y - 1) ⊆ X_r := by
    intro y hy
    have hTy : T y ∈ tsupport (fun x => γ x - 1) :=
      T.toHomeomorph.continuous.closure_preimage_subset (Function.support (fun x => γ x - 1)) hy
    exact ⟨T y, hsupp hTy, T.symm_apply_apply y⟩
  have hq_r_le : ∀ y, ‖liouvillePotentialReal γ_r y‖ ≤ M := fun y => by
    rw [liouvillePotentialReal_comp_iso T hγ hγpos y]; exact hq_le (T y)
  obtain ⟨F, c, hres, hrem, hgrad⟩ := cgo_dual_quasimode_H1_rem_3D hX_r hR
    (by linarith : 2 * R < 2 * L) hM hγ_r hγ_r_pos hsupp_r hq_r_le (‖ζ‖ • b3 0) hs hs_big (-1)
    (by norm_num) hε
  let v_r := cgoFinWave3D (‖ζ‖ • b3 0) s (2 * (2 * L)) (-1) F c
  let ψ_r := cgoFinRem3D (‖ζ‖ • b3 0) (2 * (2 * L)) F c
  let v : R3 → ℂ := fun x => v_r (T.symm x)
  let ψ : R3 → ℂ := fun x => ψ_r (T.symm x)
  have hv_r : ContDiff ℝ 2 v_r := (contDiff_cgoFinWave3D _ _ _ _ _ _).of_le (by simp)
  have hψ_r : ContDiff ℝ 2 ψ_r := (contDiff_cgoFinRem3D _ _ _ _).of_le (by simp)
  have hv : ContDiff ℝ 2 v := hv_r.comp T.symm.toContinuousLinearMap.contDiff
  have hψ : ContDiff ℝ 2 ψ := hψ_r.comp T.symm.toContinuousLinearMap.contDiff
  refine ⟨v, ψ, hv, hψ, fun _ => rfl, ?_, ?_, ?_⟩
  · have hpt : ∀ x : R3,
        -laplacian v x + liouvillePotentialReal γ x * v x =
          -laplacian v_r (T.symm x) + liouvillePotentialReal γ_r (T.symm x) * v_r (T.symm x) := by
      intro x
      rw [laplacian_comp_iso T.symm hv_r x,
        liouvillePotentialReal_comp_iso T hγ hγpos (T.symm x),
        LinearIsometryEquiv.apply_symm_apply]
    simp_rw [hpt]
    have hcont : Continuous (fun y =>
        ‖-laplacian v_r y + liouvillePotentialReal γ_r y * v_r y‖ ^ 2) := by
      have hl : Continuous (laplacian v_r) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 b3 v_r)]
        exact continuous_finsetSum_pd _ fun j _ => continuous_dirDeriv2 b3 j hv_r
      have hqc : Continuous (liouvillePotentialReal γ_r) := by
        unfold liouvillePotentialReal liouvillePotential
        have hls : Continuous (laplacian (realCondSqrt γ_r)) := by
          rw [funext (laplacian_eq_sum_dirDeriv2 b3 _)]
          exact continuous_finsetSum_pd _ fun j _ =>
            continuous_dirDeriv2 b3 j (contDiff_realCondSqrt hγ_r hγ_r_pos)
        exact hls.div (contDiff_realCondSqrt hγ_r hγ_r_pos).continuous
          (realCondSqrt_ne_zero hγ_r_pos)
      exact (hl.neg.add (hqc.mul hv_r.continuous)).norm.pow 2
    exact (setIntegral_boxSetND_comp_iso_le hL T.symm hcont (fun _ => sq_nonneg _)).trans hres
  · exact (setIntegral_boxSetND_comp_iso_le hL T.symm (hψ_r.continuous.norm.pow 2)
      (fun _ => sq_nonneg _)).trans (hrem.trans_eq (by ring))
  · have hgr_eq : ∀ x : R3,
        ∑ j : Fin 3, ‖dirDeriv b3 j ψ x‖ ^ 2 = ∑ j : Fin 3, ‖dirDeriv b3 j ψ_r (T.symm x)‖ ^ 2 :=
      fun x => sum_sq_dirDeriv_comp_iso T.symm (hψ_r.of_le (by norm_num)) x
    simp_rw [hgr_eq]
    have hcont_g : Continuous (fun y => ∑ j : Fin 3, ‖dirDeriv b3 j ψ_r y‖ ^ 2) :=
      continuous_finsetSum_pd _ fun j _ => (continuous_dirDeriv b3 j hψ_r).norm.pow 2
    have hle := (setIntegral_boxSetND_comp_iso_le hL T.symm hcont_g
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hgrad
    refine hle.trans_eq ?_
    have h6 : 3 * (2 * L) / Real.pi = 6 * L / Real.pi := by ring
    rw [h6]; ring

end RotatedCGOQuasimodesAndFaceTrace3D

/-! ## Section 4: Non-Vacuous Half-Boundary Bukhgeim–Uhlmann Uniqueness, Witness & Capstone -/

section NonVacuousPartialDataCalderon3DMain

private lemma l2_cs_boxSetND {L : ℝ} {f g : R3 → ℝ}
    (hf : MemLp f 2 (μBox3 L)) (hg : MemLp g 2 (μBox3 L)) :
    |∫ x in boxSetND e3 L, f x * g x| ≤
      Real.sqrt (∫ x in boxSetND e3 L, f x ^ 2) * Real.sqrt (∫ x in boxSetND e3 L, g x ^ 2) := by
  let F : Lp ℝ 2 (μBox3 L) := hf.toLp f
  let G : Lp ℝ 2 (μBox3 L) := hg.toLp g
  have hfg : ∫ x in boxSetND e3 L, f x * g x = ⟪F, G⟫ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    change f x * g x = inner ℝ (F x) (G x)
    rw [h1, h2, real_inner_eq_re_inner, RCLike.re_to_real]; simp [mul_comm]
  have hnorm_sq : ∀ {h : R3 → ℝ} (hh : MemLp h 2 (μBox3 L)),
      ‖hh.toLp h‖ = Real.sqrt (∫ x in boxSetND e3 L, h x ^ 2) := fun {h} hh => by
    have hsq : ‖hh.toLp h‖ ^ 2 = ∫ x in boxSetND e3 L, h x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with x hx
      change inner ℝ ((hh.toLp h) x) ((hh.toLp h) x) = h x ^ 2
      rw [hx]; simp [sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hfg, ← hnorm_sq hf, ← hnorm_sq hg]
  exact abs_real_inner_le_norm F G

private lemma norm_integral_mul_le_l2_box {L : ℝ} {f g : R3 → ℂ}
    (hf : MemLp f 2 (μBox3 L)) (hg : MemLp g 2 (μBox3 L)) :
    ‖∫ x in boxSetND e3 L, f x * g x‖ ≤
      Real.sqrt (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) *
        Real.sqrt (∫ x in boxSetND e3 L, ‖g x‖ ^ 2) := by
  calc ‖∫ x in boxSetND e3 L, f x * g x‖
      ≤ ∫ x in boxSetND e3 L, ‖f x * g x‖ := norm_integral_le_integral_norm _
    _ = ∫ x in boxSetND e3 L, ‖f x‖ * ‖g x‖ := by simp_rw [norm_mul]
    _ ≤ |∫ x in boxSetND e3 L, ‖f x‖ * ‖g x‖| := le_abs_self _
    _ ≤ Real.sqrt (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) *
          Real.sqrt (∫ x in boxSetND e3 L, ‖g x‖ ^ 2) := l2_cs_boxSetND hf.norm hg.norm

private lemma integral_mul_le_l2_face {L : ℝ} (hL : 0 < L) {f g : (Fin 2 → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfn : ∀ y, 0 ≤ f y) (hgn : ∀ y, 0 ≤ g y) :
    ∫ y in boxCube 2 L, f y * g y ≤
      Real.sqrt (∫ y in boxCube 2 L, f y ^ 2) * Real.sqrt (∫ y in boxCube 2 L, g y ^ 2) := by
  have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
    fun y hy i _ => ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
  have hmem : ∀ {h : (Fin 2 → ℝ) → ℝ}, Continuous h →
      MemLp h 2 ((volume : Measure (Fin 2 → ℝ)).restrict (boxCube 2 L)) := fun {h} hh => by
    obtain ⟨B, hB⟩ := (isCompact_univ_pi fun _ : Fin 2 =>
      isCompact_Icc (a := -L / 2) (b := L / 2)).exists_bound_of_continuousOn hh.continuousOn
    have hfin : Fact (volume (boxCube 2 L) < ⊤) :=
      ⟨by rw [volume_boxCube 2 hL.le]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.of_bound hh.aestronglyMeasurable (max B 0) ?_
    rw [ae_restrict_iff' (measurableSet_boxCube 2 L)]
    exact Eventually.of_forall fun y hy => (hB y (hsub hy)).trans (le_max_left _ _)
  let F : Lp ℝ 2 ((volume : Measure (Fin 2 → ℝ)).restrict (boxCube 2 L)) := (hmem hf).toLp f
  let G : Lp ℝ 2 ((volume : Measure (Fin 2 → ℝ)).restrict (boxCube 2 L)) := (hmem hg).toLp g
  have hfg : ∫ y in boxCube 2 L, f y * g y = ⟪F, G⟫ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmem hf).coeFn_toLp, (hmem hg).coeFn_toLp] with y h1 h2
    change f y * g y = inner ℝ (F y) (G y)
    rw [h1, h2]; simp [mul_comm]
  have hnorm_sq : ∀ {h : (Fin 2 → ℝ) → ℝ} (hh : Continuous h),
      ‖(hmem hh).toLp h‖ = Real.sqrt (∫ y in boxCube 2 L, h y ^ 2) := fun {h} hh => by
    have hsq : ‖(hmem hh).toLp h‖ ^ 2 = ∫ y in boxCube 2 L, h y ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hmem hh).coeFn_toLp] with y hy
      change inner ℝ (((hmem hh).toLp h) y) (((hmem hh).toLp h) y) = h y ^ 2
      rw [hy]; simp [sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnn : 0 ≤ ∫ y in boxCube 2 L, f y * g y :=
    setIntegral_nonneg (measurableSet_boxCube 2 L) fun y _ => mul_nonneg (hfn y) (hgn y)
  rw [← abs_of_nonneg hnn, hfg, ← hnorm_sq hf, ← hnorm_sq hg]
  exact abs_real_inner_le_norm F G

private lemma sum_sqrt_mul_sqrt_3 (a b : Fin 3 → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    ∑ j : Fin 3, Real.sqrt (a j) * Real.sqrt (b j) ≤
      Real.sqrt (∑ j : Fin 3, a j) * Real.sqrt (∑ j : Fin 3, b j) := by
  have h := sum_mul_le_sqrt_3 (fun j => Real.sqrt (a j)) (fun j => Real.sqrt (b j))
  have hlhs : ∑ j : Fin 3, |Real.sqrt (a j)| * |Real.sqrt (b j)| =
      ∑ j : Fin 3, Real.sqrt (a j) * Real.sqrt (b j) :=
    Finset.sum_congr rfl fun j _ => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hr1 : ∑ j : Fin 3, (Real.sqrt (a j)) ^ 2 = ∑ j : Fin 3, a j :=
    Finset.sum_congr rfl fun j _ => Real.sq_sqrt (ha j)
  have hr2 : ∑ j : Fin 3, (Real.sqrt (b j)) ^ 2 = ∑ j : Fin 3, b j :=
    Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hb j)
  rw [hlhs, hr1, hr2] at h; exact h

private lemma volume_boxSetND_e3_toReal {L : ℝ} (hL : 0 < L) :
    (volume (boxSetND e3 L)).toReal = L ^ 3 := by
  have hmp := measurePreserving_boxCoordEquiv e3
  have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
    rw [← preimage_boxCoordEquiv_boxSetND e3 L]
    exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
  rw [hpre, volume_boxCube 3 hL.le, ENNReal.toReal_ofReal (by positivity)]

private lemma volume_boxCube2_toReal {L : ℝ} (hL : 0 < L) :
    (volume (boxCube 2 L)).toReal = L ^ 2 := by
  rw [volume_boxCube 2 hL.le, ENNReal.toReal_ofReal (by positivity)]

private lemma h1ValNormSq_eq_int (L : ℝ) (u : H1Box3 L) :
    h1ValNormSq L u = ∫ x, ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 ∂(μBox3 L) := by
  unfold h1ValNormSq
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [valProjCLM.coeFn_compLp u.1] with x hx
  change inner ℝ ((valProjCLM.compLp u.1) x) ((valProjCLM.compLp u.1) x) = _
  rw [hx]; simp [valProjCLM, sq]

private lemma memLp_ofReal_add_I_mul {L : ℝ} {f g : R3 → ℝ}
    (hf : MemLp f 2 (μBox3 L)) (hg : MemLp g 2 (μBox3 L)) :
    MemLp (fun x => (f x : ℂ) + Complex.I * (g x : ℂ)) 2 (μBox3 L) := by
  have h1 : MemLp (fun x => (f x : ℂ)) 2 (μBox3 L) :=
    hf.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp)
  have h2 : MemLp (fun x => (g x : ℂ)) 2 (μBox3 L) :=
    hg.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp)
  exact h1.add (h2.const_mul Complex.I)

private lemma h1ValNormSq_h1MulSmooth_sqrt_le {L C_max : ℝ} {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x) (hC : ∀ x, γ x ≤ C_max)
    (W : H1Box3 L) :
    let hs : ContDiff ℝ 2 (fun x => Real.sqrt (γ x)) := by
      rw [contDiff_iff_contDiffAt]; intro z; exact ContDiffAt.sqrt hγ.contDiffAt (hγpos z).ne'
    h1ValNormSq L (h1MulSmooth L hs W) ≤ C_max * h1ValNormSq L W := by
  intro hs
  rw [h1ValNormSq_eq_int, h1ValNormSq_eq_int, ← integral_const_mul]
  have hint_l : Integrable (fun x =>
      (((h1MulSmooth L hs W).1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2) (μBox3 L) :=
    (memLp_h1_coord L (h1MulSmooth L hs W) 0).integrable_sq
  have hint_r : Integrable (fun x =>
      C_max * ((W.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2) (μBox3 L) :=
    (memLp_h1_coord L W 0).integrable_sq.const_mul C_max
  refine integral_mono_ae hint_l hint_r ?_
  filter_upwards [h1MulSmooth_coeFn_ae L hs W] with x hx
  change (((h1MulSmooth L hs W).1 : R3 → EuclideanSpace ℝ (Fin 4)) x 0) ^ 2 ≤ _
  rw [hx]; simp only [jet4Mul, WithLp.ofLp_toLp, Fin.cases_zero, mul_pow,
    Real.sq_sqrt (hγpos x).le]
  exact mul_le_mul_of_nonneg_right (hC x) (sq_nonneg _)

/-- Weak `H¹` Liouville lifting package for a forward smooth CGO quasimode `v₂ = √γ₂ · u₂`:
constructs weak `H¹₀(Q_L)` difference `w = u₁ - u₂_w`, `L²` forcing `F = q₂ u₂_w - q₁ u₁`
satisfying the weak front-face Poisson equation against every `φ ∈ C²` vanishing on `Γ_-`,
the `L²` quasimode approximation bound `∫ ‖u₂_w - v₂‖² ≤ (C_max L⁴ / (144 c_min²)) ε₂`,
and the exact a.e. identity `F + q₁ w = (q₂ - q₁) u₂_w`. -/
private lemma cgo_forward_lift_approx_L2_3D {X : Set R3} {R L c_min C_max M ε₂ : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L) (hL : 0 < L)
    (hc_min : 0 < c_min) (_hM : 0 ≤ M)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hq₁_le : ∀ x, ‖liouvillePotentialReal γ₁ x‖ ≤ M)
    (hq₂_le : ∀ x, ‖liouvillePotentialReal γ₂ x‖ ≤ M)
    (hdtn : HasEqualWeakH1FrontFaceDtN hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂)
    {v₂ u₂ : R3 → ℂ} (hv₂ : ContDiff ℝ 2 v₂) (hu₂ : ContDiff ℝ 2 u₂)
    (hvu : ∀ x, u₂ x = (realCondSqrt γ₂ x)⁻¹ * v₂ x)
    (hres : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC (isoMat3 γ₂)) u₂ x‖ ^ 2 ≤ ε₂) :
    ∃ (w_re w_im : H1Box3 L) (F_re F_im : Lp ℝ 2 (μBox3 L)) (u₂_re u₂_im : H1Box3 L),
      w_re ∈ H10Box3 L hL ∧ w_im ∈ H10Box3 L hL ∧
      (∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBackFaces3D L φ →
        (∫ x in boxSetND b3 L,
            ∑ i : Fin 3, (w_re.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
          ∫ x in boxSetND b3 L, (F_re : R3 → ℝ) x * φ x) ∧
      (∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBackFaces3D L φ →
        (∫ x in boxSetND b3 L,
            ∑ i : Fin 3, (w_im.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
          ∫ x in boxSetND b3 L, (F_im : R3 → ℝ) x * φ x) ∧
      (∫ x in boxSetND e3 L,
          ‖((((u₂_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
              Complex.I * (((u₂_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) - v₂ x‖ ^ 2 ≤
        C_max * (L ^ 4 / (144 * c_min ^ 2)) * ε₂) ∧
      (∀ᵐ x ∂(μBox3 L),
        ((((F_re : R3 → ℝ) x : ℝ) : ℂ) + Complex.I * (((F_im : R3 → ℝ) x : ℝ) : ℂ)) +
          liouvillePotentialReal γ₁ x *
            ((((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
              Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) =
        (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
          ((((u₂_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
            Complex.I * (((u₂_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ))) := by
  have hγ₁pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  let s₁ : R3 → ℝ := fun x => Real.sqrt (γ₁ x)
  let s₂ : R3 → ℝ := fun x => Real.sqrt (γ₂ x)
  have hs₁ : ContDiff ℝ 2 s₁ := by
    rw [contDiff_iff_contDiffAt]; intro z; exact ContDiffAt.sqrt hγ₁.contDiffAt (hγ₁pos z).ne'
  have hs₂ : ContDiff ℝ 2 s₂ := by
    rw [contDiff_iff_contDiffAt]; intro z; exact ContDiffAt.sqrt hγ₂.contDiffAt (hγ₂pos z).ne'
  let g_re : R3 → ℝ := fun x => (u₂ x).re
  let g_im : R3 → ℝ := fun x => (u₂ x).im
  have hg_re : ContDiff ℝ 2 g_re := Complex.reCLM.contDiff.comp hu₂
  have hg_im : ContDiff ℝ 2 g_im := Complex.imCLM.contDiff.comp hu₂
  let G_re := embH1 L hL g_re (hg_re.of_le (by norm_num))
  let G_im := embH1 L hL g_im (hg_im.of_le (by norm_num))
  let U₁_re := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
    (isAnisoElliptic_isoMat3 hbnd₁) G_re
  let U₁_im := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
    (isAnisoElliptic_isoMat3 hbnd₁) G_im
  let U₂_re := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₂) G_re
  let U₂_im := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₂) G_im
  let u₁_re := h1MulSmooth L hs₁ U₁_re
  let u₁_im := h1MulSmooth L hs₁ U₁_im
  let u₂_re := h1MulSmooth L hs₂ U₂_re
  let u₂_im := h1MulSmooth L hs₂ U₂_im
  let w_re := u₁_re - u₂_re
  let w_im := u₁_im - u₂_im
  have hs_out : ∀ {γ : R3 → ℝ}, tsupport (fun x => γ x - 1) ⊆ X →
      ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → Real.sqrt (γ x) = 1 := fun {γ} hs x hx => by
    have h0 : γ x - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z => γ z - 1) fun h => hx (hXsub (hs h))
    rw [show γ x = 1 by linarith, Real.sqrt_one]
  have hw_H10 : ∀ {g : R3 → ℝ} (hg : ContDiff ℝ 2 g),
      h1MulSmooth L hs₁ (weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) (embH1 L hL g (hg.of_le (by norm_num)))) -
      h1MulSmooth L hs₂ (weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₂) (embH1 L hL g (hg.of_le (by norm_num)))) ∈
        H10Box3 L hL := by
    intro g hg
    let G := embH1 L hL g (hg.of_le (by norm_num))
    let U₁ := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) G
    let U₂ := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) G
    have h1 : h1MulSmooth L hs₁ (U₁ - G) ∈ H10Box3 L hL :=
      h1MulSmooth_mem_H10 hL hs₁ (weakAnisoDirichletLift_sub_mem hL hc_min
        (continuous_isoMat3 hγ₁.continuous) (isAnisoElliptic_isoMat3 hbnd₁) G)
    have h2 : h1MulSmooth L hs₂ (U₂ - G) ∈ H10Box3 L hL :=
      h1MulSmooth_mem_H10 hL hs₂ (weakAnisoDirichletLift_sub_mem hL hc_min
        (continuous_isoMat3 hγ₂.continuous) (isAnisoElliptic_isoMat3 hbnd₂) G)
    have hbdry : VanishesBoxBdryR L (fun x => s₁ x * g x - s₂ x * g x) := fun j y _ => by
      have hz : ∀ t : ℝ, |t| = L / 2 →
          s₁ (boxPoint b3 j t y) * g (boxPoint b3 j t y) -
            s₂ (boxPoint b3 j t y) * g (boxPoint b3 j t y) = 0 := fun t ht => by
        have hnot : boxPoint b3 j t y ∉ Metric.closedBall (0 : R3) R := fun hm => by
          rw [Metric.mem_closedBall, dist_zero_right] at hm
          have hc := abs_real_inner_le_norm (b3 j) (boxPoint b3 j t y)
          rw [boxPoint_inner_same, ht, b3.orthonormal.1 j, one_mul] at hc; linarith
        dsimp only [s₁, s₂]; rw [hs_out hsupp₁ _ hnot, hs_out hsupp₂ _ hnot]; ring
      exact ⟨hz (L / 2) (abs_of_pos (by linarith)),
        hz (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩
    have h3 : h1MulSmooth L hs₁ G - h1MulSmooth L hs₂ G ∈ H10Box3 L hL := by
      rw [h1MulSmooth_embH1 hL hs₁ (hg.of_le (by norm_num)),
        h1MulSmooth_embH1 hL hs₂ (hg.of_le (by norm_num)), ← embH1_sub]
      exact embH1_mem_H10Box3 hL ((hs₁.mul hg).sub (hs₂.mul hg)) hbdry
    have heq : h1MulSmooth L hs₁ U₁ - h1MulSmooth L hs₂ U₂ =
        h1MulSmooth L hs₁ (U₁ - G) - h1MulSmooth L hs₂ (U₂ - G) +
          (h1MulSmooth L hs₁ G - h1MulSmooth L hs₂ G) := by
      rw [h1MulSmooth_sub, h1MulSmooth_sub]; abel
    rw [heq]
    exact (H10Box3 L hL).add_mem ((H10Box3 L hL).sub_mem h1 h2) h3
  have hqR_cont : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialR γ) := fun {γ} hγ hγp => by
    have h1 : ∀ x, liouvillePotentialR γ x = (liouvillePotentialReal γ x).re := fun x => by
      rw [liouvillePotentialReal_eq_ofReal_R hγ hγp x, Complex.ofReal_re]
    rw [funext h1]
    have hsc := contDiff_realCondSqrt hγ hγp
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt γ))]
      exact continuous_finsetSum_pd _ fun j _ => continuous_dirDeriv2 b3 j hsc
    exact Complex.continuous_re.comp (hl.div hsc.continuous (realCondSqrt_ne_zero hγp))
  have hqR_le : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      (∀ x, ‖liouvillePotentialReal γ x‖ ≤ M) → ∀ x, |liouvillePotentialR γ x| ≤ M :=
    fun {γ} hγ hγp hle x => by
      have h := hle x
      rw [liouvillePotentialReal_eq_ofReal_R hγ hγp x, Complex.norm_real, Real.norm_eq_abs] at h
      exact h
  have hmem_F : ∀ (a b : H1Box3 L),
      MemLp (fun x => liouvillePotentialR γ₂ x * (b.1 x : EuclideanSpace ℝ (Fin 4)) 0 -
        liouvillePotentialR γ₁ x * (a.1 x : EuclideanSpace ℝ (Fin 4)) 0) 2 (μBox3 L) :=
    fun a b => by
    have hmul : ∀ {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγp : ∀ x, 0 < γ x),
        (∀ x, ‖liouvillePotentialReal γ x‖ ≤ M) → ∀ (v : H1Box3 L),
        MemLp (fun x => liouvillePotentialR γ x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0) 2 (μBox3 L)
        := fun {γ} hγ hγp hle v => by
      refine ((memLp_h1_coord L v 0).norm.const_mul M).mono'
        ((hqR_cont hγ hγp).aestronglyMeasurable.mul (memLp_h1_coord L v 0).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hqR_le hγ hγp hle x) (abs_nonneg _)
    exact (hmul hγ₂ hγ₂pos hq₂_le b).sub (hmul hγ₁ hγ₁pos hq₁_le a)
  let F_re : Lp ℝ 2 (μBox3 L) := (hmem_F u₁_re u₂_re).toLp _
  let F_im : Lp ℝ 2 (μBox3 L) := (hmem_F u₁_im u₂_im).toLp _
  have hweak_gen : ∀ {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (φ : R3 → ℝ),
      ContDiff ℝ 2 φ → VanishesBackFaces3D L φ →
      let G := embH1 L hL g (hg.of_le (by norm_num))
      let a := h1MulSmooth L hs₁ (weakAnisoDirichletLift hL hc_min
        (continuous_isoMat3 hγ₁.continuous) (isAnisoElliptic_isoMat3 hbnd₁) G)
      let b := h1MulSmooth L hs₂ (weakAnisoDirichletLift hL hc_min
        (continuous_isoMat3 hγ₂.continuous) (isAnisoElliptic_isoMat3 hbnd₂) G)
      (∫ x in boxSetND b3 L,
          ∑ i : Fin 3, ((a - b).1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
        ∫ x in boxSetND b3 L, ((hmem_F a b).toLp _ : R3 → ℝ) x * φ x := by
    intro g hg φ hφ hback G a b
    have h1 := weak_liouville_pairing_H1 hXsub hRL hL hc_min hγ₁ hbnd₁ hsupp₁ G hφ
    have h2 := weak_liouville_pairing_H1 hXsub hRL hL hc_min hγ₂ hbnd₂ hsupp₂ G hφ
    have heq_dtn := hdtn g φ hg hφ hback
    have hsub_eq : (∫ x in boxSetND b3 L,
          ∑ k : Fin 3, (a.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) -
        (∫ x in boxSetND b3 L,
          ∑ k : Fin 3, (b.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) =
        (∫ x in boxSetND b3 L,
          liouvillePotentialR γ₂ x * (b.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) -
        (∫ x in boxSetND b3 L,
          liouvillePotentialR γ₁ x * (a.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) := by
      dsimp only [a, b, G, s₁, s₂] at h1 h2 heq_dtn ⊢; linarith
    have hint_g : ∀ (v : H1Box3 L), Integrable (fun x =>
        ∑ k : Fin 3, (v.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) (μBox3 L) :=
      fun v => integrable_finsetSum _ fun k _ => (memLp_h1_coord L v k.succ).integrable_mul
        (memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 (hφ.of_le (by norm_num)) k))
    have hint_p : ∀ {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγp : ∀ x, 0 < γ x),
        (∀ x, ‖liouvillePotentialReal γ x‖ ≤ M) → ∀ (v : H1Box3 L),
        Integrable (fun x => liouvillePotentialR γ x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x)
          (μBox3 L) := fun {γ} hγ hγp hle v =>
      ((memLp_h1_coord L v 0).integrable_mul
        (memLp_two_μBox3_of_continuous L ((hqR_cont hγ hγp).mul hφ.continuous))).congr
          (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
    have hlhs : (∫ x in boxSetND b3 L,
          ∑ i : Fin 3, ((a - b).1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
        (∫ x in boxSetND b3 L,
          ∑ k : Fin 3, (a.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) -
        (∫ x in boxSetND b3 L,
          ∑ k : Fin 3, (b.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) := by
      rw [← integral_sub (hint_g a) (hint_g b)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub a.1 b.1] with x hx
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hxk : ((a - b).1 x : EuclideanSpace ℝ (Fin 4)) k.succ =
          (a.1 x : EuclideanSpace ℝ (Fin 4)) k.succ -
            (b.1 x : EuclideanSpace ℝ (Fin 4)) k.succ := by
        change ((a.1 - b.1) x : EuclideanSpace ℝ (Fin 4)) k.succ = _
        rw [hx, Pi.sub_apply]; rfl
      rw [hxk]; ring
    have hrhs : (∫ x in boxSetND b3 L, ((hmem_F a b).toLp _ : R3 → ℝ) x * φ x) =
        (∫ x in boxSetND b3 L,
          liouvillePotentialR γ₂ x * (b.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) -
        (∫ x in boxSetND b3 L,
          liouvillePotentialR γ₁ x * (a.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) := by
      rw [← integral_sub (hint_p hγ₂ hγ₂pos hq₂_le b) (hint_p hγ₁ hγ₁pos hq₁_le a)]
      refine integral_congr_ae ?_
      filter_upwards [(hmem_F a b).coeFn_toLp] with x hx
      change ((hmem_F a b).toLp _ : R3 → ℝ) x * φ x = _
      rw [hx]; ring
    rw [hlhs, hrhs, hsub_eq]
  refine ⟨w_re, w_im, F_re, F_im, u₂_re, u₂_im, hw_H10 hg_re, hw_H10 hg_im,
    hweak_gen hg_re, hweak_gen hg_im, ?_, ?_⟩
  · -- L² quasimode approximation bound: ∫ ‖u₂_w - v₂‖² ≤ C_max * (L⁴ / (144 c_min²)) * ε₂
    have hv₂_re : ContDiff ℝ 1 (fun x => (v₂ x).re) :=
      (Complex.reCLM.contDiff.comp hv₂).of_le (by norm_num)
    have hv₂_im : ContDiff ℝ 1 (fun x => (v₂ x).im) :=
      (Complex.imCLM.contDiff.comp hv₂).of_le (by norm_num)
    have hs2_mul_re : (fun x => s₂ x * g_re x) = fun x => (v₂ x).re := funext fun x => by
      have h := hvu x
      have hmul : ((s₂ x : ℝ) : ℂ) * u₂ x = v₂ x := by
        rw [h]; unfold realCondSqrt
        have hne : ((s₂ x : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγ₂pos x)).ne'
        change ((s₂ x : ℝ) : ℂ) * (((s₂ x : ℝ) : ℂ)⁻¹ * v₂ x) = v₂ x
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      have hre := congrArg Complex.re hmul
      simpa [g_re] using hre
    have hs2_mul_im : (fun x => s₂ x * g_im x) = fun x => (v₂ x).im := funext fun x => by
      have h := hvu x
      have hmul : ((s₂ x : ℝ) : ℂ) * u₂ x = v₂ x := by
        rw [h]; unfold realCondSqrt
        have hne : ((s₂ x : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγ₂pos x)).ne'
        change ((s₂ x : ℝ) : ℂ) * (((s₂ x : ℝ) : ℂ)⁻¹ * v₂ x) = v₂ x
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      have him := congrArg Complex.im hmul
      simpa [g_im] using him
    have hdiff_re : u₂_re - embH1 L hL (fun x => (v₂ x).re) hv₂_re =
        h1MulSmooth L hs₂ (U₂_re - G_re) := by
      rw [h1MulSmooth_sub, h1MulSmooth_embH1 hL hs₂ (hg_re.of_le (by norm_num))]
      congr 1; apply Subtype.ext; apply Lp.ext
      filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hv₂_re)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((hs₂.of_le (by norm_num)).mul (hg_re.of_le (by norm_num))))).coeFn_toLp]
        with x h1 h2
      change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hv₂_re)).toLp _ x) =
        ((memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((hs₂.of_le (by norm_num)).mul (hg_re.of_le (by norm_num))))).toLp _ x)
      rw [h1, h2, hs2_mul_re]
    have hdiff_im : u₂_im - embH1 L hL (fun x => (v₂ x).im) hv₂_im =
        h1MulSmooth L hs₂ (U₂_im - G_im) := by
      rw [h1MulSmooth_sub, h1MulSmooth_embH1 hL hs₂ (hg_im.of_le (by norm_num))]
      congr 1; apply Subtype.ext; apply Lp.ext
      filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hv₂_im)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((hs₂.of_le (by norm_num)).mul (hg_im.of_le (by norm_num))))).coeFn_toLp]
        with x h1 h2
      change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hv₂_im)).toLp _ x) =
        ((memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((hs₂.of_le (by norm_num)).mul (hg_im.of_le (by norm_num))))).toLp _ x)
      rw [h1, h2, hs2_mul_im]
    have hL2_eq : ∫ x in boxSetND e3 L,
          ‖((((u₂_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
              Complex.I * (((u₂_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) - v₂ x‖ ^ 2 =
        h1ValNormSq L (u₂_re - embH1 L hL (fun x => (v₂ x).re) hv₂_re) +
          h1ValNormSq L (u₂_im - embH1 L hL (fun x => (v₂ x).im) hv₂_im) := by
      rw [h1ValNormSq_eq_int, h1ValNormSq_eq_int]
      have hi1 :=
        (memLp_h1_coord L (u₂_re - embH1 L hL (fun x => (v₂ x).re) hv₂_re) 0).integrable_sq
      have hi2 :=
        (memLp_h1_coord L (u₂_im - embH1 L hL (fun x => (v₂ x).im) hv₂_im) 0).integrable_sq
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u₂_re.1 (embH1 L hL (fun x => (v₂ x).re) hv₂_re).1,
        Lp.coeFn_sub u₂_im.1 (embH1 L hL (fun x => (v₂ x).im) hv₂_im).1,
        (memLp_two_μBox3_of_continuous L (continuous_jet4 hv₂_re)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L (continuous_jet4 hv₂_im)).coeFn_toLp] with x hr hi hvr hvi
      have hre_x : ((u₂_re - embH1 L hL (fun z => (v₂ z).re) hv₂_re).1 x :
          EuclideanSpace ℝ (Fin 4)) 0 = (u₂_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 - (v₂ x).re := by
        change ((u₂_re.1 - (embH1 L hL (fun z => (v₂ z).re) hv₂_re).1) x :
          EuclideanSpace ℝ (Fin 4)) 0 = _
        rw [hr, Pi.sub_apply]
        change (u₂_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 -
          ((memLp_two_μBox3_of_continuous L (continuous_jet4 hv₂_re)).toLp (jet4 _) x 0) = _
        rw [hvr]; simp [jet4]
      have him_x : ((u₂_im - embH1 L hL (fun z => (v₂ z).im) hv₂_im).1 x :
          EuclideanSpace ℝ (Fin 4)) 0 = (u₂_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 - (v₂ x).im := by
        change ((u₂_im.1 - (embH1 L hL (fun z => (v₂ z).im) hv₂_im).1) x :
          EuclideanSpace ℝ (Fin 4)) 0 = _
        rw [hi, Pi.sub_apply]
        change (u₂_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 -
          ((memLp_two_μBox3_of_continuous L (continuous_jet4 hv₂_im)).toLp (jet4 _) x 0) = _
        rw [hvi]; simp [jet4]
      rw [hre_x, him_x, Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hA₂ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => isoMat3 γ₂ x i j) := fun i j => by
      unfold isoMat3; by_cases h : i = j <;> simp [h, hγ₂, contDiff_const]
    have hap := aniso_box_H1_apriori_est_weak_C hL hc_min hA₂ (isAnisoElliptic_isoMat3 hbnd₂) hu₂
    have hgrad_le : h1GradNormSq L (U₂_re - G_re) + h1GradNormSq L (U₂_im - G_im) ≤
        (L ^ 2 / (12 * c_min ^ 2)) * ε₂ :=
      hap.trans (mul_le_mul_of_nonneg_left hres (by positivity))
    have hval_re := (h1ValNormSq_h1MulSmooth_sqrt_le hγ₂ hγ₂pos (fun x => (hbnd₂ x).2)
      (U₂_re - G_re)).trans (mul_le_mul_of_nonneg_left (h10_poincare_ineq hL
        (weakAnisoDirichletLift_sub_mem hL hc_min (continuous_isoMat3 hγ₂.continuous)
          (isAnisoElliptic_isoMat3 hbnd₂) G_re)) hCmax.le)
    have hval_im := (h1ValNormSq_h1MulSmooth_sqrt_le hγ₂ hγ₂pos (fun x => (hbnd₂ x).2)
      (U₂_im - G_im)).trans (mul_le_mul_of_nonneg_left (h10_poincare_ineq hL
        (weakAnisoDirichletLift_sub_mem hL hc_min (continuous_isoMat3 hγ₂.continuous)
          (isAnisoElliptic_isoMat3 hbnd₂) G_im)) hCmax.le)
    rw [hL2_eq, hdiff_re, hdiff_im]
    calc h1ValNormSq L (h1MulSmooth L hs₂ (U₂_re - G_re)) +
          h1ValNormSq L (h1MulSmooth L hs₂ (U₂_im - G_im))
        ≤ C_max * (L ^ 2 / 12 * h1GradNormSq L (U₂_re - G_re)) +
          C_max * (L ^ 2 / 12 * h1GradNormSq L (U₂_im - G_im)) := add_le_add hval_re hval_im
      _ = C_max * (L ^ 2 / 12) *
            (h1GradNormSq L (U₂_re - G_re) + h1GradNormSq L (U₂_im - G_im)) := by ring
      _ ≤ C_max * (L ^ 2 / 12) * ((L ^ 2 / (12 * c_min ^ 2)) * ε₂) :=
            mul_le_mul_of_nonneg_left hgrad_le (by positivity)
      _ = C_max * (L ^ 4 / (144 * c_min ^ 2)) * ε₂ := by ring
  · -- Exact a.e. identity F + q₁ w = (q₂ - q₁) u₂_w
    filter_upwards [(hmem_F u₁_re u₂_re).coeFn_toLp, (hmem_F u₁_im u₂_im).coeFn_toLp,
      Lp.coeFn_sub u₁_re.1 u₂_re.1, Lp.coeFn_sub u₁_im.1 u₂_im.1] with x hFr hFi hwr hwi
    change ((((F_re : R3 → ℝ) x : ℝ) : ℂ) + Complex.I * (((F_im : R3 → ℝ) x : ℝ) : ℂ)) +
        liouvillePotentialReal γ₁ x *
          ((((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
            Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) = _
    have hwr0 : (w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 =
        (u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 - (u₂_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
      change ((u₁_re.1 - u₂_re.1) x : EuclideanSpace ℝ (Fin 4)) 0 = _; rw [hwr, Pi.sub_apply]; rfl
    have hwi0 : (w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 =
        (u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 - (u₂_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
      change ((u₁_im.1 - u₂_im.1) x : EuclideanSpace ℝ (Fin 4)) 0 = _; rw [hwi, Pi.sub_apply]; rfl
    rw [hFr, hFi, hwr0, hwi0, liouvillePotentialReal_eq_ofReal_R hγ₁ hγ₁pos x,
      liouvillePotentialReal_eq_ofReal_R hγ₂ hγ₂pos x]
    push_cast; ring

private lemma continuous_buPhi (ω : R3) (α : ℝ) : Continuous (buPhi ω α) :=
  (innerSL ℝ ω).continuous.add (continuous_const.mul ((innerSL ℝ ω).continuous.pow 2))

private lemma partial_data_carleman_back_bound_3D
    {L M s β E_max K_ap ε₂ η_a η_b η_f ρ : ℝ}
    (hL : 0 < L) (hM_pos : 0 < M) (hs_pos : 0 < s) (hβ_pos : 0 < β)
    (hβ_ge_s : s ≤ β) (hEmax_pos : 0 < E_max) (hKap_pos : 0 < K_ap)
    (hρ_nn : 0 ≤ ρ) (hρ_le1 : ρ ≤ 1)
    {ω ζ : R3} (hω : ‖ω‖ = 1) (hω_lo : ∀ j : Fin 3, 1 / 20 ≤ ω j)
    (hω_le1 : ∀ j : Fin 3, ω j ≤ 1) (hζ_ne : ζ ≠ 0) (hω_orth : ⟪ω, ζ⟫ = 0)
    (hβ_phi : 1 * L * Real.sqrt 3 ≤ β)
    (hβ_q : 4 * M ^ 2 ≤ 1 * β ^ 2)
    (hβ_eq : β = cgoBetaND (‖ζ‖ • b3 0) s)
    {q₁ q₂ v₂ ψ₂ wN u₂_val F_val w_val : R3 → ℂ}
    (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_le : ∀ x, ‖q₁ x‖ ≤ M) (hqd_le : ∀ x, ‖q₂ x - q₁ x‖ ≤ 2 * M)
    (hv₂_c : Continuous v₂) (hψ₂_c : Continuous ψ₂)
    (hv₂_eq : ∀ x, v₂ x = rotPlaneWave3D hζ_ne hω hω_orth s 1 x * (1 + ψ₂ x))
    (hrem₂ : ∫ x in boxSetND e3 L, ‖ψ₂ x‖ ^ 2 ≤ (4 * L) ^ 3 * ρ ^ 2)
    (hwN_cd : ContDiff ℝ 2 wN) (hwN_bdry : VanishesOnBoxBdry3D L wN)
    (hu2_val_mem : MemLp u₂_val 2 (μBox3 L)) (hF_val_mem : MemLp F_val 2 (μBox3 L))
    (hw_val_mem : MemLp w_val 2 (μBox3 L))
    (hFw_ae : ∀ᵐ x ∂(μBox3 L), F_val x + q₁ x * w_val x = (q₂ x - q₁ x) * u₂_val x)
    (hu2_approx : ∫ x in boxSetND e3 L, ‖u₂_val x - v₂ x‖ ^ 2 ≤ K_ap * ε₂)
    (hε2_1 : ε₂ ≤ 1 / (16 * M ^ 2 * E_max * K_ap))
    (ha_le : ∫ x in boxSetND e3 L, ‖wN x - w_val x‖ ^ 2 ≤ η_a)
    (hηa_1 : η_a ≤ 1 / (4 * M ^ 2 * E_max))
    (hb_le : ∫ x in boxSetND e3 L, ‖-laplacian wN x - F_val x‖ ^ 2 ≤ η_b)
    (hηb_1 : η_b ≤ 1 / (4 * E_max))
    (hf_le : frontFaceBdryNormSq L wN ≤ η_f)
    (hηf_1 : η_f ≤ 1 / (3 * β * E_max))
    (hE2_le : ∀ x : R3, (∀ j : Fin 3, |x j| ≤ L / 2) →
      Real.exp (2 * β * buPhi ω (1 / β) x) ≤ E_max)
    (hsq_le : ∀ x : R3, (∀ j : Fin 3, |x j| ≤ L / 2) → ⟪ω, x⟫ ^ 2 ≤ (3 / 4) * L ^ 2) :
    ∑ j : Fin 3, ∫ y in boxCube 2 L,
        Real.exp (2 * β * buPhi ω (1 / β) (boxPoint e3 j (-L / 2) y)) *
          ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ ^ 2 ≤
      20 * (2 * (2080 * M ^ 2 * L ^ 3 * Real.exp ((3 / 4) * L ^ 2) + 3) + 1) / s := by
  set α : ℝ := 1 / β
  set C_carl : ℝ := 2 * (2080 * M ^ 2 * L ^ 3 * Real.exp ((3 / 4) * L ^ 2) + 3) + 1
  have hω_nn : ∀ j : Fin 3, 0 ≤ ω j := fun j => le_trans (by norm_num) (hω_lo j)
  have hmem_box_abs : ∀ x ∈ boxSetND e3 L, ∀ j : Fin 3, |x j| ≤ L / 2 := fun x hx j => by
    have hj := hx j; rw [inner_e3_right] at hj
    exact abs_le.mpr ⟨by linarith only [hj.1], hj.2⟩
  have h2βφ_eq : ∀ x : R3, 2 * β * buPhi ω α x = 2 * β * ⟪ω, x⟫ + ⟪ω, x⟫ ^ 2 := fun x => by
    unfold buPhi; dsimp only [α]; field_simp [hβ_pos.ne']
  have hcarl := bukhgeim_uhlmann_carleman_estimate_3D_complex hL zero_lt_one hM_pos.le hβ_pos
    hβ_phi hβ_q hω hω_nn hq₁_c (fun x _ => hq₁_le x) hwN_cd hwN_bdry
  have hbulk_ub : ∫ x in boxSetND e3 L, Real.exp (2 * β * buPhi ω α x) *
        ‖-laplacian wN x + q₁ x * wN x‖ ^ 2 ≤
      2080 * M ^ 2 * L ^ 3 * Real.exp ((3 / 4) * L ^ 2) + 3 := by
    have hlap_c : Continuous (laplacian wN) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 wN)]
      exact continuous_finsetSum_pd _ fun j _ => continuous_dirDeriv2 e3 j hwN_cd
    have hE2_c : Continuous (fun x => Real.exp (2 * β * buPhi ω α x)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_buPhi ω α))
    have hint_lhs : IntegrableOn (fun x => Real.exp (2 * β * buPhi ω α x) *
        ‖-laplacian wN x + q₁ x * wN x‖ ^ 2) (boxSetND e3 L) volume :=
      integrableOn_boxSetND_R_of_continuous L
        (hE2_c.mul ((hlap_c.neg.add (hq₁_c.mul hwN_cd.continuous)).norm.pow 2))
    have hint_1 : IntegrableOn (fun x => 4 * (Real.exp (2 * β * buPhi ω α x) *
        ‖(q₂ x - q₁ x) * v₂ x‖ ^ 2)) (boxSetND e3 L) volume :=
      integrableOn_boxSetND_R_of_continuous L
        (continuous_const.mul (hE2_c.mul (((hq₂_c.sub hq₁_c).mul hv₂_c).norm.pow 2)))
    have hint_2 : IntegrableOn (fun x => (16 * M ^ 2 * E_max) * ‖u₂_val x - v₂ x‖ ^ 2)
        (boxSetND e3 L) volume :=
      ((hu2_val_mem.sub (memLp_two_μBox3_of_continuous L hv₂_c)).norm.integrable_sq).const_mul _
    have hint_3 : IntegrableOn (fun x => (4 * E_max) * ‖-laplacian wN x - F_val x‖ ^ 2)
        (boxSetND e3 L) volume :=
      (((memLp_two_μBox3_of_continuous L hlap_c.neg).sub hF_val_mem).norm.integrable_sq).const_mul _
    have hint_4 : IntegrableOn (fun x => (4 * M ^ 2 * E_max) * ‖wN x - w_val x‖ ^ 2)
        (boxSetND e3 L) volume :=
      (((memLp_two_μBox3_of_continuous L hwN_cd.continuous).sub
        hw_val_mem).norm.integrable_sq).const_mul _
    have hi12 : IntegrableOn (fun x => 4 * (Real.exp (2 * β * buPhi ω α x) *
        ‖(q₂ x - q₁ x) * v₂ x‖ ^ 2) + (16 * M ^ 2 * E_max) * ‖u₂_val x - v₂ x‖ ^ 2)
        (boxSetND e3 L) volume := hint_1.add hint_2
    have hi123 : IntegrableOn (fun x => (4 * (Real.exp (2 * β * buPhi ω α x) *
        ‖(q₂ x - q₁ x) * v₂ x‖ ^ 2) + (16 * M ^ 2 * E_max) * ‖u₂_val x - v₂ x‖ ^ 2) +
        (4 * E_max) * ‖-laplacian wN x - F_val x‖ ^ 2) (boxSetND e3 L) volume :=
      hi12.add hint_3
    have hi1234 : IntegrableOn (fun x => ((4 * (Real.exp (2 * β * buPhi ω α x) *
        ‖(q₂ x - q₁ x) * v₂ x‖ ^ 2) + (16 * M ^ 2 * E_max) * ‖u₂_val x - v₂ x‖ ^ 2) +
        (4 * E_max) * ‖-laplacian wN x - F_val x‖ ^ 2) +
        (4 * M ^ 2 * E_max) * ‖wN x - w_val x‖ ^ 2) (boxSetND e3 L) volume :=
      hi123.add hint_4
    have hmono : ∫ x in boxSetND e3 L, Real.exp (2 * β * buPhi ω α x) *
          ‖-laplacian wN x + q₁ x * wN x‖ ^ 2 ≤
        (∫ x in boxSetND e3 L, 4 * (Real.exp (2 * β * buPhi ω α x) *
          ‖(q₂ x - q₁ x) * v₂ x‖ ^ 2)) +
        (∫ x in boxSetND e3 L, (16 * M ^ 2 * E_max) * ‖u₂_val x - v₂ x‖ ^ 2) +
        (∫ x in boxSetND e3 L, (4 * E_max) * ‖-laplacian wN x - F_val x‖ ^ 2) +
        (∫ x in boxSetND e3 L, (4 * M ^ 2 * E_max) * ‖wN x - w_val x‖ ^ 2) := by
      rw [← integral_add hint_1 hint_2, ← integral_add hi12 hint_3, ← integral_add hi123 hint_4]
      refine integral_mono_ae hint_lhs hi1234 ?_
      filter_upwards [hFw_ae, ae_restrict_mem (measurableSet_boxSetND e3 L)] with x hFw hx
      have hdecomp : -laplacian wN x + q₁ x * wN x =
          (q₂ x - q₁ x) * v₂ x + (q₂ x - q₁ x) * (u₂_val x - v₂ x) +
          (-laplacian wN x - F_val x) + q₁ x * (wN x - w_val x) := by linear_combination hFw
      have htri : ‖-laplacian wN x + q₁ x * wN x‖ ≤
          ‖(q₂ x - q₁ x) * v₂ x‖ + (2 * M * ‖u₂_val x - v₂ x‖) +
          ‖-laplacian wN x - F_val x‖ + (M * ‖wN x - w_val x‖) := by
        rw [hdecomp]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) le_rfl)) ?_)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hqd_le x) (norm_nonneg _)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hq₁_le x) (norm_nonneg _)
      have h4sq : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤
          4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 + 4 * d ^ 2 := fun a b c d => by
        nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
          sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
      have hnsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (h4sq _ _ _ _)
      have hEx_le := hE2_le x (hmem_box_abs x hx)
      have hEx_nn := (Real.exp_pos (2 * β * buPhi ω α x)).le
      have hm1 : Real.exp (2 * β * buPhi ω α x) * ‖-laplacian wN x + q₁ x * wN x‖ ^ 2 ≤
          Real.exp (2 * β * buPhi ω α x) *
            (4 * ‖(q₂ x - q₁ x) * v₂ x‖ ^ 2 + 4 * (2 * M * ‖u₂_val x - v₂ x‖) ^ 2 +
              4 * ‖-laplacian wN x - F_val x‖ ^ 2 + 4 * (M * ‖wN x - w_val x‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hnsq hEx_nn
      have hm2 : Real.exp (2 * β * buPhi ω α x) * (4 * (2 * M * ‖u₂_val x - v₂ x‖) ^ 2) ≤
          16 * M ^ 2 * E_max * ‖u₂_val x - v₂ x‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right hEx_le (by positivity)).trans_eq (by ring)
      have hm3 : Real.exp (2 * β * buPhi ω α x) * (4 * ‖-laplacian wN x - F_val x‖ ^ 2) ≤
          4 * E_max * ‖-laplacian wN x - F_val x‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right hEx_le (by positivity)).trans_eq (by ring)
      have hm4 : Real.exp (2 * β * buPhi ω α x) * (4 * (M * ‖wN x - w_val x‖) ^ 2) ≤
          4 * M ^ 2 * E_max * ‖wN x - w_val x‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right hEx_le (by positivity)).trans_eq (by ring)
      linarith only [hm1, hm2, hm3, hm4]
    have hI1 : ∫ x in boxSetND e3 L, 4 * (Real.exp (2 * β * buPhi ω α x) *
          ‖(q₂ x - q₁ x) * v₂ x‖ ^ 2) ≤ 2080 * M ^ 2 * L ^ 3 * Real.exp ((3 / 4) * L ^ 2) := by
      have hpt1 : ∀ x ∈ boxSetND e3 L, 4 * (Real.exp (2 * β * buPhi ω α x) *
            ‖(q₂ x - q₁ x) * v₂ x‖ ^ 2) ≤
          (16 * M ^ 2 * Real.exp ((3 / 4) * L ^ 2)) * (2 + 2 * ‖ψ₂ x‖ ^ 2) := fun x hx => by
        rw [hv₂_eq x, norm_mul, norm_mul, mul_pow, mul_pow, norm_rotPlaneWave3D, ← hβ_eq]
        have hcancel : Real.exp (2 * β * buPhi ω α x) *
            Real.exp (-(1 * β) * ⟪ω, x⟫) ^ 2 ≤ Real.exp ((3 / 4) * L ^ 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, h2βφ_eq x]
          refine Real.exp_le_exp.mpr ?_
          have hsimp : 2 * β * ⟪ω, x⟫ + ⟪ω, x⟫ ^ 2 + (2 : ℕ) * (-(1 * β) * ⟪ω, x⟫) =
              ⟪ω, x⟫ ^ 2 := by push_cast; ring
          rw [hsimp]; exact hsq_le x (hmem_box_abs x hx)
        have hq2 : ‖q₂ x - q₁ x‖ ^ 2 ≤ 4 * M ^ 2 := by
          have h := pow_le_pow_left₀ (norm_nonneg _) (hqd_le x) 2
          linarith only [h]
        have h1ψ : ‖(1 : ℂ) + ψ₂ x‖ ^ 2 ≤ 2 + 2 * ‖ψ₂ x‖ ^ 2 := by
          have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (1 : ℂ) (ψ₂ x)) 2
          rw [norm_one] at ht; nlinarith only [ht, sq_nonneg (1 - ‖ψ₂ x‖)]
        have hstep : Real.exp (2 * β * buPhi ω α x) *
            (‖q₂ x - q₁ x‖ ^ 2 * (Real.exp (-(1 * β) * ⟪ω, x⟫) ^ 2 * ‖(1 : ℂ) + ψ₂ x‖ ^ 2)) =
            (Real.exp (2 * β * buPhi ω α x) * Real.exp (-(1 * β) * ⟪ω, x⟫) ^ 2) *
              ‖q₂ x - q₁ x‖ ^ 2 * ‖(1 : ℂ) + ψ₂ x‖ ^ 2 := by ring
        rw [hstep]
        have hmul1 : (Real.exp (2 * β * buPhi ω α x) * Real.exp (-(1 * β) * ⟪ω, x⟫) ^ 2) *
            ‖q₂ x - q₁ x‖ ^ 2 ≤ Real.exp ((3 / 4) * L ^ 2) * (4 * M ^ 2) :=
          mul_le_mul hcancel hq2 (sq_nonneg _) (Real.exp_pos _).le
        have hmul2 := mul_le_mul hmul1 h1ψ (sq_nonneg _) (by positivity)
        linarith only [hmul2]
      have hi_c2 : IntegrableOn (fun _x : R3 => (2 : ℝ)) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_R_of_continuous L continuous_const
      have hi_p2 : IntegrableOn (fun x : R3 => 2 * ‖ψ₂ x‖ ^ 2) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_R_of_continuous L (continuous_const.mul (hψ₂_c.norm.pow 2))
      have hi_rhs : IntegrableOn (fun x : R3 => (16 * M ^ 2 * Real.exp ((3 / 4) * L ^ 2)) *
          (2 + 2 * ‖ψ₂ x‖ ^ 2)) (boxSetND e3 L) volume :=
        (hi_c2.add hi_p2).const_mul _
      have hm1 := setIntegral_mono_on hint_1 hi_rhs (measurableSet_boxSetND e3 L) hpt1
      conv_rhs at hm1 =>
        rw [integral_const_mul, integral_add hi_c2 hi_p2, setIntegral_const, smul_eq_mul,
          Measure.real_def, volume_boxSetND_e3_toReal hL, integral_const_mul]
      have hrem2_le : ∫ x in boxSetND e3 L, ‖ψ₂ x‖ ^ 2 ≤ 64 * L ^ 3 := by
        have h1 : (4 * L) ^ 3 * ρ ^ 2 ≤ 64 * L ^ 3 := by
          have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith only [hρ_nn, hρ_le1]
          nlinarith only [hρ2, pow_pos hL 3]
        exact hrem₂.trans h1
      have hsum_le : L ^ 3 * 2 + 2 * ∫ x in boxSetND e3 L, ‖ψ₂ x‖ ^ 2 ≤ 130 * L ^ 3 := by
        linarith only [hrem2_le]
      exact hm1.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring))
    have hI2 : ∫ x in boxSetND e3 L, (16 * M ^ 2 * E_max) * ‖u₂_val x - v₂ x‖ ^ 2 ≤ 1 := by
      rw [integral_const_mul]
      calc (16 * M ^ 2 * E_max) * ∫ x in boxSetND e3 L, ‖u₂_val x - v₂ x‖ ^ 2
          ≤ (16 * M ^ 2 * E_max) * (K_ap * (1 / (16 * M ^ 2 * E_max * K_ap))) :=
            mul_le_mul_of_nonneg_left
              (hu2_approx.trans (mul_le_mul_of_nonneg_left hε2_1 hKap_pos.le)) (by positivity)
        _ = 1 := by field_simp [hM_pos.ne', hEmax_pos.ne', hKap_pos.ne']
    have hI3 : ∫ x in boxSetND e3 L, (4 * E_max) * ‖-laplacian wN x - F_val x‖ ^ 2 ≤ 1 := by
      rw [integral_const_mul]
      calc (4 * E_max) * ∫ x in boxSetND e3 L, ‖-laplacian wN x - F_val x‖ ^ 2
          ≤ (4 * E_max) * (1 / (4 * E_max)) :=
            mul_le_mul_of_nonneg_left (hb_le.trans hηb_1) (by positivity)
        _ = 1 := by field_simp [hEmax_pos.ne']
    have hI4 : ∫ x in boxSetND e3 L, (4 * M ^ 2 * E_max) * ‖wN x - w_val x‖ ^ 2 ≤ 1 := by
      rw [integral_const_mul]
      calc (4 * M ^ 2 * E_max) * ∫ x in boxSetND e3 L, ‖wN x - w_val x‖ ^ 2
          ≤ (4 * M ^ 2 * E_max) * (1 / (4 * M ^ 2 * E_max)) :=
            mul_le_mul_of_nonneg_left (ha_le.trans hηa_1) (by positivity)
        _ = 1 := by field_simp [hM_pos.ne', hEmax_pos.ne']
    linarith only [hmono, hI1, hI2, hI3, hI4]
  have hfront_carl : 3 * β * ∑ j : Fin 3, ω j *
        ∫ y in boxCube 2 L, Real.exp (2 * β * buPhi ω α (boxPoint e3 j (L / 2) y)) *
          ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ ^ 2 ≤ 1 := by
    have hface : ∀ j : Fin 3, ω j * ∫ y in boxCube 2 L,
          Real.exp (2 * β * buPhi ω α (boxPoint e3 j (L / 2) y)) *
            ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ ^ 2 ≤
        E_max * ∫ y in boxCube 2 L, ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ ^ 2 := fun j => by
      have hbp := continuous_boxPoint e3 j (L / 2)
      have hE2_c : Continuous (fun x => Real.exp (2 * β * buPhi ω α x)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_buPhi ω α))
      have hdc : Continuous (fun y => ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ ^ 2) :=
        ((continuous_dirDeriv e3 j hwN_cd).comp hbp).norm.pow 2
      have hsub2 : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
        fun y hy i _ => ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
      have hi_c : ∀ {g : (Fin 2 → ℝ) → ℝ}, Continuous g →
          IntegrableOn g (boxCube 2 L) volume := fun hg =>
        (hg.continuousOn.integrableOn_compact
          (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub2
      have hi_l : IntegrableOn (fun y => Real.exp (2 * β * buPhi ω α (boxPoint e3 j (L / 2) y)) *
          ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ ^ 2) (boxCube 2 L) volume :=
        hi_c ((hE2_c.comp hbp).mul hdc)
      have hi_r : IntegrableOn (fun y => E_max *
          ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ ^ 2) (boxCube 2 L) volume :=
        hi_c (continuous_const.mul hdc)
      have hmono := setIntegral_mono_on hi_l hi_r (measurableSet_boxCube 2 L) fun y hy => by
        refine mul_le_mul_of_nonneg_right (hE2_le _ fun k => ?_) (sq_nonneg _)
        have hin : boxPoint e3 j (L / 2) y k = ⟪e3 k, boxPoint e3 j (L / 2) y⟫ :=
          (inner_e3_right _ _).symm
        rw [hin]
        refine Fin.succAboveCases j ?_ ?_ k
        · rw [boxPoint_inner_same, abs_of_pos (half_pos hL)]
        · intro r; rw [boxPoint_inner_succAbove]
          have hr := hy r (Set.mem_univ r)
          exact abs_le.mpr ⟨by linarith only [hr.1], hr.2⟩
      rw [integral_const_mul] at hmono
      have hnn_i : 0 ≤ ∫ y in boxCube 2 L,
          Real.exp (2 * β * buPhi ω α (boxPoint e3 j (L / 2) y)) *
            ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ ^ 2 :=
        setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ =>
          mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right (hω_le1 j) hnn_i).trans (by rw [one_mul]; exact hmono)
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hface j
    rw [← Finset.mul_sum] at hsum
    calc 3 * β * ∑ j : Fin 3, ω j *
          ∫ y in boxCube 2 L, Real.exp (2 * β * buPhi ω α (boxPoint e3 j (L / 2) y)) *
            ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ ^ 2
        ≤ 3 * β * (E_max * frontFaceBdryNormSq L wN) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 3 * β * (E_max * (1 / (3 * β * E_max))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf_le.trans hηf_1) hEmax_pos.le)
            (by positivity)
      _ = 1 := by field_simp [hβ_pos.ne', hEmax_pos.ne']
  have hbulk_nn : 0 ≤ (1 / 2) * β ^ 2 *
      ∫ x in boxSetND e3 L, Real.exp (2 * β * buPhi ω α x) * ‖wN x‖ ^ 2 :=
    mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hlo : (β / 20) * ∑ j : Fin 3, ∫ y in boxCube 2 L,
        Real.exp (2 * β * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
          ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ ^ 2 ≤
      β * ∑ j : Fin 3, ω j * ∫ y in boxCube 2 L,
        Real.exp (2 * β * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
          ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ ^ 2 := by
    rw [show β / 20 = β * (1 / 20 : ℝ) by ring, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hβ_pos.le
    exact mul_le_mul_of_nonneg_right (hω_lo j)
      (setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hle_C : (β / 20) * ∑ j : Fin 3, ∫ y in boxCube 2 L,
        Real.exp (2 * β * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
          ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ ^ 2 ≤ C_carl := by
    dsimp only [C_carl]; linarith only [hcarl, hbulk_ub, hfront_carl, hbulk_nn, hlo]
  have hdiv_β : ∑ j : Fin 3, ∫ y in boxCube 2 L,
        Real.exp (2 * β * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
          ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ ^ 2 ≤ 20 * C_carl / β := by
    rw [le_div_iff₀ hβ_pos]; linarith only [hle_C]
  exact hdiv_β.trans (div_le_div_of_nonneg_left (by positivity) hs_pos hβ_ge_s)

private lemma partial_data_flux_bound_3D
    {L M s β G₀ C_carl C_tr δ η_f ρ : ℝ}
    (hL : 0 < L) (hM_pos : 0 < M) (_hs_pos : 0 < s) (hβ_pos : 0 < β) (hδ : 0 < δ)
    (hCcarl_nn : 0 ≤ C_carl) (_hG₀_nn : 0 ≤ G₀)
    (hG_le : max (6 * L / Real.pi) (1 / β) ≤ G₀)
    (hρ_nn : 0 ≤ ρ) (hρ_le1 : ρ ≤ 1)
    (hCtr_eq : C_tr = 6 * L ^ 2 + 768 * L ^ 2 + 1024 * L ^ 4 * G₀ ^ 2 * M ^ 2)
    {ω ζ : R3} (hζ_ne : ζ ≠ 0) (hω : ‖ω‖ = 1) (hω_orth : ⟪ω, ζ⟫ = 0)
    (hβ_eq : β = cgoBetaND (‖ζ‖ • b3 0) s)
    {wN v₁ ψ₁ : R3 → ℂ}
    (hwN_cd : ContDiff ℝ 2 wN) (hwN_bdry : VanishesOnBoxBdry3D L wN)
    (hv₁ : ContDiff ℝ 2 v₁) (hψ₁ : ContDiff ℝ 2 ψ₁)
    (hv₁_eq : ∀ x, v₁ x = rotPlaneWave3D hζ_ne hω hω_orth s (-1) x * (1 + ψ₁ x))
    (hrem₁ : ∫ x in boxSetND e3 L, ‖ψ₁ x‖ ^ 2 ≤ (4 * L) ^ 3 * ρ ^ 2)
    (hgrad₁ : ∫ x in boxSetND e3 L, ∑ j : Fin 3, ‖dirDeriv e3 j ψ₁ x‖ ^ 2 ≤
      (4 * L) ^ 3 * (max (6 * L / Real.pi) (1 / β)) ^ 2 * (M * (1 + ρ)) ^ 2)
    (hf_le : frontFaceBdryNormSq L wN ≤ η_f)
    (hηf_2 : η_f ≤ (δ / 6) ^ 2 / ((∑ j : Fin 3, ∫ y in boxCube 2 L,
      ‖v₁ (boxPoint e3 j (L / 2) y)‖ ^ 2) + 1))
    (hback_carl : ∑ j : Fin 3, ∫ y in boxCube 2 L,
        Real.exp (2 * β * buPhi ω (1 / β) (boxPoint e3 j (-L / 2) y)) *
          ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ ^ 2 ≤ 20 * C_carl / s) :
    ‖boxBoundaryFluxND e3 L wN v₁‖ ≤
      δ / 6 + Real.sqrt (20 * C_carl * C_tr) / Real.sqrt s := by
  set α : ℝ := 1 / β
  set C_v1_front : ℝ := ∑ j : Fin 3, ∫ y in boxCube 2 L, ‖v₁ (boxPoint e3 j (L / 2) y)‖ ^ 2
  have hCv1f_nn : 0 ≤ C_v1_front := Finset.sum_nonneg fun _ _ =>
    setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ => sq_nonneg _
  have hφ_ge : ∀ x : R3, β * ⟪ω, x⟫ ≤ β * buPhi ω α x := fun x => by
    have h : β * buPhi ω α x = β * ⟪ω, x⟫ + ⟪ω, x⟫ ^ 2 / 2 := by
      unfold buPhi; dsimp only [α]; field_simp [hβ_pos.ne']
    linarith only [h, sq_nonneg ⟪ω, x⟫]
  have hsub2 : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
    fun y hy i _ => ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
  have hi_c : ∀ {g : (Fin 2 → ℝ) → ℝ}, Continuous g → IntegrableOn g (boxCube 2 L) volume :=
    fun hg => (hg.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub2
  have hflux_tri : ‖boxBoundaryFluxND e3 L wN v₁‖ ≤
      (∑ j : Fin 3, ∫ y in boxCube 2 L,
        ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ * ‖v₁ (boxPoint e3 j (L / 2) y)‖) +
      (∑ j : Fin 3, ∫ y in boxCube 2 L,
        ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ * ‖v₁ (boxPoint e3 j (-L / 2) y)‖) := by
    unfold boxBoundaryFluxND
    calc ‖∑ j : Fin 3, ∫ y in boxCube 2 L, boxFaceWronskian e3 L wN v₁ j y‖
        ≤ ∑ j : Fin 3, ‖∫ y in boxCube 2 L, boxFaceWronskian e3 L wN v₁ j y‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, ((∫ y in boxCube 2 L,
              ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ * ‖v₁ (boxPoint e3 j (L / 2) y)‖) +
            (∫ y in boxCube 2 L,
              ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ *
                ‖v₁ (boxPoint e3 j (-L / 2) y)‖)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hbpP := continuous_boxPoint e3 j (L / 2)
          have hbpM := continuous_boxPoint e3 j (-L / 2)
          have hiP : IntegrableOn (fun y => ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ *
              ‖v₁ (boxPoint e3 j (L / 2) y)‖) (boxCube 2 L) volume :=
            hi_c (((continuous_dirDeriv e3 j hwN_cd).comp hbpP).norm.mul
              ((hv₁.continuous.comp hbpP).norm))
          have hiM : IntegrableOn (fun y => ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ *
              ‖v₁ (boxPoint e3 j (-L / 2) y)‖) (boxCube 2 L) volume :=
            hi_c (((continuous_dirDeriv e3 j hwN_cd).comp hbpM).norm.mul
              ((hv₁.continuous.comp hbpM).norm))
          have hiPM : IntegrableOn (fun y =>
              ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ * ‖v₁ (boxPoint e3 j (L / 2) y)‖ +
              ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ * ‖v₁ (boxPoint e3 j (-L / 2) y)‖)
              (boxCube 2 L) volume := hiP.add hiM
          have hwr_c : Continuous (fun y => boxFaceWronskian e3 L wN v₁ j y) := by
            unfold boxFaceWronskian
            exact ((((hwN_cd.continuous.comp hbpP).mul
              ((continuous_dirDeriv e3 j hv₁).comp hbpP)).sub
              (((continuous_dirDeriv e3 j hwN_cd).comp hbpP).mul
                (hv₁.continuous.comp hbpP))).sub
              ((((hwN_cd.continuous.comp hbpM).mul
                ((continuous_dirDeriv e3 j hv₁).comp hbpM)).sub
              (((continuous_dirDeriv e3 j hwN_cd).comp hbpM).mul
                (hv₁.continuous.comp hbpM)))))
          rw [← integral_add hiP hiM]
          refine (norm_integral_le_integral_norm _).trans ?_
          refine setIntegral_mono_on (hi_c hwr_c.norm) hiPM (measurableSet_boxCube 2 L)
            fun y hy => ?_
          obtain ⟨huP, huM⟩ :=
            hwN_bdry j y fun i => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
          unfold boxFaceWronskian
          rw [huP, huM, zero_mul, zero_mul, zero_sub, zero_sub, sub_neg_eq_add]
          exact (norm_add_le _ _).trans_eq (by rw [norm_neg, norm_mul, norm_mul])
      _ = _ := Finset.sum_add_distrib
  have hfront_flux : (∑ j : Fin 3, ∫ y in boxCube 2 L,
        ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ * ‖v₁ (boxPoint e3 j (L / 2) y)‖) ≤
      δ / 6 := by
    have hj : ∀ j : Fin 3, ∫ y in boxCube 2 L,
          ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ * ‖v₁ (boxPoint e3 j (L / 2) y)‖ ≤
        Real.sqrt (∫ y in boxCube 2 L, ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ ^ 2) *
          Real.sqrt (∫ y in boxCube 2 L, ‖v₁ (boxPoint e3 j (L / 2) y)‖ ^ 2) := fun j =>
      integral_mul_le_l2_face hL
        (((continuous_dirDeriv e3 j hwN_cd).comp (continuous_boxPoint e3 j (L / 2))).norm)
        ((hv₁.continuous.comp (continuous_boxPoint e3 j (L / 2))).norm)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hsum := (Finset.sum_le_sum fun j _ => hj j).trans (sum_sqrt_mul_sqrt_3 _ _
      (fun _ => setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ => sq_nonneg _)
      (fun _ => setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ => sq_nonneg _))
    change (∑ j : Fin 3, ∫ y in boxCube 2 L,
        ‖dirDeriv e3 j wN (boxPoint e3 j (L / 2) y)‖ * ‖v₁ (boxPoint e3 j (L / 2) y)‖) ≤
      Real.sqrt (frontFaceBdryNormSq L wN) * Real.sqrt C_v1_front at hsum
    have hff_nn : 0 ≤ frontFaceBdryNormSq L wN := Finset.sum_nonneg fun _ _ =>
      setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ => sq_nonneg _
    refine hsum.trans ?_
    rw [← Real.sqrt_mul hff_nn]
    have hprod : frontFaceBdryNormSq L wN * C_v1_front ≤ (δ / 6) ^ 2 := by
      calc frontFaceBdryNormSq L wN * C_v1_front
          ≤ ((δ / 6) ^ 2 / (C_v1_front + 1)) * (C_v1_front + 1) :=
            mul_le_mul (hf_le.trans hηf_2) (by linarith only) hCv1f_nn (by positivity)
        _ = (δ / 6) ^ 2 := div_mul_cancel₀ _ (by positivity)
    exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
  have hback_flux : (∑ j : Fin 3, ∫ y in boxCube 2 L,
        ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ * ‖v₁ (boxPoint e3 j (-L / 2) y)‖) ≤
      Real.sqrt (20 * C_carl * C_tr) / Real.sqrt s := by
    have htr_sum : ∑ j : Fin 3, ∫ y in boxCube 2 L,
          ‖(1 : ℂ) + ψ₁ (boxPoint e3 j (-L / 2) y)‖ ^ 2 ≤ C_tr := by
      have hj_tr : ∀ j : Fin 3, ∫ y in boxCube 2 L,
            ‖(1 : ℂ) + ψ₁ (boxPoint e3 j (-L / 2) y)‖ ^ 2 ≤
          2 * L ^ 2 + (4 / L) * (∫ x in boxSetND e3 L, ‖ψ₁ x‖ ^ 2) +
            4 * L * (∫ x in boxSetND e3 L, ‖dirDeriv e3 j ψ₁ x‖ ^ 2) := fun j => by
        have hbp := continuous_boxPoint e3 j (-L / 2)
        have hpt : ∀ y ∈ boxCube 2 L,
            ‖(1 : ℂ) + ψ₁ (boxPoint e3 j (-L / 2) y)‖ ^ 2 ≤
              2 + 2 * ‖ψ₁ (boxPoint e3 j (-L / 2) y)‖ ^ 2 := fun y _ => by
          have ht := pow_le_pow_left₀ (norm_nonneg _)
            (norm_add_le (1 : ℂ) (ψ₁ (boxPoint e3 j (-L / 2) y))) 2
          rw [norm_one] at ht
          nlinarith only [ht, sq_nonneg (1 - ‖ψ₁ (boxPoint e3 j (-L / 2) y)‖)]
        have hi_lhs : IntegrableOn (fun y => ‖(1 : ℂ) + ψ₁ (boxPoint e3 j (-L / 2) y)‖ ^ 2)
            (boxCube 2 L) volume :=
          hi_c (((continuous_const.add hψ₁.continuous).comp hbp).norm.pow 2)
        have hi_2 : IntegrableOn (fun _y : Fin 2 → ℝ => (2 : ℝ)) (boxCube 2 L) volume :=
          hi_c continuous_const
        have hi_p : IntegrableOn (fun y => 2 * ‖ψ₁ (boxPoint e3 j (-L / 2) y)‖ ^ 2)
            (boxCube 2 L) volume :=
          hi_c (continuous_const.mul ((hψ₁.continuous.comp hbp).norm.pow 2))
        have hi_rhs : IntegrableOn (fun y => 2 + 2 * ‖ψ₁ (boxPoint e3 j (-L / 2) y)‖ ^ 2)
            (boxCube 2 L) volume := hi_2.add hi_p
        have hm := setIntegral_mono_on hi_lhs hi_rhs (measurableSet_boxCube 2 L) hpt
        rw [integral_add hi_2 hi_p, setIntegral_const, smul_eq_mul, Measure.real_def,
          volume_boxCube2_toReal hL, integral_const_mul] at hm
        have hft := face_trace_L2_le_3D hL j (hψ₁.of_le (by norm_num))
        have h2L : 2 * (2 / L * ∫ x in boxSetND e3 L, ‖ψ₁ x‖ ^ 2) =
            (4 / L) * ∫ x in boxSetND e3 L, ‖ψ₁ x‖ ^ 2 := by ring
        linarith only [hm, hft, h2L]
      have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj_tr j
      have hrhs_eq : ∑ j : Fin 3, (2 * L ^ 2 + (4 / L) * (∫ x in boxSetND e3 L, ‖ψ₁ x‖ ^ 2) +
            4 * L * (∫ x in boxSetND e3 L, ‖dirDeriv e3 j ψ₁ x‖ ^ 2)) =
          6 * L ^ 2 + (12 / L) * (∫ x in boxSetND e3 L, ‖ψ₁ x‖ ^ 2) +
            4 * L * (∫ x in boxSetND e3 L, ∑ j : Fin 3, ‖dirDeriv e3 j ψ₁ x‖ ^ 2) := by
        have hhi : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
            IntegrableOn (fun x => ‖dirDeriv e3 j ψ₁ x‖ ^ 2) (boxSetND e3 L) volume := fun j _ =>
          integrableOn_boxSetND_R_of_continuous L ((continuous_dirDeriv e3 j hψ₁).norm.pow 2)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
          ← Finset.mul_sum, ← integral_finsetSum _ hhi]
        push_cast; ring
      rw [hrhs_eq] at hsum
      have hrem1_64 : ∫ x in boxSetND e3 L, ‖ψ₁ x‖ ^ 2 ≤ 64 * L ^ 3 := by
        have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith only [hρ_nn, hρ_le1]
        exact hrem₁.trans (by nlinarith only [hρ2, pow_pos hL 3])
      have hgrad1_ub : ∫ x in boxSetND e3 L, ∑ j : Fin 3, ‖dirDeriv e3 j ψ₁ x‖ ^ 2 ≤
          64 * L ^ 3 * G₀ ^ 2 * (2 * M) ^ 2 := by
        refine hgrad₁.trans ?_
        have h1 : (max (6 * L / Real.pi) (1 / β)) ^ 2 ≤ G₀ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hG_le 2
        have h2 : (M * (1 + ρ)) ^ 2 ≤ (2 * M) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by nlinarith only [hρ_le1, hM_pos]) 2
        have h3 : (4 * L) ^ 3 = 64 * L ^ 3 := by ring
        rw [h3]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (sq_nonneg _)
          (by positivity)
      have ht1 : (12 / L) * (∫ x in boxSetND e3 L, ‖ψ₁ x‖ ^ 2) ≤ 768 * L ^ 2 := by
        calc (12 / L) * (∫ x in boxSetND e3 L, ‖ψ₁ x‖ ^ 2)
            ≤ (12 / L) * (64 * L ^ 3) := mul_le_mul_of_nonneg_left hrem1_64 (by positivity)
          _ = 768 * L ^ 2 := by field_simp [hL.ne']; ring
      have ht2 : 4 * L * (∫ x in boxSetND e3 L, ∑ j : Fin 3, ‖dirDeriv e3 j ψ₁ x‖ ^ 2) ≤
          1024 * L ^ 4 * G₀ ^ 2 * M ^ 2 := by
        calc 4 * L * (∫ x in boxSetND e3 L, ∑ j : Fin 3, ‖dirDeriv e3 j ψ₁ x‖ ^ 2)
            ≤ 4 * L * (64 * L ^ 3 * G₀ ^ 2 * (2 * M) ^ 2) :=
              mul_le_mul_of_nonneg_left hgrad1_ub (by positivity)
          _ = 1024 * L ^ 4 * G₀ ^ 2 * M ^ 2 := by ring
      rw [hCtr_eq]; linarith only [hsum, ht1, ht2]
    have hj_back : ∀ j : Fin 3, ∫ y in boxCube 2 L,
          ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ * ‖v₁ (boxPoint e3 j (-L / 2) y)‖ ≤
        Real.sqrt (∫ y in boxCube 2 L,
            Real.exp (2 * β * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
              ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ ^ 2) *
          Real.sqrt (∫ y in boxCube 2 L, ‖(1 : ℂ) + ψ₁ (boxPoint e3 j (-L / 2) y)‖ ^ 2) :=
      fun j => by
        have hbp := continuous_boxPoint e3 j (-L / 2)
        have hE_c : Continuous (fun y => Real.exp (β * buPhi ω α (boxPoint e3 j (-L / 2) y))) :=
          Real.continuous_exp.comp (continuous_const.mul ((continuous_buPhi ω α).comp hbp))
        have hd_c : Continuous (fun y => ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖) :=
          ((continuous_dirDeriv e3 j hwN_cd).comp hbp).norm
        have h1ψ_c : Continuous (fun y => ‖(1 : ℂ) + ψ₁ (boxPoint e3 j (-L / 2) y)‖) :=
          ((continuous_const.add hψ₁.continuous).comp hbp).norm
        have hpt_le : ∀ y ∈ boxCube 2 L,
            ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ * ‖v₁ (boxPoint e3 j (-L / 2) y)‖ ≤
              (Real.exp (β * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
                ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖) *
                ‖(1 : ℂ) + ψ₁ (boxPoint e3 j (-L / 2) y)‖ := fun y _ => by
          rw [hv₁_eq, norm_mul, norm_rotPlaneWave3D, ← hβ_eq]
          have hexp_le : Real.exp (-(-1 * β) * ⟪ω, boxPoint e3 j (-L / 2) y⟫) ≤
              Real.exp (β * buPhi ω α (boxPoint e3 j (-L / 2) y)) := by
            rw [show -(-1 * β) * ⟪ω, boxPoint e3 j (-L / 2) y⟫ =
              β * ⟪ω, boxPoint e3 j (-L / 2) y⟫ by ring]
            exact Real.exp_le_exp.mpr (hφ_ge _)
          calc ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ *
                (Real.exp (-(-1 * β) * ⟪ω, boxPoint e3 j (-L / 2) y⟫) *
                  ‖(1 : ℂ) + ψ₁ (boxPoint e3 j (-L / 2) y)‖)
              = Real.exp (-(-1 * β) * ⟪ω, boxPoint e3 j (-L / 2) y⟫) *
                  ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ *
                  ‖(1 : ℂ) + ψ₁ (boxPoint e3 j (-L / 2) y)‖ := by ring
            _ ≤ (Real.exp (β * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
                  ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖) *
                  ‖(1 : ℂ) + ψ₁ (boxPoint e3 j (-L / 2) y)‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)) (norm_nonneg _)
        have hi_l : IntegrableOn (fun y => ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ *
            ‖v₁ (boxPoint e3 j (-L / 2) y)‖) (boxCube 2 L) volume :=
          hi_c (hd_c.mul ((hv₁.continuous.comp hbp).norm))
        have hi_r : IntegrableOn (fun y =>
            (Real.exp (β * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
              ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖) *
              ‖(1 : ℂ) + ψ₁ (boxPoint e3 j (-L / 2) y)‖) (boxCube 2 L) volume :=
          hi_c ((hE_c.mul hd_c).mul h1ψ_c)
        have hm := setIntegral_mono_on hi_l hi_r (measurableSet_boxCube 2 L) hpt_le
        refine hm.trans ((integral_mul_le_l2_face hL (hE_c.mul hd_c) h1ψ_c
          (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
          (fun _ => norm_nonneg _)).trans_eq ?_)
        congr 2
        refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
        simp only [Pi.mul_apply, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hsum := (Finset.sum_le_sum fun j _ => hj_back j).trans (sum_sqrt_mul_sqrt_3 _ _
      (fun _ => setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (fun _ => setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ => sq_nonneg _))
    have hCtr_nn : 0 ≤ C_tr := by rw [hCtr_eq]; positivity
    calc (∑ j : Fin 3, ∫ y in boxCube 2 L,
          ‖dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y)‖ * ‖v₁ (boxPoint e3 j (-L / 2) y)‖)
        ≤ Real.sqrt (20 * C_carl / s) * Real.sqrt C_tr :=
          hsum.trans (mul_le_mul (Real.sqrt_le_sqrt hback_carl) (Real.sqrt_le_sqrt htr_sum)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = Real.sqrt (20 * C_carl * C_tr) / Real.sqrt s := by
          rw [Real.sqrt_div (by positivity), div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity)]
  linarith only [hflux_tri, hfront_flux, hback_flux]

/-- **Non-Vacuous Half-Boundary Illuminated-Cone Fourier Vanishing (`3D`, `H¹(Q_L)`):**
Assuming ONLY `HasEqualWeakH1FrontFaceDtN` (equal weak `H¹` conormal pairings on the 3 front
faces `Γ_+`, with ZERO measurements on the 3 back faces `Γ_-`, ZERO `C²` Dirichlet solver
assumption, and ZERO `C²` CGO family assumption), for every `R_c > 0` and every frequency `ζ` in
the illuminated cone ball `B((R_c, -R_c, 0), R_c / 2)`:
`boxFourier3D L (liouvillePotentialReal γ₂ - liouvillePotentialReal γ₁) ζ = 0`! -/
theorem nonvacuous_partial_data_fourier_cone_zero_3D
    {X : Set R3} (hX : MeasurableSet X) {R L c_min C_max : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hdtn : HasEqualWeakH1FrontFaceDtN (by linarith : 0 < L) hc_min
      hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂)
    {R_c : ℝ} (hRc : 0 < R_c) {ζ : R3}
    (hζ : ζ ∈ Metric.closedBall (mkR3 R_c (-R_c) 0) (R_c / 2)) :
    boxFourier3D L (fun x => liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) ζ = 0 := by
  have hL : 0 < L := by linarith
  have hγ₁pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    have hd : ‖ζ - mkR3 R_c (-R_c) 0‖ ≤ R_c / 2 := by simpa [dist_eq_norm] using hζ
    rw [h0, zero_sub, norm_neg] at hd
    have hsq : ‖mkR3 R_c (-R_c) 0‖ ^ 2 = 2 * R_c ^ 2 := by
      rw [norm_sq_R3_eq_sum, Fin.sum_univ_three]
      simp only [mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]; ring
    have hd2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    nlinarith [sq_pos_of_pos hRc]
  obtain ⟨ω, hω, hω_lo, hω_orth⟩ := exists_posOctant_orth_of_mem_ball hRc hζ
  have hω_nn : ∀ j : Fin 3, 0 ≤ ω j := fun j => le_trans (by norm_num) (hω_lo j)
  have hω_le1 : ∀ j : Fin 3, ω j ≤ 1 := fun j => by
    have hsq : (ω j) ^ 2 ≤ 1 := by
      have h := norm_sq_R3_eq_sum ω; rw [hω, one_pow] at h
      exact (Finset.single_le_sum (fun k _ => sq_nonneg (ω k)) (Finset.mem_univ j)).trans h.symm.le
    nlinarith [hω_nn j]
  -- Continuity and global uniform bound M ≥ 1 on q₁, q₂
  have hcont_q : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialReal γ) := fun {γ} hγ hγp => by
    have hsc := contDiff_realCondSqrt hγ hγp
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt γ))]
      exact continuous_finsetSum_pd _ fun j _ => continuous_dirDeriv2 b3 j hsc
    exact hl.div hsc.continuous (realCondSqrt_ne_zero hγp)
  have hq₁_c : Continuous (liouvillePotentialReal γ₁) := hcont_q hγ₁ hγ₁pos
  have hq₂_c : Continuous (liouvillePotentialReal γ₂) := hcont_q hγ₂ hγ₂pos
  obtain ⟨B₁, hB₁⟩ :=
    (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn hq₁_c.continuousOn
  obtain ⟨B₂, hB₂⟩ :=
    (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn hq₂_c.continuousOn
  set M : ℝ := max 1 (max B₁ B₂)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hq₁_le : ∀ x, ‖liouvillePotentialReal γ₁ x‖ ≤ M := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · exact (hB₁ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [liouvillePotentialReal_eq_zero_of_notMem_tsupport fun h => hx (hXsub (hsupp₁ h)),
        norm_zero]; exact hM_pos.le
  have hq₂_le : ∀ x, ‖liouvillePotentialReal γ₂ x‖ ≤ M := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · exact (hB₂ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [liouvillePotentialReal_eq_zero_of_notMem_tsupport fun h => hx (hXsub (hsupp₂ h)),
        norm_zero]; exact hM_pos.le
  have hqd_le : ∀ x, ‖liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x‖ ≤ 2 * M :=
    fun x => (norm_sub_le _ _).trans (by linarith [hq₁_le x, hq₂_le x])
  -- s-independent constants for the 1 / √s Carleman–CGO decay bound
  set G₀ : ℝ := max (6 * L / Real.pi) 1
  have hG₀_pos : 0 < G₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C_carl : ℝ := 2 * (2080 * M ^ 2 * L ^ 3 * Real.exp ((3 / 4) * L ^ 2) + 3) + 1
  have hCcarl_pos : 0 < C_carl := by positivity
  set C_tr : ℝ := 6 * L ^ 2 + 768 * L ^ 2 + 1024 * L ^ 4 * G₀ ^ 2 * M ^ 2
  have hCtr_pos : 0 < C_tr := by positivity
  set A_main : ℝ := Real.sqrt (20 * C_carl * C_tr) + 640 * M ^ 2 * L ^ 4 / Real.pi
  have hA_nn : 0 ≤ A_main := by positivity
  set S₀ : ℝ := max 1 (max (4 * L * M / Real.pi) (max (L * Real.sqrt 3) (2 * M)))
  -- Key estimate: for every s ≥ S₀ and δ > 0, ‖boxFourier3D L (q₂ - q₁) ζ‖ ≤ A_main / √s + δ!
  have hmain_s_δ : ∀ s : ℝ, S₀ ≤ s → ∀ δ : ℝ, 0 < δ →
      ‖boxFourier3D L (fun x => liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) ζ‖ ≤
        A_main / Real.sqrt s + δ := by
    intro s hs_ge δ hδ
    have hs1 : 1 ≤ s := (le_max_left _ _).trans hs_ge
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hs_4LM : 4 * L * M / Real.pi ≤ s :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs_ge
    have hs_big : 2 * L * M / Real.pi < s := by
      have hpos : 0 < 2 * L * M / Real.pi := by positivity
      have h2 : 4 * L * M / Real.pi = 2 * (2 * L * M / Real.pi) := by ring
      linarith
    have hs_phi : L * Real.sqrt 3 ≤ s :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs_ge
    have hs_2M : 2 * M ≤ s :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hs_ge
    set β : ℝ := cgoBetaND (‖ζ‖ • b3 0) s
    have hβ_ge_s : s ≤ β := by
      unfold β cgoBetaND
      conv_lhs => rw [← Real.sqrt_sq hs_pos.le]
      exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg ‖‖ζ‖ • b3 0‖])
    have hβ_pos : 0 < β := lt_of_lt_of_le hs_pos hβ_ge_s
    have hβ1 : 1 ≤ β := hs1.trans hβ_ge_s
    have hβ_phi : 1 * L * Real.sqrt 3 ≤ β := by linarith only [hs_phi, hβ_ge_s]
    have hβ_q : 4 * M ^ 2 ≤ 1 * β ^ 2 := by
      nlinarith only [hs_2M, hβ_ge_s, hM_pos]
    set ρ : ℝ := 2 * L * M / (Real.pi * s - 2 * L * M)
    have h4LM_le : 4 * L * M ≤ Real.pi * s := by
      have h1 : 4 * L * M ≤ s * Real.pi := (div_le_iff₀ Real.pi_pos).mp hs_4LM
      linarith only [h1]
    have hden_ge : (Real.pi / 2) * s ≤ Real.pi * s - 2 * L * M := by linarith only [h4LM_le]
    have hden_pos : 0 < Real.pi * s - 2 * L * M := by
      have h1 : 0 < (Real.pi / 2) * s := by positivity
      linarith only [h1, hden_ge]
    have hρ_nn : 0 ≤ ρ := by positivity
    have hρ_le_s : ρ ≤ 4 * L * M / (Real.pi * s) := by
      dsimp only [ρ]
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have h1 : 2 * L * M * (Real.pi * s) = 4 * L * M * ((Real.pi / 2) * s) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have hρ_le1 : ρ ≤ 1 := by
      refine hρ_le_s.trans ?_
      rw [div_le_one (by positivity)]
      exact h4LM_le
    have hG_le : max (6 * L / Real.pi) (1 / β) ≤ G₀ :=
      max_le_max le_rfl (div_le_one hβ_pos |>.mpr hβ1)
    set α : ℝ := 1 / β
    set E_max : ℝ := Real.exp ((3 / 4) * L ^ 2 + Real.sqrt 3 * L * β)
    have hEmax_pos : 0 < E_max := Real.exp_pos _
    have hmem_box_abs : ∀ x ∈ boxSetND e3 L, ∀ j : Fin 3, |x j| ≤ L / 2 := fun x hx j => by
      have hj := hx j; rw [inner_e3_right] at hj
      exact abs_le.mpr ⟨by linarith only [hj.1], hj.2⟩
    have hinner_bd : ∀ x : R3, (∀ j : Fin 3, |x j| ≤ L / 2) →
        |⟪ω, x⟫| ≤ (Real.sqrt 3 / 2) * L := fun x hx => by
      have hnx : ‖x‖ ≤ Real.sqrt 3 * (L / 2) := by
        have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * (L / 2)) ^ 2 := by
          rw [norm_sq_R3_eq_sum, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]
          have h0 : x 0 ^ 2 ≤ (L / 2) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx 0) 2
          have h1 : x 1 ^ 2 ≤ (L / 2) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx 1) 2
          have h2 : x 2 ^ 2 ≤ (L / 2) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx 2) 2
          linarith only [h0, h1, h2]
        exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq
      calc |⟪ω, x⟫| ≤ ‖ω‖ * ‖x‖ := abs_real_inner_le_norm ω x
        _ = ‖x‖ := by rw [hω, one_mul]
        _ ≤ (Real.sqrt 3 / 2) * L := by linarith only [hnx]
    have h2βφ_eq : ∀ x : R3, 2 * β * buPhi ω α x = 2 * β * ⟪ω, x⟫ + ⟪ω, x⟫ ^ 2 := fun x => by
      unfold buPhi; dsimp only [α]; field_simp [hβ_pos.ne']
    have hsq_le : ∀ x : R3, (∀ j : Fin 3, |x j| ≤ L / 2) → ⟪ω, x⟫ ^ 2 ≤ (3 / 4) * L ^ 2 :=
      fun x hx => by
        have h1 : ⟪ω, x⟫ ^ 2 ≤ ((Real.sqrt 3 / 2) * L) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hinner_bd x hx) 2
        have h2 : ((Real.sqrt 3 / 2) * L) ^ 2 = (3 / 4) * L ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
        linarith only [h1, h2]
    have hE2_le : ∀ x : R3, (∀ j : Fin 3, |x j| ≤ L / 2) →
        Real.exp (2 * β * buPhi ω α x) ≤ E_max := fun x hx => by
      rw [h2βφ_eq x]; refine Real.exp_le_exp.mpr ?_
      have hab := abs_le.mp (hinner_bd x hx)
      nlinarith only [hab.2, hsq_le x hx, hβ_pos]
    -- Step A: Choose ε₂ > 0 and build forward rotated CGO (v₂, u₂, ψ₂) + weak H¹ lifts
    set K_ap : ℝ := C_max * (L ^ 4 / (144 * c_min ^ 2))
    have hKap_pos : 0 < K_ap := by positivity
    set K_v1 : ℝ := 130 * L ^ 3 * Real.exp (Real.sqrt 3 * L * β)
    have hKv1_pos : 0 < K_v1 := by positivity
    set ε₂ : ℝ := min (1 / (16 * M ^ 2 * E_max * K_ap))
      ((δ / 6) ^ 2 / (4 * M ^ 2 * K_ap * K_v1))
    have hε₂_pos : 0 < ε₂ := lt_min (by positivity) (by positivity)
    obtain ⟨v₂, u₂, ψ₂, hv₂, hu₂, hψ₂, hvu₂, hv₂_eq, hres₂, hrem₂⟩ :=
      rotated_cgo_forward_exists_3D hX hR hXsub hRL hc_min hM_pos.le hγ₂ hγ₂pos hsupp₂ hbnd₂
        hq₂_le hζ_ne hω hω_orth hs_pos hs_big hε₂_pos
    obtain ⟨w_re, w_im, F_re, F_im, u₂_re, u₂_im, hw_re, hw_im, hweak_re, hweak_im,
      hu2_approx, hFw_ae⟩ :=
      cgo_forward_lift_approx_L2_3D hXsub hRL hL hc_min hM_pos.le hγ₁ hγ₂ hbnd₁ hbnd₂
        hsupp₁ hsupp₂ hq₁_le hq₂_le hdtn hv₂ hu₂ hvu₂ hres₂
    let u₂_val : R3 → ℂ := fun x =>
      (((u₂_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
        Complex.I * (((u₂_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)
    let w_val : R3 → ℂ := fun x =>
      (((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
        Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)
    let F_val : R3 → ℂ := fun x =>
      (((F_re : R3 → ℝ) x : ℝ) : ℂ) + Complex.I * (((F_im : R3 → ℝ) x : ℝ) : ℂ)
    have hu2_val_mem : MemLp u₂_val 2 (μBox3 L) :=
      memLp_ofReal_add_I_mul (memLp_h1_coord L u₂_re 0) (memLp_h1_coord L u₂_im 0)
    have hw_val_mem : MemLp w_val 2 (μBox3 L) :=
      memLp_ofReal_add_I_mul (memLp_h1_coord L w_re 0) (memLp_h1_coord L w_im 0)
    have hF_val_mem : MemLp F_val 2 (μBox3 L) :=
      memLp_ofReal_add_I_mul (Lp.memLp F_re) (Lp.memLp F_im)
    -- Step B: Spectral approximants wN from specApprox3DC_package
    obtain ⟨hwN_cd, hwN_bdry, hwN_val, hwN_lap, hwN_front⟩ :=
      specApprox3DC_package hL hw_re hw_im hweak_re hweak_im
    let wN := specApprox3DC L (sineCoeffR L F_re) (sineCoeffR L F_im)
    -- Step C: Choose ε₁ > 0 (after w_val is fixed!) and construct dual rotated CGO (v₁, ψ₁)
    set W_norm_sq : ℝ := ∫ x in boxSetND e3 L, ‖w_val x‖ ^ 2
    have hWnn : 0 ≤ W_norm_sq :=
      setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _
    set ε₁ : ℝ := (δ / 6) ^ 2 / (2 * W_norm_sq + 1)
    have hε₁_pos : 0 < ε₁ := by positivity
    obtain ⟨v₁, ψ₁, hv₁, hψ₁, hv₁_eq, hres₁, hrem₁, hgrad₁⟩ :=
      rotated_cgo_dual_exists_3D hX hR hXsub hRL hM_pos.le hγ₁ hγ₁pos hsupp₁ hq₁_le
        hζ_ne hω hω_orth hs_pos hs_big hε₁_pos
    -- Uniform L² bound on v₁ (needed for both ε₂ and N choices): ∫ ‖v₁‖² ≤ K_v1
    have hv1_L2_le : ∫ x in boxSetND e3 L, ‖v₁ x‖ ^ 2 ≤ K_v1 := by
      have hpt : ∀ x ∈ boxSetND e3 L,
          ‖v₁ x‖ ^ 2 ≤ Real.exp (Real.sqrt 3 * L * β) * (2 + 2 * ‖ψ₁ x‖ ^ 2) := fun x hx => by
        rw [hv₁_eq x, norm_mul, mul_pow, norm_rotPlaneWave3D]
        have h1 : Real.exp (-( -1 * β) * ⟪ω, x⟫) ^ 2 ≤ Real.exp (Real.sqrt 3 * L * β) := by
          rw [← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr ?_
          have hab := abs_le.mp (hinner_bd x (hmem_box_abs x hx))
          push_cast; nlinarith only [hab.2, hβ_pos]
        have h2 : ‖(1 : ℂ) + ψ₁ x‖ ^ 2 ≤ 2 + 2 * ‖ψ₁ x‖ ^ 2 := by
          have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (1 : ℂ) (ψ₁ x)) 2
          rw [norm_one] at ht; nlinarith only [ht, sq_nonneg (1 - ‖ψ₁ x‖)]
        exact mul_le_mul h1 h2 (sq_nonneg _) (Real.exp_pos _).le
      have hi_l : IntegrableOn (fun x : R3 => ‖v₁ x‖ ^ 2) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_R_of_continuous L (hv₁.continuous.norm.pow 2)
      have hi_c2 : IntegrableOn (fun _x : R3 => (2 : ℝ)) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_R_of_continuous L continuous_const
      have hi_p1 : IntegrableOn (fun x : R3 => 2 * ‖ψ₁ x‖ ^ 2) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_R_of_continuous L (continuous_const.mul (hψ₁.continuous.norm.pow 2))
      have hi_r : IntegrableOn (fun x : R3 => Real.exp (Real.sqrt 3 * L * β) * (2 + 2 * ‖ψ₁ x‖ ^ 2))
          (boxSetND e3 L) volume := (hi_c2.add hi_p1).const_mul _
      have hmono := setIntegral_mono_on hi_l hi_r (measurableSet_boxSetND e3 L) hpt
      rw [integral_const_mul, integral_add hi_c2 hi_p1, setIntegral_const, smul_eq_mul,
        Measure.real_def, volume_boxSetND_e3_toReal hL, integral_const_mul] at hmono
      have hrem1_le : ∫ x in boxSetND e3 L, ‖ψ₁ x‖ ^ 2 ≤ 64 * L ^ 3 := by
        have h1 : (4 * L) ^ 3 * ρ ^ 2 ≤ 64 * L ^ 3 := by
          have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith only [hρ_nn, hρ_le1]
          nlinarith only [hρ2, pow_pos hL 3]
        exact hrem₁.trans h1
      have hsum_le : L ^ 3 * 2 + 2 * ∫ x in boxSetND e3 L, ‖ψ₁ x‖ ^ 2 ≤ 130 * L ^ 3 := by
        linarith only [hrem1_le]
      exact hmono.trans ((mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le).trans_eq
        (by dsimp only [K_v1]; ring))
    -- Step D: Choose ONE large index N so all 3 spectral tails a_N, b_N, f_N are tiny!
    set C_v1_front : ℝ := ∑ j : Fin 3, ∫ y in boxCube 2 L,
      ‖v₁ (boxPoint e3 j (L / 2) y)‖ ^ 2
    have hCv1f_nn : 0 ≤ C_v1_front := Finset.sum_nonneg fun j _ =>
      setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ => sq_nonneg _
    set η_a : ℝ := min (1 / 2) (min (1 / (4 * M ^ 2 * E_max))
      ((δ / 12) ^ 2 / (M ^ 2 * K_v1)))
    set η_b : ℝ := min (1 / (4 * E_max)) ((δ / 12) ^ 2 / K_v1)
    set η_f : ℝ := min (1 / (3 * β * E_max)) ((δ / 6) ^ 2 / (C_v1_front + 1))
    have hηa_pos : 0 < η_a := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hηb_pos : 0 < η_b := lt_min (by positivity) (by positivity)
    have hηf_pos : 0 < η_f := lt_min (by positivity) (by positivity)
    obtain ⟨Na, hNa⟩ := Metric.tendsto_atTop.mp hwN_val η_a hηa_pos
    obtain ⟨Nb, hNb⟩ := Metric.tendsto_atTop.mp hwN_lap η_b hηb_pos
    obtain ⟨Nf, hNf⟩ := Metric.tendsto_atTop.mp hwN_front η_f hηf_pos
    let N : ℕ := max Na (max Nb Nf)
    have ha_le : ∫ x in boxSetND e3 L, ‖wN N x - w_val x‖ ^ 2 ≤ η_a := by
      have h := hNa N (le_max_left _ _)
      have hnn : 0 ≤ ∫ x in boxSetND e3 L, ‖wN N x - w_val x‖ ^ 2 :=
        setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _
      have heq : (∫ x in boxSetND e3 L,
            ‖wN N x - (((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) -
              Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)‖ ^ 2) =
          ∫ x in boxSetND e3 L, ‖wN N x - w_val x‖ ^ 2 :=
        setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => by
          dsimp only [w_val]; rw [sub_add_eq_sub_sub]
      rw [Real.dist_eq, sub_zero, heq, abs_of_nonneg hnn] at h; exact h.le
    have hb_le : ∫ x in boxSetND e3 L, ‖-laplacian (wN N) x - F_val x‖ ^ 2 ≤ η_b := by
      have h := hNb N ((le_max_left _ _).trans (le_max_right _ _))
      have hnn : 0 ≤ ∫ x in boxSetND e3 L, ‖-laplacian (wN N) x - F_val x‖ ^ 2 :=
        setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h; exact h.le
    have hf_le : frontFaceBdryNormSq L (wN N) ≤ η_f := by
      have h := hNf N ((le_max_right _ _).trans (le_max_right _ _))
      have hnn : 0 ≤ frontFaceBdryNormSq L (wN N) := Finset.sum_nonneg fun _ _ =>
        setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ => sq_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h; exact h.le
    -- Carleman back-face bound + Green's 2nd identity boundary flux bound via helper lemmas
    have hback_carl : ∑ j : Fin 3, ∫ y in boxCube 2 L,
          Real.exp (2 * β * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j (wN N) (boxPoint e3 j (-L / 2) y)‖ ^ 2 ≤ 20 * C_carl / s :=
      partial_data_carleman_back_bound_3D hL hM_pos hs_pos hβ_pos hβ_ge_s hEmax_pos hKap_pos
        hρ_nn hρ_le1 hω hω_lo hω_le1 hζ_ne hω_orth hβ_phi hβ_q rfl hq₁_c hq₂_c hq₁_le hqd_le
        hv₂.continuous hψ₂.continuous hv₂_eq hrem₂ (hwN_cd N) (hwN_bdry N) hu2_val_mem
        hF_val_mem hw_val_mem hFw_ae hu2_approx (min_le_left _ _) ha_le
        ((min_le_right _ _).trans (min_le_left _ _)) hb_le (min_le_left _ _) hf_le
        (min_le_left _ _) hE2_le hsq_le
    have hflux_bd : ‖boxBoundaryFluxND e3 L (wN N) v₁‖ ≤
        δ / 6 + Real.sqrt (20 * C_carl * C_tr) / Real.sqrt s :=
      partial_data_flux_bound_3D hL hM_pos hs_pos hβ_pos hδ (by positivity) (by positivity)
        hG_le hρ_nn hρ_le1 rfl hζ_ne hω hω_orth rfl (hwN_cd N) (hwN_bdry N) hv₁ hψ₁ hv₁_eq
        hrem₁ hgrad₁ hf_le (min_le_right _ _) hback_carl
    -- Assemble all volume + Green's identity terms to bound ‖boxFourier3D L (q₂ - q₁) ζ‖!
    have hgreen := box_greens_second_identity_ND e3 hL (hwN_cd N) hv₁
    have hlap_c : Continuous (laplacian (wN N)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 (wN N))]
      exact continuous_finsetSum_pd _ fun j _ => continuous_dirDeriv2 e3 j (hwN_cd N)
    have hlap_v1_c : Continuous (laplacian v₁) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 v₁)]
      exact continuous_finsetSum_pd _ fun j _ => continuous_dirDeriv2 e3 j hv₁
    -- Split 1: boxFourier3D = ∫ (q₂ - q₁) v₂ v₁ - ∫ (q₂ - q₁) e^{i ⟪ζ, x⟫} (ψ₁ + ψ₂ + ψ₂ ψ₁)
    have hexp_c : Continuous (fun x : R3 => Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (innerSL ℝ ζ).continuous))
    have hsplit1 : boxFourier3D L (fun x => liouvillePotentialReal γ₂ x -
        liouvillePotentialReal γ₁ x) ζ =
        (∫ x in boxSetND e3 L,
          (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) * v₂ x * v₁ x) -
        (∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) *
          (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
          (ψ₁ x + ψ₂ x + ψ₂ x * ψ₁ x)) := by
      unfold boxFourier3D
      have hi1 : IntegrableOn (fun x => (liouvillePotentialReal γ₂ x -
          liouvillePotentialReal γ₁ x) * v₂ x * v₁ x) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_of_continuous e3 L
          (((hq₂_c.sub hq₁_c).mul hv₂.continuous).mul hv₁.continuous)
      have hi2 : IntegrableOn (fun x => Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) *
          (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
          (ψ₁ x + ψ₂ x + ψ₂ x * ψ₁ x)) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_of_continuous e3 L ((hexp_c.mul (hq₂_c.sub hq₁_c)).mul
          ((hψ₁.continuous.add hψ₂.continuous).add (hψ₂.continuous.mul hψ₁.continuous)))
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
      rw [hv₂_eq x, hv₁_eq x]
      have hmul := rotPlaneWave3D_mul hζ_ne hω hω_orth s x
      linear_combination (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
        (1 + ψ₂ x) * (1 + ψ₁ x) * hmul.symm
    -- Bound the CGO remainder integral ≤ (640 M² L⁴ / π) / √s
    have hrem_int : ‖∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) *
          (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
          (ψ₁ x + ψ₂ x + ψ₂ x * ψ₁ x)‖ ≤ 640 * M ^ 2 * L ^ 4 / Real.pi / Real.sqrt s := by
      have hψ1_L2 : Real.sqrt (∫ x in boxSetND e3 L, ‖ψ₁ x‖ ^ 2) ≤ 8 * L ^ (3 / 2 : ℝ) * ρ := by
        have hsq : (4 * L) ^ 3 * ρ ^ 2 = (8 * L ^ (3 / 2 : ℝ) * ρ) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (L ^ (3 / 2 : ℝ)) 2,
            ← Real.rpow_mul hL.le]
          norm_num
        rw [hsq] at hrem₁
        exact (Real.sqrt_le_sqrt hrem₁).trans_eq (Real.sqrt_sq (by positivity))
      have hψ2_L2 : Real.sqrt (∫ x in boxSetND e3 L, ‖ψ₂ x‖ ^ 2) ≤ 8 * L ^ (3 / 2 : ℝ) * ρ := by
        have hsq : (4 * L) ^ 3 * ρ ^ 2 = (8 * L ^ (3 / 2 : ℝ) * ρ) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (L ^ (3 / 2 : ℝ)) 2,
            ← Real.rpow_mul hL.le]
          norm_num
        rw [hsq] at hrem₂
        exact (Real.sqrt_le_sqrt hrem₂).trans_eq (Real.sqrt_sq (by positivity))
      have h1_L2 : Real.sqrt (∫ _x in boxSetND e3 L, (1 : ℝ) ^ 2) = L ^ (3 / 2 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_boxSetND_e3_toReal hL,
          one_pow, mul_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast L 3, ← Real.rpow_mul hL.le]
        norm_num
      have hcs1 : ∫ x in boxSetND e3 L, ‖ψ₁ x‖ ≤ 8 * L ^ 3 * ρ := by
        have h1 : ∫ x in boxSetND e3 L, ‖ψ₁ x‖ = ∫ x in boxSetND e3 L, (1 : ℝ) * ‖ψ₁ x‖ :=
          setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun _ _ => (one_mul _).symm
        rw [h1]
        have hle := (le_abs_self _).trans
          (l2_cs_boxSetND (memLp_two_μBox3_of_continuous L (continuous_const (y := (1 : ℝ))))
            (memLp_two_μBox3_of_continuous L hψ₁.continuous.norm))
        rw [h1_L2] at hle
        refine hle.trans ((mul_le_mul_of_nonneg_left hψ1_L2 (by positivity)).trans_eq ?_)
        have hL3 : L ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) = L ^ 3 := by
          rw [← Real.rpow_add hL]; norm_num
        rw [show L ^ (3 / 2 : ℝ) * (8 * L ^ (3 / 2 : ℝ) * ρ) =
          8 * (L ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ)) * ρ by ring, hL3]
      have hcs2 : ∫ x in boxSetND e3 L, ‖ψ₂ x‖ ≤ 8 * L ^ 3 * ρ := by
        have h1 : ∫ x in boxSetND e3 L, ‖ψ₂ x‖ = ∫ x in boxSetND e3 L, (1 : ℝ) * ‖ψ₂ x‖ :=
          setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun _ _ => (one_mul _).symm
        rw [h1]
        have hle := (le_abs_self _).trans
          (l2_cs_boxSetND (memLp_two_μBox3_of_continuous L (continuous_const (y := (1 : ℝ))))
            (memLp_two_μBox3_of_continuous L hψ₂.continuous.norm))
        rw [h1_L2] at hle
        refine hle.trans ((mul_le_mul_of_nonneg_left hψ2_L2 (by positivity)).trans_eq ?_)
        have hL3 : L ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) = L ^ 3 := by
          rw [← Real.rpow_add hL]; norm_num
        rw [show L ^ (3 / 2 : ℝ) * (8 * L ^ (3 / 2 : ℝ) * ρ) =
          8 * (L ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ)) * ρ by ring, hL3]
      have hcs12 : ∫ x in boxSetND e3 L, ‖ψ₂ x‖ * ‖ψ₁ x‖ ≤ 64 * L ^ 3 * ρ := by
        have hle := (le_abs_self _).trans (l2_cs_boxSetND
          (memLp_two_μBox3_of_continuous L hψ₂.continuous.norm)
          (memLp_two_μBox3_of_continuous L hψ₁.continuous.norm))
        have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith only [hρ_nn, hρ_le1]
        have hL3 : L ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) = L ^ 3 := by
          rw [← Real.rpow_add hL]; norm_num
        refine hle.trans ((mul_le_mul hψ2_L2 hψ1_L2 (Real.sqrt_nonneg _) (by positivity)).trans ?_)
        have heq : (8 * L ^ (3 / 2 : ℝ) * ρ) * (8 * L ^ (3 / 2 : ℝ) * ρ) = 64 * L ^ 3 * ρ ^ 2 := by
          calc _ = 64 * (L ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ)) * ρ ^ 2 := by ring
            _ = 64 * L ^ 3 * ρ ^ 2 := by rw [hL3]
        rw [heq]; exact mul_le_mul_of_nonneg_left hρ2 (by positivity)
      have hi1 : IntegrableOn (fun x => ‖ψ₁ x‖) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_R_of_continuous L hψ₁.continuous.norm
      have hi2 : IntegrableOn (fun x => ‖ψ₂ x‖) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_R_of_continuous L hψ₂.continuous.norm
      have hi12 : IntegrableOn (fun x => ‖ψ₂ x‖ * ‖ψ₁ x‖) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_R_of_continuous L (hψ₂.continuous.norm.mul hψ₁.continuous.norm)
      have hi_12 : IntegrableOn (fun x => ‖ψ₁ x‖ + ‖ψ₂ x‖) (boxSetND e3 L) volume := hi1.add hi2
      have hi_123 : IntegrableOn (fun x => ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₂ x‖ * ‖ψ₁ x‖)
          (boxSetND e3 L) volume := hi_12.add hi12
      have hi_l : IntegrableOn (fun x => ‖Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) *
          (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
          (ψ₁ x + ψ₂ x + ψ₂ x * ψ₁ x)‖) (boxSetND e3 L) volume :=
        integrableOn_boxSetND_R_of_continuous L (((hexp_c.mul (hq₂_c.sub hq₁_c)).mul
          ((hψ₁.continuous.add hψ₂.continuous).add (hψ₂.continuous.mul hψ₁.continuous))).norm)
      have hi_r : IntegrableOn (fun x => (2 * M) * (‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₂ x‖ * ‖ψ₁ x‖))
          (boxSetND e3 L) volume := hi_123.const_mul (2 * M)
      have htri_int : ‖∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) *
            (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
            (ψ₁ x + ψ₂ x + ψ₂ x * ψ₁ x)‖ ≤ 160 * M * L ^ 3 * ρ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hmono := setIntegral_mono_on hi_l hi_r (measurableSet_boxSetND e3 L) fun x _ => by
          rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
          refine mul_le_mul (hqd_le x) ?_ (norm_nonneg _) (by positivity)
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (by rw [norm_mul]))
        rw [integral_const_mul, integral_add hi_12 hi12, integral_add hi1 hi2] at hmono
        have hsum_le : (∫ x in boxSetND e3 L, ‖ψ₁ x‖) + (∫ x in boxSetND e3 L, ‖ψ₂ x‖) +
            (∫ x in boxSetND e3 L, ‖ψ₂ x‖ * ‖ψ₁ x‖) ≤ 80 * L ^ 3 * ρ := by
          linarith only [hcs1, hcs2, hcs12]
        exact hmono.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring))
      have hsq_s : Real.sqrt s ≤ s := by
        have h1 : 1 ≤ Real.sqrt s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs1
        nlinarith only [h1, Real.sq_sqrt hs_pos.le]
      calc ‖∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) *
              (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
              (ψ₁ x + ψ₂ x + ψ₂ x * ψ₁ x)‖
          ≤ 160 * M * L ^ 3 * (4 * L * M / (Real.pi * s)) :=
            htri_int.trans (mul_le_mul_of_nonneg_left hρ_le_s (by positivity))
        _ = (640 * M ^ 2 * L ^ 4 / Real.pi) / s := by field_simp [Real.pi_pos.ne', hs_pos.ne']; ring
        _ ≤ (640 * M ^ 2 * L ^ 4 / Real.pi) / Real.sqrt s :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hs_pos) hsq_s
    -- Split 2: ∫ (q₂ - q₁) v₂ v₁ = ∫ (q₂ - q₁) (v₂ - u₂_val) v₁ + ∫ (q₂ - q₁) u₂_val v₁
    --          and ∫ (q₂ - q₁) u₂_val v₁ = boxBoundaryFluxND + ∫ (wN N) (-Δ v₁ + q₁ v₁)
    --            - ∫ (-Δ (wN N) - F_val) v₁ - ∫ q₁ (wN N - w_val) v₁!
    have hI_v2_u2 : ‖∫ x in boxSetND e3 L,
          (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) * (v₂ x - u₂_val x) *
            v₁ x‖ ≤ δ / 6 := by
      have hmem_l : MemLp (fun x =>
          (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) * (v₂ x - u₂_val x))
          2 (μBox3 L) := by
        refine (((memLp_two_μBox3_of_continuous L hv₂.continuous).sub hu2_val_mem).norm.const_mul
          (2 * M)).mono' ((hq₂_c.sub hq₁_c).aestronglyMeasurable.mul
            ((memLp_two_μBox3_of_continuous L hv₂.continuous).sub hu2_val_mem).aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hqd_le x) (norm_nonneg _)
      have hcs := norm_integral_mul_le_l2_box hmem_l
        (memLp_two_μBox3_of_continuous L hv₁.continuous)
      have hl_sq : ∫ x in boxSetND e3 L,
            ‖(liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) * (v₂ x - u₂_val x)‖ ^ 2 ≤
          4 * M ^ 2 * (K_ap * ε₂) := by
        have h1 : ∫ x in boxSetND e3 L,
              ‖(liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
                (v₂ x - u₂_val x)‖ ^ 2 ≤
            ∫ x in boxSetND e3 L, (4 * M ^ 2) * ‖u₂_val x - v₂ x‖ ^ 2 := by
          refine integral_mono_ae hmem_l.norm.integrable_sq
            (((hu2_val_mem.sub (memLp_two_μBox3_of_continuous L
              hv₂.continuous)).norm.integrable_sq).const_mul _)
            (Eventually.of_forall fun x => ?_)
          dsimp only; rw [norm_mul, mul_pow, norm_sub_rev (v₂ x) (u₂_val x)]
          have hq2 := pow_le_pow_left₀ (norm_nonneg _) (hqd_le x) 2
          have h4 : (2 * M) ^ 2 = 4 * M ^ 2 := by ring
          rw [h4] at hq2
          exact mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
        rw [integral_const_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hu2_approx (by positivity))
      refine hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt hl_sq) (Real.sqrt_le_sqrt hv1_L2_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
      rw [← Real.sqrt_mul (by positivity)]
      have hε2_b : ε₂ ≤ (δ / 6) ^ 2 / (4 * M ^ 2 * K_ap * K_v1) := min_le_right _ _
      have hprod : 4 * M ^ 2 * (K_ap * ε₂) * K_v1 ≤ (δ / 6) ^ 2 := by
        calc 4 * M ^ 2 * (K_ap * ε₂) * K_v1
            ≤ 4 * M ^ 2 * (K_ap * ((δ / 6) ^ 2 / (4 * M ^ 2 * K_ap * K_v1))) * K_v1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hε2_b hKap_pos.le) (by positivity)) hKv1_pos.le
          _ = (δ / 6) ^ 2 := by field_simp [hM_pos.ne', hKap_pos.ne', hKv1_pos.ne']
      exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
    have hI_wN_v1 : ‖∫ x in boxSetND e3 L,
          wN N x * (-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x)‖ ≤ δ / 6 := by
      have hcs := norm_integral_mul_le_l2_box
        (memLp_two_μBox3_of_continuous L (hwN_cd N).continuous)
        (memLp_two_μBox3_of_continuous L (hlap_v1_c.neg.add (hq₁_c.mul hv₁.continuous)))
      have hwN_L2 : ∫ x in boxSetND e3 L, ‖wN N x‖ ^ 2 ≤ 2 * W_norm_sq + 1 := by
        have hi_a : Integrable (fun x => 2 * ‖w_val x‖ ^ 2) (μBox3 L) :=
          hw_val_mem.norm.integrable_sq.const_mul 2
        have hi_b : Integrable (fun x => 2 * ‖wN N x - w_val x‖ ^ 2) (μBox3 L) :=
          (((memLp_two_μBox3_of_continuous L (hwN_cd N).continuous).sub
            hw_val_mem).norm.integrable_sq).const_mul 2
        have hi_ab : Integrable (fun x => 2 * ‖w_val x‖ ^ 2 + 2 * ‖wN N x - w_val x‖ ^ 2)
            (μBox3 L) := hi_a.add hi_b
        have h1 : ∫ x in boxSetND e3 L, ‖wN N x‖ ^ 2 ≤
            ∫ x in boxSetND e3 L, (2 * ‖w_val x‖ ^ 2 + 2 * ‖wN N x - w_val x‖ ^ 2) := by
          refine integral_mono_ae
            (integrableOn_boxSetND_R_of_continuous L ((hwN_cd N).continuous.norm.pow 2))
            hi_ab (Eventually.of_forall fun x => ?_)
          dsimp only
          have ht : ‖wN N x‖ ≤ ‖w_val x‖ + ‖wN N x - w_val x‖ := by
            calc ‖wN N x‖ = ‖w_val x + (wN N x - w_val x)‖ := by rw [add_sub_cancel]
              _ ≤ ‖w_val x‖ + ‖wN N x - w_val x‖ := norm_add_le _ _
          have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
          nlinarith only [hs, sq_nonneg (‖w_val x‖ - ‖wN N x - w_val x‖)]
        rw [integral_add hi_a hi_b, integral_const_mul, integral_const_mul] at h1
        have ha12 : η_a ≤ 1 / 2 := min_le_left _ _
        dsimp only [W_norm_sq]; linarith only [h1, ha_le, ha12]
      refine hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt hwN_L2) (Real.sqrt_le_sqrt hres₁)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
      rw [← Real.sqrt_mul (by positivity)]
      have hprod : (2 * W_norm_sq + 1) * ε₁ = (δ / 6) ^ 2 := by
        dsimp only [ε₁]; exact mul_div_cancel₀ _ (by positivity)
      rw [hprod, Real.sqrt_sq (by positivity)]
    have hI_lap_err : ‖∫ x in boxSetND e3 L, (-laplacian (wN N) x - F_val x) * v₁ x‖ ≤ δ / 12 := by
      have hcs := norm_integral_mul_le_l2_box
        ((memLp_two_μBox3_of_continuous L hlap_c.neg).sub hF_val_mem)
        (memLp_two_μBox3_of_continuous L hv₁.continuous)
      refine hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt hb_le) (Real.sqrt_le_sqrt hv1_L2_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
      rw [← Real.sqrt_mul hηb_pos.le]
      have hb2 : η_b ≤ (δ / 12) ^ 2 / K_v1 := min_le_right _ _
      have hprod : η_b * K_v1 ≤ (δ / 12) ^ 2 := by
        calc η_b * K_v1 ≤ ((δ / 12) ^ 2 / K_v1) * K_v1 :=
              mul_le_mul_of_nonneg_right hb2 hKv1_pos.le
          _ = (δ / 12) ^ 2 := div_mul_cancel₀ _ hKv1_pos.ne'
      exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
    have hI_q1_err : ‖∫ x in boxSetND e3 L,
          liouvillePotentialReal γ₁ x * (wN N x - w_val x) * v₁ x‖ ≤ δ / 12 := by
      have hmem_l : MemLp (fun x => liouvillePotentialReal γ₁ x * (wN N x - w_val x))
          2 (μBox3 L) := by
        refine (((memLp_two_μBox3_of_continuous L (hwN_cd N).continuous).sub
          hw_val_mem).norm.const_mul M).mono'
          (hq₁_c.aestronglyMeasurable.mul
            ((memLp_two_μBox3_of_continuous L (hwN_cd N).continuous).sub
              hw_val_mem).aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hq₁_le x) (norm_nonneg _)
      have hcs := norm_integral_mul_le_l2_box hmem_l
        (memLp_two_μBox3_of_continuous L hv₁.continuous)
      have hl_sq : ∫ x in boxSetND e3 L,
            ‖liouvillePotentialReal γ₁ x * (wN N x - w_val x)‖ ^ 2 ≤ M ^ 2 * η_a := by
        have h1 : ∫ x in boxSetND e3 L, ‖liouvillePotentialReal γ₁ x * (wN N x - w_val x)‖ ^ 2 ≤
            ∫ x in boxSetND e3 L, M ^ 2 * ‖wN N x - w_val x‖ ^ 2 := by
          refine integral_mono_ae hmem_l.norm.integrable_sq
            ((((memLp_two_μBox3_of_continuous L (hwN_cd N).continuous).sub
              hw_val_mem).norm.integrable_sq).const_mul _)
            (Eventually.of_forall fun x => ?_)
          dsimp only; rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hq₁_le x) 2) (sq_nonneg _)
        rw [integral_const_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left ha_le (sq_nonneg _))
      refine hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt hl_sq) (Real.sqrt_le_sqrt hv1_L2_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
      rw [← Real.sqrt_mul (by positivity)]
      have ha3 : η_a ≤ (δ / 12) ^ 2 / (M ^ 2 * K_v1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hprod : M ^ 2 * η_a * K_v1 ≤ (δ / 12) ^ 2 := by
        calc M ^ 2 * η_a * K_v1
            ≤ M ^ 2 * ((δ / 12) ^ 2 / (M ^ 2 * K_v1)) * K_v1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha3 (sq_nonneg _)) hKv1_pos.le
          _ = (δ / 12) ^ 2 := by field_simp [hM_pos.ne', hKv1_pos.ne']
      exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by positivity))
    -- Exact algebraic identity tying ∫ (q₂ - q₁) v₂ v₁ to all 5 bounded terms!
    have hid_tot : (∫ x in boxSetND e3 L,
          (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) * v₂ x * v₁ x) =
        boxBoundaryFluxND e3 L (wN N) v₁ +
        (∫ x in boxSetND e3 L, wN N x * (-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x)) +
        (∫ x in boxSetND e3 L, (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
          (v₂ x - u₂_val x) * v₁ x) -
        (∫ x in boxSetND e3 L, (-laplacian (wN N) x - F_val x) * v₁ x) -
        (∫ x in boxSetND e3 L, liouvillePotentialReal γ₁ x * (wN N x - w_val x) * v₁ x) := by
      rw [← hgreen]
      have h1 : Integrable (fun x => wN N x * laplacian v₁ x - laplacian (wN N) x * v₁ x)
          (μBox3 L) :=
        integrableOn_boxSetND_of_continuous e3 L (((hwN_cd N).continuous.mul hlap_v1_c).sub
          (hlap_c.mul hv₁.continuous))
      have h2 : Integrable (fun x =>
          wN N x * (-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x)) (μBox3 L) :=
        integrableOn_boxSetND_of_continuous e3 L ((hwN_cd N).continuous.mul
          (hlap_v1_c.neg.add (hq₁_c.mul hv₁.continuous)))
      have h3 : Integrable (fun x => (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
          (v₂ x - u₂_val x) * v₁ x) (μBox3 L) := by
        have hm3 : MemLp (fun x => (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
            (v₂ x - u₂_val x)) 2 (μBox3 L) :=
          (((memLp_two_μBox3_of_continuous L hv₂.continuous).sub hu2_val_mem).norm.const_mul
            (2 * M)).mono' ((hq₂_c.sub hq₁_c).aestronglyMeasurable.mul
              ((memLp_two_μBox3_of_continuous L hv₂.continuous).sub
                hu2_val_mem).aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hqd_le x) (norm_nonneg _))
        exact hm3.integrable_mul (memLp_two_μBox3_of_continuous L hv₁.continuous)
      have h4 : Integrable (fun x => (-laplacian (wN N) x - F_val x) * v₁ x) (μBox3 L) :=
        ((memLp_two_μBox3_of_continuous L hlap_c.neg).sub hF_val_mem).integrable_mul
          (memLp_two_μBox3_of_continuous L hv₁.continuous)
      have h5 : Integrable (fun x => liouvillePotentialReal γ₁ x * (wN N x - w_val x) * v₁ x)
          (μBox3 L) := by
        have hm5 : MemLp (fun x => liouvillePotentialReal γ₁ x * (wN N x - w_val x)) 2 (μBox3 L) :=
          (((memLp_two_μBox3_of_continuous L (hwN_cd N).continuous).sub
            hw_val_mem).norm.const_mul M).mono'
            (hq₁_c.aestronglyMeasurable.mul
              ((memLp_two_μBox3_of_continuous L (hwN_cd N).continuous).sub
                hw_val_mem).aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hq₁_le x) (norm_nonneg _))
        exact hm5.integrable_mul (memLp_two_μBox3_of_continuous L hv₁.continuous)
      have h12 : Integrable (fun x => (wN N x * laplacian v₁ x - laplacian (wN N) x * v₁ x) +
          wN N x * (-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x)) (μBox3 L) := h1.add h2
      have h123 : Integrable (fun x => ((wN N x * laplacian v₁ x - laplacian (wN N) x * v₁ x) +
          wN N x * (-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x)) +
          (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
            (v₂ x - u₂_val x) * v₁ x) (μBox3 L) := h12.add h3
      have h1234 : Integrable (fun x => (((wN N x * laplacian v₁ x - laplacian (wN N) x * v₁ x) +
          wN N x * (-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x)) +
          (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
            (v₂ x - u₂_val x) * v₁ x) -
          (-laplacian (wN N) x - F_val x) * v₁ x) (μBox3 L) := h123.sub h4
      rw [← integral_add h1 h2, ← integral_add h12 h3, ← integral_sub h123 h4,
        ← integral_sub h1234 h5]
      refine integral_congr_ae ?_
      filter_upwards [hFw_ae] with x hFw
      dsimp only [F_val, w_val, u₂_val] at hFw ⊢
      linear_combination -hFw * v₁ x
    have hnorm_tot : ‖∫ x in boxSetND e3 L,
          (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) * v₂ x * v₁ x‖ ≤
        Real.sqrt (20 * C_carl * C_tr) / Real.sqrt s + (2 / 3) * δ := by
      rw [hid_tot]
      refine ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add hflux_bd hI_wN_v1)) hI_v2_u2))
          hI_lap_err))
        hI_q1_err)).trans_eq ?_
      ring
    have hfinal := (show ‖boxFourier3D L (fun x => liouvillePotentialReal γ₂ x -
        liouvillePotentialReal γ₁ x) ζ‖ ≤
        ‖∫ x in boxSetND e3 L,
          (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) * v₂ x * v₁ x‖ +
        ‖∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) *
          (liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) *
          (ψ₁ x + ψ₂ x + ψ₂ x * ψ₁ x)‖ by rw [hsplit1]; exact norm_sub_le _ _)
    have hadd_A : Real.sqrt (20 * C_carl * C_tr) / Real.sqrt s +
        640 * M ^ 2 * L ^ 4 / Real.pi / Real.sqrt s = A_main / Real.sqrt s := by
      dsimp only [A_main]; ring
    linarith only [hfinal, hnorm_tot, hrem_int, hadd_A, hδ]
  -- Kill δ > 0 arbitrarily, then pass s → ∞!
  have hmain_s : ∀ s : ℝ, S₀ ≤ s →
      ‖boxFourier3D L (fun x => liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) ζ‖ ≤
        A_main / Real.sqrt s := fun s hs_ge =>
    le_of_forall_pos_le_add fun δ hδ => hmain_s_δ s hs_ge δ hδ
  have hnorm0 : ‖boxFourier3D L
      (fun x => liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) ζ‖ ≤ 0 := by
    have htend : Tendsto (fun s : ℝ => A_main / Real.sqrt s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        |>.congr fun s => (Real.sqrt_eq_rpow s).symm)
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨S₀, hmain_s⟩)
  exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))

/-- **Non-Vacuous Half-Boundary 3D Bukhgeim–Uhlmann Calderón Uniqueness in `H¹(Q_L)` (AH57 Main
Theorem):**
For any two `C²` uniformly elliptic isotropic conductivities `γ₁, γ₂` on `ℝ³` agreeing with `1`
outside a compact subset `X ⊆ closedBall 0 R` (`2 R < L`): if their weak `H¹(Q_L)` conormal
Dirichlet-to-Neumann pairings agree ONLY on the 3 front faces `Γ_+ = ⋃_j {x_j = +L/2}`
(`HasEqualWeakH1FrontFaceDtN`, ZERO measurements on the 3 back faces `Γ_-`, ZERO `C²` Dirichlet
solution assumption, ZERO `C²` CGO family assumption), then **`γ₁ = γ₂` everywhere on `ℝ³`**! -/
theorem nonvacuous_partial_data_calderon_uniqueness_3D_H1
    {X : Set R3} (hX : MeasurableSet X) {R L c_min C_max : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hdtn : HasEqualWeakH1FrontFaceDtN (by linarith : 0 < L) hc_min
      hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂) :
    γ₁ = γ₂ := by
  have hL : 0 < L := by linarith
  have hγ₁pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hcont_q : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialReal γ) := fun {γ} hγ hγp => by
    have hsc := contDiff_realCondSqrt hγ hγp
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt γ))]
      exact continuous_finsetSum_pd _ fun j _ => continuous_dirDeriv2 b3 j hsc
    exact hl.div hsc.continuous (realCondSqrt_ne_zero hγp)
  let qdiff : R3 → ℂ := fun x => liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x
  have hqdiff_cont : Continuous qdiff := (hcont_q hγ₂ hγ₂pos).sub (hcont_q hγ₁ hγ₁pos)
  obtain ⟨B, hB⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hqdiff_cont.continuousOn
  set M_f : ℝ := max 1 B
  have hMf_pos : 0 < M_f := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hqdiff_bd : ∀ x ∈ boxSetND e3 L, ‖qdiff x‖ ≤ M_f := fun x hx =>
    (hB x (boxSetND_subset_closedBox3 L hx)).trans (le_max_right _ _)
  -- Step 1: Conical fixed-step Hadamard propagation kills boxFourier3D L qdiff ξ for ALL ξ ∈ ℝ³!
  have hF_zero_all : ∀ ξ : R3, boxFourier3D L qdiff ξ = 0 := fun ξ => by
    set R_c : ℝ := ‖ξ‖ + 1
    have hRc : 0 < R_c := by positivity
    have hprop := conical_hadamard_fourier_propagation_3D hL hMf_pos hRc le_rfl (by positivity)
      hqdiff_cont hqdiff_bd
      (fun ζ hζ => by
        rw [nonvacuous_partial_data_fourier_cone_zero_3D hX hR hXsub hRL hc_min hγ₁ hγ₂
          hbnd₁ hbnd₂ hsupp₁ hsupp₂ hdtn hRc hζ, norm_zero])
      ξ (by dsimp only [R_c]; linarith)
    have h0pow : (0 : ℝ) ^ ((1 / (2 : ℝ)) ^ 48) = 0 :=
      Real.zero_rpow (by positivity)
    rw [h0pow, zero_mul] at hprop
    exact norm_eq_zero.mp (le_antisymm hprop (norm_nonneg _))
  -- Step 2: Fourier injectivity via Lp.fourierTransformₗᵢ gives q₂ = q₁ everywhere on ℝ³!
  have hq_supp : ∀ {γ : R3 → ℝ}, tsupport (fun x => γ x - 1) ⊆ X →
      ∀ x, x ∉ boxSetND b3 L → liouvillePotentialReal γ x = 0 := fun {γ} hs x hx =>
    liouvillePotentialReal_eq_zero_of_notMem_tsupport fun h =>
      hx (closedBall_subset_boxSetND hRL b3 (hXsub (hs h)))
  have hqdiff_supp : ∀ x, x ∉ boxSetND b3 L → qdiff x = 0 := fun x hx => by
    dsimp only [qdiff]; rw [hq_supp hsupp₂ x hx, hq_supp hsupp₁ x hx, sub_self]
  have hqdiff_ind : qdiff = (boxSetND b3 L).indicator qdiff := funext fun x => by
    by_cases hx : x ∈ boxSetND b3 L <;> simp [hx, hqdiff_supp]
  have hqdiff_int : Integrable qdiff volume := by
    rw [hqdiff_ind]
    exact (integrableOn_boxSetND_of_continuous b3 L hqdiff_cont).integrable_indicator
      (measurableSet_boxSetND b3 L)
  have hqdiff_memLp : MemLp qdiff 2 volume := by
    rw [hqdiff_ind]
    exact (memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet).mpr
      (memLp_two_μBox3_of_continuous L hqdiff_cont)
  have hfour_all : ∀ ζ : R3, 𝓕 qdiff ζ = 0 := fun ζ => by
    rw [Real.fourier_eq']
    have hsub_eq : ∫ x : R3, Complex.exp (((-2 * Real.pi * ⟪x, ζ⟫ : ℝ) : ℂ) * Complex.I) • qdiff x =
        boxFourier3D L qdiff ((-2 * Real.pi) • ζ) := by
      unfold boxFourier3D
      rw [← integral_indicator (measurableSet_boxSetND e3 L)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ boxSetND e3 L
      · simp only [Set.indicator_of_mem hx, smul_eq_mul, real_inner_smul_left, real_inner_comm ζ x]
        congr 2; push_cast; ring
      · simp [hx, hqdiff_supp x hx]
    rw [hsub_eq]; exact hF_zero_all ((-2 * Real.pi) • ζ)
  have hLp_fourier_eq : (𝓕 (hqdiff_memLp.toLp qdiff) : Lp ℂ 2 (volume : Measure R3)) = 0 := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd hqdiff_int hqdiff_memLp, Lp.coeFn_zero ℂ 2 volume]
      with ζ h1 h0
    rw [← h1, hfour_all ζ, h0]; rfl
  have hLp_eq : hqdiff_memLp.toLp qdiff = 0 := by
    apply (Lp.fourierTransformₗᵢ R3 ℂ).injective
    rw [map_zero]; exact hLp_fourier_eq
  have hq_ae : qdiff =ᵐ[volume] 0 := by
    filter_upwards [hqdiff_memLp.coeFn_toLp, Lp.ext_iff.mp hLp_eq, Lp.coeFn_zero ℂ 2 volume]
      with x h1 h2 h0
    rw [← h1, h2, h0]
  have hq_pt : ∀ x, liouvillePotentialReal γ₁ x = liouvillePotentialReal γ₂ x := fun x => by
    have h0 : qdiff = 0 := (hqdiff_cont.ae_eq_iff_eq volume continuous_const).mp hq_ae
    exact (sub_eq_zero.mp (congrFun h0 x)).symm
  -- Step 3: Liouville potential-to-conductivity uniqueness closes γ₁ = γ₂ everywhere!
  have hbox_eq : ∀ x ∈ boxSetND b3 L, γ₁ x = γ₂ x :=
    liouville_potential_to_cond_uniqueness_ND b3 hL hc_min hc_le hγ₁ hγ₂ hγ₁pos hγ₂pos
      (fun x _ => ⟨(hbnd₁ x).1, (hbnd₁ x).2, (hbnd₂ x).1, (hbnd₂ x).2⟩)
      (fun j y _ => by
        have hnot : ∀ t : ℝ, |t| = L / 2 → boxPoint b3 j t y ∉ X := fun t ht hxX => by
          have hb := hXsub hxX
          rw [Metric.mem_closedBall, dist_zero_right] at hb
          have hcs : |⟪b3 j, boxPoint b3 j t y⟫| ≤ R :=
            (abs_real_inner_le_norm (b3 j) (boxPoint b3 j t y)).trans
              (by rw [b3.orthonormal.1 j, one_mul]; exact hb)
          rw [boxPoint_inner_same, ht] at hcs; linarith
        have heq : ∀ t : ℝ, |t| = L / 2 → γ₁ (boxPoint b3 j t y) = γ₂ (boxPoint b3 j t y) :=
          fun t ht => by
            have e1 : γ₁ (boxPoint b3 j t y) - 1 = 0 :=
              image_eq_zero_of_notMem_tsupport (f := fun z => γ₁ z - 1)
                fun h => hnot t ht (hsupp₁ h)
            have e2 : γ₂ (boxPoint b3 j t y) - 1 = 0 :=
              image_eq_zero_of_notMem_tsupport (f := fun z => γ₂ z - 1)
                fun h => hnot t ht (hsupp₂ h)
            linarith
        exact ⟨heq (L / 2) (abs_of_pos (by linarith)),
          heq (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩)
      (fun x _ => hq_pt x)
  funext x
  by_cases hx : x ∈ boxSetND b3 L
  · exact hbox_eq x hx
  · have hxX : x ∉ X := fun h => hx (closedBall_subset_boxSetND hRL b3 (hXsub h))
    have e1 : γ₁ x - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z => γ₁ z - 1) fun h => hxX (hsupp₁ h)
    have e2 : γ₂ x - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z => γ₂ z - 1) fun h => hxX (hsupp₂ h)
    linarith

/-- Explicit non-constant `C²` compactly supported witness conductivity
`γ(x) = 1 + (1/64) · polyMollifier3D (1/2) x` on `Q_3` (`1 ≤ γ ≤ 2`, `γ = 1` outside `B(0, 1)`). -/
noncomputable def nonvacuousPartialDataWitnessCond (x : R3) : ℝ :=
  1 + (1 / 64 : ℝ) * polyMollifier3D (1 / 2) x

/-- **Non-Vacuity Witness for Half-Boundary 3D Calderón (`AH57`):**
The non-constant smooth conductivity `γ = nonvacuousPartialDataWitnessCond` satisfies EVERY
hypothesis of `nonvacuous_partial_data_calderon_uniqueness_3D_H1` on `Q_3` (`R = 1`, `L = 3`,
`c_min = 1`, `C_max = 2`), AND its weak `H¹(Q_3)` Dirichlet problem is uniquely solvable even on
the cube corner trace `cornerSqTrace 3` (which admits NO globally `C²` Dirichlet solution!). -/
theorem nonvacuous_partial_data_calderon_3D_witness :
    let γ := nonvacuousPartialDataWitnessCond
    ContDiff ℝ 2 γ ∧
    (∀ x : R3, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2) ∧
    tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) 1 ∧
    γ 0 ≠ γ (mkR3 2 0 0) ∧
    (∃ (hγ : ContDiff ℝ 2 γ) (hbnd : ∀ x : R3, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2),
      HasEqualWeakH1FrontFaceDtN (by norm_num : (0 : ℝ) < 3) zero_lt_one
        hγ.continuous hγ.continuous hbnd hbnd ∧
      ∃! u : H1Box3 3,
        u - embH1 3 (by norm_num : (0 : ℝ) < 3) (cornerSqTrace 3)
          ((contDiff_cornerSqTrace 3).of_le (by simp)) ∈ H10Box3 3 (by norm_num) ∧
        ∀ e ∈ H10Box3 3 (by norm_num), h1AnisoBilin 3 (isoMat3 γ) u e = 0) := by
  intro γ
  have hcd : ContDiff ℝ 2 γ :=
    contDiff_const.add (contDiff_const.mul (contDiff_polyMollifier3D (by norm_num)))
  have h1d_le : ∀ t : ℝ, polyMollifier1D t ≤ 2 := fun t => by
    unfold polyMollifier1D
    split_ifs with h
    · have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have h1 : (1 - t ^ 2) ^ 3 ≤ 1 := by
        have hle1 : 1 - t ^ 2 ≤ 1 := by linarith
        have hnn : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp h]
        nlinarith [sq_nonneg (1 - t ^ 2)]
      linarith
    · norm_num
  have h3d_le : ∀ x : R3, polyMollifier3D (1 / 2) x ≤ 64 := fun x => by
    unfold polyMollifier3D
    rw [Fin.prod_univ_three]
    have h0 := h1d_le (x 0 / (1 / 2))
    have h1 := h1d_le (x 1 / (1 / 2))
    have h2 := h1d_le (x 2 / (1 / 2))
    have n0 := polyMollifier1D_nonneg (x 0 / (1 / 2))
    have n1 := polyMollifier1D_nonneg (x 1 / (1 / 2))
    have n2 := polyMollifier1D_nonneg (x 2 / (1 / 2))
    have hprod : polyMollifier1D (x 0 / (1 / 2)) * polyMollifier1D (x 1 / (1 / 2)) *
        polyMollifier1D (x 2 / (1 / 2)) ≤ 8 := by nlinarith [mul_nonneg n0 n1]
    norm_num; linarith
  have hbnd : ∀ x : R3, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2 := fun x => by
    dsimp only [γ, nonvacuousPartialDataWitnessCond]
    exact ⟨by linarith [polyMollifier3D_nonneg (by norm_num : (0 : ℝ) < 1 / 2) x],
      by linarith [h3d_le x]⟩
  have hsupp : tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) 1 := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hsqrt3 : Real.sqrt 3 * (1 / 2 : ℝ) < 1 := by
      have hsq : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 3]
    have h0 : polyMollifier3D (1 / 2) x = 0 :=
      polyMollifier3D_eq_zero_of_norm_gt (by norm_num) (hsqrt3.trans hgt)
    exact hx (by dsimp only [γ, nonvacuousPartialDataWitnessCond]; rw [h0]; ring)
  have hne : γ 0 ≠ γ (mkR3 2 0 0) := by
    have h0 : 1 < γ 0 := by
      dsimp only [γ, nonvacuousPartialDataWitnessCond, polyMollifier3D]
      rw [Fin.prod_univ_three]
      have hz : ∀ j : Fin 3, (0 : R3) j / (1 / 2 : ℝ) = 0 := fun j => by simp
      simp_rw [hz]
      unfold polyMollifier1D; norm_num
    have h2 : γ (mkR3 2 0 0) = 1 := by
      have hgt : Real.sqrt 3 * (1 / 2 : ℝ) < ‖mkR3 2 0 0‖ := by
        have hnorm : ‖mkR3 2 0 0‖ = 2 := by
          have hsq : ‖mkR3 2 0 0‖ ^ 2 = 4 := by
            rw [norm_sq_R3_eq_sum, Fin.sum_univ_three]
            simp only [mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]; norm_num
          nlinarith [norm_nonneg (mkR3 2 0 0)]
        have hsq : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        rw [hnorm]; nlinarith [Real.sqrt_nonneg 3]
      dsimp only [γ, nonvacuousPartialDataWitnessCond]
      rw [polyMollifier3D_eq_zero_of_norm_gt (by norm_num) hgt]; ring
    linarith
  exact ⟨hcd, hbnd, hsupp, hne, hcd, hbnd, fun _ _ _ _ _ => rfl,
    corner_trace_dirichlet_solvable (by norm_num : (0 : ℝ) < 3) zero_lt_one
      (continuous_isoMat3 hcd.continuous) (isAnisoElliptic_isoMat3 hbnd)⟩

/-- **AH57 Capstone:** Bundles the non-vacuous half-boundary Bukhgeim–Uhlmann 3D Calderón
uniqueness stack in the Hilbert Sobolev space `H¹(Q_L)`:
1. Illuminated-cone Fourier vanishing directly from weak `H¹` front-face DtN equality
   (`nonvacuous_partial_data_fourier_cone_zero_3D`),
2. Global 3D `C²` half-boundary Calderón uniqueness directly from `HasEqualWeakH1FrontFaceDtN`
   with ZERO `C²` Dirichlet solver assumptions, ZERO `C²` CGO family assumptions, and ZERO
   measurements on the 3 back faces `Γ_-` (`nonvacuous_partial_data_calderon_uniqueness_3D_H1`),
3. Explicit non-constant smooth witness + corner-trace `H¹(Q_3)` Dirichlet solvability proving
   non-vacuity (`nonvacuous_partial_data_calderon_3D_witness`). -/
theorem nonvacuous_partial_data_calderon_3D_capstone :
    (∀ {X : Set R3} (_hX : MeasurableSet X) {R L c_min C_max : ℝ}
      (_hR : 0 < R) (_hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
      (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
      (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max),
      tsupport (fun x => γ₁ x - 1) ⊆ X → tsupport (fun x => γ₂ x - 1) ⊆ X →
      HasEqualWeakH1FrontFaceDtN (by linarith : 0 < L) hc_min
        hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂ →
      ∀ {R_c : ℝ}, 0 < R_c → ∀ {ζ : R3}, ζ ∈ Metric.closedBall (mkR3 R_c (-R_c) 0) (R_c / 2) →
        boxFourier3D L (fun x => liouvillePotentialReal γ₂ x - liouvillePotentialReal γ₁ x) ζ = 0) ∧
    (∀ {X : Set R3} (_hX : MeasurableSet X) {R L c_min C_max : ℝ}
      (_hR : 0 < R) (_hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
      (hc_min : 0 < c_min), c_min ≤ C_max →
      ∀ {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
      (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max),
      tsupport (fun x => γ₁ x - 1) ⊆ X → tsupport (fun x => γ₂ x - 1) ⊆ X →
      HasEqualWeakH1FrontFaceDtN (by linarith : 0 < L) hc_min
        hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂ →
      γ₁ = γ₂) ∧
    (let γ := nonvacuousPartialDataWitnessCond;
      ContDiff ℝ 2 γ ∧
      (∀ x : R3, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2) ∧
      tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) 1 ∧
      γ 0 ≠ γ (mkR3 2 0 0) ∧
      ∃ (hγ : ContDiff ℝ 2 γ) (hbnd : ∀ x : R3, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2),
        HasEqualWeakH1FrontFaceDtN (by norm_num : (0 : ℝ) < 3) zero_lt_one
          hγ.continuous hγ.continuous hbnd hbnd ∧
        ∃! u : H1Box3 3,
          u - embH1 3 (by norm_num : (0 : ℝ) < 3) (cornerSqTrace 3)
            ((contDiff_cornerSqTrace 3).of_le (by simp)) ∈ H10Box3 3 (by norm_num) ∧
          ∀ e ∈ H10Box3 3 (by norm_num), h1AnisoBilin 3 (isoMat3 γ) u e = 0) :=
  ⟨fun {_} hX {_ _ _ _} hR hXsub hRL hc_min {_ _} hγ₁ hγ₂ hb1 hb2 hs1 hs2 hdtn {_} hRc {_} hζ =>
    nonvacuous_partial_data_fourier_cone_zero_3D hX hR hXsub hRL hc_min hγ₁ hγ₂ hb1 hb2 hs1 hs2
      hdtn hRc hζ,
   fun {_} hX {_ _ _ _} hR hXsub hRL hc_min hc_le {_ _} hγ₁ hγ₂ hb1 hb2 hs1 hs2 hdtn =>
    nonvacuous_partial_data_calderon_uniqueness_3D_H1 hX hR hXsub hRL hc_min hc_le hγ₁ hγ₂ hb1 hb2
      hs1 hs2 hdtn,
   nonvacuous_partial_data_calderon_3D_witness⟩

end NonVacuousPartialDataCalderon3DMain

end MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
