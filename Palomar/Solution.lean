/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
public import PartialDataL32SphericalCalderon3D

/-!
# Solution: Partial-Data 3D Calderón for Unbounded `L^1.5` Potentials & Centre-Inside Spherical Isakov
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace PartialDataL32SphericalCalderon3DChallenge
open MeasureTheory Metric Set
open scoped BigOperators RealInnerProductSpace InnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev e3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev L32 := Lp ℂ (3 / 2 : ENNReal) (volume : Measure R3)

def halfSpace (L : ℝ) : Set R3 := {x : R3 | -L / 2 < ⟪x, e3 0⟫_ℝ}
noncomputable def faceRefl (L : ℝ) (x : R3) : R3 := x - (2 * ⟪x, e3 0⟫_ℝ + L) • e3 0
def IsTest (φ : R3 → ℂ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ
def IsOddTest (L : ℝ) (φ : R3 → ℂ) : Prop := IsTest φ ∧ ∀ x, φ (faceRefl L x) = -φ x

def IsHalfSol (L : ℝ) (q u : R3 → ℂ) : Prop :=
  (∀ r : ℝ, MemLp u 6 (volume.restrict (halfSpace L ∩ closedBall (0 : R3) r))) ∧
    ∀ φ, IsOddTest L φ → ∫ x in halfSpace L, u x * (-Laplacian.laplacian φ x + q x * φ x) = 0

def halfCauchyData (L R : ℝ) (q : R3 → ℂ) : Set (R3 → ℂ) :=
  {f | ∃ u, IsHalfSol L q u ∧ ∀ᵐ x ∂volume, x ∈ halfSpace L → x ∉ closedBall (0 : R3) R → f x = u x}

def IsSphTest (c : R3) (ρ : ℝ) (φ : R3 → ℂ) : Prop := IsTest φ ∧ ∀ x ∈ sphere c ρ, φ x = 0

def IsDomSol (c : R3) (ρ : ℝ) (Ω : Set R3) (q u : R3 → ℂ) : Prop :=
  MemLp u 6 (volume.restrict Ω) ∧
    ∀ φ, IsSphTest c ρ φ → tsupport φ ∩ closedBall c ρ ⊆ Ω ∪ sphere c ρ →
      ∫ x in Ω, u x * (-Laplacian.laplacian φ x + q x * φ x) = 0

def domCauchyData (c : R3) (ρ : ℝ) (Ω : Set R3) (q : R3 → ℂ) :
    Set ({φ : R3 → ℂ // IsSphTest c ρ φ} → ℂ) :=
  {F | ∃ u, IsDomSol c ρ Ω q u ∧
    ∀ φ, F φ = ∫ x in Ω, u x * (-Laplacian.laplacian (φ : R3 → ℂ) x + q x * (φ : R3 → ℂ) x)}

def capDomain : Set R3 := ball 0 1 ∩ {x : R3 | ⟪x, e3 0⟫_ℝ < 1 / 2}
noncomputable def qSing (x : R3) : ℂ :=
  (ball (0 : R3) (1 / 2)).indicator (fun y => ((‖y‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) x

noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)
noncomputable abbrev μDom (Ω : Set R3) : Measure R3 := volume.restrict Ω
noncomputable abbrev H1DomAmbient (Ω : Set R3) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μDom Ω)

def H1DomSet (Ω : Set R3) : Set (H1DomAmbient Ω) :=
  { U : H1DomAmbient Ω |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μDom Ω) = 0 }

def H10DomSet (Ω : Set R3) : Set (H1DomAmbient Ω) :=
  closure { U : H1DomAmbient Ω |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ HasCompactSupport e ∧ tsupport e ⊆ Ω ∧
      (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μDom Ω] jet4 e }

def H10DomOffSet (Ω Γ : Set R3) : Set (H1DomAmbient Ω) :=
  closure (Submodule.span ℝ { U : H1DomAmbient Ω |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ Disjoint (tsupport e) Γ ∧
      (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μDom Ω] jet4 e } : Set (H1DomAmbient Ω))

noncomputable def schrodBilinDom (Ω : Set R3) (q : R3 → ℝ) (U V : H1DomAmbient Ω) : ℝ :=
  ∫ x, (∑ i : Fin 3, (U x : EuclideanSpace ℝ (Fin 4)) i.succ *
          (V x : EuclideanSpace ℝ (Fin 4)) i.succ) ∂(μDom Ω) +
  ∫ x, (U x : EuclideanSpace ℝ (Fin 4)) 0 * (q x * (V x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μDom Ω)

def IsSchrodWellPosedDom (Ω : Set R3) (q : R3 → ℝ) : Prop :=
  ∀ F : H1DomAmbient Ω, ∃! W ∈ H10DomSet Ω,
    ∀ V ∈ H10DomSet Ω, schrodBilinDom Ω q W V = ⟪F, V⟫

private lemma faceRefl_eq (L : ℝ) (x : R3) :
    faceRefl L x = MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D.refl L x :=
  (MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D.refl_apply L x).symm

private lemma isOddTest_iff (L : ℝ) (φ : R3 → ℂ) :
    IsOddTest L φ ↔ MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D.IsOddTest L φ := by
  simp only [IsOddTest, MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D.IsOddTest,
    IsTest, MathlibExt.Analysis.Scattering.LpPotentialCalderon3D.IsTest, faceRefl_eq]

private lemma isHalfSol_iff (L : ℝ) (q u : R3 → ℂ) :
    IsHalfSol L q u ↔ MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D.IsHalfSol L q u := by
  simp only [IsHalfSol, MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D.IsHalfSol,
    isOddTest_iff]
  rfl

private lemma halfCauchyData_eq (L R : ℝ) (q : R3 → ℂ) :
    halfCauchyData L R q = MathlibExt.Analysis.Scattering.FlatFaceLpCalderon3D.halfCauchyData L R q := by
  ext f
  simp only [halfCauchyData, MathlibExt.Analysis.Scattering.FlatFaceLpCalderon3D.halfCauchyData,
    Set.mem_ofPred_eq, isHalfSol_iff]
  rfl

theorem flat_face_partial_data_calderon_L32_3D {R L : ℝ} (q₁ q₂ : L32)
    (hq₁ : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R ∩ halfSpace L → q₁ x = 0)
    (hq₂ : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R ∩ halfSpace L → q₂ x = 0)
    (h : halfCauchyData L R q₁ = halfCauchyData L R q₂) : q₁ = q₂ := by
  rw [halfCauchyData_eq, halfCauchyData_eq] at h
  exact MathlibExt.Analysis.Scattering.FlatFaceLpCalderon3D.flatFace_calderon_uniqueness_L32_of_eq
    q₁ q₂ hq₁ hq₂ h

theorem spherical_cap_partial_data_calderon_L32_3D {c : R3} {ρ : ℝ} {Ω : Set R3}
    (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ ball c ρ) (hS : ¬ sphere c ρ ⊆ closure Ω)
    {q₁ q₂ : R3 → ℂ} (hq₁ : MemLp q₁ (3 / 2) (volume.restrict Ω))
    (hq₂ : MemLp q₂ (3 / 2) (volume.restrict Ω))
    (h : domCauchyData c ρ Ω q₁ = domCauchyData c ρ Ω q₂) :
    q₁ =ᵐ[volume.restrict Ω] q₂ :=
  MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.spherical_calderon_uniqueness_L32_of_cauchyData_eq
    hΩ hΩB hS hq₁ hq₂ h

private lemma capDomain_eq :
    capDomain = MathlibExt.Analysis.Scattering.SphericalIsakovLpWitness3D.capDomain := rfl

private lemma qSing_eq :
    qSing = MathlibExt.Analysis.Scattering.FlatFaceLpWitness3D.qSing := rfl

theorem spherical_cap_L32_unbounded_witness_3D :
    MeasurableSet capDomain ∧ capDomain ⊆ ball 0 1 ∧ ¬ sphere (0 : R3) 1 ⊆ closure capDomain ∧
      (0 : R3) ∈ capDomain ∧ MemLp qSing (3 / 2) (volume.restrict capDomain) ∧
      ¬ MemLp qSing ⊤ (volume.restrict capDomain) ∧
      domCauchyData 0 1 capDomain qSing ≠ domCauchyData 0 1 capDomain 0 := by
  rw [capDomain_eq, qSing_eq]
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ :=
    MathlibExt.Analysis.Scattering.SphericalIsakovLpWitness3D.spherical_witness_hyps
  refine ⟨h1, h2, h3, h4, h5, h6, fun heq => ?_⟩
  exact MathlibExt.Analysis.Scattering.SphericalIsakovLpWitness3D.spherical_witness_separates
    (MathlibExt.Analysis.Scattering.SphericalIsakovLpCalderon3D.domDataSubset_of_subset heq.subset)

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma mem_H1DomSet_iff (Ω : Set R3) (U : H1DomAmbient Ω) :
    U ∈ H1DomSet Ω ↔ U ∈ MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω := by
  let U' : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1DomAmbient Ω := U
  have hinner : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (j : Fin 3),
      ⟪U', MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.ibpTestLpDom Ω φ
            (hφ.of_le (by norm_num)) hc j⟫ =
        ∫ x, ((U' x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
              (U' x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μDom Ω) := by
    intro φ hφ hc j
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j).memLp_of_hasCompactSupport (μ := μDom Ω)
      (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.hasCompactSupport_ibpTestVec hc j)).coeFn_toLp]
      with x hx
    dsimp only [MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.ibpTestLpDom]
    rw [hx, inner_vec_ibpTestVec]
    rfl
  constructor
  · intro hU φ hφ hT j
    exact (hinner φ hφ hT.1 j).trans (hU φ hφ hT.1 hT.2 j)
  · intro hU φ hφ hc hsub j
    exact (hinner φ hφ hc j).symm.trans (hU φ hφ ⟨hc, hsub⟩ j)

private lemma mem_H10DomSet_iff {Ω : Set R3} (hΩ : MeasurableSet Ω) (U : H1DomAmbient Ω) :
    U ∈ H10DomSet Ω ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω) ∈
          MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H10Dom hΩ := by
  let U' : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1DomAmbient Ω := U
  have hset : ({ V : H1DomAmbient Ω |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ HasCompactSupport e ∧ tsupport e ⊆ Ω ∧
          (V : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μDom Ω] jet4 e }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.h10PreDom Ω :
        Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω)) := by
    ext V
    constructor
    · rintro ⟨e, he, hc, hsub, hae⟩
      have hm := MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.memLp_jet4_of_hasCompactSupport
        Ω (he.of_le (by norm_num)) hc
      refine ⟨MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.embH1Dom e (he.of_le (by norm_num)) hm,
        ⟨e, he, ⟨hc, hsub⟩, rfl⟩, Lp.ext (hm.coeFn_toLp.trans hae.symm)⟩
    · rintro ⟨W, ⟨e, he, hT, rfl⟩, rfl⟩
      have hm := MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.memLp_jet4_of_hasCompactSupport
        Ω (he.of_le (by norm_num)) hT.1
      exact ⟨e, he, hT.1, hT.2, hm.coeFn_toLp⟩
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.h10PreDom Ω :
        Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.h10PreDom Ω :
        Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω)) := by
    apply Set.Subset.antisymm
    · obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
        (isClosed_closure (s := (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.h10PreDom Ω :
          Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω))))
      have himg : Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.h10PreDom Ω :
            Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω)) =
          t ∩ (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω : Set (H1DomAmbient Ω)) := by
        rw [← ht_eq]; ext x; constructor
        · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
        · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
      exact (himg ▸ ht_closed.inter
        (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.isClosed_H1Dom Ω)).closure_subset_iff.mpr
        (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  have hcl_eq := congrArg closure hset
  have hiff : U' ∈ closure ({ V : H1DomAmbient Ω |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ HasCompactSupport e ∧ tsupport e ⊆ Ω ∧
          (V : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μDom Ω] jet4 e }) ↔
      ∃ hU : U' ∈ MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω,
        (⟨U', hU⟩ : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω) ∈
          MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H10Dom hΩ := by
    rw [hcl_eq, hcl]
    constructor
    · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
    · rintro ⟨hU, hmem⟩; exact ⟨⟨U', hU⟩, hmem, rfl⟩
  exact hiff

private lemma schrodFormDom_eq_schrodBilinDom {Ω : Set R3} {q : R3 → ℝ}
    {qL : Lp ℝ ⊤ (μDom Ω)} (hqL : qL =ᵐ[μDom Ω] q)
    (u v : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω) :
    MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.schrodFormDom Ω qL u v =
      schrodBilinDom Ω q u.1 v.1 := by
  rw [MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.schrodFormDom_apply]
  unfold schrodBilinDom
  congr 1
  · rw [MeasureTheory.L2.inner_def]
    have hu := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.coeFn_compLp u.1
    have hv := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.coeFn_compLp v.1
    have hgp : ∀ w : EuclideanSpace ℝ (Fin 4),
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM w).ofLp =
          fun i : Fin 3 => w i.succ := fun _ => rfl
    refine integral_congr_ae ?_
    filter_upwards [hu, hv] with x hux hvx
    change ⟪(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.compLp u.1 : R3 → EuclideanSpace ℝ (Fin 3)) x,
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.compLp v.1 : R3 → EuclideanSpace ℝ (Fin 3)) x⟫ = _
    rw [hux, hvx, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, hgp]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  · refine integral_congr_ae ?_
    filter_upwards [hqL] with x hx
    rw [hx]

private lemma isDomWellPosed_of_challenge {Ω : Set R3} (hΩ : MeasurableSet Ω)
    {q : R3 → ℝ} {qL : Lp ℝ ⊤ (μDom Ω)} (hqL : qL =ᵐ[μDom Ω] q)
    (hwp : IsSchrodWellPosedDom Ω q) :
    MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.SchrodWellPosedDom hΩ qL := by
  refine ⟨MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.schrodFormDom_symm Ω qL, fun ℓ => ?_⟩
  let y : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H10Dom hΩ :=
    (InnerProductSpace.toDual ℝ (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H10Dom hΩ)).symm ℓ
  have hy_eq : ∀ v : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H10Dom hΩ,
      ⟪y.1.1, v.1.1⟫ = ℓ v := fun v =>
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (E := MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H10Dom hΩ) (y := ℓ) (x := v)
  obtain ⟨W, ⟨hW0, hW_eq⟩, hW_uniq⟩ := hwp y.1.1
  obtain ⟨hW_dom, hW_mem⟩ := (mem_H10DomSet_iff hΩ W).mp hW0
  refine ⟨⟨⟨W, hW_dom⟩, hW_mem⟩, fun v => ?_, fun w hw => ?_⟩
  · rw [schrodFormDom_eq_schrodBilinDom hqL, ← hy_eq v]
    exact hW_eq v.1.1 ((mem_H10DomSet_iff hΩ v.1.1).mpr ⟨v.1.2, v.2⟩)
  · apply Subtype.ext; apply Subtype.ext
    refine hW_uniq w.1.1 ⟨(mem_H10DomSet_iff hΩ w.1.1).mpr ⟨w.1.2, w.2⟩, fun V hV => ?_⟩
    obtain ⟨hV_dom, hV_mem⟩ := (mem_H10DomSet_iff hΩ V).mp hV
    have h1 := hw ⟨⟨V, hV_dom⟩, hV_mem⟩
    rw [schrodFormDom_eq_schrodBilinDom hqL, ← hy_eq ⟨⟨V, hV_dom⟩, hV_mem⟩] at h1
    exact h1

private lemma mem_H10DomOffSet_of_H10DomOff {Ω Γ : Set R3} (hb : Bornology.IsBounded Ω)
    (u : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω)
    (hu : u ∈ MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H10DomOff hb Γ) :
    u.1 ∈ H10DomOffSet Ω Γ := by
  let S_amb : Set (H1DomAmbient Ω) := { U : H1DomAmbient Ω |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ Disjoint (tsupport e) Γ ∧
      (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μDom Ω] jet4 e }
  let S_dom : Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω) :=
    { U : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω |
      ∃ (e : R3 → ℝ) (he : ContDiff ℝ 2 e), Disjoint (tsupport e) Γ ∧
        U = MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.embH1Dom e (he.of_le (by norm_num))
          (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.memLp_jet4_of_isBounded hb (he.of_le (by norm_num))) }
  have himg : Subtype.val '' (Submodule.span ℝ S_dom :
      Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω)) ⊆
      (Submodule.span ℝ S_amb : Set (H1DomAmbient Ω)) := by
    rintro _ ⟨v, hv, rfl⟩
    have hmap : v.1 ∈ (Submodule.span ℝ S_dom).map
        (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω).subtype := ⟨v, hv, rfl⟩
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨w, ⟨e, he, hdisj, rfl⟩, rfl⟩
    exact ⟨e, he, hdisj,
      (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.memLp_jet4_of_isBounded hb
        (he.of_le (by norm_num))).coeFn_toLp⟩
  have hcl : Subtype.val '' closure (Submodule.span ℝ S_dom :
      Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω)) ⊆
      closure (Submodule.span ℝ S_amb : Set (H1DomAmbient Ω)) :=
    (image_closure_subset_closure_image continuous_subtype_val).trans (closure_mono himg)
  exact hcl ⟨u, hu, rfl⟩

theorem spherical_isakov_centre_inside_calderon_3D_H1 {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {c p : R3} {ρ : ℝ} (hρ : 0 < ρ)
    (hΩc : Ω ⊆ ball c ρ) (hpS : p ∈ sphere c ρ) (hpΩ : p ∉ closure Ω)
    {q₁ q₂ : R3 → ℝ} {M : ℝ} (hq₁m : Measurable q₁) (hq₂m : Measurable q₂)
    (hq₁M : ∀ x ∈ Ω, |q₁ x| ≤ M) (hq₂M : ∀ x ∈ Ω, |q₂ x| ≤ M)
    (hwp₁ : IsSchrodWellPosedDom Ω q₁) (hwp₂ : IsSchrodWellPosedDom Ω q₂)
    (hdata : ∀ G H U₁ U₂ : H1DomAmbient Ω,
      G ∈ H10DomOffSet Ω (sphere c ρ) → H ∈ H10DomOffSet Ω (sphere c ρ) →
      U₁ ∈ H1DomSet Ω → U₁ - G ∈ H10DomSet Ω → (∀ E ∈ H10DomSet Ω, schrodBilinDom Ω q₁ U₁ E = 0) →
      U₂ ∈ H1DomSet Ω → U₂ - G ∈ H10DomSet Ω → (∀ E ∈ H10DomSet Ω, schrodBilinDom Ω q₂ U₂ E = 0) →
      schrodBilinDom Ω q₁ U₁ H = schrodBilinDom Ω q₂ U₂ H) :
    q₁ =ᵐ[μDom Ω] q₂ := by
  have hm₁ : MemLp q₁ ⊤ (μDom Ω) :=
    memLp_top_of_bound hq₁m.aestronglyMeasurable M
      ((ae_restrict_iff' hΩ).mpr (Filter.Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs]; exact hq₁M x hx))
  have hm₂ : MemLp q₂ ⊤ (μDom Ω) :=
    memLp_top_of_bound hq₂m.aestronglyMeasurable M
      ((ae_restrict_iff' hΩ).mpr (Filter.Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs]; exact hq₂M x hx))
  let q₁L : Lp ℝ ⊤ (μDom Ω) := hm₁.toLp q₁
  let q₂L : Lp ℝ ⊤ (μDom Ω) := hm₂.toLp q₂
  have hq₁L : q₁L =ᵐ[μDom Ω] q₁ := hm₁.coeFn_toLp
  have hq₂L : q₂L =ᵐ[μDom Ω] q₂ := hm₂.coeFn_toLp
  have hB₁ : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.IsDomWellPosedForm hΩ
      (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.schrodFormDom Ω q₁L) :=
    isDomWellPosed_of_challenge hΩ hq₁L hwp₁
  have hB₂ : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.IsDomWellPosedForm hΩ
      (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.schrodFormDom Ω q₂L) :=
    isDomWellPosed_of_challenge hΩ hq₂L hwp₂
  refine MathlibExt.Analysis.Scattering.SphericalIsakovCentreInside3D.spherical_isakov_partial_data_uniqueness_full
    (hΩ := hΩ) hb hρ hΩc hpS hpΩ hq₁m hq₂m hq₁M hq₂M hq₁L hq₂L (hB₁ := hB₁) (hB₂ := hB₂) ?_
  intro g hg h hh
  let U₁ := MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDirichletLiftDom hB₁ g
  let U₂ := MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDirichletLiftDom hB₂ g
  rw [MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDtNPairingDom_eq_left hB₁,
    MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDtNPairingDom_eq_left hB₂,
    schrodFormDom_eq_schrodBilinDom hq₁L, schrodFormDom_eq_schrodBilinDom hq₂L]
  refine hdata g.1 h.1 U₁.1 U₂.1 (mem_H10DomOffSet_of_H10DomOff hb g hg)
    (mem_H10DomOffSet_of_H10DomOff hb h hh)
    ((mem_H1DomSet_iff Ω U₁.1).mpr U₁.2)
    ((mem_H10DomSet_iff hΩ (U₁.1 - g.1)).mpr ⟨(U₁ - g).2,
      MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDirichletLiftDom_sub_mem hB₁ g⟩)
    (fun E hE => by
      obtain ⟨hEd, hE0⟩ := (mem_H10DomSet_iff hΩ E).mp hE
      rw [← schrodFormDom_eq_schrodBilinDom hq₁L U₁ ⟨E, hEd⟩]
      exact MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDirichletLiftDom_harmonic hB₁ g ⟨E, hEd⟩ hE0)
    ((mem_H1DomSet_iff Ω U₂.1).mpr U₂.2)
    ((mem_H10DomSet_iff hΩ (U₂.1 - g.1)).mpr ⟨(U₂ - g).2,
      MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDirichletLiftDom_sub_mem hB₂ g⟩)
    (fun E hE => by
      obtain ⟨hEd, hE0⟩ := (mem_H10DomSet_iff hΩ E).mp hE
      rw [← schrodFormDom_eq_schrodBilinDom hq₂L U₂ ⟨E, hEd⟩]
      exact MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDirichletLiftDom_harmonic hB₂ g ⟨E, hEd⟩ hE0)

end PartialDataL32SphericalCalderon3DChallenge
end
