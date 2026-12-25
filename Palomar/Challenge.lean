/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Partial-Data 3D Calderón for Unbounded `L^1.5` Potentials & Centre-Inside Spherical Isakov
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

/-- **Flat-Face Partial-Data 3D Calderón Uniqueness for Unbounded `L^{3/2}` Potentials:**
for `q₁, q₂ ∈ L^{3/2}(ℝ³)` vanishing a.e. outside `closedBall 0 R ∩ halfSpace L`
(`halfSpace L = {x | -L/2 < ⟪x, e3 0⟫_ℝ}`), `halfCauchyData L R q` records the exterior values on
`halfSpace L \ closedBall 0 R` of locally `L⁶` very-weak solutions (`IsHalfSol L q u`, tested
against odd `C_c^∞` functions across `{⟪x, e3 0⟫_ℝ = -L/2}`). Equal `halfCauchyData L R` imply
`q₁ = q₂`, with no boundedness or smallness assumptions on `q₁, q₂`. -/
theorem flat_face_partial_data_calderon_L32_3D {R L : ℝ} (q₁ q₂ : L32)
    (hq₁ : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R ∩ halfSpace L → q₁ x = 0)
    (hq₂ : ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R ∩ halfSpace L → q₂ x = 0)
    (h : halfCauchyData L R q₁ = halfCauchyData L R q₂) : q₁ = q₂ := by
  sorry

/-- **Spherical-Cap Partial-Data 3D Calderón Uniqueness for Unbounded `L^{3/2}` Potentials
(Measurable-Set Very-Weak Formulation, Centre Allowed Inside `Ω`):**
for any measurable set `Ω ⊆ ball c ρ` (with no openness assumption and no requirement that
`closure Ω` meet `sphere c ρ`, allowing `c ∈ Ω`) such that `¬ sphere c ρ ⊆ closure Ω`, and
unbounded potentials `q₁, q₂ ∈ L^{3/2}(Ω)`, `domCauchyData c ρ Ω q` is the set of linear
functionals `φ ↦ ∫_Ω u (-Δφ + qφ)` on `IsSphTest c ρ φ` (`C_c^∞` vanishing on `sphere c ρ`)
induced by `L⁶(Ω)` very-weak solutions `IsDomSol c ρ Ω q u`. Equal functional sets
`domCauchyData c ρ Ω q₁ = domCauchyData c ρ Ω q₂` imply `q₁ =ᵐ q₂` on `Ω`. -/
theorem spherical_cap_partial_data_calderon_L32_3D {c : R3} {ρ : ℝ} {Ω : Set R3}
    (hΩ : MeasurableSet Ω) (hΩB : Ω ⊆ ball c ρ) (hS : ¬ sphere c ρ ⊆ closure Ω)
    {q₁ q₂ : R3 → ℂ} (hq₁ : MemLp q₁ (3 / 2) (volume.restrict Ω))
    (hq₂ : MemLp q₂ (3 / 2) (volume.restrict Ω))
    (h : domCauchyData c ρ Ω q₁ = domCauchyData c ρ Ω q₂) :
    q₁ =ᵐ[volume.restrict Ω] q₂ := by
  sorry

/-- **Unbounded `L^{3/2} \ L^∞` Spherical Witness (With Centre `0 ∈ Ω`):**
for `Ω = ball 0 1 ∩ {⟪x, e₀⟫ < 1/2}` (containing the sphere centre `0`) and singular potential
`qSing(x) = ‖x‖^{-1/2}` on `ball 0 (1/2)`, `qSing ∈ L^{3/2}(Ω) \ L^∞(Ω)` satisfies all hypotheses
of `spherical_cap_partial_data_calderon_L32_3D`, and its partial Cauchy data differ from those of `0`. -/
theorem spherical_cap_L32_unbounded_witness_3D :
    MeasurableSet capDomain ∧ capDomain ⊆ ball 0 1 ∧ ¬ sphere (0 : R3) 1 ⊆ closure capDomain ∧
      (0 : R3) ∈ capDomain ∧ MemLp qSing (3 / 2) (volume.restrict capDomain) ∧
      ¬ MemLp qSing ⊤ (volume.restrict capDomain) ∧
      domCauchyData 0 1 capDomain qSing ≠ domCauchyData 0 1 capDomain 0 := by
  sorry

/-- **One-Sphere Partial-Data 3D Calderón Uniqueness (`H¹` Jet Formulation) With the Centre
Allowed Inside `Ω` (Isakov 2007 Full Case):**
for any bounded measurable set `Ω ⊆ ball c ρ` (`ρ > 0`, with NO openness assumption on `Ω` and NO
requirement that `closure Ω` meet `sphere c ρ`) and exterior point `p ∈ sphere c ρ \ closure Ω`
(WITHOUT requiring `c ∉ closure Ω`), and bounded measurable potentials `q₁, q₂` with `|qᵢ| ≤ M` on
`Ω` and well-posed Schrödinger forms `IsSchrodWellPosedDom Ω qᵢ`, the partial-data hypothesis is
formulated directly in `L²(Ω; ℝ⁴)` jet spaces rather than via a boundary trace operator: both data
arguments `G, H` lie in `H10DomOffSet Ω (sphere c ρ)` (the closed span of jets of `C²` functions
whose topological support is disjoint from `sphere c ρ`), solutions satisfy `Uᵢ ∈ H1DomSet Ω`,
`Uᵢ - G ∈ H10DomSet Ω`, and `schrodBilinDom Ω qᵢ Uᵢ E = 0` for all `E ∈ H10DomSet Ω` (note that if
`Ω` has empty interior, `H10DomSet Ω` reduces to `{0}` and `Uᵢ = G`). Equal pairings
`schrodBilinDom Ω q₁ U₁ H = schrodBilinDom Ω q₂ U₂ H` imply `q₁ =ᵐ q₂` on `Ω`. -/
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
  sorry

end PartialDataL32SphericalCalderon3DChallenge
end
