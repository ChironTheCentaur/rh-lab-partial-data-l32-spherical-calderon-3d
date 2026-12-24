/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon
public import MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D
public import MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D

/-!
# Explicit Closed-Form Mode, Sample & Candidate-Net Complexity (AH3)

This module removes the remaining unbounded `Nat.find` search (2D) and existential compactness
grid-size `∃ n₀` (3D), and gives explicit closed-form cardinality bounds for the 3D choice-free
cap-to-sphere continuation:

1. **2D Zero-`Nat.find` Finite-Budget Reconstruction (`Section 1`):**
   - `elemCodeList2D`: explicit finite `List Code` covering the `sampleList` code of every
     `L`-Lipschitz passive contrast `η` on `D_{ρ₀}` with `‖η‖ ≤ M`.
   - `length_elemCodeList2D`: exact cardinality formula
     `((2 * ⌈M / e⌉₊ + 2) * (⌈M / e⌉₊ + 1)) ^ ((N + 1) ^ 2)`.
   - `elemFiniteRecon2D` / `elemFiniteRecon2DArcs`: deterministic `List.find?` over
     `elemCodeList2D` (zero `Nat.find`, zero `Encodable.decode`) with full-aperture and two-arc
     elementary log-stability rates.
2. **3D Choice-Free Cap Continuation Complexity (`Section 2`):**
   - `card_monoIdx_le`: `Fintype.card (MonoIdx N) ≤ (N + 1) ^ 3`.
   - `card_capIdx_le`, `card_capIdx_prod_le`, `card_coeffNet_le`.
   - `capSampleBudget3D`, `capNetBudget3D`: explicit closed-form sample and candidate-net budgets
     for `capParams k hR M ε₁ ε₂ δ`.
3. **3D Choice-Free Grid Reconstruction Explicit Grid Size (`Section 3`):**
   - Elementary `1/2`-Hölder modulus `abs_sqrt_sub_sqrt_le` and complex exponential Lipschitz
     bound `norm_complex_exp_sub_exp_le`.
   - Explicit `1/2`-Hölder oscillation bound `norm_wavePair_negFaceVec_sub_le` for `hSol`,
     `pairA₀`, and `pairB` on `closedBall (0 : R2) Ξ`.
   - Explicit uniform bound `elemPairBBound` on `pairB`.
   - Explicit closed-form `elemGridSize3D : ℕ` (independent of `η` and zero compactness) and
     `norm_dataReconChoiceFree_sub_fourier_le_explicitGrid`, eliminating `∃ n₀` from
     `exists_norm_dataReconChoiceFree_sub_fourier_le`.
4. **Unified 4-Clause Capstone (`Section 4`):**
   - `explicit_sample_complexity_closed_form_capstone`.

All results depend strictly on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ExplicitSampleComplexity

open MeasureTheory Metric Set Filter Topology Real
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace
open scoped Laplacian FourierTransform Matrix

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability
open MathlibExt.Analysis.Scattering.ElementaryConstants2D
open MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D
open MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D
open MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D
open MathlibExt.Analysis.Scattering.NovikovHEquation3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
open MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D
open MathlibExt.Analysis.Scattering.NoisyDataPair3D
open MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D
open MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D
open MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D
open MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D
open MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D

/-! ### Section 1: 2D explicit finite candidate list & zero-`Nat.find` reconstruction -/

section FiniteRecon2D

/-- Explicit integer range `[lo, hi]` as a `List ℤ` (zero `Finset.toList` choice). -/
def intRangeList (lo hi : ℤ) : List ℤ :=
  (List.range (hi - lo + 1).toNat).map fun n => lo + (n : ℤ)

theorem length_intRangeList (lo hi : ℤ) :
    (intRangeList lo hi).length = (hi - lo + 1).toNat := by
  simp [intRangeList]

theorem mem_intRangeList_of_bounds {lo hi v : ℤ} (h1 : lo ≤ v) (h2 : v ≤ hi) :
    v ∈ intRangeList lo hi := by
  have heq : lo + ((v - lo).toNat : ℤ) = v := by omega
  have hmem : ((v - lo).toNat : ℤ) ∈
      (do let a ← List.range (hi - lo + 1).toNat; pure (a : ℤ) : List ℤ) := by
    simp only [List.pure_def, List.bind_eq_flatMap, Int.ofNat_toNat, List.mem_flatMap,
      List.mem_range, Int.lt_toNat, Order.lt_add_one_iff, List.mem_cons, List.not_mem_nil,
      or_false]
    exact ⟨(v - lo).toNat, by omega, by omega⟩
  unfold intRangeList
  exact List.mem_map.mpr ⟨((v - lo).toNat : ℤ), hmem, heq⟩

/-- All lists of length `m` with entries drawn from `vs`. -/
def tableList (vs : List ℤ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | m + 1 => (tableList vs m).flatMap fun t => vs.map fun v => v :: t

theorem length_tableList (vs : List ℤ) (m : ℕ) :
    (tableList vs m).length = vs.length ^ m := by
  induction m with
  | zero => simp [tableList]
  | succ m ih =>
    simp only [tableList, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, ih, pow_succ]

theorem mem_tableList_of_forall {vs l : List ℤ} {m : ℕ}
    (hlen : l.length = m) (hmem : ∀ v ∈ l, v ∈ vs) : l ∈ tableList vs m := by
  induction l generalizing m with
  | nil =>
    cases hlen
    simp [tableList]
  | cons a t ih =>
    cases m with
    | zero => simp at hlen
    | succ m =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [tableList, List.mem_flatMap]
      refine ⟨t, ih hlen fun v hv => hmem v (List.mem_cons_of_mem a hv), ?_⟩
      rw [List.mem_map]
      exact ⟨a, hmem a List.mem_cons_self, rfl⟩

/-- Grid side count `⌈2 ρ₀ / h⌉₊`. -/
def gridSide2D (ρ₀ h : ℝ) : ℕ := ⌈2 * ρ₀ / h⌉₊

/-- Grid coordinates `(i, j)` in `[0, N]²` in deterministic list order. -/
def gridCoords2D (N : ℕ) : List (ℕ × ℕ) :=
  (List.range (N + 1)).product (List.range (N + 1))

theorem length_gridCoords2D (N : ℕ) : (gridCoords2D N).length = (N + 1) ^ 2 := by
  simp [gridCoords2D, List.product, List.length_flatMap, List.length_map, sq]

/-- Assemble a `Code` from flat real and imaginary value tables over `gridCoords2D N`. -/
def codeOfFlat (N : ℕ) (rL iL : List ℤ) : Code :=
  (((gridCoords2D N).zip rL).map fun p => ((p.1.1 : ℤ), (p.1.2 : ℤ), p.2),
   ((gridCoords2D N).zip iL).map fun p => ((p.1.1 : ℤ), (p.1.2 : ℤ), p.2))

private theorem zip_map_pair {α β : Type*} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map fun x => (x, f x) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem codeOfFlat_sampleValues (ρ₀ h e : ℝ) (N : ℕ) (r i : ℂ → ℝ) :
    codeOfFlat N
      ((gridCoords2D N).map fun ij => ⌊r (NoisyDataReconstruction2D.gridPt ρ₀ h ij.1 ij.2) / e⌋)
      ((gridCoords2D N).map fun ij => ⌊i (NoisyDataReconstruction2D.gridPt ρ₀ h ij.1 ij.2) / e⌋) =
    (sampleList ρ₀ h e N r, sampleList ρ₀ h e N i) := by
  unfold codeOfFlat sampleList gridCoords2D
  simp only [zip_map_pair, List.map_map]
  rfl

/-- Explicit real-value quantization levels covering `⌊[-M, M] / e⌋`. -/
def reValList2D (M e : ℝ) : List ℤ :=
  intRangeList (-(⌈M / e⌉₊ + 1 : ℤ)) (⌈M / e⌉₊ : ℤ)

/-- Explicit imaginary-value quantization levels covering `⌊[0, M] / e⌋`. -/
def imValList2D (M e : ℝ) : List ℤ :=
  intRangeList (0 : ℤ) (⌈M / e⌉₊ : ℤ)

theorem length_reValList2D (M e : ℝ) : (reValList2D M e).length = 2 * ⌈M / e⌉₊ + 2 := by
  rw [reValList2D, length_intRangeList]; omega

theorem length_imValList2D (M e : ℝ) : (imValList2D M e).length = ⌈M / e⌉₊ + 1 := by
  rw [imValList2D, length_intRangeList]; omega

/-- **Explicit finite candidate search list** (zero `Nat.find`, zero `Encodable.decode`). -/
def elemCodeList2D (N : ℕ) (M e : ℝ) : List Code :=
  let m := (N + 1) ^ 2
  (tableList (reValList2D M e) m).flatMap fun rL =>
    (tableList (imValList2D M e) m).map fun iL => codeOfFlat N rL iL

/-- Closed-form cardinality of `elemCodeList2D`. -/
def elemSearchCard2D (N : ℕ) (M e : ℝ) : ℕ :=
  ((2 * ⌈M / e⌉₊ + 2) * (⌈M / e⌉₊ + 1)) ^ ((N + 1) ^ 2)

theorem length_elemCodeList2D (N : ℕ) (M e : ℝ) :
    (elemCodeList2D N M e).length = elemSearchCard2D N M e := by
  simp only [elemCodeList2D, elemSearchCard2D, List.length_flatMap, List.length_map,
    List.map_const', List.sum_replicate, smul_eq_mul, length_tableList,
    length_reValList2D, length_imValList2D, mul_pow]

/-- Exact finite-budget search size for 2D reconstruction at noise level `δ`. -/
def elemReconBudget2D (k ρ ρ₀ : ℝ) (L M : ℝ≥0) (δ : ℝ) : ℕ :=
  elemSearchCard2D (gridSide2D ρ₀ (elemNetH2D k ρ L M δ)) M (elemNetStep2D k ρ M δ)

theorem floor_div_mem_reValList2D {M e x : ℝ} (he : 0 < e) (hx : |x| ≤ M) :
    ⌊x / e⌋ ∈ reValList2D M e := by
  rw [abs_le] at hx
  have hceil : M / e ≤ (⌈M / e⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : x / e ≤ (⌈M / e⌉₊ : ℝ) := (div_le_div_of_nonneg_right hx.2 he.le).trans hceil
  have h2 : -((⌈M / e⌉₊ : ℝ) + 1) ≤ x / e := by
    have := div_le_div_of_nonneg_right hx.1 he.le
    have : -M / e = -(M / e) := neg_div e M
    linarith
  have hi1 : ⌊x / e⌋ ≤ (⌈M / e⌉₊ : ℤ) :=
    Int.floor_le_iff.mpr (by push_cast; linarith)
  have hi2 : -(⌈M / e⌉₊ + 1 : ℤ) ≤ ⌊x / e⌋ := by
    have hlt := Int.lt_floor_add_one (x / e)
    have hlt' : (-(⌈M / e⌉₊ + 1 : ℤ) : ℝ) < (⌊x / e⌋ : ℝ) + 1 := by
      push_cast; linarith
    have : -(⌈M / e⌉₊ + 1 : ℤ) < ⌊x / e⌋ + 1 := by exact_mod_cast hlt'
    omega
  exact mem_intRangeList_of_bounds hi2 hi1

theorem floor_div_mem_imValList2D {M e x : ℝ} (he : 0 < e) (h0 : 0 ≤ x) (hx : x ≤ M) :
    ⌊x / e⌋ ∈ imValList2D M e := by
  have hceil : M / e ≤ (⌈M / e⌉₊ : ℝ) := Nat.le_ceil _
  have hi1 : ⌊x / e⌋ ≤ (⌈M / e⌉₊ : ℤ) :=
    Int.floor_le_iff.mpr (by push_cast; linarith [div_le_div_of_nonneg_right hx he.le])
  have hi2 : (0 : ℤ) ≤ ⌊x / e⌋ := Int.floor_nonneg.mpr (div_nonneg h0 he.le)
  exact mem_intRangeList_of_bounds hi2 hi1

theorem sampleCode_mem_elemCodeList2D {ρ₀ h e : ℝ} {M : ℝ≥0} (he : 0 < e)
    {η : ℂ → ℂ} (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) :
    (sampleList ρ₀ h e (gridSide2D ρ₀ h) (fun z => (η z).re),
     sampleList ρ₀ h e (gridSide2D ρ₀ h) (fun z => (η z).im)) ∈
      elemCodeList2D (gridSide2D ρ₀ h) M e := by
  set N := gridSide2D ρ₀ h
  set rL := (gridCoords2D N).map fun ij =>
    ⌊(η (NoisyDataReconstruction2D.gridPt ρ₀ h ij.1 ij.2)).re / e⌋
  set iL := (gridCoords2D N).map fun ij =>
    ⌊(η (NoisyDataReconstruction2D.gridPt ρ₀ h ij.1 ij.2)).im / e⌋
  have heq := codeOfFlat_sampleValues ρ₀ h e N (fun z => (η z).re) (fun z => (η z).im)
  rw [← heq, elemCodeList2D, List.mem_flatMap]
  refine ⟨rL, mem_tableList_of_forall (by simp [rL, length_gridCoords2D]) ?_, ?_⟩
  · intro v hv
    rw [List.mem_map] at hv
    obtain ⟨ij, -, rfl⟩ := hv
    exact floor_div_mem_reValList2D he ((Complex.abs_re_le_norm _).trans (hM _))
  · rw [List.mem_map]
    refine ⟨iL, mem_tableList_of_forall (by simp [iL, length_gridCoords2D]) ?_, rfl⟩
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨ij, -, rfl⟩ := hv
    exact floor_div_mem_imValList2D he (hp _)
      ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (hM _)))

open Classical in
/-- Deterministic finite-budget candidate search: returns the first code in `elemCodeList2D`
satisfying `P`, or `0` if none fits (zero `Nat.find`, zero `Encodable.decode`). -/
def finitePick2D (k ρ ρ₀ : ℝ) (L M : ℝ≥0) (δ : ℝ) (P : Code → Prop) : ℂ → ℂ :=
  let h := elemNetH2D k ρ L M δ
  let e := elemNetStep2D k ρ M δ
  match (elemCodeList2D (gridSide2D ρ₀ h) M e).find? (fun c => decide (P c)) with
  | some c => candidate L M ρ₀ h e c
  | none => fun _ => 0

open Classical in
/-- **Zero-`Nat.find` 2D full-aperture reconstruction** over `elemReconBudget2D` candidates. -/
def elemFiniteRecon2D {k : ℝ} (hk : 0 < k) (ρ ρ₀ : ℝ) (L M : ℝ≥0) (δ : ℝ)
    (A : R2 → R2 → ℂ) : ℂ → ℂ :=
  finitePick2D k ρ ρ₀ L M δ fun c =>
    FitsAll hk ρ A (2 * δ) (candidate L M ρ₀ (elemNetH2D k ρ L M δ) (elemNetStep2D k ρ M δ) c)

open Classical in
/-- **Zero-`Nat.find` 2D limited-aperture (two arcs) reconstruction** over `elemReconBudget2D`. -/
def elemFiniteRecon2DArcs {k : ℝ} (hk : 0 < k) (ρ ρ₀ : ℝ) (L M : ℝ≥0)
    (p p' : R2) (ε ε' δ : ℝ) (A : R2 → R2 → ℂ) : ℂ → ℂ :=
  finitePick2D k ρ ρ₀ L M δ fun c =>
    FitsArcs hk ρ p p' ε ε' A (2 * δ)
      (candidate L M ρ₀ (elemNetH2D k ρ L M δ) (elemNetStep2D k ρ M δ) c)

private theorem finitePick2D_spec {k ρ ρ₀ : ℝ} {L M : ℝ≥0} {δ : ℝ} {P : Code → Prop}
    (hex : ∃ c ∈ elemCodeList2D (gridSide2D ρ₀ (elemNetH2D k ρ L M δ)) M
      (elemNetStep2D k ρ M δ), P c) :
    ∃ c ∈ elemCodeList2D (gridSide2D ρ₀ (elemNetH2D k ρ L M δ)) M (elemNetStep2D k ρ M δ),
      P c ∧ finitePick2D k ρ ρ₀ L M δ P =
        candidate L M ρ₀ (elemNetH2D k ρ L M δ) (elemNetStep2D k ρ M δ) c := by
  classical
  set l := elemCodeList2D (gridSide2D ρ₀ (elemNetH2D k ρ L M δ)) M (elemNetStep2D k ρ M δ)
  cases h : l.find? (fun c => decide (P c)) with
  | none =>
    obtain ⟨c, hc, hPc⟩ := hex
    have := List.find?_eq_none.mp h c hc
    simp [hPc] at this
  | some c =>
    have hmem : c ∈ l := List.mem_of_find?_eq_some h
    have hdec : (fun c => decide (P c)) c = true := List.find?_some (p := fun c => decide (P c)) h
    have hPc : P c := of_decide_eq_true hdec
    refine ⟨c, hmem, hPc, ?_⟩
    unfold finitePick2D
    change (match l.find? (fun c => decide (P c)) with
      | some c => candidate L M ρ₀ (elemNetH2D k ρ L M δ) (elemNetStep2D k ρ M δ) c
      | none => fun _ => 0) = _
    rw [h]

private theorem exists_code_mem_fits {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hρ₀ : ρ₀ < ρ)
    (L M : ℝ≥0) {η : ℂ → ℂ} (hη : IsLipc ρ₀ η) (hL : LipschitzWith L η)
    (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) {δ : ℝ} (hδ : 0 < δ)
    (Q : R2 → R2 → Prop) {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ', Q θ θ' → ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ∃ c ∈ elemCodeList2D (gridSide2D ρ₀ (elemNetH2D k ρ L M δ)) M (elemNetStep2D k ρ M δ),
      ∀ θ θ', Q θ θ' →
        ‖ffData2D hk ρ
          (candidate L M ρ₀ (elemNetH2D k ρ L M δ) (elemNetStep2D k ρ M δ) c) θ θ' -
            A θ θ'‖ ≤ 2 * δ := by
  let s := elemNetStep2D k ρ M δ
  let hh := elemNetH2D k ρ L M δ
  let c : Code := (sampleList ρ₀ hh s (gridSide2D ρ₀ hh) fun z => (η z).re,
                   sampleList ρ₀ hh s (gridSide2D ρ₀ hh) fun z => (η z).im)
  have hcmem : c ∈ elemCodeList2D (gridSide2D ρ₀ hh) M s :=
    sampleCode_mem_elemCodeList2D (elemNetStep2D_pos hk hρ M.2 hδ) hM hp
  have hc_approx : ∀ z, ‖candidate L M ρ₀ hh s c z - η z‖ ≤ 2 * (s + 4 * L * hh) := by
    intro z
    have hcap : ‖η z‖ ≤ capM L M ρ₀ z := le_min (hM z) (norm_le_of_isLipc hη hL z)
    have hre : |(η z).re| ≤ capM L M ρ₀ z := (Complex.abs_re_le_norm _).trans hcap
    have him : (η z).im ≤ capM L M ρ₀ z :=
      (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hcap)
    rcases le_or_gt ρ₀ ‖z‖ with hz | hz
    · rw [candidate_eq_zero (L := (L : ℝ)) (M := (M : ℝ)) (h := hh) (e := s) L.2 M.2 c hz,
        hη.eq_zero_of_notMem (by simpa using hz), sub_zero, norm_zero]
      have hs0 : 0 ≤ s := (elemNetStep2D_pos hk hρ M.2 hδ).le
      have hh0 : 0 ≤ hh := (elemNetH2D_pos hk hρ L.2 M.2 hδ).le
      exact mul_nonneg zero_le_two (add_nonneg hs0 (mul_nonneg (mul_nonneg (by norm_num) L.2) hh0))
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, candidate]
    have hrM : ∀ w, |(η w).re| ≤ (M : ℝ) := fun w => (Complex.abs_re_le_norm _).trans (hM w)
    have hiM : ∀ w, |(η w).im| ≤ (M : ℝ) := fun w => (Complex.abs_im_le_norm _).trans (hM w)
    have e1 := (abs_clampS_sub_le (abs_le.mp hre).1 (abs_le.mp hre).2).trans
      (abs_mcMin_sub_le (elemNetH2D_pos hk hρ L.coe_nonneg M.coe_nonneg hδ)
        (elemNetStep2D_pos hk hρ M.coe_nonneg hδ) L.coe_nonneg (lipR_re_comp hL) hrM hz)
    have e2 := (abs_clampP_sub_le (hp z) him).trans
      (abs_mcMin_sub_le (elemNetH2D_pos hk hρ L.coe_nonneg M.coe_nonneg hδ)
        (elemNetStep2D_pos hk hρ M.coe_nonneg hδ) L.coe_nonneg (lipR_im_comp hL) hiM hz)
    change |candRe L M ρ₀ hh s c.1 z - (η z).re| + |candIm L M ρ₀ hh s c.2 z - (η z).im| ≤ _
    unfold candRe candIm
    dsimp only [c, hh, s, gridSide2D]
    exact (add_le_add e1 e2).trans_eq (by ring)
  have hηρ : IsLipc ρ η :=
    ⟨hη.lipschitz, hη.hasCompactSupport, hη.tsupport_subset.trans (ball_subset_ball hρ₀.le)⟩
  have hM2 : ∀ z, ‖η z‖ ≤ ((2 * M : ℝ≥0) : ℝ) := fun z => by
    have := hM z; push_cast; linarith [M.2]
  refine ⟨c, hcmem, fun θ θ' hQ => ?_⟩
  have hfwd := norm_ffData2D_sub_le_elemFwd hk hρ
    (isBddc_of_isLipc (isLipc_candidate M.2 hρ₀ c)) (isBddc_of_isLipc hηρ)
    (2 * M) (norm_candidate_le L.2 M.2 c) hM2 (candidate_im_nonneg c) hp
    (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (elemNetStep2D_pos hk hρ M.2 hδ).le)
    (fun z => (hc_approx z).trans (elemNet_err_le hk hρ L M hδ)) θ θ'
  have hstep : elemFwdConst2D k ρ (2 * M) * (Real.sqrt Real.pi * ρ * (4 * s)) ≤ δ := by
    have hmul := elemFwdSup2D_mul_step_le hk hρ M hδ
    unfold elemFwdSup2D at hmul
    linarith
  calc ‖ffData2D hk ρ (candidate L M ρ₀ hh s c) θ θ' - A θ θ'‖
      ≤ ‖ffData2D hk ρ (candidate L M ρ₀ hh s c) θ θ' - ffData2D hk ρ η θ θ'‖ +
          ‖ffData2D hk ρ η θ θ' - A θ θ'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ + δ := add_le_add (hfwd.trans (by simpa [NNReal.coe_mul, NNReal.coe_ofNat] using hstep))
          (by rw [norm_sub_rev]; exact hA θ θ' hQ)
    _ = 2 * δ := by ring

/-- **Zero-`Nat.find` 2D full-aperture reconstruction** with explicit budget `elemReconBudget2D`. -/
theorem integral_norm_sq_elemFiniteRecon2D_sub_le {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {η : ℂ → ℂ} (hη : IsLipc ρ₀ η) (hL : LipschitzWith L η)
    (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) {δ : ℝ} (hδ : 0 < δ)
    (hlevel : 3 * δ ≤ elemNoiseLevel2D k ρ (2 * M)) {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ∫ z, ‖elemFiniteRecon2D hk ρ ρ₀ L M δ A z - η z‖ ^ 2 ≤
      elemStabilityConst2D k ρ (2 * L) (2 * M) * (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  obtain ⟨c₀, hc₀, hfit₀⟩ := exists_code_mem_fits hk hρ hρ₀ L M hη hL hM hp hδ
    (fun θ θ' => ‖θ‖ = 1 ∧ ‖θ'‖ = 1) fun θ θ' hP => hA θ θ' hP.1 hP.2
  obtain ⟨c, -, hfit, hrec⟩ := finitePick2D_spec
    (k := k) (ρ := ρ) (ρ₀ := ρ₀) (L := L) (M := M) (δ := δ)
    (P := fun c => FitsAll hk ρ A (2 * δ)
      (candidate L M ρ₀ (elemNetH2D k ρ L M δ) (elemNetStep2D k ρ M δ) c))
    ⟨c₀, hc₀, fun θ θ' hθ hθ' => hfit₀ θ θ' ⟨hθ, hθ'⟩⟩
  change ∫ z, ‖finitePick2D k ρ ρ₀ L M δ _ z - η z‖ ^ 2 ≤ _
  rw [hrec]
  have hηρ : IsLipc ρ η :=
    ⟨hη.lipschitz, hη.hasCompactSupport, hη.tsupport_subset.trans (ball_subset_ball hρ₀.le)⟩
  have hM2 : ∀ z, ‖η z‖ ≤ ((2 * M : ℝ≥0) : ℝ) := fun z => by
    have := hM z; push_cast; linarith [M.2]
  have hdata : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      ‖ffData2D hk ρ (candidate L M ρ₀ (elemNetH2D k ρ L M δ) (elemNetStep2D k ρ M δ) c) θ θ' -
        ffData2D hk ρ η θ θ'‖ ≤ 3 * δ := by
    intro θ θ' hθ hθ'
    calc _ ≤ ‖ffData2D hk ρ (candidate L M ρ₀ (elemNetH2D k ρ L M δ)
                (elemNetStep2D k ρ M δ) c) θ θ' - A θ θ'‖ +
              ‖A θ θ' - ffData2D hk ρ η θ θ'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * δ + δ := add_le_add (hfit θ θ' hθ hθ') (hA θ θ' hθ hθ')
      _ = 3 * δ := by ring
  have hmain := integral_norm_sq_sub_le_log_rate_elementary hk hρ (2 * L) (2 * M)
    (η₁ := candidate L M ρ₀ (elemNetH2D k ρ L M δ) (elemNetStep2D k ρ M δ) c)
    (isLipc_candidate M.2 hρ₀ c) hηρ (lipschitzWith_candidate c)
    (hL.weaken (le_mul_of_one_le_left zero_le (by norm_num)))
    (norm_candidate_le L.2 M.2 c) hM2 (candidate_im_nonneg c) hp (by positivity : 0 < 3 * δ)
    (by simpa [NNReal.coe_mul, NNReal.coe_ofNat] using hlevel) hdata
  simpa [NNReal.coe_mul, NNReal.coe_ofNat] using hmain

/-- **Zero-`Nat.find` 2D limited-aperture (two arcs) reconstruction** with explicit budget
`elemReconBudget2D`. -/
theorem integral_norm_sq_elemFiniteRecon2DArcs_sub_le {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {η : ℂ → ℂ} (hη : IsLipc ρ₀ η) (hL : LipschitzWith L η)
    (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) {p p' : R2} (hpn : ‖p‖ = 1)
    (hpn' : ‖p'‖ = 1) {ε ε' δ : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ)
    (hlevel : 3 * δ ≤ elemArcNoiseLevel2D k ρ (2 * M) ε ε') {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ∫ z, ‖elemFiniteRecon2DArcs hk ρ ρ₀ L M p p' ε ε' δ A z - η z‖ ^ 2 ≤
      elemArcStabilityConst2D k ρ (2 * L) (2 * M) ε ε' *
        (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  obtain ⟨c₀, hc₀, hfit₀⟩ := exists_code_mem_fits hk hρ hρ₀ L M hη hL hM hp hδ
    (fun θ θ' => ‖θ‖ = 1 ∧ ‖θ'‖ = 1 ∧ dist θ p < ε ∧ dist θ' p' < ε')
    fun θ θ' hP => hA θ θ' hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  obtain ⟨c, -, hfit, hrec⟩ := finitePick2D_spec
    (k := k) (ρ := ρ) (ρ₀ := ρ₀) (L := L) (M := M) (δ := δ)
    (P := fun c => FitsArcs hk ρ p p' ε ε' A (2 * δ)
      (candidate L M ρ₀ (elemNetH2D k ρ L M δ) (elemNetStep2D k ρ M δ) c))
    ⟨c₀, hc₀, fun θ θ' hθ hθ' h1 h2 => hfit₀ θ θ' ⟨hθ, hθ', h1, h2⟩⟩
  change ∫ z, ‖finitePick2D k ρ ρ₀ L M δ _ z - η z‖ ^ 2 ≤ _
  rw [hrec]
  have hηρ : IsLipc ρ η :=
    ⟨hη.lipschitz, hη.hasCompactSupport, hη.tsupport_subset.trans (ball_subset_ball hρ₀.le)⟩
  have hM2 : ∀ z, ‖η z‖ ≤ ((2 * M : ℝ≥0) : ℝ) := fun z => by
    have := hM z; push_cast; linarith [M.2]
  have hdata : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖ffData2D hk ρ (candidate L M ρ₀ (elemNetH2D k ρ L M δ) (elemNetStep2D k ρ M δ) c) θ θ' -
        ffData2D hk ρ η θ θ'‖ ≤ 3 * δ := by
    intro θ θ' hθ hθ' h1 h2
    calc _ ≤ ‖ffData2D hk ρ (candidate L M ρ₀ (elemNetH2D k ρ L M δ)
                (elemNetStep2D k ρ M δ) c) θ θ' - A θ θ'‖ +
              ‖A θ θ' - ffData2D hk ρ η θ θ'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * δ + δ := add_le_add (hfit θ θ' hθ hθ' h1 h2) (hA θ θ' hθ hθ' h1 h2)
      _ = 3 * δ := by ring
  have hmain := integral_norm_sq_sub_le_log_of_arcs_elementary hk hρ (2 * L) (2 * M)
    (η₁ := candidate L M ρ₀ (elemNetH2D k ρ L M δ) (elemNetStep2D k ρ M δ) c)
    (isLipc_candidate M.2 hρ₀ c) hηρ (lipschitzWith_candidate c)
    (hL.weaken (le_mul_of_one_le_left zero_le (by norm_num)))
    (norm_candidate_le L.2 M.2 c) hM2 (candidate_im_nonneg c) hp hpn hpn' hε hε'
    (by positivity : 0 < 3 * δ) (by simpa [NNReal.coe_mul, NNReal.coe_ofNat] using hlevel) hdata
  simpa [NNReal.coe_mul, NNReal.coe_ofNat] using hmain

end FiniteRecon2D

/-! ### Section 2: 3D choice-free cap continuation explicit mode/sample/net complexity -/

section CapComplexity3D

/-- Exact cardinality of `MonoIdx N = Σ n : Fin N, (Fin n → Fin 3)`. -/
theorem card_monoIdx_eq (N : ℕ) :
    Fintype.card (MonoIdx N) = ∑ n : Fin N, 3 ^ (n : ℕ) := by
  simp [MonoIdx, Fintype.card_sigma, Fintype.card_pi]

/-- Simple closed-form upper bound `Fintype.card (MonoIdx N) ≤ 3 ^ N`. -/
theorem card_monoIdx_le (N : ℕ) : Fintype.card (MonoIdx N) ≤ 3 ^ N := by
  rw [card_monoIdx_eq]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin N, 3 ^ (i.castSucc : ℕ) = ∑ i : Fin N, 3 ^ (i : ℕ) := rfl
    rw [h1]
    simp only [Fin.val_last]
    have : 3 ^ N + 3 ^ N ≤ 3 ^ (N + 1) := by rw [pow_succ]; omega
    omega

/-- Explicit upper bound on the number of sample points in one cap: `(2n + 1)³`. -/
theorem card_capIdx_le (p : R3) (ε h : ℝ) (n : ℕ) :
    (capIdx p ε h n).card ≤ (2 * n + 1) ^ 3 := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset]
  have hcard : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
    rw [Int.card_Icc]; omega
  simp [hcard]

/-- Explicit upper bound on the cap-pair sample count `|C₁ × C₂| ≤ (2n + 1)⁶`. -/
theorem card_capIdx_prod_le (p₁ p₂ : R3) (ε₁ ε₂ h : ℝ) (n : ℕ) :
    (capIdx p₁ ε₁ h n ×ˢ capIdx p₂ ε₂ h n).card ≤ (2 * n + 1) ^ 6 := by
  rw [Finset.card_product]
  calc (capIdx p₁ ε₁ h n).card * (capIdx p₂ ε₂ h n).card
      ≤ (2 * n + 1) ^ 3 * (2 * n + 1) ^ 3 :=
        Nat.mul_le_mul (card_capIdx_le p₁ ε₁ h n) (card_capIdx_le p₂ ε₂ h n)
    _ = (2 * n + 1) ^ 6 := by ring

/-- Explicit upper bound on the coefficient net size: `(2m + 1) ^ (2 · 3 ^ (2N))`. -/
theorem card_coeffNet_le (N m : ℕ) :
    (coeffNet N m).card ≤ (2 * m + 1) ^ (2 * 3 ^ (2 * N)) := by
  unfold coeffNet
  rw [Fintype.card_piFinset]
  have hbox : (Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).card = (2 * m + 1) ^ 2 := by
    rw [Finset.card_product, Int.card_Icc]
    have : (m + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
    rw [this, sq]
  simp only [Finset.prod_const, Finset.card_univ, hbox, ← pow_mul, Fintype.card_prod]
  have hm := card_monoIdx_le N
  have hexp : 2 * (Fintype.card (MonoIdx N) * Fintype.card (MonoIdx N)) ≤ 2 * 3 ^ (2 * N) := by
    have : Fintype.card (MonoIdx N) * Fintype.card (MonoIdx N) ≤ 3 ^ N * 3 ^ N :=
      Nat.mul_le_mul hm hm
    rw [← pow_add, show N + N = 2 * N by ring] at this
    omega
  exact Nat.pow_le_pow_right (by omega) hexp

/-- Closed-form sample budget for `capParams k hR M ε₁ ε₂ δ`. -/
def capSampleBudget3D (ε₁ ε₂ δ : ℝ) : ℕ :=
  (2 * (⌈(schedStep ε₁ ε₂ δ)⁻¹⌉₊ + 1) + 1) ^ 6

/-- Closed-form candidate-net budget for `capParams k hR M ε₁ ε₂ δ`. -/
def capNetBudget3D (k : ℝ) {R : ℝ} (hR : 0 < R) (M δ : ℝ) : ℕ :=
  (2 * ⌈coeffBound k hR M / δ⌉₊ + 1) ^ (2 * 3 ^ (2 * schedDeg k R δ))

theorem card_capParams_samples_le (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) (p₁ p₂ : R3)
    (ε₁ ε₂ δ : ℝ) :
    let P := capParams k hR M ε₁ ε₂ δ
    (capIdx p₁ ε₁ P.h P.n ×ˢ capIdx p₂ ε₂ P.h P.n).card ≤ capSampleBudget3D ε₁ ε₂ δ :=
  card_capIdx_prod_le p₁ p₂ ε₁ ε₂ _ _

theorem card_capParams_net_le (k : ℝ) {R : ℝ} (hR : 0 < R) (M ε₁ ε₂ δ : ℝ) :
    let P := capParams k hR M ε₁ ε₂ δ
    (coeffNet P.N P.m).card ≤ capNetBudget3D k hR M δ :=
  card_coeffNet_le _ _

end CapComplexity3D

/-! ### Section 3: 3D choice-free grid reconstruction explicit `elemGridSize3D` -/

section GridComplexity3D

/-- Elementary `1/2`-Hölder bound for `Real.sqrt` valid for ALL `a, b : ℝ`. -/
theorem abs_sqrt_sub_sqrt_le (a b : ℝ) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have haux : ∀ x y : ℝ, y ≤ x → Real.sqrt x - Real.sqrt y ≤ Real.sqrt (x - y) := by
    intro x y hyx
    rcases le_or_gt x 0 with hx | hx
    · rw [Real.sqrt_eq_zero'.mpr hx, Real.sqrt_eq_zero'.mpr (hyx.trans hx), sub_self]
      exact Real.sqrt_nonneg _
    · rcases le_or_gt y 0 with hy | hy
      · rw [Real.sqrt_eq_zero'.mpr hy, sub_zero]
        exact Real.sqrt_le_sqrt (by linarith)
      · have hnn : 0 ≤ Real.sqrt x - Real.sqrt y := sub_nonneg.mpr (Real.sqrt_le_sqrt hyx)
        refine (Real.le_sqrt hnn (by linarith)).mpr ?_
        have h1 : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
        have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
        have h3 : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
        have hxy : y ≤ Real.sqrt x * Real.sqrt y := by nlinarith [Real.sqrt_nonneg y]
        nlinarith
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact haux a b h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt h)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact haux b a h

/-- Elementary Lipschitz bound for `Complex.exp` on the segment `[w₁, w₂]`. -/
theorem norm_complex_exp_sub_exp_le (w₁ w₂ : ℂ) :
    ‖Complex.exp w₁ - Complex.exp w₂‖ ≤ Real.exp (max w₁.re w₂.re) * ‖w₁ - w₂‖ := by
  have hseg : Convex ℝ {z : ℂ | z.re ≤ max w₁.re w₂.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    calc a * x.re + b * y.re
        ≤ a * max w₁.re w₂.re + b * max w₁.re w₂.re := add_le_add h1 h2
      _ = (a + b) * max w₁.re w₂.re := by ring
      _ = max w₁.re w₂.re := by rw [hab, one_mul]
  have hbound : ∀ z ∈ {z : ℂ | z.re ≤ max w₁.re w₂.re},
      ‖Complex.exp z‖ ≤ Real.exp (max w₁.re w₂.re) := by
    intro z hz
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr hz
  exact hseg.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    hbound (le_max_right w₁.re w₂.re) (le_max_left w₁.re w₂.re)

/-- Pointwise bound on `cgoPlaneWave (negVec (faceVec k σ ξ))` for `‖ξ‖ ≤ Ξ`, `‖x‖ ≤ R`. -/
theorem norm_cgoPlaneWave_negFaceVec_le_ball {k R Ξ : ℝ} (_hR : 0 ≤ R) (σ : R3 ≃ₗᵢ[ℝ] R3)
    {ξ : R2} (hξ : ‖ξ‖ ≤ Ξ) {x : R3} (hx : ‖x‖ ≤ R) :
    ‖cgoPlaneWave (negVec (faceVec k σ ξ)) x‖ ≤ Real.exp (2 * Real.pi * Ξ * R) := by
  unfold cgoPlaneWave evalR
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (Complex.I * ((⟪(negVec (faceVec k σ ξ)).re, x⟫ : ℂ) +
      Complex.I * (⟪(negVec (faceVec k σ ξ)).im, x⟫ : ℂ))).re =
      -⟪(negVec (faceVec k σ ξ)).im, x⟫ := by
    simp [Complex.mul_re, Complex.add_im, Complex.mul_im]
  rw [hre]
  calc -⟪(negVec (faceVec k σ ξ)).im, x⟫
      ≤ ‖(negVec (faceVec k σ ξ)).im‖ * ‖x‖ :=
        (le_abs_self _).trans (by rw [abs_neg]; exact abs_real_inner_le_norm _ _)
    _ = |(rate0 k ξ).re| * ‖x‖ := by
        congr 1
        simp only [negVec, faceVec, norm_neg, LinearIsometryEquiv.norm_map]
        have hsq := norm_lift3_sq 0 (-(rate0 k ξ).re)
        rw [norm_zero, zero_pow two_ne_zero, zero_add] at hsq
        rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs, abs_neg]
    _ = Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) * ‖x‖ := by
        rw [rate0_re, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ (2 * Real.pi * Ξ) * R := by
        have h1 := sqrt_le_of_mem_ball (k := k) hξ
        have h2 : 0 ≤ Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) := Real.sqrt_nonneg _
        exact mul_le_mul h1 hx (norm_nonneg x) (by linarith)

/-- `L²(X)` norm bound on `cgoPlaneWaveL2 ζ`. -/
theorem norm_cgoPlaneWaveL2_le_exp {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (_hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (ζ : ComplexVec3) :
    ‖cgoPlaneWaveL2 ζ hX hXsub‖ ≤ sqrtVol X * Real.exp (‖ζ.im‖ * R) :=
  norm_cgoPlaneWaveL2_le hX hXsub ζ

/-- Explicit `1/2`-Hölder modulus of `ξ ↦ cgoPlaneWaveL2 (negVec (faceVec k σ ξ))` on `B_Ξ`. -/
theorem norm_cgoPlaneWaveL2_negFaceVec_sub_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3)
    {Ξ : ℝ} (hΞ : 0 < Ξ) {ξ₁ ξ₂ : R2}
    (hξ₁ : ξ₁ ∈ closedBall (0 : R2) Ξ) (hξ₂ : ξ₂ ∈ closedBall (0 : R2) Ξ) :
    ‖cgoPlaneWaveL2 (negVec (faceVec k σ ξ₁)) hX hXsub -
        cgoPlaneWaveL2 (negVec (faceVec k σ ξ₂)) hX hXsub‖ ≤
      sqrtVol X * Real.exp (2 * Real.pi * Ξ * R) * R *
        (6 * Real.pi * Real.sqrt (2 * Ξ)) * Real.sqrt ‖ξ₁ - ξ₂‖ := by
  have := NovikovVolumeEquation3D.isFiniteMeasure_restrict_X hXsub
  have h1 : ‖ξ₁‖ ≤ Ξ := by simpa [mem_closedBall, dist_zero_right] using hξ₁
  have h2 : ‖ξ₂‖ ≤ Ξ := by simpa [mem_closedBall, dist_zero_right] using hξ₂
  have hd : ‖ξ₁ - ξ₂‖ ≤ 2 * Ξ := (norm_sub_le _ _).trans (by linarith)
  have hsq_diff : |4 * Real.pi ^ 2 * ‖ξ₁‖ ^ 2 - 4 * Real.pi ^ 2 * ‖ξ₂‖ ^ 2| ≤
      8 * Real.pi ^ 2 * Ξ * ‖ξ₁ - ξ₂‖ := by
    have hfac : 4 * Real.pi ^ 2 * ‖ξ₁‖ ^ 2 - 4 * Real.pi ^ 2 * ‖ξ₂‖ ^ 2 =
        4 * Real.pi ^ 2 * (‖ξ₁‖ + ‖ξ₂‖) * (‖ξ₁‖ - ‖ξ₂‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
    have htri : |‖ξ₁‖ - ‖ξ₂‖| ≤ ‖ξ₁ - ξ₂‖ := abs_norm_sub_norm_le _ _
    have hsum : ‖ξ₁‖ + ‖ξ₂‖ ≤ 2 * Ξ := by linarith
    calc 4 * Real.pi ^ 2 * (‖ξ₁‖ + ‖ξ₂‖) * |‖ξ₁‖ - ‖ξ₂‖|
        ≤ 4 * Real.pi ^ 2 * (2 * Ξ) * ‖ξ₁ - ξ₂‖ := by gcongr
      _ = 8 * Real.pi ^ 2 * Ξ * ‖ξ₁ - ξ₂‖ := by ring
  have hre_diff : |(rate0 k ξ₁).re - (rate0 k ξ₂).re| ≤
      Real.sqrt (8 * Real.pi ^ 2 * Ξ * ‖ξ₁ - ξ₂‖) := by
    rw [rate0_re, rate0_re]
    refine (abs_sqrt_sub_sqrt_le _ _).trans (Real.sqrt_le_sqrt ?_)
    have heq : (4 * Real.pi ^ 2 * ‖ξ₁‖ ^ 2 - k ^ 2) - (4 * Real.pi ^ 2 * ‖ξ₂‖ ^ 2 - k ^ 2) =
        4 * Real.pi ^ 2 * ‖ξ₁‖ ^ 2 - 4 * Real.pi ^ 2 * ‖ξ₂‖ ^ 2 := by ring
    rwa [heq]
  have him_diff : |(rate0 k ξ₁).im - (rate0 k ξ₂).im| ≤
      Real.sqrt (8 * Real.pi ^ 2 * Ξ * ‖ξ₁ - ξ₂‖) := by
    rw [rate0_im, rate0_im, show -Real.sqrt (k ^ 2 - 4 * Real.pi ^ 2 * ‖ξ₁‖ ^ 2) -
        -Real.sqrt (k ^ 2 - 4 * Real.pi ^ 2 * ‖ξ₂‖ ^ 2) =
        -(Real.sqrt (k ^ 2 - 4 * Real.pi ^ 2 * ‖ξ₁‖ ^ 2) -
          Real.sqrt (k ^ 2 - 4 * Real.pi ^ 2 * ‖ξ₂‖ ^ 2)) by ring, abs_neg]
    refine (abs_sqrt_sub_sqrt_le _ _).trans (Real.sqrt_le_sqrt ?_)
    have heq : (k ^ 2 - 4 * Real.pi ^ 2 * ‖ξ₁‖ ^ 2) - (k ^ 2 - 4 * Real.pi ^ 2 * ‖ξ₂‖ ^ 2) =
        -(4 * Real.pi ^ 2 * ‖ξ₁‖ ^ 2 - 4 * Real.pi ^ 2 * ‖ξ₂‖ ^ 2) := by ring
    rwa [heq, abs_neg]
  have hsq_bound : 2 * Real.pi * ‖ξ₁ - ξ₂‖ + 2 * Real.sqrt (8 * Real.pi ^ 2 * Ξ * ‖ξ₁ - ξ₂‖) ≤
      6 * Real.pi * Real.sqrt (2 * Ξ) * Real.sqrt ‖ξ₁ - ξ₂‖ := by
    have hπ := Real.pi_pos
    have h8 : Real.sqrt (8 * Real.pi ^ 2 * Ξ * ‖ξ₁ - ξ₂‖) =
        2 * Real.pi * Real.sqrt (2 * Ξ) * Real.sqrt ‖ξ₁ - ξ₂‖ := by
      have heq : 8 * Real.pi ^ 2 * Ξ * ‖ξ₁ - ξ₂‖ =
          (2 * Real.pi) ^ 2 * (2 * Ξ) * ‖ξ₁ - ξ₂‖ := by ring
      rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have hlin : ‖ξ₁ - ξ₂‖ ≤ Real.sqrt (2 * Ξ) * Real.sqrt ‖ξ₁ - ξ₂‖ := by
      rw [← Real.sqrt_mul (by positivity)]
      calc ‖ξ₁ - ξ₂‖ = Real.sqrt (‖ξ₁ - ξ₂‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (2 * Ξ * ‖ξ₁ - ξ₂‖) :=
            Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (ξ₁ - ξ₂)])
    rw [h8]
    nlinarith
  have hμ_re : ‖(negVec (faceVec k σ ξ₁)).re - (negVec (faceVec k σ ξ₂)).re‖ ≤
      2 * Real.pi * ‖ξ₁ - ξ₂‖ + |(rate0 k ξ₁).im - (rate0 k ξ₂).im| := by
    simp only [negVec, faceVec]
    rw [show -σ.symm (lift3 (-(2 * Real.pi) • ξ₁) (rate0 k ξ₁).im) -
        -σ.symm (lift3 (-(2 * Real.pi) • ξ₂) (rate0 k ξ₂).im) =
        -σ.symm (lift3 (-(2 * Real.pi) • ξ₁) (rate0 k ξ₁).im -
          lift3 (-(2 * Real.pi) • ξ₂) (rate0 k ξ₂).im) by rw [map_sub]; abel,
      norm_neg, LinearIsometryEquiv.norm_map]
    have hsub : lift3 (-(2 * Real.pi) • ξ₁) (rate0 k ξ₁).im -
        lift3 (-(2 * Real.pi) • ξ₂) (rate0 k ξ₂).im =
        lift3 (-(2 * Real.pi) • (ξ₁ - ξ₂)) ((rate0 k ξ₁).im - (rate0 k ξ₂).im) := by
      ext m; fin_cases m <;> simp [lift3] <;> ring
    rw [hsub]
    have hsq : ‖lift3 (-(2 * Real.pi) • (ξ₁ - ξ₂)) ((rate0 k ξ₁).im - (rate0 k ξ₂).im)‖ ≤
        ‖-(2 * Real.pi) • (ξ₁ - ξ₂)‖ + |(rate0 k ξ₁).im - (rate0 k ξ₂).im| := by
      have hpos : 0 ≤ ‖-(2 * Real.pi) • (ξ₁ - ξ₂)‖ + |(rate0 k ξ₁).im - (rate0 k ξ₂).im| := by
        positivity
      rw [← Real.sqrt_sq (norm_nonneg _), norm_lift3_sq]
      refine Real.sqrt_le_iff.mpr ⟨hpos, ?_⟩
      have hsq_abs : ((rate0 k ξ₁).im - (rate0 k ξ₂).im) ^ 2 =
          |(rate0 k ξ₁).im - (rate0 k ξ₂).im| ^ 2 := (sq_abs _).symm
      rw [hsq_abs]
      nlinarith [norm_nonneg (-(2 * Real.pi) • (ξ₁ - ξ₂)),
        abs_nonneg ((rate0 k ξ₁).im - (rate0 k ξ₂).im)]
    calc _ ≤ ‖-(2 * Real.pi) • (ξ₁ - ξ₂)‖ + |(rate0 k ξ₁).im - (rate0 k ξ₂).im| := hsq
      _ = 2 * Real.pi * ‖ξ₁ - ξ₂‖ + |(rate0 k ξ₁).im - (rate0 k ξ₂).im| := by
          rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
  have hμ_im : ‖(negVec (faceVec k σ ξ₁)).im - (negVec (faceVec k σ ξ₂)).im‖ =
      |(rate0 k ξ₁).re - (rate0 k ξ₂).re| := by
    simp only [negVec, faceVec]
    rw [show -σ.symm (lift3 0 (-(rate0 k ξ₁).re)) - -σ.symm (lift3 0 (-(rate0 k ξ₂).re)) =
        -σ.symm (lift3 0 (-(rate0 k ξ₁).re) - lift3 0 (-(rate0 k ξ₂).re)) by rw [map_sub]; abel,
      norm_neg, LinearIsometryEquiv.norm_map]
    have hsub : lift3 0 (-(rate0 k ξ₁).re) - lift3 0 (-(rate0 k ξ₂).re) =
        lift3 0 ((rate0 k ξ₂).re - (rate0 k ξ₁).re) := by
      ext m; fin_cases m <;> simp [lift3]; ring
    rw [hsub]
    have hsq := norm_lift3_sq 0 ((rate0 k ξ₂).re - (rate0 k ξ₁).re)
    rw [norm_zero, zero_pow two_ne_zero, zero_add] at hsq
    rw [(Real.sqrt_sq (norm_nonneg _)).symm, hsq, Real.sqrt_sq_eq_abs, abs_sub_comm]
  have hC0 : 0 ≤ Real.exp (2 * Real.pi * Ξ * R) * R *
      (6 * Real.pi * Real.sqrt (2 * Ξ)) * Real.sqrt ‖ξ₁ - ξ₂‖ := by positivity
  refine (Lp.norm_le_of_ae_bound hC0 ?_).trans_eq (by unfold sqrtVol; rw [NNReal.coe_rpow]; ring)
  filter_upwards [Lp.coeFn_sub (cgoPlaneWaveL2 (negVec (faceVec k σ ξ₁)) hX hXsub)
      (cgoPlaneWaveL2 (negVec (faceVec k σ ξ₂)) hX hXsub),
    cgoPlaneWaveL2_ae (negVec (faceVec k σ ξ₁)) hX hXsub,
    cgoPlaneWaveL2_ae (negVec (faceVec k σ ξ₂)) hX hXsub, ae_restrict_mem hX]
    with x ha hb hc hx
  rw [ha, Pi.sub_apply, hb, hc]
  have hxR : ‖x‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hXsub hx
  set w₁ : ℂ := Complex.I * evalR (negVec (faceVec k σ ξ₁)) x
  set w₂ : ℂ := Complex.I * evalR (negVec (faceVec k σ ξ₂)) x
  have hre1 : w₁.re ≤ 2 * Real.pi * Ξ * R := by
    have := norm_cgoPlaneWave_negFaceVec_le_ball hR.le σ h1 hxR (k := k)
    rw [cgoPlaneWave, Complex.norm_exp] at this
    exact Real.exp_le_exp.mp this
  have hre2 : w₂.re ≤ 2 * Real.pi * Ξ * R := by
    have := norm_cgoPlaneWave_negFaceVec_le_ball hR.le σ h2 hxR (k := k)
    rw [cgoPlaneWave, Complex.norm_exp] at this
    exact Real.exp_le_exp.mp this
  have hw_diff : ‖w₁ - w₂‖ ≤
      R * (‖(negVec (faceVec k σ ξ₁)).re - (negVec (faceVec k σ ξ₂)).re‖ +
           ‖(negVec (faceVec k σ ξ₁)).im - (negVec (faceVec k σ ξ₂)).im‖) := by
    have hI : w₁ - w₂ = Complex.I * (evalR (negVec (faceVec k σ ξ₁)) x -
        evalR (negVec (faceVec k σ ξ₂)) x) := by ring
    rw [hI, norm_mul, Complex.norm_I, one_mul]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, evalR, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, zero_add]
    rw [← inner_sub_left, ← inner_sub_left]
    have i1 := (abs_real_inner_le_norm
      ((negVec (faceVec k σ ξ₁)).re - (negVec (faceVec k σ ξ₂)).re) x).trans
      (mul_le_mul_of_nonneg_left hxR (norm_nonneg _))
    have i2 := (abs_real_inner_le_norm
      ((negVec (faceVec k σ ξ₁)).im - (negVec (faceVec k σ ξ₂)).im) x).trans
      (mul_le_mul_of_nonneg_left hxR (norm_nonneg _))
    linarith
  calc ‖cgoPlaneWave (negVec (faceVec k σ ξ₁)) x -
          cgoPlaneWave (negVec (faceVec k σ ξ₂)) x‖
      = ‖Complex.exp w₁ - Complex.exp w₂‖ := rfl
    _ ≤ Real.exp (max w₁.re w₂.re) * ‖w₁ - w₂‖ := norm_complex_exp_sub_exp_le w₁ w₂
    _ ≤ Real.exp (2 * Real.pi * Ξ * R) *
          (R * (2 * Real.pi * ‖ξ₁ - ξ₂‖ +
            2 * Real.sqrt (8 * Real.pi ^ 2 * Ξ * ‖ξ₁ - ξ₂‖))) := by
        refine mul_le_mul (Real.exp_le_exp.mpr (max_le hre1 hre2))
          (hw_diff.trans (mul_le_mul_of_nonneg_left (by linarith [hμ_re, hμ_im, hre_diff, him_diff])
            hR.le)) (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (2 * Real.pi * Ξ * R) *
          (R * (6 * Real.pi * Real.sqrt (2 * Ξ) * Real.sqrt ‖ξ₁ - ξ₂‖)) := by gcongr
    _ = Real.exp (2 * Real.pi * Ξ * R) * R *
          (6 * Real.pi * Real.sqrt (2 * Ξ)) * Real.sqrt ‖ξ₁ - ξ₂‖ := by ring

/-- Explicit `1/2`-Hölder oscillation bound for `wavePair (negVec (faceVec k σ ·)) W` given an
explicit bound `‖physTotalCLM W‖ ≤ U_bd`. -/
theorem norm_wavePair_negFaceVec_sub_of_total_le {X : Set R3} {k R M Ξ U_bd : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    (σ : R3 ≃ₗᵢ[ℝ] R3) (W : L2X X)
    (hU : ‖physTotalCLM k hX hR hXsub η (isUnit_of_passive hk hX hR hXsub η hp) W‖ ≤ U_bd)
    {Ξ_pos : 0 < Ξ} {ξ₁ ξ₂ : R2}
    (hξ₁ : ξ₁ ∈ closedBall (0 : R2) Ξ) (hξ₂ : ξ₂ ∈ closedBall (0 : R2) Ξ) :
    ‖wavePair k hX hR hXsub η (negVec (faceVec k σ ξ₁)) W -
        wavePair k hX hR hXsub η (negVec (faceVec k σ ξ₂)) W‖ ≤
      M * U_bd * sqrtVol X * Real.exp (2 * Real.pi * Ξ * R) * R *
        (6 * Real.pi * Real.sqrt (2 * Ξ)) * Real.sqrt ‖ξ₁ - ξ₂‖ := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  rw [wavePair_eq_pairCLM hX hR hXsub η hunit, wavePair_eq_pairCLM hX hR hXsub η hunit]
  have hsub : pairCLM η (cgoPlaneWaveL2 (negVec (faceVec k σ ξ₁)) hX hXsub)
        (physTotalCLM k hX hR hXsub η hunit W) -
      pairCLM η (cgoPlaneWaveL2 (negVec (faceVec k σ ξ₂)) hX hXsub)
        (physTotalCLM k hX hR hXsub η hunit W) =
      pairCLM η (cgoPlaneWaveL2 (negVec (faceVec k σ ξ₁)) hX hXsub -
        cgoPlaneWaveL2 (negVec (faceVec k σ ξ₂)) hX hXsub)
        (physTotalCLM k hX hR hXsub η hunit W) := by
    simp only [map_sub, sub_apply]
  rw [hsub]
  have hP : ‖pairCLM η‖ ≤ M := (LimitedApertureStability3D.norm_pairCLM_le η).trans hηM
  have hwave := norm_cgoPlaneWaveL2_negFaceVec_sub_le hX hR hXsub k σ Ξ_pos hξ₁ hξ₂
  calc ‖pairCLM η _ (physTotalCLM k hX hR hXsub η hunit W)‖
      ≤ ‖pairCLM η‖ *
          ‖cgoPlaneWaveL2 (negVec (faceVec k σ ξ₁)) hX hXsub -
            cgoPlaneWaveL2 (negVec (faceVec k σ ξ₂)) hX hXsub‖ *
          ‖physTotalCLM k hX hR hXsub η hunit W‖ := (pairCLM η).le_opNorm₂ _ _
    _ ≤ M * (sqrtVol X * Real.exp (2 * Real.pi * Ξ * R) * R *
          (6 * Real.pi * Real.sqrt (2 * Ξ)) * Real.sqrt ‖ξ₁ - ξ₂‖) * U_bd := by
        have := sqrtVol_nonneg X
        gcongr
    _ = _ := by ring

/-- Explicit `1/2`-Hölder oscillation bound for `wavePair (negVec (faceVec k σ ·)) W` on `B_Ξ`. -/
theorem norm_wavePair_negFaceVec_sub_le {X : Set R3} {k R M Ξ : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    (σ : R3 ≃ₗᵢ[ℝ] R3) (W : L2X X) {Ξ_pos : 0 < Ξ} {ξ₁ ξ₂ : R2}
    (hξ₁ : ξ₁ ∈ closedBall (0 : R2) Ξ) (hξ₂ : ξ₂ ∈ closedBall (0 : R2) Ξ) :
    ‖wavePair k hX hR hXsub η (negVec (faceVec k σ ξ₁)) W -
        wavePair k hX hR hXsub η (negVec (faceVec k σ ξ₂)) W‖ ≤
      M * physTotalBound k hR M X * ‖W‖ * sqrtVol X * Real.exp (2 * Real.pi * Ξ * R) * R *
        (6 * Real.pi * Real.sqrt (2 * Ξ)) * Real.sqrt ‖ξ₁ - ξ₂‖ := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hU : ‖physTotalCLM k hX hR hXsub η hunit W‖ ≤ physTotalBound k hR M X * ‖W‖ :=
    ((physTotalCLM k hX hR hXsub η hunit).le_opNorm W).trans
      (mul_le_mul_of_nonneg_right
        (norm_physTotalCLM_le_explicit hk hX hR hXsub hM η hp hηM hunit) (norm_nonneg W))
  have h := norm_wavePair_negFaceVec_sub_of_total_le hk hX hR hXsub hM η hp hηM σ W hU
    (Ξ_pos := Ξ_pos) hξ₁ hξ₂
  linarith

/-- Explicit uniform upper bound on `‖pairB k hX hR hXsub η j ξ' i ξ‖` on `B_Ξ × B_Ξ`. -/
def elemPairBBound (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) (X : Set R3) (Ξ : ℝ) : ℝ :=
  M * physTotalBound k hR M X * sqrtVol X ^ 2 * Real.exp (4 * Real.pi * R * Ξ)

theorem elemPairBBound_nonneg {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M)
    (X : Set R3) (Ξ : ℝ) : 0 ≤ elemPairBBound k hR M X Ξ := by
  have := physTotalBound_nonneg hk hR hM X
  unfold elemPairBBound; positivity

theorem norm_pairB_le_explicit {X : Set R3} {k R M Ξ : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    (j i : Fin 6) {ξ' ξ : R2}
    (hξ' : ξ' ∈ closedBall (0 : R2) Ξ) (hξ : ξ ∈ closedBall (0 : R2) Ξ) :
    ‖pairB k hX hR hXsub η j ξ' i ξ‖ ≤ elemPairBBound k hR M X Ξ := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hξ'n : ‖ξ'‖ ≤ Ξ := by simpa [mem_closedBall, dist_zero_right] using hξ'
  have hξn : ‖ξ‖ ≤ Ξ := by simpa [mem_closedBall, dist_zero_right] using hξ
  rw [pairB, cwPair, wavePair_eq_pairCLM hX hR hXsub η hunit]
  have hP : ‖pairCLM η‖ ≤ M := (LimitedApertureStability3D.norm_pairCLM_le η).trans hηM
  have hU0 : ‖physTotalCLM k hX hR hXsub η hunit
        (cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub)‖ ≤
      physTotalBound k hR M X * (sqrtVol X * Real.exp (2 * Real.pi * R * Ξ)) := by
    refine ((physTotalCLM k hX hR hXsub η hunit).le_opNorm _).trans ?_
    refine mul_le_mul (norm_physTotalCLM_le_explicit hk hX hR hXsub hM η hp hηM hunit)
      ((norm_cgoPlaneWaveL2_faceVec_le hX hXsub k (faceIso i) ξ).trans
        (mul_le_mul_of_nonneg_left (exp_le_of_mem_ball hR.le hξn) (sqrtVol_nonneg X)))
      (norm_nonneg _) (physTotalBound_nonneg hk hR hM X)
  have hL := (norm_cgoPlaneWaveL2_negFaceVec_le hX hXsub k (faceIso j) ξ').trans
    (mul_le_mul_of_nonneg_left (exp_le_of_mem_ball hR.le hξ'n) (sqrtVol_nonneg X))
  calc ‖pairCLM η _ _‖
      ≤ ‖pairCLM η‖ *
          ‖cgoPlaneWaveL2 (negVec (faceVec k (faceIso j) ξ')) hX hXsub‖ *
          ‖physTotalCLM k hX hR hXsub η hunit
            (cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub)‖ := (pairCLM η).le_opNorm₂ _ _
    _ ≤ M * (sqrtVol X * Real.exp (2 * Real.pi * R * Ξ)) *
          (physTotalBound k hR M X * (sqrtVol X * Real.exp (2 * Real.pi * R * Ξ))) := by
        have := sqrtVol_nonneg X
        have := physTotalBound_nonneg hk hR hM X
        gcongr
    _ = M * physTotalBound k hR M X * sqrtVol X ^ 2 *
          (Real.exp (2 * Real.pi * R * Ξ) * Real.exp (2 * Real.pi * R * Ξ)) := by ring
    _ = elemPairBBound k hR M X Ξ := by
        rw [← Real.exp_add]; unfold elemPairBBound; ring_nf

/-- Explicit `1/2`-Hölder oscillation constant for `wavePair` with field bound `W`. -/
def oscConst3D (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) (X : Set R3) (Ξ W : ℝ) : ℝ :=
  M * physTotalBound k hR M X * W * sqrtVol X * Real.exp (2 * Real.pi * Ξ * R) * R *
    (6 * Real.pi * Real.sqrt (2 * Ξ))

/-- Abstract four-term ceiling maximum for the 3D uniform grid size. -/
def gridMax3D (Ξ Kh KA KB ωh εn : ℝ) : ℕ :=
  max 1 (max ⌈4 * Ξ * (Kh / ωh) ^ 2⌉₊
    (max ⌈4 * Ξ * (KA / εn) ^ 2⌉₊ ⌈4 * Ξ * (KB / εn) ^ 2⌉₊))

private theorem one_le_gridMax3D (Ξ Kh KA KB ωh εn : ℝ) : 1 ≤ gridMax3D Ξ Kh KA KB ωh εn :=
  le_max_left _ _

private theorem ceil_h_le_gridMax3D (Ξ Kh KA KB ωh εn : ℝ) :
    ⌈4 * Ξ * (Kh / ωh) ^ 2⌉₊ ≤ gridMax3D Ξ Kh KA KB ωh εn :=
  (le_max_left _ _).trans (le_max_right _ _)

private theorem ceil_A_le_gridMax3D (Ξ Kh KA KB ωh εn : ℝ) :
    ⌈4 * Ξ * (KA / εn) ^ 2⌉₊ ≤ gridMax3D Ξ Kh KA KB ωh εn :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem ceil_B_le_gridMax3D (Ξ Kh KA KB ωh εn : ℝ) :
    ⌈4 * Ξ * (KB / εn) ^ 2⌉₊ ≤ gridMax3D Ξ Kh KA KB ωh εn :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **Explicit closed-form uniform grid size `elemGridSize3D`** (zero `η`-dependence, zero
compactness, eliminating `∃ n₀` in `exists_norm_dataReconChoiceFree_sub_fourier_le`). -/
def elemGridSize3D (k a : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) (X : Set R3) {L : ℝ} (hL : 0 < L)
    (χ : R3 → ℂ) (ξ₀ : R3) {s : ℝ} (hs : 0 < s) (Ξ δ : ℝ) : ℕ :=
  let εn := noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ
  let ε₀ := trueResid k a R hR M X hL χ ξ₀ hs Ξ εn
  let CB := elemPairBBound k hR M X Ξ
  let Sm := ∑ i, faceWeightMass k R (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ) i
  let ωh := ε₀ / (k ^ 2 * (CB + εn) * Sm + 1)
  let Kh := oscConst3D k hR M X Ξ (cgoWaveConst R L X (cgoVec2 ξ₀ k s))
  let KA := oscConst3D k hR M X Ξ (sqrtVol X * Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R))
  let KB := oscConst3D k hR M X Ξ (sqrtVol X * Real.exp (2 * Real.pi * R * Ξ))
  gridMax3D Ξ Kh KA KB ωh εn

private theorem mul_div_add_one_le {D ε₀ : ℝ} (hD : 0 ≤ D) (hε₀ : 0 ≤ ε₀) :
    D * (ε₀ / (D + 1)) ≤ ε₀ := by
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

private theorem osc_le_of_grid {K ε Ξ : ℝ} {n : ℕ} {d : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    (hn1 : 1 ≤ n) (hng : ⌈4 * Ξ * (K / ε) ^ 2⌉₊ ≤ n)
    (hd : d ≤ 4 * Ξ / n) : K * Real.sqrt d ≤ ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hceil : 4 * Ξ * (K / ε) ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hng)
  have hsq : K ^ 2 * d ≤ ε ^ 2 := by
    calc K ^ 2 * d ≤ K ^ 2 * (4 * Ξ / n) := mul_le_mul_of_nonneg_left hd (sq_nonneg K)
      _ = ε ^ 2 * (4 * Ξ * (K / ε) ^ 2) / n := by field_simp [hε.ne']
      _ ≤ ε ^ 2 * n / n := by gcongr
      _ = ε ^ 2 := by field_simp [hn0.ne']
  calc K * Real.sqrt d = Real.sqrt (K ^ 2 * d) := by
        rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]
    _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ε := Real.sqrt_sq hε.le

private theorem oscConst3D_nonneg {k R M Ξ W : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M)
    (X : Set R3) (hW : 0 ≤ W) : 0 ≤ oscConst3D k hR M X Ξ W := by
  have := physTotalBound_nonneg hk hR hM X
  have := sqrtVol_nonneg X
  unfold oscConst3D; positivity

private theorem osc_hSol_le {X : Set R3} {k R M L s Ξ ωh : ℝ} {n : ℕ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (hM : 0 < M)
    (η : LInfR3 X) (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    (ξ₀ : R3) (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) (hΞpos : 0 < Ξ) (V : L2X X)
    (hV : NovikovEq k hX hR hXsub η (cgoVec2 ξ₀ k s) (cgoFrame ξ₀) (admissible_cgoVec2 ξ₀ k hs)
      hL V)
    (hωh : 0 < ωh) (hn1 : 1 ≤ n)
    (hn_h : ⌈4 * Ξ * (oscConst3D k hR M X Ξ (cgoWaveConst R L X (cgoVec2 ξ₀ k s)) / ωh) ^ 2⌉₊ ≤ n)
    (i : Fin 6) {ξ : R2} (hξ : ξ ∈ closedBall (0 : R2) Ξ) :
    ‖hSol k hX hR hXsub η V i ξ - hSol k hX hR hXsub η V i (sqCenter Ξ n (sqCell Ξ n ξ))‖ ≤
      ωh := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hV_bd := norm_physTotalCLM_novikovSol_le hX hR hXsub η hunit
    (admissible_cgoVec2 ξ₀ k hs) hL (by linarith) hηM hsM V hV
  have hW := norm_wavePair_negFaceVec_sub_of_total_le hk hX hR hXsub hM.le η hp hηM (faceIso i) V
    hV_bd (Ξ_pos := hΞpos) hξ (sqCenter_mem hΞpos.le n (sqCell Ξ n ξ))
  have hpt1 : 1 ≤ physTotalBound k hR M X := by
    unfold physTotalBound explicitResolventBound
    have := (lowerConst_pos hk hR hM.le).le
    have := sqrtVol_nonneg X
    exact le_add_of_nonneg_right (by positivity)
  have hc0 := cgoWaveConst_nonneg R L X (cgoVec2 ξ₀ k s)
  have hsv := sqrtVol_nonneg X
  have hpair_bd : ‖hSol k hX hR hXsub η V i ξ -
      hSol k hX hR hXsub η V i (sqCenter Ξ n (sqCell Ξ n ξ))‖ ≤
      oscConst3D k hR M X Ξ (cgoWaveConst R L X (cgoVec2 ξ₀ k s)) *
        Real.sqrt ‖ξ - sqCenter Ξ n (sqCell Ξ n ξ)‖ := by
    rw [hSol, hSol]
    refine hW.trans ?_
    unfold oscConst3D
    calc M * cgoWaveConst R L X (cgoVec2 ξ₀ k s) * sqrtVol X *
            Real.exp (2 * Real.pi * Ξ * R) * R *
            (6 * Real.pi * Real.sqrt (2 * Ξ)) * Real.sqrt ‖ξ - sqCenter Ξ n (sqCell Ξ n ξ)‖
        = (M * cgoWaveConst R L X (cgoVec2 ξ₀ k s) * sqrtVol X *
            Real.exp (2 * Real.pi * Ξ * R) * R *
            (6 * Real.pi * Real.sqrt (2 * Ξ)) * Real.sqrt ‖ξ - sqCenter Ξ n (sqCell Ξ n ξ)‖) *
            1 := (mul_one _).symm
      _ ≤ (M * cgoWaveConst R L X (cgoVec2 ξ₀ k s) * sqrtVol X *
            Real.exp (2 * Real.pi * Ξ * R) * R *
            (6 * Real.pi * Real.sqrt (2 * Ξ)) * Real.sqrt ‖ξ - sqCenter Ξ n (sqCell Ξ n ξ)‖) *
            physTotalBound k hR M X := mul_le_mul_of_nonneg_left hpt1 (by positivity)
      _ = _ := by ring
  have hmesh : ‖ξ - sqCenter Ξ n (sqCell Ξ n ξ)‖ ≤ 4 * Ξ / n := by
    rw [← dist_eq_norm]
    exact (dist_sqCenter_le hΞpos n hξ).trans
      (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < n by omega))
        (by linarith))
  exact hpair_bd.trans (osc_le_of_grid (oscConst3D_nonneg hk hR hM.le X hc0) hωh hn1 hn_h hmesh)

private theorem osc_pairA₀_le {X : Set R3} {k R M s Ξ εn : ℝ} {n : ℕ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (hM : 0 < M)
    (η : LInfR3 X) (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    (ξ₀ : R3) (hΞpos : 0 < Ξ) (hεn : 0 < εn) (hn1 : 1 ≤ n)
    (hn_A : ⌈4 * Ξ * (oscConst3D k hR M X Ξ
      (sqrtVol X * Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R)) / εn) ^ 2⌉₊ ≤ n)
    (j : Fin 6) {ξ' : R2} (hξ' : ξ' ∈ closedBall (0 : R2) Ξ) :
    ‖pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' -
      pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j (sqCenter Ξ n (sqCell Ξ n ξ'))‖ ≤ εn := by
  have hW := norm_wavePair_negFaceVec_sub_le hk hX hR hXsub hM.le η hp hηM (faceIso j)
    (cgoPlaneWaveL2 (cgoVec2 ξ₀ k s) hX hXsub) (Ξ_pos := hΞpos) hξ'
    (sqCenter_mem hΞpos.le n (sqCell Ξ n ξ'))
  have hc := norm_cgoPlaneWaveL2_le_exp hX hR.le hXsub (cgoVec2 ξ₀ k s)
  have hsv := sqrtVol_nonneg X
  have hpt := physTotalBound_nonneg hk hR hM.le X
  have hpair_bd : ‖pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' -
      pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j (sqCenter Ξ n (sqCell Ξ n ξ'))‖ ≤
      oscConst3D k hR M X Ξ (sqrtVol X * Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R)) *
        Real.sqrt ‖ξ' - sqCenter Ξ n (sqCell Ξ n ξ')‖ := by
    rw [pairA₀, pairA₀]
    refine hW.trans ?_
    unfold oscConst3D
    gcongr
  have hmesh : ‖ξ' - sqCenter Ξ n (sqCell Ξ n ξ')‖ ≤ 4 * Ξ / n := by
    rw [← dist_eq_norm]
    exact (dist_sqCenter_le hΞpos n hξ').trans
      (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < n by omega))
        (by linarith))
  exact hpair_bd.trans (osc_le_of_grid (oscConst3D_nonneg hk hR hM.le X (by positivity))
    hεn hn1 hn_A hmesh)

private theorem osc_pairB_le {X : Set R3} {k R M Ξ εn : ℝ} {n : ℕ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (hM : 0 < M)
    (η : LInfR3 X) (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    (hΞpos : 0 < Ξ) (hεn : 0 < εn) (hn1 : 1 ≤ n)
    (hn_B : ⌈4 * Ξ * (oscConst3D k hR M X Ξ
      (sqrtVol X * Real.exp (2 * Real.pi * R * Ξ)) / εn) ^ 2⌉₊ ≤ n)
    (j : Fin 6) {ξ' : R2} (hξ' : ξ' ∈ closedBall (0 : R2) Ξ)
    (i : Fin 6) {ξ : R2} (hξ : ξ ∈ closedBall (0 : R2) Ξ) :
    ‖pairB k hX hR hXsub η j ξ' i ξ -
      pairB k hX hR hXsub η j (sqCenter Ξ n (sqCell Ξ n ξ')) i ξ‖ ≤ εn := by
  have hW := norm_wavePair_negFaceVec_sub_le hk hX hR hXsub hM.le η hp hηM (faceIso j)
    (cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub) (Ξ_pos := hΞpos) hξ'
    (sqCenter_mem hΞpos.le n (sqCell Ξ n ξ'))
  have hξn : ‖ξ‖ ≤ Ξ := by simpa [mem_closedBall, dist_zero_right] using hξ
  have hsv := sqrtVol_nonneg X
  have hpt := physTotalBound_nonneg hk hR hM.le X
  have hc := (norm_cgoPlaneWaveL2_faceVec_le hX hXsub k (faceIso i) ξ).trans
    (mul_le_mul_of_nonneg_left (exp_le_of_mem_ball hR.le hξn) hsv)
  have hpair_bd : ‖pairB k hX hR hXsub η j ξ' i ξ -
      pairB k hX hR hXsub η j (sqCenter Ξ n (sqCell Ξ n ξ')) i ξ‖ ≤
      oscConst3D k hR M X Ξ (sqrtVol X * Real.exp (2 * Real.pi * R * Ξ)) *
        Real.sqrt ‖ξ' - sqCenter Ξ n (sqCell Ξ n ξ')‖ := by
    rw [pairB, pairB, cwPair, cwPair]
    refine hW.trans ?_
    unfold oscConst3D
    gcongr
  have hmesh : ‖ξ' - sqCenter Ξ n (sqCell Ξ n ξ')‖ ≤ 4 * Ξ / n := by
    rw [← dist_eq_norm]
    exact (dist_sqCenter_le hΞpos n hξ').trans
      (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < n by omega))
        (by linarith))
  exact hpair_bd.trans (osc_le_of_grid (oscConst3D_nonneg hk hR hM.le X (by positivity))
    hεn hn1 hn_B hmesh)

/-- **HEADLINE (AH3 — Zero-Existential 3D Choice-Free Grid Reconstruction):**
for EVERY grid size `n ≥ elemGridSize3D ...` (explicit closed form, independent of `η`),
`dataReconChoiceFree` satisfies the exact `48 · reconErrBound` guarantee with NO `∃ n₀`. -/
theorem norm_dataReconChoiceFree_sub_fourier_le_explicitGrid {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 < M) (hvol : 0 < sqrtVol X) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    (n : ℕ) (hn : elemGridSize3D k a hR M X hL χ ξ₀ hs Ξ δ ≤ n) :
    ‖dataReconChoiceFree k a R hL χ ξ₀ hs Ξ (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)
        (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
        (uniformCut k (dirBound k Ξ ξ₀ s) δ) n A -
      𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      48 * reconErrBound k L s M (sqrtVol X) (Real.exp (‖(cgoVec1Neg ξ₀ k s).im‖ * R))
        (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R)) (invConst R (cgoVec2 ξ₀ k s) (faddeevQM k L s M))
        (faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ)
        (faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ) (physTotalBound k hR M X)
        (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ)
        (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
        (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ) := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s := lt_of_threshold hL hs hηM hsM
  obtain ⟨V, hV, -⟩ := (novikov_volume_equation hX hR hXsub η hunit hadm hL (by linarith)
    hc_big).1
  have hΞpos : 0 < Ξ := lt_of_lt_of_le (by positivity) hΞ
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by unfold dirBound; positivity
  let εn := noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ
  let ε₀ := trueResid k a R hR M X hL χ ξ₀ hs Ξ εn
  let CB := elemPairBBound k hR M X Ξ
  let Sm := ∑ i, faceWeightMass k R (fun i => faceK k a i hadm hL χ) i
  let D := k ^ 2 * (CB + εn) * Sm
  let ωh := ε₀ / (D + 1)
  have hεnpos : 0 < εn := noiseErr_pos hk hR hM.le X hS0 hδ
  have hε₀ge := noiseErr_mul_le_trueResid hk hR hM.le X hL hr hrL hχ hχc hχs hRa ξ₀ hs Ξ
    hεnpos.le
  have hfm0 : 0 ≤ faceMass k a R hadm hL χ := by
    rw [← sum_faceWeightMass_faceK]
    exact Finset.sum_nonneg fun i _ => faceWeightMass_nonneg _ _ _ i
  have hH0 : 0 ≤ trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ := by
    unfold trueHBound trueHConst cgoWaveConst; positivity
  have hε₀pos : 0 < ε₀ := lt_of_lt_of_le (by positivity) hε₀ge
  have hCB0 : 0 ≤ CB := elemPairBBound_nonneg hk hR hM.le X Ξ
  have hSm0 : 0 ≤ Sm := Finset.sum_nonneg fun i _ => faceWeightMass_nonneg _ _ _ i
  have hD0 : 0 ≤ D := mul_nonneg (mul_nonneg (sq_nonneg k) (add_nonneg hCB0 hεnpos.le)) hSm0
  have hωh : 0 < ωh := div_pos hε₀pos (by linarith)
  have hω : k ^ 2 * (CB + εn) * ωh * Sm ≤ ε₀ := by
    have e : k ^ 2 * (CB + εn) * ωh * Sm = D * (ε₀ / (D + 1)) := by ring
    rw [e]
    exact mul_div_add_one_le hD0 hε₀pos.le
  rw [elemGridSize3D] at hn
  have hn1 : 1 ≤ n := (one_le_gridMax3D _ _ _ _ _ _).trans hn
  have hn_h := (ceil_h_le_gridMax3D _ _ _ _ _ _).trans hn
  have hn_A := (ceil_A_le_gridMax3D _ _ _ _ _ _).trans hn
  have hn_B := (ceil_B_le_gridMax3D _ _ _ _ _ _).trans hn
  refine norm_dataReconChoiceFree_sub_fourier_le_of_osc hk hX hR hXsub hM hvol η hp hηM ξ₀ hs hL
    hRL hsM hr hrL hχ hχc hχs hχa hRa hΞ hAm hδ hδ1 hA V hV n hCB0 hωh.le
    (fun j i ξ' hξ' ξ hξ => norm_pairB_le_explicit hk hX hR hXsub hM.le η hp hηM j i hξ' hξ)
    hω
    (fun i _ξ hξ => osc_hSol_le hk hX hR hXsub hM η hp hηM ξ₀ hs hL hRL hsM hΞpos V hV hωh hn1
      hn_h i hξ)
    (fun j _ξ' hξ' => osc_pairA₀_le hk hX hR hXsub hM η hp hηM ξ₀ hΞpos hεnpos hn1 hn_A j hξ')
    (fun j _ξ' hξ' i _ξ hξ => osc_pairB_le hk hX hR hXsub hM η hp hηM hΞpos hεnpos hn1 hn_B j hξ'
      i hξ)

end GridComplexity3D

/-! ### Section 4: Unified 4-clause explicit complexity capstone -/

section Capstone

/-- **Unified 4-Clause Explicit Mode, Sample & Candidate-Net Complexity Capstone (AH3):**
1. Zero-`Nat.find` 2D full-aperture reconstruction over `elemReconBudget2D` candidates.
2. Zero-`Nat.find` 2D limited-aperture (two arcs) reconstruction over `elemReconBudget2D`.
3. Explicit closed-form 3D choice-free cap continuation sample and candidate-net budgets.
4. Explicit closed-form 3D choice-free grid size `elemGridSize3D` eliminating `∃ n₀`. -/
theorem explicit_sample_complexity_closed_form_capstone :
    (type_of% @length_elemCodeList2D ∧
      type_of% @integral_norm_sq_elemFiniteRecon2D_sub_le) ∧
    type_of% @integral_norm_sq_elemFiniteRecon2DArcs_sub_le ∧
    (type_of% @card_capParams_samples_le ∧
      type_of% @card_capParams_net_le) ∧
    type_of% @norm_dataReconChoiceFree_sub_fourier_le_explicitGrid :=
  ⟨⟨@length_elemCodeList2D,
    @integral_norm_sq_elemFiniteRecon2D_sub_le⟩,
   @integral_norm_sq_elemFiniteRecon2DArcs_sub_le,
   ⟨@card_capParams_samples_le,
    @card_capParams_net_le⟩,
   @norm_dataReconChoiceFree_sub_fourier_le_explicitGrid⟩

end Capstone

end MathlibExt.Analysis.Scattering.ExplicitSampleComplexity
