/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D

/-!
# A choice-free grid Tikhonov solver for the noisy 3D reconstruction (rung AF1b)

`NoisyReconstructionRate3D` (NS-4) and `NoisyReconstructionL2Admissible3D` (AF1a) read the value
off an admissible approximate solution `g` of the noisy truncated `h`-equation that is selected
from an existence proof. This file replaces the selection by an explicit finite-dimensional
computation and proves that the result converges.

## The solver

* The face ball `B_Ξ` is cut by the square grid of `[-Ξ, Ξ]²` with `(n + 1)²` cells (`sqCell`,
  through `Nat.floor`). Each cell has a collocation point `z_c ∈ B_Ξ` (`sqCenter`: the centre,
  pulled radially into `B_Ξ`). Every `ξ ∈ B_Ξ` is within `4Ξ/(n + 1)` of the point of its cell
  (`dist_sqCenter_le`).
* The unknowns are one value per face and cell, `v : Fin 6 × cell → ℂ`, read as the
  piecewise-constant function `embedGrid v`. The truncated equation collocated at the cell points
  is the matrix `L = I - C` (`colMat`: `C_{(j,c),(i,c')} = ∫_{B_Ξ ∩ cell c'} K_i B̃_j(z_c)_i k²`)
  with right side `A₀'_j(z_c)` (`gridL_mulVec_sub`).
* Tikhonov: minimise `J(v) = Σ w |Lv - a|² + α Σ q |v|²`, `w = μ_j(c)/m_j`,
  `q = μ_i(c)/m_i + 1/D` (`μ_i(c)` the face-weight mass of a cell, `m_i = faceWeightMass`, `D`
  the number of unknowns), `α = (ε/G)²`. The minimiser is computed by **Cramer's rule**,
  `v = det(N)⁻¹ • adj(N) Lᴴ W a` with `N = Lᴴ W L + α Q` (`tikSol`): determinants and cofactors
  of an explicit matrix. `N` is invertible because `q > 0` (`tikMat_det_ne_zero`).
* `dataReconChoiceFree`: the AF1a value `truncValue` at `embedGrid (gridSol …)`. No definition in
  the chain `tikSol`, `gridSol`, `noisyReconGrid`, `noisyReconChoiceFree`, `dataReconChoiceFree`
  selects anything from an existence proof.

## Main results

* `tikJ_tikSol_le`: the Cramer-rule solution minimises the Tikhonov functional.
* `gridSol_bounds`, `gridSol_bounds_of_sample`: if the samples `h_i(z_c)` of an `h` with residual
  `≤ ε₀` and `|h| ≤ G₀` are good on the grid, the grid solution satisfies
  `Σ_c μ_j(c)|r_{j,c}|² ≤ (6ε₀)² m_j` and `Σ_c μ_i(c)|v_{i,c}|² ≤ (6G₀)² m_i`.
* `noisyAdmissibleL2_embedGrid`: these grid bounds and a small cell oscillation of the
  coefficients give AF1a's `NoisyAdmissibleL2` for `embedGrid v`. The dominating function of the
  residual is piecewise constant plus a constant, so it is measurable.
* `norm_truncValue_sub_fourier_le`: the AF1a error chain for any weighted-`L²` admissible `g`.
* `exists_norm_dataReconChoiceFree_sub_fourier_le` (**headline, fixed `δ`**): on every grid finer
  than some `n₀`, `|dataReconChoiceFree(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ 48 · reconErrBound(…)`.
* `tendsto_dataReconChoiceFree_sub_fourier` (**headline, convergence**): with the AF1a schedule
  `s = max(t(δ), 1)`, `Ξ = s²`: for every `γ > 0` and all small `δ > 0`, the error is `≤ γ` on
  every grid finer than some `n₀(δ)`.

## Honest scope

* **The grid size is not explicit.** `n₀` comes from uniform continuity of the true `h`, `A₀`,
  `B` on the compact `B_Ξ` (`exists_uniform_modulus`). It depends on `η` and is not a function of
  the data alone. An explicit modulus of continuity in `ξ` (`t(ξ) = √(4π²|ξ|² - k²)` is only
  Hölder-`1/2` at the Ewald circle) is NOT ATTACKED, so there is no closed-form schedule `n(δ)`
  and no rate in `n`.
* **Direct solve, no iteration.** The Tikhonov minimiser is computed exactly by Cramer's rule. A
  Richardson or CGNR iteration count and its contraction analysis are NOT ATTACKED.
* **Constant `48`.** The grid solution is admissible with `6 G₀` and `48 ε₀` in place of AF1a's
  `G₀, ε₀`; `reconErrBound_scale` turns this into the factor `48`.
* **Nondegeneracy.** The headlines assume `M > 0` and `|X| > 0`, so that `trueHBound > 0` and
  `α = (ε/G)²` is positive; `δ > 0` gives `trueResid > 0`.
* The matrix entries and cell masses are Bochner integrals, and the coefficients are the upstream
  ones (`faceK`, `noisyPair`, `noisyB`). The solver is explicit but
  noncomputable (real arithmetic and integrals).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Laplacian FourierTransform Matrix

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
open MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound
open MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D
open MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D
open MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D
open MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D
open MathlibExt.Analysis.Scattering.NovikovHEquation3D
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

/-! ### Section 1: the finite-dimensional Tikhonov problem, solved by Cramer's rule -/

section Tikhonov

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- **The Tikhonov functional** `J(v) = Σ_p w_p |(Lv - a)_p|² + α Σ_p q_p |v_p|²`. -/
def tikJ (L : Matrix P P ℂ) (a : P → ℂ) (w q : P → ℝ) (α : ℝ) (v : P → ℂ) : ℝ :=
  ∑ p, w p * ‖(L *ᵥ v) p - a p‖ ^ 2 + α * ∑ p, q p * ‖v p‖ ^ 2

/-- **The normal matrix** `N = Lᴴ W L + α Q` (`W = diag w`, `Q = diag q`). -/
def tikMat (L : Matrix P P ℂ) (w q : P → ℝ) (α : ℝ) : Matrix P P ℂ :=
  Matrix.of fun x y => (∑ p, conj (L p x) * ((w p : ℂ) * L p y)) +
    if x = y then ((α * q x : ℝ) : ℂ) else 0

/-- **The normal right-hand side** `Lᴴ W a`. -/
def tikRhs (L : Matrix P P ℂ) (a : P → ℂ) (w : P → ℝ) : P → ℂ :=
  fun x => ∑ p, conj (L p x) * ((w p : ℂ) * a p)

/-- **The Tikhonov solution by Cramer's rule**, `v_α = det(N)⁻¹ • adj(N) (Lᴴ W a)`: an explicit
finite expression in the entries (determinants and cofactors), no selection. -/
def tikSol (L : Matrix P P ℂ) (a : P → ℂ) (w q : P → ℝ) (α : ℝ) : P → ℂ :=
  (tikMat L w q α).det⁻¹ • ((tikMat L w q α).adjugate *ᵥ tikRhs L a w)

theorem norm_add_sq_eq (z u : ℂ) : ‖z + u‖ ^ 2 = ‖z‖ ^ 2 + 2 * (conj z * u).re + ‖u‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem tikMat_mulVec_sub (L : Matrix P P ℂ) (a : P → ℂ) (w q : P → ℝ) (α : ℝ) (v : P → ℂ)
    (x : P) : (tikMat L w q α *ᵥ v) x - tikRhs L a w x =
      (∑ p, conj (L p x) * ((w p : ℂ) * ((L *ᵥ v) p - a p))) + ((α * q x : ℝ) : ℂ) * v x := by
  have e1 : (tikMat L w q α *ᵥ v) x =
      (∑ p, conj (L p x) * ((w p : ℂ) * (L *ᵥ v) p)) + ((α * q x : ℝ) : ℂ) * v x := by
    simp only [Matrix.mulVec, dotProduct, tikMat, Matrix.of_apply, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e1, tikRhs]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- **The cross term** of `J(v + e) - J(v)`, through the normal equations. -/
theorem tikMat_cross (L : Matrix P P ℂ) (a : P → ℂ) (w q : P → ℝ) (α : ℝ) (v e : P → ℂ) :
    ∑ x, conj ((tikMat L w q α *ᵥ v) x - tikRhs L a w x) * e x =
      (∑ p, (w p : ℂ) * (conj ((L *ᵥ v) p - a p) * (L *ᵥ e) p)) +
        ∑ x, ((α * q x : ℝ) : ℂ) * (conj (v x) * e x) := by
  simp only [tikMat_mulVec_sub, map_add, map_sum, map_mul, Complex.conj_conj,
    Complex.conj_ofReal, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · have hLe : ∀ p, (L *ᵥ e) p = ∑ x, L p x * e x := fun p => rfl
    simp only [hLe, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => by ring
  · exact Finset.sum_congr rfl fun x _ => by ring

/-- **Expansion** `J(v + e) = J(v) + 2 Re⟨N v - b, e⟩ + J₀(e)`, `J₀` the functional with `a = 0`. -/
theorem tikJ_add (L : Matrix P P ℂ) (a : P → ℂ) (w q : P → ℝ) (α : ℝ) (v e : P → ℂ) :
    tikJ L a w q α (v + e) = tikJ L a w q α v +
      2 * (∑ x, conj ((tikMat L w q α *ᵥ v) x - tikRhs L a w x) * e x).re +
        tikJ L 0 w q α e := by
  have key : ∀ p, w p * ‖(L *ᵥ v) p + (L *ᵥ e) p - a p‖ ^ 2 + α * (q p * ‖v p + e p‖ ^ 2) =
      (w p * ‖(L *ᵥ v) p - a p‖ ^ 2 + α * (q p * ‖v p‖ ^ 2)) +
      2 * (w p * (conj ((L *ᵥ v) p - a p) * (L *ᵥ e) p).re +
        α * q p * (conj (v p) * e p).re) +
      (w p * ‖(L *ᵥ e) p - 0‖ ^ 2 + α * (q p * ‖e p‖ ^ 2)) := fun p => by
    rw [sub_zero, show (L *ᵥ v) p + (L *ᵥ e) p - a p = ((L *ᵥ v) p - a p) + (L *ᵥ e) p by ring,
      norm_add_sq_eq, norm_add_sq_eq]
    ring
  rw [tikMat_cross, Complex.add_re, Complex.re_sum, Complex.re_sum]
  simp only [tikJ, Matrix.mulVec_add, Pi.add_apply, Pi.zero_apply, Complex.re_ofReal_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by linear_combination key p

omit [DecidableEq P] in
theorem tikJ_nonneg (L : Matrix P P ℂ) (a : P → ℂ) {w q : P → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hw : ∀ p, 0 ≤ w p) (hq : ∀ p, 0 ≤ q p) (v : P → ℂ) : 0 ≤ tikJ L a w q α v := by
  unfold tikJ
  have h1 : 0 ≤ ∑ p, w p * ‖(L *ᵥ v) p - a p‖ ^ 2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (sq_nonneg _)
  have h2 : 0 ≤ ∑ p, q p * ‖v p‖ ^ 2 := Finset.sum_nonneg fun p _ => mul_nonneg (hq p) (sq_nonneg _)
  positivity

/-- **The normal matrix is invertible** for `α > 0`, `w ≥ 0`, `q > 0`. -/
theorem tikMat_det_ne_zero (L : Matrix P P ℂ) {w q : P → ℝ} {α : ℝ} (hα : 0 < α)
    (hw : ∀ p, 0 ≤ w p) (hq : ∀ p, 0 < q p) : (tikMat L w q α).det ≠ 0 := by
  intro hdet
  obtain ⟨e, he, hNe⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hb : tikRhs L 0 w = 0 := by funext x; simp [tikRhs]
  have hc := tikMat_cross L 0 w q α e e
  rw [hNe, hb] at hc
  simp only [Pi.zero_apply, sub_zero, map_zero, zero_mul, Finset.sum_const_zero] at hc
  have hre := congrArg Complex.re hc
  simp only [Complex.zero_re, Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul,
    Complex.conj_mul'] at hre
  norm_cast at hre
  obtain ⟨x, hx⟩ := Function.ne_iff.mp he
  have h1 : 0 ≤ ∑ p, w p * ‖(L *ᵥ e) p‖ ^ 2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hw p) (sq_nonneg _)
  have h2 : α * q x * ‖e x‖ ^ 2 ≤ ∑ y, α * q y * ‖e y‖ ^ 2 :=
    Finset.single_le_sum (f := fun y => α * q y * ‖e y‖ ^ 2)
      (fun y _ => by have := hq y; positivity) (Finset.mem_univ x)
  have h3 : 0 < α * q x * ‖e x‖ ^ 2 := by
    have := hq x
    have : 0 < ‖e x‖ := norm_pos_iff.mpr hx
    positivity
  linarith

theorem tikMat_mulVec_tikSol (L : Matrix P P ℂ) (a : P → ℂ) (w q : P → ℝ) (α : ℝ)
    (hdet : (tikMat L w q α).det ≠ 0) :
    tikMat L w q α *ᵥ tikSol L a w q α = tikRhs L a w := by
  rw [tikSol, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- **HEADLINE (finite-dimensional Tikhonov).** For `α > 0`, `w ≥ 0`, `q > 0`, the Cramer-rule
solution `tikSol` minimises the Tikhonov functional: `J(tikSol) ≤ J(v)` for every `v`. -/
theorem tikJ_tikSol_le (L : Matrix P P ℂ) (a : P → ℂ) {w q : P → ℝ} {α : ℝ} (hα : 0 < α)
    (hw : ∀ p, 0 ≤ w p) (hq : ∀ p, 0 < q p) (v : P → ℂ) :
    tikJ L a w q α (tikSol L a w q α) ≤ tikJ L a w q α v := by
  have hdet := tikMat_det_ne_zero L hα hw hq
  have h := tikJ_add L a w q α (tikSol L a w q α) (v - tikSol L a w q α)
  rw [add_sub_cancel, tikMat_mulVec_tikSol L a w q α hdet] at h
  simp only [sub_self, map_zero, zero_mul, Finset.sum_const_zero, Complex.zero_re, mul_zero,
    add_zero] at h
  have hQ := tikJ_nonneg L 0 hα.le hw (fun p => (hq p).le) (v - tikSol L a w q α)
  linarith

end Tikhonov

/-! ### Section 2: piecewise-constant functions on a finite partition -/

section Partition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Integrals of a piecewise-constant multiplier.** If `f` is integrable on `s` and the cells
`{ξ | cellOf ξ = c}` are measurable, then `∫_s f · F(cellOf ·) = Σ_c (∫_s f 1_c) F(c)`. -/
theorem integral_mul_comp_cellOf {𝕜 : Type*} [RCLike 𝕜] {cellOf : R2 → ι}
    (hc : ∀ c, MeasurableSet {ξ | cellOf ξ = c}) {s : Set R2} {f : R2 → 𝕜}
    (hf : IntegrableOn f s) (F : ι → 𝕜) :
    IntegrableOn (fun ξ => f ξ * F (cellOf ξ)) s ∧
      ∫ ξ in s, f ξ * F (cellOf ξ) =
        ∑ c, (∫ ξ in s, f ξ * (if cellOf ξ = c then 1 else 0)) * F c := by
  have hsplit : ∀ ξ, f ξ * F (cellOf ξ) =
      ∑ c, f ξ * (if cellOf ξ = c then 1 else 0) * F c := by
    intro ξ
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hint : ∀ c, IntegrableOn (fun ξ => f ξ * (if cellOf ξ = c then 1 else 0) * F c) s := by
    intro c
    refine Integrable.mul_const ?_ (F c)
    have e : (fun ξ => f ξ * (if cellOf ξ = c then (1 : 𝕜) else 0)) =
        Set.indicator {ξ | cellOf ξ = c} f := by
      funext ξ
      by_cases h : cellOf ξ = c <;> simp [h, Set.indicator]
    rw [e]
    exact hf.indicator (hc c)
  have hfun : (fun ξ => f ξ * F (cellOf ξ)) =
      fun ξ => ∑ c, f ξ * (if cellOf ξ = c then 1 else 0) * F c := funext hsplit
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact integrable_finsetSum _ fun c _ => hint c
  · rw [hfun, integral_finsetSum _ fun c _ => hint c]
    exact Finset.sum_congr rfl fun c _ => integral_mul_const _ _

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_comp_cellOf [Finite ι] {E : Type*} [MeasurableSpace E] {cellOf : R2 → ι}
    (hc : ∀ c, MeasurableSet {ξ | cellOf ξ = c}) (F : ι → E) :
    Measurable fun ξ => F (cellOf ξ) := by
  intro t _
  have e : (fun ξ => F (cellOf ξ)) ⁻¹' t = ⋃ c ∈ {c | F c ∈ t}, {ξ | cellOf ξ = c} := by
    ext ξ
    simp
  rw [e]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun c _ => hc c

/-- **The cell weight** `μ_i(c) = ∫_{B_Ξ ∩ cell c} w_i`. -/
def cellMass (k R Ξ : ℝ) (K : Fin 6 → R2 → ℂ) (cellOf : R2 → ι) (i : Fin 6) (c : ι) : ℝ :=
  ∫ ξ in closedBall (0 : R2) Ξ, faceWeight k R K i ξ * (if cellOf ξ = c then 1 else 0)

omit [Fintype ι] in
theorem cellMass_nonneg (k R Ξ : ℝ) (K : Fin 6 → R2 → ℂ) (cellOf : R2 → ι) (i : Fin 6) (c : ι) :
    0 ≤ cellMass k R Ξ K cellOf i c :=
  integral_nonneg fun ξ => mul_nonneg (faceWeight_nonneg k R K i ξ) (by split_ifs <;> norm_num)

/-- `∫_{B_Ξ} w_i F(cellOf) = Σ_c μ_i(c) F(c)`. -/
theorem setIntegral_faceWeight_comp {k R Ξ : ℝ} {K : Fin 6 → R2 → ℂ} {cellOf : R2 → ι}
    (hc : ∀ c, MeasurableSet {ξ | cellOf ξ = c}) {i : Fin 6}
    (hK : Integrable (faceWeight k R K i)) (F : ι → ℝ) :
    IntegrableOn (fun ξ => faceWeight k R K i ξ * F (cellOf ξ)) (closedBall (0 : R2) Ξ) ∧
      ∫ ξ in closedBall (0 : R2) Ξ, faceWeight k R K i ξ * F (cellOf ξ) =
        ∑ c, cellMass k R Ξ K cellOf i c * F c :=
  integral_mul_comp_cellOf hc hK.integrableOn F

theorem sum_cellMass_le {k R Ξ : ℝ} {K : Fin 6 → R2 → ℂ} {cellOf : R2 → ι}
    (hc : ∀ c, MeasurableSet {ξ | cellOf ξ = c}) {i : Fin 6}
    (hK : Integrable (faceWeight k R K i)) :
    ∑ c, cellMass k R Ξ K cellOf i c ≤ faceWeightMass k R K i := by
  have h := (setIntegral_faceWeight_comp (Ξ := Ξ) hc hK fun _ => 1).2
  simp only [mul_one] at h
  rw [← h]
  exact setIntegral_le_integral hK (Eventually.of_forall fun ξ => faceWeight_nonneg k R K i ξ)

end Partition

/-! ### Section 3: the square grid on `[-Ξ, Ξ]²` and its cell points in `B_Ξ` -/

section Square

/-- The index of `x ∈ [-Ξ, Ξ]` among `n + 1` equal intervals (the right end goes to the last). -/
def sqIdx (Ξ : ℝ) (n : ℕ) (x : ℝ) : Fin (n + 1) :=
  ⟨min ⌊(x + Ξ) / (2 * Ξ / (n + 1))⌋₊ n, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The square cell of `ξ`: `(n + 1)²` cells of side `h = 2Ξ/(n + 1)`. -/
def sqCell (Ξ : ℝ) (n : ℕ) (ξ : R2) : Fin (n + 1) × Fin (n + 1) :=
  (sqIdx Ξ n (ξ 0), sqIdx Ξ n (ξ 1))

/-- The midpoint of the `a`-th interval. -/
def sqMid (Ξ : ℝ) (n : ℕ) (a : Fin (n + 1)) : ℝ :=
  -Ξ + ((a : ℝ) + 1 / 2) * (2 * Ξ / (n + 1))

/-- The centre of a square cell. -/
def sqPt (Ξ : ℝ) (n : ℕ) (c : Fin (n + 1) × Fin (n + 1)) : R2 :=
  !₂[sqMid Ξ n c.1, sqMid Ξ n c.2]

/-- The collocation point of a cell: its centre, pulled radially into `B_Ξ`. -/
def sqCenter (Ξ : ℝ) (n : ℕ) (c : Fin (n + 1) × Fin (n + 1)) : R2 :=
  min 1 (Ξ / ‖sqPt Ξ n c‖) • sqPt Ξ n c

theorem measurable_sqIdx (Ξ : ℝ) (n : ℕ) : Measurable (sqIdx Ξ n) := by
  have h1 : Measurable fun x : ℝ => ⌊(x + Ξ) / (2 * Ξ / (n + 1))⌋₊ :=
    ((measurable_id.add_const Ξ).div_const _).nat_floor
  exact (measurable_from_nat (f := fun m : ℕ =>
    (⟨min m n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)))).comp h1

theorem measurableSet_sqCell (Ξ : ℝ) (n : ℕ) (c : Fin (n + 1) × Fin (n + 1)) :
    MeasurableSet {ξ : R2 | sqCell Ξ n ξ = c} := by
  have e : {ξ : R2 | sqCell Ξ n ξ = c} =
      (fun ξ : R2 => sqIdx Ξ n (ξ 0)) ⁻¹' {c.1} ∩ (fun ξ : R2 => sqIdx Ξ n (ξ 1)) ⁻¹' {c.2} := by
    ext ξ
    simp [sqCell, Prod.ext_iff]
  rw [e]
  have h0 : Measurable fun ξ : R2 => ξ 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have h1 : Measurable fun ξ : R2 => ξ 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  exact (((measurable_sqIdx Ξ n).comp h0) (measurableSet_singleton _)).inter
    (((measurable_sqIdx Ξ n).comp h1) (measurableSet_singleton _))

theorem abs_sub_sqMid_le {Ξ : ℝ} (hΞ : 0 < Ξ) (n : ℕ) {x : ℝ} (hx : |x| ≤ Ξ) :
    |x - sqMid Ξ n (sqIdx Ξ n x)| ≤ Ξ / (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  set h := 2 * Ξ / (n + 1) with hh
  have hpos : 0 < h := by positivity
  set t := (x + Ξ) / h with ht
  have hx1 := neg_abs_le x
  have hx2 := le_abs_self x
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
  have htn : t ≤ n + 1 := by
    rw [ht, div_le_iff₀ hpos, hh]
    field_simp
    linarith
  set m := min ⌊t⌋₊ n with hm
  have hmt : (m : ℝ) ≤ t := by
    have : (m : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast min_le_left _ _
    exact this.trans (Nat.floor_le ht0)
  have htm : t ≤ m + 1 := by
    rcases le_total ⌊t⌋₊ n with hle | hle
    · rw [hm, min_eq_left hle]
      exact (Nat.lt_floor_add_one t).le
    · rw [hm, min_eq_right hle]
      exact htn
  have hxt : x = -Ξ + t * h := by
    rw [ht]; field_simp; ring
  have hmid : sqMid Ξ n (sqIdx Ξ n x) = -Ξ + ((m : ℝ) + 1 / 2) * h := rfl
  rw [hmid, hxt, show -Ξ + t * h - (-Ξ + ((m : ℝ) + 1 / 2) * h) = (t - m - 1 / 2) * h by ring,
    abs_mul, abs_of_pos hpos]
  have : |t - m - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |t - m - 1 / 2| * h ≤ 1 / 2 * h := by gcongr
    _ = Ξ / (n + 1) := by rw [hh]; ring

theorem abs_apply_le_of_mem_closedBall {Ξ : ℝ} {ξ : R2} (hξ : ξ ∈ closedBall (0 : R2) Ξ)
    (m : Fin 2) : |ξ m| ≤ Ξ := by
  have h1 : ‖ξ‖ ≤ Ξ := by simpa [mem_closedBall, dist_zero_right] using hξ
  have h2 : |ξ m| ≤ ‖ξ‖ := by
    have := PiLp.norm_apply_le ξ m
    simpa [Real.norm_eq_abs] using this
  linarith

theorem dist_sqPt_le {Ξ : ℝ} (hΞ : 0 < Ξ) (n : ℕ) {ξ : R2} (hξ : ξ ∈ closedBall (0 : R2) Ξ) :
    dist ξ (sqPt Ξ n (sqCell Ξ n ξ)) ≤ 2 * Ξ / (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h0 := abs_sub_sqMid_le hΞ n (abs_apply_le_of_mem_closedBall hξ 0)
  have h1 := abs_sub_sqMid_le hΞ n (abs_apply_le_of_mem_closedBall hξ 1)
  rw [EuclideanSpace.dist_eq]
  have hb : 0 ≤ 2 * Ξ / (n + 1) := by positivity
  refine Real.sqrt_le_iff.mpr ⟨hb, ?_⟩
  simp only [Fin.sum_univ_two, Real.dist_eq, sqPt, sqCell]
  change |ξ.ofLp 0 - sqMid Ξ n (sqIdx Ξ n (ξ 0))| ^ 2 +
    |ξ.ofLp 1 - sqMid Ξ n (sqIdx Ξ n (ξ 1))| ^ 2 ≤ (2 * Ξ / (n + 1)) ^ 2
  rw [sq_abs, sq_abs]
  have hq0 : (ξ.ofLp 0 - sqMid Ξ n (sqIdx Ξ n (ξ 0))) ^ 2 ≤ (Ξ / (n + 1)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hq1 : (ξ.ofLp 1 - sqMid Ξ n (sqIdx Ξ n (ξ 1))) ^ 2 ≤ (Ξ / (n + 1)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have : (2 * Ξ / (n + 1)) ^ 2 = 4 * (Ξ / (n + 1)) ^ 2 := by ring
  rw [this]
  nlinarith [sq_nonneg (Ξ / (n + 1))]

theorem norm_sqCenter_le {Ξ : ℝ} (hΞ : 0 ≤ Ξ) (n : ℕ) (c : Fin (n + 1) × Fin (n + 1)) :
    ‖sqCenter Ξ n c‖ ≤ Ξ := by
  unfold sqCenter
  set p := sqPt Ξ n c
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
  rcases eq_or_lt_of_le (norm_nonneg p) with hp | hp
  · rw [← hp, mul_zero]; exact hΞ
  · calc min 1 (Ξ / ‖p‖) * ‖p‖ ≤ Ξ / ‖p‖ * ‖p‖ := by gcongr; exact min_le_right _ _
      _ = Ξ := by field_simp

theorem sqCenter_mem {Ξ : ℝ} (hΞ : 0 ≤ Ξ) (n : ℕ) (c : Fin (n + 1) × Fin (n + 1)) :
    sqCenter Ξ n c ∈ closedBall (0 : R2) Ξ := by
  simpa [mem_closedBall, dist_zero_right] using norm_sqCenter_le hΞ n c

/-- Pulling a point `p` radially into `B_Ξ` at most doubles its distance to a point of `B_Ξ`. -/
theorem dist_radial_le {Ξ : ℝ} {ξ p : R2} (hξ : ‖ξ‖ ≤ Ξ) :
    dist ξ (min 1 (Ξ / ‖p‖) • p) ≤ 2 * dist ξ p := by
  have hpq : dist p (min 1 (Ξ / ‖p‖) • p) ≤ dist ξ p := by
    rw [dist_eq_norm, show p - min 1 (Ξ / ‖p‖) • p = (1 - min 1 (Ξ / ‖p‖)) • p by
      rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    have hd : ‖p‖ - ‖ξ‖ ≤ dist ξ p := by
      rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le p ξ
    rcases eq_or_lt_of_le (norm_nonneg p) with h0 | h0
    · rw [← h0, mul_zero]; exact dist_nonneg
    rcases le_total ‖p‖ Ξ with hp | hp
    · have : min 1 (Ξ / ‖p‖) = 1 := min_eq_left ((one_le_div h0).mpr hp)
      rw [this, sub_self, zero_mul]; exact dist_nonneg
    · have : min 1 (Ξ / ‖p‖) = Ξ / ‖p‖ := min_eq_right ((div_le_one h0).mpr hp)
      rw [this, sub_mul, one_mul, div_mul_cancel₀ _ h0.ne']
      linarith
  calc dist ξ (min 1 (Ξ / ‖p‖) • p) ≤ dist ξ p + dist p (min 1 (Ξ / ‖p‖) • p) :=
        dist_triangle _ _ _
    _ ≤ 2 * dist ξ p := by linarith

/-- **Mesh of the square grid.** Every `ξ ∈ B_Ξ` is within `4Ξ/(n + 1)` of the collocation
point of its cell. -/
theorem dist_sqCenter_le {Ξ : ℝ} (hΞ : 0 < Ξ) (n : ℕ) {ξ : R2}
    (hξ : ξ ∈ closedBall (0 : R2) Ξ) :
    dist ξ (sqCenter Ξ n (sqCell Ξ n ξ)) ≤ 4 * Ξ / (n + 1) := by
  have hξ' : ‖ξ‖ ≤ Ξ := by simpa [mem_closedBall, dist_zero_right] using hξ
  refine (dist_radial_le hξ').trans ?_
  have := dist_sqPt_le hΞ n hξ
  have e : 4 * Ξ / (n + 1) = 2 * (2 * Ξ / (n + 1)) := by ring
  rw [e]
  linarith

end Square

/-! ### Section 4: the grid solver and the choice-free reconstruction -/

section Solver

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The collocation matrix**
`C_{(j,c),(i,c')} = ∫_{B_Ξ ∩ cell c'} K_i(ξ) B'_j(z_c)_i(ξ) k² dξ` (`z_c` the cell point). -/
def colMat (k Ξ : ℝ) (K : Fin 6 → R2 → ℂ) (B' : Fin 6 → R2 → Fin 6 → R2 → ℂ)
    (cellOf : R2 → ι) (z : ι → R2) : Matrix (Fin 6 × ι) (Fin 6 × ι) ℂ :=
  Matrix.of fun p q => ∫ ξ in closedBall (0 : R2) Ξ,
    K q.1 ξ * B' p.1 (z p.2) q.1 ξ * ((k ^ 2 : ℝ) : ℂ) * (if cellOf ξ = q.2 then 1 else 0)

/-- The collocated operator `I - C` of the truncated `h`-equation. -/
def gridL (k Ξ : ℝ) (K : Fin 6 → R2 → ℂ) (B' : Fin 6 → R2 → Fin 6 → R2 → ℂ)
    (cellOf : R2 → ι) (z : ι → R2) : Matrix (Fin 6 × ι) (Fin 6 × ι) ℂ :=
  1 - colMat k Ξ K B' cellOf z

/-- The collocated free term `A₀'_j(z_c)`. -/
def gridRhs (A₀' : Fin 6 → R2 → ℂ) (z : ι → R2) : Fin 6 × ι → ℂ :=
  fun p => A₀' p.1 (z p.2)

/-- Residual weights `μ_j(c)/m_j`. -/
def resWeight (k R Ξ : ℝ) (K : Fin 6 → R2 → ℂ) (cellOf : R2 → ι) : Fin 6 × ι → ℝ :=
  fun p => cellMass k R Ξ K cellOf p.1 p.2 / faceWeightMass k R K p.1

/-- Penalty weights `μ_i(c)/m_i + 1/D`, `D = 6 · #cells` (strictly positive). -/
def penWeight (k R Ξ : ℝ) (K : Fin 6 → R2 → ℂ) (cellOf : R2 → ι) : Fin 6 × ι → ℝ :=
  fun p => resWeight k R Ξ K cellOf p + (Fintype.card (Fin 6 × ι) : ℝ)⁻¹

/-- **The grid Tikhonov solution** (Cramer's rule, `tikSol`). -/
def gridSol (k R Ξ α : ℝ) (K A₀' : Fin 6 → R2 → ℂ) (B' : Fin 6 → R2 → Fin 6 → R2 → ℂ)
    (cellOf : R2 → ι) (z : ι → R2) : Fin 6 × ι → ℂ :=
  tikSol (gridL k Ξ K B' cellOf z) (gridRhs A₀' z) (resWeight k R Ξ K cellOf)
    (penWeight k R Ξ K cellOf) α

/-- The piecewise-constant function with value `v (i, c)` on cell `c`. -/
def embedGrid (cellOf : R2 → ι) (v : Fin 6 × ι → ℂ) : Fin 6 → R2 → ℂ :=
  fun i ξ => v (i, cellOf ξ)

/-- The regularisation parameter `α = (ε/G)²`. -/
def regParam (G ε : ℝ) : ℝ := (ε / G) ^ 2

/-- **The grid reconstruction** from coefficients: the value read off the piecewise-constant
Tikhonov solution. No selection: every step is an explicit formula. -/
def noisyReconGrid (k R Ξ G ε : ℝ) (cellOf : R2 → ι) (z : ι → R2) (K A₀' : Fin 6 → R2 → ℂ)
    (B' : Fin 6 → R2 → Fin 6 → R2 → ℂ) (P₀' : ℂ) (P' : Fin 6 → R2 → ℂ) : ℂ :=
  truncValue k Ξ K P₀' P' (embedGrid cellOf (gridSol k R Ξ (regParam G ε) K A₀' B' cellOf z))

/-- **The choice-free reconstruction** on the square grid with `(n + 1)²` cells. -/
def noisyReconChoiceFree (k R Ξ G ε : ℝ) (n : ℕ) (K A₀' : Fin 6 → R2 → ℂ)
    (B' : Fin 6 → R2 → Fin 6 → R2 → ℂ) (P₀' : ℂ) (P' : Fin 6 → R2 → ℂ) : ℂ :=
  noisyReconGrid k R Ξ G ε (sqCell Ξ n) (sqCenter Ξ n) K A₀' B' P₀' P'

/-- **The choice-free data-only reconstruction** of `𝓕(1_X η)(ξ₀/2π)` from far-field data `A`
(same coefficients as `dataRecon`, `dataReconL2`; grid resolution `n`). -/
def dataReconChoiceFree (k a R : ℝ) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ) (ξ₀ : R3) {s : ℝ}
    (hs : 0 < s) (Ξ G ε : ℝ) (N n : ℕ) (A : R3 → R3 → ℂ) : ℂ :=
  noisyReconChoiceFree k R Ξ G ε n (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
    (noisyA₀ k A ξ₀ s N) (noisyB k Ξ A N)
    (noisyPair k A (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s) N) (noisyFaceP k A ξ₀ s N)

/-- The residual of the truncated equation at the cell point `z_c`, with the cell value `v`. -/
def discRes (k Ξ : ℝ) (K A₀' : Fin 6 → R2 → ℂ) (B' : Fin 6 → R2 → Fin 6 → R2 → ℂ)
    (cellOf : R2 → ι) (z : ι → R2) (v : Fin 6 × ι → ℂ) (p : Fin 6 × ι) : ℂ :=
  v p - A₀' p.1 (z p.2) - ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
    K i ξ * (B' p.1 (z p.2) i ξ * (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf v i ξ))

/-- The matrix residual is the residual at the cell points. -/
theorem gridL_mulVec_sub {k Ξ : ℝ} {K A₀' : Fin 6 → R2 → ℂ}
    {B' : Fin 6 → R2 → Fin 6 → R2 → ℂ} {cellOf : R2 → ι} {z : ι → R2}
    (hc : ∀ c, MeasurableSet {ξ | cellOf ξ = c})
    (hint : ∀ (p : Fin 6 × ι) (i : Fin 6), IntegrableOn
      (fun ξ => K i ξ * B' p.1 (z p.2) i ξ * ((k ^ 2 : ℝ) : ℂ)) (closedBall (0 : R2) Ξ))
    (v : Fin 6 × ι → ℂ) (p : Fin 6 × ι) :
    (gridL k Ξ K B' cellOf z *ᵥ v) p - gridRhs A₀' z p = discRes k Ξ K A₀' B' cellOf z v p := by
  have hrow : (colMat k Ξ K B' cellOf z *ᵥ v) p = ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
      K i ξ * (B' p.1 (z p.2) i ξ * (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf v i ξ)) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := (integral_mul_comp_cellOf hc (hint p i) fun c => v (i, c)).2
    have e : (fun ξ => K i ξ * (B' p.1 (z p.2) i ξ * (((k ^ 2 : ℝ) : ℂ) *
        embedGrid cellOf v i ξ))) =
        fun ξ => K i ξ * B' p.1 (z p.2) i ξ * ((k ^ 2 : ℝ) : ℂ) * v (i, cellOf ξ) :=
      funext fun ξ => by simp only [embedGrid]; ring
    rw [e, h]
    simp only [colMat, Matrix.of_apply]
  rw [gridL, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hrow, discRes, gridRhs]
  ring

/-- **Transfer: grid bounds give weighted-`L²` admissibility.** If the cell values satisfy
`Σ_c μ_i(c)|v_{i,c}|² ≤ G² m_i`, the residuals at the cell points satisfy
`Σ_c μ_j(c)|r_{j,c}|² ≤ E² m_j`, and the coefficients move by at most `βA`, `βB` between a
point of `B_Ξ` and its cell point, then the piecewise-constant function is weighted-`L²`
admissible with `G` and `ε = 2(E + βA + k² βB G Σ m_i)`. -/
theorem noisyAdmissibleL2_embedGrid {k R Ξ : ℝ} (hR : 0 ≤ R) {K A₀' P' : Fin 6 → R2 → ℂ}
    {B' : Fin 6 → R2 → Fin 6 → R2 → ℂ} {cellOf : R2 → ι} {z : ι → R2}
    (hc : ∀ c, MeasurableSet {ξ | cellOf ξ = c}) (hK : ∀ i, Integrable (faceWeight k R K i))
    {v : Fin 6 × ι → ℂ}
    (hB' : ∀ j ξ' i, IntegrableOn (fun ξ => K i ξ * (B' j ξ' i ξ *
      (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf v i ξ))) (closedBall (0 : R2) Ξ))
    (hP' : ∀ i, IntegrableOn (fun ξ => K i ξ * (P' i ξ *
      (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf v i ξ))) (closedBall (0 : R2) Ξ))
    {G E βA βB : ℝ} (hG : 0 ≤ G) (hE : 0 ≤ E) (hβA : 0 ≤ βA) (hβB : 0 ≤ βB)
    (hvG : ∀ i, ∑ c, cellMass k R Ξ K cellOf i c * ‖v (i, c)‖ ^ 2 ≤
      G ^ 2 * faceWeightMass k R K i)
    (hres : ∀ j, ∑ c, cellMass k R Ξ K cellOf j c *
      ‖discRes k Ξ K A₀' B' cellOf z v (j, c)‖ ^ 2 ≤ E ^ 2 * faceWeightMass k R K j)
    (hA : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ‖A₀' j ξ' - A₀' j (z (cellOf ξ'))‖ ≤ βA)
    (hB : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖B' j ξ' i ξ - B' j (z (cellOf ξ')) i ξ‖ ≤ βB) :
    NoisyAdmissibleL2 k R Ξ G (2 * (E + (βA + k ^ 2 * βB * (G * ∑ i, faceWeightMass k R K i))))
      K A₀' B' P' (embedGrid cellOf v) := by
  set β := βA + k ^ 2 * βB * (G * ∑ i, faceWeightMass k R K i) with hβ
  have hm0 := fun i => faceWeightMass_nonneg k R K i
  have hβ0 : 0 ≤ β := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hm0 i
    positivity
  have hgm : ∀ i, AEStronglyMeasurable (embedGrid cellOf v i) volume := fun i =>
    (measurable_comp_cellOf hc fun c => v (i, c)).aestronglyMeasurable
  have hg2 : ∀ i, IntegrableOn (fun ξ => faceWeight k R K i ξ * ‖embedGrid cellOf v i ξ‖ ^ 2)
      (closedBall (0 : R2) Ξ) ∧ ∫ ξ in closedBall (0 : R2) Ξ,
        faceWeight k R K i ξ * ‖embedGrid cellOf v i ξ‖ ^ 2 =
        ∑ c, cellMass k R Ξ K cellOf i c * ‖v (i, c)‖ ^ 2 := fun i =>
    setIntegral_faceWeight_comp hc (hK i) fun c => ‖v (i, c)‖ ^ 2
  have hgG : ∀ i, ∫ ξ in closedBall (0 : R2) Ξ, faceWeight k R K i ξ *
      ‖embedGrid cellOf v i ξ‖ ^ 2 ≤ G ^ 2 * faceWeightMass k R K i := fun i => by
    rw [(hg2 i).2]; exact hvG i
  have hgL1 := fun i => setIntegral_mul_norm_le_of_sq (faceWeight_nonneg k R K i) (hK i)
    (hgm i) (hg2 i).1 hG (hgG i)
  refine ⟨hgm, fun i => (hg2 i).1, hgG, hB', hP', fun j ξ' => embedGrid cellOf v j ξ' -
    A₀' j ξ' - ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
      K i ξ * (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf v i ξ)),
    fun j => Eventually.of_forall fun ξ' _ => by ring,
    fun j ξ' => ‖discRes k Ξ K A₀' B' cellOf z v (j, cellOf ξ')‖ + β, ?_,
    fun j => (measurable_comp_cellOf hc
      fun c => ‖discRes k Ξ K A₀' B' cellOf z v (j, c)‖ + β).aestronglyMeasurable,
    fun j => (setIntegral_faceWeight_comp hc (hK j)
      fun c => (‖discRes k Ξ K A₀' B' cellOf z v (j, c)‖ + β) ^ 2).1, ?_⟩
  · intro j
    refine Eventually.of_forall fun ξ' hξ' => ?_
    have hdiff : ∀ i, ‖(∫ ξ in closedBall (0 : R2) Ξ,
        K i ξ * (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf v i ξ))) -
        ∫ ξ in closedBall (0 : R2) Ξ, K i ξ * (B' j (z (cellOf ξ')) i ξ *
          (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf v i ξ))‖ ≤
        k ^ 2 * βB * (G * faceWeightMass k R K i) := by
      intro i
      rw [← integral_sub (hB' j ξ' i) (hB' j (z (cellOf ξ')) i)]
      refine (norm_integral_le_of_norm_le ((hgL1 i).1.const_mul (k ^ 2 * βB)) ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
        have e : K i ξ * (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf v i ξ)) -
            K i ξ * (B' j (z (cellOf ξ')) i ξ * (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf v i ξ)) =
            K i ξ * ((B' j ξ' i ξ - B' j (z (cellOf ξ')) i ξ) *
              (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf v i ξ)) := by ring
        rw [e, norm_mul, norm_mul, norm_mul, norm_ofReal_kSq]
        have h1 := hB j ξ' hξ' i ξ hξ
        have h2 := norm_le_faceWeight hR k K i ξ
        calc ‖K i ξ‖ * (‖B' j ξ' i ξ - B' j (z (cellOf ξ')) i ξ‖ *
              (k ^ 2 * ‖embedGrid cellOf v i ξ‖))
            ≤ faceWeight k R K i ξ * (βB * (k ^ 2 * ‖embedGrid cellOf v i ξ‖)) :=
              mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
                (faceWeight_nonneg k R K i ξ)
          _ = k ^ 2 * βB * (faceWeight k R K i ξ * ‖embedGrid cellOf v i ξ‖) := by ring
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hgL1 i).2 (by positivity)
    have hsum := (norm_sum_le Finset.univ _).trans
      (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hdiff i)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have e : embedGrid cellOf v j ξ' - A₀' j ξ' - ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
        K i ξ * (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf v i ξ)) =
        discRes k Ξ K A₀' B' cellOf z v (j, cellOf ξ') - (A₀' j ξ' - A₀' j (z (cellOf ξ'))) -
        ∑ i : Fin 6, ((∫ ξ in closedBall (0 : R2) Ξ,
          K i ξ * (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf v i ξ))) -
          ∫ ξ in closedBall (0 : R2) Ξ, K i ξ * (B' j (z (cellOf ξ')) i ξ *
            (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf v i ξ))) := by
      rw [Finset.sum_sub_distrib, discRes]
      simp only [embedGrid]
      ring
    beta_reduce
    rw [e]
    have hAj := hA j ξ' hξ'
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) hsum).trans ?_
    rw [hβ]
    linarith
  · intro j
    rw [(setIntegral_faceWeight_comp hc (hK j)
      fun c => (‖discRes k Ξ K A₀' B' cellOf z v (j, c)‖ + β) ^ 2).2]
    have h1 : ∀ c, cellMass k R Ξ K cellOf j c *
        (‖discRes k Ξ K A₀' B' cellOf z v (j, c)‖ + β) ^ 2 ≤
        2 * (cellMass k R Ξ K cellOf j c * ‖discRes k Ξ K A₀' B' cellOf z v (j, c)‖ ^ 2) +
          2 * β ^ 2 * cellMass k R Ξ K cellOf j c := fun c => by
      have h0 := cellMass_nonneg k R Ξ K cellOf j c
      have := mul_nonneg h0 (sq_nonneg (‖discRes k Ξ K A₀' B' cellOf z v (j, c)‖ - β))
      nlinarith
    refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 := hres j
    have h3 := sum_cellMass_le (Ξ := Ξ) hc (hK j)
    have h4 := hm0 j
    have key : (2 * (E + β)) ^ 2 * faceWeightMass k R K j =
        2 * (E ^ 2 * faceWeightMass k R K j) + 2 * β ^ 2 * faceWeightMass k R K j +
          (2 * E ^ 2 + 8 * E * β + 2 * β ^ 2) * faceWeightMass k R K j := by ring
    have h5 : 0 ≤ (2 * E ^ 2 + 8 * E * β + 2 * β ^ 2) * faceWeightMass k R K j := by positivity
    have h6 : 2 * β ^ 2 * ∑ c, cellMass k R Ξ K cellOf j c ≤
        2 * β ^ 2 * faceWeightMass k R K j := by gcongr
    linarith

omit [DecidableEq ι] in
/-- `Σ_c μ_c f_c ≤ T m` from `Σ_c (μ_c/m) f_c ≤ T` and `Σ_c μ_c ≤ m` (also for `m = 0`). -/
theorem sum_mul_le_of_div {μ f : ι → ℝ} {m T : ℝ} (hμ : ∀ c, 0 ≤ μ c) (hμm : ∑ c, μ c ≤ m)
    (hT : ∑ c, μ c / m * f c ≤ T) : ∑ c, μ c * f c ≤ T * m := by
  rcases eq_or_lt_of_le ((Finset.sum_nonneg fun c _ => hμ c).trans hμm) with hm | hm
  · have h0 : ∀ c, μ c = 0 := fun c => le_antisymm
      ((Finset.single_le_sum (fun c _ => hμ c) (Finset.mem_univ c)).trans
        (hμm.trans hm.symm.le)) (hμ c)
    simp [h0, ← hm]
  · have e : ∑ c, μ c * f c = m * ∑ c, μ c / m * f c := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by field_simp
    rw [e, mul_comm T]
    exact mul_le_mul_of_nonneg_left hT hm.le

/-- **Discrete Tikhonov bounds.** If some grid vector `v₀` has residuals `≤ E₀` and values
`≤ G₀` at all cell points, the grid solution satisfies, face by face,
`Σ_c μ_j(c)|r_{j,c}|² ≤ (6E₀² + 7αG₀²) m_j` and `Σ_c μ_i(c)|v_{i,c}|² ≤ (6E₀² + 7αG₀²)/α · m_i`. -/
theorem gridSol_bounds [Nonempty ι] {k R Ξ α : ℝ} (hα : 0 < α) {K A₀' : Fin 6 → R2 → ℂ}
    {B' : Fin 6 → R2 → Fin 6 → R2 → ℂ} {cellOf : R2 → ι} {z : ι → R2}
    (hc : ∀ c, MeasurableSet {ξ | cellOf ξ = c}) (hK : ∀ i, Integrable (faceWeight k R K i))
    (hint : ∀ (p : Fin 6 × ι) (i : Fin 6), IntegrableOn
      (fun ξ => K i ξ * B' p.1 (z p.2) i ξ * ((k ^ 2 : ℝ) : ℂ)) (closedBall (0 : R2) Ξ))
    (v₀ : Fin 6 × ι → ℂ) {E₀ G₀ : ℝ}
    (hE₀ : ∀ p, ‖discRes k Ξ K A₀' B' cellOf z v₀ p‖ ≤ E₀) (hG₀ : ∀ p, ‖v₀ p‖ ≤ G₀) :
    (∀ j, ∑ c, cellMass k R Ξ K cellOf j c *
      ‖discRes k Ξ K A₀' B' cellOf z (gridSol k R Ξ α K A₀' B' cellOf z) (j, c)‖ ^ 2 ≤
        (6 * E₀ ^ 2 + 7 * α * G₀ ^ 2) * faceWeightMass k R K j) ∧
    (∀ i, ∑ c, cellMass k R Ξ K cellOf i c * ‖gridSol k R Ξ α K A₀' B' cellOf z (i, c)‖ ^ 2 ≤
        (6 * E₀ ^ 2 + 7 * α * G₀ ^ 2) / α * faceWeightMass k R K i) := by
  set L := gridL k Ξ K B' cellOf z with hL
  set a := gridRhs A₀' z with ha
  set w := resWeight k R Ξ K cellOf with hw
  set q := penWeight k R Ξ K cellOf with hq
  set v := gridSol k R Ξ α K A₀' B' cellOf z with hv
  set Jb := 6 * E₀ ^ 2 + 7 * α * G₀ ^ 2 with hJb
  obtain ⟨p₀⟩ : Nonempty (Fin 6 × ι) := inferInstance
  have hE0 : 0 ≤ E₀ := (norm_nonneg _).trans (hE₀ p₀)
  have hG0 : 0 ≤ G₀ := (norm_nonneg _).trans (hG₀ p₀)
  have hw0 : ∀ p, 0 ≤ w p := fun p =>
    div_nonneg (cellMass_nonneg k R Ξ K cellOf p.1 p.2) (faceWeightMass_nonneg k R K p.1)
  have hcard : (0 : ℝ) < (Fintype.card (Fin 6 × ι) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hq0 : ∀ p, 0 < q p := fun p => add_pos_of_nonneg_of_pos (hw0 p) (inv_pos.mpr hcard)
  have hres : ∀ u p, (L *ᵥ u) p - a p = discRes k Ξ K A₀' B' cellOf z u p :=
    gridL_mulVec_sub hc hint
  have hJ : tikJ L a w q α v ≤ tikJ L a w q α v₀ := tikJ_tikSol_le L a hα hw0 hq0 v₀
  have hsw : ∀ j, ∑ c, w (j, c) ≤ 1 := fun j => by
    simp only [hw, resWeight]
    rw [← Finset.sum_div]
    exact div_le_one_of_le₀ (sum_cellMass_le hc (hK j)) (faceWeightMass_nonneg k R K j)
  have hsw6 : ∑ p, w p ≤ 6 := by
    rw [Fintype.sum_prod_type]
    calc ∑ j : Fin 6, ∑ c, w (j, c) ≤ ∑ _j : Fin 6, (1 : ℝ) := Finset.sum_le_sum fun j _ => hsw j
      _ = 6 := by simp
  have hsq7 : ∑ p, q p ≤ 7 := by
    have e : ∑ p, q p = ∑ p, w p + 1 := by
      simp only [hq, penWeight, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rw [mul_inv_cancel₀ hcard.ne']
    rw [e]; linarith
  have hJ0 : tikJ L a w q α v₀ ≤ Jb := by
    unfold tikJ
    have h1 : ∑ p, w p * ‖(L *ᵥ v₀) p - a p‖ ^ 2 ≤ ∑ p, w p * E₀ ^ 2 :=
      Finset.sum_le_sum fun p _ => by
        rw [hres]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hE₀ p) 2) (hw0 p)
    have h2 : ∑ p, q p * ‖v₀ p‖ ^ 2 ≤ ∑ p, q p * G₀ ^ 2 :=
      Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG₀ p) 2) (hq0 p).le
    rw [← Finset.sum_mul] at h1 h2
    have h3 : (∑ p, w p) * E₀ ^ 2 ≤ 6 * E₀ ^ 2 := by gcongr
    have h4 : α * ((∑ p, q p) * G₀ ^ 2) ≤ α * (7 * G₀ ^ 2) := by gcongr
    have h5 : α * ∑ p, q p * ‖v₀ p‖ ^ 2 ≤ α * ((∑ p, q p) * G₀ ^ 2) :=
      mul_le_mul_of_nonneg_left h2 hα.le
    rw [hJb]
    linarith
  have hJv : tikJ L a w q α v ≤ Jb := hJ.trans hJ0
  have hJb0 : 0 ≤ Jb := by positivity
  have hpen0 : 0 ≤ α * ∑ p, q p * ‖v p‖ ^ 2 :=
    mul_nonneg hα.le (Finset.sum_nonneg fun p _ => mul_nonneg (hq0 p).le (sq_nonneg _))
  have hres0 : 0 ≤ ∑ p, w p * ‖(L *ᵥ v) p - a p‖ ^ 2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hw0 p) (sq_nonneg _)
  refine ⟨fun j => ?_, fun i => ?_⟩
  · refine sum_mul_le_of_div (fun c => cellMass_nonneg k R Ξ K cellOf j c)
      (sum_cellMass_le hc (hK j)) ?_
    have hsub : ∑ c, w (j, c) * ‖(L *ᵥ v) (j, c) - a (j, c)‖ ^ 2 ≤
        ∑ p, w p * ‖(L *ᵥ v) p - a p‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun j => ∑ c, w (j, c) * ‖(L *ᵥ v) (j, c) - a (j, c)‖ ^ 2)
        (fun j _ => Finset.sum_nonneg fun c _ => mul_nonneg (hw0 _) (sq_nonneg _))
        (Finset.mem_univ j)
    simp only [hres] at hsub
    have : tikJ L a w q α v = ∑ p, w p * ‖(L *ᵥ v) p - a p‖ ^ 2 +
        α * ∑ p, q p * ‖v p‖ ^ 2 := rfl
    simp only [hres] at this
    calc ∑ c, cellMass k R Ξ K cellOf j c / faceWeightMass k R K j *
          ‖discRes k Ξ K A₀' B' cellOf z v (j, c)‖ ^ 2
        = ∑ c, w (j, c) * ‖discRes k Ξ K A₀' B' cellOf z v (j, c)‖ ^ 2 := rfl
      _ ≤ Jb := by linarith
  · have hsub : ∑ c, q (i, c) * ‖v (i, c)‖ ^ 2 ≤ ∑ p, q p * ‖v p‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun i => ∑ c, q (i, c) * ‖v (i, c)‖ ^ 2)
        (fun i _ => Finset.sum_nonneg fun c _ => mul_nonneg (hq0 _).le (sq_nonneg _))
        (Finset.mem_univ i)
    have hwq : ∑ c, w (i, c) * ‖v (i, c)‖ ^ 2 ≤ ∑ c, q (i, c) * ‖v (i, c)‖ ^ 2 :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (inv_pos.mpr hcard).le) (sq_nonneg _)
    have : tikJ L a w q α v = ∑ p, w p * ‖(L *ᵥ v) p - a p‖ ^ 2 +
        α * ∑ p, q p * ‖v p‖ ^ 2 := rfl
    refine sum_mul_le_of_div (fun c => cellMass_nonneg k R Ξ K cellOf i c)
      (sum_cellMass_le hc (hK i)) ?_
    rw [le_div_iff₀ hα]
    calc (∑ c, cellMass k R Ξ K cellOf i c / faceWeightMass k R K i * ‖v (i, c)‖ ^ 2) * α
        = α * ∑ c, w (i, c) * ‖v (i, c)‖ ^ 2 := by rw [mul_comm]; rfl
      _ ≤ α * ∑ p, q p * ‖v p‖ ^ 2 := by gcongr; exact hwq.trans hsub
      _ ≤ Jb := by linarith

end Solver

/-! ### Section 5: the AF1a error chain for any weighted-`L²` admissible `g` -/

section Chain

variable {X : Set R3} {R : ℝ}

/-- **The AF1a bound for a given admissible `g`** (the proof of
`norm_dataReconL2_sub_fourier_le`, with the selected solution replaced by any `g`). -/
theorem norm_truncValue_sub_fourier_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsbig : L * k ^ 2 * M / (2 * Real.pi) < s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {G ε : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε)
    {A : R3 → R3 → ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    {g : Fin 6 → R2 → ℂ}
    (hadmg : NoisyAdmissibleL2 k R Ξ G ε
      (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
      (noisyA₀ k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ))
      (noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ))
      (noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ)) g) :
    ‖truncValue k Ξ (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
        (noisyPair k A (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s) (uniformCut k (dirBound k Ξ ξ₀ s) δ))
        (noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ)) g -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      reconErrBound k L s M (sqrtVol X) (Real.exp (‖(cgoVec1Neg ξ₀ k s).im‖ * R))
        (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R)) (invConst R (cgoVec2 ξ₀ k s) (faddeevQM k L s M))
        (faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ)
        (faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ) (physTotalBound k hR M X)
        (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) ε G := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by unfold dirBound; positivity
  have hεn0 := noiseErr_nonneg hk hR hM X hS0 hδ.le
  have hball : ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖ξ‖ ≤ Ξ := fun ξ h => by
    simpa [mem_closedBall, dist_zero_right] using h
  obtain ⟨hgm, hg2, hgG, hB', hP', ρ, hg, ρb, hρb, hρbm, hρb2, hρbε⟩ := hadmg
  have hεA : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ,
      ‖pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' -
        noisyA₀ k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ) j ξ'‖ ≤
        noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ := fun j ξ' hξ' => by
    rw [norm_sub_rev]
    exact norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ')
      (cdot_cgoVec2_self ξ₀ k s)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_cgoVec2_le_dirBound hk.le hΞ0 ξ₀ hs.le) hδ hδ1 hA
  have hεB : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖pairB k hX hR hXsub η j ξ' i ξ -
        noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ) j ξ' i ξ‖ ≤
        noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ := fun j ξ' hξ' i ξ hξ => by
    simp only [noisyB, hξ', ↓reduceIte]
    rw [norm_sub_rev]
    exact norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ')
      (cdot_faceVec_self k _ ξ)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA
  have h₀ : ‖noisyPair k A (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s)
      (uniformCut k (dirBound k Ξ ξ₀ s) δ) -
      cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s)‖ ≤
      noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ :=
    norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM (cdot_cgoVec1Neg_self ξ₀ k s)
      (cdot_cgoVec2_self ξ₀ k s) (cgoSize_cgoVec1Neg_le_dirBound hk.le hΞ0 ξ₀ hs.le)
      (cgoSize_cgoVec2_le_dirBound hk.le hΞ0 ξ₀ hs.le) hδ hδ1 hA
  have hPP : ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ) i ξ -
        cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ)‖ ≤
        noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ := fun i ξ hξ =>
    norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM (cdot_cgoVec1Neg_self ξ₀ k s)
      (cdot_faceVec_self k _ ξ) (cgoSize_cgoVec1Neg_le_dirBound hk.le hΞ0 ξ₀ hs.le)
      (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA
  have hw := fun i => integrable_faceWeight_faceK hk hadm hL hr hrL hχ hχc hχs hR.le hRa i
  have hgL1 := fun i => setIntegral_mul_norm_le_of_sq
    (faceWeight_nonneg k R (fun i => faceK k a i hadm hL χ) i) (hw i) (hgm i) (hg2 i) hG (hgG i)
  have h1 := norm_truncValue_sub_le_weighted (R := R) (k := k) (Ξ := Ξ)
    (K := fun i => faceK k a i hadm hL χ)
    (P₀ := cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s))
    (P := fun i ξ => cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ))
    hεn0 hR.le (fun i => (hgL1 i).1) (fun i => (hgL1 i).2)
    (fun i => integrableOn_faceK_cwPair_of_weighted hk hX hR hXsub η hunit hadm hL hr hrL hχ hχc
      hχs hRa (cgoVec1Neg ξ₀ k s) i (hgm i) (hgL1 i).1) hP' h₀ hPP
  rw [sum_faceWeightMass_faceK] at h1
  have h3 := norm_cgoTransform_sub_le_of_truncHEquation_L2 hk hX hR hXsub hM η hp hηM ξ₀
    hs hL hRL hsbig hr hrL hχ hχc hχs hχa hRa hΞ hgm hG hg2 hgG hB' hg hεA hεB hε hρb hρbm hρb2
    hρbε
  have h2 := norm_sub_inv_mul_le hk h3
  have hsbig' : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s := lt_of_le_of_lt (by gcongr) hsbig
  have hF := (norm_cgoScatteringTransform_sub_fourier_le hX hR hXsub hk.ne' η ξ₀ hs
    (show 2 * R < L by linarith) hsbig').trans (exactRate_mono hL (norm_nonneg η) hηM hsbig)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (truncValue k Ξ (fun i => faceK k a i hadm hL χ)
    (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s))
    (fun i ξ => cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ)) g) _).trans
    ?_
  refine (add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub _
    ((((k ^ 2 : ℝ) : ℂ))⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ₀ s
      (show 2 * R < L by linarith)) _).trans (add_le_add h2 hF))).trans ?_
  have hFM := faceMass_le_faceMassBound hk hadm hL hr hrL hχ hχc hχs hR.le hRa
  unfold reconErrBound
  have : noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ * (1 + k ^ 2 * G * faceMass k a R hadm hL χ) ≤
      noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ *
        (1 + k ^ 2 * G * faceMassBound k a R hadm hL χ) := by gcongr
  linarith

/-- **Scaling.** `reconErrBound(…, cε, cG) ≤ c · reconErrBound(…, ε, G)` for `c ≥ 1`. -/
theorem reconErrBound_scale {k L s M v e₁ e₂ κ F T Λ εn ε G c : ℝ} (hc : 1 ≤ c) (hM : 0 ≤ M)
    (hv : 0 ≤ v) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hκ : 0 ≤ κ) (hF : 0 ≤ F) (hT : 0 ≤ T)
    (hΛ : 0 ≤ Λ) (hεn : 0 ≤ εn) (hden : L * k ^ 2 * M < 2 * Real.pi * s) :
    reconErrBound k L s M v e₁ e₂ κ F T Λ εn (c * ε) (c * G) ≤
      c * reconErrBound k L s M v e₁ e₂ κ F T Λ εn ε G := by
  have hT3 : 0 ≤ L ^ 4 * k ^ 2 * M ^ 2 / (2 * Real.pi * s - L * k ^ 2 * M) :=
    div_nonneg (by positivity) (by linarith)
  have key : c * reconErrBound k L s M v e₁ e₂ κ F T Λ εn ε G -
      reconErrBound k L s M v e₁ e₂ κ F T Λ εn (c * ε) (c * G) =
      (c - 1) * (εn + M * (v * e₁) * (κ * (k ^ 2 * v * (εn * F + M * v * (Λ * (v * e₂)) * T))) +
        L ^ 4 * k ^ 2 * M ^ 2 / (2 * Real.pi * s - L * k ^ 2 * M)) := by
    unfold reconErrBound; ring
  have : 0 ≤ (c - 1) * (εn + M * (v * e₁) * (κ * (k ^ 2 * v * (εn * F + M * v * (Λ * (v * e₂)) *
      T))) + L ^ 4 * k ^ 2 * M ^ 2 / (2 * Real.pi * s - L * k ^ 2 * M)) := by
    have : 0 ≤ c - 1 := by linarith
    positivity
  linarith

end Chain


/-! ### Section 6: sampling a solution at the cell points -/

section Sample

variable {ι : Type*}

/-- **The residual of the samples.** If `h` solves the truncated equation up to `ε₀` at every
point of `B_Ξ`, `|B'| ≤ C_B` at the cell points and `h` moves by at most `ω_h` inside a cell,
then the samples `v₀(i, c) = h_i(z_c)` have cell-point residuals `≤ ε₀ + k² C_B ω_h Σ m_i`. -/
theorem norm_discRes_sample_le {k R Ξ : ℝ} (hR : 0 ≤ R) {K A₀' : Fin 6 → R2 → ℂ}
    {B' : Fin 6 → R2 → Fin 6 → R2 → ℂ} {cellOf : R2 → ι} {z : ι → R2}
    (hK : ∀ i, Integrable (faceWeight k R K i)) {h : Fin 6 → R2 → ℂ} {ε₀ CB ωh : ℝ}
    (hCB : 0 ≤ CB) (hωh : 0 ≤ ωh) (hz : ∀ c, z c ∈ closedBall (0 : R2) Ξ)
    (hres : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ‖h j ξ' - A₀' j ξ' - ∑ i : Fin 6,
      ∫ ξ in closedBall (0 : R2) Ξ, K i ξ * (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * h i ξ))‖ ≤ ε₀)
    (hih : ∀ j c i, IntegrableOn (fun ξ => K i ξ * (B' j (z c) i ξ *
      (((k ^ 2 : ℝ) : ℂ) * h i ξ))) (closedBall (0 : R2) Ξ))
    (hig : ∀ j c i, IntegrableOn (fun ξ => K i ξ * (B' j (z c) i ξ *
      (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf (fun p => h p.1 (z p.2)) i ξ)))
        (closedBall (0 : R2) Ξ))
    (hBb : ∀ j c i, ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖B' j (z c) i ξ‖ ≤ CB)
    (hosc : ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖h i ξ - h i (z (cellOf ξ))‖ ≤ ωh)
    (p : Fin 6 × ι) :
    ‖discRes k Ξ K A₀' B' cellOf z (fun p => h p.1 (z p.2)) p‖ ≤
      ε₀ + k ^ 2 * CB * ωh * ∑ i, faceWeightMass k R K i := by
  obtain ⟨j, c⟩ := p
  have hdiff : ∀ i, ‖(∫ ξ in closedBall (0 : R2) Ξ,
      K i ξ * (B' j (z c) i ξ * (((k ^ 2 : ℝ) : ℂ) * h i ξ))) -
      ∫ ξ in closedBall (0 : R2) Ξ, K i ξ * (B' j (z c) i ξ *
        (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf (fun p => h p.1 (z p.2)) i ξ))‖ ≤
      k ^ 2 * CB * ωh * faceWeightMass k R K i := by
    intro i
    rw [← integral_sub (hih j c i) (hig j c i)]
    refine (norm_integral_le_of_norm_le
      ((hK i).integrableOn.const_mul (k ^ 2 * CB * ωh)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
      have e : K i ξ * (B' j (z c) i ξ * (((k ^ 2 : ℝ) : ℂ) * h i ξ)) -
          K i ξ * (B' j (z c) i ξ * (((k ^ 2 : ℝ) : ℂ) *
            embedGrid cellOf (fun p => h p.1 (z p.2)) i ξ)) =
          K i ξ * (B' j (z c) i ξ * (((k ^ 2 : ℝ) : ℂ) * (h i ξ - h i (z (cellOf ξ))))) := by
        simp only [embedGrid]; ring
      rw [e, norm_mul, norm_mul, norm_mul, norm_ofReal_kSq]
      have h1 := norm_le_faceWeight hR k K i ξ
      have h2 := hBb j c i ξ hξ
      have h3 := hosc i ξ hξ
      have h0 := faceWeight_nonneg k R K i ξ
      calc ‖K i ξ‖ * (‖B' j (z c) i ξ‖ * (k ^ 2 * ‖h i ξ - h i (z (cellOf ξ))‖))
          ≤ faceWeight k R K i ξ * (CB * (k ^ 2 * ωh)) := by gcongr
        _ = k ^ 2 * CB * ωh * faceWeight k R K i ξ := by ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (hK i)
        (Eventually.of_forall fun ξ => faceWeight_nonneg k R K i ξ)) (by positivity)
  have hsum := (norm_sum_le Finset.univ _).trans
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hdiff i)
  rw [← Finset.mul_sum] at hsum
  have e : discRes k Ξ K A₀' B' cellOf z (fun p => h p.1 (z p.2)) (j, c) =
      (h j (z c) - A₀' j (z c) - ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
        K i ξ * (B' j (z c) i ξ * (((k ^ 2 : ℝ) : ℂ) * h i ξ))) +
      ∑ i : Fin 6, ((∫ ξ in closedBall (0 : R2) Ξ,
        K i ξ * (B' j (z c) i ξ * (((k ^ 2 : ℝ) : ℂ) * h i ξ))) -
        ∫ ξ in closedBall (0 : R2) Ξ, K i ξ * (B' j (z c) i ξ *
          (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf (fun p => h p.1 (z p.2)) i ξ))) := by
    simp only [discRes]
    rw [Finset.sum_sub_distrib]
    ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hres j (z c) (hz c)) hsum)

end Sample

/-! ### Section 7: uniform moduli on the compact face ball -/

section Moduli

/-- A common uniform-continuity radius for a finite family of continuous functions on a compact
set. -/
theorem exists_uniform_modulus {T Y : Type*} [Finite T] [PseudoMetricSpace Y] {S : Set Y}
    (hS : IsCompact S) {f : T → Y → ℂ} (hf : ∀ t, Continuous (f t)) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ t, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ d → ‖f t x - f t y‖ ≤ ε := by
  classical
  obtain ⟨_⟩ := nonempty_fintype T
  have h1 : ∀ t, ∃ d > 0, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ d → dist (f t x) (f t y) ≤ ε :=
    fun t => Metric.uniformContinuousOn_iff_le.mp
      (hS.uniformContinuousOn_of_continuous (hf t).continuousOn) ε hε
  suffices H : ∀ s : Finset T, ∃ d > 0, ∀ t ∈ s, ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ d →
      ‖f t x - f t y‖ ≤ ε by
    obtain ⟨d, hd, H⟩ := H Finset.univ
    exact ⟨d, hd, fun t => H t (Finset.mem_univ t)⟩
  intro s
  refine Finset.induction_on s ⟨1, one_pos, fun t ht => by simp at ht⟩ ?_
  intro a s _ ih
  obtain ⟨d₁, hd₁, H₁⟩ := ih
  obtain ⟨d₂, hd₂, H₂⟩ := h1 a
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun t ht x hx y hy hxy => ?_⟩
  rcases Finset.mem_insert.mp ht with rfl | ht
  · rw [← dist_eq_norm]
    exact H₂ x hx y hy (hxy.trans (min_le_right _ _))
  · exact H₁ t ht x hx y hy (hxy.trans (min_le_left _ _))

/-- A common bound for a finite family of continuous functions on a compact set. -/
theorem exists_bound_family {T Y : Type*} [Finite T] [TopologicalSpace Y] {S : Set Y}
    (hS : IsCompact S) {f : T → Y → ℂ} (hf : ∀ t, Continuous (f t)) :
    ∃ C, 0 ≤ C ∧ ∀ t, ∀ x ∈ S, ‖f t x‖ ≤ C := by
  classical
  obtain ⟨_⟩ := nonempty_fintype T
  suffices H : ∀ s : Finset T, ∃ C, 0 ≤ C ∧ ∀ t ∈ s, ∀ x ∈ S, ‖f t x‖ ≤ C by
    obtain ⟨C, hC0, H⟩ := H Finset.univ
    exact ⟨C, hC0, fun t => H t (Finset.mem_univ t)⟩
  intro s
  refine Finset.induction_on s ⟨0, le_rfl, fun t ht => by simp at ht⟩ ?_
  intro a s _ ih
  obtain ⟨C₁, hC₁0, H₁⟩ := ih
  obtain ⟨C₂, H₂⟩ := hS.exists_bound_of_continuousOn (hf a).continuousOn
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁0, fun t ht x hx => ?_⟩
  rcases Finset.mem_insert.mp ht with rfl | ht
  · exact (H₂ x hx).trans (le_max_right _ _)
  · exact (H₁ t ht x hx).trans (le_max_left _ _)

/-- `reconErrBound` is monotone in `ε` and `G`. -/
theorem reconErrBound_le_of_le {k L s M v e₁ e₂ κ F T Λ εn ε G ε' G' : ℝ} (hM : 0 ≤ M)
    (hv : 0 ≤ v) (he₁ : 0 ≤ e₁) (hκ : 0 ≤ κ) (hF : 0 ≤ F) (hT : 0 ≤ T)
    (hΛ : 0 ≤ Λ) (hεn : 0 ≤ εn) (hεε : ε ≤ ε') (hGG : G ≤ G') :
    reconErrBound k L s M v e₁ e₂ κ F T Λ εn ε G ≤
      reconErrBound k L s M v e₁ e₂ κ F T Λ εn ε' G' := by
  unfold reconErrBound
  gcongr

end Moduli

/-! ### Section 8: the true `h` and the noisy rows -/

section TrueRows

variable {X : Set R3} {R : ℝ}

/-- `t ↦ ∫_X e^{-iμ_σ(e(t))·y} η U₀(F(t))` is continuous for continuous `e`, `F`. -/
theorem continuous_wavePair_negFaceVec {T : Type*} [TopologicalSpace T] {k : ℝ}
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (σ : R3 ≃ₗᵢ[ℝ] R3) {e : T → R2} (he : Continuous e) {F : T → L2X X} (hF : Continuous F) :
    Continuous fun t => wavePair k hX hR hXsub η (negVec (faceVec k σ (e t))) (F t) := by
  have hw : Continuous fun ξ : R2 => cgoPlaneWaveL2 (negVec (faceVec k σ ξ)) hX hXsub :=
    continuous_cgoPlaneWaveL2_comp hX hXsub (μ := fun ξ => negVec (faceVec k σ ξ))
      (continuous_negFaceVec_wave k σ)
  have e1 : (fun t => wavePair k hX hR hXsub η (negVec (faceVec k σ (e t))) (F t)) = fun t =>
      pairCLM η (cgoPlaneWaveL2 (negVec (faceVec k σ (e t))) hX hXsub)
        (physTotalCLM k hX hR hXsub η hunit (F t)) :=
    funext fun t => wavePair_eq_pairCLM hX hR hXsub η hunit _ _
  rw [e1]
  exact ((pairCLM η).continuous.comp (hw.comp he)).clm_apply
    ((physTotalCLM k hX hR hXsub η hunit).continuous.comp hF)

/-- The noisy row integrand `K_i B̃_j(ξ')_i k² g` is integrable on `B_Ξ` for bounded
measurable `g` (every `ξ'`). -/
theorem integrableOn_noisyB_mul {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    {g : R2 → ℂ} (hgm : AEStronglyMeasurable g volume) {Gg : ℝ}
    (hgG : ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖g ξ‖ ≤ Gg) (j : Fin 6) (ξ' : R2) (i : Fin 6) :
    IntegrableOn (fun ξ => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ ξ *
      (noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ) j ξ' i ξ *
        (((k ^ 2 : ℝ) : ℂ) * g ξ))) (closedBall (0 : R2) Ξ) := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have hball : ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖ξ‖ ≤ Ξ := fun ξ h => by
    simpa [mem_closedBall, dist_zero_right] using h
  set N := uniformCut k (dirBound k Ξ ξ₀ s) δ
  by_cases hξ' : ξ' ∈ closedBall (0 : R2) Ξ
  · have e : (fun ξ => noisyB k Ξ A N j ξ' i ξ) =
        fun ξ => noisyPair k A (negVec (faceVec k (faceIso j) ξ')) (faceVec k (faceIso i) ξ) N :=
      funext fun ξ => by simp only [noisyB, hξ', ↓reduceIte]
    exact integrableOn_faceK_noisy hk hX hR hXsub η hunit hadm hL hr hrL hχ hχc hχs hRa
      (negVec (faceVec k (faceIso j) ξ')) i (Pn := fun ξ => noisyB k Ξ A N j ξ' i ξ)
      (by rw [e]; exact measurable_noisyPair_faceVec k hAm _ _ N)
      (εn := noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ)
      (fun ξ hξ => by
        simp only [noisyB, hξ', ↓reduceIte]
        exact norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM
          (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ')
          (cdot_faceVec_self k _ ξ)
          (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
          (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA)
      hgm (Eventually.of_forall hgG)
  · have e : (fun ξ => faceK k a i hadm hL χ ξ *
        (noisyB k Ξ A N j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g ξ))) = fun _ => 0 :=
      funext fun ξ => by simp only [noisyB, hξ', ↓reduceIte]; ring
    rw [e]
    exact integrableOn_zero

/-- The noisy value integrand `K_i P̃_i k² g` is integrable on `B_Ξ` for bounded measurable `g`. -/
theorem integrableOn_noisyFaceP_mul {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    {g : R2 → ℂ} (hgm : AEStronglyMeasurable g volume) {Gg : ℝ}
    (hgG : ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖g ξ‖ ≤ Gg) (i : Fin 6) :
    IntegrableOn (fun ξ => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ ξ *
      (noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ) i ξ *
        (((k ^ 2 : ℝ) : ℂ) * g ξ))) (closedBall (0 : R2) Ξ) := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have hball : ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖ξ‖ ≤ Ξ := fun ξ h => by
    simpa [mem_closedBall, dist_zero_right] using h
  exact integrableOn_faceK_noisy hk hX hR hXsub η hunit hadm hL hr hrL hχ hχc hχs hRa
    (cgoVec1Neg ξ₀ k s) i
    (Pn := fun ξ => noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ) i ξ)
    (measurable_noisyPair_faceVec k hAm _ _ _)
    (εn := noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ)
    (fun ξ hξ => norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM
      (cdot_cgoVec1Neg_self ξ₀ k s) (cdot_faceVec_self k _ ξ)
      (cgoSize_cgoVec1Neg_le_dirBound hk.le hΞ0 ξ₀ hs.le)
      (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA)
    hgm (Eventually.of_forall hgG)

/-- **The true `h` solves the noisy truncated equation up to `trueResid` at every point** of
`B_Ξ` (the pointwise form of `noisyAdmissible_hSol`). -/
theorem norm_hSol_resid_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    (V : L2X X)
    (hV : NovikovEq k hX hR hXsub η (cgoVec2 ξ₀ k s) (cgoFrame ξ₀) (admissible_cgoVec2 ξ₀ k hs) hL
      V) (j : Fin 6) {ξ' : R2} (hξ' : ξ' ∈ closedBall (0 : R2) Ξ) :
    ‖hSol k hX hR hXsub η V j ξ' - noisyA₀ k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ) j ξ' -
      ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
        faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ ξ *
          (noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ) j ξ' i ξ *
            (((k ^ 2 : ℝ) : ℂ) * hSol k hX hR hXsub η V i ξ))‖ ≤
      trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by unfold dirBound; positivity
  set N := uniformCut k (dirBound k Ξ ξ₀ s) δ with hN
  set εn := noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ with hεndef
  have hεn0 : 0 ≤ εn := noiseErr_nonneg hk hR hM X hS0 hδ.le
  have hball : ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖ξ‖ ≤ Ξ := fun ξ h => by
    simpa [mem_closedBall, dist_zero_right] using h
  set g := hSol k hX hR hXsub η V with hgdef
  have hgm : ∀ i, AEStronglyMeasurable (g i) volume := (growthClass_hSol hX hR hXsub η hunit V).1
  have hCg0 := trueHConst_nonneg R L hM X (cgoVec2 ξ₀ k s)
  have hCg : ∀ i ξ, ‖g i ξ‖ ≤ trueHConst R L M X (cgoVec2 ξ₀ k s) *
      Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) := by
    intro i ξ
    refine (NoisyReconstructionAdmissible3D.norm_hSol_le hX hR hXsub η hunit V i ξ).trans ?_
    have hU0 := norm_physTotalCLM_novikovSol_le hX hR hXsub η hunit hadm hL (by linarith) hηM
      hsM V hV
    have hsv := sqrtVol_nonneg X
    have hP : ‖pairCLM η‖ ≤ M := (norm_pairCLM_le η).trans hηM
    unfold trueHConst
    have := Real.exp_pos (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))
    have := norm_nonneg (physTotalCLM k hX hR hXsub η hunit V)
    gcongr
  have hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ →
      ‖g i ξ‖ ≤ trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ := fun i =>
    Eventually.of_forall fun ξ hξ => (hCg i ξ).trans
      (mul_le_mul_of_nonneg_left (exp_le_of_mem_ball hR.le (hball ξ hξ)) hCg0)
  have hG0 := trueHBound_nonneg R L hM X (cgoVec2 ξ₀ k s) Ξ
  have hBB : ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖noisyB k Ξ A N j ξ' i ξ - pairB k hX hR hXsub η j ξ' i ξ‖ ≤ εn :=
    fun i ξ hξ => by
    simp only [noisyB, hξ', ↓reduceIte]
    exact norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ') (cdot_faceVec_self k _ ξ)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA
  have hAA : ‖pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' - noisyA₀ k A ξ₀ s N j ξ'‖ ≤ εn := by
    rw [norm_sub_rev]
    exact norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ')
      (cdot_cgoVec2_self ξ₀ k s)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_cgoVec2_le_dirBound hk.le hΞ0 ξ₀ hs.le) hδ hδ1 hA
  have hBint : ∀ i, IntegrableOn (fun ξ => faceK k a i hadm hL χ ξ *
      (noisyB k Ξ A N j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ) :=
    fun i => integrableOn_noisyB_mul hk hX hR hXsub hM η hp hηM ξ₀ hs hL hr hrL hχ hχc hχs hRa
      hΞ hAm hδ hδ1 hA (hgm i) (fun ξ hξ => (hCg i ξ).trans
        (mul_le_mul_of_nonneg_left (exp_le_of_mem_ball hR.le (hball ξ hξ)) hCg0)) j ξ' i
  have hrow : g j ξ' = pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' + ∑ i : Fin 6,
      ∫ ξ : R2, faceK k a i hadm hL χ ξ *
        (pairB k hX hR hXsub η j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) :=
    wavePair_eq_of_novikovEq hk (cdot_cgoVec2_self ξ₀ k s) hadm hL hRL hr hrL hχ hχc hχs hχa hRa
      hX hR hXsub η hunit V hV _
  have hK := fun i => (faceK_integrable hk hadm hL hr hrL hχ hχc hχs hR.le hRa i).2
  have hBt : ∀ i, IntegrableOn (fun ξ => faceK k a i hadm hL χ ξ *
      (pairB k hX hR hXsub η j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))
      (closedBall (0 : R2) Ξ) := fun i =>
    integrableOn_faceK_cwPair hk hX hR hXsub η hunit hadm hL hr hrL hχ hχc hχs hRa
      (negVec (faceVec k (faceIso j) ξ')) Ξ hgm hgG i
  have hT := norm_trueTail_le hk hX hR hXsub hM η hηM hunit
    (norm_physTotalCLM_le_explicit hk hX hR hXsub hM η hp hηM hunit) hadm hL hr hrL hχ hχc hχs
    hRa V hCg0 hCg j (hball ξ' hξ') hΞ
  have hrow' := norm_row_resid_le (R := R) (k := k) (Ξ := Ξ)
    (K := fun i => faceK k a i hadm hL χ) (B := fun i ξ => pairB k hX hR hXsub η j ξ' i ξ)
    (B' := fun i ξ => noisyB k Ξ A N j ξ' i ξ) (g := g) hεn0 hG0 hK hBt hBint hR.le
    hrow hAA hBB hgG hT
  refine hrow'.trans ?_
  have hFM := faceMass_le_faceMassBound hk hadm hL hr hrL hχ hχc hχs hR.le hRa
  have hfm : (∑ i : Fin 6, ∫ ξ : R2, ‖faceK k a i hadm hL χ ξ‖ *
      Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) =
      faceMass k a R hadm hL χ := rfl
  rw [hfm]
  unfold trueResid
  have : εn * (2 + k ^ 2 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ * faceMass k a R hadm hL χ) ≤
      εn * (2 + k ^ 2 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ *
        faceMassBound k a R hadm hL χ) := by gcongr
  linarith

end TrueRows


/-! ### Section 9: the headline bound and convergence -/

section GridBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **From a good sample to the grid solution.** If `h` solves the truncated equation up to
`ε₀ > 0` on `B_Ξ`, `|h| ≤ G₀` (`G₀ > 0`), and the cell oscillation of `h` and the size of `B'` at
the cell points satisfy `k² C_B ω_h Σ m_i ≤ ε₀`, then the grid solution with `α = (ε₀/G₀)²` has
`Σ_c μ_j(c)|r_{j,c}|² ≤ (6ε₀)² m_j` and `Σ_c μ_i(c)|v_{i,c}|² ≤ (6G₀)² m_i`. -/
theorem gridSol_bounds_of_sample {k R Ξ : ℝ} (hR : 0 ≤ R) {K A₀' : Fin 6 → R2 → ℂ}
    {B' : Fin 6 → R2 → Fin 6 → R2 → ℂ} {cellOf : R2 → ι} {z : ι → R2}
    (hc : ∀ c, MeasurableSet {ξ | cellOf ξ = c}) (hK : ∀ i, Integrable (faceWeight k R K i))
    (hint : ∀ (p : Fin 6 × ι) (i : Fin 6), IntegrableOn
      (fun ξ => K i ξ * B' p.1 (z p.2) i ξ * ((k ^ 2 : ℝ) : ℂ)) (closedBall (0 : R2) Ξ))
    (hz : ∀ c, z c ∈ closedBall (0 : R2) Ξ) {h : Fin 6 → R2 → ℂ} {ε₀ G₀ CB ωh : ℝ}
    (hε₀ : 0 < ε₀) (hG₀ : 0 < G₀) (hCB : 0 ≤ CB) (hωh : 0 ≤ ωh)
    (hres : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ‖h j ξ' - A₀' j ξ' - ∑ i : Fin 6,
      ∫ ξ in closedBall (0 : R2) Ξ, K i ξ * (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * h i ξ))‖ ≤ ε₀)
    (hih : ∀ j c i, IntegrableOn (fun ξ => K i ξ * (B' j (z c) i ξ *
      (((k ^ 2 : ℝ) : ℂ) * h i ξ))) (closedBall (0 : R2) Ξ))
    (hig : ∀ j c i, IntegrableOn (fun ξ => K i ξ * (B' j (z c) i ξ *
      (((k ^ 2 : ℝ) : ℂ) * embedGrid cellOf (fun p => h p.1 (z p.2)) i ξ)))
        (closedBall (0 : R2) Ξ))
    (hBb : ∀ j c i, ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖B' j (z c) i ξ‖ ≤ CB)
    (hosc : ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖h i ξ - h i (z (cellOf ξ))‖ ≤ ωh)
    (hhG : ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖h i ξ‖ ≤ G₀)
    (hω : k ^ 2 * CB * ωh * ∑ i, faceWeightMass k R K i ≤ ε₀) :
    (∀ j, ∑ c, cellMass k R Ξ K cellOf j c * ‖discRes k Ξ K A₀' B' cellOf z
      (gridSol k R Ξ (regParam G₀ ε₀) K A₀' B' cellOf z) (j, c)‖ ^ 2 ≤
        (6 * ε₀) ^ 2 * faceWeightMass k R K j) ∧
    (∀ i, ∑ c, cellMass k R Ξ K cellOf i c *
      ‖gridSol k R Ξ (regParam G₀ ε₀) K A₀' B' cellOf z (i, c)‖ ^ 2 ≤
        (6 * G₀) ^ 2 * faceWeightMass k R K i) := by
  have hE₀ : ∀ p, ‖discRes k Ξ K A₀' B' cellOf z (fun p => h p.1 (z p.2)) p‖ ≤ 2 * ε₀ :=
    fun p => (norm_discRes_sample_le hR hK hCB hωh hz hres hih hig hBb hosc p).trans
      (by linarith)
  have hα : 0 < regParam G₀ ε₀ := by unfold regParam; positivity
  obtain ⟨hr, hv⟩ := gridSol_bounds hα hc hK hint (fun p => h p.1 (z p.2)) hE₀
    (fun p => hhG p.1 _ (hz p.2))
  have hJ1 : 6 * (2 * ε₀) ^ 2 + 7 * regParam G₀ ε₀ * G₀ ^ 2 = 31 * ε₀ ^ 2 := by
    unfold regParam; field_simp; ring
  have hJ2 : (6 * (2 * ε₀) ^ 2 + 7 * regParam G₀ ε₀ * G₀ ^ 2) / regParam G₀ ε₀ =
      31 * G₀ ^ 2 := by
    rw [hJ1]; unfold regParam; field_simp
  refine ⟨fun j => (hr j).trans ?_, fun i => (hv i).trans ?_⟩
  · rw [hJ1]
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ε₀])
      (faceWeightMass_nonneg _ _ _ _)
  · rw [hJ2]
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg G₀])
      (faceWeightMass_nonneg _ _ _ _)

end GridBounds

section Headline

variable {X : Set R3} {R : ℝ}

/-- The NS-1 noise level is strictly positive for `δ > 0`. -/
theorem noiseErr_pos {k : ℝ} (hk : 0 < k) (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) (X : Set R3)
    {S δ : ℝ} (hS : 0 ≤ S) (hδ : 0 < δ) : 0 < noiseErr k R hR M X S δ := by
  unfold noiseErr pairErrBound
  have h1 := qErrBound_nonneg k hR.le hS (uniformCut k S δ)
  have := sqrtVol_nonneg X
  have := physTotalBound_nonneg hk hR hM X
  positivity

/-- `εn (1 + k² G Σm) ≤ trueResid(εn)` (`G = trueHBound`). -/
theorem noiseErr_mul_le_trueResid {k : ℝ} (hk : 0 < k) (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M)
    (X : Set R3) {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hRa : 2 * R < a) (ξ₀ : R3) {s : ℝ} (hs : 0 < s)
    (Ξ : ℝ) {εn : ℝ} (hεn : 0 ≤ εn) :
    εn * (1 + k ^ 2 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ *
      faceMass k a R (admissible_cgoVec2 ξ₀ k hs) hL χ) ≤
      trueResid k a R hR M X hL χ ξ₀ hs Ξ εn := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hFM := faceMass_le_faceMassBound hk hadm hL hr hrL hχ hχc hχs hR.le hRa
  have hT0 := faceTail_nonneg hk.le hRa hadm hL χ Ξ
  have hCh := trueHConst_nonneg R L hM X (cgoVec2 ξ₀ k s)
  have hG0 := trueHBound_nonneg R L hM X (cgoVec2 ξ₀ k s) Ξ
  have hΛ := physTotalBound_nonneg hk hR hM X
  have hv := sqrtVol_nonneg X
  unfold trueResid
  have h1 : 0 ≤ k ^ 2 * M * physTotalBound k hR M X * sqrtVol X ^ 2 *
      Real.exp (2 * Real.pi * R * Ξ) * trueHConst R L M X (cgoVec2 ξ₀ k s) *
        faceTail k a R hadm hL χ Ξ := by positivity
  have h2 : εn * (k ^ 2 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ * faceMass k a R hadm hL χ) ≤
      εn * (k ^ 2 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ * faceMassBound k a R hadm hL χ) := by
    gcongr
  linarith

/-- `|hSol_i(ξ)| ≤ trueHBound` on `B_Ξ`. -/
theorem norm_hSol_le_trueHBound {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hηM : ‖η‖ ≤ M) (ξ₀ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) (V : L2X X)
    (hV : NovikovEq k hX hR hXsub η (cgoVec2 ξ₀ k s) (cgoFrame ξ₀) (admissible_cgoVec2 ξ₀ k hs) hL
      V) {Ξ : ℝ} (i : Fin 6) {ξ : R2} (hξ : ξ ∈ closedBall (0 : R2) Ξ) :
    ‖hSol k hX hR hXsub η V i ξ‖ ≤ trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hM : 0 ≤ M := (norm_nonneg η).trans hηM
  have hξ' : ‖ξ‖ ≤ Ξ := by simpa [mem_closedBall, dist_zero_right] using hξ
  refine (NoisyReconstructionAdmissible3D.norm_hSol_le hX hR hXsub η hunit V i ξ).trans ?_
  have hU0 := norm_physTotalCLM_novikovSol_le hX hR hXsub η hunit hadm hL (by linarith) hηM
    hsM V hV
  have hsv := sqrtVol_nonneg X
  have hP : ‖pairCLM η‖ ≤ M := (norm_pairCLM_le η).trans hηM
  have := Real.exp_pos (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))
  have := norm_nonneg (physTotalCLM k hX hR hXsub η hunit V)
  have hE := exp_le_of_mem_ball hR.le (k := k) hξ'
  have hc0 := cgoWaveConst_nonneg R L X (cgoVec2 ξ₀ k s)
  unfold trueHBound trueHConst
  calc ‖pairCLM η‖ * sqrtVol X * ‖physTotalCLM k hX hR hXsub η hunit V‖ *
        Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))
      ≤ M * sqrtVol X * cgoWaveConst R L X (cgoVec2 ξ₀ k s) *
        Real.exp (2 * Real.pi * R * Ξ) := by gcongr

/-- **Noisy coefficients inside a cell.** If the true coefficients move by at most `εn` between
a point of `B_Ξ` and its cell point, the noisy ones move by at most `3εn`; and `|B̃| ≤ C_B + εn`
at the cell points if `|B| ≤ C_B` on `B_Ξ × B_Ξ`. -/
theorem noisy_osc_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s : ℝ} (hs : 0 < s) {Ξ : ℝ} (hΞ0 : 0 ≤ Ξ) {A : R3 → R3 → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    (n : ℕ) {CB : ℝ}
    (hCB : ∀ j i, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖pairB k hX hR hXsub η j ξ' i ξ‖ ≤ CB)
    (hoA : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ,
      ‖pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' -
        pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j (sqCenter Ξ n (sqCell Ξ n ξ'))‖ ≤
        noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ)
    (hoB : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖pairB k hX hR hXsub η j ξ' i ξ -
        pairB k hX hR hXsub η j (sqCenter Ξ n (sqCell Ξ n ξ')) i ξ‖ ≤
        noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) :
    (∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ,
      ‖noisyA₀ k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ) j ξ' -
        noisyA₀ k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ) j (sqCenter Ξ n (sqCell Ξ n ξ'))‖ ≤
        3 * noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) ∧
    (∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ) j ξ' i ξ -
        noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ) j (sqCenter Ξ n (sqCell Ξ n ξ')) i ξ‖ ≤
        3 * noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) ∧
    (∀ (j : Fin 6) (c : Fin (n + 1) × Fin (n + 1)) (i : Fin 6), ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ) j (sqCenter Ξ n c) i ξ‖ ≤
        CB + noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) := by
  have hball : ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖ξ‖ ≤ Ξ := fun ξ h => by
    simpa [mem_closedBall, dist_zero_right] using h
  have hz : ∀ c, sqCenter Ξ n c ∈ closedBall (0 : R2) Ξ := sqCenter_mem hΞ0 n
  set N := uniformCut k (dirBound k Ξ ξ₀ s) δ
  set εn := noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ
  have hεA : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ,
      ‖pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' - noisyA₀ k A ξ₀ s N j ξ'‖ ≤ εn :=
    fun j ξ' hξ' => by
    rw [norm_sub_rev]
    exact norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ')
      (cdot_cgoVec2_self ξ₀ k s)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_cgoVec2_le_dirBound hk.le hΞ0 ξ₀ hs.le) hδ hδ1 hA
  have hεB : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖pairB k hX hR hXsub η j ξ' i ξ - noisyB k Ξ A N j ξ' i ξ‖ ≤ εn :=
    fun j ξ' hξ' i ξ hξ => by
    simp only [noisyB, hξ', ↓reduceIte]
    rw [norm_sub_rev]
    exact norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ')
      (cdot_faceVec_self k _ ξ)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA
  refine ⟨fun j ξ' hξ' => ?_, fun j ξ' hξ' i ξ hξ => ?_, fun j c i ξ hξ => ?_⟩
  · have h1 := hεA j ξ' hξ'
    have h2 := hεA j _ (hz (sqCell Ξ n ξ'))
    have h3 := hoA j ξ' hξ'
    have e : noisyA₀ k A ξ₀ s N j ξ' - noisyA₀ k A ξ₀ s N j (sqCenter Ξ n (sqCell Ξ n ξ')) =
        -(pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' - noisyA₀ k A ξ₀ s N j ξ') +
        (pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' -
          pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j (sqCenter Ξ n (sqCell Ξ n ξ'))) +
        (pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j (sqCenter Ξ n (sqCell Ξ n ξ')) -
          noisyA₀ k A ξ₀ s N j (sqCenter Ξ n (sqCell Ξ n ξ'))) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_neg]
    linarith
  · have h1 := hεB j ξ' hξ' i ξ hξ
    have h2 := hεB j _ (hz (sqCell Ξ n ξ')) i ξ hξ
    have h3 := hoB j ξ' hξ' i ξ hξ
    have e : noisyB k Ξ A N j ξ' i ξ - noisyB k Ξ A N j (sqCenter Ξ n (sqCell Ξ n ξ')) i ξ =
        -(pairB k hX hR hXsub η j ξ' i ξ - noisyB k Ξ A N j ξ' i ξ) +
        (pairB k hX hR hXsub η j ξ' i ξ -
          pairB k hX hR hXsub η j (sqCenter Ξ n (sqCell Ξ n ξ')) i ξ) +
        (pairB k hX hR hXsub η j (sqCenter Ξ n (sqCell Ξ n ξ')) i ξ -
          noisyB k Ξ A N j (sqCenter Ξ n (sqCell Ξ n ξ')) i ξ) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_neg]
    linarith
  · have h1 := hεB j _ (hz c) i ξ hξ
    have h2 := hCB j i _ (hz c) ξ hξ
    calc ‖noisyB k Ξ A N j (sqCenter Ξ n c) i ξ‖
        ≤ ‖pairB k hX hR hXsub η j (sqCenter Ξ n c) i ξ‖ +
          ‖pairB k hX hR hXsub η j (sqCenter Ξ n c) i ξ -
            noisyB k Ξ A N j (sqCenter Ξ n c) i ξ‖ := by
          rw [norm_sub_rev]; exact norm_le_insert' _ _
      _ ≤ CB + εn := add_le_add h2 h1

/-- **The bound on one grid.** Hypotheses as the headline, plus: `|B| ≤ C_B` on `B_Ξ × B_Ξ`, the
true `h`, `A₀`, `B` move inside every cell of the grid `n` by at most `ω_h`, `εn`, `εn`, and
`k² (C_B + εn) ω_h Σ m_i ≤ trueResid`. Then the choice-free reconstruction on grid `n` is within
`48 · reconErrBound(…)` of `𝓕(1_X η)(ξ₀/2π)`. -/
theorem norm_dataReconChoiceFree_sub_fourier_le_of_osc {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 < M) (hvol : 0 < sqrtVol X) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    (V : L2X X)
    (hV : NovikovEq k hX hR hXsub η (cgoVec2 ξ₀ k s) (cgoFrame ξ₀) (admissible_cgoVec2 ξ₀ k hs) hL
      V) (n : ℕ) {CB ωh : ℝ} (hCB0 : 0 ≤ CB) (hωh : 0 ≤ ωh)
    (hCB : ∀ j i, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖pairB k hX hR hXsub η j ξ' i ξ‖ ≤ CB)
    (hω : k ^ 2 * (CB + noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) * ωh *
      ∑ i, faceWeightMass k R (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ) i ≤
        trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
    (hoh : ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖hSol k hX hR hXsub η V i ξ - hSol k hX hR hXsub η V i (sqCenter Ξ n (sqCell Ξ n ξ))‖ ≤ ωh)
    (hoA : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ,
      ‖pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' -
        pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j (sqCenter Ξ n (sqCell Ξ n ξ'))‖ ≤
        noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ)
    (hoB : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖pairB k hX hR hXsub η j ξ' i ξ -
        pairB k hX hR hXsub η j (sqCenter Ξ n (sqCell Ξ n ξ')) i ξ‖ ≤
        noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) :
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
  have hsbig : L * k ^ 2 * M / (2 * Real.pi) < s := lt_of_threshold hL hs le_rfl hsM
  have hΞpos : 0 < Ξ := lt_of_lt_of_le (by positivity) hΞ
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by unfold dirBound; positivity
  have hεnpos : 0 < noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ := noiseErr_pos hk hR hM.le X hS0 hδ
  have hG₀pos : 0 < trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ := by
    unfold trueHBound trueHConst cgoWaveConst; positivity
  have hfm0 : 0 ≤ faceMass k a R hadm hL χ := by
    rw [← sum_faceWeightMass_faceK]
    exact Finset.sum_nonneg fun i _ => faceWeightMass_nonneg _ _ _ i
  have hε₀ge := noiseErr_mul_le_trueResid hk hR hM.le X hL hr hrL hχ hχc hχs hRa ξ₀ hs Ξ
    hεnpos.le
  have hε₀pos : 0 < trueResid k a R hR M X hL χ ξ₀ hs Ξ
      (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) := lt_of_lt_of_le (by positivity) hε₀ge
  have hz := sqCenter_mem hΞpos.le n
  have hc := measurableSet_sqCell Ξ n
  have hK := fun i => integrable_faceWeight_faceK hk hadm hL hr hrL hχ hχc hχs hR.le hRa i
  have hhG := fun i ξ (hξ : ξ ∈ closedBall (0 : R2) Ξ) =>
    norm_hSol_le_trueHBound hX hR hXsub η hunit hηM ξ₀ hs hL hRL hsM V hV i hξ
  have hhm := (growthClass_hSol hX hR hXsub η hunit V).1
  have hSm0 : 0 ≤ ∑ i, faceWeightMass k R (fun i => faceK k a i hadm hL χ) i :=
    Finset.sum_nonneg fun i _ => faceWeightMass_nonneg _ _ _ i
  obtain ⟨hAosc, hBosc, hBnb⟩ := noisy_osc_le hk hX hR hXsub hM.le η hp hηM ξ₀ hs hΞpos.le hδ
    hδ1 hA n hCB hoA hoB
  have hint : ∀ (p : Fin 6 × (Fin (n + 1) × Fin (n + 1))) (i : Fin 6), IntegrableOn
      (fun ξ => faceK k a i hadm hL χ ξ *
        noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ) p.1 (sqCenter Ξ n p.2) i ξ *
          ((k ^ 2 : ℝ) : ℂ)) (closedBall (0 : R2) Ξ) := fun p i =>
    (integrableOn_noisyB_mul hk hX hR hXsub hM.le η hp hηM ξ₀ hs hL hr hrL hχ hχc hχs hRa hΞ hAm
      hδ hδ1 hA (g := fun _ => 1) aestronglyMeasurable_const (Gg := 1) (fun _ _ => by simp)
      p.1 (sqCenter Ξ n p.2) i).congr_fun (fun ξ _ => by ring) measurableSet_closedBall
  have hih := fun j (c : Fin (n + 1) × Fin (n + 1)) i =>
    integrableOn_noisyB_mul hk hX hR hXsub hM.le η hp hηM ξ₀ hs hL hr hrL hχ hχc hχs
      hRa hΞ hAm hδ hδ1 hA (hhm i) (hhG i) j (sqCenter Ξ n c) i
  have hig := fun j (c : Fin (n + 1) × Fin (n + 1)) i =>
    integrableOn_noisyB_mul hk hX hR hXsub hM.le η hp hηM ξ₀ hs hL hr hrL hχ hχc hχs
      hRa hΞ hAm hδ hδ1 hA (measurable_comp_cellOf hc
        fun c => hSol k hX hR hXsub η V i (sqCenter Ξ n c)).aestronglyMeasurable
      (fun ξ _ => hhG i _ (hz _)) j (sqCenter Ξ n c) i
  obtain ⟨hres', hvG'⟩ := gridSol_bounds_of_sample hR.le hc hK hint hz hε₀pos hG₀pos
    (CB := CB + noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) (by positivity) hωh
    (fun j ξ' hξ' => norm_hSol_resid_le hk hX hR hXsub hM.le η hp hηM ξ₀ hs hL hRL hsM hr hrL hχ
      hχc hχs hχa hRa hΞ hAm hδ hδ1 hA V hV j hξ') hih hig hBnb hoh hhG hω
  set vs := gridSol k R Ξ (regParam (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)
    (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ)))
    (fun i => faceK k a i hadm hL χ) (noisyA₀ k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ))
    (noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ)) (sqCell Ξ n) (sqCenter Ξ n) with hvs
  have hgb : ∀ i ξ, ‖embedGrid (sqCell Ξ n) vs i ξ‖ ≤ ∑ p, ‖vs p‖ := fun i ξ =>
    Finset.single_le_sum (f := fun p => ‖vs p‖) (fun p _ => norm_nonneg _) (Finset.mem_univ _)
  have hgm : ∀ i, AEStronglyMeasurable (embedGrid (sqCell Ξ n) vs i) volume := fun i =>
    (measurable_comp_cellOf hc fun c => vs (i, c)).aestronglyMeasurable
  have hB'int := fun j ξ' i => integrableOn_noisyB_mul hk hX hR hXsub hM.le η hp hηM ξ₀ hs hL hr
    hrL hχ hχc hχs hRa hΞ hAm hδ hδ1 hA (hgm i) (fun ξ _ => hgb i ξ) j ξ' i
  have hP'int := fun i => integrableOn_noisyFaceP_mul hk hX hR hXsub hM.le η hp hηM ξ₀ hs hL hr
    hrL hχ hχc hχs hRa hΞ hAm hδ hδ1 hA (hgm i) (fun ξ _ => hgb i ξ) i
  have hadmg := noisyAdmissibleL2_embedGrid hR.le hc hK hB'int hP'int
    (by positivity : (0 : ℝ) ≤ 6 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)
    (by positivity : (0 : ℝ) ≤ 6 * trueResid k a R hR M X hL χ ξ₀ hs Ξ
      (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
    (by positivity : (0 : ℝ) ≤ 3 * noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ)
    (by positivity : (0 : ℝ) ≤ 3 * noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) hvG' hres' hAosc
    hBosc
  have hfin := norm_truncValue_sub_fourier_le hk hX hR hXsub hM.le η hp hηM ξ₀ hs hL hRL hsbig hr
    hrL hχ hχc hχs hχa hRa hΞ (by positivity) (by have := hSm0; positivity) hδ hδ1 hA hadmg
  rw [sum_faceWeightMass_faceK] at hfin
  have hε'le : 2 * (6 * trueResid k a R hR M X hL χ ξ₀ hs Ξ
      (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) +
      (3 * noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ +
        k ^ 2 * (3 * noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) *
          (6 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ * faceMass k a R hadm hL χ))) ≤
      48 * trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) := by
    linarith
  have hq0 : 0 ≤ faddeevQM k L s M := by unfold faddeevQM; positivity
  have hq1 := faddeevQM_lt_one hs hsbig
  have hF0 := faceMassBound_nonneg hk hadm hL hr hrL hχ hχc hχs hR.le hRa
  have hT0 := faceTail_nonneg hk.le hRa hadm hL χ Ξ
  have hΛ := physTotalBound_nonneg hk hR hM.le X
  have hden : L * k ^ 2 * M < 2 * Real.pi * s := by
    have := hsbig
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  refine hfin.trans ((reconErrBound_le_of_le hM.le (sqrtVol_nonneg X) (Real.exp_pos _).le
    (invConst_nonneg_of_lt_one R _ hq0 hq1) hF0 hT0 hΛ hεnpos.le hε'le
    (by linarith : 6 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ ≤
      48 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)).trans ?_)
  exact reconErrBound_scale (by norm_num) hM.le (sqrtVol_nonneg X) (Real.exp_pos _).le
    (Real.exp_pos _).le (invConst_nonneg_of_lt_one R _ hq0 hq1) hF0 hT0 hΛ hεnpos.le hden

/-- **HEADLINE (AF1b, fixed noise level).** For a passive contrast `‖η‖_∞ ≤ M` (`M > 0`,
`|X| > 0`) and measurable data `A` within `δ ∈ (0, 1]` of its far field, with the AF1a
parameters (`s ≥ L k² M/π`, `Ξ ≥ k/π`, uniform cut, `G = trueHBound`, `ε = trueResid`): there is
a grid size `n₀` such that for every `n ≥ n₀` the **choice-free** reconstruction satisfies
`|dataReconChoiceFree(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ 48 · reconErrBound(…)`, i.e. `48` times the AF1a
bound. `n₀` comes from uniform continuity on `B_Ξ` and is not explicit. -/
theorem exists_norm_dataReconChoiceFree_sub_fourier_le {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 < M) (hvol : 0 < sqrtVol X) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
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
  have hεnpos : 0 < noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ := noiseErr_pos hk hR hM.le X hS0 hδ
  have hG₀pos : 0 < trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ := by
    unfold trueHBound trueHConst cgoWaveConst; positivity
  have hfm0 : 0 ≤ faceMass k a R hadm hL χ := by
    rw [← sum_faceWeightMass_faceK]
    exact Finset.sum_nonneg fun i _ => faceWeightMass_nonneg _ _ _ i
  have hε₀ge := noiseErr_mul_le_trueResid hk hR hM.le X hL hr hrL hχ hχc hχs hRa ξ₀ hs Ξ
    hεnpos.le
  have hε₀pos : 0 < trueResid k a R hR M X hL χ ξ₀ hs Ξ
      (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) := lt_of_lt_of_le (by positivity) hε₀ge
  have hch : ∀ i, Continuous (hSol k hX hR hXsub η V i) := fun i =>
    continuous_wavePair_negFaceVec hX hR hXsub η hunit (faceIso i) (e := id) (F := fun _ => V)
      continuous_id continuous_const
  have hcA : ∀ j, Continuous (pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j) := fun j =>
    continuous_wavePair_negFaceVec hX hR hXsub η hunit (faceIso j) (e := id)
      (F := fun _ => cgoPlaneWaveL2 (cgoVec2 ξ₀ k s) hX hXsub) continuous_id continuous_const
  have hcB : ∀ ji : Fin 6 × Fin 6,
      Continuous fun p : R2 × R2 => pairB k hX hR hXsub η ji.1 p.1 ji.2 p.2 := fun ji =>
    continuous_wavePair_negFaceVec hX hR hXsub η hunit (faceIso ji.1) continuous_fst
      (F := fun p : R2 × R2 => cgoPlaneWaveL2 (faceVec k (faceIso ji.2) p.2) hX hXsub)
      ((continuous_cgoPlaneWaveL2_comp hX hXsub (μ := fun ξ => faceVec k (faceIso ji.2) ξ)
        (continuous_faceVec_wave k (faceIso ji.2))).comp continuous_snd)
  have hcpt : IsCompact (closedBall (0 : R2) Ξ) := isCompact_closedBall 0 Ξ
  obtain ⟨CB, hCB0, hCB⟩ := exists_bound_family (hcpt.prod hcpt) hcB
  have hSm0 : 0 ≤ ∑ i, faceWeightMass k R (fun i => faceK k a i hadm hL χ) i :=
    Finset.sum_nonneg fun i _ => faceWeightMass_nonneg _ _ _ i
  obtain ⟨D, hD⟩ : ∃ D, D = k ^ 2 * (CB + noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) *
      ∑ i, faceWeightMass k R (fun i => faceK k a i hadm hL χ) i := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨ωh, hωhdef⟩ : ∃ ω, ω = trueResid k a R hR M X hL χ ξ₀ hs Ξ
      (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) / (D + 1) := ⟨_, rfl⟩
  have hωh : 0 < ωh := by rw [hωhdef]; positivity
  have hω : k ^ 2 * (CB + noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) * ωh *
      ∑ i, faceWeightMass k R (fun i => faceK k a i hadm hL χ) i ≤
      trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) := by
    have e : k ^ 2 * (CB + noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) * ωh *
        ∑ i, faceWeightMass k R (fun i => faceK k a i hadm hL χ) i = D * ωh := by rw [hD]; ring
    rw [e, hωhdef, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨d₁, hd₁, hm₁⟩ := exists_uniform_modulus hcpt hch hωh
  obtain ⟨d₂, hd₂, hm₂⟩ := exists_uniform_modulus hcpt hcA hεnpos
  obtain ⟨d₃, hd₃, hm₃⟩ := exists_uniform_modulus (hcpt.prod hcpt) hcB hεnpos
  have hd : 0 < min d₁ (min d₂ d₃) := lt_min hd₁ (lt_min hd₂ hd₃)
  refine ⟨⌈4 * Ξ / min d₁ (min d₂ d₃)⌉₊, fun n hn => ?_⟩
  have hmesh : ∀ ξ ∈ closedBall (0 : R2) Ξ,
      dist ξ (sqCenter Ξ n (sqCell Ξ n ξ)) ≤ min d₁ (min d₂ d₃) := by
    intro ξ hξ
    refine (dist_sqCenter_le hΞpos n hξ).trans ?_
    have h1 : 4 * Ξ / min d₁ (min d₂ d₃) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    rw [div_le_iff₀ hd] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hz := sqCenter_mem hΞpos.le n
  refine norm_dataReconChoiceFree_sub_fourier_le_of_osc hk hX hR hXsub hM hvol η hp hηM ξ₀ hs hL
    hRL hsM hr hrL hχ hχc hχs hχa hRa hΞ hAm hδ hδ1 hA V hV n hCB0 hωh.le
    (fun j i ξ' hξ' ξ hξ => hCB (j, i) (ξ', ξ) ⟨hξ', hξ⟩) hω
    (fun i ξ hξ => hm₁ i ξ hξ _ (hz _) ((hmesh ξ hξ).trans (min_le_left _ _)))
    (fun j ξ' hξ' => hm₂ j ξ' hξ' _ (hz _)
      ((hmesh ξ' hξ').trans ((min_le_right _ _).trans (min_le_left _ _))))
    (fun j ξ' hξ' i ξ hξ => hm₃ (j, i) (ξ', ξ) ⟨hξ', hξ⟩ (_, ξ) ⟨hz _, hξ⟩ ?_)
  rw [Prod.dist_eq, dist_self]
  exact max_le ((hmesh ξ' hξ').trans ((min_le_right _ _).trans (min_le_right _ _))) hd₃.le

/-- The AF1a bound is at most `omegaSX` (the proof of `norm_dataReconL2_sub_fourier_le_omegaSX`,
without the reconstruction). -/
theorem reconErrBound_le_omegaSX {k : ℝ} (hk : 0 < k) (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M)
    (X : Set R3) (ξ₀ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hRa : 2 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {δ : ℝ} (hδ : 0 < δ) :
    reconErrBound k L s M (sqrtVol X) (Real.exp (‖(cgoVec1Neg ξ₀ k s).im‖ * R))
        (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R)) (invConst R (cgoVec2 ξ₀ k s) (faddeevQM k L s M))
        (faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ)
        (faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ) (physTotalBound k hR M X)
        (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ)
        (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
        (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ) ≤
      omegaSX k a R hR M X L r Cχ ξ₀ s Ξ δ := by
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by unfold dirBound; positivity
  have hεn := noiseErr_nonneg hk hR hM X hS0 hδ.le
  have hsbig : L * k ^ 2 * M / (2 * Real.pi) < s := lt_of_threshold hL hs le_rfl hsM
  have hq0 : 0 ≤ faddeevQM k L s M := by unfold faddeevQM; positivity
  have hq1 := faddeevQM_lt_one hs hsbig
  have hFM := faceMassBound_le_faceMassS hk ξ₀ hs hL hr.le hrL.le hχs hΔ hD hR.le hRa
  have hFT := faceTail_le_faceTailS hk ξ₀ hs hL hr.le hrL.le hχs hΔ hD hR.le hRa Ξ
  have hF0 := faceMassBound_nonneg hk (admissible_cgoVec2 ξ₀ k hs) hL hr hrL hχ hχc hχs hR.le hRa
  have hT0 := faceTail_nonneg hk.le hRa (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ
  have hG0 := trueHBound_nonneg R L hM X (cgoVec2 ξ₀ k s) Ξ
  have hCh := trueHConst_nonneg R L hM X (cgoVec2 ξ₀ k s)
  have hΛ := physTotalBound_nonneg hk hR hM X
  have hv := sqrtVol_nonneg X
  have hres0 := trueResid_nonneg hk hR hRa hM X hL hr hrL hχ hχc hχs ξ₀ hs Ξ hεn
  unfold omegaSX
  refine reconErrBound_mono hM hv (Real.exp_pos _).le (Real.exp_pos _).le
    (invConst_nonneg_of_lt_one R _ hq0 hq1) hF0 hT0 hΛ hεn hres0 hG0 hFM hFT ?_
  unfold trueResid trueResidS
  have hE := (Real.exp_pos (2 * Real.pi * R * Ξ)).le
  gcongr

/-- **HEADLINE (AF1b), convergence.** For cutoff cubes `a > 10R`, `M > 0`, `|X| > 0`, and any
family of measurable data `A δ` within `δ` of the far field, with the AF1a schedule
`s = max(t(δ), 1)`, `Ξ = s²`: for every `γ > 0`, for all small `δ > 0` the choice-free grid
reconstruction is within `γ` of `𝓕(1_X η)(ξ₀/2π)` on every grid finer than some `n₀(δ)`. -/
theorem tendsto_dataReconChoiceFree_sub_fourier {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 < M)
    (hvol : 0 < sqrtVol X) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {A : ℝ → R3 → R3 → ℂ} (hAm : ∀ δ, Measurable (Function.uncurry (A δ)))
    (hA : ∀ δ, 0 < δ → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖A δ ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ∀ γ > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ‖dataReconChoiceFree k a R hL χ ξ₀
          (lt_max_of_lt_right one_pos : (0 : ℝ) < max (choiceT δ) 1) (max (choiceT δ) 1 ^ 2)
          (trueHBound R L M X (cgoVec2 ξ₀ k (max (choiceT δ) 1)) (max (choiceT δ) 1 ^ 2))
          (trueResid k a R hR M X hL χ ξ₀
            (lt_max_of_lt_right one_pos : (0 : ℝ) < max (choiceT δ) 1) (max (choiceT δ) 1 ^ 2)
            (noiseErr k R hR M X (dirBound k (max (choiceT δ) 1 ^ 2) ξ₀ (max (choiceT δ) 1)) δ))
          (uniformCut k (dirBound k (max (choiceT δ) 1 ^ 2) ξ₀ (max (choiceT δ) 1)) δ) n (A δ) -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤ γ := by
  intro γ hγ
  have hRa : 2 * R < a := by linarith
  have hCχ : 0 ≤ Cχ := (norm_nonneg _).trans (hΔ 0)
  have e1 := tendsto_choiceT.eventually (eventually_ge_atTop (choiceT₀ k L M))
  have e4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have e5 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 :=
    nhdsWithin_le_nhds (eventually_le_nhds zero_lt_one)
  have e6 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 48 * omega k a R hR M X L r Cχ ξ₀ δ < γ := by
    have h := (tendsto_omega hk hR hM.le X hL hr.le hCχ ξ₀ h10).const_mul 48
    rw [mul_zero] at h
    exact h.eventually (eventually_lt_nhds hγ)
  filter_upwards [e1, e4, e5, e6] with δ h1 hδ hδ1 h6
  have hmax : max (choiceT δ) 1 = choiceT δ := max_eq_left ((one_le_choiceT₀ k L M).trans h1)
  have hsM : L * k ^ 2 * M / Real.pi ≤ max (choiceT δ) 1 := by
    rw [hmax]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans h1
  have hkπ : k / Real.pi ≤ max (choiceT δ) 1 := by
    rw [hmax]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans h1
  have h1' : 1 ≤ max (choiceT δ) 1 := le_max_right _ _
  have hΞ : k / Real.pi ≤ max (choiceT δ) 1 ^ 2 := hkπ.trans (by nlinarith)
  obtain ⟨n₀, hn₀⟩ := exists_norm_dataReconChoiceFree_sub_fourier_le hk hX hR hXsub hM hvol η
    hp hηM ξ₀ (lt_max_of_lt_right one_pos) hL hRL hsM hr hrL hχ hχc hχs hχa hRa hΞ (hAm δ) hδ
    hδ1 (hA δ hδ)
  refine ⟨n₀, fun n hn => (hn₀ n hn).trans ?_⟩
  have hb := reconErrBound_le_omegaSX hk hR hM.le X ξ₀ (lt_max_of_lt_right one_pos) hL hsM hr
    hrL hχ hχc hχs hRa hΔ hD hΞ hδ
  have homega : omegaSX k a R hR M X L r Cχ ξ₀ (max (choiceT δ) 1) (max (choiceT δ) 1 ^ 2) δ =
      omega k a R hR M X L r Cχ ξ₀ δ := by
    unfold omega; rw [hmax]
  linarith

end Headline

end MathlibExt.Analysis.Scattering.NoisyReconstructionChoiceFree3D
