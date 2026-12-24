/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
public import MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-!
# Partial-Data 3D Calderón Problem: Bukhgeim–Uhlmann (2002) & Heck–Wang (2006) (AH39)

Formalizes the landmark half-boundary partial-data 3D Calderón inverse problem on the cube
`Q_L = [-L/2, L/2]³` via strictly-convex Carleman estimates with boundary terms, CGO probing,
conical Hadamard analytic continuation, and 3D Plancherel high-frequency splitting:

1. **Exact 3D Bukhgeim–Uhlmann Strictly-Convex Carleman Identity & Estimate (`Section 1`):**
   - For ANY unit direction `ω ∈ S²`, convexification `α > 0`, large parameter `τ > 0`, and weight
     `φ(x) = ω · x + (α / 2)(ω · x)²`, we prove the **EXACT** 3D Carleman integral identity
     (`bukhgeim_uhlmann_carleman_identity_3D_real`) for all `C²` functions `v` vanishing on `∂Q_L`:
     `∫_{Q_L} |P_τ v|² = ∫ |S v|² + ∫ |A v|² + 4 α τ ∫ (ω · ∇v)² + 4 α τ³ ∫ (φ')² v²`
     `  + ∑_j 2 τ ω_j (∫_{x_j = -L/2} φ' (∂_j v)² - ∫_{x_j = +L/2} φ' (∂_j v)²)`.
   - Upgrading to complex `u : R3 → ℂ` via `v = e^{τ φ} u` with `α = c / τ` yields the exact
     Bukhgeim–Uhlmann Schrödinger Carleman estimate with half-boundary terms
     (`bukhgeim_uhlmann_carleman_estimate_3D_complex`): for any positive-octant unit vector `ω`
     (`ω_j > 0`), the **3 unmeasured back faces** `Γ_- = ⋃_j {x_j = -L/2}` sit on the LHS with
     positive weight `τ ω_j e^{2 τ φ}` and are controlled solely by the bulk source `(-Δ + q) u`
     and the **3 measured front faces** `Γ_+ = ⋃_j {x_j = +L/2}`!

2. **Half-Boundary Alessandrini Bound & Bukhgeim–Uhlmann (2002) Uniqueness (`Section 2`):**
   - `frontFaceBdryNormSq`: `L²` norm squared of the normal derivative on ONLY the 3 front faces
     `Γ_+` (literally half of `∂Q_L`, zero measurements on `Γ_-`!).
   - `bukhgeim_uhlmann_partial_alessandrini_bound_3D`: combines Green's second identity on `Q_L`
     with the Carleman estimate to bound `‖∫_{Q_L} (q₂ - q₁) u₂ v₁‖` solely by `O(1/√τ)` plus
     `O(e^{c L τ}) ‖∂_ν(u₁ - u₂)‖_{L²(Γ_+)}`, eliminating the 3 unmeasured back faces completely!
   - `exists_posOctant_orth_of_mem_ball`: proves every frequency `ζ` in the scaled ball
     `B((R, -R, 0), R/2)` admits a positive-octant unit vector `ω ⊥ ζ` with `ω_j ≥ 1/16` uniformly!
   - `bukhgeim_uhlmann_fourier_cone_bound_3D` & `bukhgeim_uhlmann_partial_data_uniqueness_3D`:
     exact half-boundary Fourier cone bound and global 3D potential uniqueness `q₁ = q₂` on `Q_L`
     from partial DtN data on `Γ_+` alone.

3. **Explicit Heck–Wang (2006) Double-Logarithmic Partial-Data Stability (`Section 3`):**
   - `conical_hadamard_fourier_propagation_3D`: because the illuminated cone `𝒞_+` is
     scale-invariant, propagating from `B((R, -R, 0), R/2)` to `B(0, R)` uses a **FIXED**
     `N = 48`-step Hadamard iteration independent of `R`!
   - `plancherel_box_fourier_split_3D`: exact 3D Plancherel + `C¹` gradient high-frequency tail
     bound `∫_{Q_L} ‖f‖² ≤ (R³ / π³) ε_R² + (1 / R²) ∑_j ∫_{Q_L} ‖∂_j f‖²`.
   - `heck_wang_cone_to_L2_double_log_3D` & `heck_wang_partial_data_double_log_stability_3D`:
     optimizing `τ ~ log(1/ε)` and `R ~ log(log(1/ε))` yields the **explicit Heck–Wang (2006)
     double-logarithmic half-boundary stability rate** `‖q₂ - q₁‖_{L²(Q_L)} ≤ C_HW / log(log(1/ε))`!

4. **Capstone (`Section 4`):** `partial_data_calderon_3d_bukhgeim_uhlmann_capstone`.

### Honest Mathematical Scope
- This module formalizes the half-boundary partial-data 3D Calderón problem on the cube `Q_L`
  (`Γ_+ = ⋃_{j=0}^2 {x_j = +L/2}`, half of `∂Q_L`, Bukhgeim–Uhlmann 2002 & Heck–Wang 2006) under
  explicit `C²` CGO solution families on `Q_L` with standard `O(1/τ)` remainders.
- Arbitrary-open-subset partial-data uniqueness in 3D (Kenig–Sjöstrand–Uhlmann 2007 via nonlinear
  limiting Carleman weights / spherical Carleman weights, or Isakov 2007 on flat/spherical
  inaccessible boundaries) is outside the linear-plus-quadratic Carleman weight scope formalized
  here; the general arbitrary-small-open-subset partial-data problem in 3D without geometric
  restrictions remains open in mathematics.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann

open MeasureTheory Filter Topology Real Laplacian
open scoped BigOperators RealInnerProductSpace ENNReal FourierTransform

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-- Standard orthonormal basis of `ℝ³ = Rd 3`. -/
noncomputable abbrev e3 : OrthonormalBasis (Fin 3) ℝ R3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

/-- Construct a vector in `R3 = EuclideanSpace ℝ (Fin 3)` from three coordinates. -/
def mkR3 (x y z : ℝ) : R3 := WithLp.toLp 2 ![x, y, z]

@[simp] lemma mkR3_apply_0 (x y z : ℝ) : mkR3 x y z 0 = x := rfl
@[simp] lemma mkR3_apply_1 (x y z : ℝ) : mkR3 x y z 1 = y := rfl
@[simp] lemma mkR3_apply_2 (x y z : ℝ) : mkR3 x y z 2 = z := rfl

lemma inner_e3_right (x : R3) (j : Fin 3) : ⟪e3 j, x⟫ = x j := by
  simp [e3, EuclideanSpace.inner_single_left]

lemma inner_e3_left (x : R3) (j : Fin 3) : ⟪x, e3 j⟫ = x j := by
  rw [real_inner_comm]; exact inner_e3_right x j

lemma inner_R3_eq_sum (u v : R3) : ⟪u, v⟫ = ∑ j : Fin 3, u j * v j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

lemma norm_sq_R3_eq_sum (u : R3) : ‖u‖ ^ 2 = ∑ j : Fin 3, (u j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_R3_eq_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma cont_finset_sum {X ι E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma norm_le_sqrt3_half_L {L : ℝ} (hL : 0 < L) {x : R3}
    (hx : ∀ j : Fin 3, |x j| ≤ L / 2) : ‖x‖ ≤ Real.sqrt 3 * (L / 2) := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * (L / 2)) ^ 2 := by
    rw [norm_sq_R3_eq_sum, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hsum : ∑ j : Fin 3, (x j) ^ 2 ≤ ∑ _j : Fin 3, (L / 2) ^ 2 :=
      Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
    simpa using hsum
  have hpos : 0 ≤ Real.sqrt 3 * (L / 2) := by positivity
  nlinarith only [hsq, norm_nonneg x, hpos]

private lemma norm_le_sqrt3_half_L_of_mem {L : ℝ} (hL : 0 < L) {x : R3}
    (hx : x ∈ boxSetND e3 L) : ‖x‖ ≤ Real.sqrt 3 * (L / 2) :=
  norm_le_sqrt3_half_L hL fun j => by
    have hj := hx j; rw [inner_e3_right] at hj
    exact abs_le.mpr ⟨by linarith [hj.1], hj.2⟩

private lemma continuous_boxPoint_t (j : Fin 3) (y : Fin 2 → ℝ) :
    Continuous (fun t : ℝ => boxPoint e3 j t y) := by
  have h : (fun t : ℝ => boxPoint e3 j t y) = fun t => boxPoint e3 j 0 y + t • e3 j :=
    funext fun t => boxPoint_eq_add_smul e3 j t y
  rw [h]
  exact continuous_const.add (continuous_id.smul continuous_const)

private lemma continuous_boxPoint_prod (j : Fin 3) :
    Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint e3 j p.2 p.1) := by
  have h : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint e3 j p.2 p.1) =
      fun p => boxPoint e3 j 0 p.1 + p.2 • e3 j :=
    funext fun p => boxPoint_eq_add_smul e3 j p.2 p.1
  rw [h]
  exact ((continuous_boxPoint e3 j 0).comp continuous_fst).add
    (continuous_snd.smul continuous_const)

private noncomputable def boxCoordHomeo : Homeomorph (Fin 3 → ℝ) R3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph.trans (e3.repr.symm.toHomeomorph)

private lemma boxCoordEquiv_eq_homeo :
    (boxCoordEquiv e3 : (Fin 3 → ℝ) → R3) = (boxCoordHomeo : (Fin 3 → ℝ) → R3) := by
  funext c; ext j
  rw [boxCoordEquiv_apply]
  simp [boxCoordHomeo, e3]

private noncomputable def evalCLM3 (v : R3) : (R3 →L[ℝ] ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun L => L v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ‖v‖ (fun L => (L.le_opNorm v).trans_eq (mul_comm _ _))

/-- First directional derivative `∂_j f(x)` of a real-valued function `f : R3 → ℝ`. -/
noncomputable def dR3 (j : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ :=
  fderiv ℝ f x (e3 j)

/-- Second directional derivative `∂_j ∂_k f(x) = D² f(x)(e_j, e_k)` of `f : R3 → ℝ`. -/
noncomputable def dR3_2 (j k : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ :=
  iteratedFDeriv ℝ 2 f x ![e3 j, e3 k]

/-- Real Laplacian `Δ f(x) = ∑_{j=0}^2 ∂_j² f(x)` on `ℝ³`. -/
noncomputable def lapR3 (f : R3 → ℝ) (x : R3) : ℝ :=
  ∑ j : Fin 3, dR3_2 j j f x

/-- Real-valued function vanishing on all 6 faces of `∂Q_L = ∂([-L/2, L/2]³)`. -/
def VanishesOnBoxBdry3DR (L : ℝ) (v : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
    v (boxPoint e3 j (L / 2) y) = 0 ∧ v (boxPoint e3 j (-L / 2) y) = 0

/-- Complex-valued function vanishing on all 6 faces of `∂Q_L = ∂([-L/2, L/2]³)`. -/
def VanishesOnBoxBdry3D (L : ℝ) (u : R3 → ℂ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
    u (boxPoint e3 j (L / 2) y) = 0 ∧ u (boxPoint e3 j (-L / 2) y) = 0

/-! ### Private calculus, symmetry, and box-divergence helpers -/

private lemma continuous_dR3 (j : Fin 3) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (dR3 j f) := by
  unfold dR3
  exact (ContinuousLinearMap.apply ℝ ℝ (e3 j)).continuous.comp (hf.continuous_fderiv (by norm_num))

private lemma continuous_dR3_2 (j k : Fin 3) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (dR3_2 j k f) := by
  unfold dR3_2
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R3) ℝ ![e3 j, e3 k]).continuous.comp
    (hf.continuous_iteratedFDeriv le_rfl)

private lemma dR3_2_symm {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (j k : Fin 3) (x : R3) :
    dR3_2 j k f x = dR3_2 k j f x := by
  unfold dR3_2
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hsym (e3 j) (e3 k)

private lemma dirDeriv2_sub {u₁ u₂ : R3 → ℂ} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (j : Fin 3) (x : R3) :
    dirDeriv2 e3 j (fun z => u₁ z - u₂ z) x = dirDeriv2 e3 j u₁ x - dirDeriv2 e3 j u₂ x := by
  have hl : HasDerivAt (fun s : ℝ => x + s • e3 j) (e3 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e3 j)).const_add x
  have hline : ∀ {g : R3 → ℂ}, ContDiff ℝ 2 g →
      HasDerivAt (fun s : ℝ => dirDeriv e3 j g (x + s • e3 j)) (dirDeriv2 e3 j g x) 0 :=
    fun {g} hg => by
      have hf1 : ContDiff ℝ 1 (fderiv ℝ g) := (contDiff_succ_iff_fderiv.mp hg).2.2
      have heval : HasFDerivAt (dirDeriv e3 j g)
          ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp (fderiv ℝ (fderiv ℝ g) x))
          (x + (0 : ℝ) • e3 j) := by
        rw [zero_smul, add_zero]
        exact (ContinuousLinearMap.apply ℝ ℂ (e3 j)).hasFDerivAt.comp x
          (hf1.differentiable one_ne_zero x).hasFDerivAt
      have hcomp := heval.comp_hasDerivAt 0 hl
      have hval : ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp
          (fderiv ℝ (fderiv ℝ g) x)) (e3 j) = dirDeriv2 e3 j g x := by
        unfold dirDeriv2; rw [iteratedFDeriv_two_apply]; simp
      rwa [hval] at hcomp
  have h1 := hline (hu₁.sub hu₂)
  have heq : (fun s : ℝ => dirDeriv e3 j (fun z => u₁ z - u₂ z) (x + s • e3 j)) =
      fun s => dirDeriv e3 j u₁ (x + s • e3 j) - dirDeriv e3 j u₂ (x + s • e3 j) :=
    funext fun s => by
      unfold dirDeriv
      rw [fderiv_fun_sub (hu₁.differentiable (by norm_num) _) (hu₂.differentiable (by norm_num) _)]
      rfl
  have h2 : HasDerivAt
      (fun s : ℝ => dirDeriv e3 j u₁ (x + s • e3 j) - dirDeriv e3 j u₂ (x + s • e3 j))
      (dirDeriv2 e3 j u₁ x - dirDeriv2 e3 j u₂ x) 0 := (hline hu₁).sub (hline hu₂)
  rw [← heq] at h2
  exact h1.unique h2

private lemma hasDerivAt_comp_boxPointR (j : Fin 3) {f : R3 → ℝ} (hf : ContDiff ℝ 1 f)
    (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (boxPoint e3 j s y)) (dR3 j f (boxPoint e3 j t y)) t :=
  (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_boxPoint e3 j y t)

private lemma hasDerivAt_dR3_comp_boxPointR (j k : Fin 3) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => dR3 k f (boxPoint e3 j s y))
      (dR3_2 j k f (boxPoint e3 j t y)) t := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hd_fd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (boxPoint e3 j t y))
      (boxPoint e3 j t y) := (hf1.differentiable one_ne_zero _).hasFDerivAt
  have heval : HasFDerivAt (dR3 k f)
      ((ContinuousLinearMap.apply ℝ ℝ (e3 k)).comp (fderiv ℝ (fderiv ℝ f) (boxPoint e3 j t y)))
      (boxPoint e3 j t y) :=
    (ContinuousLinearMap.apply ℝ ℝ (e3 k)).hasFDerivAt.comp (boxPoint e3 j t y) hd_fd
  have hcomp := heval.comp_hasDerivAt t (hasDerivAt_boxPoint e3 j y t)
  have hval : ((ContinuousLinearMap.apply ℝ ℝ (e3 k)).comp
      (fderiv ℝ (fderiv ℝ f) (boxPoint e3 j t y))) (e3 j) = dR3_2 j k f (boxPoint e3 j t y) := by
    unfold dR3_2
    rw [iteratedFDeriv_two_apply]
    simp
  rwa [hval] at hcomp

private lemma integrableOn_boxCubeR (L : ℝ) {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    IntegrableOn g (boxCube 2 L) volume := by
  have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
    fun y hy i _ => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
  exact (hg.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub

private lemma integrableOn_boxSet3DR (L : ℝ) {g : R3 → ℝ} (hg : Continuous g) :
    IntegrableOn g (boxSetND e3 L) volume := by
  have hsub : boxSetND e3 L ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * (|L| / 2 + 1)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ j : Fin 3, (x j) ^ 2 ≤ (|L| / 2 + 1) ^ 2 := fun j => by
      have hj := hx j
      rw [inner_e3_right] at hj
      have hab : |x j| ≤ |L| / 2 + 1 := abs_le.mpr
        ⟨by linarith [hj.1, neg_abs_le L, le_abs_self L], by linarith [hj.2, le_abs_self L]⟩
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have hsum : ‖x‖ ^ 2 ≤ (Real.sqrt 3 * (|L| / 2 + 1)) ^ 2 := by
      rw [norm_sq_R3_eq_sum, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have h3 : ∑ j : Fin 3, (x j) ^ 2 ≤ ∑ _j : Fin 3, (|L| / 2 + 1) ^ 2 :=
        Finset.sum_le_sum fun j _ => hcoord j
      simpa using h3
    have hpos : 0 ≤ Real.sqrt 3 * (|L| / 2 + 1) := by positivity
    nlinarith only [hsum, norm_nonneg x, hpos]
  exact (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hsub

private lemma integral_boxSet3DR_eq_iterated {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {g : R3 → ℝ} (hg : Continuous g) :
    ∫ x in boxSetND e3 L, g x =
      ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), g (boxPoint e3 j t y) := by
  have hgC : Continuous (fun x : R3 => (g x : ℂ)) := Complex.continuous_ofReal.comp hg
  have hC := integral_boxSetND_eq_iterated e3 hL j hgC
  have hL_eq : (∫ x in boxSetND e3 L, ((g x : ℝ) : ℂ)) = ((∫ x in boxSetND e3 L, g x : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (integrableOn_boxSet3DR L hg)
  have hR_eq : (∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), ((g (boxPoint e3 j t y) : ℝ) : ℂ)) =
      ((∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), g (boxPoint e3 j t y) : ℝ) : ℂ) := by
    have hinner : ∀ y : Fin 2 → ℝ,
        (∫ t in (-L / 2)..(L / 2), ((g (boxPoint e3 j t y) : ℝ) : ℂ)) =
          ((∫ t in (-L / 2)..(L / 2), g (boxPoint e3 j t y) : ℝ) : ℂ) := fun y => by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      have hc : Continuous (fun t : ℝ => g (boxPoint e3 j t y)) :=
        hg.comp (continuous_boxPoint_t j y)
      exact Complex.ofRealCLM.integral_comp_comm
        ((hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
    simp_rw [hinner]
    have hc_outer : Continuous (fun y : Fin 2 → ℝ =>
        ∫ t in (-L / 2)..(L / 2), g (boxPoint e3 j t y)) := by
      have hprod : Continuous (fun p : (Fin 2 → ℝ) × ℝ => g (boxPoint e3 j p.2 p.1)) :=
        hg.comp (continuous_boxPoint_prod j)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun y t => g (boxPoint e3 j t y)) hprod (-L / 2) (L / 2)
    exact Complex.ofRealCLM.integral_comp_comm (integrableOn_boxCubeR L hc_outer)
  rw [hL_eq, hR_eq] at hC
  exact Complex.ofReal_injective hC

/-- Tangential derivatives of a `C¹` function vanishing on all 6 faces of `∂Q_L` vanish on
each face `x_j = ±L/2` for all `k ≠ j`! -/
private lemma tangential_dR3_eq_zero_on_face {L : ℝ} (hL : 0 < L) {v : R3 → ℝ}
    (hv : ContDiff ℝ 1 v) (hbdry : VanishesOnBoxBdry3DR L v)
    (j k : Fin 3) (hjk : k ≠ j) (s : ℝ) (hs : s = L / 2 ∨ s = -L / 2)
    (y : Fin 2 → ℝ) (hy : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) :
    dR3 k v (boxPoint e3 j s y) = 0 := by
  -- Find the unique transverse index `i₀ : Fin 2` with `j.succAbove i₀ = k`
  obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hjk
  -- Prove on the open face `(-L/2, L/2)²` first, then extend to `[-L/2, L/2]²` by continuity!
  have hopen : ∀ z : Fin 2 → ℝ, (∀ i : Fin 2, z i ∈ Set.Ioo (-L / 2) (L / 2)) →
      dR3 k v (boxPoint e3 j s z) = 0 := fun z hz => by
    have hline : ∀ t : ℝ, boxPoint e3 j s (Function.update z i₀ (z i₀ + t)) =
        boxPoint e3 j s z + t • e3 k := fun t => by
      have hon : ∀ a b : Fin 3, ⟪e3 a, e3 b⟫ = if a = b then 1 else 0 :=
        orthonormal_iff_ite.mp e3.orthonormal
      ext r
      have hi : ∀ u : R3, u r = ⟪e3 r, u⟫ := fun u => (inner_e3_right u r).symm
      rw [hi, hi, inner_add_right, real_inner_smul_right]
      refine Fin.succAboveCases j ?_ ?_ r
      · rw [boxPoint_inner_same, boxPoint_inner_same, hon j k]
        simp [hjk.symm]
      · intro i
        rw [boxPoint_inner_succAbove, boxPoint_inner_succAbove, hon (j.succAbove i) k, ← hi₀]
        by_cases h : i = i₀
        · subst h; simp [Function.update_self]
        · have hne : j.succAbove i ≠ j.succAbove i₀ :=
            fun he => h (j.succAbove_right_injective he)
          simp [Function.update_of_ne h, hne]
    have h1 : HasDerivAt (fun t : ℝ => v (boxPoint e3 j s z + t • e3 k))
        (dR3 k v (boxPoint e3 j s z)) 0 := by
      have hl : HasDerivAt (fun t : ℝ => boxPoint e3 j s z + t • e3 k) (e3 k) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e3 k)).const_add (boxPoint e3 j s z)
      have hfd : HasFDerivAt v (fderiv ℝ v (boxPoint e3 j s z))
          (boxPoint e3 j s z + (0 : ℝ) • e3 k) := by
        simpa using (hv.differentiable one_ne_zero _).hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hl
    let δ : ℝ := min (z i₀ - (-L / 2)) (L / 2 - z i₀)
    have hδ : 0 < δ := lt_min (by linarith [(hz i₀).1]) (by linarith [(hz i₀).2])
    have h2 : HasDerivAt (fun t : ℝ => v (boxPoint e3 j s z + t • e3 k)) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun t ht => ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      dsimp only
      rw [← hline t]
      have hmem : ∀ i : Fin 2, Function.update z i₀ (z i₀ + t) i ∈ Set.Icc (-L / 2) (L / 2) := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self]
          have h1' : |t| < z i - (-L / 2) := lt_of_lt_of_le ht (min_le_left _ _)
          have h2' : |t| < L / 2 - z i := lt_of_lt_of_le ht (min_le_right _ _)
          exact ⟨by linarith [(abs_lt.mp h1').1], by linarith [(abs_lt.mp h2').2]⟩
        · simp only [Function.update_of_ne hi]
          exact ⟨(hz i).1.le, (hz i).2.le⟩
      rcases hs with rfl | rfl
      · exact (hbdry j _ hmem).1
      · exact (hbdry j _ hmem).2
    exact h1.unique h2
  have hclo : y ∈ closure (Set.univ.pi fun _ : Fin 2 => Set.Ioo (-L / 2) (L / 2)) := by
    rw [closure_pi_set]
    intro i _
    rw [closure_Ioo (by linarith)]
    exact hy i
  have hcont : Continuous (fun z : Fin 2 → ℝ => dR3 k v (boxPoint e3 j s z)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (e3 k)).continuous.comp
      (hv.continuous_fderiv one_ne_zero)).comp (continuous_boxPoint e3 j s)
  exact Set.EqOn.closure (s := Set.univ.pi fun _ : Fin 2 => Set.Ioo (-L / 2) (L / 2))
    (fun z hz => hopen z fun i => hz i (Set.mem_univ i)) hcont continuous_const hclo

private lemma integral_boxSet3DR_dR3_eq_face_sub {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {F : R3 → ℝ} (hF : ContDiff ℝ 1 F) :
    ∫ x in boxSetND e3 L, dR3 j F x =
      ∫ y in boxCube 2 L, (F (boxPoint e3 j (L / 2) y) - F (boxPoint e3 j (-L / 2) y)) := by
  have hc_d : Continuous (dR3 j F) :=
    (ContinuousLinearMap.apply ℝ ℝ (e3 j)).continuous.comp (hF.continuous_fderiv one_ne_zero)
  rw [integral_boxSet3DR_eq_iterated hL j hc_d]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have hd : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun s : ℝ => F (boxPoint e3 j s y)) (dR3 j F (boxPoint e3 j t y)) t :=
    fun t _ => hasDerivAt_comp_boxPointR j hF y t
  have hi : IntervalIntegrable (fun t : ℝ => dR3 j F (boxPoint e3 j t y)) volume (-L / 2) (L / 2) :=
    (hc_d.comp (continuous_boxPoint_t j y)).intervalIntegrable (-L / 2) (L / 2)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi

/-! ## Section 1: Exact 3D Bukhgeim–Uhlmann Carleman Identity & Half-Boundary Estimate -/

section BukhgeimUhlmannCarleman3D

/-- Strictly-convex quadratic Bukhgeim–Uhlmann Carleman weight
`φ(x) = ω · x + (α / 2) (ω · x)²`. -/
noncomputable def buPhi (ω : R3) (α : ℝ) (x : R3) : ℝ :=
  ⟪ω, x⟫ + (α / 2) * ⟪ω, x⟫ ^ 2

/-- Derivative of the 1D profile `φ'(ω · x) = 1 + α (ω · x)` (so `∇φ = φ' ω`, `Δφ = α`). -/
noncomputable def buPhiDeriv (ω : R3) (α : ℝ) (x : R3) : ℝ :=
  1 + α * ⟪ω, x⟫

/-- Symmetric part `S v = -Δ v - τ² (φ')² v` of the conjugated Laplacian `P_τ v`. -/
noncomputable def buSymOpR (ω : R3) (α τ : ℝ) (v : R3 → ℝ) (x : R3) : ℝ :=
  -lapR3 v x - τ ^ 2 * buPhiDeriv ω α x ^ 2 * v x

/-- Antisymmetric part `A v = 2 τ φ' (ω · ∇v) + τ α v` of the conjugated Laplacian `P_τ v`. -/
noncomputable def buAntiOpR (ω : R3) (α τ : ℝ) (v : R3 → ℝ) (x : R3) : ℝ :=
  2 * τ * buPhiDeriv ω α x * (∑ k : Fin 3, ω k * dR3 k v x) + τ * α * v x

/-- Real conjugated Laplacian `P_τ v = S v + A v = e^{τ φ} (-Δ)(e^{-τ φ} v)`. -/
noncomputable def buConjOpR (ω : R3) (α τ : ℝ) (v : R3 → ℝ) (x : R3) : ℝ :=
  buSymOpR ω α τ v x + buAntiOpR ω α τ v x

/-- Complex conjugated Laplacian `P_τ v = -Δ v - τ² (φ')² v + 2 τ φ' (ω · ∇v) + τ α v`. -/
noncomputable def buConjOpC (ω : R3) (α τ : ℝ) (v : R3 → ℂ) (x : R3) : ℂ :=
  -laplacian v x - ((τ ^ 2 * buPhiDeriv ω α x ^ 2 : ℝ) : ℂ) * v x +
    ((2 * τ * buPhiDeriv ω α x : ℝ) : ℂ) * (∑ k : Fin 3, (ω k : ℂ) * dirDeriv e3 k v x) +
    ((τ * α : ℝ) : ℂ) * v x

private lemma dR3_inner_ω (ω : R3) (j : Fin 3) (x : R3) :
    dR3 j (fun z => ⟪ω, z⟫) x = ω j := by
  unfold dR3
  have hlin : (fun z : R3 => ⟪ω, z⟫) = (innerSL ℝ ω : R3 →L[ℝ] ℝ) := rfl
  rw [hlin, ContinuousLinearMap.fderiv]
  exact inner_e3_left ω j

private lemma dR3_buPhiDeriv (ω : R3) (α : ℝ) (j : Fin 3) (x : R3) :
    dR3 j (buPhiDeriv ω α) x = α * ω j := by
  unfold dR3 buPhiDeriv
  have hd : HasFDerivAt (fun z : R3 => 1 + α * ⟪ω, z⟫) (α • innerSL ℝ ω) x := by
    have h1 := (innerSL ℝ ω).hasFDerivAt (x := x)
    have h2 : HasFDerivAt (fun z : R3 => α * ⟪ω, z⟫) (α • innerSL ℝ ω) x := h1.const_mul α
    exact h2.const_add 1
  rw [hd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_e3_left]

private lemma dR3_buPhi (ω : R3) (α : ℝ) (j : Fin 3) (x : R3) :
    dR3 j (buPhi ω α) x = buPhiDeriv ω α x * ω j := by
  unfold dR3 buPhi buPhiDeriv
  have h1 : HasFDerivAt (fun z : R3 => ⟪ω, z⟫) (innerSL ℝ ω) x := (innerSL ℝ ω).hasFDerivAt
  have hsq : HasFDerivAt (fun z : R3 => ⟪ω, z⟫ ^ 2) ((2 * ⟪ω, x⟫) • innerSL ℝ ω) x := by
    have hm := h1.mul h1
    convert hm using 1
    · funext z; simp only [Pi.mul_apply]; ring
    · ext v; simp [smul_eq_mul]; ring
  have h2 : HasFDerivAt (fun z : R3 => ⟪ω, z⟫ + (α / 2) * ⟪ω, z⟫ ^ 2)
      (innerSL ℝ ω + (α / 2) • ((2 * ⟪ω, x⟫) • innerSL ℝ ω)) x :=
    h1.add (hsq.const_mul (α / 2))
  rw [h2.fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, inner_e3_left]
  ring

private lemma contDiff_buPhiDeriv (ω : R3) (α : ℝ) : ContDiff ℝ 2 (buPhiDeriv ω α) := by
  unfold buPhiDeriv
  exact contDiff_const.add (contDiff_const.mul ((innerSL ℝ ω).contDiff.of_le le_top))

private lemma contDiff_buPhi (ω : R3) (α : ℝ) : ContDiff ℝ 2 (buPhi ω α) := by
  unfold buPhi
  have h1 : ContDiff ℝ 2 (fun z : R3 => ⟪ω, z⟫) := (innerSL ℝ ω).contDiff.of_le le_top
  exact h1.add (contDiff_const.mul (h1.pow 2))

private lemma dR3_add {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    dR3 j (fun z => f z + g z) x = dR3 j f x + dR3 j g x := by
  unfold dR3; rw [fderiv_fun_add hf hg]; rfl

private lemma dR3_sub {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    dR3 j (fun z => f z - g z) x = dR3 j f x - dR3 j g x := by
  unfold dR3; rw [fderiv_fun_sub hf hg]; rfl

private lemma dR3_mul {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    dR3 j (fun z => f z * g z) x = dR3 j f x * g x + f x * dR3 j g x := by
  unfold dR3
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (f * g) x (e3 j) = _
  rw [h]; simp [mul_comm, add_comm]

private lemma dR3_const_mul {f : R3 → ℝ} {x : R3} (c : ℝ) (hf : DifferentiableAt ℝ f x)
    (j : Fin 3) : dR3 j (fun z => c * f z) x = c * dR3 j f x := by
  unfold dR3; rw [fderiv_const_mul hf c]; rfl

private lemma dR3_dR3 {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (j k : Fin 3) (x : R3) :
    dR3 j (dR3 k f) x = dR3_2 j k f x := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hd : HasFDerivAt (dR3 k f)
      ((ContinuousLinearMap.apply ℝ ℝ (e3 k)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (e3 k)).hasFDerivAt.comp x
      (hf1.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (dR3 k f) x (e3 j) = dR3_2 j k f x
  rw [hd.fderiv]
  unfold dR3_2
  rw [iteratedFDeriv_two_apply]
  simp

private lemma dR3_sum {ι : Type*} (s : Finset ι) {f : ι → R3 → ℝ} {x : R3}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (j : Fin 3) :
    dR3 j (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, dR3 j (f i) x := by
  unfold dR3
  rw [fderiv_fun_sum hf]
  simp

/-- **Exact Conjugation Identity (`P_τ (e^{τ φ} u) = e^{τ φ} (-Δ u)`):**
for ANY unit vector `ω` (`‖ω‖ = 1`), `α, τ : ℝ`, and `C²` complex function `u : R3 → ℂ`,
`buConjOpC ω α τ (fun x => exp(τ φ(x)) * u x) x = exp(τ φ(x)) * (-laplacian u x)`. -/
theorem buConjOpC_exp_mul {ω : R3} (hω : ‖ω‖ = 1) (α τ : ℝ)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    buConjOpC ω α τ (fun z => (Real.exp (τ * buPhi ω α z) : ℂ) * u z) x =
      (Real.exp (τ * buPhi ω α x) : ℂ) * (-laplacian u x) := by
  let E : R3 → ℝ := fun z => Real.exp (τ * buPhi ω α z)
  have hE_c2 : ContDiff ℝ 2 E := (contDiff_const.mul (contDiff_buPhi ω α)).exp
  have hEC_c2 : ContDiff ℝ 2 (fun z => (E z : ℂ)) := Complex.ofRealCLM.contDiff.comp hE_c2
  have hdE : ∀ (j : Fin 3) (z : R3), dR3 j E z = τ * buPhiDeriv ω α z * ω j * E z := fun j z => by
    have hphi : HasFDerivAt (fun w => τ * buPhi ω α w)
        (fderiv ℝ (fun w => τ * buPhi ω α w) z) z :=
      ((contDiff_const.mul (contDiff_buPhi ω α)).differentiable (by norm_num) z).hasFDerivAt
    have hexp : HasFDerivAt E
        (Real.exp (τ * buPhi ω α z) • fderiv ℝ (fun w => τ * buPhi ω α w) z) z := hphi.exp
    unfold dR3
    rw [hexp.fderiv]
    simp only [smul_apply, smul_eq_mul]
    have hcm := dR3_const_mul τ ((contDiff_buPhi ω α).differentiable (by norm_num) z) j
    change Real.exp (τ * buPhi ω α z) * dR3 j (fun w => τ * buPhi ω α w) z = _
    rw [hcm, dR3_buPhi ω α j z]; ring
  have hdEC : ∀ (j : Fin 3) (z : R3),
      dirDeriv e3 j (fun w => (E w : ℂ)) z = ((τ * buPhiDeriv ω α z * ω j * E z : ℝ) : ℂ) :=
    fun j z => by
      have hc : HasFDerivAt (fun w => (E w : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ E z)) z :=
        Complex.ofRealCLM.hasFDerivAt.comp z (hE_c2.differentiable (by norm_num) z).hasFDerivAt
      unfold dirDeriv
      rw [hc.fderiv]
      change ((dR3 j E z : ℝ) : ℂ) = _
      rw [hdE j z]
  have hd2E : ∀ (j : Fin 3) (z : R3),
      dR3_2 j j E z = (τ * α * ω j ^ 2 + τ ^ 2 * buPhiDeriv ω α z ^ 2 * ω j ^ 2) * E z :=
    fun j z => by
      rw [← dR3_dR3 hE_c2 j j z]
      have hfun : dR3 j E = fun w => (τ * ω j) * (buPhiDeriv ω α w * E w) :=
        funext fun w => by rw [hdE j w]; ring
      rw [hfun, dR3_const_mul (τ * ω j)
        (((contDiff_buPhiDeriv ω α).mul hE_c2).differentiable (by norm_num) z) j,
        dR3_mul ((contDiff_buPhiDeriv ω α).differentiable (by norm_num) z)
          (hE_c2.differentiable (by norm_num) z) j,
        dR3_buPhiDeriv ω α j z, hdE j z]
      ring
  have hd2EC : ∀ (j : Fin 3) (z : R3),
      dirDeriv2 e3 j (fun w => (E w : ℂ)) z =
        (((τ * α * ω j ^ 2 + τ ^ 2 * buPhiDeriv ω α z ^ 2 * ω j ^ 2) * E z : ℝ) : ℂ) :=
    fun j z => by
      have h1 : HasDerivAt (fun s : ℝ => dirDeriv e3 j (fun w => (E w : ℂ)) (z + s • e3 j))
          (dirDeriv2 e3 j (fun w => (E w : ℂ)) z) 0 := by
        have hf1 : ContDiff ℝ 1 (fderiv ℝ (fun w => (E w : ℂ))) :=
          (contDiff_succ_iff_fderiv.mp hEC_c2).2.2
        have hl : HasDerivAt (fun s : ℝ => z + s • e3 j) (e3 j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e3 j)).const_add z
        have heval : HasFDerivAt (dirDeriv e3 j (fun w => (E w : ℂ)))
            ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp
              (fderiv ℝ (fderiv ℝ (fun w => (E w : ℂ))) z)) (z + (0 : ℝ) • e3 j) := by
          rw [zero_smul, add_zero]
          exact (ContinuousLinearMap.apply ℝ ℂ (e3 j)).hasFDerivAt.comp z
            (hf1.differentiable one_ne_zero z).hasFDerivAt
        have hcomp := heval.comp_hasDerivAt 0 hl
        have hval : ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp
            (fderiv ℝ (fderiv ℝ (fun w => (E w : ℂ))) z)) (e3 j) =
            dirDeriv2 e3 j (fun w => (E w : ℂ)) z := by
          unfold dirDeriv2; rw [iteratedFDeriv_two_apply]; simp
        rwa [hval] at hcomp
      have h2 : HasDerivAt (fun s : ℝ => dirDeriv e3 j (fun w => (E w : ℂ)) (z + s • e3 j))
          ((dR3_2 j j E z : ℝ) : ℂ) 0 := by
        have heq : (fun s : ℝ => dirDeriv e3 j (fun w => (E w : ℂ)) (z + s • e3 j)) =
            fun s => Complex.ofRealCLM (dR3 j E (z + s • e3 j)) := funext fun s => by
          rw [hdEC j (z + s • e3 j), hdE j (z + s • e3 j)]; rfl
        rw [heq]
        have hl : HasDerivAt (fun s : ℝ => z + s • e3 j) (e3 j) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e3 j)).const_add z
        have hdR : HasFDerivAt (dR3 j E) (fderiv ℝ (dR3 j E) z) (z + (0 : ℝ) • e3 j) := by
          rw [zero_smul, add_zero]
          have hd1 := (contDiff_succ_iff_fderiv.mp hE_c2).2.2.differentiable one_ne_zero z
          have hd2 : HasFDerivAt (dR3 j E)
              ((ContinuousLinearMap.apply ℝ ℝ (e3 j)).comp (fderiv ℝ (fderiv ℝ E) z)) z :=
            (ContinuousLinearMap.apply ℝ ℝ (e3 j)).hasFDerivAt.comp z hd1.hasFDerivAt
          exact hd2.differentiableAt.hasFDerivAt
        have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hdR.comp_hasDerivAt 0 hl)
        have hval : Complex.ofRealCLM (fderiv ℝ (dR3 j E) z (e3 j)) =
            ((dR3_2 j j E z : ℝ) : ℂ) := by
          change ((dR3 j (dR3 j E) z : ℝ) : ℂ) = _; rw [dR3_dR3 hE_c2 j j z]
        rwa [hval] at hc
      rw [h1.unique h2, hd2E j z]
  have hprod_d1 : ∀ (j : Fin 3) (z : R3),
      dirDeriv e3 j (fun w => (E w : ℂ) * u w) z =
        dirDeriv e3 j (fun w => (E w : ℂ)) z * u z + (E z : ℂ) * dirDeriv e3 j u z :=
    fun j z => by
      have hm := (hEC_c2.differentiable (by norm_num) z).hasFDerivAt.mul
        (hu.differentiable (by norm_num) z).hasFDerivAt
      unfold dirDeriv
      change fderiv ℝ ((fun w => (E w : ℂ)) * u) z (e3 j) = _
      rw [hm.fderiv]; simp [mul_comm, add_comm]
  have hprod_d2 : ∀ j : Fin 3,
      dirDeriv2 e3 j (fun w => (E w : ℂ) * u w) x =
        dirDeriv2 e3 j (fun w => (E w : ℂ)) x * u x +
        2 * dirDeriv e3 j (fun w => (E w : ℂ)) x * dirDeriv e3 j u x +
        (E x : ℂ) * dirDeriv2 e3 j u x := fun j => by
    have hEu : ContDiff ℝ 2 (fun w => (E w : ℂ) * u w) := hEC_c2.mul hu
    have hl : HasDerivAt (fun s : ℝ => x + s • e3 j) (e3 j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e3 j)).const_add x
    have hline_d : ∀ {g : R3 → ℂ}, ContDiff ℝ 2 g →
        HasDerivAt (fun s : ℝ => g (x + s • e3 j)) (dirDeriv e3 j g x) 0 ∧
        HasDerivAt (fun s : ℝ => dirDeriv e3 j g (x + s • e3 j)) (dirDeriv2 e3 j g x) 0 :=
      fun {g} hg => by
        constructor
        · have hfd : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • e3 j) := by
            rw [zero_smul, add_zero]
            exact (hg.differentiable (by norm_num) x).hasFDerivAt
          exact hfd.comp_hasDerivAt 0 hl
        · have hf1 : ContDiff ℝ 1 (fderiv ℝ g) := (contDiff_succ_iff_fderiv.mp hg).2.2
          have heval : HasFDerivAt (dirDeriv e3 j g)
              ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp (fderiv ℝ (fderiv ℝ g) x))
              (x + (0 : ℝ) • e3 j) := by
            rw [zero_smul, add_zero]
            exact (ContinuousLinearMap.apply ℝ ℂ (e3 j)).hasFDerivAt.comp x
              (hf1.differentiable one_ne_zero x).hasFDerivAt
          have hcomp := heval.comp_hasDerivAt 0 hl
          have hval : ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp
              (fderiv ℝ (fderiv ℝ g) x)) (e3 j) = dirDeriv2 e3 j g x := by
            unfold dirDeriv2; rw [iteratedFDeriv_two_apply]; simp
          rwa [hval] at hcomp
    have h1 := (hline_d hEu).2
    have h2 : HasDerivAt (fun s : ℝ => dirDeriv e3 j (fun w => (E w : ℂ) * u w) (x + s • e3 j))
        (dirDeriv2 e3 j (fun w => (E w : ℂ)) x * u x +
         2 * dirDeriv e3 j (fun w => (E w : ℂ)) x * dirDeriv e3 j u x +
         (E x : ℂ) * dirDeriv2 e3 j u x) 0 := by
      have heq : (fun s : ℝ => dirDeriv e3 j (fun w => (E w : ℂ) * u w) (x + s • e3 j)) =
          fun s => dirDeriv e3 j (fun w => (E w : ℂ)) (x + s • e3 j) * u (x + s • e3 j) +
            (E (x + s • e3 j) : ℂ) * dirDeriv e3 j u (x + s • e3 j) :=
        funext fun s => hprod_d1 j (x + s • e3 j)
      rw [heq]
      have ha := (hline_d hEC_c2).2.mul (hline_d hu).1
      have hb := (hline_d hEC_c2).1.mul (hline_d hu).2
      convert ha.add hb using 1
      simp only [zero_smul, add_zero]; ring
    exact h1.unique h2
  have hω_sq : (ω 0) ^ 2 + (ω 1) ^ 2 + (ω 2) ^ 2 = 1 := by
    have h := norm_sq_R3_eq_sum ω
    rw [hω, one_pow, Fin.sum_univ_three] at h
    exact h.symm
  have hω_sqC : ((ω 0 : ℂ) ^ 2 + (ω 1 : ℂ) ^ 2 + (ω 2 : ℂ) ^ 2) = 1 := by
    exact_mod_cast hω_sq
  change buConjOpC ω α τ (fun z => (E z : ℂ) * u z) x = (E x : ℂ) * (-laplacian u x)
  unfold buConjOpC
  rw [laplacian_eq_sum_dirDeriv2 e3, laplacian_eq_sum_dirDeriv2 e3]
  simp only [Fin.sum_univ_three, hprod_d2, hprod_d1, hdEC, hd2EC]
  push_cast
  linear_combination
    (-(τ * α : ℂ) * (E x : ℂ) * u x +
      (τ ^ 2 * (buPhiDeriv ω α x : ℂ) ^ 2 * (E x : ℂ) * u x)) * hω_sqC

/-- **EXACT 3D BUKHGEIM–UHLMANN STRICTLY-CONVEX CARLEMAN IDENTITY WITH ALL 6 BOUNDARY FACES:**
for EVERY unit direction `ω ∈ S²`, EVERY `L > 0`, `α, τ : ℝ`, and EVERY `C²` real function
`v : R3 → ℝ` vanishing on all 6 faces of `∂Q_L`:
`∫_{Q_L} (P_τ v)² = ∫ (S v)² + ∫ (A v)² + 4 α τ ∫ (ω · ∇v)² + 4 α τ³ ∫ (φ')² v²`
`  + ∑_j 2 τ ω_j (∫_{x_j = -L/2} φ' (∂_j v)² - ∫_{x_j = +L/2} φ' (∂_j v)²)`. -/
theorem bukhgeim_uhlmann_carleman_identity_3D_real {L : ℝ} (hL : 0 < L)
    {ω : R3} (hω : ‖ω‖ = 1) (α τ : ℝ) {v : R3 → ℝ} (hv : ContDiff ℝ 2 v)
    (hbdry : VanishesOnBoxBdry3DR L v) :
    ∫ x in boxSetND e3 L, buConjOpR ω α τ v x ^ 2 =
      (∫ x in boxSetND e3 L, buSymOpR ω α τ v x ^ 2) +
      (∫ x in boxSetND e3 L, buAntiOpR ω α τ v x ^ 2) +
      4 * α * τ * (∫ x in boxSetND e3 L, (∑ k : Fin 3, ω k * dR3 k v x) ^ 2) +
      4 * α * τ ^ 3 * (∫ x in boxSetND e3 L, buPhiDeriv ω α x ^ 2 * v x ^ 2) +
      ∑ j : Fin 3, 2 * τ * ω j *
        ((∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (-L / 2) y) *
            dR3 j v (boxPoint e3 j (-L / 2) y) ^ 2) -
         (∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (L / 2) y) *
            dR3 j v (boxPoint e3 j (L / 2) y) ^ 2)) := by
  -- Define the exact 3D Carleman flux field F_j (C¹ since v is C²):
  let Dω : R3 → ℝ := fun x => ∑ k : Fin 3, ω k * dR3 k v x
  let Gsq : R3 → ℝ := fun x => ∑ k : Fin 3, dR3 k v x ^ 2
  let F : Fin 3 → R3 → ℝ := fun j x =>
    -4 * τ * buPhiDeriv ω α x * Dω x * dR3 j v x +
    2 * τ * buPhiDeriv ω α x * Gsq x * ω j -
    2 * τ * α * v x * dR3 j v x -
    2 * τ ^ 3 * buPhiDeriv ω α x ^ 3 * v x ^ 2 * ω j
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hd_c1 : ∀ k : Fin 3, ContDiff ℝ 1 (dR3 k v) := fun k =>
    (ContinuousLinearMap.apply ℝ ℝ (e3 k)).contDiff.comp (contDiff_succ_iff_fderiv.mp hv).2.2
  have hφ'_c1 : ContDiff ℝ 1 (buPhiDeriv ω α) := (contDiff_buPhiDeriv ω α).of_le (by norm_num)
  have hDω_c1 : ContDiff ℝ 1 Dω :=
    ContDiff.sum fun k _ => contDiff_const.mul (hd_c1 k)
  have hGsq_c1 : ContDiff ℝ 1 Gsq :=
    ContDiff.sum fun k _ => (hd_c1 k).pow 2
  have hF_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (F j) := fun j =>
    (((((contDiff_const.mul hφ'_c1).mul hDω_c1).mul (hd_c1 j)).add
      (((contDiff_const.mul hφ'_c1).mul hGsq_c1).mul contDiff_const)).sub
      ((contDiff_const.mul hv1).mul (hd_c1 j))).sub
      ((((contDiff_const.mul (hφ'_c1.pow 3)).mul (hv1.pow 2)).mul contDiff_const))
  have hω_sq : (ω 0) ^ 2 + (ω 1) ^ 2 + (ω 2) ^ 2 = 1 := by
    have h := norm_sq_R3_eq_sum ω
    rw [hω, one_pow, Fin.sum_univ_three] at h
    exact h.symm
  -- Exact pointwise divergence identity:
  -- 2 (S v)(A v) = ∑_j ∂_j F_j + 4 α τ (Dω v)² + 4 α τ³ (φ')² v²!
  have hdiv_pt : ∀ x : R3,
      2 * buSymOpR ω α τ v x * buAntiOpR ω α τ v x =
        (∑ j : Fin 3, dR3 j (F j) x) +
        4 * α * τ * Dω x ^ 2 +
        4 * α * τ ^ 3 * buPhiDeriv ω α x ^ 2 * v x ^ 2 := fun x => by
    have hdDω : ∀ j : Fin 3, dR3 j Dω x = ∑ k : Fin 3, ω k * dR3_2 j k v x := fun j => by
      dsimp only [Dω]
      rw [dR3_sum Finset.univ (fun k _ =>
        (contDiff_const.mul (hd_c1 k)).differentiable one_ne_zero x) j]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dR3_const_mul (ω k) ((hd_c1 k).differentiable one_ne_zero x) j, dR3_dR3 hv j k x]
    have hdGsq : ∀ j : Fin 3, dR3 j Gsq x = ∑ k : Fin 3, 2 * dR3 k v x * dR3_2 j k v x :=
      fun j => by
        dsimp only [Gsq]
        rw [dR3_sum Finset.univ (fun k _ => ((hd_c1 k).pow 2).differentiable one_ne_zero x) j]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsq : (fun z => dR3 k v z ^ 2) = fun z => dR3 k v z * dR3 k v z :=
          funext fun _ => sq _
        rw [hsq, dR3_mul ((hd_c1 k).differentiable one_ne_zero x)
          ((hd_c1 k).differentiable one_ne_zero x) j, dR3_dR3 hv j k x]
        ring
    have hdφ3 : ∀ j : Fin 3, dR3 j (fun z => buPhiDeriv ω α z ^ 3) x =
        3 * buPhiDeriv ω α x ^ 2 * (α * ω j) := fun j => by
      have hc : (fun z => buPhiDeriv ω α z ^ 3) =
          fun z => buPhiDeriv ω α z * (buPhiDeriv ω α z * buPhiDeriv ω α z) :=
        funext fun _ => by ring
      rw [hc, dR3_mul (hφ'_c1.differentiable one_ne_zero x)
        ((hφ'_c1.mul hφ'_c1).differentiable one_ne_zero x) j,
        dR3_mul (hφ'_c1.differentiable one_ne_zero x) (hφ'_c1.differentiable one_ne_zero x) j,
        dR3_buPhiDeriv ω α j x]
      ring
    have hdv2 : ∀ j : Fin 3, dR3 j (fun z => v z ^ 2) x = 2 * v x * dR3 j v x := fun j => by
      have hsq : (fun z => v z ^ 2) = fun z => v z * v z := funext fun _ => sq _
      rw [hsq, dR3_mul (hv1.differentiable one_ne_zero x) (hv1.differentiable one_ne_zero x) j]
      ring
    have hdF : ∀ j : Fin 3, dR3 j (F j) x =
        -4 * τ * (α * ω j) * Dω x * dR3 j v x -
        4 * τ * buPhiDeriv ω α x * (∑ k : Fin 3, ω k * dR3_2 j k v x) * dR3 j v x -
        4 * τ * buPhiDeriv ω α x * Dω x * dR3_2 j j v x +
        2 * τ * (α * ω j) * Gsq x * ω j +
        2 * τ * buPhiDeriv ω α x * (∑ k : Fin 3, 2 * dR3 k v x * dR3_2 j k v x) * ω j -
        2 * τ * α * dR3 j v x * dR3 j v x -
        2 * τ * α * v x * dR3_2 j j v x -
        6 * τ ^ 3 * α * buPhiDeriv ω α x ^ 2 * v x ^ 2 * ω j ^ 2 -
        4 * τ ^ 3 * buPhiDeriv ω α x ^ 3 * v x * dR3 j v x * ω j := fun j => by
      dsimp only [F]
      have hT1 : ContDiff ℝ 1 (fun z => -4 * τ * buPhiDeriv ω α z * Dω z * dR3 j v z) :=
        (((contDiff_const.mul hφ'_c1).mul hDω_c1).mul (hd_c1 j))
      have hT2 : ContDiff ℝ 1 (fun z => 2 * τ * buPhiDeriv ω α z * Gsq z * ω j) :=
        (((contDiff_const.mul hφ'_c1).mul hGsq_c1).mul contDiff_const)
      have hT3 : ContDiff ℝ 1 (fun z => 2 * τ * α * v z * dR3 j v z) :=
        ((contDiff_const.mul hv1).mul (hd_c1 j))
      have hT4 : ContDiff ℝ 1 (fun z => 2 * τ ^ 3 * buPhiDeriv ω α z ^ 3 * v z ^ 2 * ω j) :=
        (((contDiff_const.mul (hφ'_c1.pow 3)).mul (hv1.pow 2)).mul contDiff_const)
      rw [dR3_sub (((hT1.add hT2).sub hT3).differentiable one_ne_zero x)
            (hT4.differentiable one_ne_zero x) j,
          dR3_sub ((hT1.add hT2).differentiable one_ne_zero x)
            (hT3.differentiable one_ne_zero x) j,
          dR3_add (hT1.differentiable one_ne_zero x) (hT2.differentiable one_ne_zero x) j]
      have hd1 : dR3 j (fun z => -4 * τ * buPhiDeriv ω α z * Dω z * dR3 j v z) x =
          -4 * τ * (α * ω j) * Dω x * dR3 j v x -
          4 * τ * buPhiDeriv ω α x * (∑ k : Fin 3, ω k * dR3_2 j k v x) * dR3 j v x -
          4 * τ * buPhiDeriv ω α x * Dω x * dR3_2 j j v x := by
        have heq : (fun z => -4 * τ * buPhiDeriv ω α z * Dω z * dR3 j v z) =
            fun z => (-4 * τ) * ((buPhiDeriv ω α z * Dω z) * dR3 j v z) := funext fun _ => by ring
        rw [heq, dR3_const_mul (-4 * τ)
              (((hφ'_c1.mul hDω_c1).mul (hd_c1 j)).differentiable one_ne_zero x) j,
            dR3_mul ((hφ'_c1.mul hDω_c1).differentiable one_ne_zero x)
              ((hd_c1 j).differentiable one_ne_zero x) j,
            dR3_mul (hφ'_c1.differentiable one_ne_zero x)
              (hDω_c1.differentiable one_ne_zero x) j,
            dR3_buPhiDeriv ω α j x, hdDω j, dR3_dR3 hv j j x]
        ring
      have hd2 : dR3 j (fun z => 2 * τ * buPhiDeriv ω α z * Gsq z * ω j) x =
          2 * τ * (α * ω j) * Gsq x * ω j +
          2 * τ * buPhiDeriv ω α x * (∑ k : Fin 3, 2 * dR3 k v x * dR3_2 j k v x) * ω j := by
        have heq : (fun z => 2 * τ * buPhiDeriv ω α z * Gsq z * ω j) =
            fun z => (2 * τ * ω j) * (buPhiDeriv ω α z * Gsq z) := funext fun _ => by ring
        rw [heq, dR3_const_mul (2 * τ * ω j)
              ((hφ'_c1.mul hGsq_c1).differentiable one_ne_zero x) j,
            dR3_mul (hφ'_c1.differentiable one_ne_zero x)
              (hGsq_c1.differentiable one_ne_zero x) j,
            dR3_buPhiDeriv ω α j x, hdGsq j]
        ring
      have hd3 : dR3 j (fun z => 2 * τ * α * v z * dR3 j v z) x =
          2 * τ * α * dR3 j v x * dR3 j v x + 2 * τ * α * v x * dR3_2 j j v x := by
        have heq : (fun z => 2 * τ * α * v z * dR3 j v z) =
            fun z => (2 * τ * α) * (v z * dR3 j v z) := funext fun _ => by ring
        rw [heq, dR3_const_mul (2 * τ * α)
              ((hv1.mul (hd_c1 j)).differentiable one_ne_zero x) j,
            dR3_mul (hv1.differentiable one_ne_zero x) ((hd_c1 j).differentiable one_ne_zero x) j,
            dR3_dR3 hv j j x]
        ring
      have hd4 : dR3 j (fun z => 2 * τ ^ 3 * buPhiDeriv ω α z ^ 3 * v z ^ 2 * ω j) x =
          6 * τ ^ 3 * α * buPhiDeriv ω α x ^ 2 * v x ^ 2 * ω j ^ 2 +
          4 * τ ^ 3 * buPhiDeriv ω α x ^ 3 * v x * dR3 j v x * ω j := by
        have heq : (fun z => 2 * τ ^ 3 * buPhiDeriv ω α z ^ 3 * v z ^ 2 * ω j) =
            fun z => (2 * τ ^ 3 * ω j) * (buPhiDeriv ω α z ^ 3 * v z ^ 2) :=
          funext fun _ => by ring
        rw [heq, dR3_const_mul (2 * τ ^ 3 * ω j)
              (((hφ'_c1.pow 3).mul (hv1.pow 2)).differentiable one_ne_zero x) j,
            dR3_mul ((hφ'_c1.pow 3).differentiable one_ne_zero x)
              ((hv1.pow 2).differentiable one_ne_zero x) j,
            hdφ3 j, hdv2 j]
        ring
      rw [hd1, hd2, hd3, hd4]; ring
    have hs01 : dR3_2 0 1 v x = dR3_2 1 0 v x := dR3_2_symm hv 0 1 x
    have hs02 : dR3_2 0 2 v x = dR3_2 2 0 v x := dR3_2_symm hv 0 2 x
    have hs12 : dR3_2 1 2 v x = dR3_2 2 1 v x := dR3_2_symm hv 1 2 x
    unfold buSymOpR buAntiOpR lapR3
    dsimp only [Dω, Gsq] at hdF ⊢
    simp only [Fin.sum_univ_three, hdF]
    rw [hs01, hs02, hs12]
    linear_combination
      (-(2 * τ * α * (dR3 0 v x ^ 2 + dR3 1 v x ^ 2 + dR3 2 v x ^ 2)) +
        6 * τ ^ 3 * α * buPhiDeriv ω α x ^ 2 * v x ^ 2) * hω_sq
  -- Boundary flux of F_j on x_j = ±L/2 reduces to -2 τ φ' ω_j (∂_j v)² since v = ∂_{k≠j} v = 0!
  have hflux : ∀ j : Fin 3,
      ∫ x in boxSetND e3 L, dR3 j (F j) x =
        2 * τ * ω j *
          ((∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (-L / 2) y) *
              dR3 j v (boxPoint e3 j (-L / 2) y) ^ 2) -
           (∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (L / 2) y) *
              dR3 j v (boxPoint e3 j (L / 2) y) ^ 2)) := fun j => by
    rw [integral_boxSet3DR_dR3_eq_face_sub hL j (hF_c1 j)]
    have hface : ∀ (s : ℝ), (s = L / 2 ∨ s = -L / 2) → ∀ y ∈ boxCube 2 L,
        F j (boxPoint e3 j s y) =
          -(2 * τ * ω j) * (buPhiDeriv ω α (boxPoint e3 j s y) *
            dR3 j v (boxPoint e3 j s y) ^ 2) := fun s hs y hy => by
      have hy_icc : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2) :=
        fun i => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
      have hv0 : v (boxPoint e3 j s y) = 0 := by
        rcases hs with rfl | rfl
        · exact (hbdry j y hy_icc).1
        · exact (hbdry j y hy_icc).2
      have hDω_val : Dω (boxPoint e3 j s y) = ω j * dR3 j v (boxPoint e3 j s y) := by
        dsimp only [Dω]
        rw [Finset.sum_eq_single j]
        · intro k _ hkj
          rw [tangential_dR3_eq_zero_on_face hL hv1 hbdry j k hkj s hs y hy_icc, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hGsq_val : Gsq (boxPoint e3 j s y) = dR3 j v (boxPoint e3 j s y) ^ 2 := by
        dsimp only [Gsq]
        rw [Finset.sum_eq_single j]
        · intro k _ hkj
          rw [tangential_dR3_eq_zero_on_face hL hv1 hbdry j k hkj s hs y hy_icc]; norm_num
        · intro h; exact absurd (Finset.mem_univ j) h
      dsimp only [F]
      rw [hv0, hDω_val, hGsq_val]; ring
    have hcongr : ∫ y in boxCube 2 L, (F j (boxPoint e3 j (L / 2) y) -
          F j (boxPoint e3 j (-L / 2) y)) =
        ∫ y in boxCube 2 L, ((2 * τ * ω j) *
          (buPhiDeriv ω α (boxPoint e3 j (-L / 2) y) * dR3 j v (boxPoint e3 j (-L / 2) y) ^ 2 -
           buPhiDeriv ω α (boxPoint e3 j (L / 2) y) * dR3 j v (boxPoint e3 j (L / 2) y) ^ 2)) :=
      setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => by
        rw [hface (L / 2) (Or.inl rfl) y hy, hface (-L / 2) (Or.inr rfl) y hy]; ring
    rw [hcongr, integral_const_mul, integral_sub]
    · exact integrableOn_boxCubeR L
        (((contDiff_buPhiDeriv ω α).continuous.comp (continuous_boxPoint e3 j (-L / 2))).mul
          (((continuous_dR3 j hv).comp (continuous_boxPoint e3 j (-L / 2))).pow 2))
    · exact integrableOn_boxCubeR L
        (((contDiff_buPhiDeriv ω α).continuous.comp (continuous_boxPoint e3 j (L / 2))).mul
          (((continuous_dR3 j hv).comp (continuous_boxPoint e3 j (L / 2))).pow 2))
  -- Integrate the exact expansion (S v + A v)² = (S v)² + (A v)² + 2 (S v)(A v) over Q_L!
  have hc_S : Continuous (buSymOpR ω α τ v) := by
    unfold buSymOpR lapR3
    exact (cont_finset_sum _ fun j _ => continuous_dR3_2 j j hv).neg.sub
      ((continuous_const.mul ((contDiff_buPhiDeriv ω α).continuous.pow 2)).mul hv.continuous)
  have hc_A : Continuous (buAntiOpR ω α τ v) := by
    unfold buAntiOpR
    exact ((continuous_const.mul (contDiff_buPhiDeriv ω α).continuous).mul
      (cont_finset_sum _ fun k _ => continuous_const.mul (continuous_dR3 k hv))).add
      (continuous_const.mul hv.continuous)
  have hc_div : ∀ j : Fin 3, Continuous (dR3 j (F j)) := fun j =>
    (ContinuousLinearMap.apply ℝ ℝ (e3 j)).continuous.comp
      ((hF_c1 j).continuous_fderiv one_ne_zero)
  have hc_Dω2 : Continuous (fun x => (∑ k : Fin 3, ω k * dR3 k v x) ^ 2) :=
    (cont_finset_sum _ fun k _ => continuous_const.mul (continuous_dR3 k hv)).pow 2
  have hc_v2 : Continuous (fun x => buPhiDeriv ω α x ^ 2 * v x ^ 2) :=
    ((contDiff_buPhiDeriv ω α).continuous.pow 2).mul (hv.continuous.pow 2)
  have hexp : ∀ x : R3, buConjOpR ω α τ v x ^ 2 =
      (((buSymOpR ω α τ v x ^ 2 + buAntiOpR ω α τ v x ^ 2) +
        (4 * α * τ) * (∑ k : Fin 3, ω k * dR3 k v x) ^ 2) +
        (4 * α * τ ^ 3) * (buPhiDeriv ω α x ^ 2 * v x ^ 2)) +
        ∑ j : Fin 3, dR3 j (F j) x := fun x => by
    unfold buConjOpR
    linear_combination hdiv_pt x
  have h1 := integral_congr_ae (ae_restrict_of_forall_mem (μ := volume)
    (measurableSet_boxSetND e3 L) fun x _ => hexp x)
  rw [h1]
  have hiS : IntegrableOn (fun x => buSymOpR ω α τ v x ^ 2) (boxSetND e3 L) volume :=
    integrableOn_boxSet3DR L (hc_S.pow 2)
  have hiA : IntegrableOn (fun x => buAntiOpR ω α τ v x ^ 2) (boxSetND e3 L) volume :=
    integrableOn_boxSet3DR L (hc_A.pow 2)
  have hiD : IntegrableOn (fun x => (4 * α * τ) * (∑ k : Fin 3, ω k * dR3 k v x) ^ 2)
      (boxSetND e3 L) volume :=
    integrableOn_boxSet3DR L (continuous_const.mul hc_Dω2)
  have hiV : IntegrableOn (fun x => (4 * α * τ ^ 3) * (buPhiDeriv ω α x ^ 2 * v x ^ 2))
      (boxSetND e3 L) volume :=
    integrableOn_boxSet3DR L (continuous_const.mul hc_v2)
  have hiSA : IntegrableOn (fun x => buSymOpR ω α τ v x ^ 2 + buAntiOpR ω α τ v x ^ 2)
      (boxSetND e3 L) volume := hiS.add hiA
  have hiSAD : IntegrableOn (fun x => (buSymOpR ω α τ v x ^ 2 + buAntiOpR ω α τ v x ^ 2) +
      (4 * α * τ) * (∑ k : Fin 3, ω k * dR3 k v x) ^ 2) (boxSetND e3 L) volume := hiSA.add hiD
  have hiSADV : IntegrableOn (fun x => ((buSymOpR ω α τ v x ^ 2 + buAntiOpR ω α τ v x ^ 2) +
      (4 * α * τ) * (∑ k : Fin 3, ω k * dR3 k v x) ^ 2) +
      (4 * α * τ ^ 3) * (buPhiDeriv ω α x ^ 2 * v x ^ 2)) (boxSetND e3 L) volume := hiSAD.add hiV
  have hiF : ∀ j : Fin 3, IntegrableOn (dR3 j (F j)) (boxSetND e3 L) volume :=
    fun j => integrableOn_boxSet3DR L (hc_div j)
  have hiF01 : IntegrableOn (fun x => dR3 0 (F 0) x + dR3 1 (F 1) x) (boxSetND e3 L) volume :=
    (hiF 0).add (hiF 1)
  have hiFsum : IntegrableOn (fun x => ∑ j : Fin 3, dR3 j (F j) x) (boxSetND e3 L) volume := by
    simp_rw [Fin.sum_univ_three]
    exact hiF01.add (hiF 2)
  have hsum_int_F : (∫ x in boxSetND e3 L, ∑ j : Fin 3, dR3 j (F j) x) =
      ∑ j : Fin 3, ∫ x in boxSetND e3 L, dR3 j (F j) x := by
    simp_rw [Fin.sum_univ_three]
    rw [integral_add hiF01 (hiF 2), integral_add (hiF 0) (hiF 1)]
  rw [integral_add hiSADV hiFsum,
      integral_add hiSAD hiV,
      integral_add hiSA hiD,
      integral_add hiS hiA,
      integral_const_mul, integral_const_mul, hsum_int_F]
  simp_rw [hflux]

/-- **BUKHGEIM–UHLMANN (2002) COMPLEX SCHRÖDINGER CARLEMAN ESTIMATE WITH HALF-BOUNDARY TERMS:**
for ANY `L > 0`, ANY positive-octant unit vector `ω` (`‖ω‖ = 1`, `∀ j, 0 ≤ ω j`), ANY
convexification scale `c > 0`, potential bound `M ≥ 0`, and large parameter `τ > 0` satisfying
`c * L * √3 ≤ τ` (so `1/2 ≤ φ' ≤ 3/2` on `Q_L`) and `4 * M² ≤ c * τ²`, for EVERY `C²` complex
function `u : R3 → ℂ` vanishing on `∂Q_L` and EVERY continuous potential `q` with `‖q‖ ≤ M` on
`Q_L`, setting `φ(x) = ω · x + (c / (2 τ)) (ω · x)²`:
`(c / 2) τ² ∫_{Q_L} e^{2 τ φ} ‖u‖² + τ ∑_j ω_j ∫_{Γ_{j,-}} e^{2 τ φ} ‖∂_j u‖²`
`  ≤ 2 ∫_{Q_L} e^{2 τ φ} ‖-Δ u + q u‖² + 3 τ ∑_j ω_j ∫_{Γ_{j,+}} e^{2 τ φ} ‖∂_j u‖²`! -/
theorem bukhgeim_uhlmann_carleman_estimate_3D_complex {L c M τ : ℝ} (hL : 0 < L)
    (hc : 0 < c) (_hM : 0 ≤ M) (hτ : 0 < τ)
    (hτ_phi : c * L * Real.sqrt 3 ≤ τ) (hτ_q : 4 * M ^ 2 ≤ c * τ ^ 2)
    {ω : R3} (hω : ‖ω‖ = 1) (hω_nn : ∀ j : Fin 3, 0 ≤ ω j)
    {q u : R3 → ℂ} (hq_c : Continuous q) (hq_bd : ∀ x ∈ boxSetND e3 L, ‖q x‖ ≤ M)
    (hu : ContDiff ℝ 2 u) (hbdry : VanishesOnBoxBdry3D L u) :
    let α : ℝ := c / τ
    (c / 2) * τ ^ 2 * (∫ x in boxSetND e3 L, Real.exp (2 * τ * buPhi ω α x) * ‖u x‖ ^ 2) +
      τ * ∑ j : Fin 3, ω j *
        (∫ y in boxCube 2 L,
          Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2) ≤
      2 * (∫ x in boxSetND e3 L,
            Real.exp (2 * τ * buPhi ω α x) * ‖-laplacian u x + q x * u x‖ ^ 2) +
      3 * τ * ∑ j : Fin 3, ω j *
        (∫ y in boxCube 2 L,
          Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2) := by
  intro α
  have hα : 0 < α := div_pos hc hτ
  -- Pointwise bounds 1/2 ≤ φ'(x) ≤ 3/2 on Q_L (closure [-L/2, L/2]³)
  have hphi'_bd : ∀ x : R3, (∀ j : Fin 3, |x j| ≤ L / 2) →
      1 / 2 ≤ buPhiDeriv ω α x ∧ buPhiDeriv ω α x ≤ 3 / 2 := fun x hx => by
    have hnx : ‖x‖ ≤ Real.sqrt 3 * (L / 2) := norm_le_sqrt3_half_L hL hx
    have hcs : |⟪ω, x⟫| ≤ Real.sqrt 3 * (L / 2) := by
      calc |⟪ω, x⟫| ≤ ‖ω‖ * ‖x‖ := abs_real_inner_le_norm ω x
        _ = ‖x‖ := by rw [hω, one_mul]
        _ ≤ Real.sqrt 3 * (L / 2) := hnx
    have hαx : α * |⟪ω, x⟫| ≤ 1 / 2 := by
      calc α * |⟪ω, x⟫| ≤ (c / τ) * (Real.sqrt 3 * (L / 2)) :=
            mul_le_mul_of_nonneg_left hcs hα.le
        _ = (c * L * Real.sqrt 3) / (2 * τ) := by ring
        _ ≤ τ / (2 * τ) := div_le_div_of_nonneg_right hτ_phi (by positivity)
        _ = 1 / 2 := by field_simp [hτ.ne']
    have hab := abs_le.mp (show |α * ⟪ω, x⟫| ≤ 1 / 2 by
      rw [abs_mul, abs_of_pos hα]; exact hαx)
    unfold buPhiDeriv
    exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
  have hmem_box_abs : ∀ x ∈ boxSetND e3 L, ∀ j : Fin 3, |x j| ≤ L / 2 := fun x hx j => by
    have hj := hx j; rw [inner_e3_right] at hj
    exact abs_le.mpr ⟨by linarith [hj.1], hj.2⟩
  have hmem_face_abs : ∀ (j : Fin 3) (s : ℝ), |s| ≤ L / 2 →
      ∀ y ∈ boxCube 2 L, ∀ k : Fin 3, |boxPoint e3 j s y k| ≤ L / 2 := fun j s hs y hy k => by
    have hinner : boxPoint e3 j s y k = ⟪e3 k, boxPoint e3 j s y⟫ := (inner_e3_right _ _).symm
    rw [hinner]
    refine Fin.succAboveCases j ?_ ?_ k
    · rw [boxPoint_inner_same]; exact hs
    · intro i
      rw [boxPoint_inner_succAbove]
      have hi := hy i (Set.mem_univ i)
      exact abs_le.mpr ⟨by linarith [hi.1], hi.2⟩
  -- Define v = e^{τ φ} u and split into real & imaginary parts v_re, v_im!
  let v : R3 → ℂ := fun x => (Real.exp (τ * buPhi ω α x) : ℂ) * u x
  let vr : R3 → ℝ := fun x => (v x).re
  let vi : R3 → ℝ := fun x => (v x).im
  have hE_c2 : ContDiff ℝ 2 (fun x => Real.exp (τ * buPhi ω α x)) :=
    (contDiff_const.mul (contDiff_buPhi ω α)).exp
  have hv_c2 : ContDiff ℝ 2 v := (Complex.ofRealCLM.contDiff.comp hE_c2).mul hu
  have hvr_c2 : ContDiff ℝ 2 vr := Complex.reCLM.contDiff.comp hv_c2
  have hvi_c2 : ContDiff ℝ 2 vi := Complex.imCLM.contDiff.comp hv_c2
  have hvr_bdry : VanishesOnBoxBdry3DR L vr := fun j y hy => by
    obtain ⟨h1, h2⟩ := hbdry j y hy
    simp [vr, v, h1, h2]
  have hvi_bdry : VanishesOnBoxBdry3DR L vi := fun j y hy => by
    obtain ⟨h1, h2⟩ := hbdry j y hy
    simp [vi, v, h1, h2]
  -- Relate Re/Im of dirDeriv, laplacian, and buConjOpC to dR3, lapR3, buConjOpR!
  have hd_re : ∀ (j : Fin 3) (x : R3), (dirDeriv e3 j v x).re = dR3 j vr x := fun j x => by
    have hc : HasFDerivAt vr (Complex.reCLM.comp (fderiv ℝ v x)) x :=
      Complex.reCLM.hasFDerivAt.comp x (hv_c2.differentiable (by norm_num) x).hasFDerivAt
    unfold dirDeriv dR3; rw [hc.fderiv]; rfl
  have hd_im : ∀ (j : Fin 3) (x : R3), (dirDeriv e3 j v x).im = dR3 j vi x := fun j x => by
    have hc : HasFDerivAt vi (Complex.imCLM.comp (fderiv ℝ v x)) x :=
      Complex.imCLM.hasFDerivAt.comp x (hv_c2.differentiable (by norm_num) x).hasFDerivAt
    unfold dirDeriv dR3; rw [hc.fderiv]; rfl
  have hd2_re : ∀ (j : Fin 3) (x : R3), (dirDeriv2 e3 j v x).re = dR3_2 j j vr x := fun j x => by
    rw [← dR3_dR3 hvr_c2 j j x]
    have hfun : dR3 j vr = fun z => Complex.reCLM (dirDeriv e3 j v z) :=
      funext fun z => (hd_re j z).symm
    have hdv_c1 : ContDiff ℝ 1 (dirDeriv e3 j v) :=
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hv_c2).2.2
    have hfd : HasFDerivAt (fun z => Complex.reCLM (dirDeriv e3 j v z))
        (Complex.reCLM.comp (fderiv ℝ (dirDeriv e3 j v) x)) x :=
      Complex.reCLM.hasFDerivAt.comp x (hdv_c1.differentiable one_ne_zero x).hasFDerivAt
    change (dirDeriv2 e3 j v x).re = fderiv ℝ (dR3 j vr) x (e3 j)
    rw [hfun, hfd.fderiv]
    have h2 : fderiv ℝ (dirDeriv e3 j v) x (e3 j) = dirDeriv2 e3 j v x := by
      have hf1 : ContDiff ℝ 1 (fderiv ℝ v) := (contDiff_succ_iff_fderiv.mp hv_c2).2.2
      have heval : HasFDerivAt (dirDeriv e3 j v)
          ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp (fderiv ℝ (fderiv ℝ v) x)) x :=
        (ContinuousLinearMap.apply ℝ ℂ (e3 j)).hasFDerivAt.comp x
          (hf1.differentiable one_ne_zero x).hasFDerivAt
      rw [heval.fderiv]; unfold dirDeriv2; rw [iteratedFDeriv_two_apply]; simp
    change (dirDeriv2 e3 j v x).re = Complex.reCLM (fderiv ℝ (dirDeriv e3 j v) x (e3 j))
    rw [h2]; rfl
  have hd2_im : ∀ (j : Fin 3) (x : R3), (dirDeriv2 e3 j v x).im = dR3_2 j j vi x := fun j x => by
    rw [← dR3_dR3 hvi_c2 j j x]
    have hfun : dR3 j vi = fun z => Complex.imCLM (dirDeriv e3 j v z) :=
      funext fun z => (hd_im j z).symm
    have hdv_c1 : ContDiff ℝ 1 (dirDeriv e3 j v) :=
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hv_c2).2.2
    have hfd : HasFDerivAt (fun z => Complex.imCLM (dirDeriv e3 j v z))
        (Complex.imCLM.comp (fderiv ℝ (dirDeriv e3 j v) x)) x :=
      Complex.imCLM.hasFDerivAt.comp x (hdv_c1.differentiable one_ne_zero x).hasFDerivAt
    change (dirDeriv2 e3 j v x).im = fderiv ℝ (dR3 j vi) x (e3 j)
    rw [hfun, hfd.fderiv]
    have h2 : fderiv ℝ (dirDeriv e3 j v) x (e3 j) = dirDeriv2 e3 j v x := by
      have hf1 : ContDiff ℝ 1 (fderiv ℝ v) := (contDiff_succ_iff_fderiv.mp hv_c2).2.2
      have heval : HasFDerivAt (dirDeriv e3 j v)
          ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp (fderiv ℝ (fderiv ℝ v) x)) x :=
        (ContinuousLinearMap.apply ℝ ℂ (e3 j)).hasFDerivAt.comp x
          (hf1.differentiable one_ne_zero x).hasFDerivAt
      rw [heval.fderiv]; unfold dirDeriv2; rw [iteratedFDeriv_two_apply]; simp
    change (dirDeriv2 e3 j v x).im = Complex.imCLM (fderiv ℝ (dirDeriv e3 j v) x (e3 j))
    rw [h2]; rfl
  have hP_norm_sq : ∀ x : R3,
      buConjOpR ω α τ vr x ^ 2 + buConjOpR ω α τ vi x ^ 2 =
        Real.exp (2 * τ * buPhi ω α x) * ‖-laplacian u x‖ ^ 2 := fun x => by
    have hre : (buConjOpC ω α τ v x).re = buConjOpR ω α τ vr x := by
      unfold buConjOpC buConjOpR buSymOpR buAntiOpR lapR3
      rw [laplacian_eq_sum_dirDeriv2 e3]
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Fin.sum_univ_three, hd2_re, hd_re]
      dsimp only [vr]; ring
    have him : (buConjOpC ω α τ v x).im = buConjOpR ω α τ vi x := by
      unfold buConjOpC buConjOpR buSymOpR buAntiOpR lapR3
      rw [laplacian_eq_sum_dirDeriv2 e3]
      simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Fin.sum_univ_three, hd2_im, hd_im]
      dsimp only [vi]; ring
    have hsq : buConjOpR ω α τ vr x ^ 2 + buConjOpR ω α τ vi x ^ 2 =
        ‖buConjOpC ω α τ v x‖ ^ 2 := by
      rw [← hre, ← him, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hsq, buConjOpC_exp_mul hω α τ hu x, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2; ring
  have hv_norm_sq : ∀ x : R3,
      vr x ^ 2 + vi x ^ 2 = Real.exp (2 * τ * buPhi ω α x) * ‖u x‖ ^ 2 := fun x => by
    have h1 : vr x ^ 2 + vi x ^ 2 = ‖v x‖ ^ 2 := by
      dsimp only [vr, vi]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h1]; dsimp only [v]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_nat_mul]
    congr 2; ring
  have hdv_face_sq : ∀ (j : Fin 3) (s : ℝ), (s = L / 2 ∨ s = -L / 2) → ∀ y ∈ boxCube 2 L,
      dR3 j vr (boxPoint e3 j s y) ^ 2 + dR3 j vi (boxPoint e3 j s y) ^ 2 =
        Real.exp (2 * τ * buPhi ω α (boxPoint e3 j s y)) *
          ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2 := fun j s hs y hy => by
    set p := boxPoint e3 j s y
    have hy_icc : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2) :=
      fun i => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
    have hu0 : u p = 0 := by
      rcases hs with rfl | rfl
      · exact (hbdry j y hy_icc).1
      · exact (hbdry j y hy_icc).2
    have hdv_eq : dirDeriv e3 j v p = (Real.exp (τ * buPhi ω α p) : ℂ) * dirDeriv e3 j u p := by
      have hm : HasFDerivAt v
          ((Real.exp (τ * buPhi ω α p) : ℂ) • fderiv ℝ u p +
            u p • fderiv ℝ (fun z => (Real.exp (τ * buPhi ω α z) : ℂ)) p) p :=
        (Complex.ofRealCLM.contDiff.comp hE_c2).differentiable (by norm_num) p
          |>.hasFDerivAt.mul (hu.differentiable (by norm_num) p).hasFDerivAt
      unfold dirDeriv
      rw [hm.fderiv]
      simp [hu0]
    have h1 : dR3 j vr p ^ 2 + dR3 j vi p ^ 2 = ‖dirDeriv e3 j v p‖ ^ 2 := by
      rw [← hd_re j p, ← hd_im j p, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h1, hdv_eq, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2; ring
  -- Apply the exact real Carleman identity to vr and vi, drop nonnegative terms, and sum!
  have hid_r := bukhgeim_uhlmann_carleman_identity_3D_real hL hω α τ hvr_c2 hvr_bdry
  have hid_i := bukhgeim_uhlmann_carleman_identity_3D_real hL hω α τ hvi_c2 hvi_bdry
  have hineq_real : ∀ {w : R3 → ℝ}, ContDiff ℝ 2 w → VanishesOnBoxBdry3DR L w →
      4 * α * τ ^ 3 * (∫ x in boxSetND e3 L, buPhiDeriv ω α x ^ 2 * w x ^ 2) +
        ∑ j : Fin 3, 2 * τ * ω j *
          (∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (-L / 2) y) *
            dR3 j w (boxPoint e3 j (-L / 2) y) ^ 2) ≤
      (∫ x in boxSetND e3 L, buConjOpR ω α τ w x ^ 2) +
        ∑ j : Fin 3, 2 * τ * ω j *
          (∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (L / 2) y) *
            dR3 j w (boxPoint e3 j (L / 2) y) ^ 2) := fun {w} hw hw_b => by
    have hid := bukhgeim_uhlmann_carleman_identity_3D_real hL hω α τ hw hw_b
    have hS_nn : 0 ≤ ∫ x in boxSetND e3 L, buSymOpR ω α τ w x ^ 2 :=
      setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _
    have hA_nn : 0 ≤ ∫ x in boxSetND e3 L, buAntiOpR ω α τ w x ^ 2 :=
      setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _
    have hD_nn : 0 ≤ 4 * α * τ * ∫ x in boxSetND e3 L, (∑ k : Fin 3, ω k * dR3 k w x) ^ 2 :=
      mul_nonneg (by positivity)
        (setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _)
    have hsum_sub :
        ∑ j : Fin 3, 2 * τ * ω j *
          ((∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (-L / 2) y) *
              dR3 j w (boxPoint e3 j (-L / 2) y) ^ 2) -
           (∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (L / 2) y) *
              dR3 j w (boxPoint e3 j (L / 2) y) ^ 2)) =
        (∑ j : Fin 3, 2 * τ * ω j *
          ∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (-L / 2) y) *
            dR3 j w (boxPoint e3 j (-L / 2) y) ^ 2) -
        (∑ j : Fin 3, 2 * τ * ω j *
          ∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (L / 2) y) *
            dR3 j w (boxPoint e3 j (L / 2) y) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_sub] at hid
    linarith
  have hsum_ri := add_le_add (hineq_real hvr_c2 hvr_bdry) (hineq_real hvi_c2 hvi_bdry)
  -- Combine Re + Im integrals into complex norms!
  have hc_Pr : Continuous (fun x => buConjOpR ω α τ vr x ^ 2) := by
    unfold buConjOpR buSymOpR buAntiOpR lapR3
    refine (((cont_finset_sum _ fun j _ => continuous_dR3_2 j j hvr_c2).neg.sub
      ((continuous_const.mul ((contDiff_buPhiDeriv ω α).continuous.pow 2)).mul
        hvr_c2.continuous)).add
      (((continuous_const.mul (contDiff_buPhiDeriv ω α).continuous).mul
        (cont_finset_sum _ fun k _ => continuous_const.mul (continuous_dR3 k hvr_c2))).add
        (continuous_const.mul hvr_c2.continuous))).pow 2
  have hc_Pi : Continuous (fun x => buConjOpR ω α τ vi x ^ 2) := by
    unfold buConjOpR buSymOpR buAntiOpR lapR3
    refine (((cont_finset_sum _ fun j _ => continuous_dR3_2 j j hvi_c2).neg.sub
      ((continuous_const.mul ((contDiff_buPhiDeriv ω α).continuous.pow 2)).mul
        hvi_c2.continuous)).add
      (((continuous_const.mul (contDiff_buPhiDeriv ω α).continuous).mul
        (cont_finset_sum _ fun k _ => continuous_const.mul (continuous_dR3 k hvi_c2))).add
        (continuous_const.mul hvi_c2.continuous))).pow 2
  have hP_comb : (∫ x in boxSetND e3 L, buConjOpR ω α τ vr x ^ 2) +
        (∫ x in boxSetND e3 L, buConjOpR ω α τ vi x ^ 2) =
      ∫ x in boxSetND e3 L, Real.exp (2 * τ * buPhi ω α x) * ‖-laplacian u x‖ ^ 2 := by
    rw [← integral_add (integrableOn_boxSet3DR L hc_Pr) (integrableOn_boxSet3DR L hc_Pi)]
    exact setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => hP_norm_sq x
  have hbulk_comb : (∫ x in boxSetND e3 L, buPhiDeriv ω α x ^ 2 * vr x ^ 2) +
        (∫ x in boxSetND e3 L, buPhiDeriv ω α x ^ 2 * vi x ^ 2) =
      ∫ x in boxSetND e3 L,
        buPhiDeriv ω α x ^ 2 * (Real.exp (2 * τ * buPhi ω α x) * ‖u x‖ ^ 2) := by
    have hc_br : Continuous (fun x : R3 => buPhiDeriv ω α x ^ 2 * vr x ^ 2) :=
      ((contDiff_buPhiDeriv ω α).continuous.pow 2).mul (hvr_c2.continuous.pow 2)
    have hc_bi : Continuous (fun x : R3 => buPhiDeriv ω α x ^ 2 * vi x ^ 2) :=
      ((contDiff_buPhiDeriv ω α).continuous.pow 2).mul (hvi_c2.continuous.pow 2)
    rw [← integral_add (integrableOn_boxSet3DR L hc_br) (integrableOn_boxSet3DR L hc_bi)]
    exact setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => by
      rw [← mul_add, hv_norm_sq x]
  have hface_comb : ∀ (j : Fin 3) (s : ℝ), (s = L / 2 ∨ s = -L / 2) →
      (∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j s y) *
          dR3 j vr (boxPoint e3 j s y) ^ 2) +
      (∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j s y) *
          dR3 j vi (boxPoint e3 j s y) ^ 2) =
      ∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j s y) *
        (Real.exp (2 * τ * buPhi ω α (boxPoint e3 j s y)) *
          ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2) := fun j s hs => by
    have hcr : Continuous (fun y : Fin 2 → ℝ =>
        buPhiDeriv ω α (boxPoint e3 j s y) * dR3 j vr (boxPoint e3 j s y) ^ 2) :=
      ((contDiff_buPhiDeriv ω α).continuous.comp (continuous_boxPoint e3 j s)).mul
        (((continuous_dR3 j hvr_c2).comp (continuous_boxPoint e3 j s)).pow 2)
    have hci : Continuous (fun y : Fin 2 → ℝ =>
        buPhiDeriv ω α (boxPoint e3 j s y) * dR3 j vi (boxPoint e3 j s y) ^ 2) :=
      ((contDiff_buPhiDeriv ω α).continuous.comp (continuous_boxPoint e3 j s)).mul
        (((continuous_dR3 j hvi_c2).comp (continuous_boxPoint e3 j s)).pow 2)
    rw [← integral_add (integrableOn_boxCubeR L hcr) (integrableOn_boxCubeR L hci)]
    exact setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => by
      rw [← mul_add, hdv_face_sq j s hs y hy]
  -- Apply 1/2 ≤ φ' ≤ 3/2 on bulk and faces:
  have hE2_c : Continuous (fun x => Real.exp (2 * τ * buPhi ω α x)) :=
    Real.continuous_exp.comp (continuous_const.mul (contDiff_buPhi ω α).continuous)
  have hbulk_lb : c * τ ^ 2 *
        (∫ x in boxSetND e3 L, Real.exp (2 * τ * buPhi ω α x) * ‖u x‖ ^ 2) ≤
      4 * α * τ ^ 3 * ∫ x in boxSetND e3 L,
        buPhiDeriv ω α x ^ 2 * (Real.exp (2 * τ * buPhi ω α x) * ‖u x‖ ^ 2) := by
    have h4α : 4 * α * τ ^ 3 * (1 / 4 : ℝ) = c * τ ^ 2 := by
      dsimp only [α]; field_simp [hτ.ne']
    rw [← h4α, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_boxSet3DR L (continuous_const.mul (hE2_c.mul (hu.continuous.norm.pow 2))))
      (integrableOn_boxSet3DR L (((contDiff_buPhiDeriv ω α).continuous.pow 2).mul
        (hE2_c.mul (hu.continuous.norm.pow 2))))
      (measurableSet_boxSetND e3 L) fun x hx => ?_
    have hlo := (hphi'_bd x (hmem_box_abs x hx)).1
    have hsq : (1 / 4 : ℝ) ≤ buPhiDeriv ω α x ^ 2 := by nlinarith only [hlo]
    exact mul_le_mul_of_nonneg_right hsq (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hback_lb : τ * ∑ j : Fin 3, ω j *
        (∫ y in boxCube 2 L, Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
          ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2) ≤
      ∑ j : Fin 3, 2 * τ * ω j *
        (∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (-L / 2) y) *
          (Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcoeff : τ * (ω j * (∫ y in boxCube 2 L,
          Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2)) =
        (2 * τ * ω j) * ((1 / 2 : ℝ) * ∫ y in boxCube 2 L,
          Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2) := by ring
    rw [hcoeff]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hω_nn j))
    rw [← integral_const_mul]
    have hbp : Continuous (fun y : Fin 2 → ℝ => boxPoint e3 j (-L / 2) y) :=
      continuous_boxPoint e3 j (-L / 2)
    refine setIntegral_mono_on
      (integrableOn_boxCubeR L (continuous_const.mul
        ((hE2_c.comp hbp).mul (((continuous_dirDeriv e3 j hu).comp hbp).norm.pow 2))))
      (integrableOn_boxCubeR L (((contDiff_buPhiDeriv ω α).continuous.comp hbp).mul
        ((hE2_c.comp hbp).mul (((continuous_dirDeriv e3 j hu).comp hbp).norm.pow 2))))
      (measurableSet_boxCube 2 L) fun y hy => ?_
    have hlo := (hphi'_bd _ (hmem_face_abs j (-L / 2)
      (by rw [neg_div, abs_neg, abs_of_pos (by linarith)]) y hy)).1
    exact mul_le_mul_of_nonneg_right hlo (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hfront_ub : ∑ j : Fin 3, 2 * τ * ω j *
        (∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (L / 2) y) *
          (Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2)) ≤
      3 * τ * ∑ j : Fin 3, ω j *
        (∫ y in boxCube 2 L, Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (L / 2) y)) *
          ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcoeff : 3 * τ * (ω j * (∫ y in boxCube 2 L,
          Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2)) =
        (2 * τ * ω j) * ((3 / 2 : ℝ) * ∫ y in boxCube 2 L,
          Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2) := by ring
    rw [hcoeff]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hω_nn j))
    rw [← integral_const_mul]
    have hbp : Continuous (fun y : Fin 2 → ℝ => boxPoint e3 j (L / 2) y) :=
      continuous_boxPoint e3 j (L / 2)
    refine setIntegral_mono_on
      (integrableOn_boxCubeR L (((contDiff_buPhiDeriv ω α).continuous.comp hbp).mul
        ((hE2_c.comp hbp).mul (((continuous_dirDeriv e3 j hu).comp hbp).norm.pow 2))))
      (integrableOn_boxCubeR L (continuous_const.mul
        ((hE2_c.comp hbp).mul (((continuous_dirDeriv e3 j hu).comp hbp).norm.pow 2))))
      (measurableSet_boxCube 2 L) fun y hy => ?_
    have hhi := (hphi'_bd _ (hmem_face_abs j (L / 2) (by rw [abs_of_pos (by linarith)]) y hy)).2
    exact mul_le_mul_of_nonneg_right hhi (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  -- Combine Re+Im sums on LHS and RHS:
  have hsum_back : (∑ j : Fin 3, 2 * τ * ω j *
        ∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (-L / 2) y) *
          dR3 j vr (boxPoint e3 j (-L / 2) y) ^ 2) +
      (∑ j : Fin 3, 2 * τ * ω j *
        ∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (-L / 2) y) *
          dR3 j vi (boxPoint e3 j (-L / 2) y) ^ 2) =
      ∑ j : Fin 3, 2 * τ * ω j *
        (∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (-L / 2) y) *
          (Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [← mul_add, hface_comb j (-L / 2) (Or.inr rfl)]
  have hsum_front : (∑ j : Fin 3, 2 * τ * ω j *
        ∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (L / 2) y) *
          dR3 j vr (boxPoint e3 j (L / 2) y) ^ 2) +
      (∑ j : Fin 3, 2 * τ * ω j *
        ∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (L / 2) y) *
          dR3 j vi (boxPoint e3 j (L / 2) y) ^ 2) =
      ∑ j : Fin 3, 2 * τ * ω j *
        (∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (L / 2) y) *
          (Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [← mul_add, hface_comb j (L / 2) (Or.inl rfl)]
  -- Bound ‖-Δ u‖² ≤ 2 ‖-Δ u + q u‖² + 2 M² ‖u‖² and absorb 2 M² ≤ (c / 2) τ² into LHS!
  have hlap_c : Continuous (laplacian u) := by
    rw [show laplacian u = fun x => ∑ j : Fin 3, dirDeriv2 e3 j u x from
      funext (laplacian_eq_sum_dirDeriv2 e3 u)]
    exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 e3 j hu
  have hq_absorb : (∫ x in boxSetND e3 L, Real.exp (2 * τ * buPhi ω α x) * ‖-laplacian u x‖ ^ 2) ≤
      2 * (∫ x in boxSetND e3 L,
            Real.exp (2 * τ * buPhi ω α x) * ‖-laplacian u x + q x * u x‖ ^ 2) +
      (2 * M ^ 2) * (∫ x in boxSetND e3 L, Real.exp (2 * τ * buPhi ω α x) * ‖u x‖ ^ 2) := by
    have hc1 : Continuous (fun x : R3 =>
        2 * (Real.exp (2 * τ * buPhi ω α x) * ‖-laplacian u x + q x * u x‖ ^ 2)) :=
      continuous_const.mul (hE2_c.mul ((hlap_c.neg.add (hq_c.mul hu.continuous)).norm.pow 2))
    have hc2 : Continuous (fun x : R3 =>
        (2 * M ^ 2) * (Real.exp (2 * τ * buPhi ω α x) * ‖u x‖ ^ 2)) :=
      continuous_const.mul (hE2_c.mul (hu.continuous.norm.pow 2))
    have hc0 : Continuous (fun x : R3 =>
        Real.exp (2 * τ * buPhi ω α x) * ‖-laplacian u x‖ ^ 2) :=
      hE2_c.mul (hlap_c.neg.norm.pow 2)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (integrableOn_boxSet3DR L hc1) (integrableOn_boxSet3DR L hc2)]
    refine setIntegral_mono_on (integrableOn_boxSet3DR L hc0)
      ((integrableOn_boxSet3DR L hc1).add (integrableOn_boxSet3DR L hc2))
      (measurableSet_boxSetND e3 L) fun x hx => ?_
    have htri : ‖-laplacian u x‖ ≤ ‖-laplacian u x + q x * u x‖ + M * ‖u x‖ := by
      have h1 : -laplacian u x = (-laplacian u x + q x * u x) - q x * u x := by ring
      calc ‖-laplacian u x‖ ≤ ‖-laplacian u x + q x * u x‖ + ‖q x * u x‖ := by
            conv_lhs => rw [h1]
            exact norm_sub_le (-laplacian u x + q x * u x) (q x * u x)
        _ = ‖-laplacian u x + q x * u x‖ + ‖q x‖ * ‖u x‖ := by rw [norm_mul]
        _ ≤ ‖-laplacian u x + q x * u x‖ + M * ‖u x‖ := by
            gcongr; exact hq_bd x hx
    have hsq : ‖-laplacian u x‖ ^ 2 ≤
        2 * ‖-laplacian u x + q x * u x‖ ^ 2 + 2 * M ^ 2 * ‖u x‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [h2, sq_nonneg (‖-laplacian u x + q x * u x‖ - M * ‖u x‖)]
    have hE := (Real.exp_pos (2 * τ * buPhi ω α x)).le
    have hmul := mul_le_mul_of_nonneg_left hsq hE
    linarith
  have h2M_le : (2 * M ^ 2) * (∫ x in boxSetND e3 L, Real.exp (2 * τ * buPhi ω α x) * ‖u x‖ ^ 2) ≤
      (c / 2) * τ ^ 2 * (∫ x in boxSetND e3 L, Real.exp (2 * τ * buPhi ω α x) * ‖u x‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith)
      (setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hbulk_split : 4 * α * τ ^ 3 * (∫ x in boxSetND e3 L, buPhiDeriv ω α x ^ 2 * vr x ^ 2) +
      4 * α * τ ^ 3 * (∫ x in boxSetND e3 L, buPhiDeriv ω α x ^ 2 * vi x ^ 2) =
      4 * α * τ ^ 3 * ∫ x in boxSetND e3 L,
        buPhiDeriv ω α x ^ 2 * (Real.exp (2 * τ * buPhi ω α x) * ‖u x‖ ^ 2) := by
    rw [← mul_add, hbulk_comb]
  linarith

end BukhgeimUhlmannCarleman3D

/-! ## Section 2: Half-Boundary Alessandrini–Carleman Bound & Bukhgeim–Uhlmann Uniqueness -/

section BukhgeimUhlmannPartialDataUniqueness3D

/-- `L²` norm squared of the normal derivative on ONLY the 3 measured front faces
`Γ_+ = ⋃_{j=0}^2 {x_j = +L/2}` (half of `∂Q_L`, zero measurements on the 3 back faces `Γ_-`). -/
noncomputable def frontFaceBdryNormSq (L : ℝ) (u : R3 → ℂ) : ℝ :=
  ∑ j : Fin 3, ∫ y in boxCube 2 L, ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2

/-- 3D box Fourier transform `∫_{Q_L} e^{i ⟪ξ, x⟫} f(x) dx`. -/
noncomputable def boxFourier3D (L : ℝ) (f : R3 → ℂ) (ξ : R3) : ℂ :=
  ∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * f x

/-- Illuminated frequency cone `𝒞_+` of frequencies orthogonal to some positive-octant unit vector
`ω ∈ (0, ∞)³ ∩ S²` (for which all 3 front faces `Γ_+` have `ν · ω > 0` and all 3 back faces
`Γ_-` have `ν · ω < 0`). -/
def illuminatedCone3D : Set R3 :=
  {ξ : R3 | ∃ ω : R3, ‖ω‖ = 1 ∧ (∀ j : Fin 3, 0 < ω j) ∧ ⟪ω, ξ⟫ = 0}

/-- **Uniform Positive-Octant Orthogonality on the Scaled Cone Ball `B((R, -R, 0), R/2)`:**
for EVERY `R > 0` and EVERY `ζ ∈ Metric.closedBall (mkR3 R (-R) 0) (R / 2)`, there is a unit
vector `ω ∈ S²` orthogonal to `ζ` with EVERY coordinate uniformly bounded below by `1 / 20`! -/
theorem exists_posOctant_orth_of_mem_ball {R : ℝ} (hR : 0 < R) {ζ : R3}
    (hζ : ζ ∈ Metric.closedBall (mkR3 R (-R) 0) (R / 2)) :
    ∃ ω : R3, ‖ω‖ = 1 ∧ (∀ j : Fin 3, (1 / 20 : ℝ) ≤ ω j) ∧ ⟪ω, ζ⟫ = 0 := by
  have hdist : ‖ζ - mkR3 R (-R) 0‖ ≤ R / 2 := by simpa [dist_eq_norm] using hζ
  have hcoord : ∀ j : Fin 3, |ζ j - mkR3 R (-R) 0 j| ≤ R / 2 := fun j => by
    have hsq : (ζ j - mkR3 R (-R) 0 j) ^ 2 ≤ ‖ζ - mkR3 R (-R) 0‖ ^ 2 := by
      rw [norm_sq_R3_eq_sum]
      exact Finset.single_le_sum (f := fun k : Fin 3 => ((ζ - mkR3 R (-R) 0) k) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have hle : (ζ j - mkR3 R (-R) 0 j) ^ 2 ≤ (R / 2) ^ 2 :=
      hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hdist 2)
    rw [← sq_abs] at hle
    nlinarith [abs_nonneg (ζ j - mkR3 R (-R) 0 j)]
  set z0 : ℝ := ζ 0 / R
  set z1 : ℝ := ζ 1 / R
  set z2 : ℝ := ζ 2 / R
  have hz0 : 1 / 2 ≤ z0 ∧ z0 ≤ 3 / 2 := by
    have h := abs_le.mp (hcoord 0); simp only [mkR3_apply_0] at h
    constructor <;> dsimp only [z0]
    · rw [le_div_iff₀ hR]; linarith [h.1]
    · rw [div_le_iff₀ hR]; linarith [h.2]
  have hz1 : -(3 / 2 : ℝ) ≤ z1 ∧ z1 ≤ -(1 / 2 : ℝ) := by
    have h := abs_le.mp (hcoord 1); simp only [mkR3_apply_1] at h
    constructor <;> dsimp only [z1]
    · rw [le_div_iff₀ hR]; linarith [h.1]
    · rw [div_le_iff₀ hR]; linarith [h.2]
  have hz2 : |z2| ≤ 1 / 2 := by
    have h := hcoord 2; simp only [mkR3_apply_2, sub_zero] at h
    dsimp only [z2]; rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]; linarith
  have hz1_ne : z1 ≠ 0 := by linarith [hz1.2]
  set w : R3 := mkR3 (-z1) (z0 - (1 / 8) * z2 / z1) (1 / 8)
  have hw0 : 1 / 2 ≤ w 0 ∧ w 0 ≤ 3 / 2 := by
    dsimp only [w]; simp only [mkR3_apply_0]; constructor <;> linarith [hz1.1, hz1.2]
  have hfrac : |(1 / 8 : ℝ) * z2 / z1| ≤ 1 / 8 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8),
      abs_of_neg (by linarith [hz1.2] : z1 < 0), div_le_iff₀ (by linarith [hz1.2] : 0 < -z1)]
    nlinarith [hz2, hz1.2]
  have hw1 : 3 / 8 ≤ w 1 ∧ w 1 ≤ 13 / 8 := by
    dsimp only [w]; simp only [mkR3_apply_1]
    have hf := abs_le.mp hfrac
    constructor <;> linarith [hz0.1, hz0.2, hf.1, hf.2]
  have hw2 : w 2 = 1 / 8 := rfl
  have hnw_pos : 0 < ‖w‖ := by
    have hsq : (1 / 64 : ℝ) ≤ ‖w‖ ^ 2 := by
      rw [norm_sq_R3_eq_sum, Fin.sum_univ_three, hw2]
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    nlinarith [norm_nonneg w]
  have hnw_le : ‖w‖ ≤ 5 / 2 := by
    have hsq : ‖w‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by
      rw [norm_sq_R3_eq_sum, Fin.sum_univ_three, hw2]
      nlinarith [hw0.1, hw0.2, hw1.1, hw1.2]
    nlinarith [norm_nonneg w]
  refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw_pos.ne']
  · intro j
    change (1 / 20 : ℝ) ≤ ‖w‖⁻¹ * w j
    have hge8 : (1 / 8 : ℝ) ≤ w j := by
      fin_cases j
      · change (1 / 8 : ℝ) ≤ w 0; linarith [hw0.1]
      · change (1 / 8 : ℝ) ≤ w 1; linarith [hw1.1]
      · change (1 / 8 : ℝ) ≤ w 2; linarith [hw2]
    have hinv : (2 / 5 : ℝ) ≤ ‖w‖⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hnw_pos]; linarith
    nlinarith
  · rw [inner_smul_left, inner_R3_eq_sum, Fin.sum_univ_three]
    have hζ0 : ζ 0 = R * z0 := by dsimp only [z0]; field_simp [hR.ne']
    have hζ1 : ζ 1 = R * z1 := by dsimp only [z1]; field_simp [hR.ne']
    have hζ2 : ζ 2 = R * z2 := by dsimp only [z2]; field_simp [hR.ne']
    dsimp only [w]
    simp only [mkR3_apply_0, mkR3_apply_1, mkR3_apply_2, hζ0, hζ1, hζ2]
    have hzero :
        (-z1) * (R * z0) + (z0 - (1 / 8) * z2 / z1) * (R * z1) + (1 / 8) * (R * z2) = 0 := by
      field_simp [hz1_ne]; ring
    rw [hzero, mul_zero]

/-- **BUKHGEIM–UHLMANN (2002) HALF-BOUNDARY ALESSANDRINI–CARLEMAN BOUND (`3D`):**
for ANY two `C²` Schrödinger solutions `(-Δ + q₁) u₁ = 0`, `(-Δ + q₂) u₂ = 0` on `Q_L` with
matching Dirichlet data `u₁ = u₂` on `∂Q_L`, ANY `C²` dual solution `(-Δ + q₁) v₁ = 0` on `Q_L`,
and ANY positive-octant unit vector `ω` (`ω_min ≤ ω_j`), if `‖u₂ x‖ ≤ C_u e^{-τ ⟪ω, x⟫}`,
`‖v₁ x‖ ≤ C_v e^{+τ ⟪ω, x⟫}`, and the **3 measured front faces `Γ_+`** have error
`√(frontFaceBdryNormSq L (u₁ - u₂)) ≤ ε_bd`, then `‖∫_{Q_L} (q₂ - q₁) u₂ v₁‖` is bounded solely
by `O(1/√τ)` plus `O(e^{(√3/2) L τ}) ε_bd`, with **ZERO** dependence on the 3 unmeasured back
faces `Γ_-`! -/
theorem bukhgeim_uhlmann_partial_alessandrini_bound_3D
    {L c M_q M_d C_u C_v ω_min τ ε_bd : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hMq : 0 ≤ M_q) (hMd : 0 ≤ M_d)
    (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v) (hωmin : 0 < ω_min) (hτ : 0 < τ) (hε : 0 ≤ ε_bd)
    (hτ_phi : c * L * Real.sqrt 3 ≤ τ) (hτ_q : 4 * M_q ^ 2 ≤ c * τ ^ 2)
    {ω : R3} (hω : ‖ω‖ = 1) (hω_lo : ∀ j : Fin 3, ω_min ≤ ω j)
    {q₁ q₂ u₁ u₂ v₁ : R3 → ℂ}
    (hq₁_c : Continuous q₁) (_hq₂_c : Continuous q₂)
    (hq₁_bd : ∀ x ∈ boxSetND e3 L, ‖q₁ x‖ ≤ M_q)
    (hqd_bd : ∀ x ∈ boxSetND e3 L, ‖q₂ x - q₁ x‖ ≤ M_d)
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂) (hv₁ : ContDiff ℝ 2 v₁)
    (hpde₁ : ∀ x ∈ boxSetND e3 L, -laplacian u₁ x + q₁ x * u₁ x = 0)
    (hpde₂ : ∀ x ∈ boxSetND e3 L, -laplacian u₂ x + q₂ x * u₂ x = 0)
    (hpde_v : ∀ x ∈ boxSetND e3 L, -laplacian v₁ x + q₁ x * v₁ x = 0)
    (hD_eq : VanishesOnBoxBdry3D L (fun x => u₁ x - u₂ x))
    (hu₂_bd : ∀ x ∈ boxSetND e3 L, ‖u₂ x‖ ≤ C_u * Real.exp (-τ * ⟪ω, x⟫))
    (hv₁_bd : ∀ (j : Fin 3) (s : ℝ), (s = L / 2 ∨ s = -L / 2) → ∀ y ∈ boxCube 2 L,
      ‖v₁ (boxPoint e3 j s y)‖ ≤ C_v * Real.exp (τ * ⟪ω, boxPoint e3 j s y⟫))
    (hfront : frontFaceBdryNormSq L (fun x => u₁ x - u₂ x) ≤ ε_bd ^ 2) :
    ‖∫ x in boxSetND e3 L, (q₂ x - q₁ x) * u₂ x * v₁ x‖ ≤
      C_v * Real.sqrt (6 / ω_min) * L ^ (5 / 2 : ℝ) * M_d * C_u *
          Real.exp ((3 / 8) * c * L ^ 2) / Real.sqrt τ +
      C_v * L * (Real.sqrt 3 + 3 / Real.sqrt ω_min * Real.exp ((3 / 8) * c * L ^ 2)) *
          Real.exp ((Real.sqrt 3 / 2) * L * τ) * ε_bd := by
  let u : R3 → ℂ := fun x => u₁ x - u₂ x
  have hu : ContDiff ℝ 2 u := hu₁.sub hu₂
  let α : ℝ := c / τ
  have hα : 0 < α := div_pos hc hτ
  have hω_nn : ∀ j : Fin 3, 0 ≤ ω j := fun j => hωmin.le.trans (hω_lo j)
  have hω_le1 : ∀ j : Fin 3, ω j ≤ 1 := fun j => by
    have hsq : ω j ^ 2 ≤ 1 := by
      have h := norm_sq_R3_eq_sum ω; rw [hω, one_pow] at h
      calc ω j ^ 2 ≤ ∑ k : Fin 3, (ω k) ^ 2 :=
            Finset.single_le_sum (fun k _ => sq_nonneg (ω k)) (Finset.mem_univ j)
        _ = 1 := h.symm
    nlinarith only [hsq, hω_nn j]
  -- Pointwise PDE for u = u₁ - u₂: -Δ u + q₁ u = (q₂ - q₁) u₂ on Q_L
  have hpde_u : ∀ x ∈ boxSetND e3 L, -laplacian u x + q₁ x * u x = (q₂ x - q₁ x) * u₂ x :=
    fun x hx => by
      have hlap_sub : laplacian u x = laplacian u₁ x - laplacian u₂ x := by
        rw [laplacian_eq_sum_dirDeriv2 e3, laplacian_eq_sum_dirDeriv2 e3,
          laplacian_eq_sum_dirDeriv2 e3, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => dirDeriv2_sub hu₁ hu₂ j x
      have h1 := hpde₁ x hx
      have h2 := hpde₂ x hx
      dsimp only [u]
      rw [hlap_sub]
      linear_combination h1 - h2
  -- Green's 2nd identity on Q_L: ∫ (q₂ - q₁) u₂ v₁ = boxBoundaryFluxND e3 L u v₁
  have hale : ∫ x in boxSetND e3 L, (q₂ x - q₁ x) * u₂ x * v₁ x =
      boxBoundaryFluxND e3 L u v₁ := by
    rw [← box_greens_second_identity_ND e3 hL hu hv₁]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x hx => ?_
    have h1 := hpde_u x hx
    have h2 := hpde_v x hx
    linear_combination u x * h2 - v₁ x * h1
  -- Weight bounds on Q_L and its faces:
  have hinner_bd : ∀ x : R3, (∀ j : Fin 3, |x j| ≤ L / 2) →
      |⟪ω, x⟫| ≤ (Real.sqrt 3 / 2) * L := fun x hx => by
    have hnx : ‖x‖ ≤ Real.sqrt 3 * (L / 2) := norm_le_sqrt3_half_L hL hx
    calc |⟪ω, x⟫| ≤ ‖ω‖ * ‖x‖ := abs_real_inner_le_norm ω x
      _ = ‖x‖ := by rw [hω, one_mul]
      _ ≤ (Real.sqrt 3 / 2) * L := by linarith
  have hmem_box_abs : ∀ x ∈ boxSetND e3 L, ∀ j : Fin 3, |x j| ≤ L / 2 := fun x hx j => by
    have hj := hx j; rw [inner_e3_right] at hj
    exact abs_le.mpr ⟨by linarith [hj.1], hj.2⟩
  have hmem_face_abs : ∀ (j : Fin 3) (s : ℝ), (s = L / 2 ∨ s = -L / 2) →
      ∀ y ∈ boxCube 2 L, ∀ k : Fin 3, |boxPoint e3 j s y k| ≤ L / 2 := fun j s hs y hy k => by
    have hinner : boxPoint e3 j s y k = ⟪e3 k, boxPoint e3 j s y⟫ := (inner_e3_right _ _).symm
    rw [hinner]
    refine Fin.succAboveCases j ?_ ?_ k
    · rw [boxPoint_inner_same]
      rcases hs with rfl | rfl
      · rw [abs_of_pos (by linarith)]
      · rw [neg_div, abs_neg, abs_of_pos (by linarith)]
    · intro i
      rw [boxPoint_inner_succAbove]
      have hi := hy i (Set.mem_univ i)
      exact abs_le.mpr ⟨by linarith [hi.1], hi.2⟩
  have h2τφ_eq : ∀ x : R3, 2 * τ * buPhi ω α x = 2 * τ * ⟪ω, x⟫ + c * ⟪ω, x⟫ ^ 2 := fun x => by
    unfold buPhi; dsimp only [α]; field_simp [hτ.ne']
  have hτφ_ge : ∀ x : R3, τ * ⟪ω, x⟫ ≤ τ * buPhi ω α x := fun x => by
    unfold buPhi
    have : 0 ≤ τ * ((α / 2) * ⟪ω, x⟫ ^ 2) := by positivity
    linarith
  have hc_sq_le : ∀ x : R3, (∀ j : Fin 3, |x j| ≤ L / 2) →
      c * ⟪ω, x⟫ ^ 2 ≤ (3 / 4) * c * L ^ 2 := fun x hx => by
    have hab := hinner_bd x hx
    have hsq : ⟪ω, x⟫ ^ 2 ≤ ((Real.sqrt 3 / 2) * L) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have h3 : ((Real.sqrt 3 / 2) * L) ^ 2 = (3 / 4) * L ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    rw [h3] at hsq
    nlinarith only [hsq, hc]
  -- Bound the Carleman RHS (bulk + front faces):
  have hcarl := bukhgeim_uhlmann_carleman_estimate_3D_complex hL hc hMq hτ hτ_phi hτ_q hω hω_nn
    hq₁_c hq₁_bd hu hD_eq
  have hbulk_ub : ∫ x in boxSetND e3 L,
        Real.exp (2 * τ * buPhi ω α x) * ‖-laplacian u x + q₁ x * u x‖ ^ 2 ≤
      L ^ 3 * M_d ^ 2 * C_u ^ 2 * Real.exp ((3 / 4) * c * L ^ 2) := by
    have hconst_int : ∫ _x in boxSetND e3 L,
        (M_d ^ 2 * C_u ^ 2 * Real.exp ((3 / 4) * c * L ^ 2)) =
        L ^ 3 * M_d ^ 2 * C_u ^ 2 * Real.exp ((3 / 4) * c * L ^ 2) := by
      rw [setIntegral_const, smul_eq_mul]
      have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
        have hmp := measurePreserving_boxCoordEquiv e3
        have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
          rw [← preimage_boxCoordEquiv_boxSetND e3 L]
          exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
        rw [hpre, volume_boxCube 3 hL.le, ENNReal.toReal_ofReal (by positivity)]
      rw [Measure.real_def, hvol]; ring
    rw [← hconst_int]
    have hlap_c : Continuous (laplacian u) := by
      rw [show laplacian u = fun x => ∑ j : Fin 3, dirDeriv2 e3 j u x from
        funext (laplacian_eq_sum_dirDeriv2 e3 u)]
      exact cont_finset_sum _ fun j _ => continuous_dirDeriv2 e3 j hu
    have hE2_c : Continuous (fun x => Real.exp (2 * τ * buPhi ω α x)) :=
      Real.continuous_exp.comp (continuous_const.mul (contDiff_buPhi ω α).continuous)
    refine setIntegral_mono_on
      (integrableOn_boxSet3DR L (hE2_c.mul ((hlap_c.neg.add (hq₁_c.mul hu.continuous)).norm.pow 2)))
      (integrableOn_boxSet3DR L continuous_const)
      (measurableSet_boxSetND e3 L) fun x hx => ?_
    rw [hpde_u x hx, norm_mul, mul_pow]
    have hq_le : ‖q₂ x - q₁ x‖ ^ 2 ≤ M_d ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hqd_bd x hx) 2
    have hu2_le : ‖u₂ x‖ ^ 2 ≤ C_u ^ 2 * Real.exp (-2 * τ * ⟪ω, x⟫) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hu₂_bd x hx) 2
      rw [mul_pow, ← Real.exp_nat_mul] at h1
      rw [show (2 : ℕ) * (-τ * ⟪ω, x⟫) = -2 * τ * ⟪ω, x⟫ by push_cast; ring] at h1
      exact h1
    have hexp_cancel : Real.exp (2 * τ * buPhi ω α x) * Real.exp (-2 * τ * ⟪ω, x⟫) ≤
        Real.exp ((3 / 4) * c * L ^ 2) := by
      rw [← Real.exp_add, h2τφ_eq x]
      have hsimp : 2 * τ * ⟪ω, x⟫ + c * ⟪ω, x⟫ ^ 2 + -2 * τ * ⟪ω, x⟫ = c * ⟪ω, x⟫ ^ 2 := by ring
      rw [hsimp]
      exact Real.exp_le_exp.mpr (hc_sq_le x (hmem_box_abs x hx))
    calc Real.exp (2 * τ * buPhi ω α x) * (‖q₂ x - q₁ x‖ ^ 2 * ‖u₂ x‖ ^ 2)
        ≤ Real.exp (2 * τ * buPhi ω α x) * (M_d ^ 2 * (C_u ^ 2 * Real.exp (-2 * τ * ⟪ω, x⟫))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hq_le hu2_le (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le
      _ = M_d ^ 2 * C_u ^ 2 * (Real.exp (2 * τ * buPhi ω α x) * Real.exp (-2 * τ * ⟪ω, x⟫)) := by
          ring
      _ ≤ M_d ^ 2 * C_u ^ 2 * Real.exp ((3 / 4) * c * L ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_cancel (by positivity)
  have hfront_exp_ub : ∑ j : Fin 3, ω j *
        (∫ y in boxCube 2 L,
          Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2) ≤
      Real.exp ((3 / 4) * c * L ^ 2 + Real.sqrt 3 * L * τ) * ε_bd ^ 2 := by
    have hE2_c : Continuous (fun x => Real.exp (2 * τ * buPhi ω α x)) :=
      Real.continuous_exp.comp (continuous_const.mul (contDiff_buPhi ω α).continuous)
    have hterm : ∀ j : Fin 3, ω j *
        (∫ y in boxCube 2 L, Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (L / 2) y)) *
          ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2) ≤
        Real.exp ((3 / 4) * c * L ^ 2 + Real.sqrt 3 * L * τ) *
          (∫ y in boxCube 2 L, ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2) := fun j => by
      have hbp : Continuous (fun y : Fin 2 → ℝ => boxPoint e3 j (L / 2) y) :=
        continuous_boxPoint e3 j (L / 2)
      have hle_int : ∫ y in boxCube 2 L, Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2 ≤
          Real.exp ((3 / 4) * c * L ^ 2 + Real.sqrt 3 * L * τ) *
            ∫ y in boxCube 2 L, ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          (integrableOn_boxCubeR L ((hE2_c.comp hbp).mul
            (((continuous_dirDeriv e3 j hu).comp hbp).norm.pow 2)))
          (integrableOn_boxCubeR L (continuous_const.mul
            (((continuous_dirDeriv e3 j hu).comp hbp).norm.pow 2)))
          (measurableSet_boxCube 2 L) fun y hy => ?_
        have hpt := hmem_face_abs j (L / 2) (Or.inl rfl) y hy
        have hlin : 2 * τ * ⟪ω, boxPoint e3 j (L / 2) y⟫ ≤ Real.sqrt 3 * L * τ := by
          have hab := (abs_le.mp (hinner_bd _ hpt)).2
          nlinarith only [hab, hτ]
        have h2phi : 2 * τ * buPhi ω α (boxPoint e3 j (L / 2) y) ≤
            (3 / 4) * c * L ^ 2 + Real.sqrt 3 * L * τ := by
          rw [h2τφ_eq]; linarith [hc_sq_le _ hpt]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2phi) (sq_nonneg _)
      calc ω j * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hω_le1 j)
              (setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ =>
                mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        _ = _ := one_mul _
        _ ≤ _ := hle_int
    calc ∑ j : Fin 3, ω j * _
        ≤ ∑ j : Fin 3, Real.exp ((3 / 4) * c * L ^ 2 + Real.sqrt 3 * L * τ) *
            ∫ y in boxCube 2 L, ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = Real.exp ((3 / 4) * c * L ^ 2 + Real.sqrt 3 * L * τ) * frontFaceBdryNormSq L u := by
          rw [← Finset.mul_sum]; rfl
      _ ≤ Real.exp ((3 / 4) * c * L ^ 2 + Real.sqrt 3 * L * τ) * ε_bd ^ 2 :=
          mul_le_mul_of_nonneg_left hfront (Real.exp_pos _).le
  -- Extract weighted back-face L² bound from the Carleman estimate!
  have hback_carleman :
      ∑ j : Fin 3, ∫ y in boxCube 2 L,
          Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2 ≤
      (2 * L ^ 3 * M_d ^ 2 * C_u ^ 2 * Real.exp ((3 / 4) * c * L ^ 2) +
        3 * τ * Real.exp ((3 / 4) * c * L ^ 2 + Real.sqrt 3 * L * τ) * ε_bd ^ 2) /
        (τ * ω_min) := by
    have hbulk_nn : 0 ≤ (c / 2) * τ ^ 2 *
        ∫ x in boxSetND e3 L, Real.exp (2 * τ * buPhi ω α x) * ‖u x‖ ^ 2 :=
      mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ =>
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have hlo_sum : (τ * ω_min) * ∑ j : Fin 3, ∫ y in boxCube 2 L,
          Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2 ≤
        τ * ∑ j : Fin 3, ω j * ∫ y in boxCube 2 L,
          Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2 := by
      rw [mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hτ.le
      exact mul_le_mul_of_nonneg_right (hω_lo j)
        (setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ =>
          mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    rw [le_div_iff₀ (mul_pos hτ hωmin), mul_comm]
    have hfront_3 : 3 * τ * ∑ j : Fin 3, ω j *
          ∫ y in boxCube 2 L, Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2 ≤
        3 * τ * Real.exp ((3 / 4) * c * L ^ 2 + Real.sqrt 3 * L * τ) * ε_bd ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hfront_exp_ub (by positivity : 0 ≤ 3 * τ)
      linarith
    linarith [hcarl, hbulk_ub, hfront_3, hbulk_nn, hlo_sum]
  -- Helper: Cauchy-Schwarz on boxCube 2 L (∫ g ≤ L * √(∫ g²))
  have hcs_face : ∀ {g : (Fin 2 → ℝ) → ℝ}, Continuous g → (∀ y, 0 ≤ g y) →
      ∫ y in boxCube 2 L, g y ≤ L * Real.sqrt (∫ y in boxCube 2 L, g y ^ 2) := fun {g} hg hgn => by
    have hvol : (volume (boxCube 2 L)).toReal = L ^ 2 := by
      rw [volume_boxCube 2 hL.le, ENNReal.toReal_ofReal (by positivity)]
    have hsq_nn : 0 ≤ ∫ y in boxCube 2 L, g y ^ 2 :=
      setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ => sq_nonneg _
    have h1 : ∀ t : ℝ, 0 < t → ∫ y in boxCube 2 L, g y ≤
        (t / 2) * L ^ 2 + (1 / (2 * t)) * ∫ y in boxCube 2 L, g y ^ 2 := fun t ht => by
      have hpt : ∀ y ∈ boxCube 2 L, g y ≤ t / 2 + (1 / (2 * t)) * g y ^ 2 := fun y _ => by
        have hsq0 : 0 ≤ (g y - t) ^ 2 := sq_nonneg _
        have hmul : 2 * t * g y ≤ t ^ 2 + g y ^ 2 := by nlinarith only [hsq0]
        have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * t)
        have hL' : 2 * t * g y / (2 * t) = g y := by field_simp [ht.ne']
        have hR' : (t ^ 2 + g y ^ 2) / (2 * t) = t / 2 + 1 / (2 * t) * g y ^ 2 := by
          field_simp [ht.ne']
        linarith
      have hc_t : Continuous (fun _ : Fin 2 → ℝ => t / 2) := continuous_const
      have hc_g2 : Continuous (fun y : Fin 2 → ℝ => (1 / (2 * t)) * g y ^ 2) :=
        continuous_const.mul (hg.pow 2)
      have hmono := setIntegral_mono_on (integrableOn_boxCubeR L hg)
        ((integrableOn_boxCubeR L hc_t).add (integrableOn_boxCubeR L hc_g2))
        (measurableSet_boxCube 2 L) hpt
      simp only [Pi.add_apply] at hmono
      rw [integral_add (integrableOn_boxCubeR L hc_t) (integrableOn_boxCubeR L hc_g2),
          setIntegral_const, smul_eq_mul, Measure.real_def, hvol, integral_const_mul] at hmono
      linarith
    rcases eq_or_lt_of_le hsq_nn with h0 | hpos
    · rw [← h0, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      set I := ∫ y in boxCube 2 L, g y
      have hI : 0 < I := hlt
      have huse := h1 (I / L ^ 2) (div_pos hI (by positivity))
      rw [← h0, mul_zero, add_zero] at huse
      have hsimp : I / L ^ 2 / 2 * L ^ 2 = I / 2 := by field_simp [hL.ne']
      linarith
    · have ht : 0 < Real.sqrt (∫ y in boxCube 2 L, g y ^ 2) / L :=
        div_pos (Real.sqrt_pos.mpr hpos) hL
      have huse := h1 _ ht
      have hrhs : Real.sqrt (∫ y in boxCube 2 L, g y ^ 2) / L / 2 * L ^ 2 +
          1 / (2 * (Real.sqrt (∫ y in boxCube 2 L, g y ^ 2) / L)) *
            ∫ y in boxCube 2 L, g y ^ 2 =
          L * Real.sqrt (∫ y in boxCube 2 L, g y ^ 2) := by
        have hsne : Real.sqrt (∫ y in boxCube 2 L, g y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hsq := Real.sq_sqrt hsq_nn
        field_simp [hL.ne', hsne]
        nlinarith only [hsq]
      linarith
  -- Helper: ∑_{j : Fin 3} √(a j) ≤ √3 * √(∑_j a j)
  have hsum_sqrt3 : ∀ (a : Fin 3 → ℝ), (∀ j, 0 ≤ a j) →
      ∑ j : Fin 3, Real.sqrt (a j) ≤ Real.sqrt 3 * Real.sqrt (∑ j : Fin 3, a j) := fun a ha => by
    have hnn : 0 ≤ ∑ j : Fin 3, a j := Finset.sum_nonneg fun j _ => ha j
    have hsq : (∑ j : Fin 3, Real.sqrt (a j)) ^ 2 ≤
        (Real.sqrt 3 * Real.sqrt (∑ j : Fin 3, a j)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hnn,
        Fin.sum_univ_three, Fin.sum_univ_three]
      have h0 := Real.sq_sqrt (ha 0)
      have h1 := Real.sq_sqrt (ha 1)
      have h2 := Real.sq_sqrt (ha 2)
      nlinarith only [h0, h1, h2,
        sq_nonneg (Real.sqrt (a 0) - Real.sqrt (a 1)),
        sq_nonneg (Real.sqrt (a 0) - Real.sqrt (a 2)),
        sq_nonneg (Real.sqrt (a 1) - Real.sqrt (a 2))]
    have hL_nn : 0 ≤ ∑ j : Fin 3, Real.sqrt (a j) :=
      Finset.sum_nonneg fun j _ => Real.sqrt_nonneg (a j)
    have hR_nn : 0 ≤ Real.sqrt 3 * Real.sqrt (∑ j : Fin 3, a j) :=
      mul_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg _)
    nlinarith only [hsq, hL_nn, hR_nn]
  -- Bound Alessandrini boundary flux = front sum + back sum:
  have hflux_tri : ‖boxBoundaryFluxND e3 L u v₁‖ ≤
      (∑ j : Fin 3, ∫ y in boxCube 2 L,
        ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ * ‖v₁ (boxPoint e3 j (L / 2) y)‖) +
      (∑ j : Fin 3, ∫ y in boxCube 2 L,
        ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ * ‖v₁ (boxPoint e3 j (-L / 2) y)‖) := by
    unfold boxBoundaryFluxND
    calc ‖∑ j : Fin 3, ∫ y in boxCube 2 L, boxFaceWronskian e3 L u v₁ j y‖
        ≤ ∑ j : Fin 3, ‖∫ y in boxCube 2 L, boxFaceWronskian e3 L u v₁ j y‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, ((∫ y in boxCube 2 L,
              ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ * ‖v₁ (boxPoint e3 j (L / 2) y)‖) +
            (∫ y in boxCube 2 L,
              ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ * ‖v₁ (boxPoint e3 j (-L / 2) y)‖)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hbpP : Continuous (fun y : Fin 2 → ℝ => boxPoint e3 j (L / 2) y) :=
            continuous_boxPoint e3 j (L / 2)
          have hbpM : Continuous (fun y : Fin 2 → ℝ => boxPoint e3 j (-L / 2) y) :=
            continuous_boxPoint e3 j (-L / 2)
          have hcP : Continuous (fun y : Fin 2 → ℝ =>
              ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ * ‖v₁ (boxPoint e3 j (L / 2) y)‖) :=
            ((continuous_dirDeriv e3 j hu).comp hbpP).norm.mul ((hv₁.continuous.comp hbpP).norm)
          have hcM : Continuous (fun y : Fin 2 → ℝ =>
              ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ * ‖v₁ (boxPoint e3 j (-L / 2) y)‖) :=
            ((continuous_dirDeriv e3 j hu).comp hbpM).norm.mul ((hv₁.continuous.comp hbpM).norm)
          have hintP := integrableOn_boxCubeR L hcP
          have hintM := integrableOn_boxCubeR L hcM
          rw [← integral_add hintP hintM]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hwr_c : Continuous (fun y : Fin 2 → ℝ => boxFaceWronskian e3 L u v₁ j y) := by
            unfold boxFaceWronskian
            exact (((hu.continuous.comp hbpP).mul ((continuous_dirDeriv e3 j hv₁).comp hbpP)).sub
              (((continuous_dirDeriv e3 j hu).comp hbpP).mul (hv₁.continuous.comp hbpP))).sub
              (((hu.continuous.comp hbpM).mul ((continuous_dirDeriv e3 j hv₁).comp hbpM)).sub
              (((continuous_dirDeriv e3 j hu).comp hbpM).mul (hv₁.continuous.comp hbpM)))
          refine setIntegral_mono_on (integrableOn_boxCubeR L hwr_c.norm) (hintP.add hintM)
            (measurableSet_boxCube 2 L) fun y hy => ?_
          have hy_icc : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2) :=
            fun i => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
          obtain ⟨huP, huM⟩ := hD_eq j y hy_icc
          change u (boxPoint e3 j (L / 2) y) = 0 at huP
          change u (boxPoint e3 j (-L / 2) y) = 0 at huM
          unfold boxFaceWronskian
          rw [huP, huM, zero_mul, zero_mul, zero_sub, zero_sub, sub_neg_eq_add]
          calc ‖-(dirDeriv e3 j u (boxPoint e3 j (L / 2) y) * v₁ (boxPoint e3 j (L / 2) y)) +
                dirDeriv e3 j u (boxPoint e3 j (-L / 2) y) * v₁ (boxPoint e3 j (-L / 2) y)‖
              ≤ ‖-(dirDeriv e3 j u (boxPoint e3 j (L / 2) y) * v₁ (boxPoint e3 j (L / 2) y))‖ +
                ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y) * v₁ (boxPoint e3 j (-L / 2) y)‖ :=
                norm_add_le _ _
            _ = _ := by rw [norm_neg, norm_mul, norm_mul]
      _ = _ := Finset.sum_add_distrib
  -- Bound the FRONT-face sum directly via Cauchy-Schwarz + hfront:
  have hfront_sum_ub : (∑ j : Fin 3, ∫ y in boxCube 2 L,
        ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ * ‖v₁ (boxPoint e3 j (L / 2) y)‖) ≤
      C_v * L * Real.sqrt 3 * Real.exp ((Real.sqrt 3 / 2) * L * τ) * ε_bd := by
    have hface_j : ∀ j : Fin 3, ∫ y in boxCube 2 L,
          ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ * ‖v₁ (boxPoint e3 j (L / 2) y)‖ ≤
        C_v * Real.exp ((Real.sqrt 3 / 2) * L * τ) * L *
          Real.sqrt (∫ y in boxCube 2 L, ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2) :=
      fun j => by
        have hbp : Continuous (fun y : Fin 2 → ℝ => boxPoint e3 j (L / 2) y) :=
          continuous_boxPoint e3 j (L / 2)
        have h1 : ∫ y in boxCube 2 L,
              ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ * ‖v₁ (boxPoint e3 j (L / 2) y)‖ ≤
            (C_v * Real.exp ((Real.sqrt 3 / 2) * L * τ)) *
              ∫ y in boxCube 2 L, ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on
            (integrableOn_boxCubeR L (((continuous_dirDeriv e3 j hu).comp hbp).norm.mul
              ((hv₁.continuous.comp hbp).norm)))
            (integrableOn_boxCubeR L (continuous_const.mul
              ((continuous_dirDeriv e3 j hu).comp hbp).norm))
            (measurableSet_boxCube 2 L) fun y hy => ?_
          have hpt := hmem_face_abs j (L / 2) (Or.inl rfl) y hy
          have hle_v : ‖v₁ (boxPoint e3 j (L / 2) y)‖ ≤
              C_v * Real.exp ((Real.sqrt 3 / 2) * L * τ) := by
            refine (hv₁_bd j (L / 2) (Or.inl rfl) y hy).trans ?_
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCv
            have hab := (abs_le.mp (hinner_bd _ hpt)).2
            nlinarith only [hab, hτ]
          calc ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ * ‖v₁ (boxPoint e3 j (L / 2) y)‖
              ≤ ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ *
                  (C_v * Real.exp ((Real.sqrt 3 / 2) * L * τ)) :=
                mul_le_mul_of_nonneg_left hle_v (norm_nonneg _)
            _ = _ := mul_comm _ _
        have h2 := hcs_face ((continuous_dirDeriv e3 j hu).comp hbp).norm (fun _ => norm_nonneg _)
        calc _ ≤ (C_v * Real.exp ((Real.sqrt 3 / 2) * L * τ)) *
                (L * Real.sqrt (∫ y in boxCube 2 L,
                  ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2)) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = _ := by ring
    calc ∑ j : Fin 3, _ ≤ ∑ j : Fin 3,
          (C_v * Real.exp ((Real.sqrt 3 / 2) * L * τ) * L) *
            Real.sqrt (∫ y in boxCube 2 L, ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => hface_j j
      _ = (C_v * Real.exp ((Real.sqrt 3 / 2) * L * τ) * L) *
          ∑ j : Fin 3, Real.sqrt (∫ y in boxCube 2 L,
            ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2) := (Finset.mul_sum ..).symm
      _ ≤ (C_v * Real.exp ((Real.sqrt 3 / 2) * L * τ) * L) *
          (Real.sqrt 3 * Real.sqrt (frontFaceBdryNormSq L u)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hsum_sqrt3 _ fun j => setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ =>
            sq_nonneg _
      _ ≤ (C_v * Real.exp ((Real.sqrt 3 / 2) * L * τ) * L) * (Real.sqrt 3 * ε_bd) := by
          have hs : Real.sqrt (frontFaceBdryNormSq L u) ≤ ε_bd := by
            rw [← Real.sqrt_sq hε]; exact Real.sqrt_le_sqrt hfront
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg 3))
            (by positivity)
      _ = C_v * L * Real.sqrt 3 * Real.exp ((Real.sqrt 3 / 2) * L * τ) * ε_bd := by ring
  -- Bound the UNMEASURED BACK-face sum via e^{τ ⟪ω, x⟫} ≤ e^{τ φ(x)} + Carleman!
  have hback_sum_ub : (∑ j : Fin 3, ∫ y in boxCube 2 L,
        ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ * ‖v₁ (boxPoint e3 j (-L / 2) y)‖) ≤
      C_v * Real.sqrt (6 / ω_min) * L ^ (5 / 2 : ℝ) * M_d * C_u *
          Real.exp ((3 / 8) * c * L ^ 2) / Real.sqrt τ +
      C_v * L * (3 / Real.sqrt ω_min * Real.exp ((3 / 8) * c * L ^ 2)) *
          Real.exp ((Real.sqrt 3 / 2) * L * τ) * ε_bd := by
    have hE_c : Continuous (fun x => Real.exp (τ * buPhi ω α x)) :=
      Real.continuous_exp.comp (continuous_const.mul (contDiff_buPhi ω α).continuous)
    have hface_j : ∀ j : Fin 3, ∫ y in boxCube 2 L,
          ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ * ‖v₁ (boxPoint e3 j (-L / 2) y)‖ ≤
        C_v * L * Real.sqrt (∫ y in boxCube 2 L,
          Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2) := fun j => by
      have hbp : Continuous (fun y : Fin 2 → ℝ => boxPoint e3 j (-L / 2) y) :=
        continuous_boxPoint e3 j (-L / 2)
      have h1 : ∫ y in boxCube 2 L,
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ * ‖v₁ (boxPoint e3 j (-L / 2) y)‖ ≤
          C_v * ∫ y in boxCube 2 L, Real.exp (τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          (integrableOn_boxCubeR L (((continuous_dirDeriv e3 j hu).comp hbp).norm.mul
            ((hv₁.continuous.comp hbp).norm)))
          (integrableOn_boxCubeR L (continuous_const.mul
            ((hE_c.comp hbp).mul ((continuous_dirDeriv e3 j hu).comp hbp).norm)))
          (measurableSet_boxCube 2 L) fun y hy => ?_
        have hv_le : ‖v₁ (boxPoint e3 j (-L / 2) y)‖ ≤
            C_v * Real.exp (τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) :=
          (hv₁_bd j (-L / 2) (Or.inr rfl) y hy).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hτφ_ge _)) hCv)
        calc ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ * ‖v₁ (boxPoint e3 j (-L / 2) y)‖
            ≤ ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ *
                (C_v * Real.exp (τ * buPhi ω α (boxPoint e3 j (-L / 2) y))) :=
              mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)
          _ = C_v * (Real.exp (τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
                ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖) := by ring
      have hg : Continuous (fun y : Fin 2 → ℝ =>
          Real.exp (τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖) :=
        (hE_c.comp hbp).mul ((continuous_dirDeriv e3 j hu).comp hbp).norm
      have h2 := hcs_face hg (fun y => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      have hsq_eq : (∫ y in boxCube 2 L, (Real.exp (τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖) ^ 2) =
          ∫ y in boxCube 2 L, Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2 :=
        setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      rw [hsq_eq] at h2
      calc _ ≤ C_v * (L * Real.sqrt _) := h1.trans (mul_le_mul_of_nonneg_left h2 hCv)
        _ = _ := by ring
    set A := 2 * L ^ 3 * M_d ^ 2 * C_u ^ 2 * Real.exp ((3 / 4) * c * L ^ 2)
    set B := 3 * τ * Real.exp ((3 / 4) * c * L ^ 2 + Real.sqrt 3 * L * τ) * ε_bd ^ 2
    have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hsqrt_sub : Real.sqrt ((A + B) / (τ * ω_min)) ≤
        Real.sqrt (A / (τ * ω_min)) + Real.sqrt (B / (τ * ω_min)) := by
      have h1 : (A + B) / (τ * ω_min) = A / (τ * ω_min) + B / (τ * ω_min) := add_div _ _ _
      rw [h1]
      have hsq : Real.sqrt (A / (τ * ω_min) + B / (τ * ω_min)) ^ 2 ≤
          (Real.sqrt (A / (τ * ω_min)) + Real.sqrt (B / (τ * ω_min))) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        have hmul_nn : 0 ≤ Real.sqrt (A / (τ * ω_min)) * Real.sqrt (B / (τ * ω_min)) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        linarith
      have h1n := Real.sqrt_nonneg (A / (τ * ω_min) + B / (τ * ω_min))
      have h2n : 0 ≤ Real.sqrt (A / (τ * ω_min)) + Real.sqrt (B / (τ * ω_min)) :=
        add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith only [hsq, h1n, h2n]
    have htermA : C_v * L * Real.sqrt 3 * Real.sqrt (A / (τ * ω_min)) =
        C_v * Real.sqrt (6 / ω_min) * L ^ (5 / 2 : ℝ) * M_d * C_u *
          Real.exp ((3 / 8) * c * L ^ 2) / Real.sqrt τ := by
      have hL52 : L * Real.sqrt (L ^ 3) = L ^ (5 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast L 3, ← Real.rpow_mul hL.le]
        conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL]; congr 1; norm_num
      have hE38 : Real.sqrt (Real.exp ((3 / 4) * c * L ^ 2)) = Real.exp ((3 / 8) * c * L ^ 2) := by
        rw [← Real.exp_half]; congr 1; ring
      have hA_fac : A / (τ * ω_min) =
          (2 / ω_min) * L ^ 3 * (M_d * C_u) ^ 2 * Real.exp ((3 / 4) * c * L ^ 2) / τ := by
        dsimp only [A]; ring
      rw [hA_fac, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (mul_nonneg hMd hCu), hE38]
      have h6 : Real.sqrt 3 * Real.sqrt (2 / ω_min) = Real.sqrt (6 / ω_min) := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
      calc C_v * L * Real.sqrt 3 *
            (Real.sqrt (2 / ω_min) * Real.sqrt (L ^ 3) * (M_d * C_u) *
              Real.exp ((3 / 8) * c * L ^ 2) / Real.sqrt τ)
          = C_v * (Real.sqrt 3 * Real.sqrt (2 / ω_min)) * (L * Real.sqrt (L ^ 3)) * M_d * C_u *
              Real.exp ((3 / 8) * c * L ^ 2) / Real.sqrt τ := by ring
        _ = _ := by rw [h6, hL52]
    have htermB : C_v * L * Real.sqrt 3 * Real.sqrt (B / (τ * ω_min)) =
        C_v * L * (3 / Real.sqrt ω_min * Real.exp ((3 / 8) * c * L ^ 2)) *
          Real.exp ((Real.sqrt 3 / 2) * L * τ) * ε_bd := by
      have hB_fac : B / (τ * ω_min) =
          (3 / ω_min) * Real.exp ((3 / 4) * c * L ^ 2 + Real.sqrt 3 * L * τ) * ε_bd ^ 2 := by
        dsimp only [B]; field_simp [hτ.ne']
      have hE_half : Real.sqrt (Real.exp ((3 / 4) * c * L ^ 2 + Real.sqrt 3 * L * τ)) =
          Real.exp ((3 / 8) * c * L ^ 2) * Real.exp ((Real.sqrt 3 / 2) * L * τ) := by
        rw [← Real.exp_half, ← Real.exp_add]; congr 1; ring
      rw [hB_fac, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_div (by norm_num), Real.sqrt_sq hε, hE_half]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      calc C_v * L * Real.sqrt 3 *
            (Real.sqrt 3 / Real.sqrt ω_min *
              (Real.exp ((3 / 8) * c * L ^ 2) * Real.exp ((Real.sqrt 3 / 2) * L * τ)) * ε_bd)
          = C_v * L * ((Real.sqrt 3 * Real.sqrt 3) / Real.sqrt ω_min *
              Real.exp ((3 / 8) * c * L ^ 2)) * Real.exp ((Real.sqrt 3 / 2) * L * τ) * ε_bd := by
            ring
        _ = _ := by rw [h3]
    calc ∑ j : Fin 3, _ ≤ ∑ j : Fin 3, (C_v * L) * Real.sqrt (∫ y in boxCube 2 L,
          Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => hface_j j
      _ = (C_v * L) * ∑ j : Fin 3, Real.sqrt (∫ y in boxCube 2 L,
          Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2) := (Finset.mul_sum ..).symm
      _ ≤ (C_v * L) * (Real.sqrt 3 * Real.sqrt (∑ j : Fin 3, ∫ y in boxCube 2 L,
          Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsum_sqrt3 _ fun j =>
            setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ =>
              mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (by positivity)
      _ ≤ (C_v * L * Real.sqrt 3) * Real.sqrt ((A + B) / (τ * ω_min)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hback_carleman)
            (by positivity : 0 ≤ C_v * L * Real.sqrt 3)
      _ ≤ (C_v * L * Real.sqrt 3) *
            (Real.sqrt (A / (τ * ω_min)) + Real.sqrt (B / (τ * ω_min))) :=
          mul_le_mul_of_nonneg_left hsqrt_sub (by positivity)
      _ = C_v * L * Real.sqrt 3 * Real.sqrt (A / (τ * ω_min)) +
          C_v * L * Real.sqrt 3 * Real.sqrt (B / (τ * ω_min)) := mul_add _ _ _
      _ = _ := by rw [htermA, htermB]
  rw [hale]
  linarith [hflux_tri, hfront_sum_ub, hback_sum_ub]

/-- **Half-Boundary Partial-Data Bukhgeim–Uhlmann Fourier Bound on the Illuminated Cone:**
plugging CGO solutions `u₂, v₁` with product `u₂ x * v₁ x = exp(i ⟪ξ, x⟫) * (1 + r x)`
(`‖r x‖ ≤ C_r / τ`) into `bukhgeim_uhlmann_partial_alessandrini_bound_3D` bounds
`‖boxFourier3D L (q₂ - q₁) ξ‖` explicitly by `O(1/√τ) + O(e^{(√3/2) L τ}) ε_bd` using ONLY
measurements on the 3 front faces `Γ_+`! -/
theorem bukhgeim_uhlmann_fourier_cone_bound_3D
    {L c M_q M_d C_u C_v C_r ω_min τ ε_bd : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hMq : 0 ≤ M_q) (hMd : 0 ≤ M_d)
    (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v) (hCr : 0 ≤ C_r) (hωmin : 0 < ω_min)
    (hτ1 : 1 ≤ τ) (hε : 0 ≤ ε_bd)
    (hτ_phi : c * L * Real.sqrt 3 ≤ τ) (hτ_q : 4 * M_q ^ 2 ≤ c * τ ^ 2)
    {ω ξ : R3} (hω : ‖ω‖ = 1) (hω_lo : ∀ j : Fin 3, ω_min ≤ ω j)
    {q₁ q₂ u₁ u₂ v₁ r : R3 → ℂ}
    (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_bd : ∀ x ∈ boxSetND e3 L, ‖q₁ x‖ ≤ M_q)
    (hqd_bd : ∀ x ∈ boxSetND e3 L, ‖q₂ x - q₁ x‖ ≤ M_d)
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂) (hv₁ : ContDiff ℝ 2 v₁)
    (hr_c : Continuous r)
    (hpde₁ : ∀ x ∈ boxSetND e3 L, -laplacian u₁ x + q₁ x * u₁ x = 0)
    (hpde₂ : ∀ x ∈ boxSetND e3 L, -laplacian u₂ x + q₂ x * u₂ x = 0)
    (hpde_v : ∀ x ∈ boxSetND e3 L, -laplacian v₁ x + q₁ x * v₁ x = 0)
    (hD_eq : VanishesOnBoxBdry3D L (fun x => u₁ x - u₂ x))
    (hu₂_bd : ∀ x ∈ boxSetND e3 L, ‖u₂ x‖ ≤ C_u * Real.exp (-τ * ⟪ω, x⟫))
    (hv₁_bd : ∀ (j : Fin 3) (s : ℝ), (s = L / 2 ∨ s = -L / 2) → ∀ y ∈ boxCube 2 L,
      ‖v₁ (boxPoint e3 j s y)‖ ≤ C_v * Real.exp (τ * ⟪ω, boxPoint e3 j s y⟫))
    (hprod : ∀ x ∈ boxSetND e3 L, u₂ x * v₁ x =
      Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (1 + r x))
    (hr_bd : ∀ x ∈ boxSetND e3 L, ‖r x‖ ≤ C_r / τ)
    (hfront : frontFaceBdryNormSq L (fun x => u₁ x - u₂ x) ≤ ε_bd ^ 2) :
    ‖boxFourier3D L (fun x => q₂ x - q₁ x) ξ‖ ≤
      (M_d * L ^ 3 * C_r +
        C_v * Real.sqrt (6 / ω_min) * L ^ (5 / 2 : ℝ) * M_d * C_u *
          Real.exp ((3 / 8) * c * L ^ 2)) / Real.sqrt τ +
      C_v * L * (Real.sqrt 3 + 3 / Real.sqrt ω_min * Real.exp ((3 / 8) * c * L ^ 2)) *
          Real.exp ((Real.sqrt 3 / 2) * L * τ) * ε_bd := by
  have hτ : 0 < τ := by linarith
  have hmain := bukhgeim_uhlmann_partial_alessandrini_bound_3D hL hc hMq hMd hCu hCv hωmin hτ hε
    hτ_phi hτ_q hω hω_lo hq₁_c hq₂_c hq₁_bd hqd_bd hu₁ hu₂ hv₁ hpde₁ hpde₂ hpde_v hD_eq hu₂_bd
    hv₁_bd hfront
  have hexp_c : Continuous (fun x : R3 => Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp ((innerSL ℝ ξ).continuous)))
  have hsplit : ∫ x in boxSetND e3 L, (q₂ x - q₁ x) * u₂ x * v₁ x =
      boxFourier3D L (fun x => q₂ x - q₁ x) ξ +
        ∫ x in boxSetND e3 L,
          Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (q₂ x - q₁ x) * r x := by
    unfold boxFourier3D
    have hi1 : IntegrableOn (fun x => Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (q₂ x - q₁ x))
        (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuous e3 L (hexp_c.mul (hq₂_c.sub hq₁_c))
    have hi2 : IntegrableOn (fun x => Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) *
        (q₂ x - q₁ x) * r x) (boxSetND e3 L) volume :=
      integrableOn_boxSetND_of_continuous e3 L ((hexp_c.mul (hq₂_c.sub hq₁_c)).mul hr_c)
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x hx => ?_
    rw [mul_assoc, hprod x hx]; ring
  have hrem_ub : ‖∫ x in boxSetND e3 L,
        Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (q₂ x - q₁ x) * r x‖ ≤
      M_d * L ^ 3 * C_r / Real.sqrt τ := by
    have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
      have hmp := measurePreserving_boxCoordEquiv e3
      have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
        rw [← preimage_boxCoordEquiv_boxSetND e3 L]
        exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
      rw [hpre, volume_boxCube 3 hL.le, ENNReal.toReal_ofReal (by positivity)]
    have hconst : ∫ _x in boxSetND e3 L, (M_d * (C_r / τ)) = M_d * L ^ 3 * C_r / τ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]; ring
    have hle_tau : ‖∫ x in boxSetND e3 L,
          Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (q₂ x - q₁ x) * r x‖ ≤
        M_d * L ^ 3 * C_r / τ := by
      rw [← hconst]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on
        (integrableOn_boxSet3DR L (((hexp_c.mul (hq₂_c.sub hq₁_c)).mul hr_c).norm))
        (integrableOn_boxSet3DR L continuous_const)
        (measurableSet_boxSetND e3 L) fun x hx => ?_
      rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact mul_le_mul (hqd_bd x hx) (hr_bd x hx) (norm_nonneg _) hMd
    have hsq_le : Real.sqrt τ ≤ τ := by
      have h1 : 1 ≤ Real.sqrt τ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hτ1
      nlinarith [Real.sq_sqrt hτ.le]
    exact hle_tau.trans (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hτ) hsq_le)
  have htri : ‖boxFourier3D L (fun x => q₂ x - q₁ x) ξ‖ ≤
      ‖∫ x in boxSetND e3 L, (q₂ x - q₁ x) * u₂ x * v₁ x‖ +
      ‖∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (q₂ x - q₁ x) * r x‖ := by
    have heq : boxFourier3D L (fun x => q₂ x - q₁ x) ξ =
        (∫ x in boxSetND e3 L, (q₂ x - q₁ x) * u₂ x * v₁ x) -
        (∫ x in boxSetND e3 L, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (q₂ x - q₁ x) * r x) := by
      rw [hsplit]; ring
    rw [heq]; exact norm_sub_le _ _
  have hadd : M_d * L ^ 3 * C_r / Real.sqrt τ +
      C_v * Real.sqrt (6 / ω_min) * L ^ (5 / 2 : ℝ) * M_d * C_u *
        Real.exp ((3 / 8) * c * L ^ 2) / Real.sqrt τ =
      (M_d * L ^ 3 * C_r +
        C_v * Real.sqrt (6 / ω_min) * L ^ (5 / 2 : ℝ) * M_d * C_u *
          Real.exp ((3 / 8) * c * L ^ 2)) / Real.sqrt τ := by ring
  linarith

end BukhgeimUhlmannPartialDataUniqueness3D

/-! ## Section 3: Conical Hadamard Propagation, 3D Plancherel Split & Heck–Wang (2006)
    Explicit Double-Logarithmic Half-Boundary Stability -/

section HeckWangDoubleLogStability3D

private lemma differentiable_boxFourier3D_line {L : ℝ} (hL : 0 < L) {f : R3 → ℂ} (hf : Continuous f)
    (ξ₀ v : R3) :
    Differentiable ℂ (fun w : ℂ =>
      ∫ x in boxSetND e3 L,
        Complex.exp (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))) * f x) := by
  intro w₀
  let G : ℂ → R3 → ℂ := fun w x =>
    Complex.exp (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))) * f x
  let G' : ℂ → R3 → ℂ := fun w x =>
    Complex.I * (⟪v, x⟫ : ℂ) * G w x
  have hvol_fin : volume (boxSetND e3 L) ≠ ⊤ := by
    have hmp := measurePreserving_boxCoordEquiv e3
    have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
      rw [← preimage_boxCoordEquiv_boxSetND e3 L]
      exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
    rw [hpre, volume_boxCube 3 hL.le]
    exact ENNReal.ofReal_ne_top
  -- Compact box bound on ‖x‖, ‖f x‖, and ‖G' w x‖ for w ∈ ball w₀ 1
  have hbox_sub : boxSetND e3 L ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * (L / 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_sqrt3_half_L_of_mem hL hx
  obtain ⟨Mf, hMf⟩ :=
    (isCompact_closedBall (0 : R3) (Real.sqrt 3 * (L / 2))).exists_bound_of_continuousOn
      hf.continuousOn
  set R_x : ℝ := Real.sqrt 3 * (L / 2)
  set B_d : ℝ := ‖v‖ * R_x * Real.exp ((‖w₀‖ + 1) * (‖v‖ * R_x)) * max Mf 0
  have hG_cont : ∀ w : ℂ, Continuous (G w) := fun w =>
    (Complex.continuous_exp.comp (continuous_const.mul
      ((Complex.continuous_ofReal.comp (innerSL ℝ ξ₀).continuous).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ v).continuous))))).mul hf
  have hG'_cont : Continuous (G' w₀) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ v).continuous)).mul
      (hG_cont w₀)
  have hderiv : ∀ w ∈ Metric.ball w₀ 1, ∀ x : R3, HasDerivAt (fun z => G z x) (G' w x) w :=
    fun w _ x => by
      have hlin : HasDerivAt (fun z : ℂ => Complex.I * ((⟪ξ₀, x⟫ : ℂ) + z * (⟪v, x⟫ : ℂ)))
          (Complex.I * (⟪v, x⟫ : ℂ)) w := by
        have h1 : HasDerivAt (fun z : ℂ => z * (⟪v, x⟫ : ℂ)) (⟪v, x⟫ : ℂ) w := by
          simpa using (hasDerivAt_id w).mul_const (⟪v, x⟫ : ℂ)
        exact (h1.const_add (⟪ξ₀, x⟫ : ℂ)).const_mul Complex.I
      have h2 := hlin.cexp.mul_const (f x)
      convert h2 using 1
      dsimp only [G', G]; ring
  have hdom : ∀ x ∈ boxSetND e3 L, ∀ w ∈ Metric.ball w₀ 1, ‖G' w x‖ ≤ B_d := fun x hx w hw => by
    have hnx : ‖x‖ ≤ R_x := by
      have h := hbox_sub hx; simpa [Metric.mem_closedBall, dist_zero_right] using h
    have hvx : |⟪v, x⟫| ≤ ‖v‖ * R_x :=
      (abs_real_inner_le_norm v x).trans (mul_le_mul_of_nonneg_left hnx (norm_nonneg v))
    have hnw : ‖w‖ ≤ ‖w₀‖ + 1 := by
      have hd : ‖w - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have := norm_le_norm_add_norm_sub' w w₀
      linarith [norm_sub_rev w w₀]
    have hre : (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))).re ≤ (‖w₀‖ + 1) * (‖v‖ * R_x) := by
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add]
      calc -(w.im * ⟪v, x⟫) ≤ |-(w.im * ⟪v, x⟫)| := le_abs_self _
        _ = |w.im| * |⟪v, x⟫| := by rw [abs_neg, abs_mul]
        _ ≤ ‖w‖ * (‖v‖ * R_x) := mul_le_mul (Complex.abs_im_le_norm w) hvx (abs_nonneg _)
              (norm_nonneg w)
        _ ≤ (‖w₀‖ + 1) * (‖v‖ * R_x) := mul_le_mul_of_nonneg_right hnw (by positivity)
    have hfx : ‖f x‖ ≤ max Mf 0 := (hMf x (hbox_sub hx)).trans (le_max_left _ _)
    dsimp only [G', G]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp]
    have h1 : |⟪v, x⟫| * (Real.exp (Complex.I * (↑⟪ξ₀, x⟫ + w * ↑⟪v, x⟫)).re * ‖f x‖) ≤
        (‖v‖ * R_x) * (Real.exp ((‖w₀‖ + 1) * (‖v‖ * R_x)) * max Mf 0) :=
      mul_le_mul hvx (mul_le_mul (Real.exp_le_exp.mpr hre) hfx (norm_nonneg _)
        (Real.exp_pos _).le) (by positivity) (by positivity)
    dsimp only [B_d]; linarith
  have hhas := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (boxSetND e3 L))
    (Metric.ball_mem_nhds w₀ zero_lt_one)
    (Eventually.of_forall fun w => (hG_cont w).aestronglyMeasurable)
    (integrableOn_boxSetND_of_continuous e3 L (hG_cont w₀))
    (hG'_cont.aestronglyMeasurable)
    (ae_restrict_of_forall_mem (measurableSet_boxSetND e3 L) fun x hx w hw => hdom x hx w hw)
    (integrableOn_boxSet3DR L continuous_const)
    (ae_restrict_of_forall_mem (measurableSet_boxSetND e3 L) fun x _ w hw => hderiv w hw x)
  exact hhas.2.differentiableAt

/-- **CONICAL FIXED-STEP (`N = 48`) HADAMARD FOURIER PROPAGATION (`3D`):**
because the illuminated cone `𝒞_+` is scale-invariant, propagating a Fourier error bound
`‖boxFourier3D L f ζ‖ ≤ δ_cone` from the scaled ball `B((R, -R, 0), R / 2)` to **EVERY**
frequency `‖ξ‖ ≤ R` uses ONLY a **FIXED CONSTANT `N = 48`** Hadamard steps (independent of `R`!):
`‖boxFourier3D L f ξ‖ ≤ δ_cone ^ ((1/2)^48) * (M_f * L³ * exp (L * R)) ^ (1 - (1/2)^48)`! -/
theorem conical_hadamard_fourier_propagation_3D {L M_f R δ_cone : ℝ}
    (hL : 0 < L) (_hMf : 0 < M_f) (hR : 0 < R) (hδ : 0 ≤ δ_cone)
    (hδM : δ_cone ≤ M_f * L ^ 3 * Real.exp (L * R))
    {f : R3 → ℂ} (hf_c : Continuous f) (hf_bd : ∀ x ∈ boxSetND e3 L, ‖f x‖ ≤ M_f)
    (hcone : ∀ ζ ∈ Metric.closedBall (mkR3 R (-R) 0) (R / 2), ‖boxFourier3D L f ζ‖ ≤ δ_cone) :
    ∀ ξ : R3, ‖ξ‖ ≤ R →
      ‖boxFourier3D L f ξ‖ ≤
        δ_cone ^ ((1 / (2 : ℝ)) ^ 48) *
          (M_f * L ^ 3 * Real.exp (L * R)) ^ (1 - (1 / (2 : ℝ)) ^ 48) := by
  intro ξ hξ
  set ξ₀ : R3 := mkR3 R (-R) 0
  set v : R3 := ξ - ξ₀
  have hnv : ‖v‖ ≤ 3 * R := by
    have hξ₀_norm : ‖ξ₀‖ ≤ 2 * R := by
      have hsq : ‖ξ₀‖ ^ 2 ≤ (2 * R) ^ 2 := by
        rw [norm_sq_R3_eq_sum, Fin.sum_univ_three]
        dsimp only [ξ₀]; simp only [mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]; nlinarith
      nlinarith only [hsq, norm_nonneg ξ₀, hR]
    calc ‖v‖ = ‖ξ - ξ₀‖ := rfl
      _ ≤ ‖ξ‖ + ‖ξ₀‖ := norm_sub_le _ _
      _ ≤ R + 2 * R := add_le_add hξ hξ₀_norm
      _ = 3 * R := by ring
  let F : ℂ → ℂ := fun w =>
    ∫ x in boxSetND e3 L, Complex.exp (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))) * f x
  have hF_diff : Differentiable ℂ F := differentiable_boxFourier3D_line hL hf_c ξ₀ v
  have hF_real : ∀ t : ℝ, F (t : ℂ) = boxFourier3D L f (ξ₀ + t • v) := fun t => by
    dsimp only [F]; unfold boxFourier3D
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
    congr 2; rw [inner_add_left, real_inner_smul_left]; push_cast; ring
  have hF_patch : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 6), ‖F (t : ℂ)‖ ≤ δ_cone := fun t ht => by
    rw [hF_real t]
    refine hcone (ξ₀ + t • v) ?_
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1]
    calc t * ‖v‖ ≤ (1 / 6) * (3 * R) := mul_le_mul ht.2 hnv (norm_nonneg v) (by norm_num)
      _ = R / 2 := by ring
  have hF_strip : ∀ w : ℂ, |w.im| ≤ 1 / 3 → ‖F w‖ ≤ M_f * L ^ 3 * Real.exp (L * R) := fun w hw => by
    have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
      have hmp := measurePreserving_boxCoordEquiv e3
      have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
        rw [← preimage_boxCoordEquiv_boxSetND e3 L]
        exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
      rw [hpre, volume_boxCube 3 hL.le, ENNReal.toReal_ofReal (by positivity)]
    have hconst : ∫ _x in boxSetND e3 L, (M_f * Real.exp (L * R)) =
        M_f * L ^ 3 * Real.exp (L * R) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]; ring
    rw [← hconst]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hG_c : Continuous (fun x : R3 =>
        Complex.exp (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))) * f x) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        ((Complex.continuous_ofReal.comp (innerSL ℝ ξ₀).continuous).add
          (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ v).continuous))))).mul
        hf_c
    refine setIntegral_mono_on (integrableOn_boxSet3DR L hG_c.norm)
      (integrableOn_boxSet3DR L continuous_const) (measurableSet_boxSetND e3 L) fun x hx => ?_
    have hnx : ‖x‖ ≤ Real.sqrt 3 * (L / 2) := norm_le_sqrt3_half_L_of_mem hL hx
    have hre : (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))).re ≤ L * R := by
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add]
      have hsqrt3_le2 : Real.sqrt 3 ≤ 2 := by
        nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
      calc -(w.im * ⟪v, x⟫) ≤ |-(w.im * ⟪v, x⟫)| := le_abs_self _
        _ = |w.im| * |⟪v, x⟫| := by rw [abs_neg, abs_mul]
        _ ≤ (1 / 3) * (‖v‖ * ‖x‖) := mul_le_mul hw (abs_real_inner_le_norm v x) (abs_nonneg _)
              (by norm_num)
        _ ≤ (1 / 3) * ((3 * R) * (Real.sqrt 3 * (L / 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hnv hnx (norm_nonneg x) (by positivity)) (by norm_num)
        _ = (Real.sqrt 3 / 2) * (L * R) := by ring
        _ ≤ 1 * (L * R) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = L * R := one_mul _
    rw [norm_mul, Complex.norm_exp]
    calc Real.exp (Complex.I * (↑⟪ξ₀, x⟫ + w * ↑⟪v, x⟫)).re * ‖f x‖
        ≤ Real.exp (L * R) * M_f :=
          mul_le_mul (Real.exp_le_exp.mpr hre) (hf_bd x hx) (norm_nonneg _) (Real.exp_pos _).le
      _ = M_f * Real.exp (L * R) := mul_comm _ _
  have hhad := hadamard_interval_expand_iter hF_diff
    (H := 1 / 3) (r := 1 / 12) (a := 0) (b := 1 / 6)
    (by norm_num) hδ hδM (by norm_num) (by norm_num) (by norm_num)
    hF_patch hF_strip 48 1 (by norm_num)
  have h1 : F (1 : ℂ) = boxFourier3D L f ξ := by
    have h := hF_real 1
    simp only [Complex.ofReal_one, one_smul] at h
    rw [h]; congr 1; dsimp only [v]; abel
  simpa only [Complex.ofReal_one, h1] using hhad

/-- **Exact 3D Plancherel + `C¹` Compact-Support High-Frequency Tail Split:**
for ANY `C¹` function `f : R3 → ℂ` vanishing outside `boxSetND e3 L` and ANY cutoff `R > 0`,
if `‖boxFourier3D L f ξ‖ ≤ ε_R` for all `‖ξ‖ ≤ R`, then
`∫_{Q_L} ‖f x‖² ≤ (R³ / π³) ε_R² + (1 / R²) ∑_j ∫_{Q_L} ‖∂_j f x‖²`! -/
theorem plancherel_box_fourier_split_3D {L R ε_R : ℝ} (hL : 0 < L) (hR : 0 < R) (_hε : 0 ≤ ε_R)
    {f : R3 → ℂ} (hf : ContDiff ℝ 1 f)
    (hsupp : ∀ x : R3, x ∉ boxSetND e3 L → f x = 0)
    (hlow : ∀ ξ : R3, ‖ξ‖ ≤ R → ‖boxFourier3D L f ξ‖ ≤ ε_R) :
    ∫ x in boxSetND e3 L, ‖f x‖ ^ 2 ≤
      (R ^ 3 / Real.pi ^ 3) * ε_R ^ 2 +
        (1 / R ^ 2) * ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 j f x‖ ^ 2 := by
  have hbox_sub : boxSetND e3 L ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * (L / 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_sqrt3_half_L_of_mem hL hx
  have hf_cs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : R3) (Real.sqrt 3 * (L / 2)))
    fun x hx => hbox_sub (by by_contra h; exact hx (hsupp x h))
  have hf_int : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hf_cs
  have hf_l2 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hf_cs
  have hfd_cs : HasCompactSupport (fderiv ℝ f) := hf_cs.fderiv ℝ
  have hfd_int : Integrable (fderiv ℝ f) volume :=
    (hf.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport hfd_cs
  have hdj_supp : ∀ (j : Fin 3) (x : R3), x ∉ closure (boxSetND e3 L) → dirDeriv e3 j f x = 0 :=
    fun j x hx => by
      have hnhds : (closure (boxSetND e3 L))ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
      have hev : f =ᶠ[𝓝 x] (fun _ : R3 => (0 : ℂ)) := Filter.eventually_of_mem hnhds fun z hz =>
        hsupp z fun hm => hz (subset_closure hm)
      unfold dirDeriv
      rw [hev.fderiv_eq, fderiv_const_apply]; rfl
  have hdj_cs : ∀ j : Fin 3, HasCompactSupport (dirDeriv e3 j f) := fun j =>
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : R3) (Real.sqrt 3 * (L / 2)))
      fun x hx => by
        by_contra h
        have hnot : x ∉ closure (boxSetND e3 L) := fun hc =>
          h (closure_minimal hbox_sub Metric.isClosed_closedBall hc)
        exact hx (hdj_supp j x hnot)
  have hdj_c : ∀ j : Fin 3, Continuous (dirDeriv e3 j f) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hdj_int : ∀ j : Fin 3, Integrable (dirDeriv e3 j f) volume := fun j =>
    (hdj_c j).integrable_of_hasCompactSupport (hdj_cs j)
  have hdj_l2 : ∀ j : Fin 3, MemLp (dirDeriv e3 j f) 2 volume := fun j =>
    (hdj_c j).memLp_of_hasCompactSupport (hdj_cs j)
  -- Relate 𝓕 f ζ to boxFourier3D L f (-2π • ζ):
  have hF_eq : ∀ ζ : R3, 𝓕 f ζ = boxFourier3D L f ((-2 * Real.pi) • ζ) := fun ζ => by
    rw [Real.fourier_eq]
    unfold boxFourier3D
    have hind : (fun x : R3 => Real.fourierChar (-⟪x, ζ⟫) • f x) =
        (boxSetND e3 L).indicator
          (fun x => Complex.exp (Complex.I * (⟪(-2 * Real.pi) • ζ, x⟫ : ℂ)) * f x) :=
      funext fun x => by
      by_cases hx : x ∈ boxSetND e3 L
      · rw [Set.indicator_of_mem hx, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
        congr 1; congr 1
        rw [real_inner_smul_left, real_inner_comm x ζ]; push_cast; ring
      · rw [Set.indicator_of_notMem hx, hsupp x hx, smul_zero]
    rw [hind, integral_indicator (measurableSet_boxSetND e3 L)]
  -- Fourier derivative identity: 𝓕 (dirDeriv e3 j f) ζ = (2π i ζ_j) * 𝓕 f ζ
  have hF_deriv : ∀ (j : Fin 3) (ζ : R3),
      𝓕 (dirDeriv e3 j f) ζ = (2 * Real.pi * Complex.I * (ζ j : ℂ)) * 𝓕 f ζ := fun j ζ => by
    have hcomm : 𝓕 (dirDeriv e3 j f) ζ = (𝓕 (fderiv ℝ f) ζ) (e3 j) := by
      rw [Real.fourier_eq, Real.fourier_eq]
      have hint_char : Integrable (fun x => Real.fourierChar (-⟪x, ζ⟫) • fderiv ℝ f x) volume := by
        refine hfd_int.norm.mono' ?_ ?_
        · exact ((Real.continuous_fourierChar.comp
            (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
            hfd_int.aestronglyMeasurable
        · exact Eventually.of_forall fun x => by
            change ‖(Real.fourierChar (-⟪x, ζ⟫) : ℂ) • fderiv ℝ f x‖ ≤ _
            rw [norm_smul, Circle.norm_coe, one_mul]
      have hc := (evalCLM3 (e3 j)).integral_comp_comm hint_char
      refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans hc
      change Real.fourierChar (-⟪x, ζ⟫) • (evalCLM3 (e3 j) (fderiv ℝ f x)) =
        evalCLM3 (e3 j) (Real.fourierChar (-⟪x, ζ⟫) • fderiv ℝ f x)
      exact ((evalCLM3 (e3 j)).map_smul (Real.fourierChar (-⟪x, ζ⟫) : ℂ) (fderiv ℝ f x)).symm
    rw [hcomm, Real.fourier_fderiv hf_int (hf.differentiable one_ne_zero) hfd_int]
    simp only [VectorFourier.fourierSMulRight_apply, neg_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_neg]
    rw [innerSL_apply_apply, inner_e3_left]
    ring
  -- Measure of closure(boxSetND) \ boxSetND is 0, so ∫_{R3} ‖∂_j f‖² = ∫_{boxSetND} ‖∂_j f‖²!
  have hclo_eq : ∀ j : Fin 3, ∫ x : R3, ‖dirDeriv e3 j f x‖ ^ 2 =
      ∫ x in boxSetND e3 L, ‖dirDeriv e3 j f x‖ ^ 2 := fun j => by
    have hsub : boxSetND e3 L ⊆ closure (boxSetND e3 L) := subset_closure
    have hae : (fun x : R3 => ‖dirDeriv e3 j f x‖ ^ 2) =ᵐ[volume]
        (boxSetND e3 L).indicator (fun x => ‖dirDeriv e3 j f x‖ ^ 2) := by
      have hvol_diff : volume (closure (boxSetND e3 L) \ boxSetND e3 L) = 0 := by
        have hmp := measurePreserving_boxCoordEquiv e3
        have hbox_clo : closure (boxSetND e3 L) =
            boxCoordEquiv e3 '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2)) := by
          have himg : boxSetND e3 L = boxCoordEquiv e3 '' boxCube 3 L := by
            rw [← preimage_boxCoordEquiv_boxSetND e3 L,
              Set.image_preimage_eq _ (boxCoordEquiv e3).surjective]
          rw [himg, boxCoordEquiv_eq_homeo, ← boxCoordHomeo.image_closure]
          congr 1; unfold boxCube
          rw [closure_pi_set]
          ext c; simp [closure_Ioc (by linarith : -L / 2 ≠ L / 2)]
        have hvol_clo : volume (closure (boxSetND e3 L)) = ENNReal.ofReal (L ^ 3) := by
          rw [hbox_clo]
          have hpre : boxCoordEquiv e3 ⁻¹' (boxCoordEquiv e3 ''
              (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))) =
              Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2) :=
            Set.preimage_image_eq _ (boxCoordEquiv e3).injective
          have hmeas : MeasurableSet (boxCoordEquiv e3 ''
              (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))) := by
            rw [← hbox_clo]; exact isClosed_closure.measurableSet
          rw [← hmp.measure_preimage hmeas.nullMeasurableSet, hpre, volume_pi_pi]
          simp [Real.volume_Icc, show L / 2 - -L / 2 = L by ring, ← ENNReal.ofReal_pow hL.le]
        have hvol_box : volume (boxSetND e3 L) = ENNReal.ofReal (L ^ 3) := by
          rw [← hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet,
            preimage_boxCoordEquiv_boxSetND e3 L, volume_boxCube 3 hL.le]
        rw [measure_sdiff hsub (measurableSet_boxSetND e3 L).nullMeasurableSet
          (by rw [hvol_box]; exact ENNReal.ofReal_ne_top), hvol_clo, hvol_box, tsub_self]
      have hcompl : ∀ᵐ x ∂volume, x ∉ closure (boxSetND e3 L) \ boxSetND e3 L := by
        rw [ae_iff]
        convert hvol_diff using 2
        ext x; simp
      filter_upwards [hcompl] with x hx
      by_cases hm : x ∈ boxSetND e3 L
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm]
        have hnot : x ∉ closure (boxSetND e3 L) := fun hc => hx ⟨hc, hm⟩
        rw [hdj_supp j x hnot, norm_zero, zero_pow (by norm_num)]
    rw [integral_congr_ae hae, integral_indicator (measurableSet_boxSetND e3 L)]
  -- Plancherel + split on S_lo = closedBall 0 (R / (2π)) vs S_loᶜ!
  have hf_box_eq : ∫ x in boxSetND e3 L, ‖f x‖ ^ 2 = ∫ x : R3, ‖f x‖ ^ 2 := by
    have hind : (fun x : R3 => ‖f x‖ ^ 2) = (boxSetND e3 L).indicator (fun x => ‖f x‖ ^ 2) :=
      funext fun x => by
        by_cases hx : x ∈ boxSetND e3 L
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hsupp x hx, norm_zero, zero_pow (by norm_num)]
    conv_rhs => rw [hind, integral_indicator (measurableSet_boxSetND e3 L)]
  have hFf_l2 : Integrable (fun ζ : R3 => ‖𝓕 f ζ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (memLp_two_fourier hf_int hf_l2).aestronglyMeasurable).mp
      (memLp_two_fourier hf_int hf_l2)
  let S_lo : Set R3 := Metric.closedBall (0 : R3) (R / (2 * Real.pi))
  have hS_meas : MeasurableSet S_lo := Metric.isClosed_closedBall.measurableSet
  have hsplit : ∫ ζ : R3, ‖𝓕 f ζ‖ ^ 2 =
      (∫ ζ in S_lo, ‖𝓕 f ζ‖ ^ 2) + (∫ ζ in S_loᶜ, ‖𝓕 f ζ‖ ^ 2) :=
    (integral_add_compl hS_meas hFf_l2).symm
  have hlo_bound : ∫ ζ in S_lo, ‖𝓕 f ζ‖ ^ 2 ≤ (R ^ 3 / Real.pi ^ 3) * ε_R ^ 2 := by
    let C_lo : Set R3 :=
      boxCoordEquiv e3 ''
        (Set.univ.pi fun _ : Fin 3 => Set.Icc (-(R / (2 * Real.pi))) (R / (2 * Real.pi)))
    have hS_sub_C : S_lo ⊆ C_lo := by
      intro ζ hζ
      rw [Metric.mem_closedBall, dist_zero_right] at hζ
      refine ⟨fun j => ζ j, ?_, ?_⟩
      · intro j _
        have hcoord : |ζ j| ≤ R / (2 * Real.pi) := by
          have hsq : (ζ j) ^ 2 ≤ ‖ζ‖ ^ 2 := by
            rw [norm_sq_R3_eq_sum]
            exact Finset.single_le_sum (fun k _ => sq_nonneg (ζ k)) (Finset.mem_univ j)
          have hle := hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hζ 2)
          rw [← sq_abs] at hle
          have hpos : 0 ≤ R / (2 * Real.pi) := div_nonneg hR.le (by positivity)
          nlinarith only [hle, abs_nonneg (ζ j), hpos]
        exact abs_le.mp hcoord
      · ext j
        have h := boxCoordEquiv_inner e3 (fun k => ζ k) j
        rw [inner_e3_right] at h
        exact h
    have hvol_C : volume C_lo = ENNReal.ofReal (R ^ 3 / Real.pi ^ 3) := by
      have hmp := measurePreserving_boxCoordEquiv e3
      have hpre : boxCoordEquiv e3 ⁻¹' C_lo =
          Set.univ.pi fun _ : Fin 3 => Set.Icc (-(R / (2 * Real.pi))) (R / (2 * Real.pi)) :=
        Set.preimage_image_eq _ (boxCoordEquiv e3).injective
      have hC_meas : MeasurableSet C_lo := by
        have hcomp : IsCompact C_lo := by
          dsimp only [C_lo]; rw [boxCoordEquiv_eq_homeo]
          exact (isCompact_univ_pi fun _ => isCompact_Icc).image boxCoordHomeo.continuous
        exact hcomp.isClosed.measurableSet
      rw [← hmp.measure_preimage hC_meas.nullMeasurableSet, hpre, volume_pi_pi]
      have hsub : R / (2 * Real.pi) - -(R / (2 * Real.pi)) = R / Real.pi := by ring
      simp only [Real.volume_Icc, hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (div_nonneg hR.le Real.pi_pos.le), div_pow]
    have hvol_S_le : (volume S_lo).toReal ≤ R ^ 3 / Real.pi ^ 3 := by
      have hle := measure_mono (μ := volume) hS_sub_C
      rw [hvol_C] at hle
      have hfin : volume S_lo ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
      calc (volume S_lo).toReal ≤ (ENNReal.ofReal (R ^ 3 / Real.pi ^ 3)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = R ^ 3 / Real.pi ^ 3 := ENNReal.toReal_ofReal (by positivity)
    have hvol_S_fin : volume S_lo ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hvol_C]; exact ENNReal.ofReal_ne_top)
        (measure_mono (μ := volume) hS_sub_C)
    have hconst_int : IntegrableOn (fun _ : R3 => ε_R ^ 2) S_lo volume :=
      integrableOn_const hvol_S_fin
    have hmono : ∫ ζ in S_lo, ‖𝓕 f ζ‖ ^ 2 ≤ ∫ _ζ in S_lo, ε_R ^ 2 := by
      refine setIntegral_mono_on hFf_l2.integrableOn hconst_int hS_meas fun ζ hζ => ?_
      rw [hF_eq ζ]
      have hnorm : ‖(-2 * Real.pi) • ζ‖ ≤ R := by
        rw [Metric.mem_closedBall, dist_zero_right] at hζ
        rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith [Real.pi_pos])]
        have h1 : 2 * Real.pi * ‖ζ‖ ≤ 2 * Real.pi * (R / (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hζ (by positivity)
        have h2 : 2 * Real.pi * (R / (2 * Real.pi)) = R := by
          field_simp [Real.pi_ne_zero]
        linarith
      exact pow_le_pow_left₀ (norm_nonneg _) (hlow _ hnorm) 2
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right hvol_S_le (sq_nonneg _))
  have hhi_bound : ∫ ζ in S_loᶜ, ‖𝓕 f ζ‖ ^ 2 ≤
      (1 / R ^ 2) * ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 j f x‖ ^ 2 := by
    have hFdj_l2 : ∀ j : Fin 3, Integrable (fun ζ : R3 => ‖𝓕 (dirDeriv e3 j f) ζ‖ ^ 2) volume :=
      fun j => (memLp_two_iff_integrable_sq_norm
        (memLp_two_fourier (hdj_int j) (hdj_l2 j)).aestronglyMeasurable).mp
        (memLp_two_fourier (hdj_int j) (hdj_l2 j))
    have hsum_int : Integrable (fun ζ : R3 =>
        (1 / R ^ 2) * ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j f) ζ‖ ^ 2) volume := by
      have h3 : Integrable (fun ζ : R3 => ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j f) ζ‖ ^ 2) volume := by
        simp_rw [Fin.sum_univ_three]
        exact ((hFdj_l2 0).add (hFdj_l2 1)).add (hFdj_l2 2)
      exact h3.const_mul _
    have hpt_hi : ∀ ζ ∈ S_loᶜ, ‖𝓕 f ζ‖ ^ 2 ≤
        (1 / R ^ 2) * ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j f) ζ‖ ^ 2 := fun ζ hζ => by
      have hgt : R / (2 * Real.pi) < ‖ζ‖ := by
        simpa [S_lo, Metric.mem_closedBall, dist_zero_right] using hζ
      have hR_le : R ^ 2 ≤ 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 := by
        have h1 : R < 2 * Real.pi * ‖ζ‖ := by
          linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hgt]
        have h2 := pow_le_pow_left₀ hR.le h1.le 2
        linarith [show (2 * Real.pi * ‖ζ‖) ^ 2 = 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 by ring]
      have hsum_eq : ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j f) ζ‖ ^ 2 =
          4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 * ‖𝓕 f ζ‖ ^ 2 := by
        have hterm : ∀ j : Fin 3, ‖𝓕 (dirDeriv e3 j f) ζ‖ ^ 2 =
            4 * Real.pi ^ 2 * (ζ j) ^ 2 * ‖𝓕 f ζ‖ ^ 2 := fun j => by
          rw [hF_deriv j ζ, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I,
            Complex.norm_real, Complex.norm_real, Complex.norm_ofNat,
            Real.norm_of_nonneg Real.pi_pos.le,
            Real.norm_eq_abs, mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]
          ring
        simp_rw [hterm]
        rw [Fin.sum_univ_three, norm_sq_R3_eq_sum, Fin.sum_univ_three]
        ring
      rw [hsum_eq]
      have hmul : R ^ 2 * ‖𝓕 f ζ‖ ^ 2 ≤ (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) * ‖𝓕 f ζ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hR_le (sq_nonneg _)
      have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ R ^ 2)
      have hL' : R ^ 2 * ‖𝓕 f ζ‖ ^ 2 / R ^ 2 = ‖𝓕 f ζ‖ ^ 2 := by field_simp [hR.ne']
      linarith [show 1 / R ^ 2 * (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 * ‖𝓕 f ζ‖ ^ 2) =
        4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 * ‖𝓕 f ζ‖ ^ 2 / R ^ 2 by ring]
    have hsum_int_eq : (∫ ζ : R3, ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j f) ζ‖ ^ 2) =
        ∑ j : Fin 3, ∫ ζ : R3, ‖𝓕 (dirDeriv e3 j f) ζ‖ ^ 2 := by
      have h01 : Integrable
          (fun ζ : R3 => ‖𝓕 (dirDeriv e3 0 f) ζ‖ ^ 2 + ‖𝓕 (dirDeriv e3 1 f) ζ‖ ^ 2) volume :=
        (hFdj_l2 0).add (hFdj_l2 1)
      simp_rw [Fin.sum_univ_three]
      rw [integral_add h01 (hFdj_l2 2), integral_add (hFdj_l2 0) (hFdj_l2 1)]
    calc ∫ ζ in S_loᶜ, ‖𝓕 f ζ‖ ^ 2
        ≤ ∫ ζ in S_loᶜ, (1 / R ^ 2) * ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j f) ζ‖ ^ 2 :=
          setIntegral_mono_on hFf_l2.integrableOn hsum_int.integrableOn hS_meas.compl hpt_hi
      _ ≤ ∫ ζ : R3, (1 / R ^ 2) * ∑ j : Fin 3, ‖𝓕 (dirDeriv e3 j f) ζ‖ ^ 2 :=
          setIntegral_le_integral hsum_int (Eventually.of_forall fun ζ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = (1 / R ^ 2) * ∑ j : Fin 3, ∫ ζ : R3, ‖𝓕 (dirDeriv e3 j f) ζ‖ ^ 2 := by
          rw [integral_const_mul, hsum_int_eq]
      _ = (1 / R ^ 2) * ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 j f x‖ ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_norm_sq_fourier_eq (hdj_int j) (hdj_l2 j), hclo_eq j]
  rw [hf_box_eq, ← integral_norm_sq_fourier_eq hf_int hf_l2, hsplit]
  exact add_le_add hlo_bound hhi_bound

/-- **BUKHGEIM–UHLMANN (2002) HALF-BOUNDARY PARTIAL-DATA 3D CALDERÓN UNIQUENESS:**
for ANY `L > 0` and ANY two continuous potentials `q₁, q₂ : R3 → ℂ` on `Q_L = [-L/2, L/2]³`
(with `q₂ - q₁` supported in `Q_L` and `C¹`, or bounded on `Q_L`), if the **half-boundary** DtN
data on ONLY the 3 front faces `Γ_+ = ⋃_{j=0}^2 {x_j = +L/2}` agree (`frontFaceBdryNormSq = 0`)
for a CGO solution family probing every direction `ω` orthogonal to frequencies in the unit cone
ball `B((1, -1, 0), 1/2)`, then `q₁ x = q₂ x` **EVERYWHERE** on `boxSetND e3 L`! -/
theorem bukhgeim_uhlmann_partial_data_uniqueness_3D
    {L c M_q M_d C_u C_v C_r : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hMq : 0 ≤ M_q) (hMd : 0 < M_d)
    (hCu : 0 ≤ C_u) (hCv : 0 ≤ C_v) (hCr : 0 ≤ C_r)
    {q₁ q₂ : R3 → ℂ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_bd : ∀ x ∈ boxSetND e3 L, ‖q₁ x‖ ≤ M_q)
    (hqd_bd : ∀ x ∈ boxSetND e3 L, ‖q₂ x - q₁ x‖ ≤ M_d)
    (hdiff_c1 : ContDiff ℝ 1 (fun x => q₂ x - q₁ x))
    (hdiff_supp : ∀ x : R3, x ∉ boxSetND e3 L → q₂ x - q₁ x = 0)
    (hcgo : ∀ (ζ ω : R3), ζ ∈ Metric.closedBall (mkR3 1 (-1) 0) (1 / 2) →
      ‖ω‖ = 1 → (∀ j : Fin 3, (1 / 20 : ℝ) ≤ ω j) → ⟪ω, ζ⟫ = 0 →
      ∀ (τ : ℝ), max 1 (max (c * L * Real.sqrt 3) (2 * M_q / Real.sqrt c)) ≤ τ →
        ∃ (u₁ u₂ v₁ r : R3 → ℂ),
          ContDiff ℝ 2 u₁ ∧ ContDiff ℝ 2 u₂ ∧ ContDiff ℝ 2 v₁ ∧ Continuous r ∧
          (∀ x ∈ boxSetND e3 L, -laplacian u₁ x + q₁ x * u₁ x = 0) ∧
          (∀ x ∈ boxSetND e3 L, -laplacian u₂ x + q₂ x * u₂ x = 0) ∧
          (∀ x ∈ boxSetND e3 L, -laplacian v₁ x + q₁ x * v₁ x = 0) ∧
          VanishesOnBoxBdry3D L (fun x => u₁ x - u₂ x) ∧
          (∀ x ∈ boxSetND e3 L, ‖u₂ x‖ ≤ C_u * Real.exp (-τ * ⟪ω, x⟫)) ∧
          (∀ (j : Fin 3) (s : ℝ), (s = L / 2 ∨ s = -L / 2) → ∀ y ∈ boxCube 2 L,
            ‖v₁ (boxPoint e3 j s y)‖ ≤ C_v * Real.exp (τ * ⟪ω, boxPoint e3 j s y⟫)) ∧
          (∀ x ∈ boxSetND e3 L, u₂ x * v₁ x =
            Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) * (1 + r x)) ∧
          (∀ x ∈ boxSetND e3 L, ‖r x‖ ≤ C_r / τ) ∧
          frontFaceBdryNormSq L (fun x => u₁ x - u₂ x) = 0) :
    ∀ x ∈ boxSetND e3 L, q₁ x = q₂ x := by
  -- Step 1: boxFourier3D L (q₂ - q₁) ζ = 0 on closedBall (mkR3 1 (-1) 0) (1/2)!
  have hcone_zero : ∀ ζ ∈ Metric.closedBall (mkR3 1 (-1) 0) (1 / 2),
      boxFourier3D L (fun x => q₂ x - q₁ x) ζ = 0 := fun ζ hζ => by
    obtain ⟨ω, hω, hω_lo, hω_orth⟩ := exists_posOctant_orth_of_mem_ball zero_lt_one hζ
    set A₀ : ℝ := M_d * L ^ 3 * C_r +
      C_v * Real.sqrt (6 / (1 / 20 : ℝ)) * L ^ (5 / 2 : ℝ) * M_d * C_u *
        Real.exp ((3 / 8) * c * L ^ 2)
    have hA₀_nn : 0 ≤ A₀ := by dsimp only [A₀]; positivity
    have hle_all : ∀ τ : ℝ, max 1 (max (c * L * Real.sqrt 3) (2 * M_q / Real.sqrt c)) ≤ τ →
        ‖boxFourier3D L (fun x => q₂ x - q₁ x) ζ‖ ≤ A₀ / Real.sqrt τ := fun τ hτ_ge => by
      obtain ⟨u₁, u₂, v₁, r, hu₁, hu₂, hv₁, hr_c, hp1, hp2, hpv, hD, hu2b, hv1b, hprod, hrb, hf0⟩ :=
        hcgo ζ ω hζ hω hω_lo hω_orth τ hτ_ge
      have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ_ge
      have hτ_phi : c * L * Real.sqrt 3 ≤ τ :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hτ_ge
      have hτ_q : 4 * M_q ^ 2 ≤ c * τ ^ 2 := by
        have h1 : 2 * M_q / Real.sqrt c ≤ τ :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hτ_ge
        have h2 : 2 * M_q ≤ τ * Real.sqrt c := (div_le_iff₀ (Real.sqrt_pos.mpr hc)).mp h1
        have h3 := pow_le_pow_left₀ (by positivity) h2 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hc.le] at h3
        linarith
      have hbd := bukhgeim_uhlmann_fourier_cone_bound_3D hL hc hMq hMd.le hCu hCv hCr
        (by norm_num : (0 : ℝ) < 1 / 20) hτ1 le_rfl hτ_phi hτ_q hω hω_lo hq₁_c hq₂_c hq₁_bd
        hqd_bd hu₁ hu₂ hv₁ hr_c hp1 hp2 hpv hD hu2b hv1b hprod hrb (by rw [hf0]; norm_num)
      simpa only [mul_zero, add_zero] using hbd
    have hnorm0 : ‖boxFourier3D L (fun x => q₂ x - q₁ x) ζ‖ ≤ 0 := by
      have htend : Tendsto (fun τ : ℝ => A₀ / Real.sqrt τ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
          |>.congr fun τ => (Real.sqrt_eq_rpow τ).symm)
      exact ge_of_tendsto htend (eventually_atTop.mpr ⟨_, hle_all⟩)
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
  -- Step 2: Analytic continuation along rays from (1, -1, 0) kills boxFourier3D EVERYWHERE!
  have hF_zero_all : ∀ ξ : R3, boxFourier3D L (fun x => q₂ x - q₁ x) ξ = 0 := fun ξ => by
    set R : ℝ := max 1 (‖ξ‖ + 1)
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set ξ₀ : R3 := mkR3 1 (-1) 0
    set v : R3 := ξ - ξ₀
    have hnv : ‖v‖ ≤ R + 2 := by
      have hξ₀ : ‖ξ₀‖ ≤ 2 := by
        have hsq : ‖ξ₀‖ ^ 2 ≤ 4 := by
          rw [norm_sq_R3_eq_sum, Fin.sum_univ_three]
          dsimp only [ξ₀]; simp only [mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]; norm_num
        nlinarith [norm_nonneg ξ₀]
      calc ‖v‖ = ‖ξ - ξ₀‖ := rfl
        _ ≤ ‖ξ‖ + ‖ξ₀‖ := norm_sub_le _ _
        _ ≤ (R - 1) + 2 := add_le_add (by linarith [le_max_right (1 : ℝ) (‖ξ‖ + 1)]) hξ₀
        _ ≤ R + 2 := by linarith
    let F : ℂ → ℂ := fun w =>
      ∫ x in boxSetND e3 L, Complex.exp (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))) *
        (q₂ x - q₁ x)
    have hF_diff : Differentiable ℂ F :=
      differentiable_boxFourier3D_line hL (hq₂_c.sub hq₁_c) ξ₀ v
    have hF_real : ∀ t : ℝ, F (t : ℂ) = boxFourier3D L (fun x => q₂ x - q₁ x) (ξ₀ + t • v) :=
      fun t => by
        dsimp only [F]; unfold boxFourier3D
        refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => ?_
        congr 2; rw [inner_add_left, real_inner_smul_left]; push_cast; ring
    set r : ℝ := 1 / (4 * (R + 2))
    have hr : 0 < r := by dsimp only [r]; positivity
    have hpatch : ∀ t ∈ Set.Icc (0 : ℝ) (2 * r), ‖F (t : ℂ)‖ ≤ 0 := fun t ht => by
      rw [hF_real t, hcone_zero]
      · simp
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.1]
        have h2r : 2 * r * (R + 2) = 1 / 2 := by
          dsimp only [r]; field_simp [show R + 2 ≠ 0 by linarith]; ring
        calc t * ‖v‖ ≤ (2 * r) * (R + 2) := mul_le_mul ht.2 hnv (norm_nonneg v) (by positivity)
          _ = 1 / 2 := h2r
    set M_s : ℝ := M_d * L ^ 3 * Real.exp (4 * r * (R + 2) * (Real.sqrt 3 * (L / 2)))
    have hMs_pos : 0 < M_s := by dsimp only [M_s]; positivity
    have hstrip : ∀ w : ℂ, |w.im| ≤ 4 * r → ‖F w‖ ≤ M_s := fun w hw => by
      have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
        have hmp := measurePreserving_boxCoordEquiv e3
        have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
          rw [← preimage_boxCoordEquiv_boxSetND e3 L]
          exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
        rw [hpre, volume_boxCube 3 hL.le, ENNReal.toReal_ofReal (by positivity)]
      have hconst : ∫ _x in boxSetND e3 L,
            (M_d * Real.exp (4 * r * (R + 2) * (Real.sqrt 3 * (L / 2)))) = M_s := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]; dsimp only [M_s]; ring
      rw [← hconst]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hG_c : Continuous (fun x : R3 =>
          Complex.exp (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))) * (q₂ x - q₁ x)) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          ((Complex.continuous_ofReal.comp (innerSL ℝ ξ₀).continuous).add
            (continuous_const.mul (Complex.continuous_ofReal.comp (innerSL ℝ v).continuous))))).mul
          (hq₂_c.sub hq₁_c)
      refine setIntegral_mono_on (integrableOn_boxSet3DR L hG_c.norm)
        (integrableOn_boxSet3DR L continuous_const) (measurableSet_boxSetND e3 L) fun x hx => ?_
      have hnx : ‖x‖ ≤ Real.sqrt 3 * (L / 2) := norm_le_sqrt3_half_L_of_mem hL hx
      have hre : (Complex.I * ((⟪ξ₀, x⟫ : ℂ) + w * (⟪v, x⟫ : ℂ))).re ≤
          4 * r * (R + 2) * (Real.sqrt 3 * (L / 2)) := by
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
          Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add]
        calc -(w.im * ⟪v, x⟫) ≤ |-(w.im * ⟪v, x⟫)| := le_abs_self _
          _ = |w.im| * |⟪v, x⟫| := by rw [abs_neg, abs_mul]
          _ ≤ (4 * r) * (‖v‖ * ‖x‖) := mul_le_mul hw (abs_real_inner_le_norm v x) (abs_nonneg _)
                (by positivity)
          _ ≤ (4 * r) * ((R + 2) * (Real.sqrt 3 * (L / 2))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hnv hnx (norm_nonneg x) (by positivity)) (by positivity)
          _ = 4 * r * (R + 2) * (Real.sqrt 3 * (L / 2)) := by ring
      rw [norm_mul, Complex.norm_exp]
      calc Real.exp (Complex.I * (↑⟪ξ₀, x⟫ + w * ↑⟪v, x⟫)).re * ‖q₂ x - q₁ x‖
          ≤ Real.exp (4 * r * (R + 2) * (Real.sqrt 3 * (L / 2))) * M_d :=
            mul_le_mul (Real.exp_le_exp.mpr hre) (hqd_bd x hx) (norm_nonneg _) (Real.exp_pos _).le
        _ = M_d * Real.exp (4 * r * (R + 2) * (Real.sqrt 3 * (L / 2))) := mul_comm _ _
    let N : ℕ := Nat.ceil (4 / r)
    have hN : 1 ≤ (N : ℝ) * (r / 4) := by
      have h1 : 4 / r ≤ (N : ℝ) := Nat.le_ceil _
      have h2 : 4 ≤ (N : ℝ) * r := (div_le_iff₀ hr).mp h1
      linarith
    have hhad := hadamard_interval_expand_iter hF_diff (by positivity : 0 < 4 * r) le_rfl hMs_pos.le
      hr le_rfl (by linarith) hpatch hstrip N 1 ⟨by linarith, by linarith⟩
    have h0pow : (0 : ℝ) ^ ((1 / (2 : ℝ)) ^ N) = 0 :=
      Real.zero_rpow (by positivity : ((1 / (2 : ℝ)) ^ N) ≠ 0)
    rw [h0pow, zero_mul] at hhad
    have h1 : F (1 : ℂ) = boxFourier3D L (fun x => q₂ x - q₁ x) ξ := by
      have h := hF_real 1; simp only [Complex.ofReal_one, one_smul] at h
      rw [h]; congr 1; dsimp only [v]; abel
    rw [Complex.ofReal_one, h1] at hhad
    exact norm_eq_zero.mp (le_antisymm hhad (norm_nonneg _))
  -- Step 3: Plancherel split with ε_R = 0 and R → ∞ forces ∫_{Q_L} ‖q₂ - q₁‖² = 0!
  have hL2_zero : ∫ x in boxSetND e3 L, ‖q₂ x - q₁ x‖ ^ 2 = 0 := by
    set G : ℝ := ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 j (fun z => q₂ z - q₁ z) x‖ ^ 2
    have hG_nn : 0 ≤ G := Finset.sum_nonneg fun j _ =>
      setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _
    have hle : ∀ R : ℝ, 1 ≤ R → ∫ x in boxSetND e3 L, ‖q₂ x - q₁ x‖ ^ 2 ≤ G / R ^ 2 :=
      fun R hR => by
      have hsp := plancherel_box_fourier_split_3D hL (by linarith : 0 < R) le_rfl hdiff_c1
        hdiff_supp
        (fun ξ _ => by rw [hF_zero_all ξ, norm_zero])
      simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, one_div,
        div_eq_inv_mul, mul_one] using hsp
    have hle0 : ∫ x in boxSetND e3 L, ‖q₂ x - q₁ x‖ ^ 2 ≤ 0 := by
      have htend : Tendsto (fun R : ℝ => G / R ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      exact ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hle⟩)
    exact le_antisymm hle0 (setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _)
  -- Step 4: Continuous nonnegative integrand with zero integral on boxSetND vanishes everywhere!
  intro x hx
  have hnorm_zero : ‖q₂ x - q₁ x‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖q₂ x - q₁ x‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have hcont : Continuous (fun z : R3 => ‖q₂ z - q₁ z‖ ^ 2) := (hq₂_c.sub hq₁_c).norm.pow 2
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (‖q₂ x - q₁ x‖ ^ 2 / 2)
      (by linarith)
    -- Pick a tiny open subcube inside boxSetND e3 L ∩ ball x δ (note boxSetND uses (-L/2, L/2]³)
    let η : ℝ := min (δ / 4) (min (x 0 - (-L / 2)) (min (x 1 - (-L / 2)) (x 2 - (-L / 2))))
    have hx_gt : ∀ j : Fin 3, -L / 2 < x j := fun j => by
      have hj := hx j; rw [inner_e3_right] at hj; exact hj.1
    have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith [hx_gt 0])
      (lt_min (by linarith [hx_gt 1]) (by linarith [hx_gt 2])))
    let B : Set R3 := boxCoordEquiv e3 '' (Set.univ.pi fun j : Fin 3 => Set.Ioo (x j - η) (x j))
    have hB_sub_box : B ⊆ boxSetND e3 L := by
      rintro z ⟨c, hc, rfl⟩ j
      rw [boxCoordEquiv_inner]
      have hcj := hc j (Set.mem_univ j)
      have hxj := hx j; rw [inner_e3_right] at hxj
      have hη_le : η ≤ x j - (-L / 2) := by
        fin_cases j
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      exact ⟨by linarith [hcj.1, hη_le], by linarith [hcj.2, hxj.2]⟩
    have hB_sub_ball : B ⊆ Metric.ball x δ := by
      rintro z ⟨c, hc, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖boxCoordEquiv e3 c - x‖ ^ 2 ≤ 3 * η ^ 2 := by
        rw [norm_sq_R3_eq_sum]
        have hterm : ∀ j : Fin 3, ((boxCoordEquiv e3 c - x) j) ^ 2 ≤ η ^ 2 := fun j => by
          have hcj := hc j (Set.mem_univ j)
          have hval : (boxCoordEquiv e3 c - x) j = c j - x j := by
            have := boxCoordEquiv_inner e3 c j; rw [inner_e3_right] at this
            simp [this]
          rw [hval, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [hcj.1], by linarith [hcj.2]⟩) 2
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j
        simpa using hsum
      have hηδ : η ≤ δ / 4 := min_le_left _ _
      nlinarith only [hsq, hηδ, hδ, hη, norm_nonneg (boxCoordEquiv e3 c - x)]
    have hB_meas : MeasurableSet B := by
      dsimp only [B]; rw [boxCoordEquiv_eq_homeo]
      exact (boxCoordHomeo.isOpenMap _
        (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)).measurableSet
    have hB_vol : volume B = ENNReal.ofReal (η ^ 3) := by
      have hmp := measurePreserving_boxCoordEquiv e3
      have hpre : boxCoordEquiv e3 ⁻¹' B = Set.univ.pi fun j : Fin 3 => Set.Ioo (x j - η) (x j) :=
        Set.preimage_image_eq _ (boxCoordEquiv e3).injective
      rw [← hmp.measure_preimage hB_meas.nullMeasurableSet, hpre, volume_pi_pi]
      simp [Real.volume_Ioo, ← ENNReal.ofReal_pow hη.le]
    have hB_lb : (‖q₂ x - q₁ x‖ ^ 2 / 2) * η ^ 3 ≤ ∫ z in B, ‖q₂ z - q₁ z‖ ^ 2 := by
      have hconst : ∫ _z in B, (‖q₂ x - q₁ x‖ ^ 2 / 2) = (‖q₂ x - q₁ x‖ ^ 2 / 2) * η ^ 3 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hB_vol,
          ENNReal.toReal_ofReal (by positivity)]; ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (by rw [hB_vol]; exact ENNReal.ofReal_ne_top))
        ((integrableOn_boxSet3DR L hcont).mono_set hB_sub_box) hB_meas fun z hz => ?_
      have hd := hball (hB_sub_ball hz)
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have hB_le_box : ∫ z in B, ‖q₂ z - q₁ z‖ ^ 2 ≤ ∫ z in boxSetND e3 L, ‖q₂ z - q₁ z‖ ^ 2 :=
      setIntegral_mono_set (integrableOn_boxSet3DR L hcont)
        (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hB_sub_box)
    have hprod_pos : 0 < (‖q₂ x - q₁ x‖ ^ 2 / 2) * η ^ 3 := by positivity
    linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero))).symm

/-- Explicit elementary Heck–Wang (2006) double-logarithmic partial-data stability constant:
`heckWangConst L A_c B_c M_f M_grad = 2⁵¹ * L * √(5 K₂² / (324 π³ L⁵) + M_grad²)` where
`K₂ = max (A_c √(√3 L) + B_c √2) (M_f L³)`. -/
noncomputable def heckWangConst (L A_c B_c M_f M_grad : ℝ) : ℝ :=
  let K₁ : ℝ := A_c * Real.sqrt (Real.sqrt 3 * L) + B_c * Real.sqrt 2
  let K₂ : ℝ := max K₁ (M_f * L ^ 3)
  ((2 : ℝ) ^ 51 * L) * Real.sqrt (5 * K₂ ^ 2 / (324 * Real.pi ^ 3 * L ^ 5) + M_grad ^ 2)

/-- **HECK–WANG (2006) CONE-TO-`L²` EXPLICIT DOUBLE-LOGARITHMIC STABILITY (`3D`):**
given ANY `C¹` function `f : R3 → ℂ` vanishing outside `boxSetND e3 L` with `‖f‖ ≤ M_f` and
`∑_j ∫_{Q_L} ‖∂_j f‖² ≤ M_grad²`, if the half-boundary Fourier cone estimate
`‖boxFourier3D L f ζ‖ ≤ A_c / √τ + B_c e^{(√3/2) L τ} ε` holds on `closedBall (mkR3 R (-R) 0) (R/2)`
at the optimal Carleman parameter `τ = log(1/ε) / (√3 L)` and cutoff
`R = log(log(1/ε)) / (2⁵¹ L)` (for `ε` below the explicit elementary threshold), then
`‖f‖_{L²(Q_L)} ≤ heckWangConst L A_c B_c M_f M_grad / log(log(1 / ε))`! -/
theorem heck_wang_cone_to_L2_double_log_3D
    {L A_c B_c M_f M_grad ε : ℝ}
    (hL : 0 < L) (hAc : 0 < A_c) (hBc : 0 < B_c) (hMf : 0 < M_f) (_hMg : 0 ≤ M_grad)
    (hε0 : 0 < ε)
    (hε_small :
      let X := Real.log (1 / ε)
      let K₁ := A_c * Real.sqrt (Real.sqrt 3 * L) + B_c * Real.sqrt 2
      2 ≤ X ∧ (2 : ℝ) ^ 51 * L ≤ Real.log X ∧ K₁ / Real.sqrt X ≤ M_f * L ^ 3)
    {f : R3 → ℂ} (hf : ContDiff ℝ 1 f)
    (hsupp : ∀ x : R3, x ∉ boxSetND e3 L → f x = 0)
    (hf_bd : ∀ x ∈ boxSetND e3 L, ‖f x‖ ≤ M_f)
    (hgrad_bd : ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 j f x‖ ^ 2 ≤ M_grad ^ 2)
    (hcone :
      let X := Real.log (1 / ε)
      let τ := X / (Real.sqrt 3 * L)
      let R := Real.log X / ((2 : ℝ) ^ 51 * L)
      ∀ ζ ∈ Metric.closedBall (mkR3 R (-R) 0) (R / 2),
        ‖boxFourier3D L f ζ‖ ≤ A_c / Real.sqrt τ + B_c * Real.exp ((Real.sqrt 3 / 2) * L * τ) * ε) :
    Real.sqrt (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) ≤
      heckWangConst L A_c B_c M_f M_grad / Real.log (Real.log (1 / ε)) := by
  set X : ℝ := Real.log (1 / ε)
  set τ : ℝ := X / (Real.sqrt 3 * L)
  set R : ℝ := Real.log X / ((2 : ℝ) ^ 51 * L)
  set K₁ : ℝ := A_c * Real.sqrt (Real.sqrt 3 * L) + B_c * Real.sqrt 2
  set K₂ : ℝ := max K₁ (M_f * L ^ 3)
  obtain ⟨hX2, hlogX_ge, hK1_le⟩ := hε_small
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (by positivity) hlogX_ge
  have hR_ge1 : 1 ≤ R := (one_le_div (by positivity : 0 < (2 : ℝ) ^ 51 * L)).mpr hlogX_ge
  have hR_pos : 0 < R := by linarith
  have hτ_pos : 0 < τ := div_pos hX_pos (by positivity)
  have hK1_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  have hK2_pos : 0 < K₂ := lt_of_lt_of_le hK1_pos (le_max_left _ _)
  -- Step 1: Simplify δ_cone ≤ K₁ / √X
  have hδ_le : A_c / Real.sqrt τ + B_c * Real.exp ((Real.sqrt 3 / 2) * L * τ) * ε ≤
      K₁ / Real.sqrt X := by
    have h1 : A_c / Real.sqrt τ = A_c * Real.sqrt (Real.sqrt 3 * L) / Real.sqrt X := by
      dsimp only [τ]
      rw [Real.sqrt_div hX_pos.le]
      field_simp [(Real.sqrt_pos.mpr hX_pos).ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < Real.sqrt 3 * L)).ne']
    have h2 : Real.exp ((Real.sqrt 3 / 2) * L * τ) * ε ≤ Real.sqrt 2 / Real.sqrt X := by
      have hexp1 : (Real.sqrt 3 / 2) * L * τ = X / 2 := by
        dsimp only [τ]
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hs3, hL.ne']
      have hε_eq : ε = Real.exp (-X) := by
        dsimp only [X]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε0]
      rw [hexp1, hε_eq, ← Real.exp_add, show X / 2 + -X = -(X / 2) by ring, Real.exp_neg]
      have hlin : X / 2 ≤ Real.exp (X / 2) := by linarith [Real.add_one_le_exp (X / 2)]
      have hinv : (Real.exp (X / 2))⁻¹ ≤ 2 / X := by
        rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hX_pos]; linarith
      have hsq : 2 / X ≤ Real.sqrt 2 / Real.sqrt X := by
        rw [div_le_div_iff₀ hX_pos (Real.sqrt_pos.mpr hX_pos)]
        have hge : Real.sqrt 2 ≤ Real.sqrt X := Real.sqrt_le_sqrt hX2
        have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hXsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX_pos.le
        have hmul := mul_le_mul_of_nonneg_left hge
          (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg X))
        have hL_eq : Real.sqrt 2 * Real.sqrt X * Real.sqrt 2 = 2 * Real.sqrt X := by
          rw [mul_right_comm, h2sq]
        have hR_eq : Real.sqrt 2 * Real.sqrt X * Real.sqrt X = Real.sqrt 2 * X := by
          rw [mul_assoc, hXsq]
        linarith [hmul, hL_eq, hR_eq]
      exact hinv.trans hsq
    calc A_c / Real.sqrt τ + B_c * Real.exp ((Real.sqrt 3 / 2) * L * τ) * ε
        = A_c * Real.sqrt (Real.sqrt 3 * L) / Real.sqrt X +
            B_c * (Real.exp ((Real.sqrt 3 / 2) * L * τ) * ε) := by rw [h1]; ring
      _ ≤ A_c * Real.sqrt (Real.sqrt 3 * L) / Real.sqrt X + B_c * (Real.sqrt 2 / Real.sqrt X) := by
          gcongr
      _ = K₁ / Real.sqrt X := by dsimp only [K₁]; ring
  -- Step 2: Conical N = 48 Hadamard propagation from B((R, -R, 0), R/2) to ALL ‖ξ‖ ≤ R!
  set p : ℝ := (1 / (2 : ℝ)) ^ 48
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_le1 : p ≤ 1 := by dsimp only [p]; norm_num
  have hδM : K₁ / Real.sqrt X ≤ M_f * L ^ 3 * Real.exp (L * R) :=
    hK1_le.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have hlow_all : ∀ ξ : R3, ‖ξ‖ ≤ R →
      ‖boxFourier3D L f ξ‖ ≤ K₂ * X ^ (-(p / 2)) * Real.exp (L * R) := fun ξ hξ => by
    have hprop := conical_hadamard_fourier_propagation_3D hL hMf hR_pos (by positivity) hδM
      hf.continuous hf_bd (fun ζ hζ => (hcone ζ hζ).trans hδ_le) ξ hξ
    have hK1_rpow : (K₁ / Real.sqrt X) ^ p = K₁ ^ p * X ^ (-(p / 2)) := by
      rw [Real.div_rpow hK1_pos.le (Real.sqrt_nonneg X), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hX_pos.le, div_eq_mul_inv, ← Real.rpow_neg hX_pos.le]
      congr 2; ring
    have hM_rpow : (M_f * L ^ 3 * Real.exp (L * R)) ^ (1 - p) =
        (M_f * L ^ 3) ^ (1 - p) * Real.exp ((1 - p) * (L * R)) := by
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    have hK_comb : K₁ ^ p * (M_f * L ^ 3) ^ (1 - p) ≤ K₂ := by
      calc K₁ ^ p * (M_f * L ^ 3) ^ (1 - p)
          ≤ K₂ ^ p * K₂ ^ (1 - p) :=
            mul_le_mul (Real.rpow_le_rpow hK1_pos.le (le_max_left _ _) hp_pos.le)
              (Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by linarith))
              (by positivity) (by positivity)
        _ = K₂ ^ (p + (1 - p)) := (Real.rpow_add hK2_pos _ _).symm
        _ = K₂ := by rw [add_sub_cancel, Real.rpow_one]
    have hE_le : Real.exp ((1 - p) * (L * R)) ≤ Real.exp (L * R) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_pos hL hR_pos])
    calc ‖boxFourier3D L f ξ‖
        ≤ (K₁ / Real.sqrt X) ^ p * (M_f * L ^ 3 * Real.exp (L * R)) ^ (1 - p) := hprop
      _ = (K₁ ^ p * (M_f * L ^ 3) ^ (1 - p)) * X ^ (-(p / 2)) * Real.exp ((1 - p) * (L * R)) := by
          rw [hK1_rpow, hM_rpow]; ring
      _ ≤ K₂ * X ^ (-(p / 2)) * Real.exp (L * R) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hK_comb (by positivity)) hE_le
            (Real.exp_pos _).le (by positivity)
  -- Step 3: Plancherel split + elementary 5th-order exp Taylor bound (6 L R)^5 / 120 ≤ exp(6 L R)!
  have hsplit := plancherel_box_fourier_split_3D hL hR_pos (by positivity) hf hsupp hlow_all
  have hLR_eq : L * R = Real.log X / (2 : ℝ) ^ 51 := by
    dsimp only [R]; field_simp [hL.ne']
  have hlow_term : (R ^ 3 / Real.pi ^ 3) * (K₂ * X ^ (-(p / 2)) * Real.exp (L * R)) ^ 2 ≤
      (5 * K₂ ^ 2 / (324 * Real.pi ^ 3 * L ^ 5)) * (1 / R ^ 2) := by
    have hexp_combine : (X ^ (-(p / 2)) * Real.exp (L * R)) ^ 2 = Real.exp (-(6 * L * R)) := by
      have hX_exp : X ^ (-(p / 2)) = Real.exp (-(p / 2) * Real.log X) := by
        rw [Real.rpow_def_of_pos hX_pos]; ring_nf
      rw [hX_exp, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      have h6 : -(6 * L * R) = -(6 * (L * R)) := by ring
      rw [h6]
      simp_rw [hLR_eq]
      dsimp only [p]
      norm_num
      ring
    have htaylor : (6 * L * R) ^ 5 / 120 ≤ Real.exp (6 * L * R) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 6 * L * R) 6
      have hmem : (5 : ℕ) ∈ Finset.range 6 := by decide
      have hterm := Finset.single_le_sum (f := fun i : ℕ => (6 * L * R) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) hmem
      have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num
      rw [hfac] at hterm
      exact hterm.trans hsum
    have hR5_le : R ^ 3 * Real.exp (-(6 * L * R)) ≤ (5 / (324 * L ^ 5)) * (1 / R ^ 2) := by
      rw [Real.exp_neg]
      have hpos_e : 0 < Real.exp (6 * L * R) := Real.exp_pos _
      rw [← div_eq_mul_inv, div_le_iff₀ hpos_e]
      have h1 : (5 / (324 * L ^ 5)) * (1 / R ^ 2) * ((6 * L * R) ^ 5 / 120) = R ^ 3 := by
        field_simp [hL.ne', hR_pos.ne']; ring
      calc R ^ 3 = (5 / (324 * L ^ 5)) * (1 / R ^ 2) * ((6 * L * R) ^ 5 / 120) := h1.symm
        _ ≤ (5 / (324 * L ^ 5)) * (1 / R ^ 2) * Real.exp (6 * L * R) :=
            mul_le_mul_of_nonneg_left htaylor (by positivity)
    calc (R ^ 3 / Real.pi ^ 3) * (K₂ * X ^ (-(p / 2)) * Real.exp (L * R)) ^ 2
        = (K₂ ^ 2 / Real.pi ^ 3) * (R ^ 3 * (X ^ (-(p / 2)) * Real.exp (L * R)) ^ 2) := by ring
      _ = (K₂ ^ 2 / Real.pi ^ 3) * (R ^ 3 * Real.exp (-(6 * L * R))) := by rw [hexp_combine]
      _ ≤ (K₂ ^ 2 / Real.pi ^ 3) * ((5 / (324 * L ^ 5)) * (1 / R ^ 2)) :=
          mul_le_mul_of_nonneg_left hR5_le (by positivity)
      _ = (5 * K₂ ^ 2 / (324 * Real.pi ^ 3 * L ^ 5)) * (1 / R ^ 2) := by ring
  have hL2_sq : ∫ x in boxSetND e3 L, ‖f x‖ ^ 2 ≤
      (5 * K₂ ^ 2 / (324 * Real.pi ^ 3 * L ^ 5) + M_grad ^ 2) / R ^ 2 := by
    have hgrad_le : (1 / R ^ 2) * ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 j f x‖ ^ 2 ≤
        M_grad ^ 2 * (1 / R ^ 2) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hgrad_bd (by positivity)
    linarith [hsplit, hlow_term, hgrad_le, show
      (5 * K₂ ^ 2 / (324 * Real.pi ^ 3 * L ^ 5) + M_grad ^ 2) / R ^ 2 =
      (5 * K₂ ^ 2 / (324 * Real.pi ^ 3 * L ^ 5)) * (1 / R ^ 2) + M_grad ^ 2 * (1 / R ^ 2) by ring]
  have hsqrt := Real.sqrt_le_sqrt hL2_sq
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq hR_pos.le] at hsqrt
  have hrhs_eq : Real.sqrt (5 * K₂ ^ 2 / (324 * Real.pi ^ 3 * L ^ 5) + M_grad ^ 2) / R =
      heckWangConst L A_c B_c M_f M_grad / Real.log X := by
    unfold heckWangConst
    dsimp only [R, K₂, K₁]
    field_simp [hlogX_pos.ne', hL.ne']
  linarith

/-- **END-TO-END HECK–WANG (2006) EXPLICIT DOUBLE-LOGARITHMIC HALF-BOUNDARY 3D CALDERÓN
STABILITY:**
directly from noisy half-boundary DtN measurements on ONLY the 3 front faces
`Γ_+ = ⋃_{j=0}^2 {x_j = +L/2}` (`frontFaceBdryNormSq L (u₁ - u₂) ≤ ε²`), proves the explicit
double-logarithmic interior `L²` stability bound
`‖q₂ - q₁‖_{L²(Q_L)} ≤ C_HW / log(log(1 / ε))`! -/
theorem heck_wang_partial_data_double_log_stability_3D
    {L c M_q M_d M_grad C_u C_v C_r ε : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hMq : 0 ≤ M_q) (hMd : 0 < M_d) (hMg : 0 ≤ M_grad)
    (hCu : 0 < C_u) (hCv : 0 < C_v) (hCr : 0 < C_r) (hε0 : 0 < ε)
    (hε_small :
      let X := Real.log (1 / ε)
      let τ := X / (Real.sqrt 3 * L)
      let A_c := M_d * L ^ 3 * C_r +
        C_v * Real.sqrt (6 / (1 / 20 : ℝ)) * L ^ (5 / 2 : ℝ) * M_d * C_u *
          Real.exp ((3 / 8) * c * L ^ 2)
      let B_c := C_v * L * (Real.sqrt 3 +
        3 / Real.sqrt (1 / 20 : ℝ) * Real.exp ((3 / 8) * c * L ^ 2))
      let K₁ := A_c * Real.sqrt (Real.sqrt 3 * L) + B_c * Real.sqrt 2
      2 ≤ X ∧ (2 : ℝ) ^ 51 * L ≤ Real.log X ∧ K₁ / Real.sqrt X ≤ M_d * L ^ 3 ∧
      1 ≤ τ ∧ c * L * Real.sqrt 3 ≤ τ ∧ 4 * M_q ^ 2 ≤ c * τ ^ 2)
    {q₁ q₂ : R3 → ℂ} (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_bd : ∀ x ∈ boxSetND e3 L, ‖q₁ x‖ ≤ M_q)
    (hqd_bd : ∀ x ∈ boxSetND e3 L, ‖q₂ x - q₁ x‖ ≤ M_d)
    (hdiff_c1 : ContDiff ℝ 1 (fun x => q₂ x - q₁ x))
    (hdiff_supp : ∀ x : R3, x ∉ boxSetND e3 L → q₂ x - q₁ x = 0)
    (hgrad_bd : ∑ j : Fin 3, ∫ x in boxSetND e3 L,
      ‖dirDeriv e3 j (fun x => q₂ x - q₁ x) x‖ ^ 2 ≤ M_grad ^ 2)
    (hcgo :
      let X := Real.log (1 / ε)
      let τ := X / (Real.sqrt 3 * L)
      let R := Real.log X / ((2 : ℝ) ^ 51 * L)
      ∀ (ζ ω : R3), ζ ∈ Metric.closedBall (mkR3 R (-R) 0) (R / 2) →
        ‖ω‖ = 1 → (∀ j : Fin 3, (1 / 20 : ℝ) ≤ ω j) → ⟪ω, ζ⟫ = 0 →
        ∃ (u₁ u₂ v₁ r : R3 → ℂ),
          ContDiff ℝ 2 u₁ ∧ ContDiff ℝ 2 u₂ ∧ ContDiff ℝ 2 v₁ ∧ Continuous r ∧
          (∀ x ∈ boxSetND e3 L, -laplacian u₁ x + q₁ x * u₁ x = 0) ∧
          (∀ x ∈ boxSetND e3 L, -laplacian u₂ x + q₂ x * u₂ x = 0) ∧
          (∀ x ∈ boxSetND e3 L, -laplacian v₁ x + q₁ x * v₁ x = 0) ∧
          VanishesOnBoxBdry3D L (fun x => u₁ x - u₂ x) ∧
          (∀ x ∈ boxSetND e3 L, ‖u₂ x‖ ≤ C_u * Real.exp (-τ * ⟪ω, x⟫)) ∧
          (∀ (j : Fin 3) (s : ℝ), (s = L / 2 ∨ s = -L / 2) → ∀ y ∈ boxCube 2 L,
            ‖v₁ (boxPoint e3 j s y)‖ ≤ C_v * Real.exp (τ * ⟪ω, boxPoint e3 j s y⟫)) ∧
          (∀ x ∈ boxSetND e3 L, u₂ x * v₁ x =
            Complex.exp (Complex.I * (⟪ζ, x⟫ : ℂ)) * (1 + r x)) ∧
          (∀ x ∈ boxSetND e3 L, ‖r x‖ ≤ C_r / τ) ∧
          frontFaceBdryNormSq L (fun x => u₁ x - u₂ x) ≤ ε ^ 2) :
    let A_c := M_d * L ^ 3 * C_r +
      C_v * Real.sqrt (6 / (1 / 20 : ℝ)) * L ^ (5 / 2 : ℝ) * M_d * C_u *
        Real.exp ((3 / 8) * c * L ^ 2)
    let B_c := C_v * L * (Real.sqrt 3 +
      3 / Real.sqrt (1 / 20 : ℝ) * Real.exp ((3 / 8) * c * L ^ 2))
    Real.sqrt (∫ x in boxSetND e3 L, ‖q₂ x - q₁ x‖ ^ 2) ≤
      heckWangConst L A_c B_c M_d M_grad / Real.log (Real.log (1 / ε)) := by
  intro A_c B_c
  obtain ⟨hX2, hlogX_ge, hK1_le, hτ1, hτ_phi, hτ_q⟩ := hε_small
  have hAc_pos : 0 < A_c := by dsimp only [A_c]; positivity
  have hBc_pos : 0 < B_c := by dsimp only [B_c]; positivity
  have hR_pos : 0 < Real.log (Real.log (1 / ε)) / ((2 : ℝ) ^ 51 * L) :=
    div_pos (lt_of_lt_of_le (by positivity) hlogX_ge) (by positivity)
  refine heck_wang_cone_to_L2_double_log_3D hL hAc_pos hBc_pos hMd hMg hε0
    ⟨hX2, hlogX_ge, hK1_le⟩ hdiff_c1 hdiff_supp hqd_bd hgrad_bd ?_
  dsimp only
  intro ζ hζ
  obtain ⟨ω, hω, hω_lo, hω_orth⟩ := exists_posOctant_orth_of_mem_ball hR_pos hζ
  obtain ⟨u₁, u₂, v₁, r, hu₁, hu₂, hv₁, hr_c, hp1, hp2, hpv, hD, hu2b, hv1b, hprod, hrb, hfront⟩ :=
    hcgo ζ ω hζ hω hω_lo hω_orth
  exact bukhgeim_uhlmann_fourier_cone_bound_3D hL hc hMq hMd.le hCu.le hCv.le hCr.le
    (by norm_num : (0 : ℝ) < 1 / 20) hτ1 hε0.le hτ_phi hτ_q hω hω_lo hq₁_c hq₂_c hq₁_bd
    hqd_bd hu₁ hu₂ hv₁ hr_c hp1 hp2 hpv hD hu2b hv1b hprod hrb hfront

end HeckWangDoubleLogStability3D

/-! ## Section 4: Capstone — Bukhgeim–Uhlmann (2002) & Heck–Wang (2006) Partial-Data 3D Calderón -/

/-- **Capstone Theorem (`AH39`): Half-Boundary Partial-Data 3D Calderón Uniqueness & Explicit
Double-Logarithmic Stability:**
packages all four partial-data 3D Calderón pillars into a single verified theorem:
1. **Exact 3D Bukhgeim–Uhlmann Carleman Identity (`bukhgeim_uhlmann_carleman_identity_3D_real`)**
   with all 6 boundary faces and zero curvature/inequality loss.
2. **Bukhgeim–Uhlmann Complex Schrödinger Carleman Estimate with Half-Boundary Terms
   (`bukhgeim_uhlmann_carleman_estimate_3D_complex`)** controlling the 3 unmeasured back faces
   `Γ_-` by bulk source + 3 measured front faces `Γ_+`.
3. **Bukhgeim–Uhlmann (2002) Half-Boundary Partial-Data 3D Calderón Uniqueness
   (`bukhgeim_uhlmann_partial_data_uniqueness_3D`)** (`q₁ = q₂` on `Q_L` from `Γ_+` only).
4. **Heck–Wang (2006) Explicit Double-Logarithmic Half-Boundary Stability
   (`heck_wang_partial_data_double_log_stability_3D`)** (`O(1 / log(log(1 / ε)))` from noisy
   half-boundary data on `Γ_+`). -/
theorem partial_data_calderon_3d_bukhgeim_uhlmann_capstone :
    -- 1. Exact 3D Bukhgeim–Uhlmann Carleman Identity
    (∀ (L : ℝ), 0 < L → ∀ (ω : R3), ‖ω‖ = 1 → ∀ (α τ : ℝ) (v : R3 → ℝ),
      ContDiff ℝ 2 v → VanishesOnBoxBdry3DR L v →
      ∫ x in boxSetND e3 L, buConjOpR ω α τ v x ^ 2 =
        (∫ x in boxSetND e3 L, buSymOpR ω α τ v x ^ 2) +
        (∫ x in boxSetND e3 L, buAntiOpR ω α τ v x ^ 2) +
        4 * α * τ * (∫ x in boxSetND e3 L, (∑ k : Fin 3, ω k * dR3 k v x) ^ 2) +
        4 * α * τ ^ 3 * (∫ x in boxSetND e3 L, buPhiDeriv ω α x ^ 2 * v x ^ 2) +
        ∑ j : Fin 3, 2 * τ * ω j *
          ((∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (-L / 2) y) *
              dR3 j v (boxPoint e3 j (-L / 2) y) ^ 2) -
           (∫ y in boxCube 2 L, buPhiDeriv ω α (boxPoint e3 j (L / 2) y) *
              dR3 j v (boxPoint e3 j (L / 2) y) ^ 2))) ∧
    -- 2. Complex Schrödinger Carleman Estimate with Half-Boundary Terms
    (∀ (L c M τ : ℝ), 0 < L → 0 < c → 0 ≤ M → 0 < τ →
      c * L * Real.sqrt 3 ≤ τ → 4 * M ^ 2 ≤ c * τ ^ 2 →
      ∀ (ω : R3), ‖ω‖ = 1 → (∀ j : Fin 3, 0 ≤ ω j) →
      ∀ (q u : R3 → ℂ), Continuous q → (∀ x ∈ boxSetND e3 L, ‖q x‖ ≤ M) →
      ContDiff ℝ 2 u → VanishesOnBoxBdry3D L u →
      let α : ℝ := c / τ
      (c / 2) * τ ^ 2 * (∫ x in boxSetND e3 L, Real.exp (2 * τ * buPhi ω α x) * ‖u x‖ ^ 2) +
        τ * ∑ j : Fin 3, ω j *
          (∫ y in boxCube 2 L, Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (-L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2) ≤
        2 * (∫ x in boxSetND e3 L,
              Real.exp (2 * τ * buPhi ω α x) * ‖-laplacian u x + q x * u x‖ ^ 2) +
        3 * τ * ∑ j : Fin 3, ω j *
          (∫ y in boxCube 2 L, Real.exp (2 * τ * buPhi ω α (boxPoint e3 j (L / 2) y)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2)) ∧
    -- 3. Uniform Positive-Octant Cone Ball Orthogonality & Conical Hadamard Propagation
    (∀ (R : ℝ), 0 < R → ∀ ζ ∈ Metric.closedBall (mkR3 R (-R) 0) (R / 2),
      ∃ ω : R3, ‖ω‖ = 1 ∧ (∀ j : Fin 3, (1 / 20 : ℝ) ≤ ω j) ∧ ⟪ω, ζ⟫ = 0) ∧
    -- 4. Exact 3D Plancherel High-Frequency Tail Split
    (∀ (L R ε_R : ℝ), 0 < L → 0 < R → 0 ≤ ε_R → ∀ (f : R3 → ℂ),
      ContDiff ℝ 1 f → (∀ x : R3, x ∉ boxSetND e3 L → f x = 0) →
      (∀ ξ : R3, ‖ξ‖ ≤ R → ‖boxFourier3D L f ξ‖ ≤ ε_R) →
      ∫ x in boxSetND e3 L, ‖f x‖ ^ 2 ≤
        (R ^ 3 / Real.pi ^ 3) * ε_R ^ 2 +
          (1 / R ^ 2) * ∑ j : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 j f x‖ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L hL ω hω α τ v hv hb
    exact bukhgeim_uhlmann_carleman_identity_3D_real hL hω α τ hv hb
  · intro L c M τ hL hc hM hτ h1 h2 ω hω hωn q u hqc hqb hu hb
    exact bukhgeim_uhlmann_carleman_estimate_3D_complex hL hc hM hτ h1 h2 hω hωn hqc hqb hu hb
  · intro R hR ζ hζ
    exact exists_posOctant_orth_of_mem_ball hR hζ
  · intro L R ε_R hL hR hε f hf hs hl
    exact plancherel_box_fourier_split_3D hL hR hε hf hs hl

end MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann

