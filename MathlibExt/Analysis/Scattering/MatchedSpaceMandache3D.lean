/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon
public import MathlibExt.Analysis.Scattering.ElementaryWiring3D

/-!
# Matched-space `H^α` Mandache optimality and two-sided log brackets in 3D (AH5)

Previously, the 3D upper stability bound (`SobolevScalingStabilityExponent`, `ElementaryWiring3D`)
was proved on the Sobolev class `InSobolevClass3D X M α S_H`, whereas the 3D nonlinear Mandache
lower bound (`NonlinearMandacheOptimality3D`, `ElementaryMandacheAndRecon`) was proved on the
smooth class `smoothClass X m M`, with no formalized embedding linking the two spaces or putting
both bounds on the same `L²(X)` norm and the same `log (1/δ)` modulus.

This module closes that gap completely:

1. **Elementary `Cᵐ_c(X) ↪ H^α(ℝ³)` embedding (Section 1):**
   Using iterated directional derivatives along the three standard basis vectors of `ℝ³`,
   `Real.fourier_fderiv`, and Plancherel (`integral_norm_sq_fourier_eq`), we prove that for every
   `X ⊆ closedBall 0 R`, every `m : ℕ`, every `0 ≤ α ≤ m`, and every `η ∈ smoothClass X m M`
   (with `0 ≤ M`), the zero extension `contrastExt X η` satisfies
   `HasSobolevBound α (elemSobolevOfSmooth3D R m M) (contrastExt X η)`, where
   `elemSobolevOfSmooth3D R m M = √(ballVol R * (1 + 3^(m+1) / (2π)^(2m))) * M`.
   Hence `smoothClass X m M ⊆ {η | InSobolevClass3D X M α S_H η}` whenever
   `elemSobolevOfSmooth3D R m M ≤ S_H`.
2. **Matched-space `H^α` Mandache lower bounds & two-sided `log (1/δ)` brackets (Section 2):**
   We prove the exact isometry `norm_contrastExt_toLp_eq_norm_toL2` identifying the `L²(ℝ³)` norm
   of `contrastExt X (η₁ - η₂)` with `‖toL2 hXsub η₁ - toL2 hXsub η₂‖` in `L2X X`. Combining the
   embedding with `ElementaryMandacheAndRecon` and `ElementaryWiring3D` gives, on the **exact
   same** admissible class `InSobolevClass3D X M α S_H`, the **exact same** `L²` norm, and the
   **exact same** modulus `log (1/δ)`:
   - `matched_sobolev_mandache_lower_bound_3D` (including minimax lower bound over all
     reconstruction maps reading any direction sets `C₁, C₂`),
   - `matched_sobolev_two_sided_log_bracket_3D` (full aperture `S² × S²`),
   - `matched_sobolev_caps_two_sided_log_bracket_3D` (two open caps),
   - `matched_sobolev_no_holder_3D` and `matched_sobolev_no_holder_reconstruction_3D`.
3. **Explicit `γ(ε)` achieving the `2α/(2α+3)` ceiling and exponent bracket (Section 3):**
   With `gammaForEps α ε = min 1 (ε * (2α + 3) / (6α))`, we prove
   `2α/(2α+3) - ε ≤ rateExponent α (gammaForEps α ε) < 2α/(2α+3)`,
   `tendsto_rateExponent_nhdsGT_zero_right`, and the strict exponent bracket
   `0 < rateExponent α γ < 2α/(2α+3) < (Nat.ceil α) * 7 / 3`.
4. **Closed-form capstone (Section 4):**
   The 4-clause `matched_space_mandache_3D_closed_form_capstone`.

No existing file is modified. All results depend strictly on the standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D

open MeasureTheory Filter Topology Metric Set Finset FourierTransform
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D (L2X)
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent
open MathlibExt.Analysis.Scattering.ElementaryWiring3D
open MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D
open MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon

/-! ### Section 1: elementary `Cᵐ_c(X) ↪ H^α(ℝ³)` Sobolev embedding -/

section SobolevEmbedding

/-- Evaluation of a continuous linear map `L : R3 →L[ℝ] ℂ` at a fixed vector `v : R3`,
bundled as a `ℂ`-linear continuous map. -/
private def evalCLM (v : R3) : (R3 →L[ℝ] ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun L => L v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ‖v‖ (fun L => (L.le_opNorm v).trans_eq (mul_comm _ _))

/-- Evaluation of a continuous multilinear map `M : ContinuousMultilinearMap ℝ (fun _ : Fin j => R3)
ℝ` on the constant tuple `fun _ => v`, bundled as an `ℝ`-linear continuous map. -/
private def evalMultiConstR (j : ℕ) (v : R3) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j => R3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M => M (fun _ => v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ _i : Fin j, ‖v‖)
    (fun M => (M.le_opNorm (fun _ => v)).trans_eq (mul_comm _ _))

/-- The `j`-th iterated directional derivative of a real function `f : R3 → ℝ` along `v : R3`. -/
def iterDirDerivR (v : R3) : ℕ → (R3 → ℝ) → (R3 → ℝ)
  | 0, f => f
  | j + 1, f => fun x => fderiv ℝ (iterDirDerivR v j f) x v

/-- `iterDirDerivR v j f` equals `iteratedFDeriv ℝ j f` evaluated on `(v, ..., v)`. -/
theorem iterDirDerivR_eq_iteratedFDeriv {f : R3 → ℝ} {m : ℕ} (hf : ContDiff ℝ m f)
    (v : R3) {j : ℕ} (hj : j ≤ m) (x : R3) :
    iterDirDerivR v j f x = iteratedFDeriv ℝ j f x (fun _ => v) := by
  induction j generalizing x with
  | zero =>
    simp [iterDirDerivR, iteratedFDeriv_zero_apply]
  | succ j ih =>
    have hj_lt : j < m := Nat.lt_of_succ_le hj
    have hfun : iterDirDerivR v j f = fun y => evalMultiConstR j v (iteratedFDeriv ℝ j f y) := by
      funext y
      exact ih hj_lt.le y
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
      (hf.contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast hj_lt))
    have hcomp : HasFDerivAt (iterDirDerivR v j f)
        ((evalMultiConstR j v).comp (fderiv ℝ (iteratedFDeriv ℝ j f) x)) x := by
      rw [hfun]
      exact (evalMultiConstR j v).hasFDerivAt.comp x hdiff.hasFDerivAt
    calc iterDirDerivR v (j + 1) f x
        = fderiv ℝ (iterDirDerivR v j f) x v := rfl
      _ = ((evalMultiConstR j v).comp (fderiv ℝ (iteratedFDeriv ℝ j f) x)) v := by
          rw [hcomp.fderiv]
      _ = fderiv ℝ (iteratedFDeriv ℝ j f) x v (fun _ => v) := rfl
      _ = iteratedFDeriv ℝ (j + 1) f x (Fin.cons v (fun _ => v)) := by
          rw [iteratedFDeriv_succ_apply_left]; simp only [Fin.cons_zero, Fin.tail_cons]
      _ = iteratedFDeriv ℝ (j + 1) f x (fun _ => v) := by
          congr 1; funext i; refine Fin.cases rfl (fun _ => rfl) i

/-- `ContDiff ℝ k (iterDirDerivR v j f)` whenever `k + j ≤ m` and `ContDiff ℝ m f`. -/
theorem contDiff_iterDirDerivR {f : R3 → ℝ} {m : ℕ} (hf : ContDiff ℝ m f) (v : R3)
    {k j : ℕ} (hkj : k + j ≤ m) : ContDiff ℝ k (iterDirDerivR v j f) := by
  induction j generalizing k with
  | zero =>
    exact hf.of_le (by exact_mod_cast hkj)
  | succ j ih =>
    have hprev : ContDiff ℝ (k + 1 : ℕ) (iterDirDerivR v j f) := ih (by omega)
    have hfder : ContDiff ℝ k (fderiv ℝ (iterDirDerivR v j f)) :=
      hprev.fderiv_right (by norm_cast)
    exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hfder

/-- Support of `iterDirDerivR v j f` stays inside any closed set containing `support f`. -/
theorem support_iterDirDerivR_subset {f : R3 → ℝ} {K : Set R3} (hK : IsClosed K)
    (hsupp : Function.support f ⊆ K) (v : R3) (j : ℕ) :
    Function.support (iterDirDerivR v j f) ⊆ K := by
  induction j with
  | zero => exact hsupp
  | succ j ih =>
    intro x hx
    by_contra hxK
    apply hx
    have hzero : iterDirDerivR v j f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      exact Function.notMem_support.mp fun h => hy (ih h)
    change fderiv ℝ (iterDirDerivR v j f) x v = 0
    rw [hzero.fderiv_eq, fderiv_const_apply]
    rfl

/-- Uniform bound on `iterDirDerivR v j f` for a unit vector `v`. -/
theorem abs_iterDirDerivR_le {f : R3 → ℝ} {m : ℕ} (hf : ContDiff ℝ m f) {M : ℝ}
    (hb : ∀ j ≤ m, ∀ x : R3, ‖iteratedFDeriv ℝ j f x‖ ≤ M) {v : R3} (hv : ‖v‖ = 1)
    {j : ℕ} (hj : j ≤ m) (x : R3) :
    |iterDirDerivR v j f x| ≤ M := by
  rw [← Real.norm_eq_abs, iterDirDerivR_eq_iteratedFDeriv hf v hj x]
  calc ‖iteratedFDeriv ℝ j f x (fun _ => v)‖
      ≤ ‖iteratedFDeriv ℝ j f x‖ * ∏ _i : Fin j, ‖v‖ :=
        (iteratedFDeriv ℝ j f x).le_opNorm (fun _ => v)
    _ = ‖iteratedFDeriv ℝ j f x‖ := by simp [hv]
    _ ≤ M := hb j hj x

/-- A continuous function supported in `closedBall 0 R` is integrable on `ℝ³`. -/
private theorem integrable_of_continuous_support_closedBall {E : Type*} [NormedAddCommGroup E]
    {h : R3 → E} (hc : Continuous h) {R : ℝ} (hsupp : Function.support h ⊆ closedBall (0 : R3) R) :
    Integrable h volume := by
  have hcs : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R) hsupp
  exact hc.integrable_of_hasCompactSupport hcs

/-- A continuous function supported in `closedBall 0 R` belongs to `L²(ℝ³)`. -/
private theorem memLp_two_of_continuous_support_closedBall {h : R3 → ℂ} (hc : Continuous h)
    {R : ℝ} (hsupp : Function.support h ⊆ closedBall (0 : R3) R) :
    MemLp h 2 volume := by
  have hcs : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R) hsupp
  exact hc.memLp_of_hasCompactSupport hcs

/-- Fourier transform of a directional derivative `x ↦ fderiv ℝ h x v`. -/
private theorem fourier_fderiv_apply {h : R3 → ℂ} (hh : Integrable h volume)
    (hdiff : Differentiable ℝ h) (hh' : Integrable (fderiv ℝ h) volume) (v ξ : R3) :
    𝓕 (fun x => fderiv ℝ h x v) ξ =
      (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ)) * 𝓕 h ξ := by
  have hcomm : 𝓕 (fun x => fderiv ℝ h x v) ξ = (𝓕 (fderiv ℝ h) ξ) v := by
    rw [Real.fourier_eq, Real.fourier_eq]
    have hint_char : Integrable (fun x => Real.fourierChar (-inner ℝ x ξ) • fderiv ℝ h x)
        volume := by
      refine hh'.norm.mono' ?_ ?_
      · exact ((Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
          hh'.aestronglyMeasurable
      · exact Eventually.of_forall fun x => by
          change ‖(Real.fourierChar (-inner ℝ x ξ) : ℂ) • fderiv ℝ h x‖ ≤ _
          rw [norm_smul, Circle.norm_coe, one_mul]
    have hc := (evalCLM v).integral_comp_comm hint_char
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans hc
    change Real.fourierChar (-inner ℝ x ξ) • (evalCLM v (fderiv ℝ h x)) =
      evalCLM v (Real.fourierChar (-inner ℝ x ξ) • fderiv ℝ h x)
    exact ((evalCLM v).map_smul (Real.fourierChar (-inner ℝ x ξ) : ℂ) (fderiv ℝ h x)).symm
  rw [hcomm, Real.fourier_fderiv hh hdiff hh']
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply,
    innerSL_apply_apply ℝ, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
  ring

/-- `fderiv ℝ` commutes with `Complex.ofReal`. -/
private theorem fderiv_ofReal_comp {h : R3 → ℝ} {x v : R3} (hd : DifferentiableAt ℝ h x) :
    fderiv ℝ (fun y => ((h y : ℝ) : ℂ)) x v = ((fderiv ℝ h x v : ℝ) : ℂ) := by
  have hc : HasFDerivAt (fun y => Complex.ofRealCLM (h y))
      (Complex.ofRealCLM.comp (fderiv ℝ h x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hd.hasFDerivAt
  have heq : (fun y => Complex.ofRealCLM (h y)) = (fun y => ((h y : ℝ) : ℂ)) := rfl
  rw [heq] at hc
  rw [hc.fderiv]
  rfl

/-- Fourier transform of the `j`-th directional derivative of `x ↦ (f x : ℂ)`. -/
theorem fourier_iterDirDerivR {f : R3 → ℝ} {m : ℕ} (hf : ContDiff ℝ m f) {R : ℝ}
    (hsupp : Function.support f ⊆ closedBall (0 : R3) R) (v : R3) {j : ℕ} (hj : j ≤ m)
    (ξ : R3) :
    𝓕 (fun x => ((iterDirDerivR v j f x : ℝ) : ℂ)) ξ =
      (2 * Real.pi * Complex.I * (inner ℝ ξ v : ℂ)) ^ j *
        𝓕 (fun x => ((f x : ℝ) : ℂ)) ξ := by
  induction j with
  | zero => simp [iterDirDerivR]
  | succ j ih =>
    have hj_lt : j < m := Nat.lt_of_succ_le hj
    have hprev_c1 : ContDiff ℝ (1 : ℕ) (iterDirDerivR v j f) :=
      contDiff_iterDirDerivR hf v (by omega)
    have hprev_supp : Function.support (iterDirDerivR v j f) ⊆ closedBall (0 : R3) R :=
      support_iterDirDerivR_subset isClosed_closedBall hsupp v j
    let h : R3 → ℂ := fun x => ((iterDirDerivR v j f x : ℝ) : ℂ)
    have hh_c1 : ContDiff ℝ (1 : ℕ) h := Complex.ofRealCLM.contDiff.comp hprev_c1
    have hh_diff : Differentiable ℝ h := hh_c1.differentiable (by norm_num)
    have hh_supp : Function.support h ⊆ closedBall (0 : R3) R := fun x hx =>
      hprev_supp fun h0 => hx (by simp [h, h0])
    have hh_int : Integrable h volume :=
      integrable_of_continuous_support_closedBall hh_c1.continuous hh_supp
    have hh'_supp : Function.support (fderiv ℝ h) ⊆ closedBall (0 : R3) R := by
      intro x hx
      by_contra hxR
      apply hx
      have hz : h =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hxR] with y hy
        exact Function.notMem_support.mp fun hyh => hy (hh_supp hyh)
      rw [hz.fderiv_eq, fderiv_const_apply]
    have hh'_cont : Continuous (fderiv ℝ h) := hh_c1.continuous_fderiv (by norm_num)
    have hh'_int : Integrable (fderiv ℝ h) volume :=
      integrable_of_continuous_support_closedBall hh'_cont hh'_supp
    have hstep_eq : (fun x => ((iterDirDerivR v (j + 1) f x : ℝ) : ℂ)) =
        (fun x => fderiv ℝ h x v) := by
      funext x
      have hd : DifferentiableAt ℝ (iterDirDerivR v j f) x :=
        (hprev_c1.differentiable (by norm_num)) x
      exact (fderiv_ofReal_comp hd).symm
    rw [hstep_eq, fourier_fderiv_apply hh_int hh_diff hh'_int v ξ, ih hj_lt.le, pow_succ']
    ring

/-- Pointwise coordinate inequality in `ℝ³`: `‖ξ‖^(2m) ≤ 3^m * ∑ i, (ξ i)^(2m)`. -/
theorem norm_pow_two_mul_le_sum_coord {m : ℕ} (ξ : R3) :
    ‖ξ‖ ^ (2 * m) ≤ (3 : ℝ) ^ m * ∑ i : Fin 3, (ξ i) ^ (2 * m) := by
  have hsq : ‖ξ‖ ^ 2 = ∑ i : Fin 3, (ξ i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hmax : ∃ i₀ : Fin 3, ∀ i : Fin 3, (ξ i) ^ 2 ≤ (ξ i₀) ^ 2 := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
      (fun i => (ξ i) ^ 2) ⟨0, Finset.mem_univ 0⟩
    exact ⟨i₀, fun i => hi₀ i (Finset.mem_univ i)⟩
  obtain ⟨i₀, hi₀⟩ := hmax
  have hsum_le : ∑ i : Fin 3, (ξ i) ^ 2 ≤ 3 * (ξ i₀) ^ 2 := by
    calc ∑ i : Fin 3, (ξ i) ^ 2
        ≤ ∑ _i : Fin 3, (ξ i₀) ^ 2 := Finset.sum_le_sum fun i _ => hi₀ i
      _ = 3 * (ξ i₀) ^ 2 := by simp
  have hpow : (‖ξ‖ ^ 2) ^ m ≤ (3 * (ξ i₀) ^ 2) ^ m := by
    rw [hsq]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => sq_nonneg _) hsum_le m
  have hsingle : (ξ i₀) ^ (2 * m) ≤ ∑ i : Fin 3, (ξ i) ^ (2 * m) :=
    Finset.single_le_sum (f := fun i => (ξ i) ^ (2 * m))
      (fun i _ => by rw [pow_mul]; positivity) (Finset.mem_univ i₀)
  calc ‖ξ‖ ^ (2 * m)
      = (‖ξ‖ ^ 2) ^ m := by rw [← pow_mul]
    _ ≤ (3 * (ξ i₀) ^ 2) ^ m := hpow
    _ = (3 : ℝ) ^ m * (ξ i₀) ^ (2 * m) := by rw [mul_pow, ← pow_mul]
    _ ≤ (3 : ℝ) ^ m * ∑ i : Fin 3, (ξ i) ^ (2 * m) :=
        mul_le_mul_of_nonneg_left hsingle (by positivity)

/-- Pointwise Sobolev weight bound: for `0 ≤ α ≤ m` and `r ≥ 0`, `r^(2α) ≤ 1 + r^(2m)`. -/
private theorem rpow_two_mul_le_one_add_pow {r α : ℝ} {m : ℕ} (hr : 0 ≤ r) (hα0 : 0 ≤ α)
    (hαm : α ≤ (m : ℝ)) : r ^ (2 * α) ≤ 1 + r ^ (2 * m) := by
  rcases le_or_gt r 1 with hr1 | hr1
  · have h1 : r ^ (2 * α) ≤ 1 := Real.rpow_le_one hr hr1 (by linarith)
    have h2 : 0 ≤ r ^ (2 * m) := pow_nonneg hr _
    linarith
  · have h1 : r ^ (2 * α) ≤ r ^ ((2 * m : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hr1.le (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    linarith

/-- **Elementary Sobolev norm bound** for any `Cᵐ` function supported in `closedBall 0 R` with
derivatives of order `≤ m` bounded by `M` (valid uniformly for every `0 ≤ α ≤ m`). -/
def elemSobolevOfSmooth3D (R : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  Real.sqrt (ballVol R * (1 + (3 : ℝ) ^ (m + 1) / (2 * Real.pi) ^ (2 * m))) * M

theorem elemSobolevOfSmooth3D_nonneg {R : ℝ} (_hR : 0 ≤ R) (m : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ elemSobolevOfSmooth3D R m M := by
  unfold elemSobolevOfSmooth3D
  exact mul_nonneg (Real.sqrt_nonneg _) hM

theorem elemSobolevOfSmooth3D_pos {R : ℝ} (hR : 0 < R) (m : ℕ) {M : ℝ} (hM : 0 < M) :
    0 < elemSobolevOfSmooth3D R m M := by
  have hπ := Real.pi_pos
  have hB := ballVol_pos hR
  unfold elemSobolevOfSmooth3D
  positivity

theorem elemSobolevOfSmooth3D_sq {R : ℝ} (hR : 0 ≤ R) (m : ℕ) (M : ℝ) :
    elemSobolevOfSmooth3D R m M ^ 2 =
      ballVol R * (1 + (3 : ℝ) ^ (m + 1) / (2 * Real.pi) ^ (2 * m)) * M ^ 2 := by
  have hπ := Real.pi_pos
  have hB := ballVol_nonneg hR
  unfold elemSobolevOfSmooth3D
  rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- `ballVol R` equals `(volume : Measure R3).real (closedBall 0 R)`. -/
private theorem volume_real_closedBall_eq_ballVol {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure R3).real (closedBall (0 : R3) R) = ballVol R := by
  rw [Measure.real, volume_closedBall_R3 0 hR,
    ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity)]
  unfold ballVol; ring

/-- **Core `Cᵐ_c(X) ↪ H^α(ℝ³)` estimate:** every `η ∈ smoothClass X m M` satisfies
`HasSobolevBound α (elemSobolevOfSmooth3D R m M) (contrastExt X η)` for all `0 ≤ α ≤ m`. -/
theorem hasSobolevBound_of_mem_smoothClass {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {m : ℕ} {M α : ℝ} (_hM : 0 ≤ M)
    (hα0 : 0 ≤ α) (hαm : α ≤ (m : ℝ)) {η : LInfR3 X} (hη : η ∈ smoothClass X m M) :
    HasSobolevBound α (elemSobolevOfSmooth3D R m M) (contrastExt X η) := by
  have hπ := Real.pi_pos
  obtain ⟨f, hf, hsupp, hb, hηae⟩ := hη
  have hsuppR : Function.support f ⊆ closedBall (0 : R3) R := hsupp.trans hXsub
  let g : R3 → ℂ := fun x => ((f x : ℝ) : ℂ)
  have hcg : Continuous g := Complex.continuous_ofReal.comp hf.continuous
  have hgsupp : Function.support g ⊆ closedBall (0 : R3) R := fun x hx =>
    hsuppR fun h0 => hx (by simp [g, h0])
  have hg1 : Integrable g volume := integrable_of_continuous_support_closedBall hcg hgsupp
  have hg2 : MemLp g 2 volume := memLp_two_of_continuous_support_closedBall hcg hgsupp
  have hae_ext : contrastExt X η =ᵐ[volume] g := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hX] at hηae
    filter_upwards [hηae] with x hx
    simp only [contrastExt, g]
    by_cases hxX : x ∈ X
    · rw [Set.indicator_of_mem hxX, hx hxX]
    · rw [Set.indicator_of_notMem hxX]
      have hf0 : f x = 0 := Function.notMem_support.mp fun hs => hxX (hsupp hs)
      simp [hf0]
  have hF_eq : ∀ ξ : R3, 𝓕 (contrastExt X η) ξ = 𝓕 g ξ :=
    fun ξ => Real.fourier_congr_ae hae_ext ξ
  have hL2_bd : ∀ (h : R3 → ℝ), Continuous h → Function.support h ⊆ closedBall (0 : R3) R →
      (∀ x, |h x| ≤ M) → ∫ x : R3, ‖((h x : ℝ) : ℂ)‖ ^ 2 ≤ ballVol R * M ^ 2 := by
    intro h hc hs hbd
    have h1 : Integrable (fun x : R3 => ‖((h x : ℝ) : ℂ)‖ ^ 2) volume :=
      (memLp_two_of_continuous_support_closedBall (Complex.continuous_ofReal.comp hc)
        (fun x hx => hs fun h0 => hx (by simp [h0]))).integrable_norm_pow two_ne_zero
    have h2 : ∫ x : R3, ‖((h x : ℝ) : ℂ)‖ ^ 2 =
        ∫ x in closedBall (0 : R3) R, ‖((h x : ℝ) : ℂ)‖ ^ 2 := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      have : h x = 0 := Function.notMem_support.mp fun hsm => hx (hs hsm)
      simp [this]
    rw [h2]
    calc ∫ x in closedBall (0 : R3) R, ‖((h x : ℝ) : ℂ)‖ ^ 2
        ≤ ∫ _x in closedBall (0 : R3) R, M ^ 2 :=
          setIntegral_mono_on h1.integrableOn (integrableOn_const measure_closedBall_lt_top.ne)
            measurableSet_closedBall fun x _ => by
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2
      _ = ballVol R * M ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, volume_real_closedBall_eq_ballVol hR.le]
  -- `L²` bound on `𝓕 g`
  have hF0_int : Integrable (fun ξ : R3 => ‖𝓕 g ξ‖ ^ 2) volume :=
    (memLp_two_fourier hg1 hg2).integrable_norm_pow two_ne_zero
  have hF0_bd : ∫ ξ : R3, ‖𝓕 g ξ‖ ^ 2 ≤ ballVol R * M ^ 2 := by
    rw [integral_norm_sq_fourier_eq hg1 hg2]
    exact hL2_bd f hf.continuous hsuppR (fun x => by
      have := hb 0 (Nat.zero_le m) x
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this)
  -- Coordinate `m`-th derivative `L²` bounds
  have hcoord : ∀ i : Fin 3,
      Integrable (fun ξ : R3 => (ξ i) ^ (2 * m) * ‖𝓕 g ξ‖ ^ 2) volume ∧
      ∫ ξ : R3, (ξ i) ^ (2 * m) * ‖𝓕 g ξ‖ ^ 2 ≤
        ballVol R * M ^ 2 / (2 * Real.pi) ^ (2 * m) := by
    intro i
    let e : R3 := EuclideanSpace.single i 1
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    let hi : R3 → ℝ := iterDirDerivR e m f
    have hhi_c : Continuous hi :=
      (contDiff_iterDirDerivR hf e (k := 0) (j := m) (by omega)).continuous
    have hhi_s : Function.support hi ⊆ closedBall (0 : R3) R :=
      support_iterDirDerivR_subset isClosed_closedBall hsuppR e m
    have hhi_bd : ∀ x, |hi x| ≤ M := abs_iterDirDerivR_le hf hb he le_rfl
    let gi : R3 → ℂ := fun x => ((hi x : ℝ) : ℂ)
    have hgi_c : Continuous gi := Complex.continuous_ofReal.comp hhi_c
    have hgi_s : Function.support gi ⊆ closedBall (0 : R3) R := fun x hx =>
      hhi_s fun h0 => hx (by simp [gi, h0])
    have hgi1 : Integrable gi volume := integrable_of_continuous_support_closedBall hgi_c hgi_s
    have hgi2 : MemLp gi 2 volume := memLp_two_of_continuous_support_closedBall hgi_c hgi_s
    have hF_norm : ∀ ξ : R3,
        ‖𝓕 gi ξ‖ ^ 2 = (2 * Real.pi) ^ (2 * m) * ((ξ i) ^ (2 * m) * ‖𝓕 g ξ‖ ^ 2) := by
      intro ξ
      rw [fourier_iterDirDerivR hf hsuppR e le_rfl ξ]
      have hinn : inner ℝ ξ e = ξ i := by
        simp [e, EuclideanSpace.inner_single_right]
      rw [hinn, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg hπ.le, Real.norm_eq_abs, mul_one, mul_pow, mul_pow, mul_pow,
        ← pow_mul, ← pow_mul, mul_comm m 2]
      have habs : |ξ i| ^ (2 * m) = (ξ i) ^ (2 * m) := by
        rw [pow_mul, pow_mul, sq_abs]
      rw [habs]
      change (2 * Real.pi) ^ (2 * m) * (ξ i) ^ (2 * m) * ‖𝓕 g ξ‖ ^ 2 = _
      ring
    have hFgi_int : Integrable (fun ξ : R3 => ‖𝓕 gi ξ‖ ^ 2) volume :=
      (memLp_two_fourier hgi1 hgi2).integrable_norm_pow two_ne_zero
    have hc_pos : (0 : ℝ) < (2 * Real.pi) ^ (2 * m) := by positivity
    have hfun : (fun ξ : R3 => (ξ i) ^ (2 * m) * ‖𝓕 g ξ‖ ^ 2) =
        fun ξ : R3 => ((2 * Real.pi) ^ (2 * m))⁻¹ * ‖𝓕 gi ξ‖ ^ 2 := by
      funext ξ; rw [hF_norm ξ]; field_simp
    refine ⟨hfun ▸ hFgi_int.const_mul _, ?_⟩
    rw [hfun, integral_const_mul, integral_norm_sq_fourier_eq hgi1 hgi2]
    calc ((2 * Real.pi) ^ (2 * m))⁻¹ * ∫ x : R3, ‖gi x‖ ^ 2
        ≤ ((2 * Real.pi) ^ (2 * m))⁻¹ * (ballVol R * M ^ 2) :=
          mul_le_mul_of_nonneg_left (hL2_bd hi hhi_c hhi_s hhi_bd) (by positivity)
      _ = ballVol R * M ^ 2 / (2 * Real.pi) ^ (2 * m) := by ring
  -- Combine `0` and `m` bounds into the dominating integrable function for all `0 ≤ α ≤ m`
  let dom : R3 → ℝ := fun ξ =>
    ‖𝓕 g ξ‖ ^ 2 + (3 : ℝ) ^ m * ∑ i : Fin 3, (ξ i) ^ (2 * m) * ‖𝓕 g ξ‖ ^ 2
  have hsum_int : Integrable (fun ξ : R3 => ∑ i : Fin 3, (ξ i) ^ (2 * m) * ‖𝓕 g ξ‖ ^ 2) volume :=
    integrable_finsetSum _ fun i _ => (hcoord i).1
  have hdom_int : Integrable dom volume := hF0_int.add (hsum_int.const_mul _)
  have hpt : ∀ ξ : R3, ‖ξ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ξ‖ ^ 2 ≤ dom ξ := fun ξ => by
    rw [hF_eq ξ]
    have h1 := rpow_two_mul_le_one_add_pow (norm_nonneg ξ) hα0 hαm
    have h2 := norm_pow_two_mul_le_sum_coord (m := m) ξ
    calc ‖ξ‖ ^ (2 * α) * ‖𝓕 g ξ‖ ^ 2
        ≤ (1 + ‖ξ‖ ^ (2 * m)) * ‖𝓕 g ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ ≤ (1 + (3 : ℝ) ^ m * ∑ i : Fin 3, (ξ i) ^ (2 * m)) * ‖𝓕 g ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl h2) (sq_nonneg _)
      _ = dom ξ := by simp only [dom, add_mul, one_mul, mul_assoc, Finset.sum_mul]
  have hmeas : AEStronglyMeasurable
      (fun ξ : R3 => ‖ξ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ξ‖ ^ 2) volume := by
    have hfun : (fun ξ : R3 => ‖ξ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ξ‖ ^ 2) =
        fun ξ : R3 => ‖ξ‖ ^ (2 * α) * ‖𝓕 g ξ‖ ^ 2 := by
      funext ξ; rw [hF_eq ξ]
    rw [hfun]
    exact (measurable_norm.pow_const _).aestronglyMeasurable.mul
      ((memLp_two_fourier hg1 hg2).aestronglyMeasurable.norm.pow 2)
  have hint : Integrable (fun ξ : R3 => ‖ξ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ξ‖ ^ 2) volume :=
    hdom_int.mono' hmeas (ae_of_all _ fun ξ => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt ξ)
  refine ⟨hint, ?_⟩
  have hsum_bd : ∫ ξ : R3, ∑ i : Fin 3, (ξ i) ^ (2 * m) * ‖𝓕 g ξ‖ ^ 2 ≤
      3 * (ballVol R * M ^ 2 / (2 * Real.pi) ^ (2 * m)) := by
    rw [integral_finsetSum _ fun i _ => (hcoord i).1]
    calc ∑ i : Fin 3, ∫ ξ : R3, (ξ i) ^ (2 * m) * ‖𝓕 g ξ‖ ^ 2
        ≤ ∑ _i : Fin 3, (ballVol R * M ^ 2 / (2 * Real.pi) ^ (2 * m)) :=
          Finset.sum_le_sum fun i _ => (hcoord i).2
      _ = 3 * (ballVol R * M ^ 2 / (2 * Real.pi) ^ (2 * m)) := by simp
  calc ∫ ξ : R3, ‖ξ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ξ‖ ^ 2
      ≤ ∫ ξ : R3, dom ξ := integral_mono hint hdom_int hpt
    _ = (∫ ξ : R3, ‖𝓕 g ξ‖ ^ 2) +
          (3 : ℝ) ^ m * ∫ ξ : R3, ∑ i : Fin 3, (ξ i) ^ (2 * m) * ‖𝓕 g ξ‖ ^ 2 := by
        simp only [dom]
        rw [integral_add hF0_int (hsum_int.const_mul _), integral_const_mul]
    _ ≤ ballVol R * M ^ 2 +
          (3 : ℝ) ^ m * (3 * (ballVol R * M ^ 2 / (2 * Real.pi) ^ (2 * m))) :=
        add_le_add hF0_bd (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
    _ = elemSobolevOfSmooth3D R m M ^ 2 := by
        rw [elemSobolevOfSmooth3D_sq hR.le m M, pow_succ]
        ring

/-- **Space inclusion `smoothClass X m M ⊆ InSobolevClass3D X M α S_H`:** valid for every
`0 ≤ α ≤ m` and every `S_H ≥ elemSobolevOfSmooth3D R m M`. -/
theorem smoothClass_subset_inSobolevClass3D {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {m : ℕ} {M α S_H : ℝ} (hM : 0 ≤ M)
    (hα0 : 0 ≤ α) (hαm : α ≤ (m : ℝ)) (hSH : elemSobolevOfSmooth3D R m M ≤ S_H) :
    smoothClass X m M ⊆ {η | InSobolevClass3D X M α S_H η} := by
  intro η hη
  have hpass := smoothClass_subset_passiveBall hXsub m hM hη
  have hsob := hasSobolevBound_of_mem_smoothClass hX hR hXsub hM hα0 hαm hη
  have hS0 : 0 ≤ elemSobolevOfSmooth3D R m M := elemSobolevOfSmooth3D_nonneg hR.le m hM
  refine ⟨hpass.1, hpass.2, hsob.1, hsob.2.trans ?_⟩
  exact pow_le_pow_left₀ hS0 hSH 2

/-- Convenience specialization: every `η ∈ smoothClass X m M` lies in `InSobolevClass3D` at its
canonical Sobolev radius `elemSobolevOfSmooth3D R m M`. -/
theorem mem_inSobolevClass3D_of_mem_smoothClass {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {m : ℕ} {M α : ℝ} (hM : 0 ≤ M)
    (hα0 : 0 ≤ α) (hαm : α ≤ (m : ℝ)) {η : LInfR3 X} (hη : η ∈ smoothClass X m M) :
    InSobolevClass3D X M α (elemSobolevOfSmooth3D R m M) η :=
  smoothClass_subset_inSobolevClass3D hX hR hXsub hM hα0 hαm le_rfl hη

end SobolevEmbedding

/-! ### Section 2: matched-space `H^α` Mandache lower bounds & two-sided `log (1/δ)` brackets -/

section MatchedSpace

/-- **Exact `L²` norm isometry:** the `L²(ℝ³)` norm of `contrastExt X (η₁ - η₂)` equals the
`L²(X)` norm `‖toL2 hXsub η₁ - toL2 hXsub η₂‖`. -/
theorem norm_contrastExt_toLp_eq_norm_toL2 {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ =
      ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ := by
  have hsq :
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ^ 2 =
        ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ ^ 2 := by
    rw [norm_toLp_sq_eq_integral (memLp_two_contrastExt hX hR hXsub (η₁ - η₂)), norm_sq_L2X]
    have hfun : (fun x : R3 => ‖contrastExt X (η₁ - η₂) x‖ ^ 2) =
        X.indicator (fun x => ‖((η₁ - η₂ : LInfR3 X) : R3 → ℂ) x‖ ^ 2) := by
      funext x
      simp only [contrastExt]
      by_cases hx : x ∈ X <;> simp [hx]
    rw [hfun, integral_indicator hX]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub η₁ η₂, Lp.coeFn_sub (toL2 hXsub η₁) (toL2 hXsub η₂),
      toL2_ae hXsub η₁, toL2_ae hXsub η₂] with x h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4]
  nlinarith [norm_nonneg ((memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp
      (contrastExt X (η₁ - η₂))),
    norm_nonneg (toL2 hXsub η₁ - toL2 hXsub η₂)]

/-- Elementary scale factor for converting `log (2 * (2 * elemTailConst3D k R M) * e / δ)` to
`2 * log (1/δ)`. -/
def elemNlLogScale3D (k R M : ℝ) : ℝ :=
  max 1 (2 * (2 * elemTailConst3D k R M) * Real.exp 1)

/-- Elementary `log (1/δ)` noise threshold for the matched-space lower bound. -/
def elemNlNoiseThresholdInv3D (k R M : ℝ) : ℝ :=
  min (elemNlNoiseThreshold3D k R M) ((elemNlLogScale3D k R M)⁻¹ / 2)

/-- Elementary leading constant for the matched-space `log (1/δ)` lower bound. -/
def elemNlLogConstInv3D (k R ρ : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  elemNlLogConst3D k R ρ m M * (2 : ℝ) ^ (-((m : ℝ) * 7 / 3))

theorem elemNlLogScale3D_pos (k R M : ℝ) : 0 < elemNlLogScale3D k R M :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem elemNlNoiseThresholdInv3D_pos {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 < M) :
    0 < elemNlNoiseThresholdInv3D k R M :=
  lt_min (elemNlNoiseThreshold3D_pos hk hR hM)
    (half_pos (inv_pos.mpr (elemNlLogScale3D_pos k R M)))

theorem elemNlLogConstInv3D_pos {k R ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) (M : ℝ) :
    0 < elemNlLogConstInv3D k R ρ m M :=
  mul_pos (elemNlLogConst3D_pos hρ m M) (Real.rpow_pos_of_pos two_pos _)

/-- **Log comparison:** for `0 < δ ≤ (elemNlLogScale3D k R M)⁻¹ / 2`,
`log (2 * (2 * elemTailConst3D k R M) * e / δ) ≤ 2 * log (1/δ)`. -/
theorem log_elemTail_div_le_two_mul_log_inv {k R M δ : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 < M)
    (hδ0 : 0 < δ) (hδs : δ ≤ (elemNlLogScale3D k R M)⁻¹ / 2) :
    Real.log (2 * (2 * elemTailConst3D k R M) * Real.exp 1 / δ) ≤ 2 * Real.log δ⁻¹ := by
  have hT := elemTailConst3D_pos hk hR hM
  have hCpos : 0 < 2 * (2 * elemTailConst3D k R M) * Real.exp 1 := by positivity
  have hSC : 2 * (2 * elemTailConst3D k R M) * Real.exp 1 ≤ elemNlLogScale3D k R M :=
    le_max_right _ _
  have hSpos := elemNlLogScale3D_pos k R M
  have hSle : elemNlLogScale3D k R M ≤ δ⁻¹ :=
    (le_inv_comm₀ hSpos hδ0).mpr (by linarith)
  have hlog_le : Real.log (2 * (2 * elemTailConst3D k R M) * Real.exp 1) ≤ Real.log δ⁻¹ :=
    Real.log_le_log hCpos (hSC.trans hSle)
  rw [div_eq_mul_inv, Real.log_mul hCpos.ne' (inv_pos.mpr hδ0).ne']
  linarith

/-- **Matched-space 3D nonlinear Mandache lower bound on `InSobolevClass3D X M α S_H`:**
for any `m ≥ 1`, `0 ≤ α ≤ m`, `M ≥ elemBumpConst3D m`, and `S_H ≥ elemSobolevOfSmooth3D R m M`,
there exist `δ`-indistinguishable contrasts `η₁, η₂ ∈ InSobolevClass3D X M α S_H` separated by
`Ω((log 1/δ)^{-7m/3})`, and every reconstruction map from any direction sets `C₁, C₂` errs by
at least half of that. -/
theorem matched_sobolev_mandache_lower_bound_3D {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hball : closedBall (0 : R3) ρ ⊆ X) {m : ℕ} (hm : 1 ≤ m)
    {M α S_H : ℝ} (hM : elemBumpConst3D m ≤ M) (hα0 : 0 ≤ α) (hαm : α ≤ (m : ℝ))
    (hSH : elemSobolevOfSmooth3D R m M ≤ S_H) {δ : ℝ} (hδ0 : 0 < δ)
    (hδle : δ ≤ elemNlNoiseThresholdInv3D k R M) :
    ∃ η₁ η₂ : LInfR3 X,
      InSobolevClass3D X M α S_H η₁ ∧ InSobolevClass3D X M α S_H η₂ ∧
      FarFieldClose3D k hX hR hXsub η₁ η₂ δ ∧
      elemNlLogConstInv3D k R ρ m M * (Real.log δ⁻¹) ^ (-((m : ℝ) * 7 / 3)) ≤
        ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ ∧
      ∀ (C₁ C₂ : Set R3) (ℛ : (C₁ → C₂ → ℂ) → L2X X),
        (elemNlLogConstInv3D k R ρ m M / 2) * (Real.log δ⁻¹) ^ (-((m : ℝ) * 7 / 3)) ≤
          max ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₁‖
            ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₂‖ := by
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_elemBumpConst3D m)).trans_le hM
  have hδ1 : δ ≤ elemNlNoiseThreshold3D k R M := hδle.trans (min_le_left _ _)
  have hδs : δ ≤ (elemNlLogScale3D k R M)⁻¹ / 2 := hδle.trans (min_le_right _ _)
  obtain ⟨η₁, h₁, η₂, h₂, hdata, hdist, hmin⟩ :=
    nonlinear_mandache_log_lower_bound_3D_closed_form hk hX hR hXsub hρ hρ1 hball hm hM hδ0 hδ1
  have hsub := smoothClass_subset_inSobolevClass3D hX hR hXsub hM0.le hα0 hαm hSH
  have hT := elemTailConst3D_pos hk hR hM0
  have hS1 : 1 ≤ elemNlLogScale3D k R M := le_max_left _ _
  have hδlt1 : δ < 1 := by
    have hinv : (elemNlLogScale3D k R M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
    linarith
  have hℓ : 0 < Real.log δ⁻¹ := log_inv_pos_of_lt_one hδ0 hδlt1
  have hlog_pos : 0 < Real.log (2 * (2 * elemTailConst3D k R M) * Real.exp 1 / δ) := by
    have hC4 : 0 < 2 * (2 * elemTailConst3D k R M) * Real.exp 1 := by positivity
    have hc1 : 0 < Real.log 2 / 8 := by have := Real.log_pos one_lt_two; positivity
    have hC3 : 0 < elemFFCoverConst3D k R M := elemFFCoverConst3D_pos k R M
    have harg : 0 < ((Real.log 2 / 8 / elemFFCoverConst3D k R M) *
        (max ((2 : ℕ) : ℝ) 1) ^ (3 : ℝ)) ^ (1 / (7 : ℝ)) := by positivity
    have hexp_lt : Real.exp (-(((Real.log 2 / 8 / elemFFCoverConst3D k R M) *
        (max ((2 : ℕ) : ℝ) 1) ^ (3 : ℝ)) ^ (1 / (7 : ℝ)))) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    have hlt : δ < 2 * (2 * elemTailConst3D k R M) * Real.exp 1 := by
      have h0 : elemNlNoiseThreshold3D k R M ≤
          2 * (2 * elemTailConst3D k R M) * Real.exp 1 *
            Real.exp (-(((Real.log 2 / 8 / elemFFCoverConst3D k R M) *
              (max ((2 : ℕ) : ℝ) 1) ^ (3 : ℝ)) ^ (1 / (7 : ℝ)))) := by
        unfold elemNlNoiseThreshold3D MandacheMetricEntropyOptimality.entropyNoiseThreshold
        exact min_le_right _ _
      exact (hδ1.trans h0).trans_lt (by nlinarith)
    exact Real.log_pos ((one_lt_div hδ0).mpr hlt)
  have hlog_le := log_elemTail_div_le_two_mul_log_inv hk hR hM0 hδ0 hδs
  have hrpow :
      (2 : ℝ) ^ (-((m : ℝ) * 7 / 3)) * (Real.log δ⁻¹) ^ (-((m : ℝ) * 7 / 3)) ≤
        (Real.log (2 * (2 * elemTailConst3D k R M) * Real.exp 1 / δ)) ^ (-((m : ℝ) * 7 / 3)) := by
    rw [← Real.mul_rpow two_pos.le hℓ.le]
    exact Real.rpow_le_rpow_of_nonpos hlog_pos hlog_le (neg_nonpos.mpr (by positivity))
  have hc0 : 0 < elemNlLogConst3D k R ρ m M := elemNlLogConst3D_pos hρ m M
  refine ⟨η₁, η₂, hsub h₁, hsub h₂, fun θ ω hθ hω => hdata ω θ hω hθ, ?_, fun C₁ C₂ ℛ => ?_⟩
  · calc elemNlLogConstInv3D k R ρ m M * (Real.log δ⁻¹) ^ (-((m : ℝ) * 7 / 3))
        = elemNlLogConst3D k R ρ m M *
            ((2 : ℝ) ^ (-((m : ℝ) * 7 / 3)) * (Real.log δ⁻¹) ^ (-((m : ℝ) * 7 / 3))) := by
          unfold elemNlLogConstInv3D; ring
      _ ≤ elemNlLogConst3D k R ρ m M *
            (Real.log (2 * (2 * elemTailConst3D k R M) * Real.exp 1 / δ)) ^
              (-((m : ℝ) * 7 / 3)) := mul_le_mul_of_nonneg_left hrpow hc0.le
      _ ≤ ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ := hdist
  · calc (elemNlLogConstInv3D k R ρ m M / 2) * (Real.log δ⁻¹) ^ (-((m : ℝ) * 7 / 3))
        = (elemNlLogConst3D k R ρ m M / 2) *
            ((2 : ℝ) ^ (-((m : ℝ) * 7 / 3)) * (Real.log δ⁻¹) ^ (-((m : ℝ) * 7 / 3))) := by
          unfold elemNlLogConstInv3D; ring
      _ ≤ (elemNlLogConst3D k R ρ m M / 2) *
            (Real.log (2 * (2 * elemTailConst3D k R M) * Real.exp 1 / δ)) ^
              (-((m : ℝ) * 7 / 3)) := mul_le_mul_of_nonneg_left hrpow (half_pos hc0).le
      _ ≤ _ := hmin C₁ C₂ ℛ

/-- **Matched-space two-sided `log (1/δ)` bracket (full aperture `S² × S²`):**
on the **exact same** Sobolev space `InSobolevClass3D X M α S_H`, the **exact same** `L²(X)` norm,
and the **exact same** modulus `log (1/δ)`. -/
theorem matched_sobolev_two_sided_log_bracket_3D {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {L : ℝ} (hRL : 2 * R < L) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hball : closedBall (0 : R3) ρ ⊆ X) {m : ℕ} (hm : 1 ≤ m) {M α S_H γ : ℝ}
    (hM : elemBumpConst3D m ≤ M) (hα : 0 < α) (hαm : α ≤ (m : ℝ))
    (hSH : elemSobolevOfSmooth3D R m M ≤ S_H) (hγ : 0 < γ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδle : δ ≤ min (elemFullNoiseLevel3D k R L M α γ) (elemNlNoiseThresholdInv3D k R M)) :
    (∀ η₁ η₂ : LInfR3 X, InSobolevClass3D X M α S_H η₁ → InSobolevClass3D X M α S_H η₂ →
      FarFieldClose3D k hX hR hXsub η₁ η₂ δ →
      ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ ≤
        fullConst3D k R L M S_H α γ * (Real.log δ⁻¹) ^ (-rateExponent α γ)) ∧
    (∃ η₁ η₂ : LInfR3 X,
      InSobolevClass3D X M α S_H η₁ ∧ InSobolevClass3D X M α S_H η₂ ∧
      FarFieldClose3D k hX hR hXsub η₁ η₂ δ ∧
      elemNlLogConstInv3D k R ρ m M * (Real.log δ⁻¹) ^ (-((m : ℝ) * 7 / 3)) ≤
        ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ ∧
      ∀ (C₁ C₂ : Set R3) (ℛ : (C₁ → C₂ → ℂ) → L2X X),
        (elemNlLogConstInv3D k R ρ m M / 2) * (Real.log δ⁻¹) ^ (-((m : ℝ) * 7 / 3)) ≤
          max ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₁‖
            ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₂‖) := by
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_elemBumpConst3D m)).trans_le hM
  have hSH0 : 0 ≤ S_H := (elemSobolevOfSmooth3D_nonneg hR.le m hM0.le).trans hSH
  refine ⟨fun η₁ η₂ h₁ h₂ hdata => ?_,
    matched_sobolev_mandache_lower_bound_3D hk hX hR hXsub hρ hρ1 hball hm hM hα.le hαm hSH hδ0
      (hδle.trans (min_le_right _ _))⟩
  rw [← norm_contrastExt_toLp_eq_norm_toL2 hX hR hXsub η₁ η₂]
  exact norm_sub_le_log_full3D_elementary hk hX hR hXsub hRL hα hSH0 hγ h₁ h₂ hδ0
    (hδle.trans (min_le_left _ _)) hdata

/-- **Matched-space two-sided `log (1/δ)` bracket (two open caps):**
on the **exact same** Sobolev space `InSobolevClass3D X M α S_H` and `L²(X)` norm. -/
theorem matched_sobolev_caps_two_sided_log_bracket_3D {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {L : ℝ} (hRL : 2 * R < L) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hball : closedBall (0 : R3) ρ ⊆ X) {m : ℕ} (hm : 1 ≤ m) {M α S_H γ : ℝ}
    (hM : elemBumpConst3D m ≤ M) (hα : 0 < α) (hαm : α ≤ (m : ℝ))
    (hSH : elemSobolevOfSmooth3D R m M ≤ S_H) (hγ : 0 < γ) {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1)
    (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ0 : 0 < δ)
    (hδle : δ ≤ min (elemCapsNoiseLevel3D k R L M α γ ε₁ ε₂)
      (elemNlNoiseThresholdInv3D k R M)) :
    (∀ η₁ η₂ : LInfR3 X, InSobolevClass3D X M α S_H η₁ → InSobolevClass3D X M α S_H η₂ →
      CapFarFieldClose3D k hX hR hXsub p₁ p₂ ε₁ ε₂ η₁ η₂ δ →
      ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ ≤
        elemCapsConst3D k R L M S_H α γ ε₁ ε₂ * (Real.log δ⁻¹) ^ (-rateExponent α γ)) ∧
    (∃ η₁ η₂ : LInfR3 X,
      InSobolevClass3D X M α S_H η₁ ∧ InSobolevClass3D X M α S_H η₂ ∧
      CapFarFieldClose3D k hX hR hXsub p₁ p₂ ε₁ ε₂ η₁ η₂ δ ∧
      elemNlLogConstInv3D k R ρ m M * (Real.log δ⁻¹) ^ (-((m : ℝ) * 7 / 3)) ≤
        ‖toL2 hXsub η₁ - toL2 hXsub η₂‖) := by
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_elemBumpConst3D m)).trans_le hM
  have hSH0 : 0 ≤ S_H := (elemSobolevOfSmooth3D_nonneg hR.le m hM0.le).trans hSH
  constructor
  · intro η₁ η₂ h₁ h₂ hcap
    rw [← norm_contrastExt_toLp_eq_norm_toL2 hX hR hXsub η₁ η₂]
    exact norm_sub_le_log_caps3D_elementary hk hX hR hXsub hRL hα hSH0 hγ h₁ h₂ hq₁ hq₂ hε₁ hε₂
      hδ0 (hδle.trans (min_le_left _ _)) hcap
  · obtain ⟨η₁, η₂, h₁, h₂, hfull, hdist, -⟩ :=
      matched_sobolev_mandache_lower_bound_3D hk hX hR hXsub hρ hρ1 hball hm hM hα.le hαm hSH hδ0
        (hδle.trans (min_le_right _ _))
    exact ⟨η₁, η₂, h₁, h₂, fun ω θ hω hθ _ _ => hfull θ ω hθ hω, hdist⟩

/-- **No Hölder stability on `InSobolevClass3D X M α S_H` from any direction sets `C₁, C₂`.** -/
theorem matched_sobolev_no_holder_3D {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hball : closedBall (0 : R3) ρ ⊆ X) {m : ℕ} (hm : 1 ≤ m) {M α S_H : ℝ}
    (hM : elemBumpConst3D m ≤ M) (hα0 : 0 ≤ α) (hαm : α ≤ (m : ℝ))
    (hSH : elemSobolevOfSmooth3D R m M ≤ S_H) (C₁ C₂ : Set R3) (hC₁ : C₁ ⊆ sphere (0 : R3) 1)
    (hC₂ : C₂ ⊆ sphere (0 : R3) 1) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) :
    ¬ ∀ η₁ η₂ : LInfR3 X, InSobolevClass3D X M α S_H η₁ → InSobolevClass3D X M α S_H η₂ →
      ∀ δ : ℝ, 0 ≤ δ →
      (∀ ω ∈ C₁, ∀ θ ∈ C₂,
        ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) →
      ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ ≤ C * δ ^ γ := by
  intro hhol
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_elemBumpConst3D m)).trans_le hM
  have hsub := smoothClass_subset_inSobolevClass3D hX hR hXsub hM0.le hα0 hαm hSH
  exact nonlinear_no_holder_from_directions_3D_closed_form hk hX hR hXsub hρ hρ1 hball hm hM
    C₁ C₂ hC₁ hC₂ hC hγ fun η₁ h₁ η₂ h₂ δ hδ hdata =>
      hhol η₁ η₂ (hsub h₁) (hsub h₂) δ hδ hdata

/-- **No reconstruction map has a Hölder rate on `InSobolevClass3D X M α S_H` from any direction
sets `C₁, C₂`.** -/
theorem matched_sobolev_no_holder_reconstruction_3D {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hball : closedBall (0 : R3) ρ ⊆ X) {m : ℕ} (hm : 1 ≤ m)
    {M α S_H : ℝ} (hM : elemBumpConst3D m ≤ M) (hα0 : 0 ≤ α) (hαm : α ≤ (m : ℝ))
    (hSH : elemSobolevOfSmooth3D R m M ≤ S_H) (C₁ C₂ : Set R3) (hC₁ : C₁ ⊆ sphere (0 : R3) 1)
    (hC₂ : C₂ ⊆ sphere (0 : R3) 1) (ℛ : (C₁ → C₂ → ℂ) → L2X X) {C γ : ℝ} (hC : 0 ≤ C)
    (hγ : 0 < γ) :
    ¬ ∀ η₁ η₂ : LInfR3 X, InSobolevClass3D X M α S_H η₁ → InSobolevClass3D X M α S_H η₂ →
      ∀ δ : ℝ, 0 ≤ δ →
      (∀ ω ∈ C₁, ∀ θ ∈ C₂,
        ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) →
      max ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₁‖
        ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₂‖ ≤ C * δ ^ γ := by
  intro hhol
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_elemBumpConst3D m)).trans_le hM
  have hsub := smoothClass_subset_inSobolevClass3D hX hR hXsub hM0.le hα0 hαm hSH
  exact nonlinear_no_holder_reconstruction_3D_closed_form hk hX hR hXsub hρ hρ1 hball hm hM
    C₁ C₂ hC₁ hC₂ ℛ hC hγ fun η₁ h₁ η₂ h₂ δ hδ hdata =>
      hhol η₁ η₂ (hsub h₁) (hsub h₂) δ hδ hdata

end MatchedSpace

/-! ### Section 3: explicit `γ(ε)` achieving `2α/(2α+3)` and strict exponent bracket -/

section Exponents

/-- Explicit spectral-cut slack `γ(α, ε) = min 1 (ε (2α + 3) / (6α))` achieving
`rateExponent α γ ≥ 2α/(2α+3) - ε`. -/
def gammaForEps (α ε : ℝ) : ℝ := min 1 (ε * (2 * α + 3) / (6 * α))

theorem gammaForEps_pos {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) : 0 < gammaForEps α ε :=
  lt_min zero_lt_one (by positivity)

theorem gammaForEps_le_one (α ε : ℝ) : gammaForEps α ε ≤ 1 := min_le_left _ _

theorem rateExponent_lt_ceiling {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    rateExponent α γ < 2 * α / (2 * α + 3) := by
  unfold rateExponent
  have hc : 0 < 2 * α / (2 * α + 3) := by positivity
  have h1 : 1 / (1 + γ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h0 : 0 < 1 / (1 + γ) := by positivity
  have hsq : (1 / (1 + γ)) ^ 2 < 1 := by nlinarith
  nlinarith

/-- **Explicit attainment of the `2α/(2α+3)` exponent ceiling.** -/
theorem ceiling_sub_eps_le_rateExponent_gammaForEps {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    2 * α / (2 * α + 3) - ε ≤ rateExponent α (gammaForEps α ε) := by
  set γ := gammaForEps α ε with hγdef
  have hγ0 : 0 < γ := gammaForEps_pos hα hε
  have hγ1 : γ ≤ 1 := gammaForEps_le_one α ε
  have hγe : γ ≤ ε * (2 * α + 3) / (6 * α) := min_le_right _ _
  have hc0 : 0 < 2 * α / (2 * α + 3) := by positivity
  have hden : 1 ≤ (1 + γ) ^ 2 := by nlinarith
  have hfrac : 1 - (1 / (1 + γ)) ^ 2 ≤ 3 * γ := by
    have heq : 1 - (1 / (1 + γ)) ^ 2 = (2 * γ + γ ^ 2) / (1 + γ) ^ 2 := by
      field_simp; ring
    rw [heq, div_le_iff₀ (by positivity)]
    nlinarith
  have hmul : 2 * α / (2 * α + 3) * (1 - (1 / (1 + γ)) ^ 2) ≤ ε := by
    calc 2 * α / (2 * α + 3) * (1 - (1 / (1 + γ)) ^ 2)
        ≤ 2 * α / (2 * α + 3) * (3 * γ) := mul_le_mul_of_nonneg_left hfrac hc0.le
      _ ≤ 2 * α / (2 * α + 3) * (3 * (ε * (2 * α + 3) / (6 * α))) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0.le
      _ = ε := by field_simp; ring
  unfold rateExponent
  linarith

/-- As `γ → 0⁺`, `rateExponent α γ → 2α/(2α+3)`. -/
theorem tendsto_rateExponent_nhdsGT_zero_right (α : ℝ) :
    Tendsto (fun γ => rateExponent α γ) (𝓝[>] 0) (𝓝 (2 * α / (2 * α + 3))) := by
  have hc : ContinuousAt (fun γ => rateExponent α γ) 0 := by
    unfold rateExponent
    exact continuousAt_const.mul
      ((continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)).pow 2)
  have hv : rateExponent α 0 = 2 * α / (2 * α + 3) := by simp [rateExponent]
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [hv] at h

/-- **Strict exponent bracket** comparing the proved upper-bound exponent `rateExponent α γ`,
its `γ → 0⁺` ceiling `2α/(2α+3)`, and the matched-space Mandache lower-bound exponent
`7 ⌈α⌉₊ / 3`. -/
theorem matched_sobolev_exponent_bracket {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    0 < rateExponent α γ ∧
    rateExponent α γ < 2 * α / (2 * α + 3) ∧
    2 * α / (2 * α + 3) < (Nat.ceil α : ℝ) * 7 / 3 := by
  refine ⟨rateExponent_pos' hα hγ, rateExponent_lt_ceiling hα hγ, ?_⟩
  have h1 : α ≤ (Nat.ceil α : ℝ) := Nat.le_ceil α
  have h2 : 2 * α / (2 * α + 3) < 2 * α / 3 :=
    div_lt_div_of_pos_left (by positivity) (by norm_num) (by linarith)
  linarith

end Exponents

/-! ### Section 4: matched-space `H^α` Mandache 3D closed-form capstone -/

section Capstone

/-- **AH5 Capstone (`matched_space_mandache_3D_closed_form_capstone`):**
1. Elementary `Cᵐ_c(X) ↪ H^α(ℝ³)` embedding for all `0 ≤ α ≤ m` (`elemSobolevOfSmooth3D`).
2. Matched-space two-sided `log (1/δ)` bracket and minimax lower bound on
   `InSobolevClass3D X M α S_H` (full aperture and open caps) for the exact same `L²(X)` norm.
3. No Hölder stability and no Hölder reconstruction rate on `InSobolevClass3D X M α S_H` from any
   direction sets `C₁, C₂ ⊆ S²`.
4. Explicit `gammaForEps` achieving `2α/(2α+3) - ε`, `γ → 0⁺` limit, and strict exponent bracket
   `0 < rateExponent α γ < 2α/(2α+3) < 7 ⌈α⌉₊ / 3`. -/
theorem matched_space_mandache_3D_closed_form_capstone :
    (∀ {X : Set R3} (_hX : MeasurableSet X) {R : ℝ} (_hR : 0 < R)
      (_hXsub : X ⊆ closedBall (0 : R3) R) {m : ℕ} {M α : ℝ} (_hM : 0 ≤ M) (_hα0 : 0 ≤ α)
      (_hαm : α ≤ (m : ℝ)) {η : LInfR3 X},
      η ∈ smoothClass X m M → InSobolevClass3D X M α (elemSobolevOfSmooth3D R m M) η) ∧
    (∀ {X : Set R3} {k : ℝ} (_hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (_hRL : 2 * R < L) {ρ : ℝ} (_hρ : 0 < ρ)
      (_hρ1 : ρ ≤ 1) (_hball : closedBall (0 : R3) ρ ⊆ X) {m : ℕ} (_hm : 1 ≤ m)
      {M α S_H γ : ℝ} (_hM : elemBumpConst3D m ≤ M) (_hα : 0 < α) (_hαm : α ≤ (m : ℝ))
      (_hSH : elemSobolevOfSmooth3D R m M ≤ S_H) (_hγ : 0 < γ) {δ : ℝ} (_hδ0 : 0 < δ)
      (_hδle : δ ≤ min (elemFullNoiseLevel3D k R L M α γ) (elemNlNoiseThresholdInv3D k R M)),
      (∀ η₁ η₂ : LInfR3 X, InSobolevClass3D X M α S_H η₁ → InSobolevClass3D X M α S_H η₂ →
        FarFieldClose3D k hX hR hXsub η₁ η₂ δ →
        ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ ≤
          fullConst3D k R L M S_H α γ * (Real.log δ⁻¹) ^ (-rateExponent α γ)) ∧
      (∃ η₁ η₂ : LInfR3 X,
        InSobolevClass3D X M α S_H η₁ ∧ InSobolevClass3D X M α S_H η₂ ∧
        FarFieldClose3D k hX hR hXsub η₁ η₂ δ ∧
        elemNlLogConstInv3D k R ρ m M * (Real.log δ⁻¹) ^ (-((m : ℝ) * 7 / 3)) ≤
          ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ ∧
        ∀ (C₁ C₂ : Set R3) (ℛ : (C₁ → C₂ → ℂ) → L2X X),
          (elemNlLogConstInv3D k R ρ m M / 2) * (Real.log δ⁻¹) ^ (-((m : ℝ) * 7 / 3)) ≤
            max ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₁‖
              ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₂‖)) ∧
    (∀ {X : Set R3} {k : ℝ} (_hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ} (_hρ : 0 < ρ) (_hρ1 : ρ ≤ 1)
      (_hball : closedBall (0 : R3) ρ ⊆ X) {m : ℕ} (_hm : 1 ≤ m) {M α S_H : ℝ}
      (_hM : elemBumpConst3D m ≤ M) (_hα0 : 0 ≤ α) (_hαm : α ≤ (m : ℝ))
      (_hSH : elemSobolevOfSmooth3D R m M ≤ S_H) (C₁ C₂ : Set R3)
      (_hC₁ : C₁ ⊆ sphere (0 : R3) 1) (_hC₂ : C₂ ⊆ sphere (0 : R3) 1)
      (ℛ : (C₁ → C₂ → ℂ) → L2X X) {C γ : ℝ} (_hC : 0 ≤ C) (_hγ : 0 < γ),
      (¬ ∀ η₁ η₂ : LInfR3 X, InSobolevClass3D X M α S_H η₁ → InSobolevClass3D X M α S_H η₂ →
        ∀ δ : ℝ, 0 ≤ δ →
        (∀ ω ∈ C₁, ∀ θ ∈ C₂,
          ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) →
        ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ ≤ C * δ ^ γ) ∧
      (¬ ∀ η₁ η₂ : LInfR3 X, InSobolevClass3D X M α S_H η₁ → InSobolevClass3D X M α S_H η₂ →
        ∀ δ : ℝ, 0 ≤ δ →
        (∀ ω ∈ C₁, ∀ θ ∈ C₂,
          ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) →
        max ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₁‖
          ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₂‖ ≤ C * δ ^ γ)) ∧
    (∀ {α ε : ℝ} (_hα : 0 < α) (_hε : 0 < ε),
      0 < gammaForEps α ε ∧ gammaForEps α ε ≤ 1 ∧
      2 * α / (2 * α + 3) - ε ≤ rateExponent α (gammaForEps α ε) ∧
      Tendsto (fun γ => rateExponent α γ) (𝓝[>] 0) (𝓝 (2 * α / (2 * α + 3))) ∧
      ∀ {γ : ℝ}, 0 < γ →
        0 < rateExponent α γ ∧ rateExponent α γ < 2 * α / (2 * α + 3) ∧
        2 * α / (2 * α + 3) < (Nat.ceil α : ℝ) * 7 / 3) :=
  ⟨fun {_} hX {_} hR hXsub {_ _ _} hM hα0 hαm {_} hη =>
      mem_inSobolevClass3D_of_mem_smoothClass hX hR hXsub hM hα0 hαm hη,
    fun {_ _} hk hX {_} hR hXsub {_} hRL {_} hρ hρ1 hball {_} hm {_ _ _ _} hM hα hαm hSH hγ
        {_} hδ0 hδle =>
      matched_sobolev_two_sided_log_bracket_3D hk hX hR hXsub hRL hρ hρ1 hball hm hM hα hαm hSH
        hγ hδ0 hδle,
    fun {_ _} hk hX {_} hR hXsub {_} hρ hρ1 hball {_} hm {_ _ _} hM hα0 hαm hSH C₁ C₂ hC₁ hC₂
        ℛ {_ _} hC hγ =>
      ⟨matched_sobolev_no_holder_3D hk hX hR hXsub hρ hρ1 hball hm hM hα0 hαm hSH C₁ C₂ hC₁ hC₂
          hC hγ,
        matched_sobolev_no_holder_reconstruction_3D hk hX hR hXsub hρ hρ1 hball hm hM hα0 hαm hSH
          C₁ C₂ hC₁ hC₂ ℛ hC hγ⟩,
    fun {_ _} hα hε =>
      ⟨gammaForEps_pos hα hε, gammaForEps_le_one _ _,
        ceiling_sub_eps_le_rateExponent_gammaForEps hα hε,
        tendsto_rateExponent_nhdsGT_zero_right _,
        fun {_} hγ => matched_sobolev_exponent_bracket hα hγ⟩⟩

end Capstone

end MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D
