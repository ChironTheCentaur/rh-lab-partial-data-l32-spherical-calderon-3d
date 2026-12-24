/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND

/-!
# Hähner's torus estimate with a source term (quantitative unique continuation)

Rung E2 of the explicit resolvent bound `Λ(M)` for the noisy diffraction-tomography rate. The
qualitative file `BoundedContrastUniqueContinuationND` shows that a compactly supported very weak
`L²` solution of `Δ u + q u = 0` vanishes. Here the equation carries a right-hand side,
`Δ u + q u = f`, and the same periodic Faddeev argument gives an explicit `L²` bound:

  `∫ ‖u‖² ≤ K(M, R)² ∫ ‖f‖²`,  `K(M, R) = L² / (2π) · exp (M L² / (2π) + 1)`,  `L = 2 (|R| + 1)`,

whenever `u, f ∈ L²` vanish outside `closedBall c R` and `‖q‖ ≤ M` a.e. (complex `q`, no sign
condition, any `d ≥ 1`; the constant does not depend on `d`).

## Route

As in the qualitative file: map the box `a + L (0,1]^d ⊃ closedBall c R` onto the unit torus and put
`w(y) = e^{-z y₀} u(a + L y)`, `z = t + i π`. Testing against the cut-off exponentials now gives
`(σ_n / L²) ŵ_n = (e^{-z y₀} f - q w)^_n`. With `c = 2π t / L² > M`, Parseval and the pointwise
inequality `(M x + y)² ≤ c M x² + c/(c - M) y²` give the torus estimate
`(c - M)² ‖w‖² ≤ ‖e^{-z y₀} f‖²`. Undoing the weight costs `e^{2t}` (`e^{-t} ≤ |e^{-z y₀}| ≤ 1` on
the cube) and the chart's volume factor cancels. The choice `t = M L² / (2π) + 1` makes
`c - M = 2π / L²`.

## Main results

* `sq_mul_integral_le_of_mFourierCoeff_eq`: Parseval lower bound `c² ‖G‖² ≤ ‖S‖²` from
  `σ_n Ĝ_n = Ŝ_n`, `‖σ_n‖ ≥ c`.
* `torus_estimate_of_mFourierCoeff_relation_source`: torus estimate with a source,
  `(c - M)² ‖G‖² ≤ ‖F‖²` when `σ_n Ĝ_n = Ŝ_n`, `‖S‖ ≤ M ‖G‖ + ‖F‖`, `‖σ_n‖ ≥ c > M`.
* `hahnerSourceConst`, `hahnerSourceConst_pos`: the explicit constant `K(M, R)`.
* `integral_norm_sq_le_of_isVeryWeakSchrodingerSourceSol`: the `L²` estimate above.
* `helmholtz_source_estimate`, `helmholtz_source_estimate_3D`: the Helmholtz form
  `Δ u + k² (1 + η) u = f` with `‖η‖ ≤ B`, constant `K(k² (1 + B), R)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex UnitAddTorus InnerProductSpace Laplacian
open scoped InnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND

namespace MathlibExt.Analysis.Scattering.HahnerSourceEstimateND

/-- As in `Mathlib.Analysis.Fourier.AddCircleMulti`, `ℝ / ℤ` carries the normalised Haar measure. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### Section 1: the torus estimate with a source -/

section Torus

variable {ι : Type*} [Fintype ι]

/-- **Parseval lower bound.** `σ_n Ĝ_n = Ŝ_n` with `‖σ_n‖ ≥ c ≥ 0` gives `c² ‖G‖² ≤ ‖S‖²`. -/
theorem sq_mul_integral_le_of_mFourierCoeff_eq {G S : UnitAddTorus ι → ℂ}
    {σ : (ι → ℤ) → ℂ} {c : ℝ} (hG : MemLp G 2) (hS : MemLp S 2) (hc : 0 ≤ c)
    (hσ : ∀ n, c ≤ ‖σ n‖) (hrel : ∀ n, σ n * mFourierCoeff G n = mFourierCoeff S n) :
    c ^ 2 * ∫ t, ‖G t‖ ^ 2 ≤ ∫ t, ‖S t‖ ^ 2 := by
  have hcg : ∀ n, mFourierCoeff (hG.toLp G) n = mFourierCoeff G n := fun n =>
    integral_congr_ae (hG.coeFn_toLp.mono fun y hy => by simp only [hy])
  have hcs : ∀ n, mFourierCoeff (hS.toLp S) n = mFourierCoeff S n := fun n =>
    integral_congr_ae (hS.coeFn_toLp.mono fun y hy => by simp only [hy])
  have hsg := hasSum_sq_mFourierCoeff (hG.toLp G)
  have hss := hasSum_sq_mFourierCoeff (hS.toLp S)
  simp_rw [hcg] at hsg
  simp_rw [hcs] at hss
  have hIg : ∫ t, ‖(hG.toLp G) t‖ ^ 2 = ∫ t, ‖G t‖ ^ 2 :=
    integral_congr_ae (hG.coeFn_toLp.mono fun y hy => by simp only [hy])
  have hIs : ∫ t, ‖(hS.toLp S) t‖ ^ 2 = ∫ t, ‖S t‖ ^ 2 :=
    integral_congr_ae (hS.coeFn_toLp.mono fun y hy => by simp only [hy])
  rw [hIg] at hsg
  rw [hIs] at hss
  refine hasSum_le (fun n => ?_) (hsg.mul_left (c ^ 2)) hss
  rw [← hrel n, norm_mul, mul_pow]
  gcongr
  exact hσ n

/-- The pointwise inequality behind the source estimate: `(M x + y)² ≤ c M x² + c/(c - M) y²`
for `0 ≤ M < c` (AM-GM on the cross term). -/
theorem sq_add_le_of_lt {M c x y h : ℝ} (hM : 0 ≤ M) (hMc : M < c) (hh0 : 0 ≤ h)
    (hh : h ≤ M * x + y) :
    h ^ 2 ≤ c * M * x ^ 2 + c / (c - M) * y ^ 2 := by
  have hcm : 0 < c - M := sub_pos.2 hMc
  have h1 : h ^ 2 ≤ (M * x + y) ^ 2 := pow_le_pow_left₀ hh0 hh 2
  have h2 : (M * x + y) ^ 2 ≤ c * M * x ^ 2 + c / (c - M) * y ^ 2 := by
    rw [div_mul_eq_mul_div, ← sub_nonneg]
    have key : c * M * x ^ 2 + c * y ^ 2 / (c - M) - (M * x + y) ^ 2 =
        M * ((c - M) * x - y) ^ 2 / (c - M) := by
      field_simp
      ring
    rw [key]
    positivity
  exact h1.trans h2

/-- **Torus estimate with a source term.** If `σ_n Ĝ_n = Ŝ_n` for every `n`, `‖σ_n‖ ≥ c`,
and `‖S‖ ≤ M ‖G‖ + ‖F‖` a.e. with `0 ≤ M < c`, then `(c - M)² ‖G‖² ≤ ‖F‖²`. -/
theorem torus_estimate_of_mFourierCoeff_relation_source {G S F : UnitAddTorus ι → ℂ}
    {σ : (ι → ℤ) → ℂ} {c M : ℝ} (hG : MemLp G 2) (hF : MemLp F 2)
    (hSm : AEStronglyMeasurable S) (hSG : ∀ᵐ y, ‖S y‖ ≤ M * ‖G y‖ + ‖F y‖) (hM : 0 ≤ M)
    (hMc : M < c) (hσ : ∀ n, c ≤ ‖σ n‖)
    (hrel : ∀ n, σ n * mFourierCoeff G n = mFourierCoeff S n) :
    (c - M) ^ 2 * ∫ t, ‖G t‖ ^ 2 ≤ ∫ t, ‖F t‖ ^ 2 := by
  have hc0 : 0 < c := lt_of_le_of_lt hM hMc
  have hcm : 0 < c - M := sub_pos.2 hMc
  have hGF : MemLp (fun y => (M : ℂ) * ‖G y‖ + ‖F y‖) 2 :=
    ((hG.norm.ofReal).const_mul (M : ℂ)).add hF.norm.ofReal
  have hS : MemLp S 2 := hGF.of_le hSm (hSG.mono fun y hy => by
    refine hy.trans (le_of_eq ?_)
    rw [show ((M : ℂ) * ‖G y‖ + ‖F y‖) = ((M * ‖G y‖ + ‖F y‖ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  have hlow := sq_mul_integral_le_of_mFourierCoeff_eq hG hS hc0.le hσ hrel
  have hiG : Integrable fun t => ‖G t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).1 hG
  have hiF : Integrable fun t => ‖F t‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hup : ∫ t, ‖S t‖ ^ 2 ≤ c * M * (∫ t, ‖G t‖ ^ 2) + c / (c - M) * ∫ t, ‖F t‖ ^ 2 := by
    have hadd := integral_add (hiG.const_mul (c * M)) (hiF.const_mul (c / (c - M)))
    rw [integral_const_mul, integral_const_mul] at hadd
    rw [← hadd]
    refine integral_mono_ae ((memLp_two_iff_integrable_sq_norm hSm).1 hS)
      ((hiG.const_mul _).add (hiF.const_mul _)) ?_
    filter_upwards [hSG] with y hy
    exact sq_add_le_of_lt hM hMc (norm_nonneg _) hy
  have hI0 : 0 ≤ ∫ t, ‖G t‖ ^ 2 := integral_nonneg fun _ => by positivity
  -- `c (c - M) ‖G‖² ≤ c / (c - M) ‖F‖²`
  have h1 : c * (c - M) * ∫ t, ‖G t‖ ^ 2 ≤ c / (c - M) * ∫ t, ‖F t‖ ^ 2 := by
    have e : c * (c - M) * ∫ t, ‖G t‖ ^ 2 =
        c ^ 2 * (∫ t, ‖G t‖ ^ 2) - c * M * ∫ t, ‖G t‖ ^ 2 := by ring
    rw [e]
    linarith
  have h2 : c * ((c - M) ^ 2 * ∫ t, ‖G t‖ ^ 2) ≤ c * ∫ t, ‖F t‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 hcm.le
    have e1 : (c - M) * (c * (c - M) * ∫ t, ‖G t‖ ^ 2) = c * ((c - M) ^ 2 * ∫ t, ‖G t‖ ^ 2) := by
      ring
    have e2 : (c - M) * (c / (c - M) * ∫ t, ‖F t‖ ^ 2) = c * ∫ t, ‖F t‖ ^ 2 := by
      field_simp
    rwa [e1, e2] at this
  exact le_of_mul_le_mul_left h2 hc0

end Torus

/-! ### Section 2: the explicit constant -/

/-- The weight parameter `t = M' L² / (2π) + 1`, `M' = max M 0`, `L = boxSide R`. -/
def hahnerSourceWeight (M R : ℝ) : ℝ := max M 0 * boxSide R ^ 2 / (2 * Real.pi) + 1

/-- **The explicit constant** `K(M, R) = L² / (2π) · exp (t)`, `t = max M 0 · L² / (2π) + 1`,
`L = 2 (|R| + 1)`. -/
def hahnerSourceConst (M R : ℝ) : ℝ :=
  boxSide R ^ 2 / (2 * Real.pi) * Real.exp (hahnerSourceWeight M R)

theorem hahnerSourceWeight_pos (M R : ℝ) : 0 < hahnerSourceWeight M R := by
  unfold hahnerSourceWeight
  have := boxSide_pos R
  positivity

theorem hahnerSourceConst_pos (M R : ℝ) : 0 < hahnerSourceConst M R := by
  unfold hahnerSourceConst
  have := boxSide_pos R
  positivity

/-- `c - M' = 2π / L²` for the chosen weight. -/
theorem symbol_gap_eq (M R : ℝ) :
    2 * Real.pi * hahnerSourceWeight M R / boxSide R ^ 2 - max M 0 =
      2 * Real.pi / boxSide R ^ 2 := by
  have hL := (boxSide_pos R).ne'
  unfold hahnerSourceWeight
  field_simp
  ring

/-! ### Section 3: the estimate in physical space -/

section Estimate

variable {d : ℕ} [NeZero d]

/-- Very weak form of `Δ u + q u = f` on `ℝ^d`: `∫ u (Δ φ + q φ) = ∫ f φ` for every smooth
compactly supported test function `φ`. -/
def IsVeryWeakSchrodingerSourceSol (u q f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, u x * (Δ φ x + q x * φ x) = ∫ x, f x * φ x

/-- The very weak equation with source, tested against the (cut-off) exponential `e_n`. -/
theorem integral_testExp_eq_source {u q f : EuclideanSpace ℝ (Fin d) → ℂ}
    {c : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hweak : IsVeryWeakSchrodingerSourceSol u q f)
    (hsupp : ∀ x, x ∉ Metric.closedBall c R → u x = 0)
    (hfsupp : ∀ x, x ∉ Metric.closedBall c R → f x = 0) (t : ℝ) (n : Fin d → ℤ)
    (a : Fin d → ℝ) {L : ℝ} (hL : L ≠ 0) :
    ∫ x, u x * (hahnerSymbol t n / (L : ℂ) ^ 2 * testExp t n a L x + q x * testExp t n a L x)
      = ∫ x, f x * testExp t n a L x := by
  let χ : ContDiffBump c := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  let φ : EuclideanSpace ℝ (Fin d) → ℂ := fun x => (χ x : ℂ) * testExp t n a L x
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul (contDiff_testExp t n a hL)
  have hφc : HasCompactSupport φ :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hχ1 : ∀ x ∈ Metric.closedBall c R, χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (Metric.mem_closedBall.2 ((Metric.mem_closedBall.1 hx).trans
      (by linarith [le_abs_self R])))
  have hlhs : ∫ x, u x * (Δ φ x + q x * φ x) = ∫ x, u x *
      (hahnerSymbol t n / (L : ℂ) ^ 2 * testExp t n a L x + q x * testExp t n a L x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall c R
    · have hxR : dist x c < |R| + 1 := lt_of_le_of_lt (Metric.mem_closedBall.1 hx)
        (by linarith [le_abs_self R])
      have hev : φ =ᶠ[nhds x] testExp t n a L := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 hxR)] with y hy
        have : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
        simp [φ, this]
      simp only
      rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_testExp t n a hL]
      simp [φ, hχ1 x hx]
    · simp [hsupp x hx]
  have hrhs : ∫ x, f x * φ x = ∫ x, f x * testExp t n a L x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall c R
    · simp [φ, hχ1 x hx]
    · simp [hfsupp x hx]
  rw [← hlhs, hweak φ hφs hφc, hrhs]

/-- Real-valued change of variables through `cubeRep`. -/
theorem integral_comp_cubeRep_real {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ) :
    ∫ y, F (cubeRep y) = ∫ x in unitCube ι, F x :=
  measurePreserving_cubeRep.integral_comp measurableEmbedding_cubeRep F

omit [NeZero d] in
/-- Real-valued change of variables through the affine chart. -/
theorem integral_comp_affineChart_real (a : Fin d → ℝ) {L : ℝ} (hL : L ≠ 0)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y, F (affineChart a L y) = (chartScale d L).toReal * ∫ x, F x := by
  rw [(measurePreserving_affineChart a hL).integral_comp (measurableEmbedding_affineChart a hL),
    integral_smul_measure, smul_eq_mul]

/-- **Quantitative unique continuation with a source, pointwise-support form.** -/
theorem integral_norm_sq_le_of_forall {u q f : EuclideanSpace ℝ (Fin d) → ℂ}
    {c : EuclideanSpace ℝ (Fin d)} {R M : ℝ} (hu : MemLp u 2) (hf : MemLp f 2)
    (hsupp : ∀ x, x ∉ Metric.closedBall c R → u x = 0)
    (hfsupp : ∀ x, x ∉ Metric.closedBall c R → f x = 0) (hqm : AEStronglyMeasurable q)
    (hq : ∀ᵐ x, ‖q x‖ ≤ M) (hweak : IsVeryWeakSchrodingerSourceSol u q f) :
    ∫ x, ‖u x‖ ^ 2 ≤ hahnerSourceConst M R ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
  set a := boxCorner c R
  set L := boxSide R
  have hL : L ≠ 0 := (boxSide_pos R).ne'
  have hL0 : 0 < L := boxSide_pos R
  set M' := max M 0
  set t : ℝ := hahnerSourceWeight M R
  have ht : 0 ≤ t := (hahnerSourceWeight_pos M R).le
  set A := affineChart a L
  have hA := measurePreserving_affineChart a hL
  have hAe := measurableEmbedding_affineChart a hL
  set ew : (Fin d → ℝ) → ℂ := fun y => Complex.exp (-(hahnerWeight t * (y 0 : ℂ)))
  have hewc : Continuous ew := Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_apply 0))).neg)
  set g : (Fin d → ℝ) → ℂ := fun y => ew y * u (A y)
  set fF : (Fin d → ℝ) → ℂ := fun y => ew y * f (A y)
  set Q : (Fin d → ℝ) → ℂ := fun y => q (A y)
  have hsuppA : ∀ y, y ∉ unitCube (Fin d) → u (A y) = 0 := fun y hy =>
    hsupp _ fun h => hy (mem_unitCube_of_affineChart_mem h)
  have hfsuppA : ∀ y, y ∉ unitCube (Fin d) → f (A y) = 0 := fun y hy =>
    hfsupp _ fun h => hy (mem_unitCube_of_affineChart_mem h)
  have huA : MemLp (fun y => u (A y)) 2 :=
    (hu.smul_measure (chartScale_ne_top L)).comp_measurePreserving hA
  have hfA : MemLp (fun y => f (A y)) 2 :=
    (hf.smul_measure (chartScale_ne_top L)).comp_measurePreserving hA
  have hqA : AEStronglyMeasurable (fun y => q (A y)) :=
    (hqm.smul_measure (chartScale d L)).comp_measurePreserving hA
  have hqAb : ∀ᵐ y, ‖q (A y)‖ ≤ M' :=
    hA.quasiMeasurePreserving.ae
      ((Measure.ae_smul_measure hq _).mono fun x hx => hx.trans (le_max_left _ _))
  -- the weight: `e^{-t} ≤ ‖ew‖ ≤ 1` on the cube
  have hew_norm : ∀ y, ‖ew y‖ = Real.exp (-(t * y 0)) := by
    intro y
    simp only [ew, Complex.norm_exp, hahnerWeight, Complex.neg_re, Complex.mul_re,
      Complex.add_re, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im]
    ring_nf
  have hew_le : ∀ y ∈ unitCube (Fin d), ‖ew y‖ ≤ 1 := by
    intro y hy
    have hy0 : 0 < y 0 := by simpa using (hy 0).1
    rw [hew_norm, Real.exp_le_one_iff]
    nlinarith
  have hew_ge : ∀ y ∈ unitCube (Fin d), Real.exp (-t) ≤ ‖ew y‖ := by
    intro y hy
    have hy1 : y 0 ≤ 1 := by simpa using (hy 0).2
    rw [hew_norm, Real.exp_le_exp]
    nlinarith
  have hgm : AEStronglyMeasurable g := hewc.aestronglyMeasurable.mul huA.aestronglyMeasurable
  have hfFm : AEStronglyMeasurable fF := hewc.aestronglyMeasurable.mul hfA.aestronglyMeasurable
  have hg : MemLp g 2 (volume.restrict (unitCube (Fin d))) := by
    refine (huA.restrict _).of_le hgm.restrict ?_
    rw [ae_restrict_iff' measurableSet_unitCube]
    refine Filter.Eventually.of_forall fun y hy => ?_
    simp only [g, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hew_le y hy)
  have hfF : MemLp fF 2 (volume.restrict (unitCube (Fin d))) := by
    refine (hfA.restrict _).of_le hfFm.restrict ?_
    rw [ae_restrict_iff' measurableSet_unitCube]
    refine Filter.Eventually.of_forall fun y hy => ?_
    simp only [fF, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hew_le y hy)
  set G : UnitAddTorus (Fin d) → ℂ := fun y => g (cubeRep y)
  set F : UnitAddTorus (Fin d) → ℂ := fun y => fF (cubeRep y)
  set S : UnitAddTorus (Fin d) → ℂ := fun y => (fF - Q * g) (cubeRep y)
  have hG : MemLp G 2 := memLp_comp_cubeRep hg
  have hF : MemLp F 2 := memLp_comp_cubeRep hfF
  have hQb : ∀ᵐ y : UnitAddTorus (Fin d), ‖Q (cubeRep y)‖ ≤ M' :=
    measurePreserving_cubeRep.quasiMeasurePreserving.ae (ae_restrict_of_ae hqAb)
  have hSm : AEStronglyMeasurable S :=
    hF.aestronglyMeasurable.sub
      ((hqA.restrict.comp_measurePreserving measurePreserving_cubeRep).mul hG.aestronglyMeasurable)
  have hSG : ∀ᵐ y, ‖S y‖ ≤ M' * ‖G y‖ + ‖F y‖ := by
    filter_upwards [hQb] with y hy
    simp only [S, G, F, Pi.sub_apply, Pi.mul_apply]
    calc ‖fF (cubeRep y) - Q (cubeRep y) * g (cubeRep y)‖
        ≤ ‖fF (cubeRep y)‖ + ‖Q (cubeRep y) * g (cubeRep y)‖ := norm_sub_le _ _
      _ ≤ ‖fF (cubeRep y)‖ + M' * ‖g (cubeRep y)‖ := by
          exact add_le_add le_rfl ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right hy (norm_nonneg (g (cubeRep y)))))
      _ = M' * ‖g (cubeRep y)‖ + ‖fF (cubeRep y)‖ := add_comm _ _
  -- the coefficient relation `σ_n / L² ⋅ Ĝ_n = Ŝ_n`
  have hfin : IsFiniteMeasure (volume.restrict (unitCube (Fin d))) := by
    rw [← measurePreserving_cubeRep.map_eq]; infer_instance
  have hgi : Integrable g (volume.restrict (unitCube (Fin d))) := hg.integrable one_le_two
  have hfFi : Integrable fF (volume.restrict (unitCube (Fin d))) := hfF.integrable one_le_two
  have hmF : ∀ n : Fin d → ℤ,
      Continuous fun y : Fin d → ℝ => mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) :=
    fun n => (mFourier (-n)).continuous.comp
      (continuous_pi fun i => continuous_quotient_mk'.comp (continuous_apply i))
  have hmFb : ∀ (n : Fin d → ℤ) (y : Fin d → ℝ),
      ‖mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle))‖ ≤ 1 := fun n y =>
    (ContinuousMap.norm_coe_le_norm _ _).trans mFourier_norm.le
  have hI1 : ∀ n : Fin d → ℤ, Integrable
      (fun y => mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) * g y)
      (volume.restrict (unitCube (Fin d))) := fun n =>
    hgi.bdd_mul (hmF n).aestronglyMeasurable (Filter.Eventually.of_forall (hmFb n))
  have hI3 : ∀ n : Fin d → ℤ, Integrable
      (fun y => mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) * fF y)
      (volume.restrict (unitCube (Fin d))) := fun n =>
    hfFi.bdd_mul (hmF n).aestronglyMeasurable (Filter.Eventually.of_forall (hmFb n))
  have hQr : ∀ᵐ y ∂(volume.restrict (unitCube (Fin d))), ‖Q y‖ ≤ M' := ae_restrict_of_ae hqAb
  have hI2 : ∀ n : Fin d → ℤ, Integrable
      (fun y => mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) * (Q * g) y)
      (volume.restrict (unitCube (Fin d))) := fun n => by
    refine (hgi.norm.const_mul M').mono' ((hmF n).aestronglyMeasurable.mul
      (hqA.restrict.mul hgm.restrict)) ?_
    filter_upwards [hQr] with y hy
    simp only [Pi.mul_apply, norm_mul]
    calc ‖mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle))‖ * (‖Q y‖ * ‖g y‖)
        ≤ 1 * (M' * ‖g y‖) := by gcongr; exact hmFb n y
      _ = M' * ‖g y‖ := one_mul _
  have hrel : ∀ n, hahnerSymbol t n / (L : ℂ) ^ 2 * mFourierCoeff G n = mFourierCoeff S n := by
    intro n
    -- both sides as integrals over the cube
    have hSsplit : mFourierCoeff S n =
        (∫ y in unitCube (Fin d), mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) * fF y) -
        ∫ y in unitCube (Fin d), mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) *
          (Q * g) y := by
      rw [show S = fun y => (fF - Q * g) (cubeRep y) from rfl, mFourierCoeff_comp_cubeRep,
        ← integral_sub (hI3 n) (hI2 n)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [Pi.sub_apply]
      ring
    rw [hSsplit, eq_sub_iff_add_eq,
      show G = fun y => g (cubeRep y) from rfl, mFourierCoeff_comp_cubeRep g n,
      ← integral_const_mul, ← integral_add ((hI1 n).const_mul _) (hI2 n),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [g, hsuppA y hy]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [fF, hfsuppA y hy])]
    have hchg := integral_comp_affineChart a hL (fun x => u x *
      (hahnerSymbol t n / (L : ℂ) ^ 2 * testExp t n a L x + q x * testExp t n a L x))
    have hchf := integral_comp_affineChart a hL (fun x => f x * testExp t n a L x)
    rw [integral_testExp_eq_source hweak hsupp hfsupp t n a hL, ← hchf] at hchg
    have e1 : ∫ y, mFourier (-n) (fun i => ((y i : ℝ) : UnitAddCircle)) * fF y =
        ∫ y, f (A y) * testExp t n a L (A y) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [fF, ew, A, testExp_affineChart t n a hL, hahnerExp_eq]
      ring
    rw [e1, ← hchg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [g, Q, ew, A, Pi.mul_apply, testExp_affineChart t n a hL, hahnerExp_eq]
    ring
  -- the torus estimate with `c = 2 π t / L²`
  have hσ' : ∀ n : Fin d → ℤ, 2 * Real.pi * t / L ^ 2 ≤ ‖hahnerSymbol t n / (L : ℂ) ^ 2‖ := by
    intro n
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact div_le_div_of_nonneg_right (two_pi_mul_le_norm_hahnerSymbol ht n) (sq_nonneg L)
  have hgap := symbol_gap_eq M R
  have hMc : M' < 2 * Real.pi * t / L ^ 2 := by
    have : 0 < 2 * Real.pi / L ^ 2 := by positivity
    linarith
  have htor := torus_estimate_of_mFourierCoeff_relation_source hG hF hSm hSG
    (le_max_right _ _) hMc hσ' hrel
  rw [hgap] at htor
  -- back to physical space
  have hIG : ∫ y, ‖G y‖ ^ 2 = ∫ y in unitCube (Fin d), ‖g y‖ ^ 2 :=
    integral_comp_cubeRep_real (fun y => ‖g y‖ ^ 2)
  have hIF : ∫ y, ‖F y‖ ^ 2 = ∫ y in unitCube (Fin d), ‖fF y‖ ^ 2 :=
    integral_comp_cubeRep_real (fun y => ‖fF y‖ ^ 2)
  have hiuA : Integrable (fun y => ‖u (A y)‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm huA.aestronglyMeasurable).1 huA
  have hifA : Integrable (fun y => ‖f (A y)‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hfA.aestronglyMeasurable).1 hfA
  set s := (chartScale d L).toReal
  have hs : 0 < s := ENNReal.toReal_pos (chartScale_ne_zero hL) (chartScale_ne_top L)
  have hU : ∫ y in unitCube (Fin d), ‖u (A y)‖ ^ 2 = s * ∫ x, ‖u x‖ ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hsuppA y hy])]
    exact integral_comp_affineChart_real a hL (fun x => ‖u x‖ ^ 2)
  have hFf : ∫ y in unitCube (Fin d), ‖f (A y)‖ ^ 2 = s * ∫ x, ‖f x‖ ^ 2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hfsuppA y hy])]
    exact integral_comp_affineChart_real a hL (fun x => ‖f x‖ ^ 2)
  have hlowG : Real.exp (-t) ^ 2 * (s * ∫ x, ‖u x‖ ^ 2) ≤ ∫ y in unitCube (Fin d), ‖g y‖ ^ 2 := by
    rw [← hU, ← integral_const_mul]
    refine setIntegral_mono_on (hiuA.const_mul _).integrableOn
      ((memLp_two_iff_integrable_sq_norm hgm.restrict).1 hg) measurableSet_unitCube
      fun y hy => ?_
    simp only [g, norm_mul, mul_pow]
    gcongr
    exact hew_ge y hy
  have hupF : ∫ y in unitCube (Fin d), ‖fF y‖ ^ 2 ≤ s * ∫ x, ‖f x‖ ^ 2 := by
    rw [← hFf]
    refine setIntegral_mono_on ((memLp_two_iff_integrable_sq_norm hfFm.restrict).1 hfF)
      hifA.integrableOn measurableSet_unitCube fun y hy => ?_
    simp only [fF, norm_mul, mul_pow]
    have h1 : ‖ew y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hew_le y hy)
    nlinarith [sq_nonneg ‖f (A y)‖]
  rw [hIG, hIF] at htor
  -- combine: `(2π/L²)² e^{-2t} s ‖u‖² ≤ s ‖f‖²`
  have hgp : 0 < 2 * Real.pi / L ^ 2 := by positivity
  have hcomb : (2 * Real.pi / L ^ 2) ^ 2 * (Real.exp (-t) ^ 2 * (s * ∫ x, ‖u x‖ ^ 2)) ≤
      s * ∫ x, ‖f x‖ ^ 2 :=
    ((mul_le_mul_of_nonneg_left hlowG (by positivity)).trans htor).trans hupF
  have hK : hahnerSourceConst M R ^ 2 * ((2 * Real.pi / L ^ 2) ^ 2 * Real.exp (-t) ^ 2) = 1 := by
    simp only [hahnerSourceConst]
    rw [Real.exp_neg]
    have := Real.exp_pos t
    field_simp
    rfl
  have hu0 : 0 ≤ ∫ x, ‖u x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hstep : (2 * Real.pi / L ^ 2) ^ 2 * Real.exp (-t) ^ 2 * ∫ x, ‖u x‖ ^ 2 ≤
      ∫ x, ‖f x‖ ^ 2 := by
    have h' : s * ((2 * Real.pi / L ^ 2) ^ 2 * Real.exp (-t) ^ 2 * ∫ x, ‖u x‖ ^ 2) ≤
        s * ∫ x, ‖f x‖ ^ 2 := by
      calc s * ((2 * Real.pi / L ^ 2) ^ 2 * Real.exp (-t) ^ 2 * ∫ x, ‖u x‖ ^ 2)
          = (2 * Real.pi / L ^ 2) ^ 2 * (Real.exp (-t) ^ 2 * (s * ∫ x, ‖u x‖ ^ 2)) := by ring
        _ ≤ s * ∫ x, ‖f x‖ ^ 2 := hcomb
    exact le_of_mul_le_mul_left h' hs
  calc ∫ x, ‖u x‖ ^ 2
      = hahnerSourceConst M R ^ 2 * ((2 * Real.pi / L ^ 2) ^ 2 * Real.exp (-t) ^ 2) *
          ∫ x, ‖u x‖ ^ 2 := by rw [hK, one_mul]
    _ = hahnerSourceConst M R ^ 2 *
          ((2 * Real.pi / L ^ 2) ^ 2 * Real.exp (-t) ^ 2 * ∫ x, ‖u x‖ ^ 2) := by ring
    _ ≤ hahnerSourceConst M R ^ 2 * ∫ x, ‖f x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hstep (by positivity)

/-- **Quantitative unique continuation from infinity with a source (Hähner).** If `u, f ∈ L²`
vanish a.e. outside `closedBall c R`, `‖q‖ ≤ M` a.e. (complex, no sign condition), and
`Δ u + q u = f` very weakly on `ℝ^d` (`d ≥ 1`), then `∫ ‖u‖² ≤ K(M, R)² ∫ ‖f‖²`. -/
theorem integral_norm_sq_le_of_isVeryWeakSchrodingerSourceSol
    {u q f : EuclideanSpace ℝ (Fin d) → ℂ} {c : EuclideanSpace ℝ (Fin d)} {R M : ℝ}
    (hu : MemLp u 2) (hf : MemLp f 2)
    (hsupp : ∀ᵐ x, x ∉ Metric.closedBall c R → u x = 0)
    (hfsupp : ∀ᵐ x, x ∉ Metric.closedBall c R → f x = 0) (hqm : AEStronglyMeasurable q)
    (hq : ∀ᵐ x, ‖q x‖ ≤ M) (hweak : IsVeryWeakSchrodingerSourceSol u q f) :
    ∫ x, ‖u x‖ ^ 2 ≤ hahnerSourceConst M R ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
  set u' := (Metric.closedBall c R).indicator u
  set f' := (Metric.closedBall c R).indicator f
  have hu' : u' =ᵐ[volume] u := by
    filter_upwards [hsupp] with x hx
    by_cases hxc : x ∈ Metric.closedBall c R
    · simp [u', hxc]
    · simp [u', hxc, hx hxc]
  have hf' : f' =ᵐ[volume] f := by
    filter_upwards [hfsupp] with x hx
    by_cases hxc : x ∈ Metric.closedBall c R
    · simp [f', hxc]
    · simp [f', hxc, hx hxc]
  have hweak' : IsVeryWeakSchrodingerSourceSol u' q f' := fun φ hφ hφc => by
    have e1 : ∫ x, u' x * (Δ φ x + q x * φ x) = ∫ x, u x * (Δ φ x + q x * φ x) :=
      integral_congr_ae (hu'.mono fun x hx => by simp only [hx])
    have e2 : ∫ x, f' x * φ x = ∫ x, f x * φ x :=
      integral_congr_ae (hf'.mono fun x hx => by simp only [hx])
    rw [e1, e2, hweak φ hφ hφc]
  have h := integral_norm_sq_le_of_forall (hu.ae_eq hu'.symm) (hf.ae_eq hf'.symm)
    (fun x hx => Set.indicator_of_notMem hx u) (fun x hx => Set.indicator_of_notMem hx f)
    hqm hq hweak'
  have e1 : ∫ x, ‖u' x‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 :=
    integral_congr_ae (hu'.mono fun x hx => by simp only [hx])
  have e2 : ∫ x, ‖f' x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
    integral_congr_ae (hf'.mono fun x hx => by simp only [hx])
  rwa [e1, e2] at h

/-- **Helmholtz source estimate.** If `u, f ∈ L²(ℝ^d)` vanish a.e. outside `closedBall c R`,
`‖η‖ ≤ B` a.e., and `Δ u + k² (1 + η) u = f` very weakly, then
`∫ ‖u‖² ≤ K(k² (1 + B), R)² ∫ ‖f‖²`. -/
theorem helmholtz_source_estimate {u η f : EuclideanSpace ℝ (Fin d) → ℂ}
    {c : EuclideanSpace ℝ (Fin d)} {R B k : ℝ} (hu : MemLp u 2) (hf : MemLp f 2)
    (hsupp : ∀ᵐ x, x ∉ Metric.closedBall c R → u x = 0)
    (hfsupp : ∀ᵐ x, x ∉ Metric.closedBall c R → f x = 0) (hηm : AEStronglyMeasurable η)
    (hη : ∀ᵐ x, ‖η x‖ ≤ B)
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin d) → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, u x * (Δ φ x + (k : ℂ) ^ 2 * (1 + η x) * φ x) = ∫ x, f x * φ x) :
    ∫ x, ‖u x‖ ^ 2 ≤ hahnerSourceConst (k ^ 2 * (1 + B)) R ^ 2 * ∫ x, ‖f x‖ ^ 2 := by
  refine integral_norm_sq_le_of_isVeryWeakSchrodingerSourceSol
    (q := fun x => (k : ℂ) ^ 2 * (1 + η x)) hu hf hsupp hfsupp
    (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.add hηm)) ?_ hweak
  filter_upwards [hη] with x hx
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  gcongr
  exact (norm_add_le _ _).trans (by simpa using hx)

end Estimate

/-- **3D Helmholtz source estimate** (the case used by the diffraction-tomography resolvent). -/
theorem helmholtz_source_estimate_3D {u η f : EuclideanSpace ℝ (Fin 3) → ℂ}
    {c : EuclideanSpace ℝ (Fin 3)} {R B k : ℝ} (hu : MemLp u 2) (hf : MemLp f 2)
    (hsupp : ∀ᵐ x, x ∉ Metric.closedBall c R → u x = 0)
    (hfsupp : ∀ᵐ x, x ∉ Metric.closedBall c R → f x = 0) (hηm : AEStronglyMeasurable η)
    (hη : ∀ᵐ x, ‖η x‖ ≤ B)
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, u x * (Δ φ x + (k : ℂ) ^ 2 * (1 + η x) * φ x) = ∫ x, f x * φ x) :
    ∫ x, ‖u x‖ ^ 2 ≤ hahnerSourceConst (k ^ 2 * (1 + B)) R ^ 2 * ∫ x, ‖f x‖ ^ 2 :=
  helmholtz_source_estimate hu hf hsupp hfsupp hηm hη hweak

end MathlibExt.Analysis.Scattering.HahnerSourceEstimateND
