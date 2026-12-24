/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography
public import MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
public import MathlibExt.Analysis.InnerProductSpace.BergerCoburnRefutation
public import MathlibExt.Analysis.BeurlingAhlforsSharpBound
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge 2, Rung 3: Fock Heat-Flow, Beurling–Ahlfors & Fractal Uncertainty Dichotomy

Connects three ATLAS flagship pillars directly on `L²(ℂ) ≃ L²(ℝ²)`:
* **Pillar #3 (Fock Space & Berger–Coburn Refutation):** `FockBergerCoburn.heatTransform`
  (`H_{1/4} g(z) = π⁻¹ ∫ g(w) e^{-|z - w|²} dA(w)`) and `BergerCoburnRefutation.counterSymbol`
  (an explicit measurable Fock-admissible symbol that is `ToeplitzBounded` yet has unbounded
  heat transform `H_{1/4}`).
* **Pillar #5 (Beurling–Ahlfors `1.547` Sharp Bound & Quasiconformal Beltrami Inversion):**
  unitary `L²` Fourier multiplier `beurlingR2` (`ξ̄ / ξ`), sharp `L^p` bound `1.547 (p* - 1)`,
  and `BeurlingAhlforsFUPTomography`.
* **Pillar #6B (2D Cohen Fractal Uncertainty Principle):** `‖P_X P_Y‖ ≤ C h^β < 1` on porous
  subsets `X ⊆ [-1, 1]²`, `Y ⊆ [-h⁻¹, h⁻¹]²`.

## Main results

1. **Exact Gaussian Heat Semigroup on `L²(ℝ²)` & `L²(ℂ)` (`heatFlowR2`, `heatFlowC`):**
   Defined as the exact Fourier multiplier `e^{-4 π² t ‖ξ‖²}` (`t ≥ 0`). Proves contraction
   (`‖heatFlowR2 t ht‖ ≤ 1`), semigroup law `H_{s+t} = H_s H_t`, self-adjointness, injectivity,
   and exact high-frequency annular damping `‖H_t P_Y‖ ≤ e^{-4 π² t r²}` on `Y ⊆ {ξ | r ≤ ‖ξ‖}`.
2. **Exact `L¹ ∩ L²(ℂ)` Agreement with `FockBergerCoburn.heatTransform`
   (`heatFlowC_quarter_eq_heatTransform_ae`):**
   At `t = 1/4`, `heatFlowC (1/4)` agrees a.e. with `FockBergerCoburn.heatTransform` on every
   `g ∈ L¹(ℂ) ∩ L²(ℂ)`, yielding `L²` contraction `‖H_{1/4} g‖₂ ≤ ‖g‖₂` alongside the pointwise
   `L¹ → L^∞` bound `‖H_{1/4} g(z)‖ ≤ π⁻¹ ∫ ‖g‖`.
3. **Exact Commutation with `beurlingR2`, `conjR2` & `spectralProj`, and Exponential-Polynomial
   Heat–FUP Synergy (`heat_beurling_fractal_uncertainty_principle`,
   `supercritical_heat_beltrami_masked_closedForm`):**
   `H_t` commutes identically with `beurlingR2CLM`, `conjR2CLM`, and `spectralProj Y hY`, giving
   `‖P_X H_t B P_Y‖ ≤ e^{-4 π² t r²} · C h^β` and accelerated supercritical closed-form Neumann
   Beltrami inversion beyond `‖μ‖_∞ ≥ 1`.
4. **Sharp Fock–Toeplitz vs. `L^∞`/Beltrami–FUP Dichotomy
   (`not_memLp_top_counterSymbol`, `fock_beurling_fup_dichotomy_capstone`):**
   Every `μ ∈ L^∞(ℂ)` satisfies both `ToeplitzBounded` and bounded `H_{1/4}` (and supports the
   `1.547` global `L^p` / supercritical porous FUP-Beltrami calculus), whereas
   `BergerCoburnRefutation.counterSymbol` is measurable, Fock-admissible, and `ToeplitzBounded`,
   yet lies strictly outside `L^∞(ℂ)` (`¬ MemLp counterSymbol ∞ volume`) and exhibits linear
   heat-transform blowup `(N + 1) / 2 ≤ ‖H_{1/4} counterSymbol (centerPt N)‖`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FockBeurlingDichotomy

open scoped ComplexInnerProductSpace ENNReal FourierTransform Pointwise RealInnerProductSpace
open MeasureTheory Filter Set
open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.BeurlingAhlforsSharpBound
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
open MathlibExt.Analysis.InnerProductSpace.BergerCoburnRefutation
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography

/-! ### Section 1: Exact Gaussian Heat Semigroup `heatFlowR2` & `heatFlowC` -/

section HeatSemigroup

/-- Gaussian heat-flow Fourier multiplier `m_t(ξ) = exp(-4 π² t ‖ξ‖²)` on `ℝ²`. -/
def heatMult (t : ℝ) (ξ : R2) : ℂ :=
  ((Real.exp (-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ)

/-- Gaussian heat-flow Fourier multiplier `m_t(ξ) = exp(-4 π² t ‖ξ‖²)` on `ℂ`. -/
def heatMultC (t : ℝ) (ξ : ℂ) : ℂ :=
  ((Real.exp (-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) : ℂ)

theorem continuous_heatMult (t : ℝ) : Continuous (heatMult t) := by
  unfold heatMult
  exact Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))

theorem continuous_heatMultC (t : ℝ) : Continuous (heatMultC t) := by
  unfold heatMultC
  exact Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))

theorem heatMult_cEquivR2 (t : ℝ) (ξ : ℂ) : heatMult t (cEquivR2 ξ) = heatMultC t ξ := by
  unfold heatMult heatMultC
  rw [cEquivR2.norm_map]

theorem heatMult_cEquivR2_symm (t : ℝ) (ξ : R2) :
    heatMultC t (cEquivR2.symm ξ) = heatMult t ξ := by
  unfold heatMult heatMultC
  rw [cEquivR2.symm.norm_map]

theorem heatMult_zero (ξ : R2) : heatMult 0 ξ = 1 := by
  simp [heatMult]

theorem heatMult_add (s t : ℝ) (ξ : R2) :
    heatMult (s + t) ξ = heatMult s ξ * heatMult t ξ := by
  unfold heatMult
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem heatMult_neg (t : ℝ) (ξ : R2) : heatMult t (-ξ) = heatMult t ξ := by
  simp [heatMult]

theorem star_heatMult (t : ℝ) (ξ : R2) : starRingEnd ℂ (heatMult t ξ) = heatMult t ξ := by
  unfold heatMult
  exact Complex.conj_ofReal _

theorem heatMult_ne_zero (t : ℝ) (ξ : R2) : heatMult t ξ ≠ 0 := by
  unfold heatMult
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem norm_heatMult_eq (t : ℝ) (ξ : R2) :
    ‖heatMult t ξ‖ = Real.exp (-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) := by
  unfold heatMult
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem norm_heatMult_le_one {t : ℝ} (ht : 0 ≤ t) (ξ : R2) : ‖heatMult t ξ‖ ≤ 1 := by
  rw [norm_heatMult_eq]
  apply Real.exp_le_one_iff.mpr
  have hnn : 0 ≤ 4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 := by positivity
  linarith

theorem norm_heatMult_le_exp_of_ge {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) {ξ : R2}
    (hξ : r ≤ ‖ξ‖) :
    ‖heatMult t ξ‖ ≤ Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) := by
  rw [norm_heatMult_eq]
  apply Real.exp_le_exp.mpr
  have hsq : r ^ 2 ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ hr hξ 2
  have hmul : 4 * Real.pi ^ 2 * t * r ^ 2 ≤ 4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

theorem memLp_mul_heatMult {t : ℝ} (ht : 0 ≤ t) (f : L2R 2) :
    MemLp (fun ξ : R2 => heatMult t ξ * f ξ) 2 volume := by
  refine (Lp.memLp f).norm.mono'
    ((continuous_heatMult t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul]
  calc ‖heatMult t ξ‖ * ‖f ξ‖ ≤ 1 * ‖f ξ‖ :=
        mul_le_mul_of_nonneg_right (norm_heatMult_le_one ht ξ) (norm_nonneg _)
    _ = ‖f ξ‖ := one_mul _

private theorem norm_toLp_le_mul_norm {c : ℝ} (hc : 0 ≤ c) {g : R2 → ℂ} (hg : MemLp g 2 volume)
    (f : L2R 2) (hbd : ∀ᵐ ξ : R2 ∂volume, ‖g ξ‖ ≤ c * ‖(f : R2 → ℂ) ξ‖) :
    ‖hg.toLp g‖ ≤ c * ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  have hle : eLpNorm g 2 volume ≤ eLpNorm (fun ξ : R2 => c • (f : R2 → ℂ) ξ) 2 volume := by
    refine eLpNorm_mono_ae hg.aestronglyMeasurable ?_
    filter_upwards [hbd] with ξ hξ
    rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    exact hξ
  have hsmul : eLpNorm (fun ξ : R2 => c • (f : R2 → ℂ) ξ) 2 volume =
      ENNReal.ofReal c * eLpNorm (f : R2 → ℂ) 2 volume := by
    change eLpNorm (c • (f : R2 → ℂ)) 2 volume = _
    rw [eLpNorm_const_smul]
    congr 1
    exact Real.eNorm_of_nonneg hc
  rw [hsmul] at hle
  have hne : ENNReal.ofReal c * eLpNorm f 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)
  calc (eLpNorm g 2 volume).toReal
      ≤ (ENNReal.ofReal c * eLpNorm f 2 volume).toReal := ENNReal.toReal_mono hne hle
    _ = (ENNReal.ofReal c).toReal * (eLpNorm f 2 volume).toReal := ENNReal.toReal_mul
    _ = c * (eLpNorm f 2 volume).toReal := by rw [ENNReal.toReal_ofReal hc]

/-- Fourier-side multiplication by `heatMult t` on `L²(ℝ²)`. -/
def mulHeatMultR2 (t : ℝ) (ht : 0 ≤ t) : L2R 2 →L[ℂ] L2R 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_heatMult ht f).toLp (fun ξ => heatMult t ξ * f ξ)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_mul_heatMult ht (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_heatMult ht f).toLp _) ((memLp_mul_heatMult ht g).toLp _),
          (memLp_mul_heatMult ht f).coeFn_toLp, (memLp_mul_heatMult ht g).coeFn_toLp,
          Lp.coeFn_add f g] with ξ h1 h2 h3 h4 hfg
        rw [h1, h2, Pi.add_apply, h3, h4, hfg, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_mul_heatMult ht (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_heatMult ht f).toLp _),
          (memLp_mul_heatMult ht f).coeFn_toLp, Lp.coeFn_smul c f] with ξ h1 h2 h3 hcf
        rw [h1, h2, Pi.smul_apply, h3, hcf, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    1
    fun f => by
      change ‖(memLp_mul_heatMult ht f).toLp (fun ξ => heatMult t ξ * f ξ)‖ ≤ 1 * ‖f‖
      exact norm_toLp_le_mul_norm zero_le_one (memLp_mul_heatMult ht f) f
        (Eventually.of_forall fun ξ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_heatMult_le_one ht ξ) (norm_nonneg _))

theorem mulHeatMultR2_coeFn {t : ℝ} (ht : 0 ≤ t) (f : L2R 2) :
    (mulHeatMultR2 t ht f : R2 → ℂ) =ᵐ[volume] fun ξ => heatMult t ξ * f ξ := by
  simp only [mulHeatMultR2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_mul_heatMult ht f).coeFn_toLp

/-- **Gaussian Heat-Flow Semigroup on `L²(ℝ²)`:**
`heatFlowR2 t ht = 𝓕⁻¹ ∘ M_{exp(-4 π² t ‖ξ‖²)} ∘ 𝓕` (`t ≥ 0`). -/
def heatFlowR2 (t : ℝ) (ht : 0 ≤ t) : L2R 2 →L[ℂ] L2R 2 :=
  (Lp.fourierTransformₗᵢ R2 ℂ).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((mulHeatMultR2 t ht).comp
      (Lp.fourierTransformₗᵢ R2 ℂ).toLinearIsometry.toContinuousLinearMap)

/-- **Gaussian Heat-Flow Semigroup on `L²(ℂ)`:**
conjugate of `heatFlowR2 t ht` via the isometric equivalence `lpCEquivR2 2 : L²(ℂ) ≃ₗᵢ L²(ℝ²)`. -/
def heatFlowC (t : ℝ) (ht : 0 ≤ t) : LpC 2 →L[ℂ] LpC 2 :=
  (lpCEquivR2 2).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((heatFlowR2 t ht).comp
      (lpCEquivR2 2).toLinearIsometry.toContinuousLinearMap)

theorem fourier_heatFlowR2 {t : ℝ} (ht : 0 ≤ t) (f : L2R 2) :
    (𝓕 (heatFlowR2 t ht f) : L2R 2) = mulHeatMultR2 t ht (𝓕 f : L2R 2) := by
  change (Lp.fourierTransformₗᵢ R2 ℂ)
      ((Lp.fourierTransformₗᵢ R2 ℂ).symm (mulHeatMultR2 t ht (𝓕 f : L2R 2))) = _
  exact (Lp.fourierTransformₗᵢ R2 ℂ).apply_symm_apply _

theorem fourier_heatFlowR2_coeFn {t : ℝ} (ht : 0 ≤ t) (f : L2R 2) :
    ((𝓕 (heatFlowR2 t ht f) : L2R 2) : R2 → ℂ) =ᵐ[volume]
      fun ξ => heatMult t ξ * ((𝓕 f : L2R 2) : R2 → ℂ) ξ := by
  rw [fourier_heatFlowR2]
  exact mulHeatMultR2_coeFn ht (𝓕 f : L2R 2)

theorem fourier_heatFlowC_coeFn {t : ℝ} (ht : 0 ≤ t) (f : LpC 2) :
    ((𝓕 (heatFlowC t ht f) : LpC 2) : ℂ → ℂ) =ᵐ[volume]
      fun ξ => heatMultC t ξ * ((𝓕 f : LpC 2) : ℂ → ℂ) ξ := by
  have h1 : (𝓕 (heatFlowC t ht f) : LpC 2) =
      (lpCEquivR2 2).symm (𝓕 (heatFlowR2 t ht (lpCEquivR2 2 f)) : L2R 2) := by
    apply (lpCEquivR2 2).injective
    rw [(lpCEquivR2 2).apply_symm_apply, ← fourier_lpCEquivR2]
    change (𝓕 (lpCEquivR2 2 ((lpCEquivR2 2).symm (heatFlowR2 t ht (lpCEquivR2 2 f)))) : L2R 2) = _
    rw [(lpCEquivR2 2).apply_symm_apply]
  rw [h1]
  have ha := lpCEquivR2_symm_coeFn 2 (𝓕 (heatFlowR2 t ht (lpCEquivR2 2 f)) : L2R 2)
  have hb := measurePreserving_cEquivR2.quasiMeasurePreserving.ae_eq_comp
    (fourier_heatFlowR2_coeFn ht (lpCEquivR2 2 f))
  have hc := lpCEquivR2_coeFn 2 (𝓕 f : LpC 2)
  have hd : (𝓕 (lpCEquivR2 2 f) : L2R 2) = lpCEquivR2 2 (𝓕 f : LpC 2) := fourier_lpCEquivR2 f
  rw [hd] at hb
  have hc' := measurePreserving_cEquivR2.quasiMeasurePreserving.ae_eq_comp hc
  filter_upwards [ha, hb, hc'] with ξ hξ1 hξ2 hξ3
  dsimp only [Function.comp_apply] at hξ2 hξ3
  rw [hξ1, hξ2, hξ3, cEquivR2.symm_apply_apply, heatMult_cEquivR2]

theorem norm_heatFlowR2_apply_le {t : ℝ} (ht : 0 ≤ t) (f : L2R 2) :
    ‖heatFlowR2 t ht f‖ ≤ ‖f‖ := by
  calc ‖heatFlowR2 t ht f‖
      = ‖(𝓕 (heatFlowR2 t ht f) : L2R 2)‖ := (Lp.norm_fourier_eq _).symm
    _ = ‖mulHeatMultR2 t ht (𝓕 f : L2R 2)‖ := by rw [fourier_heatFlowR2]
    _ ≤ ‖mulHeatMultR2 t ht‖ * ‖(𝓕 f : L2R 2)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖(𝓕 f : L2R 2)‖ :=
        mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg _)
    _ = ‖f‖ := by rw [one_mul, Lp.norm_fourier_eq]

theorem norm_heatFlowR2_le_one {t : ℝ} (ht : 0 ≤ t) : ‖heatFlowR2 t ht‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]; exact norm_heatFlowR2_apply_le ht f

theorem norm_heatFlowC_apply_le {t : ℝ} (ht : 0 ≤ t) (f : LpC 2) :
    ‖heatFlowC t ht f‖ ≤ ‖f‖ := by
  change ‖(lpCEquivR2 2).symm (heatFlowR2 t ht (lpCEquivR2 2 f))‖ ≤ ‖f‖
  rw [(lpCEquivR2 2).symm.norm_map]
  calc ‖heatFlowR2 t ht (lpCEquivR2 2 f)‖
      ≤ ‖lpCEquivR2 2 f‖ := norm_heatFlowR2_apply_le ht _
    _ = ‖f‖ := (lpCEquivR2 2).norm_map f

theorem norm_heatFlowC_le_one {t : ℝ} (ht : 0 ≤ t) : ‖heatFlowC t ht‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]; exact norm_heatFlowC_apply_le ht f

theorem heatFlowR2_zero : heatFlowR2 0 le_rfl = 1 := by
  ext1 f
  apply (Lp.fourierTransformₗᵢ R2 ℂ).injective
  change (𝓕 (heatFlowR2 0 le_rfl f) : L2R 2) = (𝓕 f : L2R 2)
  apply Lp.ext
  filter_upwards [fourier_heatFlowR2_coeFn le_rfl f] with ξ hξ
  rw [hξ, heatMult_zero, one_mul]

/-- **Semigroup Law:** `heatFlowR2 (s + t) = heatFlowR2 s ∘ heatFlowR2 t`. -/
theorem heatFlowR2_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heatFlowR2 (s + t) (add_nonneg hs ht) = heatFlowR2 s hs * heatFlowR2 t ht := by
  ext1 f
  apply (Lp.fourierTransformₗᵢ R2 ℂ).injective
  change (𝓕 (heatFlowR2 (s + t) (add_nonneg hs ht) f) : L2R 2) =
    (𝓕 (heatFlowR2 s hs (heatFlowR2 t ht f)) : L2R 2)
  apply Lp.ext
  filter_upwards [fourier_heatFlowR2_coeFn (add_nonneg hs ht) f,
    fourier_heatFlowR2_coeFn hs (heatFlowR2 t ht f),
    fourier_heatFlowR2_coeFn ht f] with ξ h1 h2 h3
  rw [h1, h2, h3, heatMult_add, mul_assoc]

/-- `heatFlowR2 t` is self-adjoint on `L²(ℝ²)`. -/
theorem isSelfAdjoint_heatFlowR2 {t : ℝ} (ht : 0 ≤ t) : IsSelfAdjoint (heatFlowR2 t ht) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change inner ℂ (heatFlowR2 t ht f) g = inner ℂ f (heatFlowR2 t ht g)
  have h1 : inner ℂ (heatFlowR2 t ht f) g =
      inner ℂ (𝓕 (heatFlowR2 t ht f) : L2R 2) (𝓕 g : L2R 2) :=
    ((Lp.fourierTransformₗᵢ R2 ℂ).inner_map_map _ _).symm
  have h2 : inner ℂ f (heatFlowR2 t ht g) =
      inner ℂ (𝓕 f : L2R 2) (𝓕 (heatFlowR2 t ht g) : L2R 2) :=
    ((Lp.fourierTransformₗᵢ R2 ℂ).inner_map_map _ _).symm
  rw [h1, h2, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fourier_heatFlowR2_coeFn ht f, fourier_heatFlowR2_coeFn ht g] with ξ hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, star_heatMult]
  ring

/-- `heatFlowR2 t` is injective on `L²(ℝ²)` (strictly positive Gaussian spectrum). -/
theorem heatFlowR2_injective {t : ℝ} (ht : 0 ≤ t) : Function.Injective (heatFlowR2 t ht) := by
  intro f g hfg
  apply (Lp.fourierTransformₗᵢ R2 ℂ).injective
  apply Lp.ext
  have hF : (𝓕 (heatFlowR2 t ht f) : L2R 2) = (𝓕 (heatFlowR2 t ht g) : L2R 2) :=
    congrArg (Lp.fourierTransformₗᵢ R2 ℂ) hfg
  have hae : ((𝓕 (heatFlowR2 t ht f) : L2R 2) : R2 → ℂ) =ᵐ[volume]
      ((𝓕 (heatFlowR2 t ht g) : L2R 2) : R2 → ℂ) := by rw [hF]
  filter_upwards [hae, fourier_heatFlowR2_coeFn ht f, fourier_heatFlowR2_coeFn ht g] with ξ he hf hg
  rw [hf, hg] at he
  exact mul_left_cancel₀ (heatMult_ne_zero t ξ) he

/-- **High-Frequency Annular Damping:** if `Y ⊆ {ξ : R2 | r ≤ ‖ξ‖}` (`r ≥ 0`), then
`‖heatFlowR2 t ∘ spectralProj Y‖ ≤ exp(-4 π² t r²)`. -/
theorem norm_heatFlowR2_spectralProj_annulus_le {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    {Y : Set R2} (hY : MeasurableSet Y) (hYr : ∀ ξ ∈ Y, r ≤ ‖ξ‖) :
    ‖heatFlowR2 t ht * spectralProj Y hY‖ ≤ Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun f => ?_
  change ‖heatFlowR2 t ht (spectralProj Y hY f)‖ ≤ _
  have hnorm : ‖heatFlowR2 t ht (spectralProj Y hY f)‖ =
      ‖(𝓕 (heatFlowR2 t ht (spectralProj Y hY f)) : L2R 2)‖ :=
    (Lp.norm_fourier_eq _).symm
  rw [hnorm]
  have hF_eq : (𝓕 (heatFlowR2 t ht (spectralProj Y hY f)) : L2R 2) =
      (memLp_mul_heatMult ht (spatialProj Y hY (𝓕 f : L2R 2))).toLp
        (fun ξ => heatMult t ξ * (spatialProj Y hY (𝓕 f : L2R 2)) ξ) := by
    rw [fourier_heatFlowR2, fourier_spectralProj Y hY f]
    rfl
  rw [hF_eq]
  have hbd : ∀ᵐ ξ : R2 ∂volume,
      ‖heatMult t ξ * (spatialProj Y hY (𝓕 f : L2R 2)) ξ‖ ≤
        Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) * ‖((𝓕 f : L2R 2) : R2 → ℂ) ξ‖ := by
    filter_upwards [spatialProj_coeFn Y hY (𝓕 f : L2R 2)] with ξ hξ
    rw [hξ]
    by_cases hmem : ξ ∈ Y
    · rw [Set.indicator_of_mem hmem, norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_heatMult_le_exp_of_ge ht hr (hYr ξ hmem))
        (norm_nonneg _)
    · rw [Set.indicator_of_notMem hmem, mul_zero, norm_zero]
      positivity
  calc ‖(memLp_mul_heatMult ht (spatialProj Y hY (𝓕 f : L2R 2))).toLp _‖
      ≤ Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) * ‖(𝓕 f : L2R 2)‖ :=
        norm_toLp_le_mul_norm (Real.exp_pos _).le _ (𝓕 f : L2R 2) hbd
    _ = Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) * ‖f‖ := by
        rw [Lp.norm_fourier_eq]

end HeatSemigroup

/-! ### Section 2: Exact `L¹ ∩ L²(ℂ)` Agreement with `FockBergerCoburn.heatTransform` -/

section HeatTransformAgreement

/-- Normalized 2D Gaussian heat kernel `K_t(w) = (4 π t)⁻¹ exp(-‖w‖² / (4 t))` on `ℂ`. -/
def heatKernelC (t : ℝ) (w : ℂ) : ℂ :=
  (((4 * Real.pi * t)⁻¹ * Real.exp (-‖w‖ ^ 2 / (4 * t)) : ℝ) : ℂ)

theorem heatKernelC_quarter (w : ℂ) :
    heatKernelC (1 / 4) w = (Real.pi⁻¹ : ℂ) * (Real.exp (-‖w‖ ^ 2) : ℂ) := by
  unfold heatKernelC
  have h1 : 4 * Real.pi * (1 / 4 : ℝ) = Real.pi := by ring
  have h2 : -‖w‖ ^ 2 / (4 * (1 / 4 : ℝ)) = -‖w‖ ^ 2 := by ring
  rw [h1, h2, Complex.ofReal_mul, Complex.ofReal_inv]

/-- `FockBergerCoburn.heatTransform g` is exact planar convolution with `heatKernelC (1 / 4)`. -/
theorem heatTransform_eq_conv (g : ℂ → ℂ) (z : ℂ) :
    heatTransform g z = ∫ w : ℂ, g w * heatKernelC (1 / 4) (z - w) := by
  unfold heatTransform
  rw [← integral_const_mul]
  congr 1 with w
  rw [heatKernelC_quarter]
  ring

theorem integrable_heatKernelC {t : ℝ} (ht : 0 < t) :
    Integrable (heatKernelC t) (volume : Measure ℂ) := by
  have hbase := integrable_exp_neg_mul_sq_norm_sub (c := (4 * t)⁻¹) (by positivity) 0
  have hreal : Integrable (fun w : ℂ => (4 * Real.pi * t)⁻¹ * Real.exp (-‖w‖ ^ 2 / (4 * t)))
      (volume : Measure ℂ) := by
    refine (hbase.const_mul (4 * Real.pi * t)⁻¹).congr (Eventually.of_forall fun w => ?_)
    simp only [sub_zero]
    congr 2
    ring
  exact hreal.ofReal

/-- **Exact Gaussian Fourier Transform:** `𝓕 (heatKernelC t) ξ = heatMultC t ξ` for `t > 0`. -/
theorem fourier_heatKernelC {t : ℝ} (ht : 0 < t) (ξ : ℂ) :
    𝓕 (heatKernelC t) ξ = heatMultC t ξ := by
  have hb : (0 : ℝ) < (((4 * t)⁻¹ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hg := fourier_gaussian_innerProductSpace (V := ℂ) hb ξ
  rw [Complex.finrank_real_complex] at hg
  have hhalf : ((2 : ℕ) : ℂ) / 2 = 1 := by norm_num
  rw [hhalf, Complex.cpow_one] at hg
  have hfun : heatKernelC t =
      fun v : ℂ => (((4 * Real.pi * t)⁻¹ : ℝ) : ℂ) *
        Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2) := by
    ext v
    unfold heatKernelC
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  rw [Real.fourier_eq] at hg
  rw [hfun, Real.fourier_eq]
  have hpull : (∫ v : ℂ, Real.fourierChar (-inner ℝ v ξ) •
      ((((4 * Real.pi * t)⁻¹ : ℝ) : ℂ) *
        Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2))) =
      (((4 * Real.pi * t)⁻¹ : ℝ) : ℂ) *
        ∫ v : ℂ, Real.fourierChar (-inner ℝ v ξ) •
          Complex.exp (-(((4 * t)⁻¹ : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2) := by
    rw [← integral_const_mul]
    congr 1 with v
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [hpull, hg]
  unfold heatMultC
  rw [Complex.ofReal_exp]
  have hcoef : (((4 * Real.pi * t)⁻¹ : ℝ) : ℂ) * ((Real.pi : ℂ) / (((4 * t)⁻¹ : ℝ) : ℂ)) = 1 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast
    field_simp [hpi, ht']
  have hexp : -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (((4 * t)⁻¹ : ℝ) : ℂ) =
      ((-4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast
    field_simp [ht']
  rw [← mul_assoc, hcoef, one_mul, hexp]

/-- Uniform `L¹ → L^∞` bound for `FockBergerCoburn.heatTransform`:
`‖H_{1/4} g(z)‖ ≤ π⁻¹ ∫ ‖g w‖ dA(w)`. -/
theorem norm_heatTransform_le_inv_pi_mul_l1 {g : ℂ → ℂ} (hg₁ : Integrable g volume) (z : ℂ) :
    ‖heatTransform g z‖ ≤ Real.pi⁻¹ * ∫ w : ℂ, ‖g w‖ := by
  rw [heatTransform, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  gcongr
  calc ‖∫ w : ℂ, g w * (Real.exp (-‖z - w‖ ^ 2) : ℂ)‖
      ≤ ∫ w : ℂ, ‖g w * (Real.exp (-‖z - w‖ ^ 2) : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w : ℂ, ‖g w‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hg₁.norm
          (Eventually.of_forall fun w => ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hexp : Real.exp (-‖z - w‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖z - w‖])
        calc ‖g w‖ * Real.exp (-‖z - w‖ ^ 2) ≤ ‖g w‖ * 1 :=
              mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
          _ = ‖g w‖ := mul_one _

private theorem integrable_prod_heatKernel_quarter {g : ℂ → ℂ} (hg₁ : Integrable g volume) :
    Integrable (fun p : ℂ × ℂ => g p.2 * heatKernelC (1 / 4) (p.1 - p.2))
      ((volume : Measure ℂ).prod volume) := by
  have hK := integrable_heatKernelC (t := 1 / 4) (by norm_num)
  have hbase : Integrable (fun p : ℂ × ℂ => heatKernelC (1 / 4) p.1 * g p.2)
      ((volume : Measure ℂ).prod volume) := hK.mul_prod hg₁
  have hcomp : Integrable (fun p : ℂ × ℂ => heatKernelC (1 / 4) (p.1 - p.2) * g p.2)
      ((volume : Measure ℂ).prod volume) :=
    (measurePreserving_sub_prod (volume : Measure ℂ) volume).integrable_comp_of_integrable hbase
  exact hcomp.congr (Eventually.of_forall fun p => mul_comm _ _)

/-- For every `g ∈ L¹(ℂ)`, `heatTransform g` is integrable on `ℂ`. -/
theorem integrable_heatTransform {g : ℂ → ℂ} (hg₁ : Integrable g volume) :
    Integrable (heatTransform g) (volume : Measure ℂ) := by
  have h1 : Integrable (fun z : ℂ => ∫ w : ℂ, g w * heatKernelC (1 / 4) (z - w))
      (volume : Measure ℂ) :=
    (integrable_prod_heatKernel_quarter hg₁).integral_prod_left
  exact h1.congr (Eventually.of_forall fun z => (heatTransform_eq_conv g z).symm)

/-- For every `g ∈ L¹(ℂ)`, `heatTransform g ∈ L²(ℂ)` (since `L¹ ∩ L^∞ ⊆ L²`). -/
theorem memLp_two_heatTransform {g : ℂ → ℂ} (hg₁ : Integrable g volume) :
    MemLp (heatTransform g) 2 (volume : Measure ℂ) := by
  have hH_int := integrable_heatTransform hg₁
  let C : ℝ := Real.pi⁻¹ * ∫ w : ℂ, ‖g w‖
  have hC_nn : 0 ≤ C := mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (integral_nonneg fun _ => norm_nonneg _)
  rw [memLp_two_iff_integrable_sq_norm hH_int.aestronglyMeasurable]
  refine (hH_int.norm.const_mul C).mono'
    (hH_int.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (norm_heatTransform_le_inv_pi_mul_l1 hg₁ z) (norm_nonneg _)

/-- **Convolution Fourier Identity for `FockBergerCoburn.heatTransform`:**
for every `g ∈ L¹(ℂ)` and `ξ : ℂ`, `𝓕 (heatTransform g) ξ = heatMultC (1 / 4) ξ * 𝓕 g ξ`. -/
theorem fourier_heatTransform_eq {g : ℂ → ℂ} (hg₁ : Integrable g volume) (ξ : ℂ) :
    𝓕 (heatTransform g) ξ = heatMultC (1 / 4) ξ * 𝓕 g ξ := by
  rw [← fourier_heatKernelC (t := 1 / 4) (by norm_num) ξ]
  have hbase := integrable_prod_heatKernel_quarter hg₁
  have hprod : Integrable (fun p : ℂ × ℂ =>
      (Real.fourierChar (-inner ℝ p.1 ξ) : ℂ) * (g p.2 * heatKernelC (1 / 4) (p.1 - p.2)))
      ((volume : Measure ℂ).prod volume) := by
    refine hbase.mono ?_ ?_
    · have hcont : Continuous (fun p : ℂ × ℂ => (Real.fourierChar (-inner ℝ p.1 ξ) : ℂ)) :=
        (continuous_induced_dom.comp Real.continuous_fourierChar).comp
          (continuous_neg.comp (continuous_inner.comp (continuous_fst.prodMk continuous_const)))
      exact hcont.aestronglyMeasurable.mul hbase.aestronglyMeasurable
    · filter_upwards with p
      rw [norm_mul, Circle.norm_coe, one_mul]
  have hchar : ∀ z w : ℂ, (Real.fourierChar (-inner ℝ z ξ) : ℂ) =
      (Real.fourierChar (-inner ℝ w ξ) : ℂ) * (Real.fourierChar (-inner ℝ (z - w) ξ) : ℂ) := by
    intro z w
    have hadd : -inner ℝ z ξ = -inner ℝ w ξ + -inner ℝ (z - w) ξ := by
      rw [inner_sub_left]; ring
    rw [hadd, AddChar.map_add_eq_mul, Circle.coe_mul]
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  calc ∫ z : ℂ, (Real.fourierChar (-inner ℝ z ξ) : ℂ) • heatTransform g z
      = ∫ z : ℂ, ∫ w : ℂ, (Real.fourierChar (-inner ℝ z ξ) : ℂ) *
          (g w * heatKernelC (1 / 4) (z - w)) := by
        congr 1 with z
        rw [heatTransform_eq_conv, smul_eq_mul, ← integral_const_mul]
    _ = ∫ w : ℂ, ∫ z : ℂ, (Real.fourierChar (-inner ℝ z ξ) : ℂ) *
          (g w * heatKernelC (1 / 4) (z - w)) := integral_integral_swap hprod
    _ = ∫ w : ℂ, ((Real.fourierChar (-inner ℝ w ξ) : ℂ) • g w) *
          ∫ z : ℂ, (Real.fourierChar (-inner ℝ (z - w) ξ) : ℂ) •
            heatKernelC (1 / 4) (z - w) := by
        congr 1 with w
        rw [← integral_const_mul]
        congr 1 with z
        rw [hchar z w, smul_eq_mul, smul_eq_mul]
        ring
    _ = ∫ w : ℂ, ((Real.fourierChar (-inner ℝ w ξ) : ℂ) • g w) *
          ∫ u : ℂ, (Real.fourierChar (-inner ℝ u ξ) : ℂ) • heatKernelC (1 / 4) u := by
        congr 1 with w
        rw [integral_sub_right_eq_self
          (fun u : ℂ => (Real.fourierChar (-inner ℝ u ξ) : ℂ) • heatKernelC (1 / 4) u) w]
    _ = (∫ w : ℂ, (Real.fourierChar (-inner ℝ w ξ) : ℂ) • g w) *
          ∫ u : ℂ, (Real.fourierChar (-inner ℝ u ξ) : ℂ) • heatKernelC (1 / 4) u :=
        integral_mul_const _ _
    _ = (∫ u : ℂ, (Real.fourierChar (-inner ℝ u ξ) : ℂ) • heatKernelC (1 / 4) u) *
          ∫ w : ℂ, (Real.fourierChar (-inner ℝ w ξ) : ℂ) • g w := mul_comm _ _

/-- Public `L¹ ∩ L²` Fourier transform agreement on `ℂ`. -/
theorem fourier_ae_eq_L2_C {f : ℂ → ℂ} (h₁ : Integrable f volume) (h₂ : MemLp f 2 volume) :
    𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : LpC 2) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g hg hgc
  let φ := (hgc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hflip : (innerₗ ℂ).flip = innerₗ ℂ := by
    ext x y; exact real_inner_comm x y
  have hswap : ∫ x, 𝓕 f x * φ x = ∫ x, f x * (𝓕 φ) x := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ)) (L := innerₗ ℂ)
      (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁ φ.integrable
    rw [hflip] at h
    simp_rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simpa only [ContinuousLinearMap.mul_apply', VectorFourier.fourierIntegral,
      innerₗ_apply_apply] using h
  have hd := congrArg (fun d : TemperedDistribution ℂ ℂ => d φ)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
    at hd
  calc (∫ x, g x • 𝓕 f x)
      = ∫ x, 𝓕 f x * φ x := by
        congr with x; rw [Complex.real_smul, mul_comm]; rfl
    _ = ∫ x, f x * 𝓕 φ x := hswap
    _ = ∫ x, 𝓕 φ x * h₂.toLp f x := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx, mul_comm]
    _ = ∫ x, g x • (𝓕 (h₂.toLp f) : LpC 2) x := by
        rw [hd]; simp only [Complex.real_smul]; rfl

/-- **Exact `L²(ℂ)` Identification of `heatFlowC (1 / 4)` with `FockBergerCoburn.heatTransform`:**
for every `g ∈ L¹(ℂ) ∩ L²(ℂ)`, the `t = 1/4` Gaussian Fourier multiplier `heatFlowC (1 / 4)`
equals `(memLp_two_heatTransform hg₁).toLp (heatTransform g)` in `L²(ℂ)`. -/
theorem heatFlowC_quarter_eq_toLp_heatTransform {g : ℂ → ℂ} (hg₁ : Integrable g volume)
    (hg₂ : MemLp g 2 volume) :
    heatFlowC (1 / 4) (by norm_num) (hg₂.toLp g) =
      (memLp_two_heatTransform hg₁).toLp (heatTransform g) := by
  apply (Lp.fourierTransformₗᵢ ℂ ℂ).injective
  apply Lp.ext
  have h1 := fourier_heatFlowC_coeFn (by norm_num : (0 : ℝ) ≤ 1 / 4) (hg₂.toLp g)
  have h2 := fourier_ae_eq_L2_C (integrable_heatTransform hg₁) (memLp_two_heatTransform hg₁)
  have h3 := fourier_ae_eq_L2_C hg₁ hg₂
  filter_upwards [h1, h2, h3] with ξ hξ1 hξ2 hξ3
  change ((𝓕 (heatFlowC (1 / 4) (by norm_num) (hg₂.toLp g)) : LpC 2) : ℂ → ℂ) ξ =
    ((𝓕 ((memLp_two_heatTransform hg₁).toLp (heatTransform g)) : LpC 2) : ℂ → ℂ) ξ
  rw [hξ1, ← hξ2, ← hξ3, fourier_heatTransform_eq hg₁ ξ]

/-- Pointwise a.e. `L²(ℂ)` agreement between `heatFlowC (1 / 4)` and `heatTransform`. -/
theorem heatFlowC_quarter_eq_heatTransform_ae {g : ℂ → ℂ} (hg₁ : Integrable g volume)
    (hg₂ : MemLp g 2 volume) :
    (heatFlowC (1 / 4) (by norm_num) (hg₂.toLp g) : ℂ → ℂ) =ᵐ[volume] heatTransform g := by
  rw [heatFlowC_quarter_eq_toLp_heatTransform hg₁ hg₂]
  exact (memLp_two_heatTransform hg₁).coeFn_toLp

/-- **`L²(ℂ)` Contraction of `FockBergerCoburn.heatTransform`:**
for every `g ∈ L¹(ℂ) ∩ L²(ℂ)`, `‖H_{1/4} g‖_{L²(ℂ)} ≤ ‖g‖_{L²(ℂ)}`. -/
theorem norm_heatTransform_L2_le {g : ℂ → ℂ} (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ‖(memLp_two_heatTransform hg₁).toLp (heatTransform g)‖ ≤ ‖hg₂.toLp g‖ := by
  rw [← heatFlowC_quarter_eq_toLp_heatTransform hg₁ hg₂]
  exact norm_heatFlowC_apply_le (by norm_num) (hg₂.toLp g)

end HeatTransformAgreement

/-! ### Section 3: Commutation with Beurling–Ahlfors, Heat–FUP Synergy & Supercritical Beltrami -/

section HeatBeurlingFUP

theorem spectralProj_idempotent (Y : Set R2) (hY : MeasurableSet Y) :
    spectralProj Y hY * spectralProj Y hY = spectralProj Y hY := by
  ext1 f
  apply (Lp.fourierTransformₗᵢ R2 ℂ).injective
  change (𝓕 (spectralProj Y hY (spectralProj Y hY f)) : L2R 2) =
    (𝓕 (spectralProj Y hY f) : L2R 2)
  rw [fourier_spectralProj Y hY, fourier_spectralProj Y hY]
  exact congrArg (fun T : L2R 2 →L[ℂ] L2R 2 => T (𝓕 f)) (spatialProj_mul_self Y hY)

/-- **Exact Commutation of Gaussian Heat Flow & Beurling–Ahlfors Transform (`B`):**
`heatFlowR2 t ∘ B = B ∘ heatFlowR2 t` on `L²(ℝ²)`. -/
theorem heatFlowR2_comm_beurlingR2 {t : ℝ} (ht : 0 ≤ t) :
    heatFlowR2 t ht * beurlingR2CLM = beurlingR2CLM * heatFlowR2 t ht := by
  ext1 f
  apply (Lp.fourierTransformₗᵢ R2 ℂ).injective
  change (𝓕 (heatFlowR2 t ht (beurlingR2 f)) : L2R 2) =
    (𝓕 (beurlingR2 (heatFlowR2 t ht f)) : L2R 2)
  apply Lp.ext
  filter_upwards [fourier_heatFlowR2_coeFn ht (beurlingR2 f),
    fourier_beurlingR2_coeFn f,
    fourier_beurlingR2_coeFn (heatFlowR2 t ht f),
    fourier_heatFlowR2_coeFn ht f] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- **Exact Commutation of Gaussian Heat Flow & `B⁻¹`:**
`heatFlowR2 t ∘ B⁻¹ = B⁻¹ ∘ heatFlowR2 t` on `L²(ℝ²)`. -/
theorem heatFlowR2_comm_beurlingR2Symm {t : ℝ} (ht : 0 ≤ t) :
    heatFlowR2 t ht * beurlingR2SymmCLM = beurlingR2SymmCLM * heatFlowR2 t ht := by
  ext1 f
  apply (Lp.fourierTransformₗᵢ R2 ℂ).injective
  change (𝓕 (heatFlowR2 t ht (beurlingR2.symm f)) : L2R 2) =
    (𝓕 (beurlingR2.symm (heatFlowR2 t ht f)) : L2R 2)
  apply Lp.ext
  filter_upwards [fourier_heatFlowR2_coeFn ht (beurlingR2.symm f),
    fourier_beurlingR2_symm_coeFn f,
    fourier_beurlingR2_symm_coeFn (heatFlowR2 t ht f),
    fourier_heatFlowR2_coeFn ht f] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- **Exact Commutation of Gaussian Heat Flow & Spectral Projections:**
`heatFlowR2 t ∘ P_Y = P_Y ∘ heatFlowR2 t` on `L²(ℝ²)`. -/
theorem heatFlowR2_comm_spectralProj {t : ℝ} (ht : 0 ≤ t) (Y : Set R2) (hY : MeasurableSet Y) :
    heatFlowR2 t ht * spectralProj Y hY = spectralProj Y hY * heatFlowR2 t ht := by
  ext1 f
  apply (Lp.fourierTransformₗᵢ R2 ℂ).injective
  change (𝓕 (heatFlowR2 t ht (spectralProj Y hY f)) : L2R 2) =
    (𝓕 (spectralProj Y hY (heatFlowR2 t ht f)) : L2R 2)
  rw [fourier_spectralProj Y hY (heatFlowR2 t ht f)]
  apply Lp.ext
  have hL := fourier_heatFlowR2_coeFn ht (spectralProj Y hY f)
  rw [fourier_spectralProj Y hY f] at hL
  filter_upwards [hL, spatialProj_coeFn Y hY (𝓕 f : L2R 2),
    spatialProj_coeFn Y hY (𝓕 (heatFlowR2 t ht f) : L2R 2),
    fourier_heatFlowR2_coeFn ht f] with ξ h1 h2 h3 h4
  rw [h1, h2, h3]
  by_cases hξ : ξ ∈ Y
  · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, h4]
  · simp [Set.indicator, hξ]

/-- **Exact Commutation of Gaussian Heat Flow & Complex Conjugation (`conjR2`):**
since `heatMult t` is real and even (`heatMult t (-ξ) = heatMult t ξ`),
`H_t ∘ conj = conj ∘ H_t`. -/
theorem heatFlowR2_comm_conjR2 {t : ℝ} (ht : 0 ≤ t) :
    ((heatFlowR2 t ht).restrictScalars ℝ).comp conjR2CLM =
      conjR2CLM.comp ((heatFlowR2 t ht).restrictScalars ℝ) := by
  ext1 f
  apply (Lp.fourierTransformₗᵢ R2 ℂ).injective
  change (𝓕 (heatFlowR2 t ht (conjR2 f)) : L2R 2) = (𝓕 (conjR2 (heatFlowR2 t ht f)) : L2R 2)
  rw [fourier_conjR2 (heatFlowR2 t ht f)]
  apply Lp.ext
  have h1 := fourier_heatFlowR2_coeFn ht (conjR2 f)
  rw [fourier_conjR2 f] at h1
  have h2 := conjR2_coeFn (negR2 (𝓕 f : L2R 2))
  have h3 := negR2_coeFn (𝓕 f : L2R 2)
  have h4 := conjR2_coeFn (negR2 (𝓕 (heatFlowR2 t ht f) : L2R 2))
  have h5 := negR2_coeFn (𝓕 (heatFlowR2 t ht f) : L2R 2)
  have h6 := (Measure.measurePreserving_neg (volume : Measure R2)).quasiMeasurePreserving.ae_eq_comp
    (fourier_heatFlowR2_coeFn ht f)
  filter_upwards [h1, h2, h3, h4, h5, h6] with ξ hξ1 hξ2 hξ3 hξ4 hξ5 hξ6
  dsimp only [Function.comp_apply] at hξ6
  rw [hξ1, hξ2, hξ3, hξ4, hξ5, hξ6, map_mul, star_heatMult, heatMult_neg]

/-- **Operator-Norm Factorization for Heat–Beurling–FUP:**
for any measurable `X, Y ⊆ ℝ²`, `t ≥ 0`, `r ≥ 0` with `Y ⊆ {ξ | r ≤ ‖ξ‖}`,
`‖P_X H_t B P_Y‖ ≤ exp(-4 π² t r²) · ‖P_X P_Y‖`. -/
theorem norm_spatialProj_heatFlowR2_beurlingR2_spectralProj_le {t r : ℝ} (ht : 0 ≤ t)
    (hr : 0 ≤ r) (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hYr : ∀ ξ ∈ Y, r ≤ ‖ξ‖) :
    ‖spatialProj X hX * heatFlowR2 t ht * beurlingR2CLM * spectralProj Y hY‖ ≤
      Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) * ‖spatialProj X hX * spectralProj Y hY‖ := by
  have hfac : spatialProj X hX * heatFlowR2 t ht * beurlingR2CLM * spectralProj Y hY =
      (spatialProj X hX * beurlingR2CLM * spectralProj Y hY) *
        (heatFlowR2 t ht * spectralProj Y hY) := by
    calc spatialProj X hX * heatFlowR2 t ht * beurlingR2CLM * spectralProj Y hY
        = spatialProj X hX * (heatFlowR2 t ht * beurlingR2CLM) * spectralProj Y hY := by
          simp only [mul_assoc]
      _ = spatialProj X hX * (beurlingR2CLM * heatFlowR2 t ht) * spectralProj Y hY := by
          rw [heatFlowR2_comm_beurlingR2 ht]
      _ = spatialProj X hX * beurlingR2CLM * (heatFlowR2 t ht * spectralProj Y hY) := by
          simp only [mul_assoc]
      _ = spatialProj X hX * beurlingR2CLM *
            (heatFlowR2 t ht * (spectralProj Y hY * spectralProj Y hY)) := by
          rw [spectralProj_idempotent Y hY]
      _ = spatialProj X hX * beurlingR2CLM *
            ((heatFlowR2 t ht * spectralProj Y hY) * spectralProj Y hY) := by
          simp only [mul_assoc]
      _ = spatialProj X hX * beurlingR2CLM *
            ((spectralProj Y hY * heatFlowR2 t ht) * spectralProj Y hY) := by
          rw [heatFlowR2_comm_spectralProj ht Y hY]
      _ = (spatialProj X hX * beurlingR2CLM * spectralProj Y hY) *
            (heatFlowR2 t ht * spectralProj Y hY) := by
          simp only [mul_assoc]
  rw [hfac]
  calc ‖(spatialProj X hX * beurlingR2CLM * spectralProj Y hY) *
          (heatFlowR2 t ht * spectralProj Y hY)‖
      ≤ ‖spatialProj X hX * beurlingR2CLM * spectralProj Y hY‖ *
          ‖heatFlowR2 t ht * spectralProj Y hY‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖spatialProj X hX * spectralProj Y hY‖ *
          ‖heatFlowR2 t ht * spectralProj Y hY‖ := by
        rw [norm_spatialProj_beurlingR2_spectralProj_eq X Y hX hY]
    _ ≤ ‖spatialProj X hX * spectralProj Y hY‖ * Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_heatFlowR2_spectralProj_annulus_le ht hr hY hYr)
          (norm_nonneg _)
    _ = Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) * ‖spatialProj X hX * spectralProj Y hY‖ :=
        mul_comm _ _

/-- **Astala–Päivärinta Conjugate-Linear Heat–Beurling–FUP Bound:**
`‖P_X H_t conj B P_Y‖_ℝ ≤ exp(-4 π² t r²) · ‖P_X P_{-Y}‖_ℂ`. -/
theorem norm_spatialProj_heatFlowR2_conjR2_beurlingR2_spectralProj_le {t r : ℝ} (ht : 0 ≤ t)
    (hr : 0 ≤ r) (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hYr : ∀ ξ ∈ Y, r ≤ ‖ξ‖) :
    ‖((spatialProj X hX).restrictScalars ℝ).comp
        (((heatFlowR2 t ht).restrictScalars ℝ).comp
          (conjR2CLM.comp
            ((beurlingR2CLM.restrictScalars ℝ).comp
              ((spectralProj Y hY).restrictScalars ℝ))))‖ ≤
      Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) * ‖spatialProj X hX * spectralProj (-Y) hY.neg‖ := by
  let A : L2R 2 →L[ℝ] L2R 2 :=
    ((spatialProj X hX).restrictScalars ℝ).comp
      (conjR2CLM.comp
        ((beurlingR2CLM.restrictScalars ℝ).comp
          ((spectralProj Y hY).restrictScalars ℝ)))
  let D : L2R 2 →L[ℝ] L2R 2 := (heatFlowR2 t ht * spectralProj Y hY).restrictScalars ℝ
  have hfac : ((spatialProj X hX).restrictScalars ℝ).comp
      (((heatFlowR2 t ht).restrictScalars ℝ).comp
        (conjR2CLM.comp
          ((beurlingR2CLM.restrictScalars ℝ).comp
            ((spectralProj Y hY).restrictScalars ℝ)))) = A.comp D := by
    ext1 f
    dsimp only [A, D]
    have hconj : heatFlowR2 t ht (conjR2 (beurlingR2 (spectralProj Y hY f))) =
        conjR2 (heatFlowR2 t ht (beurlingR2 (spectralProj Y hY f))) :=
      congrArg (fun T : L2R 2 →L[ℝ] L2R 2 => T (beurlingR2 (spectralProj Y hY f)))
        (heatFlowR2_comm_conjR2 ht)
    have hB : heatFlowR2 t ht (beurlingR2 (spectralProj Y hY f)) =
        beurlingR2 (heatFlowR2 t ht (spectralProj Y hY f)) :=
      congrArg (fun T : L2R 2 →L[ℂ] L2R 2 => T (spectralProj Y hY f))
        (heatFlowR2_comm_beurlingR2 ht)
    have hPY : spectralProj Y hY (heatFlowR2 t ht (spectralProj Y hY f)) =
        heatFlowR2 t ht (spectralProj Y hY f) := by
      have h1 := congrArg (fun T : L2R 2 →L[ℂ] L2R 2 => T (spectralProj Y hY f))
        (heatFlowR2_comm_spectralProj ht Y hY).symm
      have h2 := congrArg (fun T : L2R 2 →L[ℂ] L2R 2 => T f) (spectralProj_idempotent Y hY)
      change spectralProj Y hY (heatFlowR2 t ht (spectralProj Y hY f)) =
        heatFlowR2 t ht (spectralProj Y hY (spectralProj Y hY f)) at h1
      change spectralProj Y hY (spectralProj Y hY f) = spectralProj Y hY f at h2
      rw [h1, h2]
    change spatialProj X hX (heatFlowR2 t ht (conjR2 (beurlingR2 (spectralProj Y hY f)))) =
      spatialProj X hX (conjR2 (beurlingR2 (spectralProj Y hY
        (heatFlowR2 t ht (spectralProj Y hY f)))))
    rw [hconj, hB, hPY]
  rw [hfac]
  have hD_norm : ‖D‖ ≤ Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun f => ?_
    change ‖(heatFlowR2 t ht * spectralProj Y hY) f‖ ≤ _
    exact (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (norm_heatFlowR2_spectralProj_annulus_le ht hr hY hYr)
        (norm_nonneg f))
  have hA_eq : ‖A‖ = ‖spatialProj X hX * spectralProj (-Y) hY.neg‖ :=
    norm_spatialProj_conjR2_beurlingR2_spectralProj_eq X Y hX hY
  calc ‖A.comp D‖ ≤ ‖A‖ * ‖D‖ := ContinuousLinearMap.opNorm_comp_le A D
    _ = ‖spatialProj X hX * spectralProj (-Y) hY.neg‖ * ‖D‖ := by rw [hA_eq]
    _ ≤ ‖spatialProj X hX * spectralProj (-Y) hY.neg‖ *
          Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) :=
        mul_le_mul_of_nonneg_left hD_norm (norm_nonneg _)
    _ = Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) *
          ‖spatialProj X hX * spectralProj (-Y) hY.neg‖ := mul_comm _ _

/-- **Combined Gaussian Heat-Flow × Beurling–Ahlfors × 2D Cohen Fractal Uncertainty Principle:**
for every porosity `ν > 0`, there exist `β, C, h₀ > 0` (`h₀ ≤ 1/100`) such that for every scale
`h ∈ (0, h₀)`, every `ν`-ball-porous `X ⊆ [-1, 1]²`, every `ν`-line-porous `Y ⊆ [-h⁻¹, h⁻¹]²`,
every heat time `t ≥ 0`, and every annular radius `r ≥ 0` with `Y ⊆ {ξ | r ≤ ‖ξ‖}`:
1. `‖P_X H_t B P_Y‖ ≤ exp(-4 π² t r²) · C h^β`, AND
2. `‖P_X H_t conj B P_Y‖_ℝ ≤ exp(-4 π² t r²) · C h^β`. -/
theorem heat_beurling_fractal_uncertainty_principle (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ∀ {t r : ℝ} (ht : 0 ≤ t), 0 ≤ r → (∀ ξ ∈ Y, r ≤ ‖ξ‖) →
          ‖spatialProj X hX * heatFlowR2 t ht * beurlingR2CLM * spectralProj Y hY‖ ≤
            Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) * (C * h ^ β) ∧
          ‖((spatialProj X hX).restrictScalars ℝ).comp
              (((heatFlowR2 t ht).restrictScalars ℝ).comp
                (conjR2CLM.comp
                  ((beurlingR2CLM.restrictScalars ℝ).comp
                    ((spectralProj Y hY).restrictScalars ℝ))))‖ ≤
            Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) * (C * h ^ β) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀, hh₀_le, hfup⟩ := fup_spatial_spectral_contraction (d := 2) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀, hh₀_le,
    fun h X Y hX hY hh hXcube hXpor hYcube hYpor t r ht hr hYr => ?_⟩
  obtain ⟨hbd, -⟩ := hfup h X Y hX hY hh hXcube hXpor hYcube hYpor
  have hYneg_cube : -Y ⊆ cube (-h⁻¹) h⁻¹ := by
    rw [← neg_cube_symm h⁻¹]
    exact Set.neg_subset_neg.mpr hYcube
  obtain ⟨hbd_neg, -⟩ :=
    hfup h X (-Y) hX hY.neg hh hXcube hXpor hYneg_cube (porousOnLines_neg hYpor)
  constructor
  · exact (norm_spatialProj_heatFlowR2_beurlingR2_spectralProj_le ht hr X Y hX hY hYr).trans
      (mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le)
  · exact (norm_spatialProj_heatFlowR2_conjR2_beurlingR2_spectralProj_le ht hr X Y hX hY hYr).trans
      (mul_le_mul_of_nonneg_left hbd_neg (Real.exp_pos _).le)

/-- **Heat-Regularized Supercritical Beltrami Closed-Form Inversion:**
for EVERY porosity `ν > 0` and EVERY arbitrarily large contrast bound `M ≥ 0` (no `‖μ‖_∞ < 1`
ellipticity barrier!), there exists `hStar > 0` such that at every scale `h ∈ (0, hStar)`,
every `ν`-ball-porous `X ⊆ [-1, 1]²`, every `ν`-line-porous `Y ⊆ [-h⁻¹, h⁻¹]²`, every heat
time `t ≥ 0`, every annular radius `r ≥ 0` with `Y ⊆ {ξ | r ≤ ‖ξ‖}`, and every `μ ∈ L^∞(ℝ²)`
supported on `X` with `‖μ‖ ≤ M`, the heat-smoothed Beltrami operator
`T_t = M_μ H_t B P_Y` contracts with `‖T_t‖ ≤ (1 / 2) exp(-4 π² t r²) ≤ 1 / 2`, admitting
unique closed-form Neumann solution `u = ∑' n, T_t^n g` with accelerated convergence error
`‖u - ∑_{n < N} T_t^n g‖ ≤ 2 * ((1 / 2) * exp(-4 π² t r²))^N * ‖g‖`. -/
theorem supercritical_heat_beltrami_masked_closedForm (ν : ℝ) (hν : 0 < ν) (M : ℝ) (hM : 0 ≤ M) :
    ∃ (β C hStar : ℝ), 0 < β ∧ 0 < C ∧ 0 < hStar ∧ hStar ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R2) (_hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 hStar →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ∀ {t r : ℝ} (ht : 0 ≤ t), 0 ≤ r → (∀ ξ ∈ Y, r ≤ ‖ξ‖) →
        ∀ (μ : Lp ℂ ∞ (volume : Measure R2)),
          ‖μ‖ ≤ M → (μ : R2 → ℂ) =ᵐ[volume.restrict Xᶜ] 0 →
          let T := mulR2CLM μ * heatFlowR2 t ht * beurlingR2CLM * spectralProj Y hY
          let q := (1 / 2 : ℝ) * Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2)
          ‖T‖ ≤ q ∧ q ≤ 1 / 2 ∧
          ∀ g : L2R 2,
            let u := neumannInverse T g
            u = ∑' n : ℕ, (T ^ n) g ∧
            u - T u = g ∧
            (∀ u' : L2R 2, u' - T u' = g → u' = u) ∧
            ‖u‖ ≤ 2 * ‖g‖ ∧
            (∀ N : ℕ, ‖u - ∑ n ∈ Finset.range N, (T ^ n) g‖ ≤ 2 * q ^ N * ‖g‖) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀, hh₀_le, hfup⟩ := heat_beurling_fractal_uncertainty_principle ν hν
  let h₁ : ℝ := (2 * C * (M + 1)) ^ (-β⁻¹)
  have hbase_pos : 0 < 2 * C * (M + 1) := by positivity
  have hh₁_pos : 0 < h₁ := Real.rpow_pos_of_pos hbase_pos _
  let hStar : ℝ := min h₀ h₁
  have hhStar_pos : 0 < hStar := lt_min hh₀ hh₁_pos
  have hhStar_le : hStar ≤ 1 / 100 := (min_le_left _ _).trans hh₀_le
  refine ⟨β, C, hStar, hβ, hC, hhStar_pos, hhStar_le, ?_⟩
  intro h X Y hX hY hh hXcube hXpor hYcube hYpor t r ht hr hYr μ hμM hμsupp
  have hh₀_mem : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have hh_lt_h₁ : h < h₁ := hh.2.trans_le (min_le_right _ _)
  have hh_pow : h ^ β < (2 * C * (M + 1))⁻¹ := by
    have hpow_le : h ^ β < h₁ ^ β := Real.rpow_lt_rpow hh.1.le hh_lt_h₁ hβ
    have hh₁_pow : h₁ ^ β = (2 * C * (M + 1))⁻¹ := by
      dsimp only [h₁]
      rw [← Real.rpow_mul hbase_pos.le, neg_mul, inv_mul_cancel₀ hβ.ne', Real.rpow_neg_one]
    rwa [hh₁_pow] at hpow_le
  have hMCh : M * (C * h ^ β) ≤ 1 / 2 := by
    have h1 : (M + 1) * (C * h ^ β) ≤ (M + 1) * (C * (2 * C * (M + 1))⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh_pow.le hC.le) (by positivity)
    have h2 : (M + 1) * (C * (2 * C * (M + 1))⁻¹) = 1 / 2 := by
      have hCne : C ≠ 0 := hC.ne'
      have hMne : M + 1 ≠ 0 := by positivity
      field_simp [hCne, hMne]
    have h3 : M * (C * h ^ β) ≤ (M + 1) * (C * h ^ β) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC.le (Real.rpow_nonneg hh.1.le _))
    linarith
  obtain ⟨hFUP, -⟩ := hfup h X Y hX hY hh₀_mem hXcube hXpor hYcube hYpor ht hr hYr
  let T : L2R 2 →L[ℂ] L2R 2 :=
    mulR2CLM μ * heatFlowR2 t ht * beurlingR2CLM * spectralProj Y hY
  let q : ℝ := (1 / 2 : ℝ) * Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2)
  have hexp_le1 : Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hnn : 0 ≤ 4 * Real.pi ^ 2 * t * r ^ 2 := by positivity
    linarith
  have hq_le_half : q ≤ 1 / 2 := by
    dsimp only [q]
    linarith [mul_le_mul_of_nonneg_left hexp_le1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hT_le_q : ‖T‖ ≤ q := by
    have hfac : T = mulR2CLM μ *
        (spatialProj X hX * heatFlowR2 t ht * beurlingR2CLM * spectralProj Y hY) := by
      dsimp only [T]
      conv_lhs => rw [mulR2CLM_comp_spatialProj_of_ae_zero_compl hX hμsupp]
      simp only [mul_assoc]
    rw [hfac]
    have hle1 : ‖mulR2CLM μ *
        (spatialProj X hX * heatFlowR2 t ht * beurlingR2CLM * spectralProj Y hY)‖ ≤
        ‖mulR2CLM μ‖ *
          ‖spatialProj X hX * heatFlowR2 t ht * beurlingR2CLM * spectralProj Y hY‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hle2 : ‖mulR2CLM μ‖ ≤ M := (norm_mulR2CLM_le μ).trans hμM
    have hle3 : ‖mulR2CLM μ‖ *
        ‖spatialProj X hX * heatFlowR2 t ht * beurlingR2CLM * spectralProj Y hY‖ ≤
        M * (Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) * (C * h ^ β)) :=
      mul_le_mul hle2 hFUP (norm_nonneg _) hM
    have hle4 : M * (Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) * (C * h ^ β)) ≤ q := by
      have hre : M * (Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) * (C * h ^ β)) =
          (M * (C * h ^ β)) * Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2) := by ring
      rw [hre]
      exact mul_le_mul_of_nonneg_right hMCh (Real.exp_pos _).le
    exact hle1.trans (hle3.trans hle4)
  have hT_lt1 : ‖T‖ < 1 := hT_le_q.trans_lt (by linarith)
  have h1q : (1 - ‖T‖)⁻¹ ≤ 2 := by
    have hden : (1 / 2 : ℝ) ≤ 1 - ‖T‖ := by linarith
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hden
    norm_num at hinv
    exact hinv
  refine ⟨hT_le_q, hq_le_half, fun g => ?_⟩
  refine ⟨neumannInverse_apply_eq hT_lt1 g, neumannInverse_solves hT_lt1 g,
    fun u' hu' => eq_neumannInverse_of_fixedPoint hT_lt1 hu', ?_, fun N => ?_⟩
  · calc ‖neumannInverse T g‖
        ≤ ‖neumannInverse T‖ * ‖g‖ := (neumannInverse T).le_opNorm g
      _ ≤ (1 - ‖T‖)⁻¹ * ‖g‖ :=
          mul_le_mul_of_nonneg_right (norm_neumannInverse_le hT_lt1) (norm_nonneg g)
      _ ≤ 2 * ‖g‖ := mul_le_mul_of_nonneg_right h1q (norm_nonneg g)
  · have htrunc := norm_neumannInverse_sub_partial_le hT_lt1 N
    have hsum_eq : (∑ n ∈ Finset.range N, T ^ n) g = ∑ n ∈ Finset.range N, (T ^ n) g := by
      simp
    have hdiff : neumannInverse T g - ∑ n ∈ Finset.range N, (T ^ n) g =
        (neumannInverse T - ∑ n ∈ Finset.range N, T ^ n) g := by
      rw [sub_apply, hsum_eq]
    rw [hdiff]
    have hpow : ‖T‖ ^ N ≤ q ^ N := pow_le_pow_left₀ (norm_nonneg T) hT_le_q N
    have hmul : ‖T‖ ^ N / (1 - ‖T‖) ≤ 2 * q ^ N := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul h1q hpow (pow_nonneg (norm_nonneg T) N) (by norm_num)
    calc ‖(neumannInverse T - ∑ n ∈ Finset.range N, T ^ n) g‖
        ≤ ‖neumannInverse T - ∑ n ∈ Finset.range N, T ^ n‖ * ‖g‖ :=
          ContinuousLinearMap.le_opNorm _ g
      _ ≤ (‖T‖ ^ N / (1 - ‖T‖)) * ‖g‖ :=
          mul_le_mul_of_nonneg_right htrunc (norm_nonneg g)
      _ ≤ 2 * q ^ N * ‖g‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg g)

end HeatBeurlingFUP

/-! ### Section 4: Sharp Fock–Toeplitz vs. `L^∞`/Beltrami–FUP Dichotomy -/

section FockBeurlingDichotomy

/-- `FockBergerCoburn.heatTransform` depends only on the a.e. equivalence class of `g`. -/
theorem heatTransform_congr_ae {g₁ g₂ : ℂ → ℂ} (h : g₁ =ᵐ[volume] g₂) (z : ℂ) :
    heatTransform g₁ z = heatTransform g₂ z := by
  unfold heatTransform
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h] with w hw
  rw [hw]

/-- **A.e.-Bounded Symbols Have Bounded `t = 1/4` Heat Transform:**
if `‖g w‖ ≤ M` for a.e. `w : ℂ`, then `‖heatTransform g z‖ ≤ M` for EVERY `z : ℂ`. -/
theorem norm_heatTransform_le_of_ae_norm_le {g : ℂ → ℂ} {M : ℝ}
    (hM : ∀ᵐ w : ℂ ∂volume, ‖g w‖ ≤ M) (z : ℂ) :
    ‖heatTransform g z‖ ≤ M := by
  have hG : Integrable (fun w : ℂ => Real.exp (-‖z - w‖ ^ 2)) := by
    refine (integrable_exp_neg_mul_sq_norm_sub (c := 1) one_pos z).congr
      (Eventually.of_forall fun w => ?_)
    simp only [neg_mul, one_mul, norm_sub_rev w z]
  have hGi : ∫ w : ℂ, Real.exp (-‖z - w‖ ^ 2) = Real.pi := by
    have h := integral_exp_neg_mul_sq_norm_sub (c := 1) one_pos z
    simp only [neg_mul, one_mul, div_one, norm_sub_rev _ z] at h
    exact h
  rw [heatTransform, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hle : ‖∫ w : ℂ, g w * (Real.exp (-‖z - w‖ ^ 2) : ℂ)‖ ≤ M * Real.pi := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← hGi, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hG.const_mul M) ?_
    filter_upwards [hM] with w hw
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
  calc Real.pi⁻¹ * ‖∫ w : ℂ, g w * (Real.exp (-‖z - w‖ ^ 2) : ℂ)‖
      ≤ Real.pi⁻¹ * (M * Real.pi) := by gcongr
    _ = M := by field_simp [Real.pi_ne_zero]

/-- **A.e.-Bounded Symbols Satisfy `ToeplitzBounded`:**
since `fockMeasure ≪ volume`, any `g ∈ L^∞(ℂ)` (a.e.-bounded w.r.t. Lebesgue measure) yields a
bounded Berezin–Toeplitz form on Fock space `F²(ℂ)`. -/
theorem toeplitzBounded_of_ae_norm_le {g : ℂ → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ z : ℂ ∂volume, ‖g z‖ ≤ M) :
    ToeplitzBounded g := by
  have hMf : ∀ᵐ z : ℂ ∂fockMeasure, ‖g z‖ ≤ M :=
    (withDensity_absolutelyContinuous volume _) hM
  refine ⟨M, fun m m' b c b' d => ?_⟩
  have hf := memLp_combo b c
  have hφ := memLp_combo b' d
  have hint : Integrable (fun z => ‖combo b c z‖ * ‖combo b' d z‖) fockMeasure := by
    have := hf.norm.integrable_mul hφ.norm
    simpa [Pi.mul_def] using this
  calc ‖∫ z, g z * combo b c z * (starRingEnd ℂ) (combo b' d z) ∂fockMeasure‖
      ≤ ∫ z, ‖g z * combo b c z * (starRingEnd ℂ) (combo b' d z)‖ ∂fockMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, M * (‖combo b c z‖ * ‖combo b' d z‖) ∂fockMeasure := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hint.const_mul M) ?_
        filter_upwards [hMf] with z hz
        simp only [norm_mul, Complex.norm_conj]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hz (by positivity)
    _ = M * ∫ z, ‖combo b c z‖ * ‖combo b' d z‖ ∂fockMeasure := integral_const_mul _ _
    _ ≤ M * (l2Norm (combo b c) * l2Norm (combo b' d)) := by
        gcongr; exact integral_norm_mul_norm_le hf hφ
    _ = M * l2Norm (combo b c) * l2Norm (combo b' d) := by ring

/-- **Every `μ ∈ L^∞(ℂ)` Satisfies BOTH Sides of Berger–Coburn:**
bounded Fock Toeplitz form (`ToeplitzBounded μ`) AND uniformly bounded `t = 1/4` heat transform
(`∀ z, ‖heatTransform μ z‖ ≤ ‖μ‖`). -/
theorem lp_top_fock_toeplitz_and_heat_bounded (μ : LpC ∞) :
    ToeplitzBounded (μ : ℂ → ℂ) ∧ ∀ z : ℂ, ‖heatTransform (μ : ℂ → ℂ) z‖ ≤ ‖μ‖ := by
  have hae : ∀ᵐ z : ℂ ∂volume, ‖(μ : ℂ → ℂ) z‖ ≤ ‖μ‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := (μ : ℂ → ℂ)) (μ := (volume : Measure ℂ))]
      with z hz
    have h1 : ‖(μ : ℂ → ℂ) z‖ₑ ≤ eLpNorm (μ : ℂ → ℂ) ∞ volume := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable μ)]; exact hz
    rw [Lp.norm_def]
    simpa only [toReal_eNorm] using ENNReal.toReal_mono (Lp.eLpNorm_ne_top μ) h1
  exact ⟨toeplitzBounded_of_ae_norm_le (norm_nonneg μ) hae,
    fun z => norm_heatTransform_le_of_ae_norm_le hae z⟩

/-- **`BergerCoburnRefutation.counterSymbol` Escapes `L^∞(ℂ)` (`¬ MemLp counterSymbol ∞ volume`):**
despite being measurable, Fock-admissible, and `ToeplitzBounded` on Fock space `F²(ℂ)`,
`counterSymbol` cannot lie in `L^∞(ℂ)` (nor be a.e.-bounded by any constant `M`). -/
theorem not_ae_bounded_counterSymbol :
    ¬ ∃ M : ℝ, ∀ᵐ z : ℂ ∂volume, ‖counterSymbol z‖ ≤ M := by
  rintro ⟨M, hM⟩
  exact not_bounded_heatTransform_counterSymbol ⟨M, fun z =>
    norm_heatTransform_le_of_ae_norm_le hM z⟩

theorem not_memLp_top_counterSymbol : ¬ MemLp counterSymbol ∞ (volume : Measure ℂ) := by
  intro hmem
  have hbd : ∀ᵐ z : ℂ ∂volume, ‖counterSymbol z‖ ≤ (eLpNorm counterSymbol ∞ volume).toReal := by
    have hlt := hmem.eLpNorm_lt_top
    filter_upwards [ae_le_eLpNormEssSup (f := counterSymbol) (μ := (volume : Measure ℂ))]
      with z hz
    have hne : eLpNorm counterSymbol ∞ volume ≠ ⊤ := hlt.ne
    have h1 : ‖counterSymbol z‖ₑ ≤ eLpNorm counterSymbol ∞ volume := by
      rw [eLpNorm_exponent_top hmem.aestronglyMeasurable]; exact hz
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hne h1
  exact not_ae_bounded_counterSymbol ⟨(eLpNorm counterSymbol ∞ volume).toReal, hbd⟩

end FockBeurlingDichotomy

/-! ### Section 5: Grand Bridge 2 Rung 3 Capstone -/

section Capstone

/-- **Grand Bridge 2, Rung 3 Capstone — Fock Heat-Flow, Beurling–Ahlfors (`1.547`) & 2D Cohen FUP
Dichotomy:**
Unites Pillars #3, #5, and #6B into four simultaneously verified pillars:
1. **Exact `L²(ℂ)` Fock Heat-Flow & Beurling Operator Calculus:** `heatFlowC (1/4)` coincides a.e.
   with `FockBergerCoburn.heatTransform` on `L¹ ∩ L²(ℂ)` with `‖H_{1/4} g‖₂ ≤ ‖g‖₂`, satisfies the
   semigroup law `H_{s+t} = H_s H_t`, is self-adjoint and injective, and commutes identically with
   `beurlingR2CLM` and `spectralProj Y`.
2. **Joint Exponential-Polynomial Heat–Beurling–FUP Contraction & Supercritical Beltrami
   Inversion:** for every porosity `ν > 0`, contrast bound `M ≥ 0`, heat time `t ≥ 0`, and annular
   radius `r ≥ 0`, `‖P_X H_t B P_Y‖ ≤ exp(-4 π² t r²) · C h^β` and `M_μ H_t B P_Y` admits unique
   closed-form Neumann inversion beyond `‖μ‖_∞ ≥ 1`.
3. **Pillar #5 Sharp `1.547` Global `L^p` Beurling Bound + `L^∞` Fock–Heat Baseline:**
   every `p > 1` satisfies `IsBound p (1.547 * (p* - 1))`, and every `μ ∈ L^∞(ℂ)` satisfies both
   `ToeplitzBounded μ` and `‖H_{1/4} μ(z)‖ ≤ ‖μ‖`.
4. **Pillar #3 Berger–Coburn Separation (`counterSymbol`):** there exists an explicit measurable
   Fock-admissible symbol `g` with `ToeplitzBounded g`, `¬ MemLp g ∞ volume`, and unbounded
   `t = 1/4` heat transform with explicit linear growth `(N + 1) / 2 ≤ ‖H_{1/4} g(centerPt N)‖`. -/
theorem fock_beurling_fup_dichotomy_capstone (ν : ℝ) (hν : 0 < ν) (M : ℝ) (hM : 0 ≤ M) :
    -- (1) Exact L² Fock heat-flow agreement, semigroup & Beurling commutation
    ((∀ {g : ℂ → ℂ} (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume),
          (heatFlowC (1 / 4) (by norm_num) (hg₂.toLp g) : ℂ → ℂ) =ᵐ[volume] heatTransform g ∧
          ‖(memLp_two_heatTransform hg₁).toLp (heatTransform g)‖ ≤ ‖hg₂.toLp g‖) ∧
      (∀ {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t),
        heatFlowR2 (s + t) (add_nonneg hs ht) = heatFlowR2 s hs * heatFlowR2 t ht) ∧
      (∀ {t : ℝ} (ht : 0 ≤ t),
        IsSelfAdjoint (heatFlowR2 t ht) ∧ Function.Injective (heatFlowR2 t ht) ∧
        heatFlowR2 t ht * beurlingR2CLM = beurlingR2CLM * heatFlowR2 t ht)) ∧
    -- (2) Joint Heat-Beurling-FUP contraction & supercritical Beltrami Neumann inversion
    (∃ (β C hStar : ℝ), 0 < β ∧ 0 < C ∧ 0 < hStar ∧ hStar ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 hStar →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ∀ {t r : ℝ} (ht : 0 ≤ t), 0 ≤ r → (∀ ξ ∈ Y, r ≤ ‖ξ‖) →
        ∀ (μ : Lp ℂ ∞ (volume : Measure R2)),
          ‖μ‖ ≤ M → (μ : R2 → ℂ) =ᵐ[volume.restrict Xᶜ] 0 →
          let T := mulR2CLM μ * heatFlowR2 t ht * beurlingR2CLM * spectralProj Y hY
          let q := (1 / 2 : ℝ) * Real.exp (-4 * Real.pi ^ 2 * t * r ^ 2)
          ‖T‖ ≤ q ∧ ∀ g : L2R 2,
            let u := neumannInverse T g
            u - T u = g ∧ ‖u‖ ≤ 2 * ‖g‖ ∧
            ∀ N : ℕ, ‖u - ∑ n ∈ Finset.range N, (T ^ n) g‖ ≤ 2 * q ^ N * ‖g‖) ∧
    -- (3) Pillar #5 sharp 1.547 global L^p bound & L^∞ Fock-Toeplitz/heat baseline
    ((∀ p : ℝ, 1 < p → IsBound p ((1547 / 1000 : ℝ) * (pstar p - 1))) ∧
      (∀ μ : LpC ∞, ToeplitzBounded (μ : ℂ → ℂ) ∧
        ∀ z : ℂ, ‖heatTransform (μ : ℂ → ℂ) z‖ ≤ ‖μ‖)) ∧
    -- (4) Pillar #3 Berger-Coburn refutation separation outside L^∞(ℂ)
    (∃ g : ℂ → ℂ, Measurable g ∧
      (∀ a : ℂ, Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure) ∧
      ToeplitzBounded g ∧
      ¬ MemLp g ∞ (volume : Measure ℂ) ∧
      ¬ (∃ B : ℝ, ∀ z : ℂ, ‖heatTransform g z‖ ≤ B) ∧
      (∀ N : ℕ, ((N : ℝ) + 1) / 2 ≤ ‖heatTransform g (centerPt N)‖)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun hg₁ hg₂ =>
      ⟨heatFlowC_quarter_eq_heatTransform_ae hg₁ hg₂, norm_heatTransform_L2_le hg₁ hg₂⟩,
      fun hs ht => heatFlowR2_add hs ht,
      fun ht => ⟨isSelfAdjoint_heatFlowR2 ht, heatFlowR2_injective ht,
        heatFlowR2_comm_beurlingR2 ht⟩⟩
  · obtain ⟨β, C, hStar, hβ, hC, hhStar, hhStar_le, hmain⟩ :=
      supercritical_heat_beltrami_masked_closedForm ν hν M hM
    refine ⟨β, C, hStar, hβ, hC, hhStar, hhStar_le,
      fun h X Y hX hY hh hXc hXp hYc hYp t r ht hr hYr μ hμM hμs => ?_⟩
    obtain ⟨hT, -, hinv⟩ := hmain h X Y hX hY hh hXc hXp hYc hYp ht hr hYr μ hμM hμs
    refine ⟨hT, fun g => ?_⟩
    obtain ⟨-, hsol, -, hbd, htr⟩ := hinv g
    exact ⟨hsol, hbd, htr⟩
  · exact ⟨isBound_sharp, lp_top_fock_toeplitz_and_heat_bounded⟩
  · exact ⟨counterSymbol, measurable_counterSymbol, integrable_counterSymbol_mul_coherent_sq,
      toeplitzBounded_counterSymbol, not_memLp_top_counterSymbol,
      not_bounded_heatTransform_counterSymbol, half_succ_le_norm_heatTransform_counterSymbol⟩

end Capstone

end MathlibExt.Analysis.Scattering.FockBeurlingDichotomy
