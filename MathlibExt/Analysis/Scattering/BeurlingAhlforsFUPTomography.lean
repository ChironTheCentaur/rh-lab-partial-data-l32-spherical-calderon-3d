/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Analysis.Scattering.BeltramiCGOInversion
public import MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

/-!
# Beurling–Ahlfors Fractal Uncertainty Principle & Supercritical / Super-Resolved 2D Beltrami
  Nonlinear Diffraction Tomography

Bridge 2, Rung 2 (Track A closed-form 2D quasiconformal tomography), uniting
**Pillar #5 (`BeurlingAhlforsSharpBound` `1.547 (p* - 1)` & `BeurlingAhlforsMartingaleBound`)**,
**Pillar #6B (`FractalUncertaintyFUP` in `d = 2`)**, and **Bridge 4 Rungs 1–3 (`InverseBornSeries`,
`BeltramiCGOInversion`, `DiffractionTomographyConvergence`)**:

1. **Exact `L^q` Unitary Identification `ℂ ≃ₗᵢ[ℝ] ℝ²` & Fourier Intertwining (`cEquivR2`,
   `lpCEquivR2`, `lpCEquivOfRealTwo`, `fourier_lpCEquivR2`):**
   - Uses `Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` and its
     measure-preserving pullback `lpCEquivR2 q : LpC q ≃ₗᵢ[ℂ] Lp ℂ q volume` for all `1 ≤ q ≤ ∞`,
     plus cast-free `lpCEquivOfRealTwo : LpC (ENNReal.ofReal 2) ≃ₗᵢ[ℂ] LpC 2`.
   - Proves exact `L²` Fourier intertwining `𝓕 (lpCEquivR2 2 f) = lpCEquivR2 2 (𝓕 f)` via Schwartz
     density and `Real.fourier_comp_linearIsometry`.
2. **Unitary Fourier-Multiplier Identification of the Beurling–Ahlfors Transform (`beurlingR2`,
   `beurlingCLM_two_eq_beurlingFourierC`, `norm_beurlingCLM_two_apply`,
   `beurlingR2_comm_spectralProj`, `conjR2_comp_spectralProj`):**
   - Identifies `beurlingCLM 2 one_lt_two` identically on `L²(ℂ)` with the unitary Fourier
     multiplier `𝓕⁻¹ ∘ (ξ̄ / ξ) ∘ 𝓕` via `beurlingTransform_eq_fourierInv_conj_div` and Schwartz
     density, upgrading `‖beurlingCLM 2‖ ≤ 1` to the exact `L²` isometry `‖B f‖₂ = ‖f‖₂`.
   - Proves exact commutation `B ∘ P_Y = P_Y ∘ B` (and `B^n ∘ P_Y = P_Y ∘ B^n`) and exact
     conjugate-linear reflection `conj ∘ P_Y = P_{-Y} ∘ conj` on `L²(ℝ²)`.
3. **Exact Beurling–Ahlfors & Astala–Päivärinta Fractal Uncertainty Principle + Breaking the Global
   `‖μ‖_∞ < 1` Ellipticity Barrier (`norm_spatialProj_beurlingR2_spectralProj_eq`,
   `beurlingAhlfors_fractal_uncertainty_principle`, `supercritical_beltrami_masked_closedForm`,
   `supercritical_astalaPaivarinta_masked_closedForm`):**
   - Proves the exact operator-norm identities `‖P_X B P_Y‖ = ‖P_X P_Y‖ ≤ C h^β < 1` and
     `‖P_X conj B P_Y‖_ℝ = ‖P_X P_{-Y}‖_ℂ ≤ C h^β < 1` for `ν`-ball-porous `X ⊆ [-1, 1]²` and
     `ν`-line-porous `Y ⊆ [-h⁻¹, h⁻¹]²` (with zero symmetry assumption on `Y`).
   - For **ARBITRARILY LARGE supercritical contrast `‖μ‖_∞ ≥ 1`** supported on `X`, proves that at
     fine scales `h < h_*(‖μ‖_∞)` the frequency-masked Beltrami operator `M_μ B P_Y` and
     Astala–Päivärinta operator `M_μ conj B P_Y` contract with norm `≤ 1/2 < 1`, yielding unique
     exact closed-form Neumann solutions `∑' n, T^n g` with geometric truncation bounds.
4. **Nonlocal `B`-Conjugated Super-Resolution & Pillar #5 Sharp `1.547` Beltrami / Astala–Päivärinta
   Super-Resolved Tomography (`beurlingPapoulisGerchbergCLM`,
   `beurling_nonlinear_tomography_closedForm_superResolution`, `porous_lp_to_supportedL2`,
   `pillar5_sharp_beltrami_fup_superResolution`,
   `bridge2_rung2_quasiconformal_fup_tomography_capstone`):**
   - Constructs the `B`-conjugated Papoulis–Gerchberg operator recovering BOTH compactly supported
     `η ∈ SupportedL2 X hX` AND its non-compactly-supported singular integral `B η` identically
     from frequency-masked data `P_{Yᶜ} (B η)`, and plugs it into `InverseBornSeries`.
   - Embeds Pillar #5's enlarged sharp `1.547 (p - 1)` `L^p` (`p ≥ 2`) Beltrami and
     Astala–Päivärinta closed-form solutions into `SupportedL2 X hX` via the porous volume cap
     `volume X ≤ C_vol h^γ`, proving exact closed-form super-resolved recovery of `h` and `B h`
     from porous frequency-masked observations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped ENNReal NNReal Real FourierTransform SchwartzMap RealInnerProductSpace Pointwise
open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.BeurlingAhlforsDuality
open MathlibExt.Analysis.BeurlingAhlforsMartingaleBound
open MathlibExt.Analysis.BeurlingAhlforsSharpBound
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Fourier.FractalUncertaintyFUP
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

namespace MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography

/-! ### Section 1: Exact `L^q` Unitary Isometries `ℂ ≃ₗᵢ[ℝ] ℝ²` & Fourier Intertwining -/

section PlanarIsometry

/-- Two-dimensional Euclidean space `ℝ²` matching `FractalUncertaintyFUP` at `d = 2`. -/
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Canonical real-linear isometry `ℂ ≃ₗᵢ[ℝ] ℝ²` (`z ↦ ![z.re, z.im]`). -/
def cEquivR2 : ℂ ≃ₗᵢ[ℝ] R2 := Complex.orthonormalBasisOneI.repr

theorem measurePreserving_cEquivR2 :
    MeasurePreserving cEquivR2 (volume : Measure ℂ) (volume : Measure R2) :=
  Complex.orthonormalBasisOneI.measurePreserving_repr

theorem measurePreserving_cEquivR2_symm :
    MeasurePreserving cEquivR2.symm (volume : Measure R2) (volume : Measure ℂ) :=
  Complex.orthonormalBasisOneI.measurePreserving_repr_symm

/-- Canonical `ℂ`-linear isometry equivalence `L^q(ℂ) ≃ₗᵢ[ℂ] L^q(ℝ²)` for all `1 ≤ q ≤ ∞`. -/
def lpCEquivR2 (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    LpC q ≃ₗᵢ[ℂ] Lp ℂ q (volume : Measure R2) where
  toFun f := Lp.compMeasurePreserving cEquivR2.symm measurePreserving_cEquivR2_symm f
  map_add' f g :=
    (Lp.compMeasurePreservingₗ (𝕜 := ℂ) cEquivR2.symm measurePreserving_cEquivR2_symm).map_add f g
  map_smul' c f :=
    (Lp.compMeasurePreservingₗ (𝕜 := ℂ) cEquivR2.symm measurePreserving_cEquivR2_symm).map_smul c f
  invFun f := Lp.compMeasurePreserving cEquivR2 measurePreserving_cEquivR2 f
  left_inv f := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (p := q) (E := ℂ) f measurePreserving_cEquivR2_symm
    have h2 := Lp.coeFn_compMeasurePreserving (p := q) (E := ℂ)
      (Lp.compMeasurePreserving cEquivR2.symm measurePreserving_cEquivR2_symm f)
      measurePreserving_cEquivR2
    have h1' := measurePreserving_cEquivR2.quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h2, h1'] with z hz1 hz2
    rw [hz1]
    dsimp only [Function.comp_apply] at hz2 ⊢
    rw [hz2, cEquivR2.symm_apply_apply]
  right_inv f := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (p := q) (E := ℂ) f measurePreserving_cEquivR2
    have h2 := Lp.coeFn_compMeasurePreserving (p := q) (E := ℂ)
      (Lp.compMeasurePreserving cEquivR2 measurePreserving_cEquivR2 f)
      measurePreserving_cEquivR2_symm
    have h1' := measurePreserving_cEquivR2_symm.quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h2, h1'] with x hx1 hx2
    rw [hx1]
    dsimp only [Function.comp_apply] at hx2 ⊢
    rw [hx2, cEquivR2.apply_symm_apply]
  norm_map' f := Lp.norm_compMeasurePreserving f measurePreserving_cEquivR2_symm

theorem lpCEquivR2_coeFn (q : ℝ≥0∞) [Fact (1 ≤ q)] (f : LpC q) :
    (lpCEquivR2 q f : R2 → ℂ) =ᵐ[volume] fun x => f (cEquivR2.symm x) :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_cEquivR2_symm

theorem lpCEquivR2_symm_coeFn (q : ℝ≥0∞) [Fact (1 ≤ q)] (f : Lp ℂ q (volume : Measure R2)) :
    ((lpCEquivR2 q).symm f : ℂ → ℂ) =ᵐ[volume] fun z => f (cEquivR2 z) :=
  Lp.coeFn_compMeasurePreserving f measurePreserving_cEquivR2

theorem memLp_two_of_ofReal (f : LpC (ENNReal.ofReal 2)) :
    MemLp (f : ℂ → ℂ) 2 volume := by
  simpa only [ENNReal.ofReal_ofNat] using Lp.memLp f

theorem memLp_ofReal_of_two (f : LpC 2) :
    MemLp (f : ℂ → ℂ) (ENNReal.ofReal 2) volume := by
  simpa only [← ENNReal.ofReal_ofNat] using Lp.memLp f

/-- Cast-free `ℂ`-linear isometry `LpC (ENNReal.ofReal 2) ≃ₗᵢ[ℂ] LpC 2`. -/
def lpCEquivOfRealTwo : LpC (ENNReal.ofReal 2) ≃ₗᵢ[ℂ] LpC 2 where
  toFun f := (memLp_two_of_ofReal f).toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_two_of_ofReal (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_two_of_ofReal f).toLp f) ((memLp_two_of_ofReal g).toLp g),
      (memLp_two_of_ofReal f).coeFn_toLp, (memLp_two_of_ofReal g).coeFn_toLp,
      Lp.coeFn_add f g] with z hz1 hz2 hz3 hz4 hfg
    rw [hz1, hz2, Pi.add_apply, hz3, hz4, hfg, Pi.add_apply]
  map_smul' c f := by
    apply Lp.ext
    simp only [RingHom.id_apply]
    filter_upwards [(memLp_two_of_ofReal (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_two_of_ofReal f).toLp f),
      (memLp_two_of_ofReal f).coeFn_toLp, Lp.coeFn_smul c f] with z hz1 hz2 hz3 hcf
    rw [hz1, hz2, Pi.smul_apply, hz3, hcf, Pi.smul_apply]
  invFun f := (memLp_ofReal_of_two f).toLp f
  left_inv f := by
    apply Lp.ext
    filter_upwards [(memLp_two_of_ofReal f).coeFn_toLp,
      (memLp_ofReal_of_two ((memLp_two_of_ofReal f).toLp f)).coeFn_toLp] with z hz1 hz2
    rw [hz2, hz1]
  right_inv f := by
    apply Lp.ext
    filter_upwards [(memLp_ofReal_of_two f).coeFn_toLp,
      (memLp_two_of_ofReal ((memLp_ofReal_of_two f).toLp f)).coeFn_toLp] with z hz1 hz2
    rw [hz2, hz1]
  norm_map' f := by
    have h : ‖(memLp_two_of_ofReal f).toLp f‖ = ‖f‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
      congr 1
      exact congrArg (fun q : ℝ≥0∞ => eLpNorm (f : ℂ → ℂ) q volume) h2
    exact h

theorem lpCEquivOfRealTwo_coeFn (f : LpC (ENNReal.ofReal 2)) :
    (lpCEquivOfRealTwo f : ℂ → ℂ) =ᵐ[volume] f :=
  (memLp_two_of_ofReal f).coeFn_toLp

theorem lpCEquivOfRealTwo_symm_coeFn (f : LpC 2) :
    (lpCEquivOfRealTwo.symm f : ℂ → ℂ) =ᵐ[volume] f :=
  (memLp_ofReal_of_two f).coeFn_toLp

/-- Combined unitary equivalence `LpC (ENNReal.ofReal 2) ≃ₗᵢ[ℂ] L2R 2`. -/
def lpCOfRealTwoEquivL2R2 : LpC (ENNReal.ofReal 2) ≃ₗᵢ[ℂ] L2R 2 :=
  lpCEquivOfRealTwo.trans (lpCEquivR2 2)

/-- Exact `L²` Fourier intertwining between `ℂ` and `ℝ²`:
`𝓕 (lpCEquivR2 2 f) = lpCEquivR2 2 (𝓕 f)`. -/
theorem fourier_lpCEquivR2 (f : LpC 2) :
    (𝓕 (lpCEquivR2 2 f) : L2R 2) = lpCEquivR2 2 (𝓕 f : LpC 2) := by
  have hcont1 : Continuous (fun g : LpC 2 => (𝓕 (lpCEquivR2 2 g) : L2R 2)) :=
    (Lp.fourierTransformₗᵢ R2 ℂ).continuous.comp (lpCEquivR2 2).continuous
  have hcont2 : Continuous (fun g : LpC 2 => lpCEquivR2 2 (𝓕 g : LpC 2)) :=
    (lpCEquivR2 2).continuous.comp (Lp.fourierTransformₗᵢ ℂ ℂ).continuous
  refine (SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (μ := (volume : Measure ℂ)) (p := 2)
    ENNReal.ofNat_ne_top).induction_on f (isClosed_eq hcont1 hcont2) fun φ => ?_
  let ψ : 𝓢(R2, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ cEquivR2.symm.toContinuousLinearEquiv φ
  have htoLp : lpCEquivR2 2 (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℂ) φ) =
      ψ.toLp 2 (volume : Measure R2) := by
    apply Lp.ext
    have h1 := lpCEquivR2_coeFn 2 (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℂ) φ)
    have h2 : (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℂ) φ : ℂ → ℂ) =ᵐ[volume] φ :=
      φ.coeFn_toLp 2 (volume : Measure ℂ)
    have h2' := measurePreserving_cEquivR2_symm.quasiMeasurePreserving.ae_eq_comp h2
    filter_upwards [h1, h2', ψ.coeFn_toLp 2 (volume : Measure R2)] with x hx1 hx2 hx3
    rw [hx1, hx3]
    exact hx2
  have hFψ : 𝓕 ψ =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ cEquivR2.symm.toContinuousLinearEquiv (𝓕 φ) := by
    ext x
    change 𝓕 (φ ∘ cEquivR2.symm) x = 𝓕 φ (cEquivR2.symm x)
    exact Real.fourier_comp_linearIsometry cEquivR2.symm φ x
  have hL : (𝓕 (lpCEquivR2 2 (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℂ) φ)) : L2R 2) =
      (𝓕 ψ).toLp 2 (volume : Measure R2) := by
    rw [htoLp, SchwartzMap.toLp_fourier_eq]
  rw [hL, hFψ]
  have hFφ : (𝓕 (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℂ) φ) : LpC 2) =
      (𝓕 φ).toLp 2 (volume : Measure ℂ) := SchwartzMap.toLp_fourier_eq φ
  rw [hFφ]
  apply Lp.ext
  have h1 := lpCEquivR2_coeFn 2 ((𝓕 φ).toLp 2 (volume : Measure ℂ))
  have h2 := measurePreserving_cEquivR2_symm.quasiMeasurePreserving.ae_eq_comp
    ((𝓕 φ).coeFn_toLp 2 (volume : Measure ℂ))
  have h3 := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    cEquivR2.symm.toContinuousLinearEquiv (𝓕 φ)).coeFn_toLp 2 (volume : Measure R2)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  rw [hx1, hx3]
  exact hx2.symm

/-- Exact `L²` inverse Fourier intertwining: `𝓕⁻ (lpCEquivR2 2 f) = lpCEquivR2 2 (𝓕⁻ f)`. -/
theorem fourierInv_lpCEquivR2 (f : LpC 2) :
    (𝓕⁻ (lpCEquivR2 2 f) : L2R 2) = lpCEquivR2 2 (𝓕⁻ f : LpC 2) := by
  have h := fourier_lpCEquivR2 (𝓕⁻ f : LpC 2)
  have h1 : (𝓕 (𝓕⁻ f : LpC 2) : LpC 2) = f := (Lp.fourierTransformₗᵢ ℂ ℂ).apply_symm_apply f
  rw [h1] at h
  have h2 := congrArg (fun g : L2R 2 => (𝓕⁻ g : L2R 2)) h
  simpa using h2.symm

end PlanarIsometry

/-! ### Section 2: Unitary Fourier-Multiplier Identification of `B` & `conj` on `L²(ℝ²)` -/

section BeurlingFourierMultiplier

/-- The unimodular Fourier symbol `m_B(ξ) = ξ̄ / ξ` of the Beurling–Ahlfors transform. -/
def beurlingMult (ξ : ℂ) : ℂ := starRingEnd ℂ ξ / ξ

theorem measurable_beurlingMult : Measurable beurlingMult :=
  Complex.continuous_conj.measurable.div measurable_id

theorem norm_beurlingMult_of_ne_zero {ξ : ℂ} (hξ : ξ ≠ 0) : ‖beurlingMult ξ‖ = 1 := by
  unfold beurlingMult
  rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hξ)]

theorem norm_beurlingMult_le_one (ξ : ℂ) : ‖beurlingMult ξ‖ ≤ 1 := by
  by_cases hξ : ξ = 0
  · simp [beurlingMult, hξ]
  · exact (norm_beurlingMult_of_ne_zero hξ).le

theorem beurlingMult_mul_conj_of_ne_zero {ξ : ℂ} (hξ : ξ ≠ 0) :
    beurlingMult ξ * starRingEnd ℂ (beurlingMult ξ) = 1 := by
  unfold beurlingMult
  have hconj : starRingEnd ℂ ξ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hξ
  rw [map_div₀, RingHomCompTriple.comp_apply, RingHom.id_apply]
  change (starRingEnd ℂ ξ / ξ) * (ξ / starRingEnd ℂ ξ) = 1
  field_simp [hξ, hconj]

theorem memLp_mul_beurlingMult (f : LpC 2) :
    MemLp (fun ξ : ℂ => beurlingMult ξ * f ξ) 2 volume := by
  refine (Lp.memLp f).norm.mono' (measurable_beurlingMult.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul]
  calc ‖beurlingMult ξ‖ * ‖f ξ‖ ≤ 1 * ‖f ξ‖ :=
        mul_le_mul_of_nonneg_right (norm_beurlingMult_le_one ξ) (norm_nonneg _)
    _ = ‖f ξ‖ := one_mul _

theorem memLp_mul_conj_beurlingMult (f : LpC 2) :
    MemLp (fun ξ : ℂ => starRingEnd ℂ (beurlingMult ξ) * f ξ) 2 volume := by
  refine (Lp.memLp f).norm.mono'
    ((Complex.continuous_conj.measurable.comp measurable_beurlingMult).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, Complex.norm_conj]
  calc ‖beurlingMult ξ‖ * ‖f ξ‖ ≤ 1 * ‖f ξ‖ :=
        mul_le_mul_of_nonneg_right (norm_beurlingMult_le_one ξ) (norm_nonneg _)
    _ = ‖f ξ‖ := one_mul _

private theorem ae_ne_zero_complex : ∀ᵐ ξ : ℂ ∂volume, ξ ≠ 0 := by
  rw [ae_iff]
  simp

/-- Unitary multiplication by the Beurling–Ahlfors Fourier symbol `ξ̄ / ξ` on `L²(ℂ)`. -/
def mulBeurlingMultC : LpC 2 ≃ₗᵢ[ℂ] LpC 2 where
  toFun f := (memLp_mul_beurlingMult f).toLp (fun ξ => beurlingMult ξ * f ξ)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_mul_beurlingMult (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_mul_beurlingMult f).toLp _) ((memLp_mul_beurlingMult g).toLp _),
      (memLp_mul_beurlingMult f).coeFn_toLp, (memLp_mul_beurlingMult g).coeFn_toLp,
      Lp.coeFn_add f g] with ξ h1 h2 h3 h4 hfg
    rw [h1, h2, Pi.add_apply, h3, h4, hfg, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    simp only [RingHom.id_apply]
    filter_upwards [(memLp_mul_beurlingMult (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_mul_beurlingMult f).toLp _),
      (memLp_mul_beurlingMult f).coeFn_toLp, Lp.coeFn_smul c f] with ξ h1 h2 h3 hcf
    rw [h1, h2, Pi.smul_apply, h3, hcf, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  invFun f := (memLp_mul_conj_beurlingMult f).toLp (fun ξ => starRingEnd ℂ (beurlingMult ξ) * f ξ)
  left_inv f := by
    apply Lp.ext
    filter_upwards [(memLp_mul_conj_beurlingMult
        ((memLp_mul_beurlingMult f).toLp (fun ξ => beurlingMult ξ * f ξ))).coeFn_toLp,
      (memLp_mul_beurlingMult f).coeFn_toLp, ae_ne_zero_complex] with ξ h1 h2 hne
    rw [h1, h2, ← mul_assoc, mul_comm (starRingEnd ℂ (beurlingMult ξ)),
      beurlingMult_mul_conj_of_ne_zero hne, one_mul]
  right_inv f := by
    apply Lp.ext
    filter_upwards [(memLp_mul_beurlingMult
        ((memLp_mul_conj_beurlingMult f).toLp
          (fun ξ => starRingEnd ℂ (beurlingMult ξ) * f ξ))).coeFn_toLp,
      (memLp_mul_conj_beurlingMult f).coeFn_toLp, ae_ne_zero_complex] with ξ h1 h2 hne
    rw [h1, h2, ← mul_assoc, beurlingMult_mul_conj_of_ne_zero hne, one_mul]
  norm_map' f := by
    have hnorm : ‖(memLp_mul_beurlingMult f).toLp (fun ξ => beurlingMult ξ * f ξ)‖ = ‖f‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
        (memLp_mul_beurlingMult f).aestronglyMeasurable (Lp.aestronglyMeasurable f) ?_)
      filter_upwards [ae_ne_zero_complex] with ξ hne
      rw [norm_mul, norm_beurlingMult_of_ne_zero hne, one_mul]
    exact hnorm

theorem mulBeurlingMultC_coeFn (f : LpC 2) :
    (mulBeurlingMultC f : ℂ → ℂ) =ᵐ[volume] fun ξ => beurlingMult ξ * f ξ :=
  (memLp_mul_beurlingMult f).coeFn_toLp

theorem mulBeurlingMultC_symm_coeFn (f : LpC 2) :
    (mulBeurlingMultC.symm f : ℂ → ℂ) =ᵐ[volume] fun ξ => starRingEnd ℂ (beurlingMult ξ) * f ξ :=
  (memLp_mul_conj_beurlingMult f).coeFn_toLp

/-- Unitary Fourier-multiplier realization of the Beurling–Ahlfors transform on `L²(ℂ)`:
`beurlingFourierC = 𝓕⁻¹ ∘ (ξ̄ / ξ) ∘ 𝓕`. -/
def beurlingFourierC : LpC 2 ≃ₗᵢ[ℂ] LpC 2 :=
  (Lp.fourierTransformₗᵢ ℂ ℂ).trans (mulBeurlingMultC.trans (Lp.fourierTransformₗᵢ ℂ ℂ).symm)

private theorem beurlingTransform_congr_ae_of_memLp2 {g₁ g₂ : ℂ → ℂ}
    (hg₁ : MemLp g₁ (ENNReal.ofReal 2) volume) (hg₂ : MemLp g₂ (ENNReal.ofReal 2) volume)
    (h : g₁ =ᵐ[volume] g₂) :
    beurlingTransform g₁ =ᵐ[volume] beurlingTransform g₂ := by
  have hdiff0 : g₁ - g₂ =ᵐ[volume] 0 := by
    filter_upwards [h] with z hz; simp [hz]
  have hnorm0 : eLpNorm (beurlingTransform (g₁ - g₂)) (ENNReal.ofReal 2) volume = 0 := by
    have hb := BeurlingAhlforsInterpolation.isBound_two_one (g₁ - g₂)
      (hg₁.aestronglyMeasurable.sub hg₂.aestronglyMeasurable)
    have hz0 : eLpNorm (g₁ - g₂) (ENNReal.ofReal 2) volume = 0 := by
      rw [eLpNorm_congr_ae hdiff0, eLpNorm_zero]
    rw [hz0, mul_zero] at hb
    exact le_antisymm hb bot_le
  have hB0 : beurlingTransform (g₁ - g₂) =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr zero_lt_two).ne').mp hnorm0
  have hadd_eq : (g₁ - g₂) + g₂ = g₁ := by ext z; simp
  filter_upwards [beurlingTransform_add_ae one_lt_two (hg₁.sub hg₂) hg₂, hB0] with z hz1 hz2
  rw [hadd_eq] at hz1
  rw [hz1, Pi.add_apply, hz2, Pi.zero_apply, zero_add]

/-- **Exact `L²(ℂ)` Identification:** `beurlingCLM 2 one_lt_two` (defined via the principal-value
singular integral `beurlingTransform`) coincides identically on all of `L²(ℂ)` with the unitary
Fourier multiplier `beurlingFourierC = 𝓕⁻¹ ∘ (ξ̄ / ξ) ∘ 𝓕`. -/
theorem beurlingCLM_two_eq_beurlingFourierC (f : LpC 2) :
    lpCEquivOfRealTwo (beurlingCLM 2 one_lt_two (lpCEquivOfRealTwo.symm f)) =
      beurlingFourierC f := by
  have hcont1 : Continuous (fun g : LpC 2 =>
      lpCEquivOfRealTwo (beurlingCLM 2 one_lt_two (lpCEquivOfRealTwo.symm g))) :=
    lpCEquivOfRealTwo.continuous.comp
      ((beurlingCLM 2 one_lt_two).continuous.comp lpCEquivOfRealTwo.symm.continuous)
  have hcont2 : Continuous (fun g : LpC 2 => beurlingFourierC g) := beurlingFourierC.continuous
  refine (SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (μ := (volume : Measure ℂ)) (p := 2)
    ENNReal.ofNat_ne_top).induction_on f (isClosed_eq hcont1 hcont2) fun φ => ?_
  let fφ : LpC 2 := SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℂ) φ
  -- Step 1: LHS is a.e. `beurlingTransform φ`
  have hLHS : (lpCEquivOfRealTwo (beurlingCLM 2 one_lt_two (lpCEquivOfRealTwo.symm fφ)) : ℂ → ℂ)
      =ᵐ[volume] beurlingTransform φ := by
    have hsymm : (lpCEquivOfRealTwo.symm fφ : ℂ → ℂ) =ᵐ[volume] φ :=
      (lpCEquivOfRealTwo_symm_coeFn fφ).trans (φ.coeFn_toLp 2 volume)
    have hφmem : MemLp (φ : ℂ → ℂ) (ENNReal.ofReal 2) volume := by
      simpa only [← ENNReal.ofReal_ofNat] using φ.memLp 2 volume
    have hbt := beurlingTransform_congr_ae_of_memLp2
      (Lp.memLp (lpCEquivOfRealTwo.symm fφ)) hφmem hsymm
    filter_upwards [lpCEquivOfRealTwo_coeFn _, beurlingCLM_coeFn one_lt_two _, hbt] with z h1 h2 h3
    rw [h1, h2, h3]
  -- Step 2: RHS is a.e. `𝓕⁻ (m_B * 𝓕 φ)` via `ae_eq_fourierInv_of_integrable_fourier`
  have hRHS : (beurlingFourierC fφ : ℂ → ℂ) =ᵐ[volume]
      𝓕⁻ (fun ξ : ℂ => beurlingMult ξ * 𝓕 (φ : ℂ → ℂ) ξ) := by
    let g : LpC 2 := beurlingFourierC fφ
    have hFg : (𝓕 g : LpC 2) = mulBeurlingMultC (𝓕 fφ : LpC 2) := by
      dsimp only [g, beurlingFourierC]
      exact (Lp.fourierTransformₗᵢ ℂ ℂ).apply_symm_apply _
    have hFg_ae : ((𝓕 g : LpC 2) : ℂ → ℂ) =ᵐ[volume]
        fun ξ => beurlingMult ξ * 𝓕 (φ : ℂ → ℂ) ξ := by
      have hFφ : (𝓕 fφ : LpC 2) = (𝓕 φ).toLp 2 (volume : Measure ℂ) :=
        SchwartzMap.toLp_fourier_eq φ
      rw [hFg, hFφ]
      filter_upwards [mulBeurlingMultC_coeFn _, (𝓕 φ).coeFn_toLp 2 volume] with ξ h1 h2
      rw [h1, h2]
      rfl
    have hFg_int : Integrable (fun ξ : ℂ => beurlingMult ξ * 𝓕 (φ : ℂ → ℂ) ξ) volume := by
      refine (𝓕 φ).integrable.norm.mono'
        (measurable_beurlingMult.aestronglyMeasurable.mul
          (𝓕 φ).continuous.aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul]
      calc ‖beurlingMult ξ‖ * ‖𝓕 (φ : ℂ → ℂ) ξ‖
          ≤ 1 * ‖𝓕 (φ : ℂ → ℂ) ξ‖ :=
            mul_le_mul_of_nonneg_right (norm_beurlingMult_le_one ξ) (norm_nonneg _)
        _ = ‖𝓕 (φ : ℂ → ℂ) ξ‖ := one_mul _
    have hFgR2_ae : ((𝓕 (lpCEquivR2 2 g) : L2R 2) : R2 → ℂ) =ᵐ[volume]
        fun η => beurlingMult (cEquivR2.symm η) * 𝓕 (φ : ℂ → ℂ) (cEquivR2.symm η) := by
      rw [fourier_lpCEquivR2 g]
      have hcomp := measurePreserving_cEquivR2_symm.quasiMeasurePreserving.ae_eq_comp hFg_ae
      filter_upwards [lpCEquivR2_coeFn 2 (𝓕 g : LpC 2), hcomp] with η h1 h2
      rw [h1]
      exact h2
    have hFgR2_int : Integrable ((𝓕 (lpCEquivR2 2 g) : L2R 2) : R2 → ℂ) volume :=
      (measurePreserving_cEquivR2_symm.integrable_comp_of_integrable hFg_int).congr hFgR2_ae.symm
    have hinvR2 := ae_eq_fourierInv_of_integrable_fourier (lpCEquivR2 2 g) hFgR2_int
    have hinv_eq : ∀ x : R2,
        𝓕⁻ ((𝓕 (lpCEquivR2 2 g) : L2R 2) : R2 → ℂ) x =
          𝓕⁻ (fun ξ : ℂ => beurlingMult ξ * 𝓕 (φ : ℂ → ℂ) ξ) (cEquivR2.symm x) := fun x => by
      have h1 : 𝓕⁻ ((𝓕 (lpCEquivR2 2 g) : L2R 2) : R2 → ℂ) x =
          𝓕⁻ (fun η => beurlingMult (cEquivR2.symm η) * 𝓕 (φ : ℂ → ℂ) (cEquivR2.symm η)) x := by
        rw [Real.fourierInv_eq', Real.fourierInv_eq']
        refine integral_congr_ae ?_
        filter_upwards [hFgR2_ae] with η hη
        rw [hη]
      rw [h1]
      exact Real.fourierInv_comp_linearIsometry cEquivR2.symm
        (fun ξ : ℂ => beurlingMult ξ * 𝓕 (φ : ℂ → ℂ) ξ) x
    have hR2_ae : (lpCEquivR2 2 g : R2 → ℂ) =ᵐ[volume]
        fun x => 𝓕⁻ (fun ξ : ℂ => beurlingMult ξ * 𝓕 (φ : ℂ → ℂ) ξ) (cEquivR2.symm x) := by
      filter_upwards [hinvR2] with x hx
      rw [hx, hinv_eq x]
    have hpull := measurePreserving_cEquivR2.quasiMeasurePreserving.ae_eq_comp hR2_ae
    have hcomp2 := measurePreserving_cEquivR2.quasiMeasurePreserving.ae_eq_comp
      (lpCEquivR2_coeFn 2 g)
    filter_upwards [hpull, hcomp2] with z hz1 hz2
    dsimp only [Function.comp_apply] at hz1 hz2
    rw [cEquivR2.symm_apply_apply] at hz1 hz2
    rw [← hz2, hz1]
  apply Lp.ext
  filter_upwards [hLHS, hRHS] with z h1 h2
  rw [h1, h2]
  exact beurlingTransform_eq_fourierInv_conj_div φ.continuous φ.integrable (𝓕 φ).integrable z

/-- **Exact `L²(ℂ)` Isometry of `beurlingCLM 2`:** `‖beurlingCLM 2 one_lt_two f‖ = ‖f‖` for every
`f ∈ L²(ℂ)`. -/
theorem norm_beurlingCLM_two_apply (f : LpC (ENNReal.ofReal 2)) :
    ‖beurlingCLM 2 one_lt_two f‖ = ‖f‖ := by
  have h := beurlingCLM_two_eq_beurlingFourierC (lpCEquivOfRealTwo f)
  rw [lpCEquivOfRealTwo.symm_apply_apply] at h
  have hnorm := congrArg norm h
  rw [lpCEquivOfRealTwo.norm_map, beurlingFourierC.norm_map, lpCEquivOfRealTwo.norm_map] at hnorm
  exact hnorm

/-- **The Beurling–Ahlfors unitary operator on `L²(ℝ²)`** (`L2R 2`), transported from `L²(ℂ)`. -/
def beurlingR2 : L2R 2 ≃ₗᵢ[ℂ] L2R 2 :=
  (lpCEquivR2 2).symm.trans (beurlingFourierC.trans (lpCEquivR2 2))

/-- Bounded linear operator view `beurlingR2CLM : L2R 2 →L[ℂ] L2R 2`. -/
def beurlingR2CLM : L2R 2 →L[ℂ] L2R 2 := beurlingR2.toLinearIsometry.toContinuousLinearMap

@[simp] theorem beurlingR2CLM_apply (f : L2R 2) : beurlingR2CLM f = beurlingR2 f := rfl

/-- Inverse bounded linear operator view `beurlingR2SymmCLM : L2R 2 →L[ℂ] L2R 2`. -/
def beurlingR2SymmCLM : L2R 2 →L[ℂ] L2R 2 :=
  beurlingR2.symm.toLinearIsometry.toContinuousLinearMap

@[simp] theorem beurlingR2SymmCLM_apply (f : L2R 2) : beurlingR2SymmCLM f = beurlingR2.symm f := rfl

theorem beurlingR2_coeFn_ae (f : L2R 2) :
    (beurlingR2 f : R2 → ℂ) =ᵐ[volume]
      fun x => beurlingTransform ((lpCEquivR2 2).symm f) (cEquivR2.symm x) := by
  have hident := beurlingCLM_two_eq_beurlingFourierC ((lpCEquivR2 2).symm f)
  have h1 : beurlingR2 f = lpCEquivR2 2
      (lpCEquivOfRealTwo (beurlingCLM 2 one_lt_two
        (lpCEquivOfRealTwo.symm ((lpCEquivR2 2).symm f)))) := by
    change lpCEquivR2 2 (beurlingFourierC ((lpCEquivR2 2).symm f)) = _
    rw [hident]
  rw [h1]
  have hae1 := lpCEquivR2_coeFn 2
    (lpCEquivOfRealTwo (beurlingCLM 2 one_lt_two
      (lpCEquivOfRealTwo.symm ((lpCEquivR2 2).symm f))))
  have hae2 := measurePreserving_cEquivR2_symm.quasiMeasurePreserving.ae_eq_comp
    (lpCEquivOfRealTwo_coeFn (beurlingCLM 2 one_lt_two
      (lpCEquivOfRealTwo.symm ((lpCEquivR2 2).symm f))))
  have hae3 := measurePreserving_cEquivR2_symm.quasiMeasurePreserving.ae_eq_comp
    (beurlingCLM_coeFn one_lt_two (lpCEquivOfRealTwo.symm ((lpCEquivR2 2).symm f)))
  have hbt_eq := beurlingTransform_congr_ae_of_memLp2
    (Lp.memLp (lpCEquivOfRealTwo.symm ((lpCEquivR2 2).symm f)))
    (memLp_ofReal_of_two ((lpCEquivR2 2).symm f))
    (lpCEquivOfRealTwo_symm_coeFn ((lpCEquivR2 2).symm f))
  have hae4 := measurePreserving_cEquivR2_symm.quasiMeasurePreserving.ae_eq_comp hbt_eq
  filter_upwards [hae1, hae2, hae3, hae4] with x h1' h2' h3' h4'
  dsimp only [Function.comp_apply] at h2' h3' h4'
  rw [h1', h2', h3', h4']

/-- Exact `L²(ℝ²)` Fourier multiplier formula for `beurlingR2`. -/
theorem fourier_beurlingR2_coeFn (f : L2R 2) :
    ((𝓕 (beurlingR2 f) : L2R 2) : R2 → ℂ) =ᵐ[volume]
      fun ξ => beurlingMult (cEquivR2.symm ξ) * ((𝓕 f : L2R 2) : R2 → ℂ) ξ := by
  have hF : (𝓕 (beurlingR2 f) : L2R 2) =
      lpCEquivR2 2 (mulBeurlingMultC (𝓕 ((lpCEquivR2 2).symm f) : LpC 2)) := by
    change (𝓕 (lpCEquivR2 2 (beurlingFourierC ((lpCEquivR2 2).symm f))) : L2R 2) = _
    rw [fourier_lpCEquivR2]
    congr 1
    exact (Lp.fourierTransformₗᵢ ℂ ℂ).apply_symm_apply _
  have hFsymm : lpCEquivR2 2 (𝓕 ((lpCEquivR2 2).symm f) : LpC 2) = (𝓕 f : L2R 2) := by
    rw [← fourier_lpCEquivR2, (lpCEquivR2 2).apply_symm_apply]
  rw [hF]
  have h1 := lpCEquivR2_coeFn 2 (mulBeurlingMultC (𝓕 ((lpCEquivR2 2).symm f) : LpC 2))
  have h2 := measurePreserving_cEquivR2_symm.quasiMeasurePreserving.ae_eq_comp
    (mulBeurlingMultC_coeFn (𝓕 ((lpCEquivR2 2).symm f) : LpC 2))
  have h3 := lpCEquivR2_coeFn 2 (𝓕 ((lpCEquivR2 2).symm f) : LpC 2)
  rw [hFsymm] at h3
  filter_upwards [h1, h2, h3] with ξ hξ1 hξ2 hξ3
  dsimp only [Function.comp_apply] at hξ2
  rw [hξ1, hξ2, hξ3]

theorem fourier_beurlingR2_symm_coeFn (f : L2R 2) :
    ((𝓕 (beurlingR2.symm f) : L2R 2) : R2 → ℂ) =ᵐ[volume]
      fun ξ => starRingEnd ℂ (beurlingMult (cEquivR2.symm ξ)) * ((𝓕 f : L2R 2) : R2 → ℂ) ξ := by
  have h1 := fourier_beurlingR2_coeFn (beurlingR2.symm f)
  rw [beurlingR2.apply_symm_apply] at h1
  have hne : ∀ᵐ ξ : R2 ∂volume, cEquivR2.symm ξ ≠ 0 :=
    measurePreserving_cEquivR2_symm.quasiMeasurePreserving.ae ae_ne_zero_complex
  filter_upwards [h1, hne] with ξ hξ hneξ
  have hmul := congrArg (fun z : ℂ => starRingEnd ℂ (beurlingMult (cEquivR2.symm ξ)) * z) hξ
  rw [← mul_assoc,
    mul_comm (starRingEnd ℂ (beurlingMult (cEquivR2.symm ξ))) (beurlingMult (cEquivR2.symm ξ)),
    beurlingMult_mul_conj_of_ne_zero hneξ, one_mul] at hmul
  exact hmul.symm

/-- **Exact Commutation of `beurlingR2CLM` with Every Spectral Projection `spectralProj Y hY`.** -/
theorem beurlingR2_comm_spectralProj (Y : Set R2) (hY : MeasurableSet Y) :
    beurlingR2CLM * spectralProj Y hY = spectralProj Y hY * beurlingR2CLM := by
  ext1 f
  change beurlingR2 (spectralProj Y hY f) = spectralProj Y hY (beurlingR2 f)
  apply (Lp.fourierTransformₗᵢ R2 ℂ).injective
  change (𝓕 (beurlingR2 (spectralProj Y hY f)) : L2R 2) =
    (𝓕 (spectralProj Y hY (beurlingR2 f)) : L2R 2)
  rw [fourier_spectralProj Y hY (beurlingR2 f)]
  apply Lp.ext
  have hL1 := fourier_beurlingR2_coeFn (spectralProj Y hY f)
  rw [fourier_spectralProj Y hY f] at hL1
  filter_upwards [hL1, spatialProj_coeFn Y hY (𝓕 f : L2R 2),
    spatialProj_coeFn Y hY (𝓕 (beurlingR2 f) : L2R 2), fourier_beurlingR2_coeFn f]
    with ξ hl1 hl2 hr1 hr2
  rw [hl1, hl2, hr1]
  by_cases hξ : ξ ∈ Y
  · simp [Set.indicator, hξ, hr2]
  · simp [Set.indicator, hξ]

theorem beurlingR2_symm_comm_spectralProj (Y : Set R2) (hY : MeasurableSet Y) :
    beurlingR2SymmCLM * spectralProj Y hY = spectralProj Y hY * beurlingR2SymmCLM := by
  ext1 f
  change beurlingR2.symm (spectralProj Y hY f) = spectralProj Y hY (beurlingR2.symm f)
  apply beurlingR2.injective
  rw [beurlingR2.apply_symm_apply]
  have hc := congrArg (fun T : L2R 2 →L[ℂ] L2R 2 => T (beurlingR2.symm f))
    (beurlingR2_comm_spectralProj Y hY)
  change beurlingR2 (spectralProj Y hY (beurlingR2.symm f)) =
    spectralProj Y hY (beurlingR2 (beurlingR2.symm f)) at hc
  rw [beurlingR2.apply_symm_apply] at hc
  exact hc.symm

theorem beurlingR2_pow_comm_spectralProj (Y : Set R2) (hY : MeasurableSet Y) (n : ℕ) :
    beurlingR2CLM ^ n * spectralProj Y hY = spectralProj Y hY * beurlingR2CLM ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, mul_assoc, beurlingR2_comm_spectralProj Y hY, ← mul_assoc, ih, mul_assoc]

/-- `beurlingR2` preserves Fourier support `Y` identically. -/
theorem fourier_beurlingR2_ae_zero_compl {Y : Set R2} {f : L2R 2}
    (hf : ((𝓕 f : L2R 2) : R2 → ℂ) =ᵐ[volume.restrict Yᶜ] 0) :
    ((𝓕 (beurlingR2 f) : L2R 2) : R2 → ℂ) =ᵐ[volume.restrict Yᶜ] 0 := by
  have h1 := ae_restrict_of_ae (s := Yᶜ) (fourier_beurlingR2_coeFn f)
  filter_upwards [h1, hf] with ξ hξ1 hξ2
  rw [hξ1, hξ2, Pi.zero_apply, mul_zero]

theorem memLp_conjR2 (f : L2R 2) :
    MemLp (fun x : R2 => starRingEnd ℂ (f x)) 2 volume :=
  (Lp.memLp f).norm.mono'
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x => by simp)

/-- Pointwise complex conjugation isometry `conjR2 : L2R 2 ≃ₗᵢ[ℝ] L2R 2`. -/
def conjR2 : L2R 2 ≃ₗᵢ[ℝ] L2R 2 where
  toFun f := (memLp_conjR2 f).toLp (fun x => starRingEnd ℂ (f x))
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_conjR2 (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_conjR2 f).toLp _) ((memLp_conjR2 g).toLp _),
      (memLp_conjR2 f).coeFn_toLp, (memLp_conjR2 g).coeFn_toLp,
      Lp.coeFn_add f g] with x hx1 hx2 hx3 hx4 hfg
    rw [hx1, hx2, Pi.add_apply, hx3, hx4, hfg, Pi.add_apply, map_add]
  map_smul' r f := by
    apply Lp.ext
    simp only [RingHom.id_apply]
    filter_upwards [(memLp_conjR2 (r • f)).coeFn_toLp,
      Lp.coeFn_smul r ((memLp_conjR2 f).toLp _),
      (memLp_conjR2 f).coeFn_toLp, Lp.coeFn_smul r f] with x hx1 hx2 hx3 hrf
    rw [hx1, hx2, Pi.smul_apply, hx3, hrf, Pi.smul_apply, Complex.real_smul, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
  invFun f := (memLp_conjR2 f).toLp (fun x => starRingEnd ℂ (f x))
  left_inv f := by
    apply Lp.ext
    filter_upwards [(memLp_conjR2 f).coeFn_toLp,
      (memLp_conjR2 ((memLp_conjR2 f).toLp _)).coeFn_toLp] with x hx1 hx2
    rw [hx2, hx1, RingHomCompTriple.comp_apply, RingHom.id_apply]
  right_inv f := by
    apply Lp.ext
    filter_upwards [(memLp_conjR2 f).coeFn_toLp,
      (memLp_conjR2 ((memLp_conjR2 f).toLp _)).coeFn_toLp] with x hx1 hx2
    rw [hx2, hx1, RingHomCompTriple.comp_apply, RingHom.id_apply]
  norm_map' f := by
    have h : ‖(memLp_conjR2 f).toLp (fun x => starRingEnd ℂ (f x))‖ = ‖f‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_congr_norm_ae (memLp_conjR2 f).aestronglyMeasurable (Lp.aestronglyMeasurable f)
          (Eventually.of_forall fun x => by simp))
    exact h

/-- Real-linear bounded operator view `conjR2CLM : L2R 2 →L[ℝ] L2R 2`. -/
def conjR2CLM : L2R 2 →L[ℝ] L2R 2 := conjR2.toLinearIsometry.toContinuousLinearMap

@[simp] theorem conjR2CLM_apply (f : L2R 2) : conjR2CLM f = conjR2 f := rfl

theorem conjR2_coeFn (f : L2R 2) :
    (conjR2 f : R2 → ℂ) =ᵐ[volume] fun x => starRingEnd ℂ (f x) :=
  (memLp_conjR2 f).coeFn_toLp

/-- Coordinate negation unitary `negR2 : L2R 2 ≃ₗᵢ[ℂ] L2R 2` (`(negR2 f)(x) = f(-x)`). -/
def negR2 : L2R 2 ≃ₗᵢ[ℂ] L2R 2 where
  toFun f := Lp.compMeasurePreserving (fun x : R2 => -x) (Measure.measurePreserving_neg volume) f
  map_add' f g :=
    (Lp.compMeasurePreservingₗ (𝕜 := ℂ) (fun x : R2 => -x)
      (Measure.measurePreserving_neg volume)).map_add f g
  map_smul' c f :=
    (Lp.compMeasurePreservingₗ (𝕜 := ℂ) (fun x : R2 => -x)
      (Measure.measurePreserving_neg volume)).map_smul c f
  invFun f := Lp.compMeasurePreserving (fun x : R2 => -x) (Measure.measurePreserving_neg volume) f
  left_inv f := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (p := 2) (E := ℂ) f
      (Measure.measurePreserving_neg volume)
    have h2 := Lp.coeFn_compMeasurePreserving (p := 2) (E := ℂ)
      (Lp.compMeasurePreserving (fun x : R2 => -x) (Measure.measurePreserving_neg volume) f)
      (Measure.measurePreserving_neg volume)
    have h1' := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h2, h1'] with x hx1 hx2
    rw [hx1]
    dsimp only [Function.comp_apply] at hx2 ⊢
    rw [hx2, neg_neg]
  right_inv f := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (p := 2) (E := ℂ) f
      (Measure.measurePreserving_neg volume)
    have h2 := Lp.coeFn_compMeasurePreserving (p := 2) (E := ℂ)
      (Lp.compMeasurePreserving (fun x : R2 => -x) (Measure.measurePreserving_neg volume) f)
      (Measure.measurePreserving_neg volume)
    have h1' := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp h1
    filter_upwards [h2, h1'] with x hx1 hx2
    rw [hx1]
    dsimp only [Function.comp_apply] at hx2 ⊢
    rw [hx2, neg_neg]
  norm_map' f := Lp.norm_compMeasurePreserving f (Measure.measurePreserving_neg volume)

theorem negR2_coeFn (f : L2R 2) :
    (negR2 f : R2 → ℂ) =ᵐ[volume] fun x => f (-x) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

/-- Exact `L²` Fourier conjugation law on `ℝ²`: `𝓕 (conjR2 f) = conjR2 (negR2 (𝓕 f))`. -/
theorem fourier_conjR2 (f : L2R 2) :
    (𝓕 (conjR2 f) : L2R 2) = conjR2 (negR2 (𝓕 f : L2R 2)) := by
  have hcont1 : Continuous (fun g : L2R 2 => (𝓕 (conjR2 g) : L2R 2)) :=
    (Lp.fourierTransformₗᵢ R2 ℂ).continuous.comp conjR2.continuous
  have hcont2 : Continuous (fun g : L2R 2 => conjR2 (negR2 (𝓕 g : L2R 2))) :=
    conjR2.continuous.comp (negR2.continuous.comp (Lp.fourierTransformₗᵢ R2 ℂ).continuous)
  refine (SchwartzMap.denseRange_toLpCLM (E := R2) (F := ℂ) (μ := (volume : Measure R2)) (p := 2)
    ENNReal.ofNat_ne_top).induction_on f (isClosed_eq hcont1 hcont2) fun φ => ?_
  let fφ : L2R 2 := SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R2) φ
  let φc : 𝓢(R2, ℂ) :=
    φ.postcompCLM (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ)
  have hconj_toLp : conjR2 fφ = φc.toLp 2 (volume : Measure R2) := by
    apply Lp.ext
    have h2 : (fφ : R2 → ℂ) =ᵐ[volume] φ := φ.coeFn_toLp 2 volume
    filter_upwards [conjR2_coeFn fφ, h2, φc.coeFn_toLp 2 volume] with x h1 h2' h3
    rw [h1, h2', h3, SchwartzMap.postcompCLM_apply]
    rfl
  have hL : (𝓕 (conjR2 fφ) : L2R 2) = (𝓕 φc).toLp 2 (volume : Measure R2) := by
    rw [hconj_toLp, SchwartzMap.toLp_fourier_eq]
  have hFφ : (𝓕 fφ : L2R 2) = (𝓕 φ).toLp 2 (volume : Measure R2) := SchwartzMap.toLp_fourier_eq φ
  rw [hL, hFφ]
  apply Lp.ext
  have hneg_ae := negR2_coeFn ((𝓕 φ).toLp 2 (volume : Measure R2))
  have hFφ_neg := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    ((𝓕 φ).coeFn_toLp 2 volume)
  filter_upwards [(𝓕 φc).coeFn_toLp 2 volume, conjR2_coeFn _, hneg_ae, hFφ_neg]
    with ξ h1 h2 h3 h4
  rw [h1, h2, h3]
  dsimp only [Function.comp_apply] at h4
  rw [h4]
  change (𝓕 (φc : R2 → ℂ) ξ) = starRingEnd ℂ (𝓕 (φ : R2 → ℂ) (-ξ))
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [φc, SchwartzMap.postcompCLM_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
    Complex.conj_I, inner_neg_right]
  congr 2
  push_cast
  ring

/-- **Exact Conjugate-Linear Spectral Reflection:** `conjR2CLM ∘ P_Y = P_{-Y} ∘ conjR2CLM`. -/
theorem conjR2_comp_spectralProj (Y : Set R2) (hY : MeasurableSet Y) :
    conjR2CLM.comp ((spectralProj Y hY).restrictScalars ℝ) =
      ((spectralProj (-Y) hY.neg).restrictScalars ℝ).comp conjR2CLM := by
  ext1 f
  change conjR2 (spectralProj Y hY f) = spectralProj (-Y) hY.neg (conjR2 f)
  apply (Lp.fourierTransformₗᵢ R2 ℂ).injective
  change (𝓕 (conjR2 (spectralProj Y hY f)) : L2R 2) =
    (𝓕 (spectralProj (-Y) hY.neg (conjR2 f)) : L2R 2)
  rw [fourier_conjR2, fourier_spectralProj (-Y) hY.neg (conjR2 f), fourier_conjR2,
    fourier_spectralProj Y hY f]
  apply Lp.ext
  have hL1 := conjR2_coeFn (negR2 (spatialProj Y hY (𝓕 f : L2R 2)))
  have hL2 := negR2_coeFn (spatialProj Y hY (𝓕 f : L2R 2))
  have hL3 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    (spatialProj_coeFn Y hY (𝓕 f : L2R 2))
  have hR1 := spatialProj_coeFn (-Y) hY.neg (conjR2 (negR2 (𝓕 f : L2R 2)))
  have hR2 := conjR2_coeFn (negR2 (𝓕 f : L2R 2))
  have hR3 := negR2_coeFn (𝓕 f : L2R 2)
  filter_upwards [hL1, hL2, hL3, hR1, hR2, hR3] with ξ hl1 hl2 hl3 hr1 hr2 hr3
  dsimp only [Function.comp_apply] at hl3
  rw [hl1, hl2, hl3, hr1]
  by_cases hξ : ξ ∈ -Y
  · have hneg : -ξ ∈ Y := by simpa [Set.mem_neg] using hξ
    simp [Set.indicator, hξ, hneg, hr2, hr3]
  · have hneg : -ξ ∉ Y := by simpa [Set.mem_neg] using hξ
    simp [Set.indicator, hξ, hneg]

/-- Line-porosity is invariant under negation `Y ↦ -Y`. -/
theorem porousOnLines_neg {d : ℕ} {ν α₀ α₁ : ℝ} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY : PorousOnLines ν α₀ α₁ Y) : PorousOnLines ν α₀ α₁ (-Y) := by
  intro R hR y₁ y₂ hdist
  obtain ⟨x, hxseg, hdisj⟩ := hY R hR (-y₁) (-y₂) (by simpa [dist_neg_neg] using hdist)
  refine ⟨-x, ?_, ?_⟩
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hxseg
    refine ⟨a, b, ha, hb, hab, ?_⟩
    simp [smul_neg, add_comm]
  · ext z
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_neg, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hz hzY
    have hdist' : dist (-z) x ≤ ν * R := by
      simpa [← dist_neg_neg (-z) x, neg_neg] using hz
    have hmem : -z ∈ Metric.closedBall x (ν * R) ∩ Y := ⟨hdist', hzY⟩
    rw [hdisj] at hmem
    exact hmem

theorem neg_cube_symm {d : ℕ} (a : ℝ) : -(cube (d := d) (-a) a) = cube (d := d) (-a) a := by
  ext x
  simp only [Set.mem_neg, cube, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
  constructor
  · intro h i
    have hi : -a ≤ -(x i) ∧ -(x i) ≤ a := h i
    change -a ≤ x i ∧ x i ≤ a
    exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
  · intro h i
    have hi : -a ≤ x i ∧ x i ≤ a := h i
    change -a ≤ -(x i) ∧ -(x i) ≤ a
    exact ⟨by linarith [hi.2], by linarith [hi.1]⟩

end BeurlingFourierMultiplier

/-! ### Section 3: Beurling–Ahlfors & Astala–Päivärinta FUP + Supercritical `‖μ‖_∞ ≥ 1` Inversion -/

section BeurlingFUPAndSupercritical

/-- **Exact Operator-Norm Identity for Beurling–Ahlfors FUP:** because `beurlingR2` is a surjective
isometry commuting with `spectralProj Y hY`, `‖P_X B^n P_Y‖ = ‖P_X P_Y‖` identically. -/
theorem norm_spatialProj_beurlingR2_pow_spectralProj_eq
    (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y) (n : ℕ) :
    ‖spatialProj X hX * beurlingR2CLM ^ n * spectralProj Y hY‖ =
      ‖spatialProj X hX * spectralProj Y hY‖ := by
  rw [mul_assoc, beurlingR2_pow_comm_spectralProj Y hY n, ← mul_assoc]
  have hsurj : Function.Surjective (beurlingR2CLM ^ n) := by
    induction n with
    | zero => exact Function.surjective_id
    | succ n ih =>
        rw [pow_succ]
        intro g
        obtain ⟨y, hy⟩ := ih g
        obtain ⟨x, hx⟩ := beurlingR2.surjective y
        refine ⟨x, ?_⟩
        change (beurlingR2CLM ^ n) (beurlingR2 x) = g
        rw [hx, hy]
  have hiso : ∀ f : L2R 2, ‖(beurlingR2CLM ^ n) f‖ = ‖f‖ := by
    clear hsurj
    induction n with
    | zero => intro f; simp
    | succ n ih =>
        intro f
        rw [pow_succ]
        change ‖(beurlingR2CLM ^ n) (beurlingR2 f)‖ = ‖f‖
        rw [ih, beurlingR2.norm_map]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    change ‖(spatialProj X hX * spectralProj Y hY) ((beurlingR2CLM ^ n) f)‖ ≤ _
    calc ‖(spatialProj X hX * spectralProj Y hY) ((beurlingR2CLM ^ n) f)‖
        ≤ ‖spatialProj X hX * spectralProj Y hY‖ * ‖(beurlingR2CLM ^ n) f‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖spatialProj X hX * spectralProj Y hY‖ * ‖f‖ := by rw [hiso]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => ?_
    obtain ⟨f, rfl⟩ := hsurj g
    calc ‖(spatialProj X hX * spectralProj Y hY) ((beurlingR2CLM ^ n) f)‖
        = ‖((spatialProj X hX * spectralProj Y hY) * beurlingR2CLM ^ n) f‖ := rfl
      _ ≤ ‖(spatialProj X hX * spectralProj Y hY) * beurlingR2CLM ^ n‖ * ‖f‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(spatialProj X hX * spectralProj Y hY) * beurlingR2CLM ^ n‖ *
            ‖(beurlingR2CLM ^ n) f‖ := by rw [hiso]

theorem norm_spatialProj_beurlingR2_spectralProj_eq
    (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    ‖spatialProj X hX * beurlingR2CLM * spectralProj Y hY‖ =
      ‖spatialProj X hX * spectralProj Y hY‖ := by
  simpa [pow_one] using norm_spatialProj_beurlingR2_pow_spectralProj_eq X Y hX hY 1

/-- **Exact Conjugate-Linear Astala–Päivärinta FUP Norm Identity:**
`‖P_X ∘ conj ∘ B ∘ P_Y‖_ℝ = ‖P_X P_{-Y}‖_ℂ`. -/
theorem norm_spatialProj_conjR2_beurlingR2_spectralProj_eq
    (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    ‖((spatialProj X hX).restrictScalars ℝ).comp
        (conjR2CLM.comp
          ((beurlingR2CLM.restrictScalars ℝ).comp
            ((spectralProj Y hY).restrictScalars ℝ)))‖ =
      ‖spatialProj X hX * spectralProj (-Y) hY.neg‖ := by
  let U : L2R 2 ≃ₗᵢ[ℝ] L2R 2 :=
    { toFun := fun f => conjR2 (beurlingR2 f)
      invFun := fun f => beurlingR2.symm (conjR2.symm f)
      map_add' := fun f g => by simp
      map_smul' := fun r f => by
        simp only [RingHom.id_apply]
        have hr : beurlingR2 (r • f) = r • beurlingR2 f :=
          beurlingR2.toLinearMap.map_smul_of_tower r f
        rw [hr, map_smul]
      left_inv := fun f => by simp
      right_inv := fun f => by simp
      norm_map' := fun f => (conjR2.norm_map (beurlingR2 f)).trans (beurlingR2.norm_map f) }
  let UCLM : L2R 2 →L[ℝ] L2R 2 := U.toLinearIsometry.toContinuousLinearMap
  have hcomm :
      ((spatialProj X hX).restrictScalars ℝ).comp
        (conjR2CLM.comp
          ((beurlingR2CLM.restrictScalars ℝ).comp
            ((spectralProj Y hY).restrictScalars ℝ))) =
      ((spatialProj X hX * spectralProj (-Y) hY.neg).restrictScalars ℝ).comp UCLM := by
    ext1 f
    have h1 : beurlingR2 (spectralProj Y hY f) = spectralProj Y hY (beurlingR2 f) :=
      congrArg (fun T : L2R 2 →L[ℂ] L2R 2 => T f) (beurlingR2_comm_spectralProj Y hY)
    have h2 : conjR2 (spectralProj Y hY (beurlingR2 f)) =
        spectralProj (-Y) hY.neg (conjR2 (beurlingR2 f)) :=
      congrArg (fun T : L2R 2 →L[ℝ] L2R 2 => T (beurlingR2 f)) (conjR2_comp_spectralProj Y hY)
    change spatialProj X hX (conjR2 (beurlingR2 (spectralProj Y hY f))) =
      spatialProj X hX (spectralProj (-Y) hY.neg (conjR2 (beurlingR2 f)))
    rw [h1, h2]
  rw [hcomm]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    change ‖(spatialProj X hX * spectralProj (-Y) hY.neg) (U f)‖ ≤ _
    calc ‖(spatialProj X hX * spectralProj (-Y) hY.neg) (U f)‖
        ≤ ‖spatialProj X hX * spectralProj (-Y) hY.neg‖ * ‖U f‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖spatialProj X hX * spectralProj (-Y) hY.neg‖ * ‖f‖ := by rw [U.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g => ?_
    obtain ⟨f, rfl⟩ := U.surjective g
    calc ‖(spatialProj X hX * spectralProj (-Y) hY.neg) (U f)‖
        = ‖(((spatialProj X hX * spectralProj (-Y) hY.neg).restrictScalars ℝ).comp UCLM) f‖ := rfl
      _ ≤ ‖((spatialProj X hX * spectralProj (-Y) hY.neg).restrictScalars ℝ).comp UCLM‖ * ‖f‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖((spatialProj X hX * spectralProj (-Y) hY.neg).restrictScalars ℝ).comp UCLM‖ *
            ‖U f‖ := by rw [U.norm_map]

/-- **Beurling–Ahlfors & Astala–Päivärinta Fractal Uncertainty Principle (`Pillar #5 × #6B`):**
For any porosity `ν > 0`, there exist `β, C, h₀ > 0` (`h₀ ≤ 1/100`) such that for every scale
`h ∈ (0, h₀)`, every `ν`-ball-porous `X ⊆ [-1, 1]²`, and every `ν`-line-porous `Y ⊆ [-h⁻¹, h⁻¹]²`:
1. `‖P_X B P_Y‖ = ‖P_X P_Y‖ ≤ C h^β < 1`,
2. For every `f ∈ L²(ℝ²)` with `supp(𝓕 f) ⊆ Y`, `‖P_X (B f)‖₂ ≤ C h^β ‖f‖₂`, AND
3. **Astala–Päivärinta conjugate-linear FUP (no symmetry on `Y` required):**
   `‖P_X conj B P_Y‖_ℝ = ‖P_X P_{-Y}‖_ℂ ≤ C h^β < 1`. -/
theorem beurlingAhlfors_fractal_uncertainty_principle (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        (‖spatialProj X hX * beurlingR2CLM * spectralProj Y hY‖ =
            ‖spatialProj X hX * spectralProj Y hY‖ ∧
          ‖spatialProj X hX * beurlingR2CLM * spectralProj Y hY‖ ≤ C * h ^ β ∧
          C * h ^ β < 1) ∧
        (∀ f : L2R 2, ((𝓕 f : L2R 2) : R2 → ℂ) =ᵐ[volume.restrict Yᶜ] 0 →
          ‖spatialProj X hX (beurlingR2 f)‖ ≤ C * h ^ β * ‖f‖) ∧
        (‖((spatialProj X hX).restrictScalars ℝ).comp
            (conjR2CLM.comp
              ((beurlingR2CLM.restrictScalars ℝ).comp
                ((spectralProj Y hY).restrictScalars ℝ)))‖ ≤ C * h ^ β) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀, hh₀_le, hfup⟩ := fup_spatial_spectral_contraction (d := 2) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀, hh₀_le, fun h X Y hX hY hh hXcube hXpor hYcube hYpor => ?_⟩
  obtain ⟨hbd, hlt1⟩ := hfup h X Y hX hY hh hXcube hXpor hYcube hYpor
  have hYneg_cube : -Y ⊆ cube (-h⁻¹) h⁻¹ := by
    rw [← neg_cube_symm h⁻¹]
    exact Set.neg_subset_neg.mpr hYcube
  obtain ⟨hbd_neg, -⟩ :=
    hfup h X (-Y) hX hY.neg hh hXcube hXpor hYneg_cube (porousOnLines_neg hYpor)
  have heqB := norm_spatialProj_beurlingR2_spectralProj_eq X Y hX hY
  have heqAP := norm_spatialProj_conjR2_beurlingR2_spectralProj_eq X Y hX hY
  refine ⟨⟨heqB, heqB.trans_le hbd, hlt1⟩, fun f hf => ?_, heqAP.trans_le hbd_neg⟩
  have hPf : spectralProj Y hY f = f := by
    apply (Lp.fourierTransformₗᵢ R2 ℂ).injective
    change (𝓕 (spectralProj Y hY f) : L2R 2) = (𝓕 f : L2R 2)
    rw [fourier_spectralProj Y hY f]
    apply Lp.ext
    have hzero : ∀ᵐ ξ : R2 ∂volume, ξ ∉ Y → ((𝓕 f : L2R 2) : R2 → ℂ) ξ = 0 :=
      (ae_restrict_iff' hY.compl).mp hf
    filter_upwards [spatialProj_coeFn Y hY (𝓕 f : L2R 2), hzero] with ξ hξ1 hξ2
    rw [hξ1]
    by_cases hξ : ξ ∈ Y
    · simp [Set.indicator, hξ]
    · simp [Set.indicator, hξ, hξ2 hξ]
  calc ‖spatialProj X hX (beurlingR2 f)‖
      = ‖(spatialProj X hX * beurlingR2CLM * spectralProj Y hY) f‖ := by
        change _ = ‖spatialProj X hX (beurlingR2 (spectralProj Y hY f))‖
        rw [hPf]
    _ ≤ ‖spatialProj X hX * beurlingR2CLM * spectralProj Y hY‖ * ‖f‖ :=
        ContinuousLinearMap.le_opNorm _ f
    _ ≤ C * h ^ β * ‖f‖ := mul_le_mul_of_nonneg_right (heqB.trans_le hbd) (norm_nonneg f)

/-- Pointwise `L^∞(ℝ²)` multiplication operator `mulR2CLM μ : L2R 2 →L[ℂ] L2R 2`. -/
def mulR2CLM (μ : Lp ℂ ∞ (volume : Measure R2)) : L2R 2 →L[ℂ] L2R 2 :=
  (lpCEquivR2 2).toLinearIsometry.toContinuousLinearMap.comp
    ((mulCLM 2 ((lpCEquivR2 ∞).symm μ)).comp
      (lpCEquivR2 2).symm.toLinearIsometry.toContinuousLinearMap)

theorem mulR2CLM_coeFn (μ : Lp ℂ ∞ (volume : Measure R2)) (f : L2R 2) :
    (mulR2CLM μ f : R2 → ℂ) =ᵐ[volume] fun x => μ x * f x := by
  have h1 := lpCEquivR2_coeFn 2 (mulCLM 2 ((lpCEquivR2 ∞).symm μ) ((lpCEquivR2 2).symm f))
  have h2 := measurePreserving_cEquivR2_symm.quasiMeasurePreserving.ae_eq_comp
    (mulCLM_coeFn ((lpCEquivR2 ∞).symm μ) ((lpCEquivR2 2).symm f))
  have h3 := measurePreserving_cEquivR2_symm.quasiMeasurePreserving.ae_eq_comp
    (lpCEquivR2_symm_coeFn ∞ μ)
  have h4 := measurePreserving_cEquivR2_symm.quasiMeasurePreserving.ae_eq_comp
    (lpCEquivR2_symm_coeFn 2 f)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  dsimp only [Function.comp_apply] at hx2 hx3 hx4
  rw [cEquivR2.apply_symm_apply] at hx3 hx4
  change ((lpCEquivR2 2) ((mulCLM 2 ((lpCEquivR2 ∞).symm μ)) ((lpCEquivR2 2).symm f)) : R2 → ℂ) x =
    μ x * f x
  rw [hx1, hx2, hx3, hx4]

theorem norm_mulR2CLM_le (μ : Lp ℂ ∞ (volume : Measure R2)) : ‖mulR2CLM μ‖ ≤ ‖μ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg μ) fun f => ?_
  change ‖lpCEquivR2 2 (mulCLM 2 ((lpCEquivR2 ∞).symm μ) ((lpCEquivR2 2).symm f))‖ ≤ _
  rw [(lpCEquivR2 2).norm_map]
  calc ‖mulCLM 2 ((lpCEquivR2 ∞).symm μ) ((lpCEquivR2 2).symm f)‖
      ≤ ‖mulCLM 2 ((lpCEquivR2 ∞).symm μ)‖ * ‖(lpCEquivR2 2).symm f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(lpCEquivR2 ∞).symm μ‖ * ‖f‖ := by
        rw [(lpCEquivR2 2).symm.norm_map]
        exact mul_le_mul_of_nonneg_right (norm_mulCLM_le _) (norm_nonneg f)
    _ = ‖μ‖ * ‖f‖ := by rw [(lpCEquivR2 ∞).symm.norm_map]

/-- If `μ ∈ L^∞(ℝ²)` vanishes a.e. outside `X`, then `M_μ = M_μ ∘ P_X`. -/
theorem mulR2CLM_comp_spatialProj_of_ae_zero_compl {X : Set R2} (hX : MeasurableSet X)
    {μ : Lp ℂ ∞ (volume : Measure R2)} (hμ : (μ : R2 → ℂ) =ᵐ[volume.restrict Xᶜ] 0) :
    mulR2CLM μ = mulR2CLM μ * spatialProj X hX := by
  ext1 f
  apply Lp.ext
  have hzero : ∀ᵐ x : R2 ∂volume, x ∉ X → μ x = 0 := (ae_restrict_iff' hX.compl).mp hμ
  filter_upwards [mulR2CLM_coeFn μ f, mulR2CLM_coeFn μ (spatialProj X hX f),
    spatialProj_coeFn X hX f, hzero] with x h1 h2 h3 h4
  change (mulR2CLM μ f : R2 → ℂ) x = (mulR2CLM μ (spatialProj X hX f) : R2 → ℂ) x
  rw [h1, h2, h3]
  by_cases hx : x ∈ X
  · simp [Set.indicator, hx]
  · simp [Set.indicator, hx, h4 hx]

/-- **Breaking the Global `‖μ‖_∞ < 1` Ellipticity Barrier (Supercritical Beltrami Closed-Form
Inversion):** For ANY porosity `ν > 0` and ANY arbitrarily large supercritical Beltrami contrast
`μ ∈ L^∞(ℝ²)` (**no `‖μ‖_∞ < 1` bound!**) supported on `X`, there exists an explicit scale
`hStar > 0` such that at every scale `h ∈ (0, hStar)`, for every `ν`-ball-porous `X ⊆ [-1, 1]²`
and `ν`-line-porous `Y ⊆ [-h⁻¹, h⁻¹]²`, the frequency-masked Beltrami operator
`T = M_μ B P_Y : L2R 2 →L[ℂ] L2R 2` contracts with `‖T‖ ≤ 1 / 2 < 1`, yielding a unique exact
closed-form Neumann solution `u = ∑' n, T^n g` with `‖u‖₂ ≤ 2 ‖g‖₂` and exponential truncation
error `‖u - ∑_{n < N} T^n g‖₂ ≤ 2 * (1 / 2)^N * ‖g‖₂`. -/
theorem supercritical_beltrami_masked_closedForm (ν : ℝ) (hν : 0 < ν) (M : ℝ) (hM : 0 ≤ M) :
    ∃ (β C hStar : ℝ), 0 < β ∧ 0 < C ∧ 0 < hStar ∧ hStar ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R2) (_hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 hStar →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ∀ (μ : Lp ℂ ∞ (volume : Measure R2)),
          ‖μ‖ ≤ M → (μ : R2 → ℂ) =ᵐ[volume.restrict Xᶜ] 0 →
          let T := mulR2CLM μ * beurlingR2CLM * spectralProj Y hY
          ‖T‖ ≤ 1 / 2 ∧
          ∀ g : L2R 2,
            let u := neumannInverse T g
            u = ∑' n : ℕ, (T ^ n) g ∧
            u - T u = g ∧
            (∀ u' : L2R 2, u' - T u' = g → u' = u) ∧
            ‖u‖ ≤ 2 * ‖g‖ ∧
            (∀ N : ℕ, ‖u - ∑ n ∈ Finset.range N, (T ^ n) g‖ ≤ 2 * (1 / 2 : ℝ) ^ N * ‖g‖) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀, hh₀_le, hfup⟩ := beurlingAhlfors_fractal_uncertainty_principle ν hν
  let h₁ : ℝ := ((2 * C * (M + 1))⁻¹) ^ β⁻¹
  have hden : 0 < 2 * C * (M + 1) := by positivity
  have hh₁_pos : 0 < h₁ := Real.rpow_pos_of_pos (inv_pos.mpr hden) _
  let hStar : ℝ := min h₀ h₁
  have hhStar_pos : 0 < hStar := lt_min hh₀ hh₁_pos
  have hhStar_le : hStar ≤ 1 / 100 := (min_le_left h₀ h₁).trans hh₀_le
  refine ⟨β, C, hStar, hβ, hC, hhStar_pos, hhStar_le,
    fun h X Y hX hY hh hXcube hXpor hYcube hYpor μ hμM hμsupp => ?_⟩
  dsimp only
  have hh0 : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, hh.2.trans_le (min_le_left h₀ h₁)⟩
  obtain ⟨⟨-, hBbd, -⟩, -, -⟩ := hfup h X Y hX hY hh0 hXcube hXpor hYcube hYpor
  let T : L2R 2 →L[ℂ] L2R 2 := mulR2CLM μ * beurlingR2CLM * spectralProj Y hY
  have hT_split : T = mulR2CLM μ * (spatialProj X hX * beurlingR2CLM * spectralProj Y hY) := by
    dsimp only [T]
    conv_lhs => rw [mulR2CLM_comp_spatialProj_of_ae_zero_compl hX hμsupp]
    simp only [mul_assoc]
  have hpow : h ^ β ≤ (2 * C * (M + 1))⁻¹ := by
    have hh_le : h ≤ h₁ := hh.2.le.trans (min_le_right h₀ h₁)
    calc h ^ β ≤ h₁ ^ β := Real.rpow_le_rpow hh.1.le hh_le hβ.le
      _ = (2 * C * (M + 1))⁻¹ := by
          dsimp only [h₁]
          rw [← Real.rpow_mul (inv_nonneg.mpr hden.le), inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  have hT_le : ‖T‖ ≤ 1 / 2 := by
    calc ‖T‖
        = ‖mulR2CLM μ * (spatialProj X hX * beurlingR2CLM * spectralProj Y hY)‖ := by rw [hT_split]
      _ ≤ ‖mulR2CLM μ‖ * ‖spatialProj X hX * beurlingR2CLM * spectralProj Y hY‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (C * h ^ β) :=
          mul_le_mul ((norm_mulR2CLM_le μ).trans hμM) hBbd (norm_nonneg _) hM
      _ ≤ (M + 1) * (C * (2 * C * (M + 1))⁻¹) := by
          have hh_pos : 0 < h := hh.1
          have h1 : C * h ^ β ≤ C * (2 * C * (M + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left hpow hC.le
          exact mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      _ = 1 / 2 := by field_simp [hC.ne', (show (M + 1 : ℝ) ≠ 0 by linarith)]
  have hT_lt1 : ‖T‖ < 1 := by linarith
  refine ⟨hT_le, fun g => ?_⟩
  refine ⟨neumannInverse_apply_eq hT_lt1 g, neumannInverse_solves hT_lt1 g,
    fun u' hu' => eq_neumannInverse_of_fixedPoint hT_lt1 hu', ?_, fun N => ?_⟩
  · calc ‖neumannInverse T g‖
        ≤ ‖neumannInverse T‖ * ‖g‖ := (neumannInverse T).le_opNorm g
      _ ≤ (1 - ‖T‖)⁻¹ * ‖g‖ :=
          mul_le_mul_of_nonneg_right (norm_neumannInverse_le hT_lt1) (norm_nonneg g)
      _ ≤ 2 * ‖g‖ := by
          have hinv : (1 - ‖T‖)⁻¹ ≤ 2 := by
            rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
          exact mul_le_mul_of_nonneg_right hinv (norm_nonneg g)
  · have htrunc := norm_neumannInverse_sub_partial_le hT_lt1 N
    have hsum_eq : (∑ n ∈ Finset.range N, T ^ n) g = ∑ n ∈ Finset.range N, (T ^ n) g := by
      simp
    have hdiff : neumannInverse T g - ∑ n ∈ Finset.range N, (T ^ n) g =
        (neumannInverse T - ∑ n ∈ Finset.range N, T ^ n) g := by
      rw [sub_apply, hsum_eq]
    rw [hdiff]
    calc ‖(neumannInverse T - ∑ n ∈ Finset.range N, T ^ n) g‖
        ≤ ‖neumannInverse T - ∑ n ∈ Finset.range N, T ^ n‖ * ‖g‖ :=
          ContinuousLinearMap.le_opNorm _ g
      _ ≤ (‖T‖ ^ N / (1 - ‖T‖)) * ‖g‖ :=
          mul_le_mul_of_nonneg_right htrunc (norm_nonneg g)
      _ ≤ 2 * (1 / 2 : ℝ) ^ N * ‖g‖ := by
          have hpowN : ‖T‖ ^ N ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_left₀ (norm_nonneg T) hT_le N
          have hdiv : ‖T‖ ^ N / (1 - ‖T‖) ≤ 2 * (1 / 2 : ℝ) ^ N := by
            rw [div_le_iff₀ (by linarith)]
            have hhalf : (1 / 2 : ℝ) ≤ 1 - ‖T‖ := by linarith
            calc ‖T‖ ^ N ≤ (1 / 2 : ℝ) ^ N := hpowN
              _ = 2 * (1 / 2 : ℝ) ^ N * (1 / 2) := by ring
              _ ≤ 2 * (1 / 2 : ℝ) ^ N * (1 - ‖T‖) :=
                  mul_le_mul_of_nonneg_left hhalf (by positivity)
          exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg g)

/-- **Breaking the Global `‖μ‖_∞ < 1` Ellipticity Barrier (Supercritical Conjugate-Linear
Astala–Päivärinta Closed-Form Inversion):** Same supercritical `‖μ‖_∞ ≤ M` (arbitrary `M ≥ 0`)
contraction and closed-form Neumann solution for the `ℝ`-linear Astala–Päivärinta operator
`T_AP = M_μ ∘ conj ∘ B ∘ P_Y` on `L2R 2`. -/
theorem supercritical_astalaPaivarinta_masked_closedForm (ν : ℝ) (hν : 0 < ν) (M : ℝ) (hM : 0 ≤ M) :
    ∃ (β C hStar : ℝ), 0 < β ∧ 0 < C ∧ 0 < hStar ∧ hStar ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R2) (_hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 hStar →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ∀ (μ : Lp ℂ ∞ (volume : Measure R2)),
          ‖μ‖ ≤ M → (μ : R2 → ℂ) =ᵐ[volume.restrict Xᶜ] 0 →
          let T : L2R 2 →L[ℝ] L2R 2 :=
            ((mulR2CLM μ).restrictScalars ℝ).comp
              (conjR2CLM.comp
                ((beurlingR2CLM.restrictScalars ℝ).comp
                  ((spectralProj Y hY).restrictScalars ℝ)))
          ‖T‖ ≤ 1 / 2 ∧
          ∀ g : L2R 2,
            let u := neumannInverse T g
            u = ∑' n : ℕ, (T ^ n) g ∧
            u - T u = g ∧
            (∀ u' : L2R 2, u' - T u' = g → u' = u) ∧
            ‖u‖ ≤ 2 * ‖g‖ := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀, hh₀_le, hfup⟩ := beurlingAhlfors_fractal_uncertainty_principle ν hν
  let h₁ : ℝ := ((2 * C * (M + 1))⁻¹) ^ β⁻¹
  have hden : 0 < 2 * C * (M + 1) := by positivity
  have hh₁_pos : 0 < h₁ := Real.rpow_pos_of_pos (inv_pos.mpr hden) _
  let hStar : ℝ := min h₀ h₁
  have hhStar_pos : 0 < hStar := lt_min hh₀ hh₁_pos
  have hhStar_le : hStar ≤ 1 / 100 := (min_le_left h₀ h₁).trans hh₀_le
  refine ⟨β, C, hStar, hβ, hC, hhStar_pos, hhStar_le,
    fun h X Y hX hY hh hXcube hXpor hYcube hYpor μ hμM hμsupp => ?_⟩
  dsimp only
  have hh0 : h ∈ Set.Ioo 0 h₀ := ⟨hh.1, hh.2.trans_le (min_le_left h₀ h₁)⟩
  obtain ⟨-, -, hAPbd⟩ := hfup h X Y hX hY hh0 hXcube hXpor hYcube hYpor
  let T : L2R 2 →L[ℝ] L2R 2 :=
    ((mulR2CLM μ).restrictScalars ℝ).comp
      (conjR2CLM.comp
        ((beurlingR2CLM.restrictScalars ℝ).comp
          ((spectralProj Y hY).restrictScalars ℝ)))
  have hT_split : T = ((mulR2CLM μ).restrictScalars ℝ).comp
      (((spatialProj X hX).restrictScalars ℝ).comp
        (conjR2CLM.comp
          ((beurlingR2CLM.restrictScalars ℝ).comp
            ((spectralProj Y hY).restrictScalars ℝ)))) := by
    ext1 f
    have hμsp := congrArg
      (fun L : L2R 2 →L[ℂ] L2R 2 => L (conjR2 (beurlingR2 (spectralProj Y hY f))))
      (mulR2CLM_comp_spatialProj_of_ae_zero_compl hX hμsupp)
    exact hμsp
  have hpow : h ^ β ≤ (2 * C * (M + 1))⁻¹ := by
    have hh_le : h ≤ h₁ := hh.2.le.trans (min_le_right h₀ h₁)
    calc h ^ β ≤ h₁ ^ β := Real.rpow_le_rpow hh.1.le hh_le hβ.le
      _ = (2 * C * (M + 1))⁻¹ := by
          dsimp only [h₁]
          rw [← Real.rpow_mul (inv_nonneg.mpr hden.le), inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  have hnorm_μR : ‖(mulR2CLM μ).restrictScalars ℝ‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM fun f => ?_
    calc ‖mulR2CLM μ f‖ ≤ ‖mulR2CLM μ‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ f
      _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_right ((norm_mulR2CLM_le μ).trans hμM) (norm_nonneg f)
  have hT_le : ‖T‖ ≤ 1 / 2 := by
    calc ‖T‖
        ≤ ‖(mulR2CLM μ).restrictScalars ℝ‖ *
            ‖((spatialProj X hX).restrictScalars ℝ).comp
              (conjR2CLM.comp
                ((beurlingR2CLM.restrictScalars ℝ).comp
                  ((spectralProj Y hY).restrictScalars ℝ)))‖ := by
          rw [hT_split]
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * (C * h ^ β) := mul_le_mul hnorm_μR hAPbd (norm_nonneg _) hM
      _ ≤ (M + 1) * (C * (2 * C * (M + 1))⁻¹) := by
          have hh_pos : 0 < h := hh.1
          have h1 : C * h ^ β ≤ C * (2 * C * (M + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left hpow hC.le
          exact mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      _ = 1 / 2 := by field_simp [hC.ne', (show (M + 1 : ℝ) ≠ 0 by linarith)]
  have hT_lt1 : ‖T‖ < 1 := by linarith
  refine ⟨hT_le, fun g => ?_⟩
  refine ⟨neumannInverse_apply_eq hT_lt1 g, neumannInverse_solves hT_lt1 g,
    fun u' hu' => eq_neumannInverse_of_fixedPoint hT_lt1 hu', ?_⟩
  calc ‖neumannInverse T g‖
      ≤ ‖neumannInverse T‖ * ‖g‖ := (neumannInverse T).le_opNorm g
    _ ≤ (1 - ‖T‖)⁻¹ * ‖g‖ :=
        mul_le_mul_of_nonneg_right (norm_neumannInverse_le hT_lt1) (norm_nonneg g)
    _ ≤ 2 * ‖g‖ := by
        have hinv : (1 - ‖T‖)⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        exact mul_le_mul_of_nonneg_right hinv (norm_nonneg g)

end BeurlingFUPAndSupercritical

/-! ### Section 4: Nonlocal `B`-Conjugated Super-Resolution & Pillar #5 `1.547` Tomography -/

section SuperResolvedBeltramiTomography

/-- **Nonlocal `B`-Conjugated Papoulis–Gerchberg Super-Resolution Operator:** recovers a compactly
supported 2D scatterer `η ∈ SupportedL2 X hX` identically from frequency-masked Beurling–Ahlfors
data `P_{Yᶜ} (B η)`. -/
def beurlingPapoulisGerchbergCLM (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1) :
    L2R 2 →L[ℂ] SupportedL2 X hX :=
  (papoulisGerchbergCLM X Y hX hY hT).comp beurlingR2SymmCLM

theorem norm_beurlingPapoulisGerchbergCLM_le (X Y : Set R2) (hX : MeasurableSet X)
    (hY : MeasurableSet Y) {θ : ℝ} (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ θ)
    (hθ : θ < 1) :
    ‖beurlingPapoulisGerchbergCLM X Y hX hY (hnorm.trans_lt hθ)‖ ≤ (1 - θ)⁻¹ := by
  have hT := hnorm.trans_lt hθ
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_pos.mpr hθ).le) fun f => ?_
  change ‖papoulisGerchbergCLM X Y hX hY hT (beurlingR2.symm f)‖ ≤ _
  calc ‖papoulisGerchbergCLM X Y hX hY hT (beurlingR2.symm f)‖
      ≤ ‖papoulisGerchbergCLM X Y hX hY hT‖ * ‖beurlingR2.symm f‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 - θ)⁻¹ * ‖f‖ := by
        rw [beurlingR2.symm.norm_map]
        exact mul_le_mul_of_nonneg_right (norm_papoulisGerchbergCLM_le X Y hX hY hnorm hθ)
          (norm_nonneg f)

/-- Exact closed-form left-inverse property: `K_{BA-SR} (P_{Yᶜ} (B η)) = η` for EVERY
`η ∈ SupportedL2 X hX`. -/
theorem beurlingPapoulisGerchbergCLM_leftInverse (X Y : Set R2) (hX : MeasurableSet X)
    (hY : MeasurableSet Y) (hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1)
    (η : SupportedL2 X hX) :
    beurlingPapoulisGerchbergCLM X Y hX hY hT (spectralProj Yᶜ hY.compl (beurlingR2 (η : L2R 2))) =
      η := by
  change papoulisGerchbergCLM X Y hX hY hT
    (beurlingR2.symm (spectralProj Yᶜ hY.compl (beurlingR2 (η : L2R 2)))) = η
  have hcomm : beurlingR2.symm (spectralProj Yᶜ hY.compl (beurlingR2 (η : L2R 2))) =
      spectralProj Yᶜ hY.compl (beurlingR2.symm (beurlingR2 (η : L2R 2))) :=
    congrArg (fun L : L2R 2 →L[ℂ] L2R 2 => L (beurlingR2 (η : L2R 2)))
      (beurlingR2_symm_comm_spectralProj Yᶜ hY.compl)
  rw [hcomm, beurlingR2.symm_apply_apply]
  exact papoulisGerchbergCLM_leftInverse X Y hX hY hT η

/-- **Nonlocal Super-Resolution Stability for `B η`:** even though `B η` is NOT compactly supported,
its entire `L²(ℝ²)` norm is stably controlled and identically reconstructed from `P_{Yᶜ} (B η)`. -/
theorem beurlingR2_superResolution_stability (X Y : Set R2) (hX : MeasurableSet X)
    (hY : MeasurableSet Y) {α : ℝ} (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ α)
    (hα1 : α < 1) (η : SupportedL2 X hX) :
    let hT := hnorm.trans_lt hα1
    beurlingR2 ((beurlingPapoulisGerchbergCLM X Y hX hY hT
        (spectralProj Yᶜ hY.compl (beurlingR2 (η : L2R 2))) : SupportedL2 X hX) : L2R 2) =
      beurlingR2 (η : L2R 2) ∧
    (1 - α) * ‖beurlingR2 (η : L2R 2)‖ ≤
      ‖spectralProj Yᶜ hY.compl (beurlingR2 (η : L2R 2))‖ := by
  dsimp only
  have hT := hnorm.trans_lt hα1
  refine ⟨by rw [beurlingPapoulisGerchbergCLM_leftInverse X Y hX hY hT η], ?_⟩
  rw [beurlingR2.norm_map]
  have hcomm : beurlingR2.symm (spectralProj Yᶜ hY.compl (beurlingR2 (η : L2R 2))) =
      spectralProj Yᶜ hY.compl (η : L2R 2) := by
    have h := congrArg (fun L : L2R 2 →L[ℂ] L2R 2 => L (beurlingR2 (η : L2R 2)))
      (beurlingR2_symm_comm_spectralProj Yᶜ hY.compl)
    simpa [beurlingR2.symm_apply_apply] using h
  have hnorm_eq : ‖spectralProj Yᶜ hY.compl (beurlingR2 (η : L2R 2))‖ =
      ‖spectralProj Yᶜ hY.compl (η : L2R 2)‖ := by
    rw [← beurlingR2.symm.norm_map, hcomm]
  rw [hnorm_eq]
  exact fup_superResolution_stability X Y hX hY hnorm hα1 η

/-- **Closed-Form Super-Resolved Nonlinear Inverse Born Series for Beurling–Ahlfors-Linearized
2D Scattering Systems:** any nonlinear `LippmannSchwingerSystem` whose first-Born map is
`η ↦ P_{Yᶜ} (B η)` satisfies `HasClosedFormSuperResolution S α`. -/
theorem beurling_nonlinear_tomography_closedForm_superResolution
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    {α : ℝ} (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ α) (hα1 : α < 1)
    (S : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U (L2R 2))
    (hfirstBorn : ∀ η : SupportedL2 X hX,
      S.firstBorn η = spectralProj Yᶜ hY.compl (beurlingR2 (η : L2R 2))) :
    HasClosedFormSuperResolution S α := by
  have hT := hnorm.trans_lt hα1
  let K_SR := beurlingPapoulisGerchbergCLM X Y hX hY hT
  have hK_norm : ‖K_SR‖ ≤ (1 - α)⁻¹ := norm_beurlingPapoulisGerchbergCLM_le X Y hX hY hnorm hα1
  have hleft : ∀ η : SupportedL2 X hX, K_SR (S.firstBorn η) = η := fun η => by
    rw [hfirstBorn η]
    exact beurlingPapoulisGerchbergCLM_leftInverse X Y hX hY hT η
  refine ⟨K_SR, hK_norm, hleft, ?_, ?_, ?_⟩
  · intro η hη
    have hM_nn : 0 ≤ ‖S.M‖ := norm_nonneg S.M
    have hu_nn : 0 ≤ ‖S.u₀‖ := norm_nonneg S.u₀
    have hK_nn : 0 ≤ ‖K_SR‖ := norm_nonneg K_SR
    have hr_le : ‖K_SR‖ * ‖S.M‖ * ‖S.u₀‖ ≤ (1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖ := by
      have hMU : 0 ≤ ‖S.M‖ * ‖S.u₀‖ := mul_nonneg hM_nn hu_nn
      calc ‖K_SR‖ * ‖S.M‖ * ‖S.u₀‖ = ‖K_SR‖ * (‖S.M‖ * ‖S.u₀‖) := by ring
        _ ≤ (1 - α)⁻¹ * (‖S.M‖ * ‖S.u₀‖) := mul_le_mul_of_nonneg_right hK_norm hMU
        _ = (1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖ := by ring
    have hrad_le : sharpDataRadius ((1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖) ≤
        sharpDataRadius (‖K_SR‖ * ‖S.M‖ * ‖S.u₀‖) :=
      sharpDataRadius_anti (mul_nonneg (mul_nonneg hK_nn hM_nn) hu_nn) hr_le
    have hη' : ‖S.G‖ * ‖η‖ < sharpDataRadius (‖K_SR‖ * ‖S.M‖ * ‖S.u₀‖) / 2 :=
      hη.trans_le (div_le_div_of_nonneg_right hrad_le zero_le_two)
    exact S.inverseBornSeries_recovers_of_contrast_bound K_SR hleft hη'
  · intro ϕ ρ hρ0 hρ1 hϕ N
    exact S.norm_invBornSum_sub_partial_le K_SR hρ0 hρ1 hϕ N
  · intro ϕ₁ ϕ₂ h₁ h₂
    obtain ⟨hL_lt, hstab⟩ := S.norm_invBornSum_sub_le K_SR h₁ h₂
    refine ⟨hL_lt, ?_⟩
    have h1mL_nn : 0 ≤ (1 - (‖K_SR‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ *
        max ‖S.invBornSum K_SR ϕ₁‖ ‖S.invBornSum K_SR ϕ₂‖ *
        (2 - ‖S.G‖ * max ‖S.invBornSum K_SR ϕ₁‖ ‖S.invBornSum K_SR ϕ₂‖) /
        (1 - ‖S.G‖ * max ‖S.invBornSum K_SR ϕ₁‖ ‖S.invBornSum K_SR ϕ₂‖) ^ 2))⁻¹ :=
      inv_nonneg.mpr (sub_pos.mpr hL_lt).le
    have hK_app : ‖K_SR (ϕ₁ - ϕ₂)‖ ≤ (1 - α)⁻¹ * ‖ϕ₁ - ϕ₂‖ :=
      (K_SR.le_opNorm (ϕ₁ - ϕ₂)).trans (mul_le_mul_of_nonneg_right hK_norm (norm_nonneg (ϕ₁ - ϕ₂)))
    calc ‖S.invBornSum K_SR ϕ₁ - S.invBornSum K_SR ϕ₂‖
        ≤ _ * ‖K_SR (ϕ₁ - ϕ₂)‖ := hstab
      _ ≤ _ * ((1 - α)⁻¹ * ‖ϕ₁ - ϕ₂‖) := mul_le_mul_of_nonneg_left hK_app h1mL_nn
      _ = _ := by ring

/-- **Fixed-Point Support Preservation for Beltrami:** if `μ ∈ L^∞(ℂ)` and `g ∈ L^p(ℂ)` both vanish
a.e. outside a measurable set `S ⊆ ℂ`, then the unique closed-form Beltrami solution
`h = neumannInverse (beltramiOp p hp μ) g` also vanishes a.e. outside `S`. -/
theorem beltrami_closedForm_ae_zero_compl {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {S : Set ℂ} {μ : LpC ∞} (hμ_lt : ‖beltramiOp p hp μ‖ < 1)
    (hμS : (μ : ℂ → ℂ) =ᵐ[volume.restrict Sᶜ] 0)
    {g : LpC (ENNReal.ofReal p)} (hgS : (g : ℂ → ℂ) =ᵐ[volume.restrict Sᶜ] 0) :
    (neumannInverse (beltramiOp p hp μ) g : ℂ → ℂ) =ᵐ[volume.restrict Sᶜ] 0 := by
  set T := beltramiOp p hp μ
  set h := neumannInverse T g
  have hsol : h = T h + g := eq_add_of_sub_eq' (neumannInverse_solves hμ_lt g)
  have h1 := ae_restrict_of_ae (s := Sᶜ) (Lp.coeFn_add (T h) g)
  have h2 := ae_restrict_of_ae (s := Sᶜ) (beltramiOp_coeFn hp μ h)
  have hheq : (h : ℂ → ℂ) =ᵐ[volume.restrict Sᶜ] ((T h + g : LpC (ENNReal.ofReal p)) : ℂ → ℂ) := by
    conv_lhs => rw [hsol]
  filter_upwards [hheq, h1, h2, hμS, hgS] with z hz0 hz1 hz2 hμz hgz
  simp only [Pi.zero_apply] at hμz hgz ⊢
  rw [hz0, hz1, Pi.add_apply, hz2, hμz, hgz, zero_mul, add_zero]

/-- **Fixed-Point Support Preservation for Astala–Päivärinta:** if `μ ∈ L^∞(ℂ)` and `g ∈ L^p(ℂ)`
vanish a.e. outside `S`, then `neumannInverse (astalaPaivarintaOp p hp μ) g` vanishes a.e. outside
`S`. -/
theorem astalaPaivarinta_closedForm_ae_zero_compl {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {S : Set ℂ} {μ : LpC ∞}
    (hμ_lt : ‖astalaPaivarintaOp p hp μ‖ < 1)
    (hμS : (μ : ℂ → ℂ) =ᵐ[volume.restrict Sᶜ] 0)
    {g : LpC (ENNReal.ofReal p)} (hgS : (g : ℂ → ℂ) =ᵐ[volume.restrict Sᶜ] 0) :
    (neumannInverse (astalaPaivarintaOp p hp μ) g : ℂ → ℂ) =ᵐ[volume.restrict Sᶜ] 0 := by
  set T := astalaPaivarintaOp p hp μ
  set h := neumannInverse T g
  have hsol : h = T h + g := eq_add_of_sub_eq' (neumannInverse_solves hμ_lt g)
  have h1 := ae_restrict_of_ae (s := Sᶜ) (Lp.coeFn_add (T h) g)
  have h2 := ae_restrict_of_ae (s := Sᶜ) (astalaPaivarintaOp_coeFn hp μ h)
  have hheq : (h : ℂ → ℂ) =ᵐ[volume.restrict Sᶜ] ((T h + g : LpC (ENNReal.ofReal p)) : ℂ → ℂ) := by
    conv_lhs => rw [hsol]
  filter_upwards [hheq, h1, h2, hμS, hgS] with z hz0 hz1 hz2 hμz hgz
  simp only [Pi.zero_apply] at hμz hgz ⊢
  rw [hz0, hz1, Pi.add_apply, hz2, hμz, hgz, zero_mul, add_zero]

/-- **Finite-Volume `L^p(X) ↪ SupportedL2 X hX` Embedding (`p ≥ 2`):** any `f ∈ L^p(ℂ)` supported on
`cEquivR2.symm '' X` (with `volume X < ⊤`) embeds into `SupportedL2 X hX` with exact Hölder norm
bound `‖embed f‖₂ ≤ (volume X).toReal ^ (1 / 2 - 1 / p) * ‖f‖_p`. -/
theorem porous_lp_to_supportedL2 {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {X : Set R2} (hX : MeasurableSet X) (hXfin : volume X ≠ ⊤)
    (f : LpC (ENNReal.ofReal p))
    (hfS : (f : ℂ → ℂ) =ᵐ[volume.restrict (cEquivR2.symm '' X)ᶜ] 0) :
    ∃ η : SupportedL2 X hX,
      (((η : L2R 2) : R2 → ℂ) =ᵐ[volume] fun x => f (cEquivR2.symm x)) ∧
      ‖η‖ ≤ (volume X).toReal ^ (1 / 2 - 1 / p) * ‖f‖ := by
  have hp_pos : 0 < p := by linarith
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp
  let g : R2 → ℂ := fun x => f (cEquivR2.symm x)
  have hg_meas : AEStronglyMeasurable g volume :=
    (Lp.aestronglyMeasurable f).comp_measurePreserving measurePreserving_cEquivR2_symm
  have hX_img : cEquivR2.symm ⁻¹' (cEquivR2.symm '' X)ᶜ = Xᶜ := by
    ext x; simp [cEquivR2.symm.injective.mem_set_image]
  have hg_zero : g =ᵐ[volume.restrict Xᶜ] 0 := by
    have hmp := measurePreserving_cEquivR2_symm.restrict_preimage_emb
      cEquivR2.symm.toHomeomorph.measurableEmbedding (cEquivR2.symm '' X)ᶜ
    have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp hfS
    rwa [hX_img] at hcomp
  have hg_ind : g =ᵐ[volume] X.indicator g := by
    have h1 : ∀ᵐ x : R2 ∂volume, x ∉ X → g x = 0 := (ae_restrict_iff' hX.compl).mp hg_zero
    filter_upwards [h1] with x hx
    by_cases hxX : x ∈ X
    · simp [Set.indicator, hxX]
    · simp [Set.indicator, hxX, hx hxX]
  have heLp2_eq : eLpNorm g 2 volume = eLpNorm g 2 (volume.restrict X) := by
    rw [eLpNorm_congr_ae hg_ind, eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet]
  have heLp_p : eLpNorm g (ENNReal.ofReal p) (volume.restrict X) ≤
      eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) volume := by
    calc eLpNorm g (ENNReal.ofReal p) (volume.restrict X)
        ≤ eLpNorm g (ENNReal.ofReal p) volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) volume :=
          eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f) measurePreserving_cEquivR2_symm
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := (volume : Measure R2).restrict X) h2le (hg_meas.restrict (s := X))
  have huniv : (volume.restrict X) Set.univ = volume X := Measure.restrict_apply_univ _
  rw [huniv, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hp_pos.le] at hholder
  have hexp_nonneg : 0 ≤ 1 / 2 - 1 / p := by
    have h1 : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
    linarith
  have heLp2_le : eLpNorm g 2 volume ≤
      eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) volume * (volume X) ^ (1 / 2 - 1 / p) := by
    rw [heLp2_eq]
    exact hholder.trans (mul_le_mul_of_nonneg_right heLp_p bot_le)
  have hfin_rhs : eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) volume *
      (volume X) ^ (1 / 2 - 1 / p) < ⊤ :=
    ENNReal.mul_lt_top (Lp.memLp f).eLpNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg hexp_nonneg hXfin)
  have hg_mem2 : MemLp g 2 volume := by
    rw [memLp_iff]
    exact lt_of_le_of_lt heLp2_le hfin_rhs
  let u : L2R 2 := hg_mem2.toLp g
  have hu_supp : u ∈ SupportedL2 X hX := by
    rw [mem_supportedL2_iff]
    apply Lp.ext
    filter_upwards [spatialProj_coeFn X hX u, hg_mem2.coeFn_toLp, hg_ind] with x h1 h2 h3
    rw [h1, h2]
    by_cases hx : x ∈ X
    · simp only [Set.indicator, hx, ↓reduceIte]
      exact h2
    · simp only [Set.indicator, hx, ↓reduceIte]
      have : g x = 0 := by simpa [Set.indicator, hx] using h3
      exact this.symm
  refine ⟨⟨u, hu_supp⟩, hg_mem2.coeFn_toLp, ?_⟩
  change ‖u‖ ≤ (volume X).toReal ^ (1 / 2 - 1 / p) * ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  calc (eLpNorm g 2 volume).toReal
      ≤ (eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) volume * (volume X) ^ (1 / 2 - 1 / p)).toReal :=
        ENNReal.toReal_mono hfin_rhs.ne heLp2_le
    _ = (eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) volume).toReal *
          ((volume X) ^ (1 / 2 - 1 / p)).toReal := ENNReal.toReal_mul
    _ = (volume X).toReal ^ (1 / 2 - 1 / p) *
          (eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) volume).toReal := by
        rw [ENNReal.toReal_rpow, mul_comm]

private theorem sharpBeurlingConst_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    sharpBeurlingConst p = (1547 / 1000 : ℝ) * (p - 1) := by
  unfold sharpBeurlingConst pstar
  have hp1 : 0 < p - 1 := by linarith
  have hle : p / (p - 1) ≤ p := by
    rw [div_le_iff₀ hp1]
    nlinarith
  rw [max_eq_left hle]

/-- **Pillar #5 × Pillar #6B Closed-Form Beltrami & Astala–Päivärinta Super-Resolution Witness:**
bundles the contraction proof `‖P_X P_Y‖ < 1`, the `SupportedL2 X hX` embeddings `η_B` and `η_AP`
of the closed-form Pillar #5 `1.547` `L^p` Beltrami and Astala–Päivärinta solutions, their sharp
porous-volume `L²` norm bounds, and their exact closed-form Papoulis–Gerchberg and `B`-conjugated
super-resolution identities. -/
structure BeltramiFUPSuperResolutionWitness {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (θ volBound : ℝ) (μ : LpC ∞) (g : LpC (ENNReal.ofReal p)) where
  hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1
  η_B : SupportedL2 X hX
  η_AP : SupportedL2 X hX
  norm_pg_le : ‖papoulisGerchbergCLM X Y hX hY hT‖ ≤ (1 - θ)⁻¹
  norm_ba_le : ‖beurlingPapoulisGerchbergCLM X Y hX hY hT‖ ≤ (1 - θ)⁻¹
  η_B_ae_eq :
    (((η_B : L2R 2) : R2 → ℂ) =ᵐ[volume]
      fun x => (neumannInverse (beltramiOp p (lt_of_lt_of_le one_lt_two hp) μ) g)
        (cEquivR2.symm x))
  norm_η_B_le :
    ‖η_B‖ ≤ volBound ^ (1 / 2 - 1 / p) *
      (1 - ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)))⁻¹ * ‖g‖
  η_B_pg_rec :
    papoulisGerchbergCLM X Y hX hY hT (spectralProj Yᶜ hY.compl (η_B : L2R 2)) = η_B
  η_B_ba_rec :
    beurlingPapoulisGerchbergCLM X Y hX hY hT
      (spectralProj Yᶜ hY.compl (beurlingR2 (η_B : L2R 2))) = η_B
  beurling_η_B_rec :
    beurlingR2 ((beurlingPapoulisGerchbergCLM X Y hX hY hT
      (spectralProj Yᶜ hY.compl (beurlingR2 (η_B : L2R 2))) : SupportedL2 X hX) : L2R 2) =
      beurlingR2 (η_B : L2R 2)
  η_AP_ae_eq :
    (((η_AP : L2R 2) : R2 → ℂ) =ᵐ[volume]
      fun x => (neumannInverse (astalaPaivarintaOp p (lt_of_lt_of_le one_lt_two hp) μ) g)
        (cEquivR2.symm x))
  norm_η_AP_le :
    ‖η_AP‖ ≤ volBound ^ (1 / 2 - 1 / p) *
      (1 - ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)))⁻¹ * ‖g‖
  η_AP_pg_rec :
    papoulisGerchbergCLM X Y hX hY hT (spectralProj Yᶜ hY.compl (η_AP : L2R 2)) = η_AP
  η_AP_ba_rec :
    beurlingPapoulisGerchbergCLM X Y hX hY hT
      (spectralProj Yᶜ hY.compl (beurlingR2 (η_AP : L2R 2))) = η_AP

private theorem pillar5_sharp_beltrami_fup_superResolution_at {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {X Y : Set R2} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    {θ volBound : ℝ} (hbd : ‖spatialProj X hX * spectralProj Y hY‖ ≤ θ) (hθ : θ < 1)
    (hvolX : volume X ≤ ENNReal.ofReal volBound) (hvol_nn : 0 ≤ volBound)
    {μ : LpC ∞} {g : LpC (ENNReal.ofReal p)}
    (hμsharp : ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)) < 1)
    (hμsupp : (μ : ℂ → ℂ) =ᵐ[volume.restrict (cEquivR2.symm '' X)ᶜ] 0)
    (hgsupp : (g : ℂ → ℂ) =ᵐ[volume.restrict (cEquivR2.symm '' X)ᶜ] 0) :
    Nonempty (BeltramiFUPSuperResolutionWitness hp X Y hX hY θ volBound μ g) := by
  have hp1 : 1 < p := lt_of_lt_of_le one_lt_two hp
  have hsharp_eq : sharpBeurlingConst p = (1547 / 1000 : ℝ) * (p - 1) :=
    sharpBeurlingConst_of_two_le hp
  have hμsharp' : ‖μ‖ * sharpBeurlingConst p < 1 := by rwa [hsharp_eq]
  have hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1 := hbd.trans_lt hθ
  have hXfin : volume X ≠ ⊤ := (lt_of_le_of_lt hvolX ENNReal.ofReal_lt_top).ne
  have hTB_lt : ‖beltramiOp p hp1 μ‖ < 1 := (norm_beltramiOp_le_sharp hp1 μ).trans_lt hμsharp'
  have hTAP_lt : ‖astalaPaivarintaOp p hp1 μ‖ < 1 :=
    (norm_astalaPaivarintaOp_le_sharp hp1 μ).trans_lt hμsharp'
  have hhB_supp := beltrami_closedForm_ae_zero_compl hp1 hTB_lt hμsupp hgsupp
  have hhAP_supp := astalaPaivarinta_closedForm_ae_zero_compl hp1 hTAP_lt hμsupp hgsupp
  obtain ⟨η_B, hηB_ae, hηB_norm⟩ := porous_lp_to_supportedL2 hp hX hXfin _ hhB_supp
  obtain ⟨η_AP, hηAP_ae, hηAP_norm⟩ := porous_lp_to_supportedL2 hp hX hXfin _ hhAP_supp
  have hvol_toReal : (volume X).toReal ≤ volBound := by
    calc (volume X).toReal ≤ (ENNReal.ofReal volBound).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hvolX
      _ = volBound := ENNReal.toReal_ofReal hvol_nn
  have hexp_nonneg : 0 ≤ 1 / 2 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
    linarith
  have hvol_rpow : (volume X).toReal ^ (1 / 2 - 1 / p) ≤ volBound ^ (1 / 2 - 1 / p) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg hvol_toReal hexp_nonneg
  have hvol_rpow_nn : 0 ≤ volBound ^ (1 / 2 - 1 / p) := Real.rpow_nonneg hvol_nn _
  have hhB_bd : ‖neumannInverse (beltramiOp p hp1 μ) g‖ ≤
      (1 - ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)))⁻¹ * ‖g‖ := by
    have h := (beltrami_closedForm_sharp hp1 hμsharp' g).2.2.2.1
    rwa [hsharp_eq] at h
  have hhAP_bd : ‖neumannInverse (astalaPaivarintaOp p hp1 μ) g‖ ≤
      (1 - ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)))⁻¹ * ‖g‖ := by
    have h := (astalaPaivarinta_closedForm_sharp hp1 hμsharp' g).2.2.2.2
    rwa [hsharp_eq] at h
  have hηB_final : ‖η_B‖ ≤ volBound ^ (1 / 2 - 1 / p) *
      (1 - ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)))⁻¹ * ‖g‖ := by
    calc ‖η_B‖ ≤ (volume X).toReal ^ (1 / 2 - 1 / p) * ‖neumannInverse (beltramiOp p hp1 μ) g‖ :=
          hηB_norm
      _ ≤ volBound ^ (1 / 2 - 1 / p) *
            ((1 - ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)))⁻¹ * ‖g‖) :=
          mul_le_mul hvol_rpow hhB_bd (norm_nonneg _) hvol_rpow_nn
      _ = volBound ^ (1 / 2 - 1 / p) *
            (1 - ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)))⁻¹ * ‖g‖ := by ring
  have hηAP_final : ‖η_AP‖ ≤ volBound ^ (1 / 2 - 1 / p) *
      (1 - ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)))⁻¹ * ‖g‖ := by
    calc ‖η_AP‖ ≤ (volume X).toReal ^ (1 / 2 - 1 / p) *
            ‖neumannInverse (astalaPaivarintaOp p hp1 μ) g‖ := hηAP_norm
      _ ≤ volBound ^ (1 / 2 - 1 / p) *
            ((1 - ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)))⁻¹ * ‖g‖) :=
          mul_le_mul hvol_rpow hhAP_bd (norm_nonneg _) hvol_rpow_nn
      _ = volBound ^ (1 / 2 - 1 / p) *
            (1 - ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)))⁻¹ * ‖g‖ := by ring
  exact ⟨{
    hT := hT
    η_B := η_B
    η_AP := η_AP
    norm_pg_le := norm_papoulisGerchbergCLM_le X Y hX hY hbd hθ
    norm_ba_le := norm_beurlingPapoulisGerchbergCLM_le X Y hX hY hbd hθ
    η_B_ae_eq := hηB_ae
    norm_η_B_le := hηB_final
    η_B_pg_rec := papoulisGerchbergCLM_leftInverse X Y hX hY hT η_B
    η_B_ba_rec := beurlingPapoulisGerchbergCLM_leftInverse X Y hX hY hT η_B
    beurling_η_B_rec := by rw [beurlingPapoulisGerchbergCLM_leftInverse X Y hX hY hT η_B]
    η_AP_ae_eq := hηAP_ae
    norm_η_AP_le := hηAP_final
    η_AP_pg_rec := papoulisGerchbergCLM_leftInverse X Y hX hY hT η_AP
    η_AP_ba_rec := beurlingPapoulisGerchbergCLM_leftInverse X Y hX hY hT η_AP }⟩

/-- **Pillar #5 Sharp `1.547` Beltrami & Astala–Päivärinta Closed-Form FUP Super-Resolution:**
For any porosity `ν > 0` and any integrability exponent `p ≥ 2`, there exist universal FUP and
porous-volume constants `(β, C, h₀, γ, C_vol)` such that for EVERY scale `h ∈ (0, h₀)`, EVERY
`ν`-ball-porous `X ⊆ [-1, 1]²`, EVERY `ν`-line-porous `Y ⊆ [-h⁻¹, h⁻¹]²`, EVERY Beltrami
coefficient `μ ∈ L^∞(ℂ)` supported on `cEquivR2.symm '' X` inside Pillar #5's sharp window
`‖μ‖ * 1.547 * (p - 1) < 1`, and EVERY source `g ∈ L^p(ℂ)` supported on `cEquivR2.symm '' X`,
a `BeltramiFUPSuperResolutionWitness` exists with FUP contraction `C * h ^ β` and porous-volume
bound `C_vol * h ^ γ`. -/
theorem pillar5_sharp_beltrami_fup_superResolution (ν : ℝ) (hν : 0 < ν)
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ (β C h₀ γ C_vol : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧ 0 < γ ∧ 0 < C_vol ∧
      ∀ (h : ℝ) (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ∀ (μ : LpC ∞) (g : LpC (ENNReal.ofReal p)),
          ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)) < 1 →
          (μ : ℂ → ℂ) =ᵐ[volume.restrict (cEquivR2.symm '' X)ᶜ] 0 →
          (g : ℂ → ℂ) =ᵐ[volume.restrict (cEquivR2.symm '' X)ᶜ] 0 →
          Nonempty (BeltramiFUPSuperResolutionWitness hp X Y hX hY
            (C * h ^ β) (C_vol * h ^ γ) μ g) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀, hh₀_le, hfup⟩ := fup_spatial_spectral_contraction (d := 2) ν hν
  obtain ⟨γ, C_vol, hγ, hC_vol, hvol⟩ := volume_porousOnBalls_le_power (d := 2) (by norm_num) hν
  refine ⟨β, C, h₀, γ, C_vol, hβ, hC, hh₀, hh₀_le, hγ, hC_vol,
    fun h X Y hX hY hh hXcube hXpor hYcube hYpor μ g hμsharp hμsupp hgsupp => ?_⟩
  obtain ⟨hbd, hlt1⟩ := hfup h X Y hX hY hh hXcube hXpor hYcube hYpor
  have hh_quarter : h ∈ Set.Ioo 0 (1 / 4 : ℝ) :=
    ⟨hh.1, hh.2.trans_le (hh₀_le.trans (by norm_num))⟩
  have hvolX : volume X ≤ ENNReal.ofReal (C_vol * h ^ γ) := hvol h X hh_quarter hXcube hXpor
  have hvol_nn : 0 ≤ C_vol * h ^ γ := mul_nonneg hC_vol.le (Real.rpow_nonneg hh.1.le _)
  exact pillar5_sharp_beltrami_fup_superResolution_at hp hX hY hbd hlt1 hvolX hvol_nn
    hμsharp hμsupp hgsupp

private theorem capstone_part1 (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ‖spatialProj X hX * beurlingR2CLM * spectralProj Y hY‖ =
          ‖spatialProj X hX * spectralProj Y hY‖ ∧
        ‖spatialProj X hX * beurlingR2CLM * spectralProj Y hY‖ ≤ C * h ^ β ∧
        C * h ^ β < 1 ∧
        ‖((spatialProj X hX).restrictScalars ℝ).comp
            (conjR2CLM.comp
              ((beurlingR2CLM.restrictScalars ℝ).comp
                ((spectralProj Y hY).restrictScalars ℝ)))‖ ≤ C * h ^ β := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀, hh₀_le, hfup⟩ :=
    beurlingAhlfors_fractal_uncertainty_principle ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀, hh₀_le, fun h X Y hX hY hh hXc hXp hYc hYp => ?_⟩
  obtain ⟨⟨heq, hle, hlt⟩, -, hAP⟩ := hfup h X Y hX hY hh hXc hXp hYc hYp
  exact ⟨heq, hle, hlt, hAP⟩

private theorem capstone_part2 (ν : ℝ) (hν : 0 < ν) (M : ℝ) (hM : 0 ≤ M) :
    ∃ (β C hStar : ℝ), 0 < β ∧ 0 < C ∧ 0 < hStar ∧ hStar ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R2) (_hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 hStar →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ∀ (μ : Lp ℂ ∞ (volume : Measure R2)),
          ‖μ‖ ≤ M → (μ : R2 → ℂ) =ᵐ[volume.restrict Xᶜ] 0 →
          ‖mulR2CLM μ * beurlingR2CLM * spectralProj Y hY‖ ≤ 1 / 2 ∧
          ‖((mulR2CLM μ).restrictScalars ℝ).comp
              (conjR2CLM.comp
                ((beurlingR2CLM.restrictScalars ℝ).comp
                  ((spectralProj Y hY).restrictScalars ℝ)))‖ ≤ 1 / 2 := by
  obtain ⟨β₁, C₁, h₁, hβ₁, hC₁, hh₁, hh₁_le, hsupB⟩ :=
    supercritical_beltrami_masked_closedForm ν hν M hM
  obtain ⟨β₂, C₂, h₂, hβ₂, hC₂, hh₂, hh₂_le, hsupAP⟩ :=
    supercritical_astalaPaivarinta_masked_closedForm ν hν M hM
  refine ⟨β₁, C₁, min h₁ h₂, hβ₁, hC₁, lt_min hh₁ hh₂, (min_le_left h₁ h₂).trans hh₁_le,
    fun h X Y hX hY hh hXc hXp hYc hYp μ hμM hμs => ?_⟩
  have hh1 : h ∈ Set.Ioo 0 h₁ := ⟨hh.1, hh.2.trans_le (min_le_left h₁ h₂)⟩
  have hh2 : h ∈ Set.Ioo 0 h₂ := ⟨hh.1, hh.2.trans_le (min_le_right h₁ h₂)⟩
  exact ⟨(hsupB h X Y hX hY hh1 hXc hXp hYc hYp μ hμM hμs).1,
    (hsupAP h X Y hX hY hh2 hXc hXp hYc hYp μ hμM hμs).1⟩

private theorem capstone_part3 (ν : ℝ) (hν : 0 < ν) {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ (β C h₀ γ C_vol : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧ 0 < γ ∧ 0 < C_vol ∧
      ∀ (h : ℝ) (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ∀ (μ : LpC ∞) (g : LpC (ENNReal.ofReal p)),
          ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)) < 1 →
          (μ : ℂ → ℂ) =ᵐ[volume.restrict (cEquivR2.symm '' X)ᶜ] 0 →
          (g : ℂ → ℂ) =ᵐ[volume.restrict (cEquivR2.symm '' X)ᶜ] 0 →
          ∃ (hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1)
            (η_B η_AP : SupportedL2 X hX),
            beurlingPapoulisGerchbergCLM X Y hX hY hT
              (spectralProj Yᶜ hY.compl (beurlingR2 (η_B : L2R 2))) = η_B ∧
            beurlingPapoulisGerchbergCLM X Y hX hY hT
              (spectralProj Yᶜ hY.compl (beurlingR2 (η_AP : L2R 2))) = η_AP ∧
            ‖η_B‖ ≤ (C_vol * h ^ γ) ^ (1 / 2 - 1 / p) *
              (1 - ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)))⁻¹ * ‖g‖ ∧
            ‖η_AP‖ ≤ (C_vol * h ^ γ) ^ (1 / 2 - 1 / p) *
              (1 - ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)))⁻¹ * ‖g‖ := by
  obtain ⟨β, C, h₀, γ, C_vol, hβ, hC, hh₀, hh₀_le, hγ, hC_vol, hsr⟩ :=
    pillar5_sharp_beltrami_fup_superResolution ν hν hp
  refine ⟨β, C, h₀, γ, C_vol, hβ, hC, hh₀, hh₀_le, hγ, hC_vol,
    fun h X Y hX hY hh hXc hXp hYc hYp μ g hμsharp hμs hgs => ?_⟩
  obtain ⟨w⟩ := hsr h X Y hX hY hh hXc hXp hYc hYp μ g hμsharp hμs hgs
  exact ⟨w.hT, w.η_B, w.η_AP, w.η_B_ba_rec, w.η_AP_ba_rec, w.norm_η_B_le, w.norm_η_AP_le⟩

/-- **Bridge 2 Rung 2 Grand Capstone — Quasiconformal Beurling–Ahlfors FUP, Supercritical
Beltrami Inversion, & Pillar #5 `1.547` Super-Resolved 2D Tomography:**
Simultaneously certifies for every porosity `ν > 0`, every arbitrarily large supercritical contrast
bound `M ≥ 0`, and every integrability exponent `p ≥ 2`:
1. Exact `L²` Beurling–Ahlfors & Astala–Päivärinta Fractal Uncertainty Principle
   (`‖P_X B P_Y‖ = ‖P_X P_Y‖ ≤ C h^β < 1`, `‖P_X conj B P_Y‖_ℝ ≤ C h^β`),
2. Breaking the global `‖μ‖_∞ < 1` barrier for supercritical `‖μ‖_∞ ≤ M` frequency-masked Beltrami
   & Astala–Päivärinta equations via exact closed-form Neumann series, AND
3. Pillar #5 sharp `1.547 (p - 1)` `L^p` closed-form Beltrami & Astala–Päivärinta solutions
   embedded into `SupportedL2 X hX` and recovered identically in closed form (along with `B η`)
   from porous frequency-masked scattering data. -/
theorem bridge2_rung2_quasiconformal_fup_tomography_capstone (ν : ℝ) (hν : 0 < ν)
    (M : ℝ) (hM : 0 ≤ M) {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    -- (1) Exact Beurling–Ahlfors & Astala–Päivärinta 2D FUP
    (∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ‖spatialProj X hX * beurlingR2CLM * spectralProj Y hY‖ =
          ‖spatialProj X hX * spectralProj Y hY‖ ∧
        ‖spatialProj X hX * beurlingR2CLM * spectralProj Y hY‖ ≤ C * h ^ β ∧
        C * h ^ β < 1 ∧
        ‖((spatialProj X hX).restrictScalars ℝ).comp
            (conjR2CLM.comp
              ((beurlingR2CLM.restrictScalars ℝ).comp
                ((spectralProj Y hY).restrictScalars ℝ)))‖ ≤ C * h ^ β) ∧
    -- (2) Breaking ‖μ‖_∞ < 1: supercritical frequency-masked closed-form Beltrami & AP inversion
    (∃ (β C hStar : ℝ), 0 < β ∧ 0 < C ∧ 0 < hStar ∧ hStar ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R2) (_hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 hStar →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ∀ (μ : Lp ℂ ∞ (volume : Measure R2)),
          ‖μ‖ ≤ M → (μ : R2 → ℂ) =ᵐ[volume.restrict Xᶜ] 0 →
          ‖mulR2CLM μ * beurlingR2CLM * spectralProj Y hY‖ ≤ 1 / 2 ∧
          ‖((mulR2CLM μ).restrictScalars ℝ).comp
              (conjR2CLM.comp
                ((beurlingR2CLM.restrictScalars ℝ).comp
                  ((spectralProj Y hY).restrictScalars ℝ)))‖ ≤ 1 / 2) ∧
    -- (3) Pillar #5 sharp 1.547 L^p Beltrami & AP super-resolved closed-form recovery
    (∃ (β C h₀ γ C_vol : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧ 0 < γ ∧ 0 < C_vol ∧
      ∀ (h : ℝ) (X Y : Set R2) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ∀ (μ : LpC ∞) (g : LpC (ENNReal.ofReal p)),
          ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)) < 1 →
          (μ : ℂ → ℂ) =ᵐ[volume.restrict (cEquivR2.symm '' X)ᶜ] 0 →
          (g : ℂ → ℂ) =ᵐ[volume.restrict (cEquivR2.symm '' X)ᶜ] 0 →
          ∃ (hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1)
            (η_B η_AP : SupportedL2 X hX),
            beurlingPapoulisGerchbergCLM X Y hX hY hT
              (spectralProj Yᶜ hY.compl (beurlingR2 (η_B : L2R 2))) = η_B ∧
            beurlingPapoulisGerchbergCLM X Y hX hY hT
              (spectralProj Yᶜ hY.compl (beurlingR2 (η_AP : L2R 2))) = η_AP ∧
            ‖η_B‖ ≤ (C_vol * h ^ γ) ^ (1 / 2 - 1 / p) *
              (1 - ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)))⁻¹ * ‖g‖ ∧
            ‖η_AP‖ ≤ (C_vol * h ^ γ) ^ (1 / 2 - 1 / p) *
              (1 - ‖μ‖ * ((1547 / 1000 : ℝ) * (p - 1)))⁻¹ * ‖g‖) :=
  ⟨capstone_part1 ν hν, capstone_part2 ν hν M hM, capstone_part3 ν hν hp⟩

end SuperResolvedBeltramiTomography

end MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography
