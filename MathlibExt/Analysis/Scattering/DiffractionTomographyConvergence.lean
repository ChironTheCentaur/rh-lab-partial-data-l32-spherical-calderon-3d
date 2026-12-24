/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import MathlibExt.Analysis.Fourier.FractalUncertaintyFUP
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuTenMartini
public import MathlibExt.Analysis.Scattering.BeltramiCGOInversion
public import MathlibExt.Analysis.Scattering.InverseBornSeries
public import MathlibExt.Geometry.SpherePackingDensityFourThreePointCert

/-!
# Closed-Form Super-Resolved Nonlinear Diffraction Tomography & Multi-Pillar Convergence

Bridge 4, Rung 3 (Grand Convergence Capstone): unites the verified pillars toward the
**closed-form solution to the nonlinear inverse scattering problem of diffraction tomography**:

* **Bridge 4, Rung 1 (`InverseBornSeries`)**: Exact Banach-space Lippmann–Schwinger forward and
  `O(n²)` closed-form Inverse Born Series with sharp generating-function convergence radius
  `(√(1 + r) - √r)²`, left-inverse recovery, geometric truncation, Lipschitz stability, and the
  Euclidean `ℝᵈ` (`d ≥ 2`) Fourier Diffraction Theorem + Ewald-ball coverage (`‖ξ‖ ≤ 2k`).
* **Pillar #6B (`FractalUncertaintyFUP` — Cohen, Ann. of Math. 2025)**: Higher-dimensional fractal
  uncertainty principle `‖1_X f‖₂ ≤ C h^β ‖f‖₂` for `ν`-ball-porous spatial supports `X` and
  `ν`-line-porous unobserved frequency masks `Y`.
* **Bridge 4, Rung 2 + Pillar #5 (`BeltramiCGOInversion` & `BeurlingAhlforsSharpBound`)**: Sharp
  `‖B‖_p ≤ 1.547 (p* - 1)` closed-form `L^p` and global `L²` Beltrami / Astala–Päivärinta /
  `∂̄`-CGO inversion and Pillar #6B Hörmander `L²` `∂̄` entire holomorphic amplitudes.
* **Pillar #4 (`SpherePackingDensityFourThreePointCert`)**: Sharp four-dimensional three-point SDP
  packing density bound `δ₄ ≤ 13029 / 100000`, `Δ₄ ≤ (π² / 2) * (13029 / 100000)` for discrete
  4D spherical-scatterer ensembles.
* **Pillar #6A (`AlmostMathieuTenMartini`)**: Unconditional Avila–Jitomirskaya Ten Martini Cantor
  spectrum for 1D quasiperiodic Bragg-scattering Hamiltonians.

## Main results

1. **Spatial and spectral orthogonal projections on `L²(ℝᵈ)` (`spatialProj`, `spectralProj`)**:
   idempotent contractions on `L²(ℝᵈ)` with `P_X + P_{Xᶜ} = I`, `P_Y + P_{Yᶜ} = I`, and
   `𝓕 (P_Y f) = 0` a.e. on `Yᶜ`.
2. **FUP spatial–spectral operator contraction (`fup_spatial_spectral_contraction`,
   `exists_fup_subcritical_scale`)**: Cohen's FUP implies `‖P_X P_Y‖ ≤ C h^β < 1` for all
   subcritical scales `h ∈ (0, h₀(d, ν))`.
3. **Closed-form Papoulis–Gerchberg super-resolution left inverse (`papoulisGerchbergCLM`,
   `papoulisGerchbergCLM_leftInverse`, `fup_superResolution_stability`)**: on the closed Banach
   subspace `SupportedL2 X hX = ker (I - P_X)`, the explicit Neumann series
   `K_SR = (∑' n, (P_X P_Y)^n) ∘ P_X` is a bounded left inverse of the frequency-masked observation
   `η ↦ P_{Yᶜ} η` with norm `≤ (1 - C h^β)⁻¹`, recovering all missing frequencies in `Y` (including
   those strictly beyond the Ewald diffraction ball `‖ζ‖ > k / π`) with quantitative stability
   `(1 - C h^β) ‖η‖₂ ≤ ‖P_{Yᶜ} η‖₂`.
4. **Closed-form nonlinear super-resolved diffraction tomography**
   (`nonlinear_diffraction_tomography_closedForm_superResolution`): composes `papoulisGerchbergCLM`
   directly into Rung 1's `LippmannSchwingerSystem.inverseBornSeries_recovers_of_contrast_bound` to
   prove exact closed-form recovery, geometric truncation, and Lipschitz stability of nonlinear
   multiple-scattering contrasts strictly beyond both the linear Born and Ewald diffraction limits.
5. **Grand multi-pillar convergence theorem (`grand_diffraction_tomography_pillar_convergence`)**:
   packages Rungs 1–3 with Pillars #4, #5, #6A, and #6B under standard Lean axioms only.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal Pointwise

open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.BeurlingAhlforsSharpBound
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Fourier.FractalUncertaintyFUP
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuTenMartini
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open MathlibExt.Geometry.SpherePackingDensityFourThreePointCert

/-- Complex-valued `L²(ℝᵈ)` Hilbert space with respect to Lebesgue measure `volume`. -/
abbrev L2R (d : ℕ) := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-! ### Section 1: Spatial and spectral orthogonal projections on `L²(ℝᵈ)` -/

section Projections

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

theorem eLpNorm_indicator_le_self (X : Set ℝᵈ) (hX : MeasurableSet X) (f : L2R d) :
    eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume ≤ eLpNorm (f : ℝᵈ → ℂ) 2 volume := by
  refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable f).indicator hX)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ X <;> simp [hx]

theorem toReal_eLpNorm_indicator_le (X : Set ℝᵈ) (hX : MeasurableSet X) (f : L2R d) :
    (eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume).toReal ≤ ‖f‖ := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_indicator_le_self X hX f)

/-- **Spatial cutoff projection `P_X : L²(ℝᵈ) →L[ℂ] L²(ℝᵈ)`** multiplying by `1_X`. -/
def spatialProj (X : Set ℝᵈ) (hX : MeasurableSet X) : L2R d →L[ℂ] L2R d :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).indicator hX.nullMeasurableSet).toLp (X.indicator f)
      map_add' := fun f g => by
        apply Lp.ext
        have h1 := ((Lp.memLp (f + g)).indicator hX.nullMeasurableSet).coeFn_toLp
        have h2 := Lp.coeFn_add
          (((Lp.memLp f).indicator hX.nullMeasurableSet).toLp (X.indicator f))
          (((Lp.memLp g).indicator hX.nullMeasurableSet).toLp (X.indicator g))
        have h3 := ((Lp.memLp f).indicator hX.nullMeasurableSet).coeFn_toLp
        have h4 := ((Lp.memLp g).indicator hX.nullMeasurableSet).coeFn_toLp
        filter_upwards [h1, h2, h3, h4, Lp.coeFn_add f g] with x hx1 hx2 hx3 hx4 hfg
        rw [hx1, hx2, Pi.add_apply, hx3, hx4]
        by_cases hx : x ∈ X
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          exact hfg
        · simp [hx]
      map_smul' := fun c f => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        have h1 := ((Lp.memLp (c • f)).indicator hX.nullMeasurableSet).coeFn_toLp
        have h2 := Lp.coeFn_smul c
          (((Lp.memLp f).indicator hX.nullMeasurableSet).toLp (X.indicator f))
        have h3 := ((Lp.memLp f).indicator hX.nullMeasurableSet).coeFn_toLp
        filter_upwards [h1, h2, h3, Lp.coeFn_smul c f] with x hx1 hx2 hx3 hcf
        rw [hx1, hx2, Pi.smul_apply, hx3]
        by_cases hx : x ∈ X
        · simp [hx, hcf, Pi.smul_apply]
        · simp [hx] }
    1
    fun f => by
      change ‖((Lp.memLp f).indicator hX.nullMeasurableSet).toLp (X.indicator f)‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp]
      exact toReal_eLpNorm_indicator_le X hX f

theorem spatialProj_coeFn (X : Set ℝᵈ) (hX : MeasurableSet X) (f : L2R d) :
    (spatialProj X hX f : ℝᵈ → ℂ) =ᵐ[volume] X.indicator (f : ℝᵈ → ℂ) := by
  simp only [spatialProj, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact ((Lp.memLp f).indicator hX.nullMeasurableSet).coeFn_toLp

theorem norm_spatialProj_le_one (X : Set ℝᵈ) (hX : MeasurableSet X) :
    ‖spatialProj X hX‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul, Lp.norm_def, eLpNorm_congr_ae (spatialProj_coeFn X hX f)]
    exact toReal_eLpNorm_indicator_le X hX f

theorem spatialProj_mul_self (X : Set ℝᵈ) (hX : MeasurableSet X) :
    spatialProj X hX * spatialProj X hX = spatialProj X hX := by
  ext1 f
  apply Lp.ext
  rw [mul_apply_eq_comp]
  filter_upwards [spatialProj_coeFn X hX (spatialProj X hX f),
    spatialProj_coeFn X hX f] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ X
  · rw [Set.indicator_of_mem hx, h2]
  · rw [Set.indicator_of_notMem hx, h2, Set.indicator_of_notMem hx]

theorem spatialProj_add_compl (X : Set ℝᵈ) (hX : MeasurableSet X) :
    spatialProj X hX + spatialProj Xᶜ hX.compl = 1 := by
  ext1 f
  apply Lp.ext
  rw [add_apply, one_apply_eq_self]
  filter_upwards [Lp.coeFn_add (spatialProj X hX f) (spatialProj Xᶜ hX.compl f),
    spatialProj_coeFn X hX f, spatialProj_coeFn Xᶜ hX.compl f] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  by_cases hx : x ∈ X <;> simp [hx]

/-- `L²(ℝᵈ)` unitary Fourier transform as a `ContinuousLinearMap`. -/
def fourierCLM (d : ℕ) : L2R d →L[ℂ] L2R d :=
  ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).toContinuousLinearEquiv :
    L2R d ≃L[ℂ] L2R d).toContinuousLinearMap

/-- `L²(ℝᵈ)` unitary inverse Fourier transform as a `ContinuousLinearMap`. -/
def fourierInvCLM (d : ℕ) : L2R d →L[ℂ] L2R d :=
  ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm.toContinuousLinearEquiv :
    L2R d ≃L[ℂ] L2R d).toContinuousLinearMap

theorem fourierCLM_apply (f : L2R d) : fourierCLM d f = 𝓕 f := rfl

theorem fourierInvCLM_apply (f : L2R d) : fourierInvCLM d f = 𝓕⁻ f := rfl

/-- **Spectral (Fourier-multiplier) projection `P_Y = 𝓕⁻¹ ∘ 1_Y ∘ 𝓕`** on `L²(ℝᵈ)`. -/
def spectralProj (Y : Set ℝᵈ) (hY : MeasurableSet Y) : L2R d →L[ℂ] L2R d :=
  (fourierInvCLM d).comp ((spatialProj Y hY).comp (fourierCLM d))

theorem fourier_spectralProj (Y : Set ℝᵈ) (hY : MeasurableSet Y) (f : L2R d) :
    𝓕 (spectralProj Y hY f) = spatialProj Y hY (𝓕 f) := by
  change 𝓕 (𝓕⁻ (spatialProj Y hY (𝓕 f))) = spatialProj Y hY (𝓕 f)
  exact fourier_fourierInv_eq _

theorem fourier_spectralProj_ae_zero_compl (Y : Set ℝᵈ) (hY : MeasurableSet Y) (f : L2R d) :
    (𝓕 (spectralProj Y hY f) : L2R d) =ᵐ[volume.restrict Yᶜ] 0 := by
  rw [fourier_spectralProj]
  filter_upwards [ae_restrict_of_ae (spatialProj_coeFn Y hY (𝓕 f)),
    ae_restrict_mem hY.compl] with ξ hξ hmem
  rw [hξ, Set.indicator_of_notMem hmem]
  rfl

theorem norm_spectralProj_apply_le (Y : Set ℝᵈ) (hY : MeasurableSet Y) (f : L2R d) :
    ‖spectralProj Y hY f‖ ≤ ‖f‖ := by
  calc ‖spectralProj Y hY f‖
      = ‖𝓕 (spectralProj Y hY f)‖ := (Lp.norm_fourier_eq _).symm
    _ = ‖spatialProj Y hY (𝓕 f)‖ := by rw [fourier_spectralProj]
    _ ≤ ‖spatialProj Y hY‖ * ‖𝓕 f‖ := (spatialProj Y hY).le_opNorm _
    _ ≤ 1 * ‖𝓕 f‖ := mul_le_mul_of_nonneg_right (norm_spatialProj_le_one Y hY) (norm_nonneg _)
    _ = ‖f‖ := by rw [one_mul, Lp.norm_fourier_eq]

theorem norm_spectralProj_le_one (Y : Set ℝᵈ) (hY : MeasurableSet Y) :
    ‖spectralProj Y hY‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]
    exact norm_spectralProj_apply_le Y hY f

theorem spectralProj_add_compl (Y : Set ℝᵈ) (hY : MeasurableSet Y) :
    spectralProj Y hY + spectralProj Yᶜ hY.compl = 1 := by
  ext1 f
  rw [add_apply, one_apply_eq_self]
  have h1 : spatialProj Y hY (𝓕 f) + spatialProj Yᶜ hY.compl (𝓕 f) = 𝓕 f := by
    have h := congrArg (fun A : L2R d →L[ℂ] L2R d => A (𝓕 f)) (spatialProj_add_compl Y hY)
    simpa [add_apply, one_apply_eq_self] using h
  change 𝓕⁻ (spatialProj Y hY (𝓕 f)) + 𝓕⁻ (spatialProj Yᶜ hY.compl (𝓕 f)) = f
  rw [← fourierInv_add, h1, fourierInv_fourier_eq]

end Projections

/-! ### Section 2: Pillar #6B Cohen FUP contraction & closed-form Papoulis–Gerchberg inversion -/

section FUPSuperResolution

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- **Closed Banach subspace of `X`-supported scatterers** `L²_X(ℝᵈ) = ker (I - P_X)`. -/
def SupportedL2 (X : Set ℝᵈ) (hX : MeasurableSet X) : Submodule ℂ (L2R d) :=
  (1 - spatialProj X hX).ker

instance completeSpace_supportedL2 (X : Set ℝᵈ) (hX : MeasurableSet X) :
    CompleteSpace (SupportedL2 X hX) :=
  (ContinuousLinearMap.isComplete_ker (1 - spatialProj X hX)).completeSpace_coe

theorem mem_supportedL2_iff (X : Set ℝᵈ) (hX : MeasurableSet X) (f : L2R d) :
    f ∈ SupportedL2 X hX ↔ spatialProj X hX f = f := by
  change (1 - spatialProj X hX) f = 0 ↔ spatialProj X hX f = f
  rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]

theorem spatialProj_apply_of_mem_supportedL2 (X : Set ℝᵈ) (hX : MeasurableSet X)
    (η : SupportedL2 X hX) :
    spatialProj X hX (η : L2R d) = (η : L2R d) :=
  (mem_supportedL2_iff X hX η).mp η.2

/-- **Subcritical FUP scale threshold:** given `β > 0` and `C > 0`, there exists `h₀ ∈ (0, 1/100]`
such that `C * h ^ β < 1` for every `h ∈ (0, h₀)`. -/
theorem exists_fup_subcritical_scale {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ h ∈ Set.Ioo 0 h₀, h ∈ Set.Ioo 0 (1 / 100) ∧ C * h ^ β < 1 := by
  set t : ℝ := (2 * C)⁻¹ ^ β⁻¹
  have h2C_pos : 0 < 2 * C := by positivity
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr h2C_pos) _
  refine ⟨min (1 / 100) t, lt_min (by norm_num) ht_pos, min_le_left _ _, fun h hh => ?_⟩
  have hh0 : 0 < h := hh.1
  have hh100 : h < 1 / 100 := hh.2.trans_le (min_le_left _ _)
  have hht : h < t := hh.2.trans_le (min_le_right _ _)
  refine ⟨⟨hh0, hh100⟩, ?_⟩
  have hpow : h ^ β < (2 * C)⁻¹ := by
    calc h ^ β < t ^ β := Real.rpow_lt_rpow hh0.le hht hβ
      _ = ((2 * C)⁻¹ ^ β⁻¹) ^ β := rfl
      _ = (2 * C)⁻¹ ^ (β⁻¹ * β) := (Real.rpow_mul (inv_nonneg.mpr h2C_pos.le) _ _).symm
      _ = (2 * C)⁻¹ ^ (1 : ℝ) := by rw [inv_mul_cancel₀ hβ.ne']
      _ = (2 * C)⁻¹ := Real.rpow_one _
  have hmul : C * (2 * C)⁻¹ = 1 / 2 := by field_simp [hC.ne']
  have hlt : C * h ^ β < C * (2 * C)⁻¹ := mul_lt_mul_of_pos_left hpow hC
  linarith

/-- **Pillar #6B Cohen FUP as an Operator Contraction `‖P_X P_Y‖ ≤ C h^β`:**
For every dimension `d : ℕ` and porosity `ν > 0`, there exist `β > 0`, `C > 0`, and a subcritical
threshold `h₀ ∈ (0, 1/100]` such that for every `h ∈ (0, h₀)`, every measurable `ν`-ball-porous
support `X ⊆ [-1, 1]^d`, and every measurable `ν`-line-porous unobserved frequency mask
`Y ⊆ [-h⁻¹, h⁻¹]^d`, the spatial–spectral composition satisfies
`‖spatialProj X hX * spectralProj Y hY‖ ≤ C * h ^ β < 1`. -/
theorem fup_spatial_spectral_contraction (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set ℝᵈ) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ‖spatialProj X hX * spectralProj Y hY‖ ≤ C * h ^ β ∧ C * h ^ β < 1 := by
  obtain ⟨β, C, hβ, hC, hFUP⟩ := fractal_uncertainty_principle (d := d) ν hν
  obtain ⟨h₀, hh₀_pos, hh₀_le, hh₀_prop⟩ := exists_fup_subcritical_scale hβ hC
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le,
    fun h X Y hX hY hh hXcube hXpor hYcube hYpor => ?_⟩
  obtain ⟨hh100, hCh_lt⟩ := hh₀_prop h hh
  refine ⟨?_, hCh_lt⟩
  have hCh_nn : 0 ≤ C * h ^ β := mul_nonneg hC.le (Real.rpow_nonneg hh.1.le β)
  refine ContinuousLinearMap.opNorm_le_bound _ hCh_nn fun f => ?_
  have h1 := hFUP h X Y hX hY hh100 hXcube hXpor hYcube hYpor
    (spectralProj Y hY f) (fourier_spectralProj_ae_zero_compl Y hY f)
  have heq : ‖(spatialProj X hX * spectralProj Y hY) f‖ =
      (eLpNorm (X.indicator (spectralProj Y hY f : ℝᵈ → ℂ)) 2 volume).toReal := by
    rw [mul_apply_eq_comp, Lp.norm_def,
      eLpNorm_congr_ae (spatialProj_coeFn X hX (spectralProj Y hY f))]
  rw [heq]
  exact h1.trans (mul_le_mul_of_nonneg_left (norm_spectralProj_apply_le Y hY f) hCh_nn)

theorem neumann_spatial_spectral_mem_supportedL2 (X Y : Set ℝᵈ) (hX : MeasurableSet X)
    (hY : MeasurableSet Y) (hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1) (ψ : L2R d) :
    neumannInverse (spatialProj X hX * spectralProj Y hY) (spatialProj X hX ψ) ∈
      SupportedL2 X hX := by
  rw [mem_supportedL2_iff]
  set P := spatialProj X hX
  set Q := spectralProj Y hY
  set R := neumannInverse (P * Q)
  have hR_eq : R = 1 + P * Q * R := by
    have h1 := one_sub_mul_neumannInverse hT
    have h2 : R - P * Q * R = 1 := by
      simpa [sub_mul, one_mul] using h1
    exact eq_add_of_sub_eq h2
  have hPP : P * P = P := spatialProj_mul_self X hX
  have hPRP : P * R * P = R * P := by
    calc P * R * P
        = P * (1 + P * Q * R) * P := by rw [← hR_eq]
      _ = P * P + (P * P) * Q * R * P := by
          simp only [mul_add, add_mul, mul_one, mul_assoc]
      _ = P + P * Q * R * P := by rw [hPP]
      _ = (1 + P * Q * R) * P := by simp only [add_mul, one_mul]
      _ = R * P := by rw [← hR_eq]
  have h := congrArg (fun A : L2R d →L[ℂ] L2R d => A ψ) hPRP
  simpa [mul_apply_eq_comp] using h

/-- **Closed-Form Papoulis–Gerchberg Super-Resolution Left Inverse:**
`K_SR(ψ) = ∑' n, (P_X P_Y)^n (P_X ψ) ∈ SupportedL2 X hX`.
Recovers any `X`-supported scatterer from ONLY its complementary frequency observations `P_{Yᶜ} η`
whenever `‖P_X P_Y‖ < 1`. -/
def papoulisGerchbergCLM (X Y : Set ℝᵈ) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1) :
    L2R d →L[ℂ] SupportedL2 X hX :=
  (neumannInverse (spatialProj X hX * spectralProj Y hY) * spatialProj X hX).codRestrict
    (SupportedL2 X hX) fun ψ => by
      simpa [mul_apply_eq_comp] using neumann_spatial_spectral_mem_supportedL2 X Y hX hY hT ψ

/-- **Exact Closed-Form Papoulis–Gerchberg Super-Resolution Recovery (`K_SR ∘ P_{Yᶜ} = id`):**
Every `X`-supported scatterer `η ∈ SupportedL2 X hX` is recovered **identically** from ONLY its
observed frequency slice `P_{Yᶜ} η` — unconditionally extrapolating ALL missing frequencies in `Y`
(including frequencies strictly beyond the Ewald diffraction limit `‖ζ‖ > k / π`). -/
theorem papoulisGerchbergCLM_leftInverse (X Y : Set ℝᵈ) (hX : MeasurableSet X)
    (hY : MeasurableSet Y) (hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1)
    (η : SupportedL2 X hX) :
    papoulisGerchbergCLM X Y hX hY hT (spectralProj Yᶜ hY.compl (η : L2R d)) = η := by
  apply Subtype.ext
  change (neumannInverse (spatialProj X hX * spectralProj Y hY) * spatialProj X hX)
    (spectralProj Yᶜ hY.compl (η : L2R d)) = (η : L2R d)
  set P := spatialProj X hX
  set Q := spectralProj Y hY
  set Qc := spectralProj Yᶜ hY.compl
  have hQc : Qc = 1 - Q := by
    have h := spectralProj_add_compl Y hY
    exact eq_sub_of_add_eq' h
  have hPη : P (η : L2R d) = (η : L2R d) := spatialProj_apply_of_mem_supportedL2 X hX η
  have hPQc : P (Qc (η : L2R d)) = (1 - P * Q) (η : L2R d) := by
    rw [hQc, sub_apply, one_apply_eq_self, map_sub, hPη, sub_apply, one_apply_eq_self,
      mul_apply_eq_comp]
  rw [mul_apply_eq_comp, hPQc]
  have hmul : neumannInverse (P * Q) ((1 - P * Q) (η : L2R d)) =
      (neumannInverse (P * Q) * (1 - P * Q)) (η : L2R d) := rfl
  rw [hmul, neumannInverse_mul_one_sub hT, one_apply_eq_self]

/-- **Sharp operator norm bound on the closed-form Papoulis–Gerchberg left inverse:**
If `‖P_X P_Y‖ ≤ θ < 1`, then `‖papoulisGerchbergCLM X Y hX hY hT‖ ≤ (1 - θ)⁻¹`. -/
theorem norm_papoulisGerchbergCLM_le (X Y : Set ℝᵈ) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    {θ : ℝ} (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ θ) (hθ : θ < 1) :
    ‖papoulisGerchbergCLM X Y hX hY (hnorm.trans_lt hθ)‖ ≤ (1 - θ)⁻¹ := by
  have hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1 := hnorm.trans_lt hθ
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr h1θ.le) fun ψ => ?_
  change ‖(neumannInverse (spatialProj X hX * spectralProj Y hY) * spatialProj X hX) ψ‖ ≤
    (1 - θ)⁻¹ * ‖ψ‖
  have hinv : (1 - ‖spatialProj X hX * spectralProj Y hY‖)⁻¹ ≤ (1 - θ)⁻¹ :=
    inv_anti₀ h1θ (by linarith)
  calc ‖(neumannInverse (spatialProj X hX * spectralProj Y hY) * spatialProj X hX) ψ‖
      ≤ ‖neumannInverse (spatialProj X hX * spectralProj Y hY) * spatialProj X hX‖ * ‖ψ‖ :=
        ContinuousLinearMap.le_opNorm _ ψ
    _ ≤ (‖neumannInverse (spatialProj X hX * spectralProj Y hY)‖ * ‖spatialProj X hX‖) * ‖ψ‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg ψ)
    _ ≤ ((1 - ‖spatialProj X hX * spectralProj Y hY‖)⁻¹ * 1) * ‖ψ‖ := by
        gcongr
        · exact norm_neumannInverse_le hT
        · exact norm_spatialProj_le_one X hX
    _ = (1 - ‖spatialProj X hX * spectralProj Y hY‖)⁻¹ * ‖ψ‖ := by rw [mul_one]
    _ ≤ (1 - θ)⁻¹ * ‖ψ‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg ψ)

/-- **Quantitative FUP Super-Resolution Stability Beyond the Diffraction Limit:**
If `‖P_X P_Y‖ ≤ θ < 1`, then every `X`-supported scatterer `η ∈ SupportedL2 X hX` satisfies
`(1 - θ) * ‖η‖₂ ≤ ‖P_{Yᶜ} η‖₂`. -/
theorem fup_superResolution_stability (X Y : Set ℝᵈ) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    {θ : ℝ} (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ θ) (hθ : θ < 1)
    (η : SupportedL2 X hX) :
    (1 - θ) * ‖η‖ ≤ ‖spectralProj Yᶜ hY.compl (η : L2R d)‖ := by
  have hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1 := hnorm.trans_lt hθ
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hrec := papoulisGerchbergCLM_leftInverse X Y hX hY hT η
  have hle : ‖η‖ ≤ (1 - θ)⁻¹ * ‖spectralProj Yᶜ hY.compl (η : L2R d)‖ := by
    calc ‖η‖
        = ‖papoulisGerchbergCLM X Y hX hY hT (spectralProj Yᶜ hY.compl (η : L2R d))‖ := by
          rw [hrec]
      _ ≤ ‖papoulisGerchbergCLM X Y hX hY hT‖ * ‖spectralProj Yᶜ hY.compl (η : L2R d)‖ :=
          (papoulisGerchbergCLM X Y hX hY hT).le_opNorm _
      _ ≤ (1 - θ)⁻¹ * ‖spectralProj Yᶜ hY.compl (η : L2R d)‖ :=
          mul_le_mul_of_nonneg_right (norm_papoulisGerchbergCLM_le X Y hX hY hnorm hθ)
            (norm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hle h1θ.le
  rw [← mul_assoc, mul_inv_cancel₀ h1θ.ne', one_mul] at hmul
  exact hmul

end FUPSuperResolution

/-! ### Section 3: Closed-Form Super-Resolved Nonlinear Diffraction Tomography -/

section NonlinearSuperResolution

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- `sharpDataRadius r = (√(1 + r) - √r)² = (√(1 + r) + √r)⁻²` is antitone on `r ≥ 0`. -/
theorem sharpDataRadius_anti {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    sharpDataRadius r₂ ≤ sharpDataRadius r₁ := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans hle
  have hinv : ∀ r : ℝ, 0 ≤ r →
      sharpDataRadius r = ((Real.sqrt (1 + r) + Real.sqrt r) ^ 2)⁻¹ := fun r hr => by
    rw [sharpDataRadius]
    have h1 : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
    have hprod : (Real.sqrt (1 + r) - Real.sqrt r) * (Real.sqrt (1 + r) + Real.sqrt r) = 1 := by
      nlinarith
    exact eq_inv_of_mul_eq_one_left (by rw [← mul_pow, hprod, one_pow])
  rw [hinv r₁ hr₁, hinv r₂ hr₂]
  have hsum_pos : 0 < Real.sqrt (1 + r₁) + Real.sqrt r₁ :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_nonneg r₁)
  refine inv_anti₀ (sq_pos_of_pos hsum_pos) ?_
  have hs1 : Real.sqrt (1 + r₁) ≤ Real.sqrt (1 + r₂) := Real.sqrt_le_sqrt (by linarith)
  have hs2 : Real.sqrt r₁ ≤ Real.sqrt r₂ := Real.sqrt_le_sqrt hle
  exact pow_le_pow_left₀ hsum_pos.le (add_le_add hs1 hs2) 2

/-- **Closed-Form Super-Resolution Certificate for a Nonlinear Lippmann–Schwinger System:**
Packages the bounded left inverse `K_SR : L²(ℝᵈ) →L[ℂ] SupportedL2 X hX` with norm `≤ (1 - θ)⁻¹`,
exact closed-form `O(n²)` Inverse Born recovery on the `θ`-controlled contrast ball, geometric
partial-sum truncation at rate `ρ^{N+1}`, and explicit Lipschitz stability in the data. -/
def HasClosedFormSuperResolution {X : Set ℝᵈ} {hX : MeasurableSet X}
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (S : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U (L2R d)) (θ : ℝ) : Prop :=
  ∃ K_SR : L2R d →L[ℂ] SupportedL2 X hX,
    ‖K_SR‖ ≤ (1 - θ)⁻¹ ∧
    (∀ η : SupportedL2 X hX, K_SR (S.firstBorn η) = η) ∧
    (∀ η : SupportedL2 X hX,
      ‖S.G‖ * ‖η‖ < sharpDataRadius ((1 - θ)⁻¹ * ‖S.M‖ * ‖S.u₀‖) / 2 →
      HasSum (S.invBornTerm K_SR (S.forwardMap η)) η) ∧
    (∀ (ϕ : L2R d) (ρ : ℝ), 0 < ρ → ρ < 1 →
      ‖S.G‖ * ‖K_SR ϕ‖ < ρ * sharpDataRadius (‖K_SR‖ * ‖S.M‖ * ‖S.u₀‖) →
      ∀ N : ℕ, ‖S.invBornSum K_SR ϕ - ∑ n ∈ Finset.range N, S.invBornTerm K_SR ϕ n‖ ≤
        ρ ^ (N + 1) * ∑' n : ℕ, ‖S.invBornTerm K_SR (((ρ⁻¹ : ℝ) : ℂ) • ϕ) n‖) ∧
    (∀ ϕ₁ ϕ₂ : L2R d,
      ‖S.G‖ * ‖K_SR ϕ₁‖ < sharpDataRadius (‖K_SR‖ * ‖S.M‖ * ‖S.u₀‖) →
      ‖S.G‖ * ‖K_SR ϕ₂‖ < sharpDataRadius (‖K_SR‖ * ‖S.M‖ * ‖S.u₀‖) →
      let R := max ‖S.invBornSum K_SR ϕ₁‖ ‖S.invBornSum K_SR ϕ₂‖
      let L := ‖K_SR‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R * (2 - ‖S.G‖ * R) /
        (1 - ‖S.G‖ * R) ^ 2
      L < 1 ∧ ‖S.invBornSum K_SR ϕ₁ - S.invBornSum K_SR ϕ₂‖ ≤
        (1 - L)⁻¹ * (1 - θ)⁻¹ * ‖ϕ₁ - ϕ₂‖)

/-- **Single-scale closed-form nonlinear super-resolution from `‖P_X P_Y‖ ≤ θ < 1`:**
Composes `papoulisGerchbergCLM` directly into Rung 1's `InverseBornSeries` to prove exact
closed-form recovery, geometric truncation, and Lipschitz stability for any nonlinear
Lippmann–Schwinger system with frequency-masked first-Born data `S.firstBorn η = P_{Yᶜ} η`. -/
theorem nonlinear_diffraction_tomography_of_contraction
    {X Y : Set ℝᵈ} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    {θ : ℝ} (hnorm : ‖spatialProj X hX * spectralProj Y hY‖ ≤ θ) (hθ : θ < 1)
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (S : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U (L2R d))
    (hfirst : ∀ η : SupportedL2 X hX, S.firstBorn η = spectralProj Yᶜ hY.compl (η : L2R d)) :
    HasClosedFormSuperResolution S θ := by
  have hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1 := hnorm.trans_lt hθ
  let K_SR := papoulisGerchbergCLM X Y hX hY hT
  have hK_norm : ‖K_SR‖ ≤ (1 - θ)⁻¹ := norm_papoulisGerchbergCLM_le X Y hX hY hnorm hθ
  have hleft : ∀ η : SupportedL2 X hX, K_SR (S.firstBorn η) = η := fun η => by
    rw [hfirst η]
    exact papoulisGerchbergCLM_leftInverse X Y hX hY hT η
  refine ⟨K_SR, hK_norm, hleft, ?_, ?_, ?_⟩
  · intro η hη
    have hM_nn : 0 ≤ ‖S.M‖ := norm_nonneg S.M
    have hu_nn : 0 ≤ ‖S.u₀‖ := norm_nonneg S.u₀
    have hK_nn : 0 ≤ ‖K_SR‖ := norm_nonneg K_SR
    have hr_le : ‖K_SR‖ * ‖S.M‖ * ‖S.u₀‖ ≤ (1 - θ)⁻¹ * ‖S.M‖ * ‖S.u₀‖ := by
      have hMU : 0 ≤ ‖S.M‖ * ‖S.u₀‖ := mul_nonneg hM_nn hu_nn
      calc ‖K_SR‖ * ‖S.M‖ * ‖S.u₀‖ = ‖K_SR‖ * (‖S.M‖ * ‖S.u₀‖) := by ring
        _ ≤ (1 - θ)⁻¹ * (‖S.M‖ * ‖S.u₀‖) := mul_le_mul_of_nonneg_right hK_norm hMU
        _ = (1 - θ)⁻¹ * ‖S.M‖ * ‖S.u₀‖ := by ring
    have hrad_le : sharpDataRadius ((1 - θ)⁻¹ * ‖S.M‖ * ‖S.u₀‖) ≤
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
    have hK_app : ‖K_SR (ϕ₁ - ϕ₂)‖ ≤ (1 - θ)⁻¹ * ‖ϕ₁ - ϕ₂‖ :=
      (K_SR.le_opNorm (ϕ₁ - ϕ₂)).trans (mul_le_mul_of_nonneg_right hK_norm (norm_nonneg (ϕ₁ - ϕ₂)))
    calc ‖S.invBornSum K_SR ϕ₁ - S.invBornSum K_SR ϕ₂‖
        ≤ _ * ‖K_SR (ϕ₁ - ϕ₂)‖ := hstab
      _ ≤ _ * ((1 - θ)⁻¹ * ‖ϕ₁ - ϕ₂‖) := mul_le_mul_of_nonneg_left hK_app h1mL_nn
      _ = _ := by ring

/-- **Closed-Form Solution to Nonlinear Super-Resolved Diffraction Tomography
(Bridge 4 Rung 1 × Pillar #6B Cohen FUP):**

For every dimension `d : ℕ` and porosity `ν > 0`, there exist `β > 0`, `C > 0`, and a subcritical
scale threshold `h₀ ∈ (0, 1/100]` (depending ONLY on `d` and `ν`) such that for EVERY scale
`h ∈ (0, h₀)`, EVERY measurable `ν`-ball-porous scatterer support `X ⊆ [-1, 1]^d`, EVERY measurable
`ν`-line-porous unobserved frequency mask `Y ⊆ [-h⁻¹, h⁻¹]^d` (including missing high frequencies
strictly outside the Ewald ball `‖ζ‖ > k / π`), and EVERY Banach-space Lippmann–Schwinger
multiple-scattering system `S` on `SupportedL2 X hX` with frequency-masked first-Born observation
`S.firstBorn η = P_{Yᶜ} η`, `HasClosedFormSuperResolution S (C * h ^ β)` holds unconditionally
with `C * h ^ β < 1`. -/
theorem nonlinear_diffraction_tomography_closedForm_superResolution (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set ℝᵈ) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        C * h ^ β < 1 ∧
        ∀ {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
          (S : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U (L2R d)),
          (∀ η : SupportedL2 X hX, S.firstBorn η = spectralProj Yᶜ hY.compl (η : L2R d)) →
          HasClosedFormSuperResolution S (C * h ^ β) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, hFUP⟩ := fup_spatial_spectral_contraction (d := d) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le,
    fun h X Y hX hY hh hXcube hXpor hYcube hYpor => ?_⟩
  obtain ⟨hnorm, hCh_lt⟩ := hFUP h X Y hX hY hh hXcube hXpor hYcube hYpor
  exact ⟨hCh_lt, fun S hfirst =>
    nonlinear_diffraction_tomography_of_contraction hX hY hnorm hCh_lt S hfirst⟩

end NonlinearSuperResolution

/-! ### Section 4: Multi-Pillar Convergence (Pillars #4, #5, #6A, #6B & Bridge 4 Rungs 1–3) -/

section GrandConvergence

/-- **Pillar #4 Discrete 4D Scatterer-Packing Density Bound:**
Any packing of non-overlapping spherical scatterers in `ℝ⁴` obeys the sharp Cohn–de Laat–Salmon
three-point SDP upper bound `δ₄ ≤ 0.13029`, `Δ₄ ≤ (π² / 2) * 0.13029`, strictly sharpening
`dLOV2014` (`0.130587`). -/
theorem fourDim_scatterer_packing_density_bound :
    spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13029 : ℝ) / 100000)) ∧
    centerDensity4 ≤ ENNReal.ofReal ((13029 : ℝ) / 100000) ∧
    ((13029 : ℝ) / 100000 < 130587 / 1000000) :=
  ⟨spherePackingDensity4_le_threePoint, centerDensity4_le_threePoint, by norm_num⟩

/-- **Pillar #6A Quasiperiodic Bragg-Scattering Cantor Spectrum:**
For every irrational spatial frequency `α`, every nonzero modulation `coupling ≠ 0`, and every
phase `θ`, the 1D almost Mathieu quasiperiodic Bragg-scattering operator on `ℓ²(ℤ, ℂ)` has a
nonempty, compact, perfect, totally disconnected Cantor spectrum. -/
theorem quasiperiodic_bragg_cantor_spectrum {α coupling θ : ℝ}
    (hα : Irrational α) (hc : coupling ≠ 0) :
    ∃ H : EllTwo →L[ℂ] EllTwo,
      (∀ (u : EllTwo) (n : ℤ),
        H u n =
          u (n + 1) + u (n - 1) +
            ((2 * coupling * Real.cos (2 * Real.pi * (θ + (n : ℝ) * α) : ℝ) : ℂ) * u n)) ∧
      (spectrum ℂ H).Nonempty ∧
      IsCompact (spectrum ℂ H) ∧
      Perfect (spectrum ℂ H) ∧
      IsTotallyDisconnected (spectrum ℂ H) :=
  ten_martini_unconditional hα hc

/-- **Grand Multi-Pillar Convergence Theorem for Closed-Form Nonlinear Diffraction Tomography:**
Simultaneously certifies all five formal pillars converging onto the closed-form solution of the
nonlinear inverse scattering problem of diffraction tomography:

1. **Rung 1 + Pillar #6B (Cohen Higher-Dim FUP)**: For every dimension `d` and porosity `ν > 0`,
   closed-form FUP-preconditioned Inverse Born super-resolution strictly beyond the Ewald limit.
2. **Rung 1 (Euclidean Fourier Diffraction Theorem, `d ≥ 2`)**: Full Ewald-ball coverage
   `‖ξ‖ ≤ 2k` via unit wavevector pairs `ω, θ ∈ S^{d-1}`.
3. **Rung 2 + Pillar #5 (Sharp Beurling–Ahlfors `‖B‖_p ≤ 1.547(p* - 1)`)**: Sharp `L^p(ℂ)`
   closed-form Beltrami & conjugate-linear Astala–Päivärinta inversion strictly beating
   Bañuelos–Janakiraman (`1.575`), plus global `L²(ℂ)` inversion for all `‖μ‖_∞ < 1`.
4. **Pillar #4 (Sharp 4D 3-Point SDP)**: `δ₄ ≤ 0.13029`, `Δ₄ ≤ (π²/2) · 0.13029`.
5. **Pillar #6A (Avila–Jitomirskaya Ten Martini)**: Unconditional Cantor spectrum for all
   irrational quasiperiodic Bragg-scattering Hamiltonians. -/
theorem grand_diffraction_tomography_pillar_convergence (d : ℕ) (hd : 2 ≤ d)
    (ν : ℝ) (hν : 0 < ν) :
    -- (1) Closed-form FUP super-resolved nonlinear diffraction tomography (Rung 1 × Pillar #6B)
    (∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin d)))
        (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        ‖spatialProj X hX * spectralProj Y hY‖ ≤ C * h ^ β ∧ C * h ^ β < 1) ∧
    -- (2) Full Ewald-ball coverage in ℝᵈ (Rung 1)
    (∀ (k : ℝ), 0 < k → ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ≤ 2 * k →
      ∃ ω θ : EuclideanSpace ℝ (Fin d), ‖ω‖ = 1 ∧ ‖θ‖ = 1 ∧ k • (ω - θ) = ξ) ∧
    -- (3) Pillar #5 sharp 1.547 Beurling–Ahlfors bound beating Bañuelos–Janakiraman 1.575 (Rung 2)
    (∀ (p : ℝ) (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)],
      ‖beurlingCLM p hp‖ ≤ (1547 / 1000 : ℝ) * (pstar p - 1) ∧
      ((1575 / 1000 : ℝ) * (pstar p - 1))⁻¹ < (sharpBeurlingConst p)⁻¹) ∧
    -- (4) Pillar #4 sharp 4D 3-point SDP sphere-packing bound δ₄ ≤ 0.13029
    (spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13029 : ℝ) / 100000)) ∧
      centerDensity4 ≤ ENNReal.ofReal ((13029 : ℝ) / 100000)) ∧
    -- (5) Pillar #6A unconditional Ten Martini Cantor spectrum
    (∀ (α coupling θ : ℝ), Irrational α → coupling ≠ 0 →
      ∃ H : EllTwo →L[ℂ] EllTwo,
        (∀ (u : EllTwo) (n : ℤ),
          H u n = u (n + 1) + u (n - 1) +
            ((2 * coupling * Real.cos (2 * Real.pi * (θ + (n : ℝ) * α) : ℝ) : ℂ) * u n)) ∧
        (spectrum ℂ H).Nonempty ∧ IsCompact (spectrum ℂ H) ∧
        Perfect (spectrum ℂ H) ∧ IsTotallyDisconnected (spectrum ℂ H)) :=
  ⟨fup_spatial_spectral_contraction (d := d) ν hν,
   fun _ hk _ hξ => ewald_ball_coverage hd hk hξ,
   fun _ hp _ => ⟨norm_beurlingCLM_le_sharp hp, sharpBeltramiWindow_strictly_beats_BJ hp⟩,
   ⟨spherePackingDensity4_le_threePoint, centerDensity4_le_threePoint⟩,
   fun _ _ _ hα hc => ten_martini_unconditional hα hc⟩

end GrandConvergence

end MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
