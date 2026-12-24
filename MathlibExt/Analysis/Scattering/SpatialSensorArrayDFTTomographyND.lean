/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.Order.Round
public import MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND

/-!
# Spatial Receiver-Array `d`-Dimensional DFT, Exact Periodic Poisson Aliasing & End-to-End
Triple-Adaptive Nonlinear Diffraction Tomography (`∀ d ≥ 3` & Literal 3D Outgoing Helmholtz PDE)

Track A Central Spine **Step 29**: closes the **physical spatial-domain sensor gap** for Stage 2 of
the closed-form nonlinear diffraction tomography solver, proving that raw **spatial point-sensor
readings** `y_noisy : ι → (Fin d → Fin N_s) → ℂ` sampled on a uniform Cartesian spatial receiver
grid `x_p ∈ Q_L = (-L / 2, L / 2]^d` feed directly—via an exact, 100% finite-sum `d`-dimensional
Discrete Fourier Transform (`spatialDFTND`, ZERO continuous integrals, ZERO measurability on
`y_noisy`)—into Steps 27–28's **triple-adaptive, 100% oracle-free** nonlinear solver across every
dimension `d ≥ 3` AND directly on the literal 3D outgoing Helmholtz PDE!

## Main Results

1. **`d`-Dimensional Spatial Receiver Grid, Root-of-Unity Orthogonality & Finite-Sum Spatial DFT
   (`Section 1`):**
   - `spatialGridTorusNodeND`, `spatialGridPointND`: uniform `N_s^d` Cartesian spatial sensor grid
     inside `boxSetND (canonBasis d) L = (-L / 2, L / 2]^d`.
   - `spatialDFTND`: pure finite-sum `d`-dimensional spatial DFT reading ONLY `N_s^d` raw complex
     spatial sensor values `y p` (ZERO integrals, ZERO measurability!).
   - `norm_spatialDFTND_sub_le`: exact linear spatial-noise propagation `≤ L^d · ε_x`.
   - `spatialDFTND_orthogonality`: exact `d`-dimensional discrete root-of-unity orthogonality
     `(N_s^d)⁻¹ ∑_p mFourier r (node p) = 1_{∀ i, N_s ∣ r i}`.
2. **Torus Pullback Continuity, Shell-Count Lattice Zeta Summability & Exact `d`-Dimensional
   Poisson Aliasing Law (`Section 2`):**
   - `continuous_comp_torusToBoxND_of_supp_closedBall` & `torusContinuousOfCompactSupp`: any
     continuous `g : Rd d → ℂ` vanishing outside `closedBall 0 R` (`2 R < L`) lifts continuously to
     `C(UnitAddTorus (Fin d), ℂ)` with exact Fourier coefficients `L⁻ᵈ 𝓕 g (m / L)`.
   - `latticeZetaConst` & `summable_latticeSupNorm_rpow_neg`: explicit real-exponent `β > d / 2`
     shell-count summability `∑_{k ≠ 0} ‖k‖_∞^{-2 β} ≤ latticeZetaConst d β`.
   - `hasSum_spatialDFTND_aliasing`: **EXACT `d`-DIMENSIONAL POISSON ALIASING IDENTITY**:
     `spatialDFTND L N_s (g ∘ x_p) m = ∑'_{n : ∀ i, N_s ∣ (n i - m i)} 𝓕 g (n / L)`!
   - `norm_spatialDFTND_sub_fourier_le`: explicit constructive aliasing + spatial-noise bound
     `‖spatialDFTND L N_s y_noisy m - 𝓕 g (m / L)‖ ≤
       spatialDFTAliasingConstND d β · L^{β + d / 2} · S_meas / N_s^β + L^d · ε_x`
     for EVERY `β > d / 2`, EVERY `N_s ≥ 2 K_s + 1`, and EVERY `m ∈ latticeCubeND d K_s`!
3. **100% Spatial-Point-Sensor-In → Finite-Dim-Out, Triple-Adaptive Oracle-Free Nonlinear
   Tomography (`Section 3`):**
   - `spatialArrayToFreqTableND`, `spatialArraySensorSynthND`, `spatialArrayLepskiiSensorSynthND`,
     `spatialArrayOracleFreeReconND`, `spatialArrayTripleAdaptiveHelmholtz3DRecon`.
   - `norm_spatialArraySensorSynthND_sub_forwardMap_ND_le` & `_3D_le`: exact end-to-end
     spatial-array-to-`L²` forward-map error bound.
   - `spatialArray_oracleFree_patchMorozov_ND` (`∀ d ≥ 3`) &
     `helmholtz3D_spatialArray_tripleAdaptive_recon`: literal 3D outgoing Helmholtz PDE
     `Helmholtz3DPhysicalWavefieldCert` + Stage-1 patch Lepskii + Stage-2 spatial-DFT Lepskii +
     Stage-2 Morozov discrepancy stopping achieving explicit **`≤ 4 κ (1 + 20 κ) δ_gn`** from raw
     spatial point-sensor arrays `(A_noisy, y_noisy)` alone!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND

open MeasureTheory Set Filter Topology FourierTransform Metric _root_.InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND
open MathlibExt.Analysis.Scattering.Helmholtz3DFullyDiscreteAdaptiveRecon
open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND

/-!
## Section 1: `d`-Dimensional Spatial Sensor Grid, Discrete Orthogonality & Finite-Sum Spatial DFT
-/

section SpatialGridAndDFT

/-- Uniform `N_s`-point torus coordinate `(p_i / N_s mod 1)_{i=1}^d` in `UnitAddTorus (Fin d)`. -/
def spatialGridTorusNodeND {d : ℕ} (N_s : ℕ) (p : Fin d → Fin N_s) : UnitAddTorus (Fin d) :=
  fun i => (((p i : ℕ) : ℝ) / (N_s : ℝ) : UnitAddCircle)

/-- Physical Cartesian spatial sensor point `x_p ∈ boxSetND (canonBasis d) L = (-L/2, L/2]^d`. -/
def spatialGridPointND {d : ℕ} (L : ℝ) (N_s : ℕ) (p : Fin d → Fin N_s) : Rd d :=
  torusToBoxND (canonBasis d) L (spatialGridTorusNodeND N_s p)

theorem spatialGridPointND_mem_boxSetND {d : ℕ} {L : ℝ} (hL : 0 < L) (N_s : ℕ)
    (p : Fin d → Fin N_s) :
    spatialGridPointND L N_s p ∈ boxSetND (canonBasis d) L :=
  torusToBoxND_mem_boxSetND (canonBasis d) hL (spatialGridTorusNodeND N_s p)

/-- **Pure Finite-Sum `d`-Dimensional Spatial DFT (`ZERO` Integrals, `ZERO` Measurability):**
computes the `m`-th Fourier mode `𝓕 g (m / L)` from `N_s^d` raw spatial point-sensor readings
`y : (Fin d → Fin N_s) → ℂ` on `spatialGridPointND L N_s p ∈ (-L/2, L/2]^d`. -/
def spatialDFTND {d : ℕ} (L : ℝ) (N_s : ℕ) (y : (Fin d → Fin N_s) → ℂ) (m : Fin d → ℤ) : ℂ :=
  ((L ^ d : ℝ) : ℂ) * (((N_s ^ d : ℕ) : ℂ)⁻¹ *
    ∑ p : Fin d → Fin N_s,
      y p * Complex.exp (-2 * Real.pi * Complex.I *
        (⟪latticeFreqND L m, spatialGridPointND L N_s p⟫ : ℂ)))

private theorem norm_exp_neg_two_pi_I_inner {d : ℕ} (L : ℝ) (m : Fin d → ℤ) (x : Rd d) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (⟪latticeFreqND L m, x⟫ : ℂ))‖ = 1 := by
  have harg : -2 * Real.pi * Complex.I * (⟪latticeFreqND L m, x⟫ : ℂ) =
      (((-2 * Real.pi * ⟪latticeFreqND L m, x⟫ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem exp_neg_inner_spatialGridPointND_eq_mFourier {d : ℕ} {L : ℝ} (hL : 0 < L)
    (N_s : ℕ) (m : Fin d → ℤ) (p : Fin d → Fin N_s) :
    Complex.exp (-2 * Real.pi * Complex.I *
        (⟪latticeFreqND L m, spatialGridPointND L N_s p⟫ : ℂ)) =
      UnitAddTorus.mFourier (-m) (spatialGridTorusNodeND N_s p) := by
  unfold spatialGridPointND
  rw [mFourier_neg_eq_exp_neg_inner_torusToBoxND hL m (spatialGridTorusNodeND N_s p)]
  congr 1
  rw [real_inner_comm (torusToBoxND (canonBasis d) L (spatialGridTorusNodeND N_s p))
    (latticeFreqND L m)]
  push_cast
  ring

/-- **Exact Linear Spatial-Sensor Noise Propagation for `spatialDFTND`:**
if `‖y_noisy p - y_true p‖ ≤ ε_x` at every spatial grid node `p`, then uniformly for ALL `m`,
`‖spatialDFTND L N_s y_noisy m - spatialDFTND L N_s y_true m‖ ≤ L ^ d * ε_x`! -/
theorem norm_spatialDFTND_sub_le {d : ℕ} {L : ℝ} (hL : 0 < L) {N_s : ℕ} (hNs : 0 < N_s)
    {y_noisy y_true : (Fin d → Fin N_s) → ℂ} {ε_x : ℝ}
    (hnoise : ∀ p : Fin d → Fin N_s, ‖y_noisy p - y_true p‖ ≤ ε_x) (m : Fin d → ℤ) :
    ‖spatialDFTND L N_s y_noisy m - spatialDFTND L N_s y_true m‖ ≤ L ^ d * ε_x := by
  have hdiff : spatialDFTND L N_s y_noisy m - spatialDFTND L N_s y_true m =
      ((L ^ d : ℝ) : ℂ) * (((N_s ^ d : ℕ) : ℂ)⁻¹ *
        ∑ p : Fin d → Fin N_s,
          (y_noisy p - y_true p) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (⟪latticeFreqND L m, spatialGridPointND L N_s p⟫ : ℂ))) := by
    unfold spatialDFTND
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hL d),
    norm_inv, Complex.norm_natCast]
  have hcard : (Finset.univ : Finset (Fin d → Fin N_s)).card = N_s ^ d := by
    simp [Finset.card_univ, Fintype.card_fin]
  have hsum_le : ‖∑ p : Fin d → Fin N_s,
        (y_noisy p - y_true p) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (⟪latticeFreqND L m, spatialGridPointND L N_s p⟫ : ℂ))‖ ≤
      ((N_s ^ d : ℕ) : ℝ) * ε_x := by
    calc ‖∑ p : Fin d → Fin N_s,
            (y_noisy p - y_true p) *
              Complex.exp (-2 * Real.pi * Complex.I *
                (⟪latticeFreqND L m, spatialGridPointND L N_s p⟫ : ℂ))‖
        ≤ ∑ p : Fin d → Fin N_s,
            ‖(y_noisy p - y_true p) *
              Complex.exp (-2 * Real.pi * Complex.I *
                (⟪latticeFreqND L m, spatialGridPointND L N_s p⟫ : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _p : Fin d → Fin N_s, ε_x := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [norm_mul, norm_exp_neg_two_pi_I_inner, mul_one]
          exact hnoise p
      _ = ((N_s ^ d : ℕ) : ℝ) * ε_x := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hNs_pos : (0 : ℝ) < ((N_s ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hNs d)
  calc L ^ d * (((N_s ^ d : ℕ) : ℝ)⁻¹ *
        ‖∑ p : Fin d → Fin N_s,
          (y_noisy p - y_true p) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (⟪latticeFreqND L m, spatialGridPointND L N_s p⟫ : ℂ))‖)
      ≤ L ^ d * (((N_s ^ d : ℕ) : ℝ)⁻¹ * (((N_s ^ d : ℕ) : ℝ) * ε_x)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNs_pos.le)) (pow_pos hL d).le
    _ = L ^ d * ε_x := by
        field_simp [hNs_pos.ne']

/-- **Exact `d`-Dimensional Discrete Root-of-Unity Orthogonality:**
for every `N_s > 0` and integer frequency vector `r : Fin d → ℤ`,
`((N_s ^ d)⁻¹) ∑_{p : Fin d → Fin N_s} mFourier r (spatialGridTorusNodeND N_s p) =
  if ∀ i, (N_s : ℤ) ∣ r i then 1 else 0`. -/
theorem spatialDFTND_orthogonality {d : ℕ} {N_s : ℕ} (hNs : 0 < N_s) (r : Fin d → ℤ) :
    (((N_s ^ d : ℕ) : ℂ)⁻¹) *
        ∑ p : Fin d → Fin N_s, UnitAddTorus.mFourier r (spatialGridTorusNodeND N_s p) =
      if ∀ i : Fin d, (N_s : ℤ) ∣ r i then 1 else 0 := by
  have hprod : ∑ p : Fin d → Fin N_s, UnitAddTorus.mFourier r (spatialGridTorusNodeND N_s p) =
      ∏ i : Fin d, ∑ j : Fin N_s,
        Complex.exp (Complex.I * (r i : ℂ) * ((dftNode N_s (j : ℕ) : ℝ) : ℂ)) := by
    have hterm : ∀ p : Fin d → Fin N_s,
        UnitAddTorus.mFourier r (spatialGridTorusNodeND N_s p) =
          ∏ i : Fin d,
            Complex.exp (Complex.I * (r i : ℂ) * ((dftNode N_s (p i : ℕ) : ℝ) : ℂ)) := by
      intro p
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, spatialGridTorusNodeND,
        fourier_coe_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      dsimp only [dftNode]
      push_cast
      ring
    simp_rw [hterm]
    exact (Fintype.prod_sum (fun i (j : Fin N_s) =>
      Complex.exp (Complex.I * (r i : ℂ) * ((dftNode N_s (j : ℕ) : ℝ) : ℂ)))).symm
  have hinv_prod : (((N_s ^ d : ℕ) : ℂ)⁻¹) = ∏ _i : Fin d, (N_s : ℂ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow, inv_pow]
  rw [hprod, hinv_prod, ← Finset.prod_mul_distrib]
  have h1d : ∀ i : Fin d,
      (N_s : ℂ)⁻¹ * ∑ j : Fin N_s,
          Complex.exp (Complex.I * (r i : ℂ) * ((dftNode N_s (j : ℕ) : ℝ) : ℂ)) =
        if (N_s : ℤ) ∣ r i then 1 else 0 := fun i => by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      Complex.exp (Complex.I * (r i : ℂ) * ((dftNode N_s j : ℝ) : ℂ))) N_s]
    exact dft_orthogonality hNs (r i)
  simp_rw [h1d]
  by_cases hall : ∀ i : Fin d, (N_s : ℤ) ∣ r i
  · simp [hall]
  · simp only [hall, ite_false]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

end SpatialGridAndDFT

/-!
## Section 2: Torus Pullback Continuity, Shell-Count Lattice Zeta & Exact `d`-Dim Poisson Aliasing
-/

section TorusContinuityAndPoissonAliasing

private theorem int_mem_Ioc_of_coe_unitAddCircle_eq {x y : ℝ}
    (h : (x : UnitAddCircle) = (y : UnitAddCircle)) :
    ∃ k : ℤ, x - y = (k : ℝ) := by
  have h0 : ((x - y : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact h
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
  exact ⟨k, by simpa using hk.symm⟩

/-- **Torus Pullback Continuity for Compactly Supported Continuous Functions:**
if `g : Rd d → ℂ` is continuous and vanishes strictly outside `closedBall 0 R` with `2 * R < L`,
then `τ ↦ g (torusToBoxND (canonBasis d) L τ)` is continuous on `UnitAddTorus (Fin d)`! -/
theorem continuous_comp_torusToBoxND_of_supp_closedBall {d : ℕ} {R L : ℝ}
    (hR : 0 < R) (hRL : 2 * R < L) {g : Rd d → ℂ} (hg_cont : Continuous g)
    (hg_supp : ∀ x : Rd d, R < ‖x‖ → g x = 0) :
    Continuous (fun τ : UnitAddTorus (Fin d) => g (torusToBoxND (canonBasis d) L τ)) := by
  have hL : 0 < L := by linarith only [hR, hRL]
  let q : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun u i => (u i : UnitAddCircle)
  have hq : IsOpenQuotientMap q := by
    change IsOpenQuotientMap (Pi.map (fun _ : Fin d => ((↑·) : ℝ → UnitAddCircle)))
    exact IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  rw [hq.isQuotientMap.continuous_iff]
  rw [continuous_iff_continuousAt]
  intro u₀
  let b0 : Fin d → ℝ := fun _ => (-1 / 2 : ℝ)
  let y₀ : Fin d → ℝ := fun i => (UnitAddTorus.measurableEquivPiIoc b0 (q u₀)).1 i
  have hy₀_mem : ∀ i : Fin d, y₀ i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) := fun i => by
    simpa only [b0, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
      (UnitAddTorus.measurableEquivPiIoc b0 (q u₀)).2 i
  have hy₀_coe : ∀ i : Fin d, (y₀ i : UnitAddCircle) = (u₀ i : UnitAddCircle) := fun i => by
    have hsym := (UnitAddTorus.measurableEquivPiIoc b0).symm_apply_apply (q u₀)
    have hval := congrFun hsym i
    simpa only [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] using hval
  by_cases hseam : ∃ i₀ : Fin d, y₀ i₀ = 1 / 2
  · obtain ⟨i₀, hi₀⟩ := hseam
    let ε : ℝ := (1 / 2 - R / L) / 2
    have hRL_half : R / L < 1 / 2 := by
      rw [div_lt_div_iff₀ hL (by norm_num : (0 : ℝ) < 2)]
      linarith only [hRL]
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith only [hRL_half]
    have hε_lt : ε < 1 / 4 := by
      dsimp only [ε]
      have hRL_pos : 0 < R / L := div_pos hR hL
      linarith only [hRL_pos]
    let U : Set (Fin d → ℝ) := {u | |u i₀ - u₀ i₀| < ε}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_abs.comp ((continuous_apply i₀).sub continuous_const)) continuous_const
    have hu₀_U : u₀ ∈ U := by
      change |u₀ i₀ - u₀ i₀| < ε
      rw [sub_self, abs_zero]
      exact hε_pos
    have hzero_U : ∀ u ∈ U, g (torusToBoxND (canonBasis d) L (q u)) = 0 := fun u hu => by
      let z : ℝ := (UnitAddTorus.measurableEquivPiIoc b0 (q u)).1 i₀
      have hz_mem : z ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
        simpa only [b0, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
          (UnitAddTorus.measurableEquivPiIoc b0 (q u)).2 i₀
      have hz_coe : (z : UnitAddCircle) = (u i₀ : UnitAddCircle) := by
        have hsym := (UnitAddTorus.measurableEquivPiIoc b0).symm_apply_apply (q u)
        simpa only [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] using congrFun hsym i₀
      have hdiff_coe : ((z - y₀ i₀ - (u i₀ - u₀ i₀) : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_sub, hz_coe, hy₀_coe i₀]
        abel
      obtain ⟨k_int, hk_int⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hdiff_coe
      have hk_eq : z = 1 / 2 + (k_int : ℝ) + (u i₀ - u₀ i₀) := by
        have h1 : (k_int : ℝ) = z - y₀ i₀ - (u i₀ - u₀ i₀) := by simpa using hk_int
        linarith only [h1, hi₀]
      have hu_abs : |u i₀ - u₀ i₀| < ε := hu
      have hu_lo : -ε < u i₀ - u₀ i₀ := (abs_lt.mp hu_abs).1
      have hu_hi : u i₀ - u₀ i₀ < ε := (abs_lt.mp hu_abs).2
      have hk_gt : -2 < k_int := by
        by_contra hle
        push Not at hle
        have hcast : (k_int : ℝ) ≤ -2 := by exact_mod_cast hle
        linarith only [hk_eq, hz_mem.1, hu_hi, hε_lt, hcast]
      have hk_lt : k_int < 1 := by
        by_contra hge
        push Not at hge
        have hcast : (1 : ℝ) ≤ (k_int : ℝ) := by exact_mod_cast hge
        linarith only [hk_eq, hz_mem.2, hu_lo, hε_lt, hcast]
      have hz_abs : R / L < |z| := by
        have hcases : k_int = 0 ∨ k_int = -1 := by omega
        rcases hcases with rfl | rfl
        · have hz_gt : R / L < z := by
            dsimp only [ε] at hu_lo
            push_cast at hk_eq
            linarith only [hk_eq, hu_lo, hRL_half]
          have hRL_pos : 0 < R / L := div_pos hR hL
          rw [abs_of_pos (hRL_pos.trans hz_gt)]
          exact hz_gt
        · have hz_lt : z < -(R / L) := by
            dsimp only [ε] at hu_hi
            push_cast at hk_eq
            linarith only [hk_eq, hu_hi, hRL_half]
          have hRL_pos : 0 < R / L := div_pos hR hL
          rw [abs_of_neg (by linarith only [hz_lt, hRL_pos])]
          linarith only [hz_lt]
      have hnorm_gt : R < ‖torusToBoxND (canonBasis d) L (q u)‖ := by
        have hcoord := torusToBoxND_canonBasis_apply L (q u) i₀
        have hcoord_le : |torusToBoxND (canonBasis d) L (q u) i₀| ≤
            ‖torusToBoxND (canonBasis d) L (q u)‖ := by
          simpa only [Real.norm_eq_abs] using
            PiLp.norm_apply_le (torusToBoxND (canonBasis d) L (q u)) i₀
        have hLz : R < |L * z| := by
          rw [abs_mul, abs_of_pos hL]
          exact (div_lt_iff₀' hL).mp hz_abs
        exact hLz.trans_le (by simpa only [hcoord] using hcoord_le)
      exact hg_supp _ hnorm_gt
    have hev : (fun u => g (torusToBoxND (canonBasis d) L (q u))) =ᶠ[𝓝 u₀] (fun _ => (0 : ℂ)) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hu₀_U) hzero_U
    exact continuousAt_const.congr hev.symm
  · push Not at hseam
    have hy₀_lt : ∀ i : Fin d, y₀ i < 1 / 2 := fun i =>
      lt_of_le_of_ne (hy₀_mem i).2 (hseam i)
    have hshift : ∀ i : Fin d, ∃ k : ℤ, u₀ i - y₀ i = (k : ℝ) := fun i =>
      int_mem_Ioc_of_coe_unitAddCircle_eq (hy₀_coe i).symm
    let k : Fin d → ℤ := fun i => (hshift i).choose
    have hk : ∀ i : Fin d, u₀ i - (k i : ℝ) = y₀ i := fun i => by
      have h1 := (hshift i).choose_spec
      linarith only [h1]
    have hopen_set : ∀ i : Fin d, ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, |t - u₀ i| < δ → t - (k i : ℝ) ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ) := fun i => by
      let δ : ℝ := min (y₀ i - (-1 / 2)) (1 / 2 - y₀ i)
      have hδ_pos : 0 < δ := lt_min (by linarith only [(hy₀_mem i).1])
        (by linarith only [hy₀_lt i])
      refine ⟨δ, hδ_pos, fun t ht => ?_⟩
      have hlo : -δ < t - u₀ i := (abs_lt.mp ht).1
      have hhi : t - u₀ i < δ := (abs_lt.mp ht).2
      have hδ1 : δ ≤ y₀ i - (-1 / 2) := min_le_left _ _
      have hδ2 : δ ≤ 1 / 2 - y₀ i := min_le_right _ _
      have hteq : t - (k i : ℝ) = y₀ i + (t - u₀ i) := by linarith only [hk i]
      exact ⟨by linarith only [hteq, hlo, hδ1], by linarith only [hteq, hhi, hδ2]⟩
    let U : Set (Fin d → ℝ) := ⋂ i : Fin d, {u | |u i - u₀ i| < (hopen_set i).choose}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp ((continuous_apply i).sub continuous_const)) continuous_const
    have hu₀_U : u₀ ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]
      exact fun i => (hopen_set i).choose_spec.1
    let f_loc : (Fin d → ℝ) → Rd d := fun u =>
      WithLp.toLp 2 (fun i : Fin d => L * (u i - (k i : ℝ)))
    have hf_loc_cont : Continuous f_loc :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        continuous_const.mul ((continuous_apply i).sub continuous_const))
    have heq_U : ∀ u ∈ U, torusToBoxND (canonBasis d) L (q u) = f_loc u := fun u hu => by
      have hu_mem : ∀ i : Fin d, u i - (k i : ℝ) ∈ Set.Ioc (b0 i) (b0 i + 1) := fun i => by
        have hui : |u i - u₀ i| < (hopen_set i).choose := Set.mem_iInter.mp hu i
        simpa only [b0, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
          (hopen_set i).choose_spec.2 (u i) hui
      let sub_u : {x : Fin d → ℝ // ∀ i, x i ∈ Set.Ioc (b0 i) (b0 i + 1)} :=
        ⟨fun i => u i - (k i : ℝ), hu_mem⟩
      have hq_eq : q u = (UnitAddTorus.measurableEquivPiIoc b0).symm sub_u := by
        ext i
        simp only [q, UnitAddTorus.coe_symm_measurableEquivPiIoc_apply, sub_u]
        have hsub : ((u i - (k i : ℝ) : ℝ) : UnitAddCircle) = (u i : UnitAddCircle) := by
          rw [AddCircle.coe_sub]
          have hk0 : ((k i : ℝ) : UnitAddCircle) = 0 := by
            rw [AddCircle.coe_eq_zero_iff]
            exact ⟨k i, by simp⟩
          rw [hk0, sub_zero]
        exact hsub.symm
      have hequiv : UnitAddTorus.measurableEquivPiIoc b0 (q u) = sub_u := by
        rw [hq_eq, MeasurableEquiv.apply_symm_apply]
      ext i
      rw [torusToBoxND_canonBasis_apply L (q u) i, hequiv]
    have hev : (fun u => g (torusToBoxND (canonBasis d) L (q u))) =ᶠ[𝓝 u₀]
        (fun u => g (f_loc u)) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hu₀_U) fun u hu => by dsimp only; rw [heq_U u hu]
    exact (hg_cont.comp hf_loc_cont).continuousAt.congr hev.symm

/-- Concrete `C(UnitAddTorus (Fin d), ℂ)` lift of any continuous compactly supported function
`g : Rd d → ℂ` vanishing outside `closedBall 0 R` (`2 * R < L`). -/
def torusContinuousOfCompactSupp {d : ℕ} {R L : ℝ} (hR : 0 < R) (hRL : 2 * R < L)
    {g : Rd d → ℂ} (hg_cont : Continuous g) (hg_supp : ∀ x : Rd d, R < ‖x‖ → g x = 0) :
    C(UnitAddTorus (Fin d), ℂ) :=
  ⟨fun τ => g (torusToBoxND (canonBasis d) L τ),
    continuous_comp_torusToBoxND_of_supp_closedBall hR hRL hg_cont hg_supp⟩

/-- **Exact Fourier Coefficient Identity for `torusContinuousOfCompactSupp`:**
`mFourierCoeff (torusContinuousOfCompactSupp ...) m = L⁻ᵈ 𝓕 g (m / L)`. -/
theorem mFourierCoeff_torusContinuousOfCompactSupp {d : ℕ} {R L : ℝ}
    (hR : 0 < R) (hRL : 2 * R < L) {g : Rd d → ℂ} (hg_cont : Continuous g)
    (hg_supp : ∀ x : Rd d, R < ‖x‖ → g x = 0) (m : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusContinuousOfCompactSupp hR hRL hg_cont hg_supp) m =
      ((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L m) := by
  have hL : 0 < L := by linarith only [hR, hRL]
  unfold UnitAddTorus.mFourierCoeff torusContinuousOfCompactSupp
  dsimp only [ContinuousMap.coe_mk]
  have h1 : ∫ τ, UnitAddTorus.mFourier (-m) τ • g (torusToBoxND (canonBasis d) L τ)
        ∂(torusMeasureND d) =
      ∫ τ, Complex.exp (((-2 * Real.pi *
          ⟪torusToBoxND (canonBasis d) L τ, latticeFreqND L m⟫ : ℝ) : ℂ) * Complex.I) *
        g (torusToBoxND (canonBasis d) L τ) ∂(torusMeasureND d) := by
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    dsimp only
    rw [smul_eq_mul, mFourier_neg_eq_exp_neg_inner_torusToBoxND hL m τ]
  change ∫ τ, UnitAddTorus.mFourier (-m) τ • g (torusToBoxND (canonBasis d) L τ)
      ∂(torusMeasureND d) = _
  rw [h1]
  let f_box : Rd d → ℂ := fun x =>
    Complex.exp (((-2 * Real.pi * ⟪x, latticeFreqND L m⟫ : ℝ) : ℂ) * Complex.I) * g x
  have hf_cont : Continuous f_box :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)).mul
      hg_cont
  have hpull := integral_torusToBoxND (canonBasis d) hL hf_cont.aestronglyMeasurable.restrict
  change ∫ τ, f_box (torusToBoxND (canonBasis d) L τ) ∂(torusMeasureND d) = _
  rw [hpull, Complex.real_smul, Complex.ofReal_inv]
  congr 1
  rw [Real.fourier_eq]
  have hsub : closedBall (0 : Rd d) R ⊆ boxSetND (canonBasis d) L :=
    closedBall_subset_boxSetND hRL (canonBasis d)
  have hzero_out : ∀ x : Rd d, x ∉ boxSetND (canonBasis d) L → f_box x = 0 := fun x hx => by
    have hR_lt : R < ‖x‖ := by
      by_contra hle
      push Not at hle
      exact hx (hsub (by simpa [Metric.mem_closedBall, dist_zero_right] using hle))
    dsimp only [f_box]
    rw [hg_supp x hR_lt, mul_zero]
  have hset_eq : ∫ x in boxSetND (canonBasis d) L, f_box x = ∫ x, f_box x := by
    rw [← integral_indicator (measurableSet_boxSetND (canonBasis d) L)]
    congr 1; ext x
    by_cases hx : x ∈ boxSetND (canonBasis d) L
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hzero_out x hx]
  rw [hset_eq]
  congr 1; ext x
  dsimp only [f_box]
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  congr 2
  push_cast
  ring

/-- **Elementary `tsum` Cauchy–Schwarz Inequality over Any Index Type `α`:**
for nonneg `a, b : α → ℝ` with `Summable (a ^ 2)` and `Summable (b ^ 2)`, `a * b` is summable and
`∑' x, a x * b x ≤ √(∑' x, a x ^ 2) * √(∑' x, b x ^ 2)`. -/
theorem tsum_mul_le_sqrt_mul_sqrt_of_nonneg {α : Type*} {a b : α → ℝ}
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (ha : Summable (fun x => a x ^ 2)) (hb : Summable (fun x => b x ^ 2)) :
    Summable (fun x => a x * b x) ∧
      ∑' x, a x * b x ≤ Real.sqrt (∑' x, a x ^ 2) * Real.sqrt (∑' x, b x ^ 2) := by
  have hab_sum : Summable (fun x => a x * b x) := by
    refine Summable.of_nonneg_of_le (fun x => mul_nonneg (ha0 x) (hb0 x)) (fun x => ?_)
      ((ha.add hb).mul_left (1 / 2 : ℝ))
    have hsq : 0 ≤ (a x - b x) ^ 2 := sq_nonneg _
    nlinarith only [hsq]
  refine ⟨hab_sum, ?_⟩
  let A : ℝ := Real.sqrt (∑' x, a x ^ 2)
  let B : ℝ := Real.sqrt (∑' x, b x ^ 2)
  have hAsq : ∑' x, a x ^ 2 = A ^ 2 :=
    (Real.sq_sqrt (tsum_nonneg fun x => sq_nonneg (a x))).symm
  have hBsq : ∑' x, b x ^ 2 = B ^ 2 :=
    (Real.sq_sqrt (tsum_nonneg fun x => sq_nonneg (b x))).symm
  by_cases hA : A = 0
  · have hA0 : ∑' x, a x ^ 2 = 0 := by rw [hAsq, hA, zero_pow two_ne_zero]
    have ha_zero : ∀ x, a x = 0 := fun x => by
      have hx_le : a x ^ 2 ≤ ∑' y, a y ^ 2 := ha.le_tsum x (fun y _ => sq_nonneg _)
      have hx0 : a x ^ 2 = 0 := le_antisymm (hx_le.trans_eq hA0) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hx0
    have hprod0 : (fun x => a x * b x) = fun _ => (0 : ℝ) := by ext x; simp [ha_zero x]
    rw [hprod0, tsum_zero]
    positivity
  · by_cases hB : B = 0
    · have hB0 : ∑' x, b x ^ 2 = 0 := by rw [hBsq, hB, zero_pow two_ne_zero]
      have hb_zero : ∀ x, b x = 0 := fun x => by
        have hx_le : b x ^ 2 ≤ ∑' y, b y ^ 2 := hb.le_tsum x (fun y _ => sq_nonneg _)
        have hx0 : b x ^ 2 = 0 := le_antisymm (hx_le.trans_eq hB0) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hx0
      have hprod0 : (fun x => a x * b x) = fun _ => (0 : ℝ) := by ext x; simp [hb_zero x]
      rw [hprod0, tsum_zero]
      positivity
    · have hA_pos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA)
      have hB_pos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB)
      let t : ℝ := B / A
      have ht_pos : 0 < t := div_pos hB_pos hA_pos
      have hpt : ∀ x, a x * b x ≤ (1 / 2 : ℝ) * (t * a x ^ 2 + t⁻¹ * b x ^ 2) := fun x => by
        have hsq : 0 ≤ (t * a x - b x) ^ 2 := sq_nonneg _
        have h1 : 2 * t * (a x * b x) ≤ t ^ 2 * a x ^ 2 + b x ^ 2 := by nlinarith only [hsq]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * t)⁻¹)
        have hlhs : (2 * t)⁻¹ * (2 * t * (a x * b x)) = a x * b x := by
          field_simp [ht_pos.ne']
        have hrhs : (2 * t)⁻¹ * (t ^ 2 * a x ^ 2 + b x ^ 2) =
            (1 / 2 : ℝ) * (t * a x ^ 2 + t⁻¹ * b x ^ 2) := by
          field_simp [ht_pos.ne']
        rwa [hlhs, hrhs] at h2
      have hsum_rhs : Summable (fun x => (1 / 2 : ℝ) * (t * a x ^ 2 + t⁻¹ * b x ^ 2)) :=
        ((ha.mul_left t).add (hb.mul_left t⁻¹)).mul_left (1 / 2 : ℝ)
      calc ∑' x, a x * b x
          ≤ ∑' x, (1 / 2 : ℝ) * (t * a x ^ 2 + t⁻¹ * b x ^ 2) :=
            hab_sum.tsum_le_tsum hpt hsum_rhs
        _ = (1 / 2 : ℝ) * (t * ∑' x, a x ^ 2 + t⁻¹ * ∑' x, b x ^ 2) := by
            rw [tsum_mul_left, (ha.mul_left t).tsum_add (hb.mul_left t⁻¹),
              tsum_mul_left, tsum_mul_left]
        _ = (1 / 2 : ℝ) * ((B / A) * A ^ 2 + (B / A)⁻¹ * B ^ 2) := by rw [hAsq, hBsq]
        _ = A * B := by field_simp [hA_pos.ne', hB_pos.ne']; ring

/-- Discrete `ℓ^∞` lattice norm `max_i |k_i| : ℕ` on `Fin d → ℤ`. -/
def latticeSupNorm {d : ℕ} (k : Fin d → ℤ) : ℕ :=
  Finset.univ.sup (fun i => (k i).natAbs)

theorem latticeSupNorm_eq_zero_iff {d : ℕ} (k : Fin d → ℤ) :
    latticeSupNorm k = 0 ↔ k = 0 := by
  constructor
  · intro h
    ext i
    have hle : (k i).natAbs ≤ 0 := by
      rw [← h]
      exact Finset.le_sup (f := fun j => (k j).natAbs) (Finset.mem_univ i)
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
  · rintro rfl
    simp [latticeSupNorm]

theorem natAbs_le_latticeSupNorm {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    (k i).natAbs ≤ latticeSupNorm k :=
  Finset.le_sup (f := fun j => (k j).natAbs) (Finset.mem_univ i)

theorem exists_natAbs_eq_latticeSupNorm {d : ℕ} (hd : 1 ≤ d) (k : Fin d → ℤ) :
    ∃ i : Fin d, (k i).natAbs = latticeSupNorm k := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j => (k j).natAbs)
  exact ⟨i, hi.symm⟩

/-- Shell cardinality bound: `{k : Fin d → ℤ | latticeSupNorm k = r}` has at most
`2 * d * (2 * r + 1) ^ (d - 1)` points (`r ≥ 1`, `d ≥ 1`). -/
private theorem card_latticeShell_le {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 1 ≤ r) :
    ((latticeCubeND d r).filter (fun k => latticeSupNorm k = r)).card ≤
      2 * d * (2 * r + 1) ^ (d - 1) := by
  let shell := (latticeCubeND d r).filter (fun k => latticeSupNorm k = r)
  let face (i : Fin d) : Finset (Fin d → ℤ) :=
    (latticeCubeND d r).filter (fun k => (k i).natAbs = r)
  have hsub : shell ⊆ Finset.univ.biUnion face := fun k hk => by
    rw [Finset.mem_filter] at hk
    obtain ⟨i, hi⟩ := exists_natAbs_eq_latticeSupNorm hd k
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hk.1, hi.trans hk.2⟩⟩
  have hface_card : ∀ i : Fin d, (face i).card ≤ 2 * (2 * r + 1) ^ (d - 1) := fun i => by
    let S_sgn : Finset ℤ := {(r : ℤ), -(r : ℤ)}
    let S_rest : Finset ({j : Fin d // j ≠ i} → ℤ) :=
      Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) (r : ℤ)
    let rebuild : ℤ × ({j : Fin d // j ≠ i} → ℤ) → (Fin d → ℤ) := fun p j =>
      if h : j = i then p.1 else p.2 ⟨j, h⟩
    have hcov : face i ⊆ (S_sgn ×ˢ S_rest).image rebuild := fun k hk => by
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_image]
      refine ⟨(k i, fun j => k j.1), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · have habs : k i = (r : ℤ) ∨ k i = -(r : ℤ) := Int.natAbs_eq_iff.mp hk.2
        rcases habs with h1 | h2
        · simp [S_sgn, h1]
        · simp [S_sgn, h2]
      · rw [Fintype.mem_piFinset]
        intro j
        have hmem := (mem_latticeCubeND.mp hk.1) j.1
        exact Finset.mem_Icc.mpr hmem
      · ext j
        dsimp only [rebuild]
        by_cases hj : j = i
        · simp [hj]
        · simp [hj]
    have hle1 : (face i).card ≤ (S_sgn ×ˢ S_rest).card :=
      (Finset.card_le_card hcov).trans Finset.card_image_le
    have hS_sgn : S_sgn.card ≤ 2 := Finset.card_le_two
    have hIcc : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
      rw [Int.card_Icc]; omega
    have hcard_sub : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hS_rest : S_rest.card = (2 * r + 1) ^ (d - 1) := by
      dsimp only [S_rest]
      rw [Fintype.card_piFinset, Finset.prod_const, hIcc, Finset.card_univ, hcard_sub]
    rw [Finset.card_product, hS_rest] at hle1
    exact hle1.trans (Nat.mul_le_mul_right _ hS_sgn)
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ i : Fin d, (face i).card ≤ ∑ _i : Fin d, 2 * (2 * r + 1) ^ (d - 1) :=
    Finset.sum_le_sum fun i _ => hface_card i
  have h3 : (∑ _i : Fin d, 2 * (2 * r + 1) ^ (d - 1)) = 2 * d * (2 * r + 1) ^ (d - 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  exact h1.trans (h2.trans_eq h3)

/-- **Explicit Lattice Zeta Constant for Real Exponents `β > d / 2`:**
`Z_d(2 β) := 2 d · 3^{d - 1} · ∑'_{r : ℕ} (r + 1)^{-(2 β - d + 1)}`. -/
def latticeZetaConst (d : ℕ) (β : ℝ) : ℝ :=
  2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) *
    ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) ^ (-(2 * β - (d : ℝ) + 1))

theorem latticeZetaConst_nonneg (d : ℕ) (β : ℝ) : 0 ≤ latticeZetaConst d β := by
  unfold latticeZetaConst
  refine mul_nonneg (by positivity) (tsum_nonneg fun r => by positivity)

/-- **Explicit Real-Exponent Shell-Count Lattice Zeta Summability (`∀ β > d / 2`):**
for EVERY `d ≥ 1` and EVERY real `β > d / 2`, the `ℓ^∞` lattice zeta series converges and is
explicitly bounded by `latticeZetaConst d β`! -/
theorem summable_latticeSupNorm_rpow_neg {d : ℕ} (hd : 1 ≤ d) {β : ℝ}
    (hβ : (d : ℝ) / 2 < β) :
    Summable (fun k : Fin d → ℤ =>
        if k = 0 then (0 : ℝ) else ((latticeSupNorm k : ℝ) ^ (-(2 * β)))) ∧
      (∑' k : Fin d → ℤ,
        if k = 0 then (0 : ℝ) else ((latticeSupNorm k : ℝ) ^ (-(2 * β)))) ≤
        latticeZetaConst d β := by
  let p : ℝ := 2 * β - (d : ℝ) + 1
  have hp_gt1 : 1 < p := by dsimp only [p]; linarith only [hβ]
  have hp_sum : Summable (fun r : ℕ => ((r + 1 : ℕ) : ℝ) ^ (-p)) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp_gt1
    have h1 := (summable_nat_add_iff 1).mpr h0
    refine h1.congr fun r => ?_
    rw [← Real.rpow_neg (Nat.cast_nonneg (r + 1))]
  let f : (Fin d → ℤ) → ℝ := fun k =>
    if k = 0 then (0 : ℝ) else ((latticeSupNorm k : ℝ) ^ (-(2 * β)))
  have hf_nn : ∀ k, 0 ≤ f k := fun k => by
    dsimp only [f]; split_ifs <;> positivity
  have hfin_le : ∀ F : Finset (Fin d → ℤ), ∑ k ∈ F, f k ≤ latticeZetaConst d β := fun F => by
    let R_max : ℕ := F.sup latticeSupNorm
    have hF_sub : F ⊆ latticeCubeND d R_max := fun k hk => by
      rw [mem_latticeCubeND]
      intro i
      have h1 : (k i).natAbs ≤ R_max :=
        (natAbs_le_latticeSupNorm k i).trans (Finset.le_sup (f := latticeSupNorm) hk)
      omega
    have hle_cube : ∑ k ∈ F, f k ≤ ∑ k ∈ latticeCubeND d R_max, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun k _ _ => hf_nn k
    let shell (r : ℕ) : Finset (Fin d → ℤ) :=
      (latticeCubeND d R_max).filter (fun k => latticeSupNorm k = r)
    have hpart : ∑ k ∈ latticeCubeND d R_max, f k =
        ∑ r ∈ Finset.range (R_max + 1), ∑ k ∈ shell r, f k := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := latticeSupNorm)
        (t := Finset.range (R_max + 1)) (fun k hk => ?_)]
      rw [Finset.mem_range, Nat.lt_succ_iff]
      refine Finset.sup_le fun i _ => ?_
      have hmem := (mem_latticeCubeND.mp hk) i
      omega
    have hshell0 : ∑ k ∈ shell 0, f k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk0 : k = 0 := (latticeSupNorm_eq_zero_iff k).mp (Finset.mem_filter.mp hk).2
      simp [f, hk0]
    have hpart2 : ∑ r ∈ Finset.range (R_max + 1), ∑ k ∈ shell r, f k =
        ∑ r ∈ Finset.range R_max, ∑ k ∈ shell (r + 1), f k := by
      rw [Finset.sum_range_succ', hshell0, add_zero]
    have hshell_le : ∀ r ∈ Finset.range R_max,
        ∑ k ∈ shell (r + 1), f k ≤
          2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * ((r + 1 : ℕ) : ℝ) ^ (-p) := fun r hr => by
      have hr_le : r + 1 ≤ R_max := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
      have hsh_sub : shell (r + 1) ⊆
          (latticeCubeND d (r + 1)).filter (fun k => latticeSupNorm k = r + 1) := fun k hk => by
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨mem_latticeCubeND.mpr fun i => ?_, hk.2⟩
        have hi : (k i).natAbs ≤ r + 1 := (natAbs_le_latticeSupNorm k i).trans_eq hk.2
        omega
      have hcard_sh : (shell (r + 1)).card ≤ 2 * d * (2 * (r + 1) + 1) ^ (d - 1) :=
        (Finset.card_le_card hsh_sub).trans (card_latticeShell_le hd (Nat.succ_pos r))
      have h3r : 2 * (r + 1) + 1 ≤ 3 * (r + 1) := by omega
      have hcard_3 : ((shell (r + 1)).card : ℝ) ≤
          2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * ((r + 1 : ℕ) : ℝ) ^ (d - 1) := by
        have hnat : (shell (r + 1)).card ≤ 2 * d * (3 * (r + 1)) ^ (d - 1) :=
          hcard_sh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3r _))
        have hcast : ((shell (r + 1)).card : ℝ) ≤
            ((2 * d * (3 * (r + 1)) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        calc ((shell (r + 1)).card : ℝ)
            ≤ ((2 * d * (3 * (r + 1)) ^ (d - 1) : ℕ) : ℝ) := hcast
          _ = 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * ((r + 1 : ℕ) : ℝ) ^ (d - 1) := by
              push_cast; rw [mul_pow]; ring
      have hsum_eq : ∑ k ∈ shell (r + 1), f k =
          ((shell (r + 1)).card : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (-(2 * β)) := by
        have hval : ∀ k ∈ shell (r + 1), f k = ((r + 1 : ℕ) : ℝ) ^ (-(2 * β)) := fun k hk => by
          have hk_norm : latticeSupNorm k = r + 1 := (Finset.mem_filter.mp hk).2
          have hk_ne : k ≠ 0 := by
            intro h0
            have := (latticeSupNorm_eq_zero_iff k).mpr h0
            omega
          simp [f, hk_ne, hk_norm]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
      have hpow_comb : ((r + 1 : ℕ) : ℝ) ^ (d - 1) * ((r + 1 : ℕ) : ℝ) ^ (-(2 * β)) =
          ((r + 1 : ℕ) : ℝ) ^ (-p) := by
        rw [← Real.rpow_natCast ((r + 1 : ℕ) : ℝ) (d - 1), ← Real.rpow_add hr1_pos]
        congr 1
        have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub hd, Nat.cast_one]
        dsimp only [p]
        linarith only [hd1]
      calc ∑ k ∈ shell (r + 1), f k
          = ((shell (r + 1)).card : ℝ) * ((r + 1 : ℕ) : ℝ) ^ (-(2 * β)) := hsum_eq
        _ ≤ (2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * ((r + 1 : ℕ) : ℝ) ^ (d - 1)) *
              ((r + 1 : ℕ) : ℝ) ^ (-(2 * β)) :=
            mul_le_mul_of_nonneg_right hcard_3 (by positivity)
        _ = 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) *
              (((r + 1 : ℕ) : ℝ) ^ (d - 1) * ((r + 1 : ℕ) : ℝ) ^ (-(2 * β))) := by ring
        _ = 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * ((r + 1 : ℕ) : ℝ) ^ (-p) := by rw [hpow_comb]
    have hsum_bound : ∑ r ∈ Finset.range R_max, ∑ k ∈ shell (r + 1), f k ≤
        latticeZetaConst d β := by
      calc ∑ r ∈ Finset.range R_max, ∑ k ∈ shell (r + 1), f k
          ≤ ∑ r ∈ Finset.range R_max,
              2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * ((r + 1 : ℕ) : ℝ) ^ (-p) :=
            Finset.sum_le_sum hshell_le
        _ = 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) *
              ∑ r ∈ Finset.range R_max, ((r + 1 : ℕ) : ℝ) ^ (-p) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * (d : ℝ) * (3 : ℝ) ^ (d - 1) * ∑' r : ℕ, ((r + 1 : ℕ) : ℝ) ^ (-p) :=
            mul_le_mul_of_nonneg_left
              (hp_sum.sum_le_tsum (Finset.range R_max) (fun r _ => by positivity)) (by positivity)
        _ = latticeZetaConst d β := rfl
    exact hle_cube.trans (by rw [hpart, hpart2]; exact hsum_bound)
  have hf_sum : Summable f := summable_of_sum_le hf_nn hfin_le
  exact ⟨hf_sum, hf_sum.tsum_le_of_sum_le hfin_le⟩

/-- Any function with finite periodic `H^β(Q_L)` Sobolev energy for `β > d / 2` has absolutely
summable Fourier coefficients `L⁻ᵈ 𝓕 g (m / L)`. -/
theorem summable_fourier_of_sobolev_gt_half_dim {d : ℕ} (hd : 1 ≤ d) {L β : ℝ}
    (hL : 0 < L) (hβ : (d : ℝ) / 2 < β) (F : Rd d → ℂ)
    (hsob : Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) * ‖((L ^ d : ℝ) : ℂ)⁻¹ * F (latticeFreqND L m)‖ ^ 2)) :
    Summable (fun m : Fin d → ℤ => ((L ^ d : ℝ) : ℂ)⁻¹ * F (latticeFreqND L m)) := by
  have hβ_pos : 0 < β := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    linarith only [hβ, hd_pos]
  let a : (Fin d → ℤ) → ℝ := fun m =>
    if m = 0 then 0 else ‖latticeFreqND L m‖ ^ (-β)
  let b : (Fin d → ℤ) → ℝ := fun m =>
    if m = 0 then 0 else
      ‖latticeFreqND L m‖ ^ β * ‖((L ^ d : ℝ) : ℂ)⁻¹ * F (latticeFreqND L m)‖
  have ha_sq : Summable (fun m => a m ^ 2) := by
    obtain ⟨hzeta_sum, _⟩ := summable_latticeSupNorm_rpow_neg hd hβ
    refine Summable.of_nonneg_of_le (fun m => sq_nonneg _) (fun m => ?_)
      (hzeta_sum.mul_left (L ^ (2 * β)))
    by_cases hm : m = 0
    · simp [a, hm]
    · simp only [a, hm, ite_false]
      have hsup_pos : (0 : ℝ) < (latticeSupNorm m : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => hm ((latticeSupNorm_eq_zero_iff m).mp h0))
      obtain ⟨i, hi⟩ := exists_natAbs_eq_latticeSupNorm hd m
      have hcoord : (latticeSupNorm m : ℝ) / L ≤ ‖latticeFreqND L m‖ := by
        have h1 := abs_coord_div_le_norm_latticeFreqND L m i
        have h2 : |(m i : ℝ) / L| = (latticeSupNorm m : ℝ) / L := by
          rw [abs_div, abs_of_pos hL, ← Int.cast_abs, Int.abs_eq_natAbs, hi]
          rfl
        rwa [h2] at h1
      have hnorm_pos : 0 < ‖latticeFreqND L m‖ := lt_of_lt_of_le (div_pos hsup_pos hL) hcoord
      have hsq_eq : (‖latticeFreqND L m‖ ^ (-β)) ^ 2 = ‖latticeFreqND L m‖ ^ (-(2 * β)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnorm_pos.le]
        congr 1; push_cast; ring
      rw [hsq_eq]
      have hle_rpow : ‖latticeFreqND L m‖ ^ (-(2 * β)) ≤
          ((latticeSupNorm m : ℝ) / L) ^ (-(2 * β)) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hsup_pos hL) hcoord (by linarith only [hβ_pos])
      have hdiv_rpow : ((latticeSupNorm m : ℝ) / L) ^ (-(2 * β)) =
          L ^ (2 * β) * (latticeSupNorm m : ℝ) ^ (-(2 * β)) := by
        rw [Real.div_rpow hsup_pos.le hL.le, Real.rpow_neg hL.le, div_inv_eq_mul, mul_comm]
      exact hle_rpow.trans_eq hdiv_rpow
  have hb_sq : Summable (fun m => b m ^ 2) := by
    refine Summable.of_nonneg_of_le (fun m => sq_nonneg _) (fun m => ?_) hsob
    by_cases hm : m = 0
    · simp only [b, hm, ite_true, zero_pow two_ne_zero]
      positivity
    · simp only [b, hm, ite_false, mul_pow]
      have hsq_eq : (‖latticeFreqND L m‖ ^ β) ^ 2 = ‖latticeFreqND L m‖ ^ (2 * β) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      rw [hsq_eq]
  have hab := (tsum_mul_le_sqrt_mul_sqrt_of_nonneg
    (fun m => by dsimp only [a]; split_ifs <;> positivity)
    (fun m => by dsimp only [b]; split_ifs <;> positivity) ha_sq hb_sq).1
  have hnorm_sum : Summable (fun m : Fin d → ℤ =>
      ‖((L ^ d : ℝ) : ℂ)⁻¹ * F (latticeFreqND L m)‖) := by
    have hdiff : ∀ m : Fin d → ℤ, m ≠ 0 →
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * F (latticeFreqND L m)‖ = a m * b m := fun m hm => by
      simp only [a, b, hm, ite_false]
      have hsup_pos : (0 : ℝ) < (latticeSupNorm m : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => hm ((latticeSupNorm_eq_zero_iff m).mp h0))
      obtain ⟨i, hi⟩ := exists_natAbs_eq_latticeSupNorm hd m
      have hnorm_pos : 0 < ‖latticeFreqND L m‖ := by
        have h1 := abs_coord_div_le_norm_latticeFreqND L m i
        have h2 : |(m i : ℝ) / L| = (latticeSupNorm m : ℝ) / L := by
          rw [abs_div, abs_of_pos hL, ← Int.cast_abs, Int.abs_eq_natAbs, hi]; rfl
        exact lt_of_lt_of_le (div_pos hsup_pos hL) (h2 ▸ h1)
      rw [← mul_assoc, ← Real.rpow_add hnorm_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    have h0_sum : Summable (fun m : Fin d → ℤ =>
        if m = 0 then ‖((L ^ d : ℝ) : ℂ)⁻¹ * F (latticeFreqND L 0)‖ else 0) :=
      (hasSum_ite_eq 0 _).summable
    refine (hab.add h0_sum).congr fun m => ?_
    by_cases hm : m = 0
    · subst hm; simp [a, b]
    · simp only [hm, ite_false, add_zero]
      exact (hdiff m hm).symm
  exact Summable.of_norm hnorm_sum

/-- **EXACT `d`-DIMENSIONAL PERIODIC POISSON ALIASING IDENTITY:**
for every continuous compactly supported function `g : Rd d → ℂ` vanishing outside `closedBall 0 R`
(`2 * R < L`) with finite periodic `H^β(Q_L)` energy (`β > d / 2`), and every grid resolution
`N_s ≥ 1`, the pure finite-sum spatial DFT of `g` at every mode `m` equals the exact Poisson
aliasing sum of `𝓕 g (n / L)` over all modes `n ≡ m (mod N_s)`! -/
theorem hasSum_spatialDFTND_aliasing {d : ℕ} (hd : 1 ≤ d) {R L β : ℝ}
    (hR : 0 < R) (hRL : 2 * R < L) (hβ : (d : ℝ) / 2 < β)
    {g : Rd d → ℂ} (hg_cont : Continuous g) (hg_supp : ∀ x : Rd d, R < ‖x‖ → g x = 0)
    (hsob : Summable (fun n : Fin d → ℤ =>
      ‖latticeFreqND L n‖ ^ (2 * β) * ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L n)‖ ^ 2))
    {N_s : ℕ} (hNs : 0 < N_s) (m : Fin d → ℤ) :
    HasSum
      (fun n : Fin d → ℤ =>
        if ∀ i : Fin d, (N_s : ℤ) ∣ (n i - m i) then 𝓕 g (latticeFreqND L n) else 0)
      (spatialDFTND L N_s (fun p => g (spatialGridPointND L N_s p)) m) := by
  have hL : 0 < L := by linarith only [hR, hRL]
  let G : C(UnitAddTorus (Fin d), ℂ) := torusContinuousOfCompactSupp hR hRL hg_cont hg_supp
  have hcoeff : ∀ n : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff G n = ((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L n) :=
    mFourierCoeff_torusContinuousOfCompactSupp hR hRL hg_cont hg_supp
  have hsumG : Summable (UnitAddTorus.mFourierCoeff G) :=
    (summable_fourier_of_sobolev_gt_half_dim hd hL hβ (𝓕 g) hsob).congr fun n => (hcoeff n).symm
  have hp_sum : ∀ p ∈ (Finset.univ : Finset (Fin d → Fin N_s)),
      HasSum (fun n : Fin d → ℤ =>
        (((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L n)) *
          UnitAddTorus.mFourier n (spatialGridTorusNodeND N_s p) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (⟪latticeFreqND L m, spatialGridPointND L N_s p⟫ : ℂ)))
        (g (spatialGridPointND L N_s p) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (⟪latticeFreqND L m, spatialGridPointND L N_s p⟫ : ℂ))) := fun p _ => by
    have h0 := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsumG
      (spatialGridTorusNodeND N_s p)
    have h1 : HasSum (fun n : Fin d → ℤ =>
        (((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L n)) *
          UnitAddTorus.mFourier n (spatialGridTorusNodeND N_s p))
        (g (spatialGridPointND L N_s p)) := by
      refine h0.congr_fun fun n => ?_
      rw [hcoeff n, smul_eq_mul]
    exact h1.mul_right _
  have htot := ((hasSum_sum hp_sum).mul_left (((N_s ^ d : ℕ) : ℂ)⁻¹)).mul_left ((L ^ d : ℝ) : ℂ)
  refine htot.congr_fun fun n => ?_
  have hfact : ((L ^ d : ℝ) : ℂ) * (((N_s ^ d : ℕ) : ℂ)⁻¹ *
      ∑ p : Fin d → Fin N_s,
        (((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L n)) *
          UnitAddTorus.mFourier n (spatialGridTorusNodeND N_s p) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (⟪latticeFreqND L m, spatialGridPointND L N_s p⟫ : ℂ))) =
      𝓕 g (latticeFreqND L n) *
        ((((N_s ^ d : ℕ) : ℂ)⁻¹) *
          ∑ p : Fin d → Fin N_s, UnitAddTorus.mFourier (n - m) (spatialGridTorusNodeND N_s p)) := by
    have hterm : ∀ p : Fin d → Fin N_s,
        (((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L n)) *
          UnitAddTorus.mFourier n (spatialGridTorusNodeND N_s p) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (⟪latticeFreqND L m, spatialGridPointND L N_s p⟫ : ℂ)) =
        (((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L n)) *
          UnitAddTorus.mFourier (n - m) (spatialGridTorusNodeND N_s p) := fun p => by
      rw [exp_neg_inner_spatialGridPointND_eq_mFourier hL N_s m p, mul_assoc]
      congr 1
      have hmul : UnitAddTorus.mFourier n (spatialGridTorusNodeND N_s p) *
          UnitAddTorus.mFourier (-m) (spatialGridTorusNodeND N_s p) =
          UnitAddTorus.mFourier (n + (-m)) (spatialGridTorusNodeND N_s p) := by
        simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← fourier_add]
        rfl
      rw [hmul, ← sub_eq_add_neg]
    have hLd_ne : ((L ^ d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hL d).ne'
    rw [Finset.sum_congr rfl (fun p _ => hterm p), ← Finset.mul_sum]
    field_simp [hLd_ne]
  rw [hfact, spatialDFTND_orthogonality hNs (n - m)]
  simp only [Pi.sub_apply]
  split_ifs <;> simp

/-- **Explicit `d`-Dimensional Spatial-DFT Aliasing Constant (`∀ β > d / 2`):**
`C_alias(d, β) := 2^β · √(latticeZetaConst d β)`. -/
def spatialDFTAliasingConstND (d : ℕ) (β : ℝ) : ℝ :=
  (2 : ℝ) ^ β * Real.sqrt (latticeZetaConst d β)

theorem spatialDFTAliasingConstND_nonneg (d : ℕ) (β : ℝ) :
    0 ≤ spatialDFTAliasingConstND d β := by
  unfold spatialDFTAliasingConstND
  positivity

/-- **QUANTITATIVE `d`-DIM SPATIAL-DFT ALIASING + SENSOR-NOISE LAW (`∀ d ≥ 1`, `∀ β > d/2`):**
for EVERY continuous compactly supported `g` vanishing outside `closedBall 0 R` (`2 R < L`) with
periodic `H^β(Q_L)` energy `≤ S_meas²`, EVERY spatial grid `N_s ≥ 2 K_s + 1`, EVERY completely
arbitrary noisy spatial sensor array `y_noisy : (Fin d → Fin N_s) → ℂ` with pointwise error `≤ ε_x`,
and EVERY target frequency mode `m ∈ latticeCubeND d K_s`:
`‖spatialDFTND L N_s y_noisy m - 𝓕 g (m / L)‖ ≤
  spatialDFTAliasingConstND d β * L ^ (β + d / 2) * S_meas / N_s ^ β + L ^ d * ε_x`! -/
theorem norm_spatialDFTND_sub_fourier_le {d : ℕ} (hd : 1 ≤ d) {R L β S_meas ε_x : ℝ}
    (hR : 0 < R) (hRL : 2 * R < L) (hβ : (d : ℝ) / 2 < β) (hSm : 0 ≤ S_meas)
    {g : Rd d → ℂ} (hg_cont : Continuous g) (hg_supp : ∀ x : Rd d, R < ‖x‖ → g x = 0)
    (hsob_sum : Summable (fun n : Fin d → ℤ =>
      ‖latticeFreqND L n‖ ^ (2 * β) * ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L n)‖ ^ 2))
    (hsob_le : L ^ d * ∑' n : Fin d → ℤ,
      ‖latticeFreqND L n‖ ^ (2 * β) * ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L n)‖ ^ 2 ≤
      S_meas ^ 2)
    {K_s N_s : ℕ} (hNs : 2 * K_s + 1 ≤ N_s)
    (y_noisy : (Fin d → Fin N_s) → ℂ)
    (hnoise : ∀ p : Fin d → Fin N_s, ‖y_noisy p - g (spatialGridPointND L N_s p)‖ ≤ ε_x)
    {m : Fin d → ℤ} (hm : m ∈ latticeCubeND d K_s) :
    ‖spatialDFTND L N_s y_noisy m - 𝓕 g (latticeFreqND L m)‖ ≤
      spatialDFTAliasingConstND d β * L ^ (β + (d : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
        L ^ d * ε_x := by
  have hL : 0 < L := by linarith only [hR, hRL]
  have hNs_pos : 0 < N_s := by omega
  have hNs_rpos : (0 : ℝ) < (N_s : ℝ) := Nat.cast_pos.mpr hNs_pos
  have hβ_pos : 0 < β := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    linarith only [hβ, hd_pos]
  let y_true : (Fin d → Fin N_s) → ℂ := fun p => g (spatialGridPointND L N_s p)
  have htri : ‖spatialDFTND L N_s y_noisy m - 𝓕 g (latticeFreqND L m)‖ ≤
      ‖spatialDFTND L N_s y_true m - 𝓕 g (latticeFreqND L m)‖ +
        ‖spatialDFTND L N_s y_noisy m - spatialDFTND L N_s y_true m‖ := by
    calc ‖spatialDFTND L N_s y_noisy m - 𝓕 g (latticeFreqND L m)‖
        = ‖(spatialDFTND L N_s y_true m - 𝓕 g (latticeFreqND L m)) +
            (spatialDFTND L N_s y_noisy m - spatialDFTND L N_s y_true m)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have hnoise_bd := norm_spatialDFTND_sub_le hL hNs_pos hnoise m
  -- Exact aliasing tail reindexed by k ∈ (Fin d → ℤ) \ {0} via n = m + N_s • k
  let shift : (Fin d → ℤ) → (Fin d → ℤ) := fun k i => m i + (N_s : ℤ) * k i
  have hshift_inj : Function.Injective shift := fun k₁ k₂ h => by
    ext i
    have hi := congrFun h i
    dsimp only [shift] at hi
    have hNs_ne : (N_s : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hNs_pos.ne'
    exact mul_left_cancel₀ hNs_ne (add_left_cancel hi)
  have halias := hasSum_spatialDFTND_aliasing hd hR hRL hβ hg_cont hg_supp hsob_sum hNs_pos m
  have hzero_term : HasSum (fun n : Fin d → ℤ =>
        if n = m then 𝓕 g (latticeFreqND L m) else (0 : ℂ))
      (𝓕 g (latticeFreqND L m)) := hasSum_ite_eq m (𝓕 g (latticeFreqND L m))
  have hdiff_hasSum : HasSum (fun n : Fin d → ℤ =>
        if n ≠ m ∧ ∀ i : Fin d, (N_s : ℤ) ∣ (n i - m i) then 𝓕 g (latticeFreqND L n) else 0)
      (spatialDFTND L N_s y_true m - 𝓕 g (latticeFreqND L m)) := by
    refine (halias.sub hzero_term).congr_fun fun n => ?_
    by_cases hnm : n = m
    · subst hnm
      simp
    · simp [hnm]
  -- Bound the aliasing tail via Cauchy-Schwarz on k ≠ 0
  let a : (Fin d → ℤ) → ℝ := fun k =>
    if k = 0 then 0 else ‖latticeFreqND L (shift k)‖ ^ (-β)
  let b : (Fin d → ℤ) → ℝ := fun k =>
    if k = 0 then 0 else
      ‖latticeFreqND L (shift k)‖ ^ β * ‖𝓕 g (latticeFreqND L (shift k))‖
  have hnorm_shift_lb : ∀ k : Fin d → ℤ, k ≠ 0 →
      (N_s : ℝ) / (2 * L) * (latticeSupNorm k : ℝ) ≤ ‖latticeFreqND L (shift k)‖ := fun k hk => by
    obtain ⟨i, hi⟩ := exists_natAbs_eq_latticeSupNorm hd k
    have hki_ge1 : 1 ≤ (k i).natAbs := by
      rw [hi]
      exact Nat.pos_of_ne_zero fun h0 => hk ((latticeSupNorm_eq_zero_iff k).mp h0)
    have hmi_le : (m i).natAbs ≤ K_s := by
      have hmem := mem_latticeCubeND.mp hm i
      omega
    have habs_int : (N_s : ℝ) / 2 * (latticeSupNorm k : ℝ) ≤ |(shift k i : ℝ)| := by
      have htri_int : ((N_s : ℤ) * k i).natAbs - (m i).natAbs ≤ (shift k i).natAbs := by
        dsimp only [shift]
        have h1 := Int.natAbs_add_le (m i + (N_s : ℤ) * k i) (-m i)
        have h2 : m i + (N_s : ℤ) * k i + -m i = (N_s : ℤ) * k i := by ring
        rw [h2, Int.natAbs_neg] at h1
        omega
      have hmul_abs : ((N_s : ℤ) * k i).natAbs = N_s * latticeSupNorm k := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, hi]
      have h2_nat : N_s * latticeSupNorm k ≤ 2 * (shift k i).natAbs := by
        have h1 : N_s * latticeSupNorm k - K_s ≤ (shift k i).natAbs := by omega
        have hK_le : 2 * K_s ≤ N_s * latticeSupNorm k := by
          have hsup1 : 1 ≤ latticeSupNorm k := by omega
          calc 2 * K_s ≤ N_s := by omega
            _ = N_s * 1 := (mul_one N_s).symm
            _ ≤ N_s * latticeSupNorm k := Nat.mul_le_mul_left N_s hsup1
        omega
      have h2_real : (N_s : ℝ) * (latticeSupNorm k : ℝ) ≤ 2 * ((shift k i).natAbs : ℝ) := by
        exact_mod_cast h2_nat
      have habs_eq : |(shift k i : ℝ)| = ((shift k i).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      rw [habs_eq]
      linarith only [h2_real]
    calc (N_s : ℝ) / (2 * L) * (latticeSupNorm k : ℝ)
        = ((N_s : ℝ) / 2 * (latticeSupNorm k : ℝ)) / L := by ring
      _ ≤ |(shift k i : ℝ)| / L := div_le_div_of_nonneg_right habs_int hL.le
      _ = |(shift k i : ℝ) / L| := by rw [abs_div, abs_of_pos hL]
      _ ≤ ‖latticeFreqND L (shift k)‖ := abs_coord_div_le_norm_latticeFreqND L (shift k) i
  obtain ⟨hzeta_sum, hzeta_le⟩ := summable_latticeSupNorm_rpow_neg hd hβ
  have ha_pt : ∀ k, a k ^ 2 ≤ ((2 * L) / (N_s : ℝ)) ^ (2 * β) *
      (if k = 0 then (0 : ℝ) else (latticeSupNorm k : ℝ) ^ (-(2 * β))) := fun k => by
    by_cases hk : k = 0
    · simp [a, hk]
    · simp only [a, hk, ite_false]
      have hsup_pos : (0 : ℝ) < (latticeSupNorm k : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => hk ((latticeSupNorm_eq_zero_iff k).mp h0))
      have hlb := hnorm_shift_lb k hk
      have hlb_pos : 0 < (N_s : ℝ) / (2 * L) * (latticeSupNorm k : ℝ) := by positivity
      have hnorm_pos : 0 < ‖latticeFreqND L (shift k)‖ := lt_of_lt_of_le hlb_pos hlb
      have hsq_eq : (‖latticeFreqND L (shift k)‖ ^ (-β)) ^ 2 =
          ‖latticeFreqND L (shift k)‖ ^ (-(2 * β)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnorm_pos.le]
        congr 1; push_cast; ring
      rw [hsq_eq]
      have hle_rpow : ‖latticeFreqND L (shift k)‖ ^ (-(2 * β)) ≤
          ((N_s : ℝ) / (2 * L) * (latticeSupNorm k : ℝ)) ^ (-(2 * β)) :=
        Real.rpow_le_rpow_of_nonpos hlb_pos hlb (by linarith only [hβ_pos])
      have hmul_rpow : ((N_s : ℝ) / (2 * L) * (latticeSupNorm k : ℝ)) ^ (-(2 * β)) =
          ((2 * L) / (N_s : ℝ)) ^ (2 * β) * (latticeSupNorm k : ℝ) ^ (-(2 * β)) := by
        rw [Real.mul_rpow (by positivity) hsup_pos.le,
          Real.rpow_neg (by positivity : 0 ≤ (N_s : ℝ) / (2 * L)),
          ← Real.inv_rpow (by positivity), inv_div]
      exact hle_rpow.trans_eq hmul_rpow
  have ha_sq : Summable (fun k => a k ^ 2) :=
    Summable.of_nonneg_of_le (fun k => sq_nonneg _) ha_pt
      (hzeta_sum.mul_left (((2 * L) / (N_s : ℝ)) ^ (2 * β)))
  have ha_tsum_le : ∑' k, a k ^ 2 ≤ ((2 * L) / (N_s : ℝ)) ^ (2 * β) * latticeZetaConst d β := by
    calc ∑' k, a k ^ 2
        ≤ ∑' k, ((2 * L) / (N_s : ℝ)) ^ (2 * β) *
            (if k = 0 then (0 : ℝ) else (latticeSupNorm k : ℝ) ^ (-(2 * β))) :=
          ha_sq.tsum_le_tsum ha_pt (hzeta_sum.mul_left _)
      _ = ((2 * L) / (N_s : ℝ)) ^ (2 * β) *
            ∑' k, (if k = 0 then (0 : ℝ) else (latticeSupNorm k : ℝ) ^ (-(2 * β))) :=
          tsum_mul_left
      _ ≤ ((2 * L) / (N_s : ℝ)) ^ (2 * β) * latticeZetaConst d β :=
          mul_le_mul_of_nonneg_left hzeta_le (by positivity)
  have hsob_unscaled : Summable (fun n : Fin d → ℤ =>
      ‖latticeFreqND L n‖ ^ (2 * β) * ‖𝓕 g (latticeFreqND L n)‖ ^ 2) := by
    refine (hsob_sum.mul_left ((L ^ d) ^ 2)).congr fun n => ?_
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hL d),
      mul_pow, inv_pow]
    have hLd_ne : (L ^ d) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_pos hL d).ne'
    field_simp [hLd_ne]
  have hsob_unscaled_le : ∑' n : Fin d → ℤ,
      ‖latticeFreqND L n‖ ^ (2 * β) * ‖𝓕 g (latticeFreqND L n)‖ ^ 2 ≤ L ^ d * S_meas ^ 2 := by
    have heq : (fun n : Fin d → ℤ =>
          ‖latticeFreqND L n‖ ^ (2 * β) * ‖𝓕 g (latticeFreqND L n)‖ ^ 2) =
        fun n => L ^ d * (L ^ d *
          (‖latticeFreqND L n‖ ^ (2 * β) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 g (latticeFreqND L n)‖ ^ 2)) := by
      ext n
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hL d),
        mul_pow, inv_pow]
      have hLd_ne : L ^ d ≠ 0 := (pow_pos hL d).ne'
      field_simp [hLd_ne]
    rw [heq, tsum_mul_left, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hsob_le (pow_pos hL d).le
  have hb_comp_sum : Summable (fun k : Fin d → ℤ =>
      ‖latticeFreqND L (shift k)‖ ^ (2 * β) * ‖𝓕 g (latticeFreqND L (shift k))‖ ^ 2) :=
    hsob_unscaled.comp_injective hshift_inj
  have hb_sq : Summable (fun k => b k ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) hb_comp_sum
    by_cases hk : k = 0
    · simp only [b, hk, ite_true, zero_pow two_ne_zero]; positivity
    · simp only [b, hk, ite_false, mul_pow]
      have hsq_eq : (‖latticeFreqND L (shift k)‖ ^ β) ^ 2 =
          ‖latticeFreqND L (shift k)‖ ^ (2 * β) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      rw [hsq_eq]
  have hb_tsum_le : ∑' k, b k ^ 2 ≤ L ^ d * S_meas ^ 2 := by
    have h1 : ∑' k, b k ^ 2 ≤ ∑' k,
        ‖latticeFreqND L (shift k)‖ ^ (2 * β) * ‖𝓕 g (latticeFreqND L (shift k))‖ ^ 2 := by
      refine hb_sq.tsum_le_tsum (fun k => ?_) hb_comp_sum
      by_cases hk : k = 0
      · simp only [b, hk, ite_true, zero_pow two_ne_zero]; positivity
      · simp only [b, hk, ite_false, mul_pow]
        have hsq_eq : (‖latticeFreqND L (shift k)‖ ^ β) ^ 2 =
            ‖latticeFreqND L (shift k)‖ ^ (2 * β) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
          congr 1; push_cast; ring
        rw [hsq_eq]
    have h2 : ∑' k, ‖latticeFreqND L (shift k)‖ ^ (2 * β) * ‖𝓕 g (latticeFreqND L (shift k))‖ ^ 2 ≤
        ∑' n, ‖latticeFreqND L n‖ ^ (2 * β) * ‖𝓕 g (latticeFreqND L n)‖ ^ 2 := by
      refine hb_comp_sum.tsum_le_of_sum_le fun F => ?_
      rw [← Finset.sum_image (f := fun n =>
        ‖latticeFreqND L n‖ ^ (2 * β) * ‖𝓕 g (latticeFreqND L n)‖ ^ 2)
        (g := shift) (fun _ _ _ _ h => hshift_inj h)]
      exact hsob_unscaled.sum_le_tsum (F.image shift) fun _ _ => by positivity
    exact h1.trans (h2.trans hsob_unscaled_le)
  obtain ⟨hab_sum, hab_cs⟩ := tsum_mul_le_sqrt_mul_sqrt_of_nonneg
    (fun k => by dsimp only [a]; split_ifs <;> positivity)
    (fun k => by dsimp only [b]; split_ifs <;> positivity) ha_sq hb_sq
  have hreidx_hasSum : HasSum (fun k : Fin d → ℤ =>
        if k = 0 then (0 : ℂ) else 𝓕 g (latticeFreqND L (shift k)))
      (spatialDFTND L N_s y_true m - 𝓕 g (latticeFreqND L m)) := by
    have hbij := (Function.Injective.hasSum_iff hshift_inj (f := fun n : Fin d → ℤ =>
        if n ≠ m ∧ ∀ i : Fin d, (N_s : ℤ) ∣ (n i - m i) then 𝓕 g (latticeFreqND L n) else 0)
        (fun n hn => ?_)).mpr hdiff_hasSum
    · refine hbij.congr_fun fun k => ?_
      by_cases hk : k = 0
      · subst hk
        have hsm : shift 0 = m := by ext i; simp [shift]
        simp [hsm]
      · have hne : shift k ≠ m := fun h => hk (hshift_inj (h.trans (by ext i; simp [shift])))
        have hdvd : ∀ i : Fin d, (N_s : ℤ) ∣ (shift k i - m i) := fun i =>
          ⟨k i, by dsimp only [shift]; ring⟩
        simp [hk, hne, hdvd]
    · exact ite_eq_right fun hcond => (hn ⟨fun i => (hcond.2 i).choose, by
        ext i
        dsimp only [shift]
        have hi := (hcond.2 i).choose_spec
        linarith only [hi]⟩).elim
  have hnorm_term : ∀ k : Fin d → ℤ,
      ‖if k = 0 then (0 : ℂ) else 𝓕 g (latticeFreqND L (shift k))‖ = a k * b k := fun k => by
    by_cases hk : k = 0
    · simp [a, b, hk]
    · simp only [a, b, hk, ite_false]
      have hsup_pos : (0 : ℝ) < (latticeSupNorm k : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => hk ((latticeSupNorm_eq_zero_iff k).mp h0))
      have hnorm_pos : 0 < ‖latticeFreqND L (shift k)‖ :=
        lt_of_lt_of_le (by positivity) (hnorm_shift_lb k hk)
      rw [← mul_assoc, ← Real.rpow_add hnorm_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  have halias_bd : ‖spatialDFTND L N_s y_true m - 𝓕 g (latticeFreqND L m)‖ ≤
      spatialDFTAliasingConstND d β * L ^ (β + (d : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β := by
    have hnorm_le_tsum : ‖spatialDFTND L N_s y_true m - 𝓕 g (latticeFreqND L m)‖ ≤
        ∑' k : Fin d → ℤ, a k * b k := by
      rw [← hreidx_hasSum.tsum_eq]
      have hsum_norm : Summable (fun k : Fin d → ℤ =>
          ‖if k = 0 then (0 : ℂ) else 𝓕 g (latticeFreqND L (shift k))‖) :=
        hab_sum.congr fun k => (hnorm_term k).symm
      exact (norm_tsum_le_tsum_norm hsum_norm).trans_eq (tsum_congr hnorm_term)
    have hsqrtA : Real.sqrt (∑' k, a k ^ 2) ≤
        ((2 * L) / (N_s : ℝ)) ^ β * Real.sqrt (latticeZetaConst d β) := by
      have h1 := Real.sqrt_le_sqrt ha_tsum_le
      rw [Real.sqrt_mul (by positivity)] at h1
      have hsq : Real.sqrt (((2 * L) / (N_s : ℝ)) ^ (2 * β)) = ((2 * L) / (N_s : ℝ)) ^ β := by
        have heq : ((2 * L) / (N_s : ℝ)) ^ (2 * β) = (((2 * L) / (N_s : ℝ)) ^ β) ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
        rw [heq, Real.sqrt_sq (by positivity)]
      rwa [hsq] at h1
    have hsqrtB : Real.sqrt (∑' k, b k ^ 2) ≤ L ^ ((d : ℝ) / 2) * S_meas := by
      have h1 := Real.sqrt_le_sqrt hb_tsum_le
      rw [Real.sqrt_mul (pow_pos hL d).le, Real.sqrt_sq hSm] at h1
      have hsqL : Real.sqrt (L ^ d) = L ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast L d, ← Real.rpow_mul hL.le]
        congr 1; ring
      rwa [hsqL] at h1
    have hcs_prod : Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2) ≤
        spatialDFTAliasingConstND d β * L ^ (β + (d : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β := by
      calc Real.sqrt (∑' k, a k ^ 2) * Real.sqrt (∑' k, b k ^ 2)
          ≤ (((2 * L) / (N_s : ℝ)) ^ β * Real.sqrt (latticeZetaConst d β)) *
              (L ^ ((d : ℝ) / 2) * S_meas) :=
            mul_le_mul hsqrtA hsqrtB (Real.sqrt_nonneg _) (by positivity)
        _ = spatialDFTAliasingConstND d β * L ^ (β + (d : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β := by
            unfold spatialDFTAliasingConstND
            rw [Real.div_rpow (by positivity) hNs_rpos.le,
              Real.mul_rpow (by norm_num) hL.le, Real.rpow_add hL]
            ring
    exact hnorm_le_tsum.trans (hab_cs.trans hcs_prod)
  exact htri.trans (add_le_add halias_bd hnoise_bd)

end TorusContinuityAndPoissonAliasing

/-!
## Section 3: 100% Spatial-Sensor-Array-In → Finite-Dim-Out, Triple-Adaptive Nonlinear Tomography
-/

section SpatialArrayEndToEndTomography

/-- **Frequency-Table Adapter from Raw Spatial Point-Sensor Arrays (`ZERO` Integrals):**
maps raw spatial sensor readings `y_noisy : ι → (Fin d → Fin N_s) → ℂ` to a frequency lookup table
`ι → Rd d → ℂ` whose value at every lattice frequency `m / L` is `spatialDFTND L N_s (y_noisy j) m`.
-/
def spatialArrayToFreqTableND {d : ℕ} {ι : Type*} (L : ℝ) (N_s : ℕ)
    (y_noisy : ι → (Fin d → Fin N_s) → ℂ) : ι → Rd d → ℂ :=
  fun j ξ => spatialDFTND L N_s (y_noisy j) (fun i => round (L * ξ i))

theorem spatialArrayToFreqTableND_latticeFreqND {d : ℕ} {ι : Type*} {L : ℝ} (hL : 0 < L)
    (N_s : ℕ) (y_noisy : ι → (Fin d → Fin N_s) → ℂ) (j : ι) (m : Fin d → ℤ) :
    spatialArrayToFreqTableND L N_s y_noisy j (latticeFreqND L m) =
      spatialDFTND L N_s (y_noisy j) m := by
  unfold spatialArrayToFreqTableND
  congr 1
  ext i
  rw [latticeFreqND_apply, mul_div_cancel₀ _ hL.ne', round_intCast]

/-- **Stage-2 Spatial-Array Sensor Synthesizer (ZERO Integrals, ZERO Measurability):**
reads ONLY `|ι| · N_s^d` raw complex spatial sensor readings `y_noisy j p` on `(-L/2, L/2]^d`! -/
def spatialArraySensorSynthND {d : ℕ} {ι : Type*} {L : ℝ} (hL : 0 < L)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (K_s N_s : ℕ) (y_noisy : ι → (Fin d → Fin N_s) → ℂ) : ι → L2R d :=
  stage2SensorSynthND hL Y hY K_s (spatialArrayToFreqTableND L N_s y_noisy)

/-- **Regularity-Blind Stage-2 Lepskii Spatial-Array Sensor Synthesizer (`ZERO β`, `ZERO S_meas`):**
applies `spatialDFTND` to `y_noisy` and automatically selects the optimal spectral truncation order
via `stage2LepskiiSensorSynthND`! -/
def spatialArrayLepskiiSensorSynthND {d : ℕ} {ι : Type*} [Fintype ι] {L : ℝ} (hL : 0 < L)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (N_s : ℕ) (ε_s : ℝ) (y_noisy : ι → (Fin d → Fin N_s) → ℂ) : ι → L2R d :=
  stage2LepskiiSensorSynthND hL Y hY ε_s (spatialArrayToFreqTableND L N_s y_noisy)

/-- **100% Spatial-Point-Sensor-In → Finite-Dim-Out, 100% Oracle-Free Reconstructor (`∀ d ≥ 3`):**
reads ONLY Stage-1 limited-aperture far-field samples `A_noisy` and Stage-2 Cartesian spatial
point-sensor readings `y_noisy` (ZERO continuous inputs, ZERO integrals, ZERO measurability, ZERO
`Ring.inverse`, ZERO `(α, S_H, ρ₀)`)! -/
def spatialArrayOracleFreeReconND {d : ℕ} {ι : Type*} [Fintype ι] (hd : 3 ≤ d)
    (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k L φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (R_b κ M_D_bound δ δ_gn : ℝ) (K_s N_s N_mat : ℕ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) (y_noisy : ι → (Fin d → Fin N_s) → ℂ) : SupportedL2 X hX :=
  finiteArrayOracleFreeReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub hT hk hL hφ hθ hM_η
    R_b κ M_D_bound δ δ_gn K_s N_mat A_noisy (spatialArrayToFreqTableND L N_s y_noisy)

/-- **TRIPLE-ADAPTIVE 100% SPATIAL-RECEIVER-ARRAY LITERAL 3D OUTGOING HELMHOLTZ RECONSTRUCTOR:**
- **Stage 1:** regularity-blind limited-aperture Chebyshev–Lepskii on `A_noisy` (ZERO `α, S_H`);
- **Stage 2 data:** 3D Cartesian spatial-grid DFT + regularity-blind Lepskii synthesis on `y_noisy`
  (ZERO `β, S_meas` in synthesis, ZERO continuous integrals, ZERO measurability!);
- **Stage 2 solver:** observable Morozov discrepancy stopping on `multiAngleHelmholtz3DSystem`
  (ZERO `α, S_H, ρ₀`, ZERO `Ring.inverse`)! -/
def spatialArrayTripleAdaptiveHelmholtz3DRecon {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k₀ L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk₀ : k₀ ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (R_b κ δ ε_s δ_gn : ℝ) (N_s N_mat : ℕ)
    (A_noisy : R3 → ℝ → ℝ → ℂ) (y_noisy : ι → (Fin 3 → Fin N_s) → ℂ) : SupportedL2 X hX :=
  tripleAdaptiveHelmholtz3DRecon k_v θ_v hX Y hY hR hXsub hT hk₀ hL hφ hθp hM_η
    R_b κ δ ε_s δ_gn N_mat A_noisy (spatialArrayToFreqTableND L N_s y_noisy)

private theorem fourier_congr_ae {d : ℕ} {f₁ f₂ : Rd d → ℂ} (h : f₁ =ᵐ[volume] f₂) (ξ : Rd d) :
    𝓕 f₁ ξ = 𝓕 f₂ ξ := by
  rw [Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- **Exact Spatial-Array-to-`L²` Forward-Map Error Bound (`∀ d ≥ 1`, `∀ β > d / 2`):**
combines spectral truncation `L^β S_meas / (K_s + 1)^β`, `d`-dimensional periodic Poisson aliasing
`C_alias(d, β) L^{β + d / 2} S_meas / N_s^β`, and spatial point-sensor noise `L^d ε_x`! -/
theorem norm_spatialArraySensorSynthND_sub_forwardMap_ND_le {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 1 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {β S_meas ε_x : ℝ} (hβ : (d : ℝ) / 2 < β) (hSm : 0 ≤ S_meas) (hεx : 0 ≤ ε_x)
    {K_s N_s : ℕ} (hNs : 2 * K_s + 1 ≤ N_s)
    (g_cont : ι → Rd d → ℂ) (y_noisy : ι → (Fin d → Fin N_s) → ℂ) :
    let S := multiAngleRieszNDSystem hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let u := S.totalField η_star
    let ε_eff := spatialDFTAliasingConstND d β * L ^ (β + (d : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
      L ^ d * ε_x
    (∀ j : ι, Continuous (g_cont j)) →
    (∀ j : ι, ∀ x : Rd d, R < ‖x‖ → g_cont j x = 0) →
    (∀ j : ι, g_cont j =ᵐ[volume] scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) →
    (∀ j : ι, Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2)) →
    (∀ j : ι, L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2 ≤
      S_meas ^ 2) →
    (∀ j : ι, ∀ p : Fin d → Fin N_s,
      ‖y_noisy j p - g_cont j (spatialGridPointND L N_s p)‖ ≤ ε_x) →
    ‖spatialArraySensorSynthND (by linarith only [hR, hRL] : 0 < L) Y hY K_s N_s y_noisy -
        S.forwardMap η_star‖ ≤
      L ^ β * S_meas / ((K_s + 1 : ℕ) : ℝ) ^ β +
        (((2 * K_s + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * ε_eff := by
  intro S η_star u ε_eff hg_cont hg_supp hg_ae hsob_sum hsob_le hnoise
  have hL : 0 < L := by linarith only [hR, hRL]
  have hβ_pos : 0 < β := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    linarith only [hβ, hd_pos]
  have hε_eff_nn : 0 ≤ ε_eff := by
    dsimp only [ε_eff]
    have hc := spatialDFTAliasingConstND_nonneg d β
    positivity
  refine norm_stage2SensorSynthND_sub_forwardMap_ND_le hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    hRL η hβ_pos hSm hε_eff_nn K_s (spatialArrayToFreqTableND L N_s y_noisy) hsob_sum hsob_le
    fun j m hm => ?_
  rw [spatialArrayToFreqTableND_latticeFreqND hL N_s y_noisy j m]
  have hfou_eq : ∀ n : Fin d → ℤ,
      𝓕 (g_cont j) (latticeFreqND L n) =
        𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L n) := fun n =>
    fourier_congr_ae (hg_ae j) (latticeFreqND L n)
  rw [← hfou_eq m]
  have hsum_j : Summable (fun n : Fin d → ℤ =>
      ‖latticeFreqND L n‖ ^ (2 * β) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (g_cont j) (latticeFreqND L n)‖ ^ 2) := by
    simpa only [hfou_eq] using hsob_sum j
  have hle_j : L ^ d * ∑' n : Fin d → ℤ,
      ‖latticeFreqND L n‖ ^ (2 * β) * ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (g_cont j) (latticeFreqND L n)‖ ^ 2 ≤
      S_meas ^ 2 := by
    simpa only [hfou_eq] using hsob_le j
  exact norm_spatialDFTND_sub_fourier_le hd hR hRL hβ hSm (hg_cont j) (hg_supp j)
    hsum_j hle_j hNs (y_noisy j) (hnoise j) hm

/-- **Exact 3D Outgoing Helmholtz Spatial-Array-to-`L²` Forward-Map Error Bound (`∀ β > 3 / 2`):**
applies directly to `multiAngleHelmholtz3DSystem`! -/
theorem norm_spatialArraySensorSynthND_sub_forwardMap_3D_le {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfR3 X) {β S_meas ε_x : ℝ} (hβ : (3 : ℝ) / 2 < β) (hSm : 0 ≤ S_meas) (hεx : 0 ≤ ε_x)
    {K_s N_s : ℕ} (hNs : 2 * K_s + 1 ≤ N_s)
    (g_cont : ι → R3 → ℂ) (y_noisy : ι → (Fin 3 → Fin N_s) → ℂ) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let u := S.totalField η_star
    let ε_eff := spatialDFTAliasingConstND 3 β * L ^ (β + (3 : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
      L ^ 3 * ε_x
    (∀ j : ι, Continuous (g_cont j)) →
    (∀ j : ι, ∀ x : R3, R < ‖x‖ → g_cont j x = 0) →
    (∀ j : ι, g_cont j =ᵐ[volume] scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) →
    (∀ j : ι, Summable (fun m : Fin 3 → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2)) →
    (∀ j : ι, L ^ 3 * ∑' m : Fin 3 → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2 ≤
      S_meas ^ 2) →
    (∀ j : ι, ∀ p : Fin 3 → Fin N_s,
      ‖y_noisy j p - g_cont j (spatialGridPointND L N_s p)‖ ≤ ε_x) →
    ‖spatialArraySensorSynthND (by linarith only [hR, hRL] : 0 < L) Y hY K_s N_s y_noisy -
        S.forwardMap η_star‖ ≤
      L ^ β * S_meas / ((K_s + 1 : ℕ) : ℝ) ^ β +
        (((2 * K_s + 1 : ℕ) : ℝ) / L) ^ (3 / 2 : ℝ) * ε_eff := by
  intro S η_star u ε_eff hg_cont hg_supp hg_ae hsob_sum hsob_le hnoise
  have hL : 0 < L := by linarith only [hR, hRL]
  have hβ_pos : 0 < β := by linarith only [hβ]
  have hε_eff_nn : 0 ≤ ε_eff := by
    dsimp only [ε_eff]
    have hc := spatialDFTAliasingConstND_nonneg 3 β
    positivity
  refine norm_stage2SensorSynthND_sub_forwardMap_3D_le k_v θ_v hX Y hY hR hXsub hRL η
    hβ_pos hSm hε_eff_nn K_s (spatialArrayToFreqTableND L N_s y_noisy) hsob_sum hsob_le
    fun j m hm => ?_
  rw [spatialArrayToFreqTableND_latticeFreqND hL N_s y_noisy j m]
  have hfou_eq : ∀ n : Fin 3 → ℤ,
      𝓕 (g_cont j) (latticeFreqND L n) =
        𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L n) := fun n =>
    fourier_congr_ae (hg_ae j) (latticeFreqND L n)
  rw [← hfou_eq m]
  have hsum_j : Summable (fun n : Fin 3 → ℤ =>
      ‖latticeFreqND L n‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (g_cont j) (latticeFreqND L n)‖ ^ 2) := by
    simpa only [hfou_eq] using hsob_sum j
  have hle_j : L ^ 3 * ∑' n : Fin 3 → ℤ,
      ‖latticeFreqND L n‖ ^ (2 * β) * ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (g_cont j) (latticeFreqND L n)‖ ^ 2 ≤
      S_meas ^ 2 := by
    simpa only [hfou_eq] using hsob_le j
  exact norm_spatialDFTND_sub_fourier_le (by omega : 1 ≤ 3) hR hRL
    (by simpa using hβ) hSm (hg_cont j) (hg_supp j) hsum_j hle_j hNs (y_noisy j) (hnoise j) hm

/-- **MAIN ALL-DIMENSION (`∀ d ≥ 3`) THEOREM — 100% SPATIAL-POINT-SENSOR-IN → FINITE-DIM-OUT,
100% ORACLE-FREE MOROZOV SOLVER:**
reads ONLY raw limited-aperture Stage-1 far-field samples `A_noisy` strictly inside `[φ₁, φ₂] ×
[θ₁, θ₂]` AND raw Stage-2 Cartesian spatial point-sensor readings `y_noisy` on `(-L/2, L/2]^d`
(ZERO continuous function inputs, ZERO integrals, ZERO measurability, ZERO `Ring.inverse`, ZERO
`(α, S_H, ρ₀)`), guaranteeing finite logarithmic halting `t_stop ≤ t₀`, strict finite-dim
membership in `V_{K(t_stop)}`, AND **`‖recon_stop - η_*‖ ≤ 4 κ (1 + 5 κ M_D) δ_gn`**! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem spatialArray_oracleFree_patchMorozov_ND {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
    let hL : 0 < L := by linarith only [hR, hRL]
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < patchAdaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b ∧
        ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
          Summable (fun m : Fin d → ℤ =>
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
          (L ^ d * ∑' m : Fin d → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
          ∀ {δ : ℝ}, 0 < δ →
            δ ≤ patchAdaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b →
          ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
            (∀ (hs : 0 < patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ),
              ∀ m ∈ latticeCubeND d
                (adaptiveLatticeOrder (patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ)),
              ∀ j ∈ Finset.range (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ),
              ∀ ℓ ∈ Finset.range (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ),
                ‖A_noisy (latticeFreqND L m)
                    (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
                    (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
                  scatteringAmpRealND k η
                    (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs
                      hRL)
                    (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
                      (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
                      (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
          ∀ {β S_meas ε_x δ_gn : ℝ} (K_s N_s N_mat : ℕ),
            (d : ℝ) / 2 < β → 0 ≤ S_meas → 0 ≤ ε_x → 0 < δ_gn →
            2 * K_s + 1 ≤ N_s → 1 ≤ N_mat →
            let ε_eff := spatialDFTAliasingConstND d β * L ^ (β + (d : ℝ) / 2) * S_meas /
              (N_s : ℝ) ^ β + L ^ d * ε_x
            L ^ β * S_meas / ((K_s + 1 : ℕ) : ℝ) ^ β +
                (((2 * K_s + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * ε_eff ≤ δ_gn →
            10 * κ * δ_gn ≤ R_b / 2 →
            let η_star := lInfToSupportedL2ND hX hR hXsub η
            let u := S.totalField η_star
            ∀ (g_cont : ι → Rd d → ℂ) (y_noisy : ι → (Fin d → Fin N_s) → ℂ),
              (∀ j : ι, Continuous (g_cont j)) →
              (∀ j : ι, ∀ x : Rd d, R < ‖x‖ → g_cont j x = 0) →
              (∀ j : ι, g_cont j =ᵐ[volume] scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) →
              (∀ j : ι, Summable (fun m : Fin d → ℤ =>
                ‖latticeFreqND L m‖ ^ (2 * β) *
                  ‖((L ^ d : ℝ) : ℂ)⁻¹ *
                    𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j))
                      (latticeFreqND L m)‖ ^ 2)) →
              (∀ j : ι, L ^ d * ∑' m : Fin d → ℤ,
                ‖latticeFreqND L m‖ ^ (2 * β) *
                  ‖((L ^ d : ℝ) : ℂ)⁻¹ *
                    𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j))
                      (latticeFreqND L m)‖ ^ 2 ≤ S_meas ^ 2) →
              (∀ j : ι, ∀ p : Fin d → Fin N_s,
                ‖y_noisy j p - g_cont j (spatialGridPointND L N_s p)‖ ≤ ε_x) →
              let K_base := patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ
              let K_bal := patchAdaptiveGalerkinNoiseBalancedOrderND d R k L α S_H φ₁ φ₂ θ₁ θ₂
                κ M_D δ δ_gn
              let ρ₀ := patchAdaptiveReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
                (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ)))))
              let t_stop := oracleFreePatchStopIndexND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                (hnorm.trans_lt hα1) hk hL hφ hθ hM_η R_b κ M_D δ δ_gn N_mat A_noisy
                (spatialArraySensorSynthND hL Y hY K_s N_s y_noisy)
              let recon_stop := spatialArrayOracleFreeReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                (hnorm.trans_lt hα1) hk hL hφ hθ hM_η R_b κ M_D δ δ_gn K_s N_s N_mat
                A_noisy y_noisy
              t_stop ≤ max (Nat.log 2 (K_bal + 1) + 1)
                  (Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2)) ∧
                (Module.finrank ℂ
                    (galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ≤
                    (2 * stage2TowerOrder K_base t_stop + 1) ^ d ∧
                  recon_stop ∈
                    galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ∧
                ‖recon_stop - η_star‖ ≤ 4 * κ * (1 + 5 * κ * M_D) * δ_gn := by
  intro S κ M_D hL
  obtain ⟨R_b, hRb_pos, hmain⟩ :=
    oracleFree_patchTwoStage_morozov_ND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub hnorm hα1 hk hRL
      hφ hθ hM_η
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH => ?_⟩
  obtain ⟨hth_pos, hα_main⟩ := hmain hα hSH
  refine ⟨hth_pos, fun η hη hη_half hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise => ?_⟩
  intro β S_meas ε_x δ_gn K_s N_s N_mat hβ hSm hεx hδ_gn hNs hN_mat ε_eff hδ_bound h10κ
    η_star u g_cont y_noisy hg_cont hg_supp hg_ae hs2_sum hs2_le hnoise_y
    K_base K_bal ρ₀ t_stop recon_stop
  have hgn_noise :
      ‖spatialArraySensorSynthND hL Y hY K_s N_s y_noisy - S.forwardMap η_star‖ ≤ δ_gn :=
    (norm_spatialArraySensorSynthND_sub_forwardMap_ND_le (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR
      hX Y hY hXsub hRL η hβ hSm hεx hNs g_cont y_noisy hg_cont hg_supp hg_ae hs2_sum hs2_le
      hnoise_y).trans hδ_bound
  obtain ⟨ht_le, hdim_mem, _, hacc⟩ := hα_main η hη hη_half hsob_sum hsob_le hδ_pos hδ_le
    A_noisy hnoise N_mat hN_mat (spatialArraySensorSynthND hL Y hY K_s N_s y_noisy) δ_gn hδ_gn
    h10κ hgn_noise
  exact ⟨ht_le, hdim_mem, hacc⟩

/-- **CROWN-JEWEL 3D PHYSICAL THEOREM — LITERAL 3D OUTGOING HELMHOLTZ PDE + 100% SPATIAL-RECEIVER-
ARRAY-IN `(A_noisy, y_noisy)` → FINITE-DIM-OUT `V_{K(t_stop)}`, TRIPLE-ADAPTIVE ORACLE-FREE:**
- **Stage 1:** regularity-blind limited-aperture Chebyshev–Lepskii on `A_noisy` (ZERO `α, S_H`);
- **Stage 2 data:** 3D Cartesian spatial-grid DFT on `y_noisy` + regularity-blind Lepskii synthesis
  (ZERO `β, S_meas` in synthesis, ZERO continuous integrals, ZERO measurability on `y_noisy`!);
- **Stage 2 solver:** observable Morozov discrepancy stopping on `multiAngleHelmholtz3DSystem`
  (ZERO `α, S_H, ρ₀`, ZERO `Ring.inverse`);
simultaneously certifies `Helmholtz3DPhysicalWavefieldCert` (whole-space distributional PDE +
classical exterior PDE + `O(r⁻²)` far-field + outgoing Sommerfeld radiation), finite logarithmic
halting `t_stop ≤ t₀`, strict finite-dim membership in `V_{K(t_stop)}`, AND explicit numeric
accuracy **`‖recon_stop - η_*‖ ≤ 4 κ (1 + 20 κ) δ_gn`**! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem helmholtz3D_spatialArray_tripleAdaptive_recon {ι : Type*} [Fintype ι] [Nonempty ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let hL : 0 < L := by linarith only [hR, hRL]
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b ∧
        ∀ (η : LInfR3 X), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
          Helmholtz3DPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub
              (lInfToSupportedL2ND hX hR hXsub η) ∧
          (Summable (fun m : Fin 3 → ℤ =>
              ‖latticeFreqND L m‖ ^ (2 * α) *
                ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
            (L ^ 3 * ∑' m : Fin 3 → ℤ,
              ‖latticeFreqND L m‖ ^ (2 * α) *
                ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
            ∀ {δ : ℝ}, 0 < δ →
              δ ≤ patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b →
            ∀ (A_noisy : R3 → ℝ → ℝ → ℂ),
              (∀ (hs : 0 < patchReconScaleND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
                ∀ m ∈ latticeCubeND 3
                  (adaptiveLatticeOrder (patchAdaptiveDyadicHorizonND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ)),
                ∀ j ∈ Finset.range (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
                ∀ ℓ ∈ Finset.range (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
                  ‖A_noisy (latticeFreqND L m)
                      (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
                      (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
                    scatteringAmpRealND k₀ η
                      (cgoWavefieldL2ND (le_refl 3) hX hR hXsub
                        ((2 * Real.pi) • latticeFreqND L m) k₀ η hs hRL)
                      (sphereRealPointND (le_refl 3)
                        (cgoFrameND (le_refl 3) ((2 * Real.pi) • latticeFreqND L m))
                        (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
                        (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
            ∀ {β S_meas ε_x ε_s δ_gn : ℝ} (N_s N_mat : ℕ),
              (3 : ℝ) / 2 < β → 0 ≤ S_meas → 0 ≤ ε_x →
              0 < ε_s → ε_s ≤ stage2LepskiiThresholdND 3 L β S_meas →
              0 < δ_gn → 1 ≤ N_mat →
              2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s) + 1 ≤ N_s →
              spatialDFTAliasingConstND 3 β * L ^ (β + (3 : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
                  L ^ 3 * ε_x ≤ ε_s →
              stage2LepskiiConstND 3 L β S_meas * ε_s ^ (2 * β / (2 * β + (3 : ℝ))) ≤ δ_gn →
              10 * κ * δ_gn ≤ R_b / 2 →
              let η_star := lInfToSupportedL2ND hX hR hXsub η
              let u := S.totalField η_star
              ∀ (g_cont : ι → R3 → ℂ) (y_noisy : ι → (Fin 3 → Fin N_s) → ℂ),
                (∀ j : ι, Continuous (g_cont j)) →
                (∀ j : ι, ∀ x : R3, R < ‖x‖ → g_cont j x = 0) →
                (∀ j : ι, g_cont j =ᵐ[volume] scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) →
                (∀ j : ι, Summable (fun m : Fin 3 → ℤ =>
                  ‖latticeFreqND L m‖ ^ (2 * β) *
                    ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                      𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j))
                        (latticeFreqND L m)‖ ^ 2)) →
                (∀ j : ι, L ^ 3 * ∑' m : Fin 3 → ℤ,
                  ‖latticeFreqND L m‖ ^ (2 * β) *
                    ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                      𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j))
                        (latticeFreqND L m)‖ ^ 2 ≤ S_meas ^ 2) →
                (∀ j : ι, ∀ p : Fin 3 → Fin N_s,
                  ‖y_noisy j p - g_cont j (spatialGridPointND L N_s p)‖ ≤ ε_x) →
                let K_base := patchAdaptiveMaxLatticeOrderND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ
                let K_bal := patchAdaptiveGalerkinNoiseBalancedOrderND 3 R k₀ L α S_H φ₁ φ₂ θ₁ θ₂
                  κ 4 δ δ_gn
                let ρ₀ := patchAdaptiveReconLogConstND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
                  (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (3 : ℝ)))))
                let t_stop := oracleFreeHelmholtz3DPatchStopIndex k_v θ_v hX Y hY hR hXsub
                  (hnorm.trans_lt hα1) hk₀ hL hφ hθp hM_η R_b κ δ δ_gn N_mat A_noisy
                  (spatialArrayLepskiiSensorSynthND hL Y hY N_s ε_s y_noisy)
                let recon_stop := spatialArrayTripleAdaptiveHelmholtz3DRecon k_v θ_v hX Y hY hR
                  hXsub (hnorm.trans_lt hα1) hk₀ hL hφ hθp hM_η R_b κ δ ε_s δ_gn N_s N_mat
                  A_noisy y_noisy
                t_stop ≤ max (Nat.log 2 (K_bal + 1) + 1)
                    (Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2)) ∧
                  (Module.finrank ℂ
                      (galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ≤
                      (2 * stage2TowerOrder K_base t_stop + 1) ^ 3 ∧
                    recon_stop ∈
                      galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ∧
                  ‖recon_stop - η_star‖ ≤ 4 * κ * (1 + 20 * κ) * δ_gn) := by
  intro S κ hL
  obtain ⟨R_b, hRb_pos, hmain⟩ :=
    helmholtz3D_tripleAdaptive_finiteArray_recon k_v θ_v hθ hX Y hY hR hXsub hnorm hα1 hk₀ hRL
      hφ hθp hM_η
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH => ?_⟩
  obtain ⟨hth_pos, hα_main⟩ := hmain hα hSH
  refine ⟨hth_pos, fun η hη hη_half => ?_⟩
  obtain ⟨hcert, hrec⟩ := hα_main η hη hη_half
  refine ⟨hcert, fun hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise => ?_⟩
  intro β S_meas ε_x ε_s δ_gn N_s N_mat hβ hSm _hεx hεs_pos hεs_le hδ_gn hN_mat hNs hεs_bd
    hδ_bound h10κ η_star u g_cont y_noisy hg_cont hg_supp hg_ae hs2_sum hs2_le hnoise_y
    K_base K_bal ρ₀ t_stop recon_stop
  have hβ_pos : 0 < β := by linarith only [hβ]
  have hF_err : ∀ j : ι, ∀ m ∈ latticeCubeND 3 (adaptiveLatticeOrder (stage2SensorHorizonND ε_s)),
      ‖spatialArrayToFreqTableND L N_s y_noisy j (latticeFreqND L m) -
        𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ≤ ε_s := by
    intro j m hm
    rw [spatialArrayToFreqTableND_latticeFreqND hL N_s y_noisy j m]
    have hfou_eq : ∀ n : Fin 3 → ℤ,
        𝓕 (g_cont j) (latticeFreqND L n) =
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L n) := fun n =>
      fourier_congr_ae (hg_ae j) (latticeFreqND L n)
    rw [← hfou_eq m]
    have hsum_j : Summable (fun n : Fin 3 → ℤ =>
        ‖latticeFreqND L n‖ ^ (2 * β) *
          ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (g_cont j) (latticeFreqND L n)‖ ^ 2) := by
      simpa only [hfou_eq] using hs2_sum j
    have hle_j : L ^ 3 * ∑' n : Fin 3 → ℤ,
        ‖latticeFreqND L n‖ ^ (2 * β) *
          ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (g_cont j) (latticeFreqND L n)‖ ^ 2 ≤ S_meas ^ 2 := by
      simpa only [hfou_eq] using hs2_le j
    exact (norm_spatialDFTND_sub_fourier_le (by omega : 1 ≤ 3) hR hRL (by simpa using hβ) hSm
      (hg_cont j) (hg_supp j) hsum_j hle_j hNs (y_noisy j) (hnoise_y j) hm).trans hεs_bd
  exact hrec hsob_sum hsob_le hδ_pos hδ_le A_noisy hnoise N_mat hβ_pos hSm hεs_pos hεs_le hδ_gn
    hN_mat hδ_bound h10κ hs2_sum hs2_le (spatialArrayToFreqTableND L N_s y_noisy) hF_err

end SpatialArrayEndToEndTomography

end MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
