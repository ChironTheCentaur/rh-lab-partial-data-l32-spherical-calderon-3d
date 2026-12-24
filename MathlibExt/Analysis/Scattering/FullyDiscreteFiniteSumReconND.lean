/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND

/-!
# 100% Fully Discrete Finite-Arithmetic Closed-Form Nonlinear Diffraction Tomography (`∀ d ≥ 3`)

Track A Central Spine **Step 20**: eliminates the **FINAL remaining continuous integral** in the
closed-form nonlinear diffraction tomography inversion pipeline (the continuous spatial inverse
Fourier integral `𝓕⁻¹` over `B_ρ ⊂ ℝᵈ` in `cgoBandlimitedReconND`, which still required an
`AEStronglyMeasurable` hypothesis on the noisy detector data `A_noisy`)!

By discretizing **BOTH**:
1. **Angular scattering data on `S^{d-1}`** via Step 16's pure finite-sum 2D DFT real-sphere
   extrapolator `dftRealSphereFourierEstND` (or Step 19's limited-aperture patch 2D Chebyshev–DFT
   extrapolator `patchChebDFTFourierEstND`), **AND**
2. **Spatial Fourier inversion on the enclosing box `Q_L = (-L/2, L/2]ᵈ ⊃ B_R ⊇ X`** via a finite
   `d`-dimensional lattice Fourier synthesis sum over the integer cube
   `latticeCubeND d K := [-K, K]ᵈ ⊂ ℤᵈ`:
   $$\mathcal{R}_{\mathrm{FD}}(A_{\mathrm{noisy}})(x)
     := \mathbf{1}_{Q_L}(x) \cdot L^{-d} \sum_{m \in [-K, K]^d}
          \widehat{\eta}_{\mathrm{DFT}}\!\left(\frac{m}{L}\right)
          e^{2\pi i \langle m / L, \, x \rangle},$$

this module proves the **first 100% integral-free, measurability-free end-to-end closed-form
nonlinear inverse scattering reconstruction theorem in every dimension `d ≥ 3`**:
- **ZERO continuous integrals anywhere** in the reconstruction algorithm (neither in detector angle
  nor in spatial frequency!).
- **ZERO measurability, ZERO integrability, ZERO continuity, and ZERO Born smallness hypotheses**
  on the raw noisy detector lookup table `A_noisy : Rd d → ℝ → ℝ → ℂ`!
- **Explicit polylogarithmic total physical measurement complexity** across ALL spatial lattice
  frequencies AND all discrete detector angles combined:
  $$(2 K(\delta) + 1)^d \cdot M_1(\delta) \cdot M_2(\delta)
    \le C_{\mathrm{tot}} \cdot \bigl(\log(1/\delta)\bigr)^{1 + \frac{d}{2\alpha + d}}
    < C_{\mathrm{tot}} \cdot \bigl(\log(1/\delta)\bigr)^2.$$
- **Mandache-optimal `L²(ℝᵈ)` accuracy** `O((log(1 / δ))^{-(α / (2α + d))}) → 0` matching the
  information-theoretic Mandache lower bound (Step 8) for arbitrary-contrast periodic `H^α(Q_L)`
  scatterers!
- **Direct handoff into Stage-2 Banach Gauss–Newton refinement** (`∀ d ≥ 3`): automatic basin
  capture, doubly-exponential clean acceleration `(1/2)^{2^n - 1} → 0`, and optimal linear noise
  floor `≤ 5 κ δ_gn` in `⌈log₂(ρ₀ / (κ δ_gn))⌉` iterations!
- **Constructive smooth arbitrary-amplitude witness (`exists_smooth_periodicSobolev_witness_ND`):**
  exhibits an explicit `C_c^∞(B_1)` contrast `η₀` of arbitrarily large `L²` norm `> B` (far beyond
  Born's perturbative regime) satisfying finite periodic `H^α(Q_L)` Sobolev energy for every
  `α > 0`.

## Architecture

1. **Section 1: Exact `d`-Dim Discrete Lattice & Box–Torus Finite-Sum Fourier Synthesis**
   - `canonBasis`, `latticeFreqND`, `latticeCubeND`, `card_latticeCubeND`,
     `norm_latticeFreqND_le_of_mem_latticeCubeND`,
     `div_le_norm_latticeFreqND_of_notMem_latticeCubeND`.
   - `volume_boxSetND`, `torusToBoxND_mem_boxSetND`, `mFourier_eq_exp_inner_torusToBoxND`.
   - `fullyDiscreteSynthFunND`, `memLp_two_fullyDiscreteSynthFunND` (ZERO hypotheses on `F_est`!),
     `fullyDiscreteSynthL2ND`, `torusContrastExtL2ND`, `mFourierCoeff_torusContrastExtL2ND`,
     `norm_fullyDiscreteSynthL2ND_sub_sq`, `norm_fullyDiscreteSynthL2ND_cube_sub_le`.
2. **Section 2: 100% Fully Discrete 2D DFT × `d`-Dim Lattice FFT Reconstruction (`∀ d ≥ 3`)**
   - `fullyDiscreteSpatialOrderND`, `fullyDiscreteReconThresholdND`,
     `fullyDiscreteTotalSamplesConstND`, `fullyDiscreteReconLogConstND`,
     `fullyDiscreteClosedFormReconND`.
   - `fullyDiscrete_total_measurement_complexity_le`, `fullyDiscreteClosedFormReconND_log_rate`,
     `fullyDiscreteClosedFormReconND_tendsto_zero`.
3. **Section 3: Integral-Free End-to-End Two-Stage Fully Discrete → Banach Gauss–Newton & Witness**
   - `twoStageFullyDiscreteWarmStartThresholdND`, `twoStageFullyDiscreteGaussNewtonReconND`,
     `twoStage_fullyDiscrete_to_gaussNewton_endToEnd_ND`.
   - `exists_smooth_periodicSobolev_witness_ND`: constructive arbitrary-amplitude `C_c^∞` witness.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND

open MeasureTheory Filter Topology Set _root_.InnerProductSpace
open scoped ComplexConjugate ENNReal FourierTransform RealInnerProductSpace SchwartzMap
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-!
## Section 1: Exact `d`-Dim Discrete Lattice & Box–Torus Finite-Sum Fourier Synthesis
-/

section DiscreteLatticeBoxTorusND

/-- Canonical orthonormal basis of `ℝᵈ = EuclideanSpace ℝ (Fin d)`. -/
noncomputable abbrev canonBasis (d : ℕ) : OrthonormalBasis (Fin d) ℝ (Rd d) :=
  EuclideanSpace.basisFun (Fin d) ℝ

/-- Discrete spatial lattice frequency `ζ_m := (m₁ / L, …, m_d / L) ∈ ℝᵈ` for `m ∈ ℤᵈ`. -/
noncomputable def latticeFreqND {d : ℕ} (L : ℝ) (m : Fin d → ℤ) : Rd d :=
  WithLp.toLp 2 (fun j : Fin d => (m j : ℝ) / L)

@[simp]
theorem latticeFreqND_apply {d : ℕ} (L : ℝ) (m : Fin d → ℤ) (j : Fin d) :
    latticeFreqND L m j = (m j : ℝ) / L := rfl

theorem inner_latticeFreqND {d : ℕ} (L : ℝ) (m : Fin d → ℤ) (x : Rd d) :
    ⟪latticeFreqND L m, x⟫ = ∑ j : Fin d, ((m j : ℝ) / L) * x j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, latticeFreqND_apply]
  ring

theorem norm_sq_latticeFreqND {d : ℕ} (L : ℝ) (m : Fin d → ℤ) :
    ‖latticeFreqND L m‖ ^ 2 = ∑ j : Fin d, ((m j : ℝ) / L) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_latticeFreqND]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [latticeFreqND_apply, sq]

theorem abs_coord_div_le_norm_latticeFreqND {d : ℕ} (L : ℝ) (m : Fin d → ℤ) (j : Fin d) :
    |(m j : ℝ) / L| ≤ ‖latticeFreqND L m‖ := by
  have hsq : ((m j : ℝ) / L) ^ 2 ≤ ‖latticeFreqND L m‖ ^ 2 := by
    rw [norm_sq_latticeFreqND]
    exact Finset.single_le_sum (f := fun i : Fin d => ((m i : ℝ) / L) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at h1
  exact h1

/-- Finite integer frequency cube `[-K, K]ᵈ ⊂ ℤᵈ` of cardinality `(2 K + 1)ᵈ`. -/
def latticeCubeND (d K : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(K : ℤ)) (K : ℤ))

theorem mem_latticeCubeND {d K : ℕ} {m : Fin d → ℤ} :
    m ∈ latticeCubeND d K ↔ ∀ j : Fin d, -(K : ℤ) ≤ m j ∧ m j ≤ (K : ℤ) := by
  simp [latticeCubeND, Fintype.mem_piFinset, Finset.mem_Icc]

theorem card_latticeCubeND (d K : ℕ) :
    (latticeCubeND d K).card = (2 * K + 1) ^ d := by
  unfold latticeCubeND
  rw [Fintype.card_piFinset]
  have hIcc : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
    have h := Int.card_Icc_of_le (a := -(K : ℤ)) (b := (K : ℤ)) (by omega)
    omega
  simp [hIcc]

theorem norm_latticeFreqND_le_of_mem_latticeCubeND {d K : ℕ} {L : ℝ} (hL : 0 < L)
    {m : Fin d → ℤ} (hm : m ∈ latticeCubeND d K) :
    ‖latticeFreqND L m‖ ≤ Real.sqrt d * (K : ℝ) / L := by
  have hm' := mem_latticeCubeND.mp hm
  have hsq : ‖latticeFreqND L m‖ ^ 2 ≤ (Real.sqrt d * (K : ℝ) / L) ^ 2 := by
    rw [norm_sq_latticeFreqND]
    have hterm : ∀ j : Fin d, ((m j : ℝ) / L) ^ 2 ≤ ((K : ℝ) / L) ^ 2 := fun j => by
      have habs : |(m j : ℝ)| ≤ (K : ℝ) := abs_le.mpr ⟨by exact_mod_cast (hm' j).1,
        by exact_mod_cast (hm' j).2⟩
      have hdiv : |(m j : ℝ) / L| ≤ (K : ℝ) / L := by
        rw [abs_div, abs_of_pos hL]
        exact div_le_div_of_nonneg_right habs hL.le
      calc ((m j : ℝ) / L) ^ 2 = |(m j : ℝ) / L| ^ 2 := (sq_abs _).symm
        _ ≤ ((K : ℝ) / L) ^ 2 := by gcongr
    calc ∑ j : Fin d, ((m j : ℝ) / L) ^ 2
        ≤ ∑ _j : Fin d, ((K : ℝ) / L) ^ 2 := Finset.sum_le_sum fun j _ => hterm j
      _ = (d : ℝ) * ((K : ℝ) / L) ^ 2 := by simp
      _ = (Real.sqrt d * (K : ℝ) / L) ^ 2 := by
          rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          ring
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  exact h1

theorem div_le_norm_latticeFreqND_of_notMem_latticeCubeND {d K : ℕ} {L : ℝ} (hL : 0 < L)
    {m : Fin d → ℤ} (hm : m ∉ latticeCubeND d K) :
    ((K : ℝ) + 1) / L ≤ ‖latticeFreqND L m‖ := by
  rw [mem_latticeCubeND] at hm
  push Not at hm
  obtain ⟨j, hj⟩ := hm
  have habs_int : (K : ℤ) + 1 ≤ |m j| := by
    by_cases hneg : -(K : ℤ) ≤ m j
    · have hgt : (K : ℤ) < m j := hj hneg
      rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_neg (by omega)]
      omega
  have habs : (K : ℝ) + 1 ≤ |(m j : ℝ)| := by
    have hcast : (((K : ℤ) + 1 : ℤ) : ℝ) ≤ (|m j| : ℝ) := by exact_mod_cast habs_int
    simpa [Int.cast_abs] using hcast
  calc ((K : ℝ) + 1) / L
      ≤ |(m j : ℝ)| / L := div_le_div_of_nonneg_right habs hL.le
    _ = |(m j : ℝ) / L| := by rw [abs_div, abs_of_pos hL]
    _ ≤ ‖latticeFreqND L m‖ := abs_coord_div_le_norm_latticeFreqND L m j

/-- Exact Lebesgue volume of the `d`-dimensional coordinate box `boxSetND b L`:
`volume Q_L = L^d`. -/
theorem volume_boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {L : ℝ} (hL : 0 < L) :
    (volume : Measure (Rd d)) (boxSetND b L) = ENNReal.ofReal (L ^ d) := by
  have hmap := congrArg (fun μ : Measure (Rd d) => μ Set.univ) (map_torusToBoxND_eq b hL)
  rw [Measure.map_apply (measurable_torusToBoxND b L) MeasurableSet.univ, Set.preimage_univ,
    measure_univ, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_eq_mul] at hmap
  have hmul : ENNReal.ofReal (L ^ d) * (ENNReal.ofReal ((L ^ d)⁻¹) * volume (boxSetND b L)) =
      ENNReal.ofReal (L ^ d) * 1 := congrArg (ENNReal.ofReal (L ^ d) * ·) hmap.symm
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hL.le d),
    mul_inv_cancel₀ (pow_pos hL d).ne', ENNReal.ofReal_one, one_mul, mul_one] at hmul
  exact hmul

theorem torusToBoxND_mem_boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {L : ℝ} (hL : 0 < L) (τ : UnitAddTorus (Fin d)) :
    torusToBoxND b L τ ∈ boxSetND b L := by
  intro j
  unfold torusToBoxND
  have hcoord : ⟪b j, b.repr.symm (WithLp.toLp 2 (fun i =>
      L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (-1 / 2 : ℝ)) τ).1 i))⟫ =
      L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (-1 / 2 : ℝ)) τ).1 j := by
    rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [hcoord]
  have hmem := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (-1 / 2 : ℝ)) τ).2 j
  simp only [Set.mem_Ioc] at hmem ⊢
  exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩

theorem torusToBoxND_canonBasis_apply {d : ℕ} (L : ℝ) (τ : UnitAddTorus (Fin d)) (j : Fin d) :
    torusToBoxND (canonBasis d) L τ j =
      L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (-1 / 2 : ℝ)) τ).1 j := by
  have h1 : torusToBoxND (canonBasis d) L τ j =
      ((canonBasis d).repr (torusToBoxND (canonBasis d) L τ)) j := rfl
  rw [h1]
  unfold torusToBoxND
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem mFourier_eq_exp_inner_torusToBoxND {d : ℕ} {L : ℝ} (hL : 0 < L)
    (m : Fin d → ℤ) (τ : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier m τ =
      Complex.exp (2 * Real.pi * Complex.I *
        (⟪latticeFreqND L m, torusToBoxND (canonBasis d) L τ⟫ : ℂ)) := by
  let b0 : Fin d → ℝ := fun _ => (-1 / 2 : ℝ)
  let y := UnitAddTorus.measurableEquivPiIoc b0 τ
  have hτ : (fun j : Fin d => (y.1 j : UnitAddCircle)) = τ := by
    simpa only [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] using
      (UnitAddTorus.measurableEquivPiIoc b0).symm_apply_apply τ
  have hinner : ⟪latticeFreqND L m, torusToBoxND (canonBasis d) L τ⟫ =
      ∑ j : Fin d, (m j : ℝ) * y.1 j := by
    rw [inner_latticeFreqND]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [torusToBoxND_canonBasis_apply]
    dsimp only [y, b0]
    field_simp [hL.ne']
  rw [hinner]
  conv_lhs => rw [← hτ]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem mFourier_neg_eq_exp_neg_inner_torusToBoxND {d : ℕ} {L : ℝ} (hL : 0 < L)
    (m : Fin d → ℤ) (τ : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier (-m) τ =
      Complex.exp (((-2 * Real.pi *
        ⟪torusToBoxND (canonBasis d) L τ, latticeFreqND L m⟫ : ℝ) : ℂ) * Complex.I) := by
  rw [mFourier_eq_exp_inner_torusToBoxND hL (-m) τ]
  congr 1
  have hneg : ⟪latticeFreqND L (-m), torusToBoxND (canonBasis d) L τ⟫ =
      -⟪torusToBoxND (canonBasis d) L τ, latticeFreqND L m⟫ := by
    rw [real_inner_comm (latticeFreqND L m) (torusToBoxND (canonBasis d) L τ),
      inner_latticeFreqND, inner_latticeFreqND, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  rw [hneg]
  push_cast
  ring

/-- **100% Integral-Free, Finite-Sum Spatial Fourier Synthesis Function on
`boxSetND (canonBasis d) L`:**
$$\mathcal{S}_{L, S}(F_{\mathrm{est}})(x)
  := \mathbf{1}_{Q_L}(x) \cdot L^{-d} \sum_{m \in S} F_{\mathrm{est}}(m / L)\,
     e^{2\pi i \langle m / L, \, x \rangle}.$$
Evaluates ONLY finitely many point values `F_est (latticeFreqND L m)` (`m ∈ S`) and requires
**ZERO measurability, ZERO integrability, and ZERO continuity hypotheses on `F_est`**! -/
noncomputable def fullyDiscreteSynthFunND {d : ℕ} (L : ℝ) (S : Finset (Fin d → ℤ))
    (F_est : Rd d → ℂ) (x : Rd d) : ℂ :=
  (boxSetND (canonBasis d) L).indicator
    (fun y => ((L ^ d : ℝ) : ℂ)⁻¹ *
      ∑ m ∈ S, F_est (latticeFreqND L m) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪latticeFreqND L m, y⟫ : ℂ))) x

/-- **Unconditional `L²(ℝᵈ)` Membership of `fullyDiscreteSynthFunND` (`ZERO` Hypotheses on
`F_est`!):**
for EVERY `L > 0`, EVERY finite lattice set `S`, and EVERY completely arbitrary function
`F_est : Rd d → ℂ`, `fullyDiscreteSynthFunND L S F_est ∈ L²(ℝᵈ)`! -/
theorem memLp_two_fullyDiscreteSynthFunND {d : ℕ} {L : ℝ} (hL : 0 < L)
    (S : Finset (Fin d → ℤ)) (F_est : Rd d → ℂ) :
    MemLp (fullyDiscreteSynthFunND L S F_est) 2 (volume : Measure (Rd d)) := by
  let Q := boxSetND (canonBasis d) L
  have hQ : MeasurableSet Q := measurableSet_boxSetND (canonBasis d) L
  let g : Rd d → ℂ := fun y => ((L ^ d : ℝ) : ℂ)⁻¹ *
    ∑ m ∈ S, F_est (latticeFreqND L m) *
      Complex.exp (2 * Real.pi * Complex.I * (⟪latticeFreqND L m, y⟫ : ℂ))
  have hg_cont : Continuous g := by
    have hsum : Continuous (fun y : Rd d => ∑ m ∈ S, F_est (latticeFreqND L m) *
        Complex.exp (2 * Real.pi * Complex.I * (⟪latticeFreqND L m, y⟫ : ℂ))) := by
      refine Finset.induction_on S (by simp only [Finset.sum_empty]; exact continuous_const) ?_
      intro a s ha ih
      simp_rw [Finset.sum_insert ha]
      have ha_cont : Continuous (fun y : Rd d => F_est (latticeFreqND L a) *
          Complex.exp (2 * Real.pi * Complex.I * (⟪latticeFreqND L a, y⟫ : ℂ))) :=
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
      exact ha_cont.add ih
    exact continuous_const.mul hsum
  let B : ℝ := (L ^ d)⁻¹ * ∑ m ∈ S, ‖F_est (latticeFreqND L m)‖
  have hg_bound : ∀ y : Rd d, ‖g y‖ ≤ B := fun y => by
    dsimp only [g, B]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hL d)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul]
    have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (⟪latticeFreqND L m, y⟫ : ℂ))‖ = 1 := by
      have harg : 2 * Real.pi * Complex.I * (⟪latticeFreqND L m, y⟫ : ℂ) =
          (((2 * Real.pi * ⟪latticeFreqND L m, y⟫ : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, mul_one]
  have hfin : IsFiniteMeasure ((volume : Measure (Rd d)).restrict Q) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, volume_boxSetND (canonBasis d) hL]
    exact ENNReal.ofReal_lt_top
  have hmem_restrict : MemLp g 2 ((volume : Measure (Rd d)).restrict Q) :=
    MemLp.of_bound hg_cont.aestronglyMeasurable B (Eventually.of_forall hg_bound)
  exact (memLp_indicator_iff_restrict hQ.nullMeasurableSet).mpr hmem_restrict

/-- Concrete `L²(ℝᵈ)` element produced by `fullyDiscreteSynthFunND` with **ZERO** hypotheses on
`F_est`. -/
noncomputable def fullyDiscreteSynthL2ND {d : ℕ} {L : ℝ} (hL : 0 < L)
    (S : Finset (Fin d → ℤ)) (F_est : Rd d → ℂ) : L2R d :=
  (memLp_two_fullyDiscreteSynthFunND hL S F_est).toLp (fullyDiscreteSynthFunND L S F_est)

/-- Pullback of `contrastExtND X η` to `L²(UnitAddTorus (Fin d))`. -/
theorem memLp_torusContrastExtND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {L : ℝ} (hL : 0 < L) (η : LInfRd d X) :
    MemLp (fun τ : UnitAddTorus (Fin d) => contrastExtND X η (torusToBoxND (canonBasis d) L τ))
      2 (torusMeasureND d) := by
  have heq : (fun τ : UnitAddTorus (Fin d) => contrastExtND X η (torusToBoxND (canonBasis d) L τ)) =
      torusContrastFunND 1 η (canonBasis d) L := by
    ext τ
    simp [torusContrastFunND, contrastExtND]
  rw [heq]
  refine MemLp.of_bound (aestronglyMeasurable_torusContrastFunND 1 hX η (canonBasis d) hL)
    ‖η‖ ?_
  filter_upwards [ae_norm_torusContrastFunND_le 1 hX η (canonBasis d) hL] with τ hτ
  simpa using hτ

/-- `L²(𝕋ᵈ)` element representing the box pullback `τ ↦ contrastExtND X η (torusToBoxND b L τ)`. -/
noncomputable def torusContrastExtL2ND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {L : ℝ} (hL : 0 < L) (η : LInfRd d X) : L2TorusND d :=
  (memLp_torusContrastExtND hX hL η).toLp
    (fun τ => contrastExtND X η (torusToBoxND (canonBasis d) L τ))

/-- **Exact Torus–Fourier Coefficient Identity:**
for any compactly supported contrast `η ∈ L^∞(X)` with `X ⊆ closedBall 0 R ⊂ Q_L`, the `m`-th
Fourier series coefficient of its torus pullback `g_η` equals `L⁻ᵈ` times the EXACT continuous `ℝᵈ`
Fourier transform `𝓕 (contrastExtND X η)` evaluated at the discrete lattice frequency `m / L`! -/
theorem mFourierCoeff_torusContrastExtL2ND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {L : ℝ} (hRL : 2 * R < L) (η : LInfRd d X) (m : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
        (torusContrastExtL2ND hX (by linarith : 0 < L) η : UnitAddTorus (Fin d) → ℂ) m =
      ((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m) := by
  have hL : 0 < L := by linarith
  have hvol_eq : (volume : Measure (UnitAddTorus (Fin d))) = torusMeasureND d := rfl
  unfold UnitAddTorus.mFourierCoeff
  have h1 : ∫ τ, UnitAddTorus.mFourier (-m) τ •
        (torusContrastExtL2ND hX hL η : UnitAddTorus (Fin d) → ℂ) τ =
      ∫ τ, Complex.exp (((-2 * Real.pi *
          ⟪torusToBoxND (canonBasis d) L τ, latticeFreqND L m⟫ : ℝ) : ℂ) * Complex.I) *
        contrastExtND X η (torusToBoxND (canonBasis d) L τ) ∂(torusMeasureND d) := by
    rw [hvol_eq]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_torusContrastExtND hX hL η).coeFn_toLp] with τ hτ
    dsimp only [torusContrastExtL2ND]
    rw [hτ, smul_eq_mul, mFourier_neg_eq_exp_neg_inner_torusToBoxND hL m τ]
  rw [h1]
  let f_box : Rd d → ℂ := fun x =>
    Complex.exp (((-2 * Real.pi * ⟪x, latticeFreqND L m⟫ : ℝ) : ℂ) * Complex.I) *
      contrastExtND X η x
  have hf_meas : AEStronglyMeasurable f_box
      ((volume : Measure (Rd d)).restrict (boxSetND (canonBasis d) L)) := by
    have hcont : Continuous (fun x : Rd d =>
        Complex.exp (((-2 * Real.pi * ⟪x, latticeFreqND L m⟫ : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
    have hη_meas : AEStronglyMeasurable (contrastExtND X η) (volume : Measure (Rd d)) :=
      (aestronglyMeasurable_indicator_iff hX).mpr (Lp.aestronglyMeasurable η)
    exact (hcont.aestronglyMeasurable.mul hη_meas).restrict
  have hpull := integral_torusToBoxND (canonBasis d) hL hf_meas
  change ∫ τ, f_box (torusToBoxND (canonBasis d) L τ) ∂(torusMeasureND d) = _
  rw [hpull, Complex.real_smul]
  congr 1
  · push_cast; rfl
  · have hX_sub_Q : X ⊆ boxSetND (canonBasis d) L :=
      hXsub.trans (closedBall_subset_boxSetND hRL (canonBasis d))
    have hset : ∫ x in boxSetND (canonBasis d) L, f_box x = ∫ x, f_box x := by
      rw [← integral_indicator (measurableSet_boxSetND (canonBasis d) L)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hxQ : x ∈ boxSetND (canonBasis d) L
      · rw [Set.indicator_of_mem hxQ]
      · have hxX : x ∉ X := fun h => hxQ (hX_sub_Q h)
        rw [Set.indicator_of_notMem hxQ]
        simp [f_box, contrastExtND, Set.indicator_of_notMem hxX]
    rw [hset, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [f_box, smul_eq_mul]

/-- Exact finite-sum torus polynomial corresponding to `fullyDiscreteSynthL2ND hL S F_est`. -/
noncomputable def torusSynthPolyL2ND {d : ℕ} (L : ℝ) (S : Finset (Fin d → ℤ))
    (F_est : Rd d → ℂ) : L2TorusND d :=
  ∑ m ∈ S, (((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m)) •
    UnitAddTorus.mFourierLp (d := Fin d) 2 m

private theorem torusSynthPolyL2ND_ae_eq {d : ℕ} {L : ℝ} (hL : 0 < L)
    (S : Finset (Fin d → ℤ)) (F_est : Rd d → ℂ) :
    ∀ᵐ τ ∂(torusMeasureND d),
      (torusSynthPolyL2ND L S F_est : UnitAddTorus (Fin d) → ℂ) τ =
        fullyDiscreteSynthFunND L S F_est (torusToBoxND (canonBasis d) L τ) := by
  have hsum_ae : ∀ᵐ τ ∂(torusMeasureND d),
      (torusSynthPolyL2ND L S F_est : UnitAddTorus (Fin d) → ℂ) τ =
        ∑ m ∈ S, (((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m)) *
          UnitAddTorus.mFourier m τ := by
    unfold torusSynthPolyL2ND
    refine Finset.induction_on S ?_ ?_
    · simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℂ 2 (torusMeasureND d)] with τ hτ
      exact hτ
    · intro a s ha ih
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add
          ((((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L a)) •
            UnitAddTorus.mFourierLp (d := Fin d) 2 a)
          (∑ m ∈ s, (((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m)) •
            UnitAddTorus.mFourierLp (d := Fin d) 2 m),
        Lp.coeFn_smul (((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L a))
          (UnitAddTorus.mFourierLp (d := Fin d) 2 a),
        UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 a, ih] with τ hadd hsmul hfou hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hfou, hih]
  filter_upwards [hsum_ae] with τ hτ
  rw [hτ]
  unfold fullyDiscreteSynthFunND
  rw [Set.indicator_of_mem (torusToBoxND_mem_boxSetND (canonBasis d) hL τ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mFourier_eq_exp_inner_torusToBoxND hL m τ]
  ring

private theorem lp_finset_sum_apply {ι : Type*} (S : Finset ι) (f : ι → lp (fun _ : ι => ℂ) 2)
    (m : ι) : (∑ n ∈ S, f n : lp (fun _ : ι => ℂ) 2) m = ∑ n ∈ S, f n m := by
  classical
  refine Finset.induction_on S (by simp) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private theorem mFourierCoeff_torusSynthPolyL2ND {d : ℕ} (L : ℝ)
    (S : Finset (Fin d → ℤ)) (F_est : Rd d → ℂ) (m : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (torusSynthPolyL2ND L S F_est : UnitAddTorus (Fin d) → ℂ) m =
      if m ∈ S then ((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m) else 0 := by
  rw [← UnitAddTorus.mFourierBasis_repr]
  unfold torusSynthPolyL2ND
  rw [map_sum, lp_finset_sum_apply]
  have hterm : ∀ n ∈ S,
      ((UnitAddTorus.mFourierBasis (d := Fin d)).repr
        ((((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L n)) •
          UnitAddTorus.mFourierLp (d := Fin d) 2 n)) m =
        if m = n then ((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L n) else 0 := by
    intro n _
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      ← UnitAddTorus.coe_mFourierBasis (d := Fin d), HilbertBasis.repr_self]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [lp.single_apply, hmn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq S m]

/-- **Exact Parseval `L²(ℝᵈ)` Error Identity for Finite-Sum Lattice Reconstruction (`∀ d ≥ 3`):**
splits the exact squared `L²(ℝᵈ)` error into the finite discrete frequency estimation error on `S`
plus the periodic lattice Sobolev tail outside `S` — with **ZERO** continuous integrals and
**ZERO** measurability hypotheses on `F_est`! -/
theorem norm_fullyDiscreteSynthL2ND_sub_sq {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {L : ℝ} (hRL : 2 * R < L) (η : LInfRd d X)
    (S : Finset (Fin d → ℤ)) (F_est : Rd d → ℂ) :
    ‖fullyDiscreteSynthL2ND (by linarith : 0 < L) S F_est - contrastExtL2ND hX hR hXsub η‖ ^ 2 =
      (L ^ d)⁻¹ * ∑ m ∈ S,
          ‖F_est (latticeFreqND L m) - 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 +
        L ^ d * ∑' m : Fin d → ℤ, ((S : Set (Fin d → ℤ))ᶜ).indicator
          (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m := by
  have hL : 0 < L := by linarith
  have hX_sub_Q : X ⊆ boxSetND (canonBasis d) L :=
    hXsub.trans (closedBall_subset_boxSetND hRL (canonBasis d))
  let u_R : L2R d := fullyDiscreteSynthL2ND hL S F_est - contrastExtL2ND hX hR hXsub η
  let u_T : L2TorusND d := torusSynthPolyL2ND L S F_est - torusContrastExtL2ND hX hL η
  -- Step 1: exact box-to-torus `L²` norm scaling `‖u_R‖² = L^d · ∫ ‖u_T τ‖²`.
  have hnorm_scale : ‖u_R‖ ^ 2 = L ^ d * ∫ τ, ‖(u_T : UnitAddTorus (Fin d) → ℂ) τ‖ ^ 2
      ∂(torusMeasureND d) := by
    have hR_int : ‖u_R‖ ^ 2 = ∫ x in boxSetND (canonBasis d) L,
        ‖fullyDiscreteSynthFunND L S F_est x - contrastExtND X η x‖ ^ 2 := by
      rw [norm_sq_eq_integral_norm_sq_L2Rd]
      have hae : ∀ᵐ x : Rd d ∂volume,
          ‖(u_R : Rd d → ℂ) x‖ ^ 2 = (boxSetND (canonBasis d) L).indicator
            (fun y => ‖fullyDiscreteSynthFunND L S F_est y - contrastExtND X η y‖ ^ 2) x := by
        filter_upwards [Lp.coeFn_sub (fullyDiscreteSynthL2ND hL S F_est)
            (contrastExtL2ND hX hR hXsub η),
          (memLp_two_fullyDiscreteSynthFunND hL S F_est).coeFn_toLp,
          (memLp_two_contrastExtND hX hR hXsub η).coeFn_toLp] with x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply]
        dsimp only [fullyDiscreteSynthL2ND, contrastExtL2ND]
        rw [hx2, hx3]
        by_cases hxQ : x ∈ boxSetND (canonBasis d) L
        · rw [Set.indicator_of_mem hxQ]
        · have hxX : x ∉ X := fun h => hxQ (hX_sub_Q h)
          rw [Set.indicator_of_notMem hxQ]
          simp [fullyDiscreteSynthFunND, contrastExtND, Set.indicator_of_notMem hxQ,
            Set.indicator_of_notMem hxX]
      rw [integral_congr_ae hae, integral_indicator (measurableSet_boxSetND (canonBasis d) L)]
    have hT_int : ∫ τ, ‖(u_T : UnitAddTorus (Fin d) → ℂ) τ‖ ^ 2 ∂(torusMeasureND d) =
        ∫ τ, ‖fullyDiscreteSynthFunND L S F_est (torusToBoxND (canonBasis d) L τ) -
            contrastExtND X η (torusToBoxND (canonBasis d) L τ)‖ ^ 2 ∂(torusMeasureND d) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (torusSynthPolyL2ND L S F_est) (torusContrastExtL2ND hX hL η),
        torusSynthPolyL2ND_ae_eq hL S F_est,
        (memLp_torusContrastExtND hX hL η).coeFn_toLp] with τ h1 h2 h3
      rw [h1, Pi.sub_apply, h2]
      dsimp only [torusContrastExtL2ND]
      rw [h3]
    have hmeas_sq : AEStronglyMeasurable
        (fun x : Rd d => ‖fullyDiscreteSynthFunND L S F_est x - contrastExtND X η x‖ ^ 2)
        ((volume : Measure (Rd d)).restrict (boxSetND (canonBasis d) L)) := by
      have h1 := (memLp_two_fullyDiscreteSynthFunND hL S F_est).aestronglyMeasurable
      have h2 := (memLp_two_contrastExtND hX hR hXsub η).aestronglyMeasurable
      exact (((h1.sub h2).norm).pow 2).restrict
    have hpull := integral_torusToBoxND (canonBasis d) hL hmeas_sq
    rw [hT_int, hpull, smul_eq_mul, hR_int, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos hL d).ne', one_mul]
  -- Step 2: Parseval on `UnitAddTorus (Fin d)` and split into `S` and `Sᶜ`.
  have hcoeff : ∀ m : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff (u_T : UnitAddTorus (Fin d) → ℂ) m =
        (if m ∈ S then ((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m) else 0) -
          ((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m) := fun m => by
    rw [← UnitAddTorus.mFourierBasis_repr]
    dsimp only [u_T]
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, UnitAddTorus.mFourierBasis_repr,
      UnitAddTorus.mFourierBasis_repr, mFourierCoeff_torusSynthPolyL2ND,
      mFourierCoeff_torusContrastExtL2ND hX hR hXsub hRL η m]
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff u_T
  have hsum_all : Summable (fun m : Fin d → ℤ =>
      ‖UnitAddTorus.mFourierCoeff (u_T : UnitAddTorus (Fin d) → ℂ) m‖ ^ 2) :=
    hparseval.summable
  have hsplit : ∫ τ, ‖(u_T : UnitAddTorus (Fin d) → ℂ) τ‖ ^ 2 ∂(torusMeasureND d) =
      (∑ m ∈ S, ‖UnitAddTorus.mFourierCoeff (u_T : UnitAddTorus (Fin d) → ℂ) m‖ ^ 2) +
        ∑' m : Fin d → ℤ, ((S : Set (Fin d → ℤ))ᶜ).indicator
          (fun m => ‖UnitAddTorus.mFourierCoeff (u_T : UnitAddTorus (Fin d) → ℂ) m‖ ^ 2) m := by
    let f : (Fin d → ℤ) → ℝ := fun m =>
      ‖UnitAddTorus.mFourierCoeff (u_T : UnitAddTorus (Fin d) → ℂ) m‖ ^ 2
    have hS_sum : Summable ((S : Set (Fin d → ℤ)).indicator f) :=
      summable_of_ne_finset_zero (s := S) fun m hm => Set.indicator_of_notMem hm f
    have hSc_sum : Summable (((S : Set (Fin d → ℤ))ᶜ).indicator f) := by
      refine Summable.of_nonneg_of_le (fun m => Set.indicator_nonneg (fun _ _ => sq_nonneg _) m)
        (fun m => ?_) hsum_all
      by_cases hm : m ∈ (S : Set (Fin d → ℤ))ᶜ
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm]; exact sq_nonneg _
    have hadd : (fun m => (S : Set (Fin d → ℤ)).indicator f m +
        ((S : Set (Fin d → ℤ))ᶜ).indicator f m) = f := by
      ext m
      by_cases hm : m ∈ S
      · simp [Set.indicator_of_mem hm, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm)]
      · simp [Set.indicator_of_notMem hm, Set.indicator_of_mem (Set.mem_compl hm)]
    have hfin_eq : ∑' m, (S : Set (Fin d → ℤ)).indicator f m = ∑ m ∈ S, f m := by
      rw [tsum_eq_sum (s := S) (fun m hm => Set.indicator_of_notMem hm f)]
      exact Finset.sum_congr rfl fun m hm => Set.indicator_of_mem hm f
    calc ∫ τ, ‖(u_T : UnitAddTorus (Fin d) → ℂ) τ‖ ^ 2 ∂(torusMeasureND d)
        = ∑' m, f m := hparseval.tsum_eq.symm
      _ = ∑' m, ((S : Set (Fin d → ℤ)).indicator f m +
            ((S : Set (Fin d → ℤ))ᶜ).indicator f m) := by rw [hadd]
      _ = (∑' m, (S : Set (Fin d → ℤ)).indicator f m) +
            ∑' m, ((S : Set (Fin d → ℤ))ᶜ).indicator f m := hS_sum.tsum_add hSc_sum
      _ = (∑ m ∈ S, f m) + ∑' m, ((S : Set (Fin d → ℤ))ᶜ).indicator f m := by rw [hfin_eq]
  have hS_term : L ^ d * ∑ m ∈ S,
        ‖UnitAddTorus.mFourierCoeff (u_T : UnitAddTorus (Fin d) → ℂ) m‖ ^ 2 =
      (L ^ d)⁻¹ * ∑ m ∈ S,
        ‖F_est (latticeFreqND L m) - 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 := by
    have hinner : ∑ m ∈ S, ‖UnitAddTorus.mFourierCoeff (u_T : UnitAddTorus (Fin d) → ℂ) m‖ ^ 2 =
        ((L ^ d)⁻¹) ^ 2 * ∑ m ∈ S,
          ‖F_est (latticeFreqND L m) - 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hite : (if m ∈ S then ((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m) else 0) =
          ((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m) := by split_ifs; rfl
      rw [hcoeff m, hite, ← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (pow_pos hL d), mul_pow]
    rw [hinner, ← mul_assoc]
    congr 1
    field_simp [(pow_pos hL d).ne']
  have hSc_term : ∑' m : Fin d → ℤ, ((S : Set (Fin d → ℤ))ᶜ).indicator
        (fun m => ‖UnitAddTorus.mFourierCoeff (u_T : UnitAddTorus (Fin d) → ℂ) m‖ ^ 2) m =
      ∑' m : Fin d → ℤ, ((S : Set (Fin d → ℤ))ᶜ).indicator
        (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m := by
    refine tsum_congr fun m => ?_
    by_cases hm : m ∈ S
    · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm)]
    · have hite : (if m ∈ S then ((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m) else 0) = 0 := by
        split_ifs; rfl
      simp only [Set.indicator_of_mem (Set.mem_compl hm), hcoeff m, hite, zero_sub, norm_neg]
  rw [hnorm_scale, hsplit, mul_add, hS_term, hSc_term]

/-- **Discrete Periodic `H^α(Q_L)` Cube Reconstruction Error Bound (`ZERO` Integrals, `ZERO`
Measurability on `F_est`!):**
with `K := ⌊L · ρ / √d⌋`, `1 ≤ L · ρ`, uniform pointwise error `≤ ε` on the finite cube
`latticeCubeND d K`, and periodic `H^α(Q_L)` Sobolev energy `≤ S_H²`, the finite-sum lattice
reconstructor achieves the exact bandlimited–Sobolev error balance:
$$\|\mathcal{S}_{L, [-K,K]^d}(F_{\mathrm{est}}) - \eta_{L^2}\|_{L^2(\mathbb{R}^d)}
  \le 3^{d/2} \varepsilon \rho^{d/2} + d^{\alpha/2} S_H \rho^{-\alpha}.$$ -/
theorem norm_fullyDiscreteSynthL2ND_cube_sub_le {d : ℕ} (hd : 1 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {α S_H ρ ε : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hρ : 0 < ρ)
    (hLρ : 1 ≤ L * ρ) (hε : 0 ≤ ε)
    (hsob_sum : Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2))
    (hsob_le : L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2)
    (F_est : Rd d → ℂ)
    (hF_err : ∀ m ∈ latticeCubeND d (Nat.floor (L * ρ / Real.sqrt d)),
      ‖F_est (latticeFreqND L m) - 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ≤ ε) :
    ‖fullyDiscreteSynthL2ND (by linarith : 0 < L)
        (latticeCubeND d (Nat.floor (L * ρ / Real.sqrt d))) F_est -
        contrastExtL2ND hX hR hXsub η‖ ≤
      (3 : ℝ) ^ ((d : ℝ) / 2) * ε * ρ ^ ((d : ℝ) / 2) +
        (Real.sqrt d) ^ α * S_H / ρ ^ α := by
  have hL : 0 < L := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsqd_ge1 : 1 ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]
    exact_mod_cast hd
  have hsqd_pos : 0 < Real.sqrt d := lt_of_lt_of_le one_pos hsqd_ge1
  set K : ℕ := Nat.floor (L * ρ / Real.sqrt d)
  set S := latticeCubeND d K
  have hK_le : (K : ℝ) ≤ L * ρ := by
    calc (K : ℝ) ≤ L * ρ / Real.sqrt d := Nat.floor_le (by positivity)
      _ ≤ L * ρ / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hsqd_ge1
      _ = L * ρ := div_one _
  have h2K1_le : (2 * (K : ℝ) + 1) ≤ 3 * L * ρ := by linarith
  have hterm1 : (L ^ d)⁻¹ * ∑ m ∈ S,
        ‖F_est (latticeFreqND L m) - 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤
      ((3 : ℝ) ^ ((d : ℝ) / 2) * ε * ρ ^ ((d : ℝ) / 2)) ^ 2 := by
    have hsum_le : ∑ m ∈ S,
          ‖F_est (latticeFreqND L m) - 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤
        ((S.card : ℕ) : ℝ) * ε ^ 2 := by
      calc ∑ m ∈ S,
            ‖F_est (latticeFreqND L m) - 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2
          ≤ ∑ _m ∈ S, ε ^ 2 := Finset.sum_le_sum fun m hm => by
            exact pow_le_pow_left₀ (norm_nonneg _) (hF_err m hm) 2
        _ = ((S.card : ℕ) : ℝ) * ε ^ 2 := by simp
    have hcard_eq : ((S.card : ℕ) : ℝ) = (2 * (K : ℝ) + 1) ^ d := by
      dsimp only [S]
      rw [card_latticeCubeND]
      push_cast
      rfl
    have hpow_le : (L ^ d)⁻¹ * (2 * (K : ℝ) + 1) ^ d ≤ (3 * ρ) ^ d := by
      rw [← inv_pow, ← mul_pow]
      have hbase : L⁻¹ * (2 * (K : ℝ) + 1) ≤ 3 * ρ := by
        rw [inv_mul_eq_div, div_le_iff₀ hL]
        linarith
      exact pow_le_pow_left₀ (by positivity) hbase d
    have hrhs : (3 * ρ) ^ d * ε ^ 2 = ((3 : ℝ) ^ ((d : ℝ) / 2) * ε * ρ ^ ((d : ℝ) / 2)) ^ 2 := by
      have h3sq : ((3 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (3 : ℝ) ^ d := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
        have hd2 : ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
        rw [hd2, Real.rpow_natCast]
      have hρsq : (ρ ^ ((d : ℝ) / 2)) ^ 2 = ρ ^ d := by
        rw [← Real.rpow_natCast (ρ ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hρ.le]
        have hd2 : ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
        rw [hd2, Real.rpow_natCast]
      rw [mul_pow, mul_pow, mul_pow, h3sq, hρsq]
      ring
    calc (L ^ d)⁻¹ * ∑ m ∈ S,
            ‖F_est (latticeFreqND L m) - 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2
        ≤ (L ^ d)⁻¹ * (((S.card : ℕ) : ℝ) * ε ^ 2) := by gcongr
      _ = ((L ^ d)⁻¹ * (2 * (K : ℝ) + 1) ^ d) * ε ^ 2 := by rw [hcard_eq]; ring
      _ ≤ (3 * ρ) ^ d * ε ^ 2 := by gcongr
      _ = ((3 : ℝ) ^ ((d : ℝ) / 2) * ε * ρ ^ ((d : ℝ) / 2)) ^ 2 := hrhs
  have hterm2 : L ^ d * ∑' m : Fin d → ℤ, ((S : Set (Fin d → ℤ))ᶜ).indicator
        (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m ≤
      ((Real.sqrt d) ^ α * S_H / ρ ^ α) ^ 2 := by
    have hlow : ∀ m ∉ S, ρ / Real.sqrt d ≤ ‖latticeFreqND L m‖ := fun m hm => by
      have hlt : L * ρ / Real.sqrt d < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv : ρ / Real.sqrt d < ((K : ℝ) + 1) / L := by
        rw [lt_div_iff₀ hL]
        calc ρ / Real.sqrt d * L = L * ρ / Real.sqrt d := by ring
          _ < (K : ℝ) + 1 := hlt
      exact hdiv.le.trans (div_le_norm_latticeFreqND_of_notMem_latticeCubeND hL hm)
    have hpt : ∀ m : Fin d → ℤ,
        ((S : Set (Fin d → ℤ))ᶜ).indicator
          (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m ≤
        (ρ / Real.sqrt d) ^ (-(2 * α)) *
          (‖latticeFreqND L m‖ ^ (2 * α) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) := fun m => by
      by_cases hm : m ∈ S
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm)]
        positivity
      · rw [Set.indicator_of_mem (Set.mem_compl hm)]
        have h1 : (ρ / Real.sqrt d) ^ (2 * α) ≤ ‖latticeFreqND L m‖ ^ (2 * α) :=
          Real.rpow_le_rpow (by positivity) (hlow m hm) (by positivity)
        have hinv : (ρ / Real.sqrt d) ^ (-(2 * α)) * (ρ / Real.sqrt d) ^ (2 * α) = 1 := by
          rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
        calc ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2
            = 1 * ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 :=
              (one_mul _).symm
          _ = (ρ / Real.sqrt d) ^ (-(2 * α)) * ((ρ / Real.sqrt d) ^ (2 * α) *
                ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) := by
              rw [← mul_assoc, hinv, one_mul]
          _ ≤ (ρ / Real.sqrt d) ^ (-(2 * α)) * (‖latticeFreqND L m‖ ^ (2 * α) *
                ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) := by
              gcongr
    have hSc_sum : Summable (fun m : Fin d → ℤ => ((S : Set (Fin d → ℤ))ᶜ).indicator
        (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m) :=
      Summable.of_nonneg_of_le (fun m => Set.indicator_nonneg (fun _ _ => sq_nonneg _) m) hpt
        (hsob_sum.mul_left _)
    have htsum_le : ∑' m : Fin d → ℤ, ((S : Set (Fin d → ℤ))ᶜ).indicator
          (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m ≤
        (ρ / Real.sqrt d) ^ (-(2 * α)) *
          ∑' m : Fin d → ℤ, ‖latticeFreqND L m‖ ^ (2 * α) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 := by
      rw [← tsum_mul_left]
      exact hSc_sum.tsum_le_tsum hpt (hsob_sum.mul_left _)
    have hrhs2 : (ρ / Real.sqrt d) ^ (-(2 * α)) * S_H ^ 2 =
        ((Real.sqrt d) ^ α * S_H / ρ ^ α) ^ 2 := by
      have hsq_d : ((Real.sqrt d) ^ α) ^ 2 = (Real.sqrt d) ^ (2 * α) := by
        rw [← Real.rpow_natCast ((Real.sqrt d) ^ α) 2, ← Real.rpow_mul hsqd_pos.le]
        congr 1; push_cast; ring
      have hsq_ρ : (ρ ^ α) ^ 2 = ρ ^ (2 * α) := by
        rw [← Real.rpow_natCast (ρ ^ α) 2, ← Real.rpow_mul hρ.le]
        congr 1; push_cast; ring
      rw [Real.div_rpow hρ.le hsqd_pos.le, Real.rpow_neg hρ.le, Real.rpow_neg hsqd_pos.le,
        div_inv_eq_mul, div_pow, mul_pow, hsq_d, hsq_ρ]
      ring
    calc L ^ d * ∑' m : Fin d → ℤ, ((S : Set (Fin d → ℤ))ᶜ).indicator
            (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m
        ≤ L ^ d * ((ρ / Real.sqrt d) ^ (-(2 * α)) *
            ∑' m : Fin d → ℤ, ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_left htsum_le (by positivity)
      _ = (ρ / Real.sqrt d) ^ (-(2 * α)) * (L ^ d *
            ∑' m : Fin d → ℤ, ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) := by ring
      _ ≤ (ρ / Real.sqrt d) ^ (-(2 * α)) * S_H ^ 2 := by gcongr
      _ = ((Real.sqrt d) ^ α * S_H / ρ ^ α) ^ 2 := hrhs2
  set A : ℝ := (3 : ℝ) ^ ((d : ℝ) / 2) * ε * ρ ^ ((d : ℝ) / 2)
  set B : ℝ := (Real.sqrt d) ^ α * S_H / ρ ^ α
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hsq_le : ‖fullyDiscreteSynthL2ND hL S F_est - contrastExtL2ND hX hR hXsub η‖ ^ 2 ≤
      (A + B) ^ 2 := by
    rw [norm_fullyDiscreteSynthL2ND_sub_sq hX hR hXsub hRL η S F_est]
    nlinarith [hterm1, hterm2, mul_nonneg hA_nn hB_nn]
  have hrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (add_nonneg hA_nn hB_nn)] at hrt
  exact hrt

end DiscreteLatticeBoxTorusND

/-!
## Section 2: 100% Fully Discrete 2D DFT × `d`-Dim Lattice FFT Reconstruction (`∀ d ≥ 3`)
-/

section FullyDiscreteClosedFormReconND

/-- Explicit spatial lattice truncation order `K(δ) := ⌊L · ρ(δ) / √d⌋` for the `d`-dim FFT cube
`[-K(δ), K(δ)]ᵈ`. -/
noncomputable def fullyDiscreteSpatialOrderND (d : ℕ) (R k L α δ : ℝ) : ℕ :=
  Nat.floor (L * realSphereReconCutoffND d R k α δ / Real.sqrt d)

/-- Explicit minimum CGO scale `s_min_FD` guaranteeing BOTH Step 16's 2D DFT real-sphere bounds AND
`1 ≤ L · ρ(δ)` for EVERY box side `L > 0` (even `L < 1`). -/
noncomputable def fullyDiscreteMinScaleND (d : ℕ) (k L M_η α : ℝ) : ℝ :=
  max (max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi)
    (Real.pi * (max 1 L⁻¹) ^ ((2 * α + (d : ℝ)) / 2))

/-- Explicit noise threshold `δ_FD > 0` for the 100% fully discrete finite-sum closed-form
reconstructor (`∀ d ≥ 3`). -/
noncomputable def fullyDiscreteReconThresholdND (d : ℕ) (R k L M_η α : ℝ) : ℝ :=
  Real.exp (-(2 * realSphereReconRateConst R k * (fullyDiscreteMinScaleND d k L M_η α) ^ 2))

theorem fullyDiscreteReconThresholdND_pos (d : ℕ) (R k L M_η α : ℝ) :
    0 < fullyDiscreteReconThresholdND d R k L M_η α :=
  Real.exp_pos _

theorem fullyDiscreteReconThresholdND_le_realSphere (d : ℕ) {R k L M_η α : ℝ}
    (hR : 0 < R) (hk : k ≠ 0) :
    fullyDiscreteReconThresholdND d R k L M_η α ≤ realSphereReconLogThresholdND R k L M_η := by
  unfold fullyDiscreteReconThresholdND realSphereReconLogThresholdND
  apply Real.exp_le_exp.mpr
  have hc_pos : 0 < realSphereReconRateConst R k := by
    have hk_pos : 0 < |k| := abs_pos.mpr hk
    unfold realSphereReconRateConst; positivity
  have hs_le : max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi ≤
      fullyDiscreteMinScaleND d k L M_η α := le_max_left _ _
  have hs_nn : 0 ≤ max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi :=
    le_trans Real.pi_pos.le (le_max_right _ _)
  have hsq : (max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi) ^ 2 ≤
      (fullyDiscreteMinScaleND d k L M_η α) ^ 2 := pow_le_pow_left₀ hs_nn hs_le 2
  nlinarith

/-- Explicit polylogarithmic total physical measurement-complexity constant `C_tot` (independent of
`δ`) across BOTH spatial lattice frequencies `(2 K + 1)^d` AND angular 2D DFT nodes `M₁ · M₂`. -/
noncomputable def fullyDiscreteTotalSamplesConstND (d : ℕ) (R k L α : ℝ) : ℝ :=
  (3 * L) ^ d *
    (Real.pi * Real.sqrt (2 * realSphereReconRateConst R k)) ^
      (-(2 * (d : ℝ) / (2 * α + (d : ℝ)))) *
    dftSampleComplexityConstND R k

/-- Explicit Mandache-optimal closed-form logarithmic error constant `C_FD` (independent of `δ`)
for the 100% integral-free, measurability-free finite-sum reconstructor (`∀ d ≥ 3`). -/
noncomputable def fullyDiscreteReconLogConstND (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H : ℝ) : ℝ :=
  let c_recon := realSphereReconRateConst R k
  let s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  let C_amp := k ^ 2 * Real.sqrt (volume X).toReal * M_η *
    (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))
  let C_F := (k ^ 2)⁻¹ * (1 / (c_recon * s_min) + 18 * C_amp) +
    L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi
  ((3 : ℝ) ^ ((d : ℝ) / 2) * (C_F / Real.pi) + (Real.sqrt d) ^ α * S_H) *
    (Real.pi * Real.sqrt (2 * c_recon)) ^ (2 * α / (2 * α + (d : ℝ)))

theorem fullyDiscreteReconLogConstND_nonneg {d : ℕ} (X : Set (Rd d))
    {R k L M_η α S_H : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hRL : 2 * R < L)
    (hM_η : 0 ≤ M_η) (hSH : 0 ≤ S_H) :
    0 ≤ fullyDiscreteReconLogConstND d X R k L M_η α S_H := by
  unfold fullyDiscreteReconLogConstND
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hL : 0 < L := by linarith
  have hc_pos : 0 < realSphereReconRateConst R k := by unfold realSphereReconRateConst; positivity
  have hs_pos : 0 < max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi :=
    lt_of_lt_of_le Real.pi_pos (le_max_right _ _)
  have hCamp_nn : 0 ≤ k ^ 2 * Real.sqrt (volume X).toReal * M_η *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) := by positivity
  have hCF_nn : 0 ≤ (k ^ 2)⁻¹ * (1 / (realSphereReconRateConst R k *
        max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi) +
      18 * (k ^ 2 * Real.sqrt (volume X).toReal * M_η *
        (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)))) +
      L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi := by positivity
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)

/-- **100% Fully Discrete, Integral-Free, Measurability-Free Closed-Form Reconstructor
(`∀ d ≥ 3`):**
reads ONLY finitely many scalar far-field samples `A_noisy (latticeFreqND L m) (dftNode M₁ j)
(dftNode M₂ ℓ)` (`m ∈ [-K, K]^d`, `0 ≤ j < M₁`, `0 ≤ ℓ < M₂`) and synthesizes a concrete
`L²(ℝᵈ)` element via finite sums — **ZERO continuous integrals, ZERO `AEStronglyMeasurable`
hypotheses, ZERO `MemLp` proof obligations**! -/
noncomputable def fullyDiscreteClosedFormReconND {d : ℕ} (hd : 3 ≤ d) {L : ℝ} (hL : 0 < L)
    (k s : ℝ) (K N₁ N₂ : ℕ) (A_noisy : Rd d → ℝ → ℝ → ℂ) : L2R d :=
  fullyDiscreteSynthL2ND hL (latticeCubeND d K) (dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy)

private theorem fullyDiscrete_scale_and_cutoff_facts {d : ℕ} (hd : 3 ≤ d)
    {R k L M_η α δ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hRL : 2 * R < L) (hα : 0 < α)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ fullyDiscreteReconThresholdND d R k L M_η α) :
    let s := realSphereReconScaleND R k δ
    let ρ := realSphereReconCutoffND d R k α δ
    0 < Real.log (1 / δ) ∧
    |k| ≤ s ∧ L * k ^ 2 * M_η / Real.pi ≤ s ∧ Real.pi ≤ s ∧
    0 < ρ ∧ 1 ≤ L * ρ ∧ Real.pi * ρ ≤ s := by
  intro s ρ
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hL : 0 < L := by linarith
  set c_recon := realSphereReconRateConst R k
  have hc_pos : 0 < c_recon := by dsimp only [c_recon, realSphereReconRateConst]; positivity
  set s_min := fullyDiscreteMinScaleND d k L M_η α
  have hs_min_ge_pi : Real.pi ≤ s_min :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hs_min_pos : 0 < s_min := lt_of_lt_of_le Real.pi_pos hs_min_ge_pi
  have hlog_ge : 2 * c_recon * s_min ^ 2 ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ_pos hδ_le
    dsimp only [fullyDiscreteReconThresholdND] at h1
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (by positivity) hlog_ge
  have hs_ge : s_min ≤ s := by
    dsimp only [s, realSphereReconScaleND]
    rw [Real.le_sqrt hs_min_pos.le (by positivity), le_div_iff₀ (by positivity)]
    linarith
  have hks : |k| ≤ s := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hs_ge
  have hs_double : L * k ^ 2 * M_η / Real.pi ≤ s :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hs_ge
  have hpi_le_s : Real.pi ≤ s := hs_min_ge_pi.trans hs_ge
  have hs_div_pi_ge1 : 1 ≤ s / Real.pi := (one_le_div Real.pi_pos).mpr hpi_le_s
  have hden_pos : 0 < 2 * α + (d : ℝ) := by positivity
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
  have hρs : Real.pi * ρ ≤ s := by
    have hexp_le1 : 2 / (2 * α + (d : ℝ)) ≤ 1 := by
      rw [div_le_one hden_pos]
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have h1 : ρ ≤ s / Real.pi := by
      dsimp only [ρ, realSphereReconCutoffND]
      calc (s / Real.pi) ^ (2 / (2 * α + (d : ℝ)))
          ≤ (s / Real.pi) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs_div_pi_ge1 hexp_le1
        _ = s / Real.pi := Real.rpow_one _
    have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
    rwa [mul_div_cancel₀ s Real.pi_pos.ne'] at h2
  have hLρ : 1 ≤ L * ρ := by
    have hs_L : Real.pi * (max 1 L⁻¹) ^ ((2 * α + (d : ℝ)) / 2) ≤ s :=
      (le_max_right _ _).trans hs_ge
    have hdiv_L : (max 1 L⁻¹) ^ ((2 * α + (d : ℝ)) / 2) ≤ s / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]; linarith
    have hpow := Real.rpow_le_rpow (by positivity) hdiv_L
      (by positivity : 0 ≤ 2 / (2 * α + (d : ℝ)))
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hcancel : (2 * α + (d : ℝ)) / 2 * (2 / (2 * α + (d : ℝ))) = 1 := by
      field_simp [hden_pos.ne']
    rw [hcancel, Real.rpow_one] at hpow
    have hLinv_le_ρ : L⁻¹ ≤ ρ := (le_max_right 1 L⁻¹).trans hpow
    have hmul := mul_le_mul_of_nonneg_left hLinv_le_ρ hL.le
    rwa [mul_inv_cancel₀ hL.ne'] at hmul
  exact ⟨hlog_pos, hks, hs_double, hpi_le_s, hρ_pos, hLρ, hρs⟩

/-- **Explicit Polylogarithmic Total Physical Measurement Complexity (`∀ d ≥ 3`):**
total scalar detector readings `(2 K(δ) + 1)ᵈ · M₁(δ) · M₂(δ)` across ALL spatial frequencies in
`[-K(δ), K(δ)]ᵈ` AND ALL discrete spherical angles on `S^{d-1}` satisfies:
$$(2 K(\delta) + 1)^d \cdot M_1(\delta) \cdot M_2(\delta)
  \le C_{\mathrm{tot}} \cdot \bigl(\log(1 / \delta)\bigr)^{1 + \frac{d}{2\alpha + d}}.$$ -/
theorem fullyDiscrete_total_measurement_complexity_le {d : ℕ} (hd : 3 ≤ d)
    {R k L M_η α δ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hRL : 2 * R < L)
    (hM_η : 0 ≤ M_η) (hα : 0 < α)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ fullyDiscreteReconThresholdND d R k L M_η α) :
    (((latticeCubeND d (fullyDiscreteSpatialOrderND d R k L α δ)).card *
        (dftGrid1ND R k δ * dftGrid2ND R k δ) : ℕ) : ℝ) ≤
      fullyDiscreteTotalSamplesConstND d R k L α *
        (Real.log (1 / δ)) ^ (1 + (d : ℝ) / (2 * α + (d : ℝ))) := by
  have hL : 0 < L := by linarith
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  set c_recon := realSphereReconRateConst R k
  have hc_pos : 0 < c_recon := by dsimp only [c_recon, realSphereReconRateConst]; positivity
  obtain ⟨hlog_pos, _, _, hpi_le_s, hρ_pos, hLρ, _⟩ :=
    fullyDiscrete_scale_and_cutoff_facts hd hR hk hRL hα hδ_pos hδ_le
  set s := realSphereReconScaleND R k δ
  set ρ := realSphereReconCutoffND d R k α δ
  set K := fullyDiscreteSpatialOrderND d R k L α δ
  have hs_pos : 0 < s := lt_of_lt_of_le Real.pi_pos hpi_le_s
  have hden_pos : 0 < 2 * α + (d : ℝ) := by positivity
  have hsqd_ge1 : 1 ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]
    exact_mod_cast (by omega : 1 ≤ d)
  have hK_le : (K : ℝ) ≤ L * ρ := by
    calc (K : ℝ) ≤ L * ρ / Real.sqrt d := Nat.floor_le (by positivity)
      _ ≤ L * ρ / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hsqd_ge1
      _ = L * ρ := div_one _
  have hcard_le : ((latticeCubeND d K).card : ℝ) ≤ (3 * L) ^ d * ρ ^ d := by
    rw [card_latticeCubeND]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hρ_pow : ρ ^ d =
      (Real.pi * Real.sqrt (2 * c_recon)) ^ (-(2 * (d : ℝ) / (2 * α + (d : ℝ)))) *
        (Real.log (1 / δ)) ^ ((d : ℝ) / (2 * α + (d : ℝ))) := by
    have hs_fact : s / Real.pi =
        (Real.log (1 / δ)) ^ ((1 : ℝ) / 2) * (Real.pi * Real.sqrt (2 * c_recon))⁻¹ := by
      dsimp only [s, realSphereReconScaleND]
      change Real.sqrt (Real.log (1 / δ) / (2 * c_recon)) / Real.pi = _
      rw [Real.sqrt_div hlog_pos.le, Real.sqrt_eq_rpow]
      have hsq2c : 0 < Real.sqrt (2 * c_recon) := Real.sqrt_pos.mpr (by positivity)
      field_simp [Real.pi_pos.ne', hsq2c.ne']
    have hρ_d : ρ ^ d = (s / Real.pi) ^ (2 * (d : ℝ) / (2 * α + (d : ℝ))) := by
      dsimp only [ρ, realSphereReconCutoffND]
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hρ_d, hs_fact, Real.mul_rpow (Real.rpow_nonneg hlog_pos.le _) (by positivity),
      ← Real.rpow_mul hlog_pos.le, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), mul_comm]
    congr 2
    field_simp [hden_pos.ne']
  have hang := dftRealSphere_angular_sample_complexity_le hR hk hM_η hδ_pos
    (hδ_le.trans (fullyDiscreteReconThresholdND_le_realSphere d hR hk))
  have hlog_comb : (Real.log (1 / δ)) ^ ((d : ℝ) / (2 * α + (d : ℝ))) * Real.log (1 / δ) =
      (Real.log (1 / δ)) ^ (1 + (d : ℝ) / (2 * α + (d : ℝ))) := by
    calc (Real.log (1 / δ)) ^ ((d : ℝ) / (2 * α + (d : ℝ))) * Real.log (1 / δ)
        = (Real.log (1 / δ)) ^ (1 : ℝ) *
            (Real.log (1 / δ)) ^ ((d : ℝ) / (2 * α + (d : ℝ))) := by
          rw [Real.rpow_one, mul_comm]
      _ = (Real.log (1 / δ)) ^ (1 + (d : ℝ) / (2 * α + (d : ℝ))) :=
          (Real.rpow_add hlog_pos _ _).symm
  rw [Nat.cast_mul]
  calc ((latticeCubeND d K).card : ℝ) * ((dftGrid1ND R k δ * dftGrid2ND R k δ : ℕ) : ℝ)
      ≤ ((3 * L) ^ d * ρ ^ d) * (dftSampleComplexityConstND R k * Real.log (1 / δ)) :=
        mul_le_mul hcard_le hang (Nat.cast_nonneg _) (by positivity)
    _ = fullyDiscreteTotalSamplesConstND d R k L α *
          ((Real.log (1 / δ)) ^ ((d : ℝ) / (2 * α + (d : ℝ))) * Real.log (1 / δ)) := by
        rw [hρ_pow]
        unfold fullyDiscreteTotalSamplesConstND
        dsimp only [c_recon]
        ring
    _ = fullyDiscreteTotalSamplesConstND d R k L α *
          (Real.log (1 / δ)) ^ (1 + (d : ℝ) / (2 * α + (d : ℝ))) := by rw [hlog_comb]

/-- **FLAGSHIP 100% FULLY DISCRETE, INTEGRAL-FREE, MEASURABILITY-FREE CLOSED-FORM RECONSTRUCTION
THEOREM (`∀ d ≥ 3`):**
from ONLY `(2 K(δ) + 1)ᵈ · M₁(δ) · M₂(δ) ≤ C_tot · (log(1/δ))^{1 + d/(2α+d)}` discrete far-field
readings of ANY arbitrary raw table `A_noisy : Rd d → ℝ → ℝ → ℂ` (**ZERO continuous integrals,
ZERO measurability, ZERO integrability, ZERO continuity, ZERO Born smallness!**), reconstructs any
arbitrary-contrast periodic `H^α(Q_L)` scatterer `η ∈ L^∞(X)` in closed form at the
**Mandache-optimal logarithmic rate**:
$$\|\mathcal{R}_{\mathrm{FD}}(A_{\mathrm{noisy}}) - \eta_{L^2}\|_{L^2(\mathbb{R}^d)}
  \le C_{\mathrm{FD}} \cdot \bigl(\log(1 / \delta)\bigr)^{-\frac{\alpha}{2\alpha + d}}.$$ -/
theorem fullyDiscreteClosedFormReconND_log_rate {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hη : ‖η‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_sum : Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2))
    (hsob_le : L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ fullyDiscreteReconThresholdND d R k L M_η α)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hnoise : ∀ (hs : 0 < realSphereReconScaleND R k δ),
      ∀ m ∈ latticeCubeND d (fullyDiscreteSpatialOrderND d R k L α δ),
      ∀ j ∈ Finset.range (dftGrid1ND R k δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k δ),
        ‖A_noisy (latticeFreqND L m) (dftNode (dftGrid1ND R k δ) j)
            (dftNode (dftGrid2ND R k δ) ℓ) -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
              (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ))‖ ≤ δ) :
    let s := realSphereReconScaleND R k δ
    let N₁ := realSphereReconOrder1ND R k δ
    let N₂ := realSphereReconOrder2ND R k δ
    let K := fullyDiscreteSpatialOrderND d R k L α δ
    let η_L2 : L2R d := contrastExtL2ND hX hR hXsub η
    (((latticeCubeND d K).card * (dftGrid1ND R k δ * dftGrid2ND R k δ) : ℕ) : ℝ) ≤
      fullyDiscreteTotalSamplesConstND d R k L α *
        (Real.log (1 / δ)) ^ (1 + (d : ℝ) / (2 * α + (d : ℝ))) ∧
    ‖fullyDiscreteClosedFormReconND hd (by linarith : 0 < L) k s K N₁ N₂ A_noisy - η_L2‖ ≤
      fullyDiscreteReconLogConstND d X R k L M_η α S_H *
        (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
  intro s N₁ N₂ K η_L2
  refine ⟨fullyDiscrete_total_measurement_complexity_le hd hR hk hRL hM_η hα hδ_pos hδ_le, ?_⟩
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hL : 0 < L := by linarith
  set c_recon := realSphereReconRateConst R k
  have hc_pos : 0 < c_recon := by dsimp only [c_recon, realSphereReconRateConst]; positivity
  set s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  have hs_min_pos : 0 < s_min := lt_of_lt_of_le Real.pi_pos (le_max_right _ _)
  obtain ⟨hlog_pos, hks, hs_double, hpi_le_s, hρ_pos, hLρ, hρs⟩ :=
    fullyDiscrete_scale_and_cutoff_facts hd hR hk hRL hα hδ_pos hδ_le
  set ρ := realSphereReconCutoffND d R k α δ
  have hs_pos : 0 < s := lt_of_lt_of_le Real.pi_pos hpi_le_s
  have hs_ge_smin : s_min ≤ s := by
    dsimp only [s_min]
    exact max_le (max_le hks hs_double) hpi_le_s
  have hs_sq : s ^ 2 = Real.log (1 / δ) / (2 * c_recon) := Real.sq_sqrt (by positivity)
  have hδ_exp_le : δ * Real.exp (c_recon * s ^ 2) ≤ 1 / (c_recon * s_min * s) := by
    have hlog_eq : c_recon * s ^ 2 = Real.log (1 / δ) / 2 := by
      rw [hs_sq]; field_simp [hc_pos.ne']
    have hprod_eq : δ * Real.exp (c_recon * s ^ 2) = Real.exp (-(c_recon * s ^ 2)) := by
      have hδ_eq : δ = Real.exp (-Real.log (1 / δ)) := by
        rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ_pos]
      rw [hδ_eq, ← Real.exp_add]
      congr 1; linarith
    rw [hprod_eq, Real.exp_neg, one_div]
    refine inv_anti₀ (by positivity) ?_
    calc c_recon * s_min * s ≤ c_recon * s * s := by gcongr
      _ = c_recon * s ^ 2 := by ring
      _ ≤ Real.exp (c_recon * s ^ 2) := by linarith [Real.add_one_le_exp (c_recon * s ^ 2)]
  set C_amp := k ^ 2 * Real.sqrt (volume X).toReal * M_η *
    (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))
  set C_F := (k ^ 2)⁻¹ * (1 / (c_recon * s_min) + 18 * C_amp) +
    L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi
  have hF_err : ∀ m ∈ latticeCubeND d K,
      ‖dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy (latticeFreqND L m) -
        𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ≤ C_F / s := fun m hm => by
    have hζ_mem : latticeFreqND L m ∈ Metric.closedBall (0 : Rd d) ρ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
      have hK_le : (K : ℝ) ≤ L * ρ / Real.sqrt d := Nat.floor_le (by positivity)
      calc ‖latticeFreqND L m‖
          ≤ Real.sqrt d * (K : ℝ) / L := norm_latticeFreqND_le_of_mem_latticeCubeND hL hm
        _ ≤ Real.sqrt d * (L * ρ / Real.sqrt d) / L := by gcongr
        _ = ρ := by field_simp [hL.ne', hsqd_pos.ne']
    have h0 := norm_dftRealSphereFourierEstND_sub_fourier_le hd hX hR hXsub hk hRL η hM_η hη
      hks hs_double hpi_le_s hρs hδ_pos.le A_noisy hζ_mem (hnoise hs_pos m hm)
    calc ‖dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy (latticeFreqND L m) -
            𝓕 (contrastExtND X η) (latticeFreqND L m)‖
        ≤ (k ^ 2)⁻¹ * (δ * Real.exp (c_recon * s ^ 2) + 18 * C_amp / s) +
            L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := h0
      _ ≤ (k ^ 2)⁻¹ * (1 / (c_recon * s_min * s) + 18 * C_amp / s) +
            L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := by gcongr
      _ = C_F / s := by dsimp only [C_F]; field_simp [hs_pos.ne', Real.pi_pos.ne', hc_pos.ne',
          hs_min_pos.ne', hk2_pos.ne']
  have hcube := norm_fullyDiscreteSynthL2ND_cube_sub_le (by omega : 1 ≤ d) hX hR hXsub hRL η
    hα hSH hρ_pos hLρ (by dsimp only [C_F, C_amp]; positivity) hsob_sum hsob_le
    (dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy) hF_err
  -- Balance `ρ^{d/2} / s` and `ρ^{-α}` identically to Step 16!
  have hs_div_pi_pos : 0 < s / Real.pi := div_pos hs_pos Real.pi_pos
  have hden_pos : 0 < 2 * α + (d : ℝ) := by positivity
  have hρ_pow_d : (s / Real.pi)⁻¹ * ρ ^ ((d : ℝ) / 2) =
      (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    dsimp only [ρ, realSphereReconCutoffND]
    rw [← Real.rpow_mul hs_div_pi_pos.le, ← Real.rpow_neg_one (s / Real.pi),
      ← Real.rpow_add hs_div_pi_pos]
    congr 1; field_simp [hden_pos.ne']; ring
  have hρ_pow_α : (ρ ^ α)⁻¹ = (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    dsimp only [ρ, realSphereReconCutoffND]
    rw [← Real.rpow_mul hs_div_pi_pos.le, ← Real.rpow_neg hs_div_pi_pos.le]
    congr 1; field_simp [hden_pos.ne']
  have hcomb : (3 : ℝ) ^ ((d : ℝ) / 2) * (C_F / s) * ρ ^ ((d : ℝ) / 2) +
        (Real.sqrt d) ^ α * S_H / ρ ^ α =
      ((3 : ℝ) ^ ((d : ℝ) / 2) * (C_F / Real.pi) + (Real.sqrt d) ^ α * S_H) *
        (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    have h1 : (3 : ℝ) ^ ((d : ℝ) / 2) * (C_F / s) * ρ ^ ((d : ℝ) / 2) =
        (3 : ℝ) ^ ((d : ℝ) / 2) * (C_F / Real.pi) * ((s / Real.pi)⁻¹ * ρ ^ ((d : ℝ) / 2)) := by
      field_simp [Real.pi_pos.ne', hs_pos.ne']
    have h2 : (Real.sqrt d) ^ α * S_H / ρ ^ α = (Real.sqrt d) ^ α * S_H * (ρ ^ α)⁻¹ :=
      div_eq_mul_inv _ _
    rw [h1, hρ_pow_d, h2, hρ_pow_α]; ring
  have hs_pow : (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) =
      (Real.pi * Real.sqrt (2 * c_recon)) ^ (2 * α / (2 * α + (d : ℝ))) *
        (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
    have hsq_pos : 0 < Real.sqrt (2 * c_recon) := Real.sqrt_pos.mpr (by positivity)
    have hs_fact : s / Real.pi =
        (Real.log (1 / δ)) ^ ((1 : ℝ) / 2) * (Real.pi * Real.sqrt (2 * c_recon))⁻¹ := by
      dsimp only [s, realSphereReconScaleND]
      change Real.sqrt (Real.log (1 / δ) / (2 * c_recon)) / Real.pi = _
      rw [Real.sqrt_div hlog_pos.le, Real.sqrt_eq_rpow]
      field_simp [Real.pi_pos.ne', hsq_pos.ne']
    rw [hs_fact, Real.mul_rpow (Real.rpow_nonneg hlog_pos.le _) (by positivity),
      ← Real.rpow_mul hlog_pos.le, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
    congr 2; field_simp [hden_pos.ne']
  calc ‖fullyDiscreteClosedFormReconND hd hL k s K N₁ N₂ A_noisy - η_L2‖
      ≤ (3 : ℝ) ^ ((d : ℝ) / 2) * (C_F / s) * ρ ^ ((d : ℝ) / 2) +
          (Real.sqrt d) ^ α * S_H / ρ ^ α := hcube
    _ = ((3 : ℝ) ^ ((d : ℝ) / 2) * (C_F / Real.pi) + (Real.sqrt d) ^ α * S_H) *
          (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := hcomb
    _ = fullyDiscreteReconLogConstND d X R k L M_η α S_H *
          (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
        rw [hs_pow]
        dsimp only [fullyDiscreteReconLogConstND, c_recon, s_min, C_amp, C_F]
        ring

/-- **Zero-Noise Convergence of the 100% Fully Discrete Mandache-Optimal Error Bound:**
`C_FD · (log(1 / δ))^{-(α / (2α + d))} → 0` as `δ → 0⁺`. -/
theorem fullyDiscreteClosedFormReconND_tendsto_zero (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H : ℝ) (hα : 0 < α) :
    Tendsto
      (fun δ : ℝ => fullyDiscreteReconLogConstND d X R k L M_η α S_H *
        (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hexp_pos : 0 < α / (2 * α + (d : ℝ)) := by positivity
  have hinv_top : Tendsto (fun δ : ℝ => (1 : ℝ) / δ) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun δ : ℝ => Real.log (1 / δ)) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  have hrpow_zero : Tendsto
      (fun δ : ℝ => (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_rpow_neg_atTop hexp_pos).comp hlog_top
  simpa only [mul_zero] using
    hrpow_zero.const_mul (fullyDiscreteReconLogConstND d X R k L M_η α S_H)

end FullyDiscreteClosedFormReconND

/-!
## Section 3: 100% Integral-Free End-to-End Two-Stage Solver & Constructive Smooth Witness
-/

section TwoStageFullyDiscreteAndWitnessND

/-- Explicit closed-form warm-start threshold `δ_FD_warm > 0` below which the 100% integral-free,
measurability-free Stage-1 reconstructor automatically lands inside Stage-2's Banach Gauss–Newton
contraction basin `‖η_coarse - η_star‖ ≤ R_b / 2`. -/
noncomputable def twoStageFullyDiscreteWarmStartThresholdND (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H R_b : ℝ) : ℝ :=
  min (fullyDiscreteReconThresholdND d R k L M_η α)
    (Real.exp (-((max 1 (2 * fullyDiscreteReconLogConstND d X R k L M_η α S_H / R_b)) ^
      ((2 * α + (d : ℝ)) / α))))

theorem twoStageFullyDiscreteWarmStartThresholdND_pos (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H R_b : ℝ) :
    0 < twoStageFullyDiscreteWarmStartThresholdND d X R k L M_η α S_H R_b :=
  lt_min (fullyDiscreteReconThresholdND_pos d R k L M_η α) (Real.exp_pos _)

theorem fullyDiscreteReconLogConstND_mul_rpow_le_half_Rb {d : ℕ} (X : Set (Rd d))
    {R k L M_η α S_H R_b δ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hRL : 2 * R < L)
    (hM_η : 0 ≤ M_η) (hα : 0 < α) (hSH : 0 ≤ S_H) (hRb : 0 < R_b)
    (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ twoStageFullyDiscreteWarmStartThresholdND d X R k L M_η α S_H R_b) :
    fullyDiscreteReconLogConstND d X R k L M_η α S_H *
      (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) ≤ R_b / 2 := by
  set C := fullyDiscreteReconLogConstND d X R k L M_η α S_H
  have hC_nn : 0 ≤ C := fullyDiscreteReconLogConstND_nonneg X hR hk hRL hM_η hSH
  set A := max 1 (2 * C / R_b)
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos hA_ge1
  have hA_ge_ratio : 2 * C / R_b ≤ A := le_max_right _ _
  set p := α / (2 * α + (d : ℝ))
  have hden_pos : 0 < 2 * α + (d : ℝ) := by positivity
  have hp_pos : 0 < p := div_pos hα hden_pos
  have hδ_exp : δ ≤ Real.exp (-(A ^ ((2 * α + (d : ℝ)) / α))) :=
    hδ_le.trans (min_le_right _ _)
  have hlog_ge : A ^ ((2 * α + (d : ℝ)) / α) ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ_pos hδ_exp
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hA_pos _) hlog_ge
  have hpow_ge : A ≤ (Real.log (1 / δ)) ^ p := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hlog_ge hp_pos.le
    rw [← Real.rpow_mul hA_pos.le] at h1
    have hmul : (2 * α + (d : ℝ)) / α * p = 1 := by
      dsimp only [p]; field_simp [hα.ne', hden_pos.ne']
    rw [hmul, Real.rpow_one] at h1
    exact h1
  have hinv_le : (Real.log (1 / δ)) ^ (-p) ≤ A⁻¹ := by
    rw [Real.rpow_neg hlog_pos.le]
    exact inv_anti₀ hA_pos hpow_ge
  calc C * (Real.log (1 / δ)) ^ (-p)
      ≤ C * A⁻¹ := mul_le_mul_of_nonneg_left hinv_le hC_nn
    _ ≤ R_b / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hA_pos]
        have h1 := (div_le_iff₀ hRb).mp hA_ge_ratio
        linarith

/-- **Explicit 100% Integral-Free, Measurability-Free End-to-End Two-Stage Reconstructor
(`∀ d ≥ 3`):**
1. **Stage 1 (100% Finite-Sum 2D DFT × `d`-Dim Lattice FFT + Spatial Projection):**
   computes `η_coarse := projectToSupportedL2 hX (fullyDiscreteClosedFormReconND ...)` from raw
   discrete far-field samples `A_noisy` (**ZERO continuous integrals, ZERO measurability
   hypotheses, ZERO `MemLp` proof obligations!**);
2. **Stage 2 (`n`-Step Closed-Form Banach Gauss–Newton Refinement):**
   runs `lsGaussNewtonIter` initialized at `η_coarse` on `multiAngleRieszNDSystem` with
   `multiAnglePapoulisGerchbergCLMND`. -/
noncomputable def twoStageFullyDiscreteGaussNewtonReconND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {L : ℝ} (hL : 0 < L) (k s : ℝ) (K N₁ N₂ : ℕ) (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (ϕ_data : ι → L2R d) (n : ℕ) : SupportedL2 X hX :=
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  let K_pg := multiAnglePapoulisGerchbergCLMND hX Y hY hT
  let η_coarse := projectToSupportedL2 hX (fullyDiscreteClosedFormReconND hd hL k s K N₁ N₂ A_noisy)
  lsGaussNewtonIter S K_pg ϕ_data η_coarse n

/-- **END-TO-END 100% INTEGRAL-FREE, MEASURABILITY-FREE TWO-STAGE NONLINEAR DIFFRACTION TOMOGRAPHY
THEOREM (`∀ d ≥ 3`):**
For EVERY dimension `d ≥ 3`, EVERY nonempty finite FUP-regularized multi-angle sensor array
`[Fintype ι] [Nonempty ι]`, EVERY bounded measurable scatterer `X ⊆ closedBall 0 R`, EVERY nonzero
wavenumber `k ≠ 0`, EVERY enclosing box `L > 2 R`, EVERY periodic `H^α(Q_L)` scatterer
`η ∈ L^∞(X)` (**ZERO Born smallness!**), and EVERY completely arbitrary raw noisy lookup table
`A_noisy : Rd d → ℝ → ℝ → ℂ` (**ZERO continuous integrals, ZERO measurability, ZERO integrability,
ZERO continuity!**):
1. **Polylogarithmic Total Measurement Complexity:**
   `(2 K(δ) + 1)ᵈ · M₁(δ) · M₂(δ) ≤ C_tot · (log(1 / δ))^{1 + d / (2α + d)}`;
2. **Automatic Mandache-Optimal Basin Capture:**
   Stage 1 lands inside Stage 2's contraction basin
   `‖η_coarse - η_star‖ ≤ C_FD · (log(1 / δ))^{-(α / (2α + d))} ≤ R_b / 2`;
3. **Clean Stage-2 Doubly-Exponential Acceleration:**
   `‖η_n^{\mathrm{clean}} - η_star‖ ≤ ρ₀ · (1 / 2)^{2^n - 1} → 0`;
4. **Noisy Stage-2 Optimal Linear Floor in `O(log(1 / δ_gn))` Steps:**
   for ANY Stage-2 multi-angle noise `4 κ δ_gn ≤ R_b / 2`,
   `‖η_n^{\mathrm{noisy}} - η_star‖ ≤ 5 κ δ_gn` after `n = ⌈log₂(ρ₀ / (κ δ_gn))⌉` iterations! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem twoStage_fullyDiscrete_to_gaussNewton_endToEnd_ND {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hα : 0 < α) (hSH : 0 ≤ S_H) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let hL : 0 < L := by linarith
    ∃ R_b : ℝ, 0 < R_b ∧
      0 < twoStageFullyDiscreteWarmStartThresholdND d X R k L M_η α S_H R_b ∧
      ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
        ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
        Summable (fun m : Fin d → ℤ =>
          ‖latticeFreqND L m‖ ^ (2 * α) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
        (L ^ d * ∑' m : Fin d → ℤ,
          ‖latticeFreqND L m‖ ^ (2 * α) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
        ∀ {δ : ℝ}, 0 < δ →
          δ ≤ twoStageFullyDiscreteWarmStartThresholdND d X R k L M_η α S_H R_b →
        ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
          (∀ (hs : 0 < realSphereReconScaleND R k δ),
            ∀ m ∈ latticeCubeND d (fullyDiscreteSpatialOrderND d R k L α δ),
            ∀ j ∈ Finset.range (dftGrid1ND R k δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k δ),
              ‖A_noisy (latticeFreqND L m) (dftNode (dftGrid1ND R k δ) j)
                  (dftNode (dftGrid2ND R k δ) ℓ) -
                scatteringAmpRealND k η
                  (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs hRL)
                  (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
                    (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ))‖ ≤ δ) →
          let s := realSphereReconScaleND R k δ
          let N₁ := realSphereReconOrder1ND R k δ
          let N₂ := realSphereReconOrder2ND R k δ
          let K := fullyDiscreteSpatialOrderND d R k L α δ
          let ρ₀ := fullyDiscreteReconLogConstND d X R k L M_η α S_H *
            (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))
          let η_star := lInfToSupportedL2ND hX hR hXsub η
          (((latticeCubeND d K).card * (dftGrid1ND R k δ * dftGrid2ND R k δ) : ℕ) : ℝ) ≤
            fullyDiscreteTotalSamplesConstND d R k L α *
              (Real.log (1 / δ)) ^ (1 + (d : ℝ) / (2 * α + (d : ℝ))) ∧
          (‖twoStageFullyDiscreteGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
              (hnorm.trans_lt hα1) hL k s K N₁ N₂ A_noisy (S.forwardMap η_star) 0 -
              η_star‖ ≤ ρ₀ ∧ ρ₀ ≤ R_b / 2) ∧
          ((∀ n : ℕ,
              ‖twoStageFullyDiscreteGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                (hnorm.trans_lt hα1) hL k s K N₁ N₂ A_noisy (S.forwardMap η_star) n -
                η_star‖ ≤ ρ₀ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
            Tendsto (twoStageFullyDiscreteGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
              (hnorm.trans_lt hα1) hL k s K N₁ N₂ A_noisy (S.forwardMap η_star))
              atTop (𝓝 η_star)) ∧
          (∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
            0 ≤ δ_gn → 4 * κ * δ_gn ≤ R_b / 2 →
            ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn →
            (∀ n : ℕ,
              ‖twoStageFullyDiscreteGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                (hnorm.trans_lt hα1) hL k s K N₁ N₂ A_noisy ϕ_δ n - η_star‖ ≤
                (1 / 2 : ℝ) ^ n * ρ₀ + 4 * κ * δ_gn) ∧
            (0 < δ_gn → ∀ n : ℕ,
              Nat.ceil (Real.log (ρ₀ / (κ * δ_gn)) / Real.log 2) ≤ n →
              ‖twoStageFullyDiscreteGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                (hnorm.trans_lt hα1) hL k s K N₁ N₂ A_noisy ϕ_δ n - η_star‖ ≤
                5 * κ * δ_gn)) := by
  intro S κ hL
  have hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1 :=
    hnorm.trans_lt hα1
  let K_pg := multiAnglePapoulisGerchbergCLMND hX Y hY hT
  have hleft : ∀ x : SupportedL2 X hX, K_pg (S.firstBorn x) = x :=
    multiAnglePapoulisGerchbergCLMND_leftInverse (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY
      hXsub hT
  have hK_le : ‖K_pg‖ ≤ κ := norm_multiAnglePapoulisGerchbergCLMND_le hX Y hY hnorm hα1
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1α : 0 < 1 - α_fup := sub_pos.mpr hα1
    positivity
  obtain ⟨R_b, hRb_pos, href⟩ := exists_gaussNewton_warmStart_refinement S K_pg hleft hκ_pos hK_le
  refine ⟨R_b, hRb_pos, twoStageFullyDiscreteWarmStartThresholdND_pos d X R k L M_η α S_H R_b, ?_⟩
  intro η hη hη_half hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise s N₁ N₂ K ρ₀ η_star
  have hδ_fd : δ ≤ fullyDiscreteReconThresholdND d R k L M_η α := hδ_le.trans (min_le_left _ _)
  obtain ⟨hcomp, hL2⟩ := fullyDiscreteClosedFormReconND_log_rate hd hX hR hXsub hk hRL η hM_η hη
    hα hSH hsob_sum hsob_le hδ_pos hδ_fd A_noisy hnoise
  have hinit : ‖projectToSupportedL2 hX
        (fullyDiscreteClosedFormReconND hd hL k s K N₁ N₂ A_noisy) - η_star‖ ≤ ρ₀ :=
    (norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le hX hR hXsub _ η).trans hL2
  have hρ₀_le : ρ₀ ≤ R_b / 2 :=
    fullyDiscreteReconLogConstND_mul_rpow_le_half_Rb X hR hk hRL hM_η hα hSH hRb_pos hδ_pos hδ_le
  obtain ⟨hclean, hnoisy⟩ := href η_star
    (projectToSupportedL2 hX (fullyDiscreteClosedFormReconND hd hL k s K N₁ N₂ A_noisy))
    ρ₀ hη_half hinit hρ₀_le
  exact ⟨hcomp, ⟨hinit, hρ₀_le⟩, hclean, hnoisy⟩

/-! ### Constructive Smooth Arbitrary-Amplitude Periodic Sobolev Witness (`∀ d ≥ 3`) -/

private theorem summable_inv_one_add_abs_int_sq :
    Summable (fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have hinj : Function.Injective (fun n : ℕ => n + 1) := fun _ _ h => Nat.succ.inj h
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective hinj
    refine h.congr fun n => ?_
    simp [Nat.cast_add, add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine hnat.congr fun n => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · refine hnat.congr fun n => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private theorem summable_prod_inv_one_add_abs_sq :
    ∀ d : ℕ, Summable (fun m : Fin d → ℤ => ∏ j : Fin d, ((1 + |(m j : ℝ)|) ^ 2)⁻¹)
  | 0 => (hasSum_fintype _).summable
  | d + 1 => by
      have h1 : Summable (fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹) :=
        summable_inv_one_add_abs_int_sq
      have h2 := summable_prod_inv_one_add_abs_sq d
      have hprod : Summable (fun p : ℤ × (Fin d → ℤ) =>
          ((1 + |(p.1 : ℝ)|) ^ 2)⁻¹ * ∏ j : Fin d, ((1 + |(p.2 j : ℝ)|) ^ 2)⁻¹) :=
        h1.mul_of_nonneg h2 (fun _ => by positivity)
          (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
      let e : (Fin (d + 1) → ℤ) → ℤ × (Fin d → ℤ) := fun m => (m 0, fun i => m i.succ)
      have he_inj : Function.Injective e := fun m₁ m₂ h => by
        ext j
        refine Fin.cases ?_ ?_ j
        · exact congrArg Prod.fst h
        · intro i
          exact congrFun (congrArg Prod.snd h) i
      refine (hprod.comp_injective he_inj).congr fun m => ?_
      dsimp only [Function.comp_apply, e]
      rw [Fin.prod_univ_succ]

/-- **Constructive Non-Vacuous Smooth Arbitrary-Amplitude Periodic `H^α(Q_L)` Witness (`∀ d ≥ 3`):**
for EVERY dimension `d ≥ 3`, EVERY arbitrarily large amplitude `B > 0` (far outside Born's
perturbative regime!), EVERY Sobolev regularity `α > 0`, and EVERY enclosing box `L > 2`, there
exists an explicit smooth compactly supported contrast `η₀ ∈ L^∞(B_1)` satisfying BOTH
`B < ‖contrastExtL2ND η₀‖` AND finite periodic `H^α(Q_L)` lattice Sobolev energy! -/
theorem exists_smooth_periodicSobolev_witness_ND {d : ℕ} (_hd : 3 ≤ d)
    (B : ℝ) {α L : ℝ} (hα : 0 < α) (hL2 : 2 < L) :
    let X : Set (Rd d) := Metric.closedBall (0 : Rd d) 1
    let hX : MeasurableSet X := Metric.isClosed_closedBall.measurableSet
    ∃ η₀ : LInfRd d X, ∃ S_H : ℝ, 0 ≤ S_H ∧
      B < ‖contrastExtL2ND hX zero_lt_one Subset.rfl η₀‖ ∧
      Summable (fun m : Fin d → ℤ =>
        ‖latticeFreqND L m‖ ^ (2 * α) *
          ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η₀) (latticeFreqND L m)‖ ^ 2) ∧
      L ^ d * ∑' m : Fin d → ℤ,
        ‖latticeFreqND L m‖ ^ (2 * α) *
          ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η₀) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2 := by
  intro X hX
  have hL : 0 < L := by linarith
  let bump : ContDiffBump (0 : Rd d) :=
    { rIn := 1 / 2
      rOut := 1
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hvol_pos : 0 < unitBallVol d * (1 / 2 : ℝ) ^ d :=
    mul_pos (unitBallVol_pos d) (by positivity)
  have hsqrt_pos : 0 < Real.sqrt (unitBallVol d * (1 / 2 : ℝ) ^ d) :=
    Real.sqrt_pos.mpr hvol_pos
  let A : ℝ := max B 0 / Real.sqrt (unitBallVol d * (1 / 2 : ℝ) ^ d) + 1
  have hA_pos : 0 < A := by positivity
  let fC : Rd d → ℂ := fun x => ((A * bump x : ℝ) : ℂ)
  have hfC_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) fC :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul bump.contDiff)
  have hfC_supp : HasCompactSupport fC :=
    (bump.hasCompactSupport.mul_left).comp_left (g := Complex.ofRealCLM) rfl
  let ψ : 𝓢(Rd d, ℂ) := hfC_supp.toSchwartzMap hfC_contDiff
  have hfC_zero_compl : ∀ x : Rd d, x ∉ X → fC x = 0 := fun x hx => by
    have hnot_ball : x ∉ Metric.ball (0 : Rd d) bump.rOut := fun hb =>
      hx (Metric.ball_subset_closedBall hb)
    have hnot_supp : x ∉ Function.support bump := by rwa [bump.support_eq]
    have hb0 : bump x = 0 := Function.notMem_support.mp hnot_supp
    simp [fC, hb0]
  have hfC_memInf : MemLp fC ∞ ((volume : Measure (Rd d)).restrict X) := by
    refine memLp_top_of_bound hfC_contDiff.continuous.aestronglyMeasurable A
      (Eventually.of_forall fun x => ?_)
    dsimp only [fC]
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hA_pos.le bump.nonneg)]
    calc A * bump x ≤ A * 1 := mul_le_mul_of_nonneg_left bump.le_one hA_pos.le
      _ = A := mul_one A
  let η₀ : LInfRd d X := hfC_memInf.toLp fC
  have hη₀_ext : contrastExtND X η₀ =ᵐ[volume] fC := by
    have hae := (ae_restrict_iff' hX).mp hfC_memInf.coeFn_toLp
    filter_upwards [hae] with x hx
    by_cases hxX : x ∈ X
    · rw [contrastExtND, Set.indicator_of_mem hxX, hx hxX]
    · rw [contrastExtND, Set.indicator_of_notMem hxX, hfC_zero_compl x hxX]
  have hF_eq : ∀ ζ : Rd d, 𝓕 (contrastExtND X η₀) ζ = (𝓕 ψ : 𝓢(Rd d, ℂ)) ζ := fun ζ => by
    change 𝓕 (contrastExtND X η₀) ζ = 𝓕 (ψ : Rd d → ℂ) ζ
    rw [Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae ?_
    filter_upwards [hη₀_ext] with x hx
    rw [hx]; rfl
  -- Prove `B < ‖contrastExtL2ND hX zero_lt_one Subset.rfl η₀‖`.
  have hnorm_gt : B < ‖contrastExtL2ND hX zero_lt_one Subset.rfl η₀‖ := by
    let u : L2R d := contrastExtL2ND hX zero_lt_one Subset.rfl η₀
    have hu_sq : (A * Real.sqrt (unitBallVol d * (1 / 2 : ℝ) ^ d)) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [norm_sq_eq_integral_norm_sq_L2Rd]
      let B_half := Metric.closedBall (0 : Rd d) (1 / 2)
      have hB_half : MeasurableSet B_half := Metric.isClosed_closedBall.measurableSet
      have hvol_half : volume B_half = ENNReal.ofReal (unitBallVol d * (1 / 2 : ℝ) ^ d) :=
        volume_closedBall_Rd d 0 (by norm_num)
      have hpt : ∀ᵐ x : Rd d ∂volume,
          B_half.indicator (fun _ : Rd d => A ^ 2) x ≤ ‖(u : Rd d → ℂ) x‖ ^ 2 := by
        filter_upwards [(memLp_two_contrastExtND hX zero_lt_one Subset.rfl η₀).coeFn_toLp,
          hη₀_ext] with x hx1 hx2
        dsimp only [u, contrastExtL2ND]
        rw [hx1, hx2]
        by_cases hx : x ∈ B_half
        · rw [Set.indicator_of_mem hx]
          have h1 : bump x = 1 := bump.one_of_mem_closedBall hx
          simp [fC, h1, Complex.norm_real, Real.norm_of_nonneg hA_pos.le]
        · rw [Set.indicator_of_notMem hx]
          exact sq_nonneg _
      have hint_ind : Integrable (B_half.indicator (fun _ : Rd d => A ^ 2)) volume := by
        rw [integrable_indicator_iff hB_half]
        refine integrableOn_const (hs := ?_)
        rw [hvol_half]; exact ENNReal.ofReal_lt_top.ne
      have hint_u : Integrable (fun x : Rd d => ‖(u : Rd d → ℂ) x‖ ^ 2) volume :=
        (Lp.memLp u).norm.integrable_sq
      calc (A * Real.sqrt (unitBallVol d * (1 / 2 : ℝ) ^ d)) ^ 2
          = A ^ 2 * (unitBallVol d * (1 / 2 : ℝ) ^ d) := by
            rw [mul_pow, Real.sq_sqrt hvol_pos.le]
        _ = (volume B_half).toReal * A ^ 2 := by
            rw [hvol_half, ENNReal.toReal_ofReal hvol_pos.le]; ring
        _ = ∫ x, B_half.indicator (fun _ : Rd d => A ^ 2) x := by
            rw [integral_indicator_const _ hB_half, smul_eq_mul]; rfl
        _ ≤ ∫ x, ‖(u : Rd d → ℂ) x‖ ^ 2 := integral_mono_ae hint_ind hint_u hpt
    have hge : A * Real.sqrt (unitBallVol d * (1 / 2 : ℝ) ^ d) ≤ ‖u‖ := by
      have h := Real.sqrt_le_sqrt hu_sq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at h
    have hA_mul : B < A * Real.sqrt (unitBallVol d * (1 / 2 : ℝ) ^ d) := by
      dsimp only [A]
      rw [add_mul, div_mul_cancel₀ _ hsqrt_pos.ne', one_mul]
      linarith [le_max_left B 0, hsqrt_pos]
    exact lt_of_lt_of_le hA_mul hge
  -- Prove periodic `H^α(Q_L)` lattice summability from Schwartz rapid decay of `𝓕 ψ`.
  set N : ℕ := Nat.ceil α + d
  let g : 𝓢(Rd d, ℂ) := 𝓕 ψ
  set C_g : ℝ := (2 : ℝ) ^ N * (Finset.Iic (N, 0)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) g
  have hCg_nn : 0 ≤ C_g := mul_nonneg (by positivity) (apply_nonneg _ _)
  have hdecay : ∀ ζ : Rd d, (1 + ‖ζ‖) ^ N * ‖g ζ‖ ≤ C_g := fun ζ => by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0))
      (k := N) (n := 0) le_rfl le_rfl g ζ
    rwa [norm_iteratedFDeriv_zero] at h
  have hsum : Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η₀) (latticeFreqND L m)‖ ^ 2) := by
    have hdom_sum : Summable (fun m : Fin d → ℤ =>
        ((L ^ d)⁻¹ ^ 2 * C_g ^ 2 * L ^ (2 * d)) *
          ∏ j : Fin d, ((1 + |(m j : ℝ)|) ^ 2)⁻¹) :=
      (summable_prod_inv_one_add_abs_sq d).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hdom_sum
    have h1_ge : 1 ≤ 1 + ‖latticeFreqND L m‖ := by linarith [norm_nonneg (latticeFreqND L m)]
    have hα_le : ‖latticeFreqND L m‖ ^ (2 * α) ≤ (1 + ‖latticeFreqND L m‖) ^ (2 * Nat.ceil α) := by
      have hceil : 2 * α ≤ ((2 * Nat.ceil α : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil α]
      calc ‖latticeFreqND L m‖ ^ (2 * α)
          ≤ (1 + ‖latticeFreqND L m‖) ^ (2 * α) :=
            Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by positivity)
        _ ≤ (1 + ‖latticeFreqND L m‖) ^ ((2 * Nat.ceil α : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1_ge hceil
        _ = (1 + ‖latticeFreqND L m‖) ^ (2 * Nat.ceil α) := Real.rpow_natCast _ _
    have hprod_le : ∏ j : Fin d, (1 + |(m j : ℝ)|) ≤ L ^ d * (1 + ‖latticeFreqND L m‖) ^ d := by
      have hL_ge1 : 1 ≤ L := by linarith
      have hcoord : ∀ j : Fin d, 1 + |(m j : ℝ)| ≤ L * (1 + ‖latticeFreqND L m‖) := fun j => by
        have h1 := abs_coord_div_le_norm_latticeFreqND L m j
        rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at h1
        nlinarith [norm_nonneg (latticeFreqND L m)]
      calc ∏ j : Fin d, (1 + |(m j : ℝ)|)
          ≤ ∏ _j : Fin d, (L * (1 + ‖latticeFreqND L m‖)) := by
            gcongr with j _
            exact hcoord j
        _ = (L * (1 + ‖latticeFreqND L m‖)) ^ d := by simp
        _ = L ^ d * (1 + ‖latticeFreqND L m‖) ^ d := mul_pow _ _ _
    have hprod_sq_le : ∏ j : Fin d, (1 + |(m j : ℝ)|) ^ 2 ≤
        L ^ (2 * d) * (1 + ‖latticeFreqND L m‖) ^ (2 * d) := by
      rw [Finset.prod_pow]
      calc (∏ j : Fin d, (1 + |(m j : ℝ)|)) ^ 2
          ≤ (L ^ d * (1 + ‖latticeFreqND L m‖) ^ d) ^ 2 :=
            pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) hprod_le 2
        _ = L ^ (2 * d) * (1 + ‖latticeFreqND L m‖) ^ (2 * d) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2]
    have hprod_pos : 0 < ∏ j : Fin d, (1 + |(m j : ℝ)|) ^ 2 :=
      Finset.prod_pos fun _ _ => by positivity
    have hinv_prod : (1 + ‖latticeFreqND L m‖) ^ (2 * d) *
        (∏ j : Fin d, ((1 + |(m j : ℝ)|) ^ 2)⁻¹) ≥ (L ^ (2 * d))⁻¹ := by
      rw [Finset.prod_inv_distrib]
      have h1 : (L ^ (2 * d))⁻¹ * ∏ j : Fin d, (1 + |(m j : ℝ)|) ^ 2 ≤
          (1 + ‖latticeFreqND L m‖) ^ (2 * d) := by
        calc (L ^ (2 * d))⁻¹ * ∏ j : Fin d, (1 + |(m j : ℝ)|) ^ 2
            ≤ (L ^ (2 * d))⁻¹ * (L ^ (2 * d) * (1 + ‖latticeFreqND L m‖) ^ (2 * d)) := by gcongr
          _ = (1 + ‖latticeFreqND L m‖) ^ (2 * d) := by
              rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hL (2 * d)).ne', one_mul]
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hprod_pos.le)
      rwa [mul_assoc, mul_inv_cancel₀ hprod_pos.ne', mul_one] at h2
    have hg_sq : (1 + ‖latticeFreqND L m‖) ^ (2 * N) * ‖g (latticeFreqND L m)‖ ^ 2 ≤ C_g ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) (hdecay (latticeFreqND L m)) 2
      rwa [mul_pow, ← pow_mul, mul_comm N 2] at h
    have h2N : 2 * N = 2 * Nat.ceil α + 2 * d := by dsimp only [N]; omega
    rw [hF_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hL d),
      mul_pow]
    have hmain : ‖latticeFreqND L m‖ ^ (2 * α) * ‖g (latticeFreqND L m)‖ ^ 2 ≤
        C_g ^ 2 * L ^ (2 * d) * ∏ j : Fin d, ((1 + |(m j : ℝ)|) ^ 2)⁻¹ := by
      have h1 : ‖latticeFreqND L m‖ ^ (2 * α) * ‖g (latticeFreqND L m)‖ ^ 2 *
            (1 + ‖latticeFreqND L m‖) ^ (2 * d) ≤ C_g ^ 2 := by
        calc ‖latticeFreqND L m‖ ^ (2 * α) * ‖g (latticeFreqND L m)‖ ^ 2 *
              (1 + ‖latticeFreqND L m‖) ^ (2 * d)
            ≤ (1 + ‖latticeFreqND L m‖) ^ (2 * Nat.ceil α) * ‖g (latticeFreqND L m)‖ ^ 2 *
                (1 + ‖latticeFreqND L m‖) ^ (2 * d) := by gcongr
          _ = (1 + ‖latticeFreqND L m‖) ^ (2 * N) * ‖g (latticeFreqND L m)‖ ^ 2 := by
                rw [h2N, pow_add]; ring
          _ ≤ C_g ^ 2 := hg_sq
      have hpos_d : 0 < (1 + ‖latticeFreqND L m‖) ^ (2 * d) := by positivity
      have hdiv : ‖latticeFreqND L m‖ ^ (2 * α) * ‖g (latticeFreqND L m)‖ ^ 2 ≤
          C_g ^ 2 * ((1 + ‖latticeFreqND L m‖) ^ (2 * d))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos_d]
        exact h1
      have hinv2 : ((1 + ‖latticeFreqND L m‖) ^ (2 * d))⁻¹ ≤
          L ^ (2 * d) * ∏ j : Fin d, ((1 + |(m j : ℝ)|) ^ 2)⁻¹ := by
        have hstep := mul_le_mul_of_nonneg_left hinv_prod (pow_pos hL (2 * d)).le
        rw [mul_inv_cancel₀ (pow_pos hL (2 * d)).ne'] at hstep
        have hstep2 := mul_le_mul_of_nonneg_right hstep (inv_nonneg.mpr hpos_d.le)
        rw [one_mul] at hstep2
        calc ((1 + ‖latticeFreqND L m‖) ^ (2 * d))⁻¹
            ≤ L ^ (2 * d) * ((1 + ‖latticeFreqND L m‖) ^ (2 * d) *
                ∏ j : Fin d, ((1 + |(m j : ℝ)|) ^ 2)⁻¹) *
                ((1 + ‖latticeFreqND L m‖) ^ (2 * d))⁻¹ := hstep2
          _ = L ^ (2 * d) * ∏ j : Fin d, ((1 + |(m j : ℝ)|) ^ 2)⁻¹ := by
                field_simp [hpos_d.ne']
      calc ‖latticeFreqND L m‖ ^ (2 * α) * ‖g (latticeFreqND L m)‖ ^ 2
          ≤ C_g ^ 2 * ((1 + ‖latticeFreqND L m‖) ^ (2 * d))⁻¹ := hdiv
        _ ≤ C_g ^ 2 * (L ^ (2 * d) * ∏ j : Fin d, ((1 + |(m j : ℝ)|) ^ 2)⁻¹) := by gcongr
        _ = C_g ^ 2 * L ^ (2 * d) * ∏ j : Fin d, ((1 + |(m j : ℝ)|) ^ 2)⁻¹ := by ring
    calc ‖latticeFreqND L m‖ ^ (2 * α) * ((L ^ d)⁻¹ ^ 2 * ‖g (latticeFreqND L m)‖ ^ 2)
        = (L ^ d)⁻¹ ^ 2 * (‖latticeFreqND L m‖ ^ (2 * α) * ‖g (latticeFreqND L m)‖ ^ 2) := by ring
      _ ≤ (L ^ d)⁻¹ ^ 2 * (C_g ^ 2 * L ^ (2 * d) *
            ∏ j : Fin d, ((1 + |(m j : ℝ)|) ^ 2)⁻¹) := by gcongr
      _ = (L ^ d)⁻¹ ^ 2 * C_g ^ 2 * L ^ (2 * d) *
            ∏ j : Fin d, ((1 + |(m j : ℝ)|) ^ 2)⁻¹ := by ring
  let S_H : ℝ := Real.sqrt (L ^ d * ∑' m : Fin d → ℤ,
    ‖latticeFreqND L m‖ ^ (2 * α) *
      ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η₀) (latticeFreqND L m)‖ ^ 2)
  refine ⟨η₀, S_H, Real.sqrt_nonneg _, hnorm_gt, hsum, ?_⟩
  have htsum_nn : 0 ≤ L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η₀) (latticeFreqND L m)‖ ^ 2 :=
    mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  rw [Real.sq_sqrt htsum_nn]

end TwoStageFullyDiscreteAndWitnessND

end MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
