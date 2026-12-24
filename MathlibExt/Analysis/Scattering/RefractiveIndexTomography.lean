/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D
public import MathlibExt.Analysis.Scattering.ElementaryWiring3D
public import MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon

/-!
# Physical Acoustic & Optical Refractive-Index Tomography (AH2)

This module specializes the closed-form diffraction tomography stack of `ElementaryWiring3D`,
`ElementaryMandacheAndRecon`, and `PhysicalFarFieldBornBranch3D` directly to the physical
**Helmholtz refractive-index equation** `Δu + k² n(x) u = 0` (`q = k²(1 - n)`, `η = n - 1`),
including optical refractive index `n = m²` and acoustic sound speed `n = (c₀ / c)²`, parameterized
explicitly by wavelength `λ = 2π / k`.

## Main Results

1. **Wavelength, Refractive Index, Optical Index & Acoustic Sound Speed (`Section 1`):**
   - `wavelength`, `wavenumberOfWavelength`, `ewaldBall_radius_eq_two_div_wavelength`.
   - `refractiveContrast`, `refractiveIndexOfContrast`, `helmholtz_refractive_eq_contrast`,
     `refractiveContrast_passive_iff`.
   - `opticalSqIndex`, `opticalIndex_passive`, `norm_opticalIndex_sub_le`.
   - `acousticSlownessSq`, `acousticSlownessSq_passive`, `abs_soundSpeed_sub_le`.
2. **Wavelength-Scale Ewald Constant, Born Error Budget & Explicit Stability Radius (`Section 2`):**
   - `ewaldBall_volume_toReal_eq`, `ewaldConst_eq_elem`, `ewaldConst_eq_wavelength`.
   - `measBound_le_elem`, `measBound_mul_greenBound_le`.
   - `norm_physicalFarField_sub_bornFarField_le` and
     `norm_physicalFarField_sub_bornFarField_wavelength_le`: explicit quadratic `O((R/λ²)² ‖η‖²)`
     Born-vs-nonlinear far-field error budget.
   - `elemBornRadius3D`, `refractive_born_branch_elem_stability_3D`,
     `refractive_voxel_wavelength_stability_3D`, and `refractive_hat_wavelength_stability_3D`
     eliminating existential `∃ r` from `PhysicalFarFieldBornBranch3D`.
3. **Global 3D Arbitrary-Contrast Refractive-Index Uniqueness & Log-Stability (`Section 3`):**
   - `refractive_uniqueness_3D`, `refractive_full_aperture_elem_log_stability_3D`,
     `optical_full_aperture_elem_log_stability_3D`,
     `acoustic_full_aperture_elem_log_stability_3D`, and
     `refractive_caps_elem_log_stability_3D`.
4. **Global 2D Refractive-Index Stability, Reconstruction & Mandache Optimality (`Section 4`):**
   - `refractive_full_aperture_elem_log_stability_2D`,
     `optical_full_aperture_elem_log_stability_2D`,
     `acoustic_full_aperture_elem_log_stability_2D`, and
     `refractive_arcs_elem_log_stability_2D`.
   - `elemRefractiveRecon2D`, `elemRefractiveRecon2DArcs`,
     `integral_norm_sq_elemRefractiveRecon2D_sub_le`,
     `integral_norm_sq_elemRefractiveRecon2DArcs_sub_le`, and
     `refractive_logType_sharp2D_elementary`.
5. **Unified 6-Clause Capstone (`Section 5`):**
   - `refractive_index_tomography_closed_form_capstone`.

All results depend strictly on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.RefractiveIndexTomography

open MeasureTheory Metric Set Filter Topology Real FourierTransform
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace Laplacian

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.VoxelVisibilityMargin
open MathlibExt.Analysis.Scattering.HatVisibilityMargin
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.EwaldFarFieldStability
open MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.LimitedApertureStability3D
open MathlibExt.Analysis.Scattering.ElementaryWiring3D
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D
open MathlibExt.Analysis.Scattering.ElementaryConstants2D
open MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D
open MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D
open MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability

/-! ### Section 1: Wavelength, refractive index, optical index & acoustic sound speed -/

section WavelengthAndMedium

/-- Physical wavelength `λ = 2π / k` associated to wavenumber `k`. -/
def wavelength (k : ℝ) : ℝ := 2 * Real.pi / k

/-- Wavenumber `k = 2π / λ` associated to wavelength `λ`. -/
def wavenumberOfWavelength (lam : ℝ) : ℝ := 2 * Real.pi / lam

theorem wavelength_pos {k : ℝ} (hk : 0 < k) : 0 < wavelength k := by
  have := Real.pi_pos; unfold wavelength; positivity

theorem wavenumberOfWavelength_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < wavenumberOfWavelength lam := by
  have := Real.pi_pos; unfold wavenumberOfWavelength; positivity

theorem wavenumberOfWavelength_wavelength {k : ℝ} (hk : k ≠ 0) :
    wavenumberOfWavelength (wavelength k) = k := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold wavenumberOfWavelength wavelength
  field_simp [hk, hpi]

theorem wavelength_wavenumberOfWavelength {lam : ℝ} (hlam : lam ≠ 0) :
    wavelength (wavenumberOfWavelength lam) = lam := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold wavenumberOfWavelength wavelength
  field_simp [hlam, hpi]

/-- Ewald ball radius expressed in wavelength units: `|k| / π = 2 / λ` for `k > 0`. -/
theorem ewaldBall_radius_eq_two_div_wavelength {k : ℝ} (hk : 0 < k) :
    |k| / Real.pi = 2 / wavelength k := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [abs_of_pos hk, wavelength]
  field_simp [hk.ne', hpi]

/-- Scattering contrast `η(x) = n(x) - 1` of a refractive-index field `n`. -/
def refractiveContrast {α : Type*} (n : α → ℂ) (x : α) : ℂ := n x - 1

/-- Refractive index `n(x) = 1 + η(x)` of a scattering contrast `η`. -/
def refractiveIndexOfContrast {α : Type*} (η : α → ℂ) (x : α) : ℂ := 1 + η x

theorem refractiveContrast_ofContrast {α : Type*} (η : α → ℂ) (x : α) :
    refractiveContrast (refractiveIndexOfContrast η) x = η x := by
  unfold refractiveContrast refractiveIndexOfContrast; ring

theorem refractiveIndexOfContrast_contrast {α : Type*} (n : α → ℂ) (x : α) :
    refractiveIndexOfContrast (refractiveContrast n) x = n x := by
  unfold refractiveContrast refractiveIndexOfContrast; ring

theorem refractiveContrast_sub {α : Type*} (n₁ n₂ : α → ℂ) (x : α) :
    refractiveContrast n₁ x - refractiveContrast n₂ x = n₁ x - n₂ x := by
  unfold refractiveContrast; ring

/-- Exact identity rewriting `Δu + k² n u` into contrast form `Δu + k² (1 + η) u`. -/
theorem helmholtz_refractive_eq_contrast {d : ℕ} (u n : Rd d → ℂ) (k : ℝ) (x : Rd d) :
    Δ u x + (k : ℂ) ^ 2 * n x * u x =
      Δ u x + (k : ℂ) ^ 2 * (1 + refractiveContrast n x) * u x := by
  unfold refractiveContrast; ring

theorem refractiveContrast_passive_iff {α : Type*} (n : α → ℂ) (x : α) :
    0 ≤ (refractiveContrast n x).im ↔ 0 ≤ (n x).im := by
  simp [refractiveContrast]

/-- Squared complex optical refractive index `n(x) = m(x)²`. -/
def opticalSqIndex {α : Type*} (m : α → ℂ) (x : α) : ℂ := m x ^ 2

/-- Passive optical media (`Re m ≥ 0`, `Im m ≥ 0`) have passive contrast `Im (m² - 1) ≥ 0`. -/
theorem opticalIndex_passive {α : Type*} {m : α → ℂ} {x : α}
    (hre : 0 ≤ (m x).re) (him : 0 ≤ (m x).im) :
    0 ≤ (refractiveContrast (opticalSqIndex m) x).im := by
  rw [refractiveContrast_passive_iff, opticalSqIndex, sq, Complex.mul_im]
  nlinarith

/-- Pointwise stability of optical refractive index `m` from squared contrast `m² - 1`. -/
theorem norm_opticalIndex_sub_le {α : Type*} {m₁ m₂ : α → ℂ} {x : α} {m_min : ℝ}
    (hm_min : 0 < m_min) (hre₁ : m_min ≤ (m₁ x).re) (hre₂ : m_min ≤ (m₂ x).re) :
    ‖m₁ x - m₂ x‖ ≤ (1 / (2 * m_min)) *
      ‖refractiveContrast (opticalSqIndex m₁) x - refractiveContrast (opticalSqIndex m₂) x‖ := by
  rw [refractiveContrast_sub, opticalSqIndex, opticalSqIndex]
  have hfac : m₁ x ^ 2 - m₂ x ^ 2 = (m₁ x - m₂ x) * (m₁ x + m₂ x) := by ring
  have hsum : 2 * m_min ≤ ‖m₁ x + m₂ x‖ := by
    calc 2 * m_min ≤ (m₁ x).re + (m₂ x).re := by linarith
      _ = (m₁ x + m₂ x).re := (Complex.add_re _ _).symm
      _ ≤ ‖m₁ x + m₂ x‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  rw [hfac, norm_mul, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc ‖m₁ x - m₂ x‖ * (2 * m_min)
      ≤ ‖m₁ x - m₂ x‖ * ‖m₁ x + m₂ x‖ :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)

/-- Squared acoustic slowness ratio `n(x) = (c₀ / c(x))²` relative to background speed `c₀`. -/
def acousticSlownessSq {α : Type*} (c₀ : ℝ) (c : α → ℝ) (x : α) : ℂ :=
  (((c₀ / c x) ^ 2 : ℝ) : ℂ)

/-- Real acoustic media are always passive (`Im n = 0 ≥ 0`). -/
theorem acousticSlownessSq_passive {α : Type*} (c₀ : ℝ) (c : α → ℝ) (x : α) :
    0 ≤ (refractiveContrast (acousticSlownessSq c₀ c) x).im := by
  rw [refractiveContrast_passive_iff, acousticSlownessSq, Complex.ofReal_im]

/-- Pointwise stability of acoustic sound speed `c(x)` from squared slowness contrast. -/
theorem abs_soundSpeed_sub_le {α : Type*} {c₀ c_min c_max : ℝ} {c₁ c₂ : α → ℝ} {x : α}
    (hc₀ : 0 < c₀) (hc_min : 0 < c_min) (h₁l : c_min ≤ c₁ x) (h₁u : c₁ x ≤ c_max)
    (h₂l : c_min ≤ c₂ x) (h₂u : c₂ x ≤ c_max) :
    |c₁ x - c₂ x| ≤ (c_max ^ 4 / (2 * c₀ ^ 2 * c_min)) *
      ‖refractiveContrast (acousticSlownessSq c₀ c₁) x -
        refractiveContrast (acousticSlownessSq c₀ c₂) x‖ := by
  have hc₁ : 0 < c₁ x := lt_of_lt_of_le hc_min h₁l
  have hc₂ : 0 < c₂ x := lt_of_lt_of_le hc_min h₂l
  have hc_max : 0 < c_max := lt_of_lt_of_le hc₁ h₁u
  rw [refractiveContrast_sub, acousticSlownessSq, acousticSlownessSq, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  have hfac : (c₀ / c₁ x) ^ 2 - (c₀ / c₂ x) ^ 2 =
      c₀ ^ 2 * (c₁ x + c₂ x) * (c₂ x - c₁ x) / (c₁ x ^ 2 * c₂ x ^ 2) := by
    field_simp [hc₁.ne', hc₂.ne']
    ring
  rw [hfac, abs_div, abs_mul, abs_mul, abs_sub_comm (c₂ x) (c₁ x),
    abs_of_pos (sq_pos_of_pos hc₀), abs_of_pos (add_pos hc₁ hc₂),
    abs_of_pos (mul_pos (sq_pos_of_pos hc₁) (sq_pos_of_pos hc₂))]
  have hnum : 2 * c₀ ^ 2 * c_min ≤ c₀ ^ 2 * (c₁ x + c₂ x) := by
    have : 2 * c_min ≤ c₁ x + c₂ x := by linarith
    nlinarith [sq_nonneg c₀]
  have hden : c₁ x ^ 2 * c₂ x ^ 2 ≤ c_max ^ 4 := by
    have h1 : c₁ x ^ 2 ≤ c_max ^ 2 := pow_le_pow_left₀ hc₁.le h₁u 2
    have h2 : c₂ x ^ 2 ≤ c_max ^ 2 := pow_le_pow_left₀ hc₂.le h₂u 2
    calc c₁ x ^ 2 * c₂ x ^ 2 ≤ c_max ^ 2 * c_max ^ 2 :=
          mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      _ = c_max ^ 4 := by ring
  have hfrac : 2 * c₀ ^ 2 * c_min / c_max ^ 4 ≤
      c₀ ^ 2 * (c₁ x + c₂ x) / (c₁ x ^ 2 * c₂ x ^ 2) :=
    div_le_div₀ (by positivity) hnum (by positivity) hden
  calc |c₁ x - c₂ x|
      = (c_max ^ 4 / (2 * c₀ ^ 2 * c_min)) *
          ((2 * c₀ ^ 2 * c_min / c_max ^ 4) * |c₁ x - c₂ x|) := by
        field_simp [hc_max.ne', hc₀.ne', hc_min.ne']
    _ ≤ (c_max ^ 4 / (2 * c₀ ^ 2 * c_min)) *
          ((c₀ ^ 2 * (c₁ x + c₂ x) / (c₁ x ^ 2 * c₂ x ^ 2)) * |c₁ x - c₂ x|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)) (by positivity)
    _ = (c_max ^ 4 / (2 * c₀ ^ 2 * c_min)) *
          (c₀ ^ 2 * (c₁ x + c₂ x) * |c₁ x - c₂ x| / (c₁ x ^ 2 * c₂ x ^ 2)) := by
        ring

end WavelengthAndMedium

/-! ### Section 2: Wavelength-scale Ewald constant, Born error budget & explicit Born radius -/

section WavelengthEwaldAndBorn

/-- Exact Lebesgue volume of the 3D Ewald ball `closedBall 0 (|k| / π)` for `k > 0`. -/
theorem ewaldBall_volume_toReal_eq {k : ℝ} (hk : 0 < k) :
    (volume (ewaldBall k)).toReal = 4 * k ^ 3 / (3 * Real.pi ^ 2) := by
  have hpi := Real.pi_pos
  unfold ewaldBall
  rw [volume_closedBall_R3 0 (by positivity : 0 ≤ |k| / Real.pi),
    ENNReal.toReal_ofReal (by positivity), abs_of_pos hk]
  field_simp [hpi.ne']

/-- Exact closed-form evaluation of `ewaldConst k = 8 / √(3 k)` for `k > 0`. -/
theorem ewaldConst_eq_elem {k : ℝ} (hk : 0 < k) :
    ewaldConst k = 8 / Real.sqrt (3 * k) := by
  have hpi := Real.pi_pos
  unfold ewaldConst
  rw [ewaldBall_volume_toReal_eq hk]
  have hpos_l : 0 ≤ Real.sqrt (4 * k ^ 3 / (3 * Real.pi ^ 2)) * (4 * Real.pi / k ^ 2) := by
    positivity
  have hpos_r : 0 ≤ 8 / Real.sqrt (3 * k) := by positivity
  have hsq : (Real.sqrt (4 * k ^ 3 / (3 * Real.pi ^ 2)) * (4 * Real.pi / k ^ 2)) ^ 2 =
      (8 / Real.sqrt (3 * k)) ^ 2 := by
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hk.ne', hpi.ne']
    ring
  nlinarith

/-- Exact wavelength-scale Ewald constant `ewaldConst k = 4 √(2 λ / (3π))` for `k > 0`. -/
theorem ewaldConst_eq_wavelength {k : ℝ} (hk : 0 < k) :
    ewaldConst k = 4 * Real.sqrt (2 * wavelength k / (3 * Real.pi)) := by
  have hpi := Real.pi_pos
  rw [ewaldConst_eq_elem hk]
  have hpos_l : 0 ≤ 8 / Real.sqrt (3 * k) := by positivity
  have hpos_r : 0 ≤ 4 * Real.sqrt (2 * wavelength k / (3 * Real.pi)) := by positivity
  have hsq : (8 / Real.sqrt (3 * k)) ^ 2 =
      (4 * Real.sqrt (2 * wavelength k / (3 * Real.pi))) ^ 2 := by
    unfold wavelength
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hk.ne', hpi.ne']
    ring
  nlinarith

/-- Elementary upper bound on `measBound k X` for `X ⊆ closedBall 0 R`. -/
theorem measBound_le_elem (k : ℝ) {X : Set R3} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) :
    measBound k X ≤ k ^ 2 / (4 * Real.pi) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) := by
  unfold measBound
  have hv : (volume X).toReal ≤ 4 * Real.pi / 3 * R ^ 3 := by
    have hle : volume X ≤ volume (closedBall (0 : R3) R) := measure_mono hXsub
    rw [volume_closedBall_R3 0 hR.le] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  gcongr

/-- Elementary upper bound on the product `measBound k X * greenBound k R`. -/
theorem measBound_mul_greenBound_le (k : ℝ) {X : Set R3} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) :
    measBound k X * greenBound k R ≤
      Real.sqrt (2 / 3) * k ^ 4 * R ^ 2 / (4 * Real.pi) := by
  have hpi := Real.pi_pos
  have hm := measBound_le_elem k hR hXsub
  have hg := greenBound_nonneg k R
  have hsq : Real.sqrt (4 * Real.pi / 3 * R ^ 3) * Real.sqrt (R / (2 * Real.pi)) =
      Real.sqrt (2 / 3) * R ^ 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : 4 * Real.pi / 3 * R ^ 3 * (R / (2 * Real.pi)) = (2 / 3) * (R ^ 2) ^ 2 := by
      field_simp [hpi.ne']; ring
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg R)]
  calc measBound k X * greenBound k R
      ≤ (k ^ 2 / (4 * Real.pi) * Real.sqrt (4 * Real.pi / 3 * R ^ 3)) *
          (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) :=
        mul_le_mul_of_nonneg_right hm hg
    _ = k ^ 4 / (4 * Real.pi) *
          (Real.sqrt (4 * Real.pi / 3 * R ^ 3) * Real.sqrt (R / (2 * Real.pi))) := by ring
    _ = Real.sqrt (2 / 3) * k ^ 4 * R ^ 2 / (4 * Real.pi) := by rw [hsq]; ring

private theorem bornFarField_zero {X : Set R3} {hX : MeasurableSet X} (k : ℝ) (ω θ : R3) :
    bornFarField k (0 : SupportedL2 X hX) ω θ = 0 := by
  rw [bornFarField_eq_fourier, Real.fourier_eq]
  have hae : (((0 : SupportedL2 X hX) : L2R 3) : R3 → ℂ) =ᵐ[volume] 0 :=
    Lp.coeFn_zero ℂ 2 volume
  have h0 : ∫ v : EuclideanSpace ℝ (Fin 3),
      𝐞 (-⟪v, (k / (2 * Real.pi)) • (ω - θ)⟫) •
        (((0 : SupportedL2 X hX) : L2R 3) : R3 → ℂ) v = 0 := by
    calc _ = ∫ _v : EuclideanSpace ℝ (Fin 3), (0 : ℂ) :=
          integral_congr_ae (hae.mono fun x hx => by
            change 𝐞 _ • (((0 : SupportedL2 X hX) : L2R 3) : R3 → ℂ) x = 0
            rw [show (((0 : SupportedL2 X hX) : L2R 3) : R3 → ℂ) x = 0 from hx, smul_zero])
      _ = 0 := integral_zero _ _
  rw [h0, mul_zero]

private theorem farField_zero {X : Set R3} {hX : MeasurableSet X} (k : ℝ)
    (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (ω θ : R3) :
    farField k hX hXfin hR hXsub (0 : SupportedL2 X hX) ω θ = 0 := by
  have hG : ‖(farFieldSystem k hX hXfin hR hXsub ω θ).G‖ *
      ‖(0 : SupportedL2 X hX)‖ < 1 := by simp
  rw [farField, (farFieldSystem k hX hXfin hR hXsub ω θ).forwardMap_eq_firstBorn_add_nonlinearPart
    hG]
  have h1 : (farFieldSystem k hX hXfin hR hXsub ω θ).firstBorn 0 = 0 :=
    bornFarField_zero k ω θ
  have h2 : (farFieldSystem k hX hXfin hR hXsub ω θ).nonlinearPart 0 = 0 := by
    unfold nonlinearPart
    simp
  rw [h1, zero_add, h2]

/-- **Explicit Born-vs-Nonlinear Far-Field Error Budget (wavenumber form):**
below half the Born threshold `2 g ‖η‖ ≤ 1`,
`‖A_η(ω, θ) - B_η(ω, θ)‖ ≤ 2 √(2/3) (k⁴ R² / π) ‖η‖²`. -/
theorem norm_physicalFarField_sub_bornFarField_le {X : Set R3} (hX : MeasurableSet X)
    (hXfin : volume X ≠ ⊤) {R k : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (hborn : 2 * (greenBound k R * ‖η‖) ≤ 1) (ω θ : R3) :
    ‖farFieldAmplitude3D k η (totalField k hX hR hXsub η θ) ω - bornFarField k η ω θ‖ ≤
      2 * Real.sqrt (2 / 3) * (k ^ 4 * R ^ 2 / Real.pi) * ‖η‖ ^ 2 := by
  have hlt : greenBound k R * ‖η‖ < 1 := by linarith
  have hphys := farField_eq_physical k hXfin hR hXsub η ω θ hlt
  rw [← hphys]
  have hsub := norm_farField_sub_born_sub_le k hXfin hR hXsub ω θ (r := ‖η‖) (norm_nonneg _)
    hborn (η₁ := η) (η₂ := 0) le_rfl (by simp)
  rw [farField_zero k hXfin hR hXsub ω θ, bornFarField_zero k ω θ, sub_zero, sub_zero,
    sub_zero] at hsub
  have hmg := measBound_mul_greenBound_le k hR hXsub
  calc ‖farField k hX hXfin hR hXsub η ω θ - bornFarField k η ω θ‖
      ≤ 8 * (measBound k X * greenBound k R) * ‖η‖ * ‖η‖ := by linarith
    _ ≤ 8 * (Real.sqrt (2 / 3) * k ^ 4 * R ^ 2 / (4 * Real.pi)) * ‖η‖ * ‖η‖ := by
        gcongr
    _ = 2 * Real.sqrt (2 / 3) * (k ^ 4 * R ^ 2 / Real.pi) * ‖η‖ ^ 2 := by ring

/-- **Explicit Born-vs-Nonlinear Far-Field Error Budget (wavelength form):**
`‖A_η(ω, θ) - B_η(ω, θ)‖ ≤ 32 π³ √(2/3) (R² / λ⁴) ‖η‖²`. -/
theorem norm_physicalFarField_sub_bornFarField_wavelength_le {X : Set R3} (hX : MeasurableSet X)
    (hXfin : volume X ≠ ⊤) {R k : ℝ} (hR : 0 < R) (hk : 0 < k)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hborn : 2 * (greenBound k R * ‖η‖) ≤ 1) (ω θ : R3) :
    ‖farFieldAmplitude3D k η (totalField k hX hR hXsub η θ) ω - bornFarField k η ω θ‖ ≤
      32 * Real.pi ^ 3 * Real.sqrt (2 / 3) * (R ^ 2 / wavelength k ^ 4) * ‖η‖ ^ 2 := by
  have hmain := norm_physicalFarField_sub_bornFarField_le hX hXfin hR hXsub η hborn ω θ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : 2 * Real.sqrt (2 / 3) * (k ^ 4 * R ^ 2 / Real.pi) * ‖η‖ ^ 2 =
      32 * Real.pi ^ 3 * Real.sqrt (2 / 3) * (R ^ 2 / wavelength k ^ 4) * ‖η‖ ^ 2 := by
    unfold wavelength
    field_simp [hk.ne', hpi]
    ring
  rwa [heq] at hmain

/-- **Explicit elementary Born stability radius** replacing existential `∃ r` in
`PhysicalFarFieldBornBranch3D`. -/
def elemBornRadius3D (k R c : ℝ) : ℝ :=
  min (1 / (2 * greenBound k R))
    (3 * Real.pi * c / (32 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2))

theorem elemBornRadius3D_pos {k R c : ℝ} (hk : 0 < k) (hR : 0 < R) (hc : 0 < c) :
    0 < elemBornRadius3D k R c := by
  have hpi := Real.pi_pos
  have hg : 0 < greenBound k R := by unfold greenBound; positivity
  unfold elemBornRadius3D
  exact lt_min (by positivity) (by positivity)

theorem two_mul_greenBound_mul_elemBornRadius3D_le_one {k R c : ℝ} (hk : 0 < k) (hR : 0 < R) :
    2 * (greenBound k R * elemBornRadius3D k R c) ≤ 1 := by
  have hg : 0 < greenBound k R := by unfold greenBound; positivity
  have hr : elemBornRadius3D k R c ≤ 1 / (2 * greenBound k R) := min_le_left _ _
  calc 2 * (greenBound k R * elemBornRadius3D k R c)
      ≤ 2 * (greenBound k R * (1 / (2 * greenBound k R))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hg.le) zero_le_two
    _ = 1 := by field_simp [hg.ne']

theorem sixteen_ewaldConst_measBound_greenBound_elemBornRadius3D_le {X : Set R3} {k R c : ℝ}
    (hk : 0 < k) (hR : 0 < R) (hc : 0 ≤ c) (hXsub : X ⊆ closedBall (0 : R3) R) :
    16 * ewaldConst k * measBound k X * greenBound k R * elemBornRadius3D k R c ≤ c := by
  have hpi := Real.pi_pos
  have hr : elemBornRadius3D k R c ≤
      3 * Real.pi * c / (32 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2) := min_le_right _ _
  have hprod_le : 16 * ewaldConst k * measBound k X * greenBound k R ≤
      32 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2 / (3 * Real.pi) := by
    rw [ewaldConst_eq_elem hk]
    have hmg := measBound_mul_greenBound_le k hR hXsub
    have hcoef : 16 * (8 / Real.sqrt (3 * k)) *
        (Real.sqrt (2 / 3) * k ^ 4 * R ^ 2 / (4 * Real.pi)) =
        32 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2 / (3 * Real.pi) := by
      have hsq23 : Real.sqrt (2 / 3) = Real.sqrt 2 / Real.sqrt 3 :=
        Real.sqrt_div zero_le_two 3
      have hsq3k : Real.sqrt (3 * k) = Real.sqrt 3 * Real.sqrt k :=
        Real.sqrt_mul (by norm_num) k
      have hpow : k ^ 4 / Real.sqrt k = k ^ (7 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast k 4, ← Real.rpow_sub hk]
        norm_num
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      rw [hsq23, hsq3k]
      calc 16 * (8 / (Real.sqrt 3 * Real.sqrt k)) *
              (Real.sqrt 2 / Real.sqrt 3 * k ^ 4 * R ^ 2 / (4 * Real.pi))
          = 32 * Real.sqrt 2 * (k ^ 4 / Real.sqrt k) * R ^ 2 /
              (Real.sqrt 3 * Real.sqrt 3 * Real.pi) := by
            field_simp [hpi.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
              (Real.sqrt_pos.mpr hk).ne']
            ring
        _ = 32 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2 / (3 * Real.pi) := by
            rw [hpow, hsq3]
    calc 16 * (8 / Real.sqrt (3 * k)) * measBound k X * greenBound k R
        = 16 * (8 / Real.sqrt (3 * k)) * (measBound k X * greenBound k R) := by ring
      _ ≤ 16 * (8 / Real.sqrt (3 * k)) *
            (Real.sqrt (2 / 3) * k ^ 4 * R ^ 2 / (4 * Real.pi)) := by gcongr
      _ = 32 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2 / (3 * Real.pi) := hcoef
  have hden_pos : 0 < 32 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2 := by positivity
  have hr_nn : 0 ≤ 3 * Real.pi * c / (32 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2) := by
    positivity
  have h0_nn : 0 ≤ 16 * ewaldConst k * measBound k X * greenBound k R := by
    have := ewaldConst_nonneg k; have := measBound_nonneg k X; have := greenBound_nonneg k R
    positivity
  calc 16 * ewaldConst k * measBound k X * greenBound k R * elemBornRadius3D k R c
      ≤ 16 * ewaldConst k * measBound k X * greenBound k R *
          (3 * Real.pi * c / (32 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2)) :=
        mul_le_mul_of_nonneg_left hr h0_nn
    _ ≤ (32 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2 / (3 * Real.pi)) *
          (3 * Real.pi * c / (32 * Real.sqrt 2 * k ^ (7 / 2 : ℝ) * R ^ 2)) :=
        mul_le_mul_of_nonneg_right hprod_le hr_nn
    _ = c := by field_simp [hpi.ne', hden_pos.ne']

/-- **Zero-Existential Born-Branch Refractive Stability (3D, wavelength form):**
on the explicit ball `‖η_i‖ ≤ elemBornRadius3D k R c`,
`‖η₁ - η₂‖ ≤ (8 √(2 λ / (3π)) / c) M`. -/
theorem refractive_born_branch_elem_stability_3D {X : Set R3} (hX : MeasurableSet X)
    (hXfin : volume X ≠ ⊤) {R k c M : ℝ} (hR : 0 < R) (hk : 0 < k) (hc : 0 < c)
    (hM0 : 0 ≤ M) (hXsub : X ⊆ closedBall (0 : R3) R)
    {η₁ η₂ : SupportedL2 X hX}
    (h₁ : ‖η₁‖ ≤ elemBornRadius3D k R c) (h₂ : ‖η₂‖ ≤ elemBornRadius3D k R c)
    (hvis : c * ‖η₁ - η₂‖ ≤
      ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k)
        ((η₁ - η₂ : SupportedL2 X hX) : L2R 3)‖)
    (hM : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω -
        farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω‖ ≤ M) :
    ‖η₁ - η₂‖ ≤ 8 * Real.sqrt (2 * wavelength k / (3 * Real.pi)) / c * M := by
  have hmain := norm_sub_le_of_physicalFarField hk.ne' hXfin hR hXsub hc
    (elemBornRadius3D_pos hk hR hc).le
    (two_mul_greenBound_mul_elemBornRadius3D_le_one hk hR)
    (sixteen_ewaldConst_measBound_greenBound_elemBornRadius3D_le hk hR hc.le hXsub)
    h₁ h₂ hvis hM0 hM
  rw [ewaldConst_eq_wavelength hk] at hmain
  calc ‖η₁ - η₂‖ ≤ 2 * (4 * Real.sqrt (2 * wavelength k / (3 * Real.pi))) / c * M := hmain
    _ = 8 * Real.sqrt (2 * wavelength k / (3 * Real.pi)) / c * M := by ring

theorem mesh_wavelength_iff_nyquist {k h : ℝ} (hk : 0 < k) (hh : 0 < h) :
    Real.sqrt 3 / 4 * wavelength k ≤ h ↔ Real.sqrt 3 / (2 * h) ≤ |k| / Real.pi := by
  have hpi := Real.pi_pos
  rw [ewaldBall_radius_eq_two_div_wavelength hk]
  have hlam := wavelength_pos hk
  rw [div_le_div_iff₀ (by positivity) hlam]
  constructor <;> intro H <;> nlinarith

/-- **Zero-Existential Wavelength-Scale Voxel Born Stability (3D):**
mesh size `h ≥ (√3 / 4) λ` gives explicit Lipschitz constant `π³ √(2 λ / (3π))` on the explicit
ball `‖η_i‖ ≤ elemBornRadius3D k R ((2 / π)³)`. -/
theorem refractive_voxel_wavelength_stability_3D {X : Set R3} {κ : Type*} [Fintype κ]
    (hX : MeasurableSet X) (hXfin : volume X ≠ ⊤) {R k h M : ℝ}
    (hR : 0 < R) (hk : 0 < k) (hh : 0 < h) (hM0 : 0 ≤ M)
    (hXsub : X ⊆ closedBall (0 : R3) R) {n : κ → Fin 3 → ℤ} (hn : Function.Injective n)
    (hmesh : Real.sqrt 3 / 4 * wavelength k ≤ h)
    {η₁ η₂ : SupportedL2 X hX}
    (hv₁ : (η₁ : L2R 3) ∈ voxelClass hh n) (hv₂ : (η₂ : L2R 3) ∈ voxelClass hh n)
    (h₁ : ‖η₁‖ ≤ elemBornRadius3D k R ((2 / Real.pi) ^ 3))
    (h₂ : ‖η₂‖ ≤ elemBornRadius3D k R ((2 / Real.pi) ^ 3))
    (hM : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω -
        farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω‖ ≤ M) :
    ‖η₁ - η₂‖ ≤ Real.pi ^ 3 * Real.sqrt (2 * wavelength k / (3 * Real.pi)) * M := by
  have hpi := Real.pi_pos
  have hc : (0 : ℝ) < (2 / Real.pi) ^ 3 := by positivity
  have hnyq := (mesh_wavelength_iff_nyquist hk hh).mp hmesh
  have hmain := voxel_norm_sub_le_of_physicalFarField hk.ne' hXfin hR hXsub hh hn hnyq
    (elemBornRadius3D_pos hk hR hc).le
    (two_mul_greenBound_mul_elemBornRadius3D_le_one hk hR)
    (sixteen_ewaldConst_measBound_greenBound_elemBornRadius3D_le hk hR hc.le hXsub)
    hv₁ hv₂ h₁ h₂ hM0 hM
  rw [ewaldConst_eq_wavelength hk] at hmain
  calc ‖η₁ - η₂‖
      ≤ 2 * (Real.pi / 2) ^ 3 * (4 * Real.sqrt (2 * wavelength k / (3 * Real.pi))) * M := hmain
    _ = Real.pi ^ 3 * Real.sqrt (2 * wavelength k / (3 * Real.pi)) * M := by ring

/-- **Zero-Existential Wavelength-Scale Hat (Q1) Born Stability (3D):**
mesh size `h ≥ (√3 / 4) λ` gives explicit Lipschitz constant `(π⁶ / 8) √(2 λ / (3π))` on the
explicit ball `‖η_i‖ ≤ elemBornRadius3D k R ((2 / π)⁶)`. -/
theorem refractive_hat_wavelength_stability_3D {X : Set R3} {κ : Type*} [Fintype κ]
    (hX : MeasurableSet X) (hXfin : volume X ≠ ⊤) {R k h M : ℝ}
    (hR : 0 < R) (hk : 0 < k) (hh : 0 < h) (hM0 : 0 ≤ M)
    (hXsub : X ⊆ closedBall (0 : R3) R) {n : κ → Fin 3 → ℤ} (hn : Function.Injective n)
    (hmesh : Real.sqrt 3 / 4 * wavelength k ≤ h)
    {η₁ η₂ : SupportedL2 X hX}
    (hv₁ : (η₁ : L2R 3) ∈ hatClass hh n) (hv₂ : (η₂ : L2R 3) ∈ hatClass hh n)
    (h₁ : ‖η₁‖ ≤ elemBornRadius3D k R ((2 / Real.pi) ^ (2 * 3)))
    (h₂ : ‖η₂‖ ≤ elemBornRadius3D k R ((2 / Real.pi) ^ (2 * 3)))
    (hM : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω -
        farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω‖ ≤ M) :
    ‖η₁ - η₂‖ ≤ Real.pi ^ 6 / 8 * Real.sqrt (2 * wavelength k / (3 * Real.pi)) * M := by
  have hpi := Real.pi_pos
  have hc : (0 : ℝ) < (2 / Real.pi) ^ (2 * 3) := by positivity
  have hnyq := (mesh_wavelength_iff_nyquist hk hh).mp hmesh
  have hmain := hat_norm_sub_le_of_farField hk.ne' hXfin hR hXsub hh hn hnyq
    (elemBornRadius3D_pos hk hR hc).le
    (two_mul_greenBound_mul_elemBornRadius3D_le_one hk hR)
    (sixteen_ewaldConst_measBound_greenBound_elemBornRadius3D_le hk hR hc.le hXsub)
    hv₁ hv₂ h₁ h₂ hM0 (fun ω θ hω hθ => by
      rw [farField_eq_physical k hXfin hR hXsub η₁ ω θ
            (greenBound_mul_lt_one (two_mul_greenBound_mul_elemBornRadius3D_le_one hk hR) h₁),
          farField_eq_physical k hXfin hR hXsub η₂ ω θ
            (greenBound_mul_lt_one (two_mul_greenBound_mul_elemBornRadius3D_le_one hk hR) h₂)]
      exact hM ω θ hω hθ)
  rw [ewaldConst_eq_wavelength hk] at hmain
  calc ‖η₁ - η₂‖
      ≤ 2 * (Real.pi / 2) ^ (2 * 3) *
          (4 * Real.sqrt (2 * wavelength k / (3 * Real.pi))) * M := hmain
    _ = Real.pi ^ 6 / 8 * Real.sqrt (2 * wavelength k / (3 * Real.pi)) * M := by ring

end WavelengthEwaldAndBorn

/-! ### Section 3: Global 3D arbitrary-contrast refractive-index uniqueness & log-stability -/

section Global3D

/-- **Global 3D Refractive-Index Uniqueness** from single-wavelength plane-wave far fields. -/
theorem refractive_uniqueness_3D {X : Set R3} {k R L : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (hRL : 2 * R < L)
    (η₁ η₂ : LInfR3 X) (hp₁ : IsPassive η₁) (hp₂ : IsPassive η₂)
    (hdata : SamePlaneWaveData k hX hR hXsub η₁ η₂) :
    η₁ = η₂ :=
  (physical_diffraction_tomography_3D_closed_form hk hX hR hXsub hRL).2.1 η₁ η₂ hp₁ hp₂ hdata

/-- **Global 3D Full-Aperture Elementary Log-Stability (wavelength form):**
`‖η₁ - η₂‖_{L²} ≤ rateConst k R L M S_H α γ · (log (π / (λ² δ)))^{-rateExponent α γ}`. -/
theorem refractive_full_aperture_elem_log_stability_3D {X : Set R3} {k R L M α S_H γ δ : ℝ}
    (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ)
    (η₁ η₂ : LInfR3 X) (hp₁ : IsPassive η₁) (hp₂ : IsPassive η₂)
    (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M)
    (hint : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hsob : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hδ : 0 < δ) (hδt : δ < elemNoiseThreshold3D k R L M α γ)
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      rateConst k R L M S_H α γ *
        Real.log (Real.pi / (wavelength k ^ 2 * δ)) ^ (-rateExponent α γ) := by
  have hmain := norm_sub_le_rate_of_noisy_farField_elemThreshold hk hX hR hXsub hRL hM hα hSH hγ
    η₁ η₂ hp₁ hp₂ hM₁ hM₂ hint hsob δ hδ hδt hdata
  have heq : k ^ 2 / (4 * Real.pi * δ) = Real.pi / (wavelength k ^ 2 * δ) := by
    unfold wavelength
    field_simp [hk.ne', Real.pi_ne_zero, hδ.ne']
    ring
  rwa [heq] at hmain

/-- **Global 3D Optical Index `m(x)` Elementary Log-Stability** (`n = m²`, `Re m_i ≥ m_min > 0`). -/
theorem optical_full_aperture_elem_log_stability_3D {X : Set R3}
    {k R L M α S_H γ δ m_min : ℝ} (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (hRL : 2 * R < L) (hM : 0 ≤ M) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (hγ : 0 < γ) (hm_min : 0 < m_min)
    {m₁ m₂ : R3 → ℂ} (hm₁_re : ∀ x ∈ X, m_min ≤ (m₁ x).re) (hm₂_re : ∀ x ∈ X, m_min ≤ (m₂ x).re)
    (η₁ η₂ : LInfR3 X) (hp₁ : IsPassive η₁) (hp₂ : IsPassive η₂)
    (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M)
    (hη₁_ae : (η₁ : R3 → ℂ) =ᵐ[volume.restrict X] refractiveContrast (opticalSqIndex m₁))
    (hη₂_ae : (η₂ : R3 → ℂ) =ᵐ[volume.restrict X] refractiveContrast (opticalSqIndex m₂))
    (hm_int : IntegrableOn (fun x => ‖m₁ x - m₂ x‖ ^ 2) X volume)
    (hint : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hsob : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hδ : 0 < δ) (hδt : δ < elemNoiseThreshold3D k R L M α γ)
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) :
    Real.sqrt (∫ x in X, ‖m₁ x - m₂ x‖ ^ 2) ≤
      (1 / (2 * m_min)) * rateConst k R L M S_H α γ *
        Real.log (Real.pi / (wavelength k ^ 2 * δ)) ^ (-rateExponent α γ) := by
  have hmain := refractive_full_aperture_elem_log_stability_3D hk hX hR hXsub hRL hM hα hSH hγ
    η₁ η₂ hp₁ hp₂ hM₁ hM₂ hint hsob hδ hδt hdata
  let u := (memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))
  have hsq_le : ∫ x in X, ‖m₁ x - m₂ x‖ ^ 2 ≤ (1 / (2 * m_min)) ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sq_eq_integral_norm_sq_L2Rd]
    have hpt : ∀ᵐ x ∂(volume.restrict X),
        ‖m₁ x - m₂ x‖ ^ 2 ≤ (1 / (2 * m_min)) ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 2 := by
      filter_upwards [ae_restrict_mem hX, hη₁_ae, hη₂_ae,
        ae_restrict_of_ae ((memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).coeFn_toLp),
        Lp.coeFn_sub η₁ η₂] with x hx h1 h2 hu hsub
      have hne : (u : R3 → ℂ) x =
          refractiveContrast (opticalSqIndex m₁) x - refractiveContrast (opticalSqIndex m₂) x := by
        rw [hu, contrastExt, Set.indicator_of_mem hx, hsub, Pi.sub_apply, h1, h2]
      rw [hne]
      have hpw := norm_opticalIndex_sub_le hm_min (hm₁_re x hx) (hm₂_re x hx)
      calc ‖m₁ x - m₂ x‖ ^ 2
          ≤ ((1 / (2 * m_min)) *
              ‖refractiveContrast (opticalSqIndex m₁) x -
                refractiveContrast (opticalSqIndex m₂) x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hpw 2
        _ = (1 / (2 * m_min)) ^ 2 *
              ‖refractiveContrast (opticalSqIndex m₁) x -
                refractiveContrast (opticalSqIndex m₂) x‖ ^ 2 := mul_pow ..
    have hu_int : Integrable (fun x : R3 => ‖(u : R3 → ℂ) x‖ ^ 2) volume :=
      (Lp.memLp u).norm.integrable_sq
    calc ∫ x in X, ‖m₁ x - m₂ x‖ ^ 2
        ≤ ∫ x in X, (1 / (2 * m_min)) ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 2 :=
          integral_mono_ae hm_int (hu_int.integrableOn.const_mul _) hpt
      _ = (1 / (2 * m_min)) ^ 2 * ∫ x in X, ‖(u : R3 → ℂ) x‖ ^ 2 := integral_const_mul _ _
      _ ≤ (1 / (2 * m_min)) ^ 2 * ∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hu_int (Eventually.of_forall fun _ => sq_nonneg _))
            (sq_nonneg _)
  have hsqrt : Real.sqrt (∫ x in X, ‖m₁ x - m₂ x‖ ^ 2) ≤ (1 / (2 * m_min)) * ‖u‖ := by
    calc Real.sqrt (∫ x in X, ‖m₁ x - m₂ x‖ ^ 2)
        ≤ Real.sqrt ((1 / (2 * m_min)) ^ 2 * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = (1 / (2 * m_min)) * ‖u‖ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
            Real.sqrt_sq (norm_nonneg _)]
  calc Real.sqrt (∫ x in X, ‖m₁ x - m₂ x‖ ^ 2)
      ≤ (1 / (2 * m_min)) * ‖u‖ := hsqrt
    _ ≤ (1 / (2 * m_min)) * (rateConst k R L M S_H α γ *
          Real.log (Real.pi / (wavelength k ^ 2 * δ)) ^ (-rateExponent α γ)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (1 / (2 * m_min)) * rateConst k R L M S_H α γ *
          Real.log (Real.pi / (wavelength k ^ 2 * δ)) ^ (-rateExponent α γ) := by ring

/-- **Global 3D Acoustic Sound-Speed `c(x)` Elementary Log-Stability** (`n = (c₀ / c)²`). -/
theorem acoustic_full_aperture_elem_log_stability_3D {X : Set R3}
    {k R L M α S_H γ δ c₀ c_min c_max : ℝ} (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (hRL : 2 * R < L) (hM : 0 ≤ M) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (hγ : 0 < γ) (hc₀ : 0 < c₀) (hc_min : 0 < c_min) (hc_le : c_min ≤ c_max)
    {c₁ c₂ : R3 → ℝ}
    (hc₁ : ∀ x ∈ X, c_min ≤ c₁ x ∧ c₁ x ≤ c_max) (hc₂ : ∀ x ∈ X, c_min ≤ c₂ x ∧ c₂ x ≤ c_max)
    (η₁ η₂ : LInfR3 X) (hp₁ : IsPassive η₁) (hp₂ : IsPassive η₂)
    (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M)
    (hη₁_ae : (η₁ : R3 → ℂ) =ᵐ[volume.restrict X] refractiveContrast (acousticSlownessSq c₀ c₁))
    (hη₂_ae : (η₂ : R3 → ℂ) =ᵐ[volume.restrict X] refractiveContrast (acousticSlownessSq c₀ c₂))
    (hc_int : IntegrableOn (fun x => (c₁ x - c₂ x) ^ 2) X volume)
    (hint : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hsob : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hδ : 0 < δ) (hδt : δ < elemNoiseThreshold3D k R L M α γ)
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) :
    Real.sqrt (∫ x in X, (c₁ x - c₂ x) ^ 2) ≤
      (c_max ^ 4 / (2 * c₀ ^ 2 * c_min)) * rateConst k R L M S_H α γ *
        Real.log (Real.pi / (wavelength k ^ 2 * δ)) ^ (-rateExponent α γ) := by
  have hc_max : 0 < c_max := lt_of_lt_of_le hc_min hc_le
  have hmain := refractive_full_aperture_elem_log_stability_3D hk hX hR hXsub hRL hM hα hSH hγ
    η₁ η₂ hp₁ hp₂ hM₁ hM₂ hint hsob hδ hδt hdata
  let u := (memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))
  let K : ℝ := c_max ^ 4 / (2 * c₀ ^ 2 * c_min)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hsq_le : ∫ x in X, (c₁ x - c₂ x) ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sq_eq_integral_norm_sq_L2Rd]
    have hpt : ∀ᵐ x ∂(volume.restrict X), (c₁ x - c₂ x) ^ 2 ≤ K ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 2 := by
      filter_upwards [ae_restrict_mem hX, hη₁_ae, hη₂_ae,
        ae_restrict_of_ae ((memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).coeFn_toLp),
        Lp.coeFn_sub η₁ η₂] with x hx h1 h2 hu hsub
      have hne : (u : R3 → ℂ) x =
          refractiveContrast (acousticSlownessSq c₀ c₁) x -
            refractiveContrast (acousticSlownessSq c₀ c₂) x := by
        rw [hu, contrastExt, Set.indicator_of_mem hx, hsub, Pi.sub_apply, h1, h2]
      rw [hne, ← sq_abs (c₁ x - c₂ x)]
      have hpw := abs_soundSpeed_sub_le hc₀ hc_min (hc₁ x hx).1 (hc₁ x hx).2
        (hc₂ x hx).1 (hc₂ x hx).2
      calc |c₁ x - c₂ x| ^ 2
          ≤ (K * ‖refractiveContrast (acousticSlownessSq c₀ c₁) x -
              refractiveContrast (acousticSlownessSq c₀ c₂) x‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hpw 2
        _ = K ^ 2 * ‖refractiveContrast (acousticSlownessSq c₀ c₁) x -
              refractiveContrast (acousticSlownessSq c₀ c₂) x‖ ^ 2 := mul_pow ..
    have hu_int : Integrable (fun x : R3 => ‖(u : R3 → ℂ) x‖ ^ 2) volume :=
      (Lp.memLp u).norm.integrable_sq
    calc ∫ x in X, (c₁ x - c₂ x) ^ 2
        ≤ ∫ x in X, K ^ 2 * ‖(u : R3 → ℂ) x‖ ^ 2 :=
          integral_mono_ae hc_int (hu_int.integrableOn.const_mul _) hpt
      _ = K ^ 2 * ∫ x in X, ‖(u : R3 → ℂ) x‖ ^ 2 := integral_const_mul _ _
      _ ≤ K ^ 2 * ∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hu_int (Eventually.of_forall fun _ => sq_nonneg _))
            (sq_nonneg _)
  have hsqrt : Real.sqrt (∫ x in X, (c₁ x - c₂ x) ^ 2) ≤ K * ‖u‖ := by
    calc Real.sqrt (∫ x in X, (c₁ x - c₂ x) ^ 2)
        ≤ Real.sqrt (K ^ 2 * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = K * ‖u‖ := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK, Real.sqrt_sq (norm_nonneg _)]
  calc Real.sqrt (∫ x in X, (c₁ x - c₂ x) ^ 2)
      ≤ K * ‖u‖ := hsqrt
    _ ≤ K * (rateConst k R L M S_H α γ *
          Real.log (Real.pi / (wavelength k ^ 2 * δ)) ^ (-rateExponent α γ)) :=
        mul_le_mul_of_nonneg_left hmain hK
    _ = K * rateConst k R L M S_H α γ *
          Real.log (Real.pi / (wavelength k ^ 2 * δ)) ^ (-rateExponent α γ) := by ring

/-- **Global 3D Limited-Aperture (Open Caps) Elementary Log-Stability (wavelength form).** -/
theorem refractive_caps_elem_log_stability_3D {X : Set R3} {k R L M α S_H γ ε₁ ε₂ δ : ℝ}
    (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ)
    (η₁ η₂ : LInfR3 X) (hp₁ : IsPassive η₁) (hp₂ : IsPassive η₂)
    (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M)
    (hint : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hsob : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 < δ)
    (hδt : δ < elemCapNoiseThreshold3D k R L M α γ ε₁ ε₂)
    (hcap : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      rateConst k R L M S_H α γ *
        Real.log (Real.pi / (wavelength k ^ 2 * elemCapRate3D k R M ε₁ ε₂ δ)) ^
          (-rateExponent α γ) := by
  have hmain := norm_sub_le_rate_of_caps_elem hk hX hR hXsub hRL hM hα hSH hγ
    η₁ η₂ hp₁ hp₂ hM₁ hM₂ hint hsob hq₁ hq₂ hε₁ hε₂ hδ hδt hcap
  have hpos := elemCapRate3D_pos k R M ε₁ ε₂ hδ
  have heq : k ^ 2 / (4 * Real.pi * elemCapRate3D k R M ε₁ ε₂ δ) =
      Real.pi / (wavelength k ^ 2 * elemCapRate3D k R M ε₁ ε₂ δ) := by
    unfold wavelength
    field_simp [hk.ne', Real.pi_ne_zero, hpos.ne']
    ring
  rwa [heq] at hmain

end Global3D

/-! ### Section 4: Global 2D refractive-index stability, reconstruction & Mandache optimality -/

section Global2D

/-- **Global 2D Full-Aperture Elementary Log-Stability** directly on refractive indices `n₁, n₂`. -/
theorem refractive_full_aperture_elem_log_stability_2D {k ρ δ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (L M : ℝ≥0) {n₁ n₂ : ℂ → ℂ}
    (h₁ : IsLipc ρ (refractiveContrast n₁)) (h₂ : IsLipc ρ (refractiveContrast n₂))
    (hL₁ : LipschitzWith L (refractiveContrast n₁))
    (hL₂ : LipschitzWith L (refractiveContrast n₂))
    (hM₁ : ∀ z, ‖refractiveContrast n₁ z‖ ≤ M) (hM₂ : ∀ z, ‖refractiveContrast n₂ z‖ ≤ M)
    (hp₁ : ∀ z, 0 ≤ (n₁ z).im) (hp₂ : ∀ z, 0 ≤ (n₂ z).im)
    (hδ : 0 < δ) (hδ₀ : δ ≤ elemNoiseLevel2D k ρ M)
    (hdata : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      ‖ffData2D hk ρ (refractiveContrast n₁) θ θ' -
        ffData2D hk ρ (refractiveContrast n₂) θ θ'‖ ≤ δ) :
    ∫ z : ℂ, ‖n₁ z - n₂ z‖ ^ 2 ≤
      elemStabilityConst2D k ρ L M * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have h := integral_norm_sq_sub_le_log_rate_elementary hk hρ L M h₁ h₂ hL₁ hL₂ hM₁ hM₂
    (fun z => (refractiveContrast_passive_iff n₁ z).mpr (hp₁ z))
    (fun z => (refractiveContrast_passive_iff n₂ z).mpr (hp₂ z)) hδ hδ₀ hdata
  simpa only [refractiveContrast_sub] using h

/-- **Global 2D Optical Index `m(z)` Elementary Log-Stability** (`n = m²`, `Re m_i ≥ m_min > 0`). -/
theorem optical_full_aperture_elem_log_stability_2D {k ρ δ m_min : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (L M : ℝ≥0) (hm_min : 0 < m_min) {m₁ m₂ : ℂ → ℂ}
    (hre₁ : ∀ z, m_min ≤ (m₁ z).re) (hre₂ : ∀ z, m_min ≤ (m₂ z).re)
    (him₁ : ∀ z, 0 ≤ (m₁ z).im) (him₂ : ∀ z, 0 ≤ (m₂ z).im)
    (h₁ : IsLipc ρ (refractiveContrast (opticalSqIndex m₁)))
    (h₂ : IsLipc ρ (refractiveContrast (opticalSqIndex m₂)))
    (hL₁ : LipschitzWith L (refractiveContrast (opticalSqIndex m₁)))
    (hL₂ : LipschitzWith L (refractiveContrast (opticalSqIndex m₂)))
    (hM₁ : ∀ z, ‖refractiveContrast (opticalSqIndex m₁) z‖ ≤ M)
    (hM₂ : ∀ z, ‖refractiveContrast (opticalSqIndex m₂) z‖ ≤ M)
    (hm_int : Integrable (fun z : ℂ => ‖m₁ z - m₂ z‖ ^ 2) volume)
    (hδ : 0 < δ) (hδ₀ : δ ≤ elemNoiseLevel2D k ρ M)
    (hdata : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      ‖ffData2D hk ρ (refractiveContrast (opticalSqIndex m₁)) θ θ' -
        ffData2D hk ρ (refractiveContrast (opticalSqIndex m₂)) θ θ'‖ ≤ δ) :
    ∫ z : ℂ, ‖m₁ z - m₂ z‖ ^ 2 ≤
      (1 / (2 * m_min)) ^ 2 * elemStabilityConst2D k ρ L M * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have hmain := integral_norm_sq_sub_le_log_rate_elementary hk hρ L M h₁ h₂ hL₁ hL₂ hM₁ hM₂
    (fun z => opticalIndex_passive (by linarith [hre₁ z]) (him₁ z))
    (fun z => opticalIndex_passive (by linarith [hre₂ z]) (him₂ z)) hδ hδ₀ hdata
  have hη_int : Integrable (fun z : ℂ =>
      ‖refractiveContrast (opticalSqIndex m₁) z -
        refractiveContrast (opticalSqIndex m₂) z‖ ^ 2) volume :=
    ((h₁.continuous.sub h₂.continuous).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) ρ) fun z hz => by
        have hn : z ∉ Metric.ball (0 : ℂ) ρ := fun h => hz (Metric.ball_subset_closedBall h)
        simp [h₁.eq_zero_of_notMem hn, h₂.eq_zero_of_notMem hn])
  calc ∫ z : ℂ, ‖m₁ z - m₂ z‖ ^ 2
      ≤ ∫ z : ℂ, (1 / (2 * m_min)) ^ 2 *
          ‖refractiveContrast (opticalSqIndex m₁) z -
            refractiveContrast (opticalSqIndex m₂) z‖ ^ 2 := by
        refine integral_mono hm_int (hη_int.const_mul _) fun z => ?_
        have hpw := norm_opticalIndex_sub_le hm_min (hre₁ z) (hre₂ z)
        calc ‖m₁ z - m₂ z‖ ^ 2
            ≤ ((1 / (2 * m_min)) *
                ‖refractiveContrast (opticalSqIndex m₁) z -
                  refractiveContrast (opticalSqIndex m₂) z‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hpw 2
          _ = (1 / (2 * m_min)) ^ 2 *
                ‖refractiveContrast (opticalSqIndex m₁) z -
                  refractiveContrast (opticalSqIndex m₂) z‖ ^ 2 := mul_pow ..
    _ = (1 / (2 * m_min)) ^ 2 *
          ∫ z : ℂ, ‖refractiveContrast (opticalSqIndex m₁) z -
            refractiveContrast (opticalSqIndex m₂) z‖ ^ 2 := integral_const_mul _ _
    _ ≤ (1 / (2 * m_min)) ^ 2 *
          (elemStabilityConst2D k ρ L M * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ))) :=
        mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
    _ = (1 / (2 * m_min)) ^ 2 * elemStabilityConst2D k ρ L M *
          (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by ring

/-- **Global 2D Acoustic Sound-Speed `c(z)` Elementary Log-Stability** (`n = (c₀ / c)²`). -/
theorem acoustic_full_aperture_elem_log_stability_2D {k ρ δ c₀ c_min c_max : ℝ}
    (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0) (hc₀ : 0 < c₀) (hc_min : 0 < c_min)
    {c₁ c₂ : ℂ → ℝ}
    (hc₁ : ∀ z, c_min ≤ c₁ z ∧ c₁ z ≤ c_max) (hc₂ : ∀ z, c_min ≤ c₂ z ∧ c₂ z ≤ c_max)
    (h₁ : IsLipc ρ (refractiveContrast (acousticSlownessSq c₀ c₁)))
    (h₂ : IsLipc ρ (refractiveContrast (acousticSlownessSq c₀ c₂)))
    (hL₁ : LipschitzWith L (refractiveContrast (acousticSlownessSq c₀ c₁)))
    (hL₂ : LipschitzWith L (refractiveContrast (acousticSlownessSq c₀ c₂)))
    (hM₁ : ∀ z, ‖refractiveContrast (acousticSlownessSq c₀ c₁) z‖ ≤ M)
    (hM₂ : ∀ z, ‖refractiveContrast (acousticSlownessSq c₀ c₂) z‖ ≤ M)
    (hc_int : Integrable (fun z : ℂ => (c₁ z - c₂ z) ^ 2) volume)
    (hδ : 0 < δ) (hδ₀ : δ ≤ elemNoiseLevel2D k ρ M)
    (hdata : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      ‖ffData2D hk ρ (refractiveContrast (acousticSlownessSq c₀ c₁)) θ θ' -
        ffData2D hk ρ (refractiveContrast (acousticSlownessSq c₀ c₂)) θ θ'‖ ≤ δ) :
    ∫ z : ℂ, (c₁ z - c₂ z) ^ 2 ≤
      (c_max ^ 4 / (2 * c₀ ^ 2 * c_min)) ^ 2 * elemStabilityConst2D k ρ L M *
        (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have hmain := integral_norm_sq_sub_le_log_rate_elementary hk hρ L M h₁ h₂ hL₁ hL₂ hM₁ hM₂
    (fun z => acousticSlownessSq_passive c₀ c₁ z)
    (fun z => acousticSlownessSq_passive c₀ c₂ z) hδ hδ₀ hdata
  have hη_int : Integrable (fun z : ℂ =>
      ‖refractiveContrast (acousticSlownessSq c₀ c₁) z -
        refractiveContrast (acousticSlownessSq c₀ c₂) z‖ ^ 2) volume :=
    ((h₁.continuous.sub h₂.continuous).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) ρ) fun z hz => by
        have hn : z ∉ Metric.ball (0 : ℂ) ρ := fun h => hz (Metric.ball_subset_closedBall h)
        simp [h₁.eq_zero_of_notMem hn, h₂.eq_zero_of_notMem hn])
  let K : ℝ := c_max ^ 4 / (2 * c₀ ^ 2 * c_min)
  calc ∫ z : ℂ, (c₁ z - c₂ z) ^ 2
      ≤ ∫ z : ℂ, K ^ 2 *
          ‖refractiveContrast (acousticSlownessSq c₀ c₁) z -
            refractiveContrast (acousticSlownessSq c₀ c₂) z‖ ^ 2 := by
        refine integral_mono hc_int (hη_int.const_mul _) fun z => ?_
        have hpw := abs_soundSpeed_sub_le hc₀ hc_min (hc₁ z).1 (hc₁ z).2 (hc₂ z).1 (hc₂ z).2
        rw [← sq_abs (c₁ z - c₂ z)]
        calc |c₁ z - c₂ z| ^ 2
            ≤ (K * ‖refractiveContrast (acousticSlownessSq c₀ c₁) z -
                refractiveContrast (acousticSlownessSq c₀ c₂) z‖) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hpw 2
          _ = K ^ 2 * ‖refractiveContrast (acousticSlownessSq c₀ c₁) z -
                refractiveContrast (acousticSlownessSq c₀ c₂) z‖ ^ 2 := mul_pow ..
    _ = K ^ 2 * ∫ z : ℂ, ‖refractiveContrast (acousticSlownessSq c₀ c₁) z -
          refractiveContrast (acousticSlownessSq c₀ c₂) z‖ ^ 2 := integral_const_mul _ _
    _ ≤ K ^ 2 * (elemStabilityConst2D k ρ L M * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ))) :=
        mul_le_mul_of_nonneg_left hmain (sq_nonneg _)
    _ = K ^ 2 * elemStabilityConst2D k ρ L M * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by ring

/-- **Global 2D Open-Arc Elementary Log-Stability** directly on refractive indices `n₁, n₂`. -/
theorem refractive_arcs_elem_log_stability_2D {k ρ ε ε' δ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (L M : ℝ≥0) {n₁ n₂ : ℂ → ℂ}
    (h₁ : IsLipc ρ (refractiveContrast n₁)) (h₂ : IsLipc ρ (refractiveContrast n₂))
    (hL₁ : LipschitzWith L (refractiveContrast n₁))
    (hL₂ : LipschitzWith L (refractiveContrast n₂))
    (hM₁ : ∀ z, ‖refractiveContrast n₁ z‖ ≤ M) (hM₂ : ∀ z, ‖refractiveContrast n₂ z‖ ≤ M)
    (hp₁ : ∀ z, 0 ≤ (n₁ z).im) (hp₂ : ∀ z, 0 ≤ (n₂ z).im)
    {p p' : R2} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) (hε : 0 < ε) (hε' : 0 < ε')
    (hδ : 0 < δ) (hδ₀ : δ ≤ elemArcNoiseLevel2D k ρ M ε ε')
    (hdata : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖ffData2D hk ρ (refractiveContrast n₁) θ θ' -
        ffData2D hk ρ (refractiveContrast n₂) θ θ'‖ ≤ δ) :
    ∫ z : ℂ, ‖n₁ z - n₂ z‖ ^ 2 ≤
      elemArcStabilityConst2D k ρ L M ε ε' * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have h := integral_norm_sq_sub_le_log_of_arcs_elementary hk hρ L M h₁ h₂ hL₁ hL₂ hM₁ hM₂
    (fun z => (refractiveContrast_passive_iff n₁ z).mpr (hp₁ z))
    (fun z => (refractiveContrast_passive_iff n₂ z).mpr (hp₂ z)) hp hp' hε hε' hδ hδ₀ hdata
  simpa only [refractiveContrast_sub] using h

/-- Elementary closed-form 2D refractive-index reconstruction (full aperture): `1 + elemRecon2D`. -/
def elemRefractiveRecon2D {k : ℝ} (hk : 0 < k) (ρ ρ₀ : ℝ) (L M : ℝ≥0) (δ : ℝ)
    (A : R2 → R2 → ℂ) (z : ℂ) : ℂ :=
  1 + elemRecon2D hk ρ ρ₀ L M δ A z

/-- Elementary closed-form 2D refractive-index reconstruction (two open arcs). -/
def elemRefractiveRecon2DArcs {k : ℝ} (hk : 0 < k) (ρ ρ₀ : ℝ) (L M : ℝ≥0)
    (p p' : R2) (ε ε' δ : ℝ) (A : R2 → R2 → ℂ) (z : ℂ) : ℂ :=
  1 + elemRecon2DArcs hk ρ ρ₀ L M p p' ε ε' δ A z

/-- **100% closed-form 2D refractive-index reconstruction error (full aperture).** -/
theorem integral_norm_sq_elemRefractiveRecon2D_sub_le {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {n : ℂ → ℂ} (hη : IsLipc ρ₀ (refractiveContrast n))
    (hL : LipschitzWith L (refractiveContrast n))
    (hM : ∀ z, ‖refractiveContrast n z‖ ≤ M) (hp : ∀ z, 0 ≤ (n z).im)
    {δ : ℝ} (hδ : 0 < δ) (hlevel : 3 * δ ≤ elemNoiseLevel2D k ρ (2 * M)) {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      ‖A θ θ' - ffData2D hk ρ (refractiveContrast n) θ θ'‖ ≤ δ) :
    ∫ z : ℂ, ‖elemRefractiveRecon2D hk ρ ρ₀ L M δ A z - n z‖ ^ 2 ≤
      elemStabilityConst2D k ρ (2 * L) (2 * M) * (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have h := integral_norm_sq_elemRecon2D_sub_le hk hρ hρ₀ L M hη hL hM
    (fun z => (refractiveContrast_passive_iff n z).mpr (hp z)) hδ hlevel hA
  have heq : ∀ z : ℂ, elemRefractiveRecon2D hk ρ ρ₀ L M δ A z - n z =
      elemRecon2D hk ρ ρ₀ L M δ A z - refractiveContrast n z := fun z => by
    unfold elemRefractiveRecon2D refractiveContrast; ring
  simpa only [heq] using h

/-- **100% closed-form 2D refractive-index reconstruction error (two open arcs).** -/
theorem integral_norm_sq_elemRefractiveRecon2DArcs_sub_le {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {n : ℂ → ℂ} (hη : IsLipc ρ₀ (refractiveContrast n))
    (hL : LipschitzWith L (refractiveContrast n))
    (hM : ∀ z, ‖refractiveContrast n z‖ ≤ M) (hp : ∀ z, 0 ≤ (n z).im)
    {p p' : R2} (hpn : ‖p‖ = 1) (hpn' : ‖p'‖ = 1) {ε ε' δ : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hδ : 0 < δ) (hlevel : 3 * δ ≤ elemArcNoiseLevel2D k ρ (2 * M) ε ε') {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖A θ θ' - ffData2D hk ρ (refractiveContrast n) θ θ'‖ ≤ δ) :
    ∫ z : ℂ, ‖elemRefractiveRecon2DArcs hk ρ ρ₀ L M p p' ε ε' δ A z - n z‖ ^ 2 ≤
      elemArcStabilityConst2D k ρ (2 * L) (2 * M) ε ε' *
        (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have h := integral_norm_sq_elemRecon2DArcs_sub_le hk hρ hρ₀ L M hη hL hM
    (fun z => (refractiveContrast_passive_iff n z).mpr (hp z)) hpn hpn' hε hε' hδ hlevel hA
  have heq : ∀ z : ℂ, elemRefractiveRecon2DArcs hk ρ ρ₀ L M p p' ε ε' δ A z - n z =
      elemRecon2DArcs hk ρ ρ₀ L M p p' ε ε' δ A z - refractiveContrast n z := fun z => by
    unfold elemRefractiveRecon2DArcs refractiveContrast; ring
  simpa only [heq] using h

/-- **100% elementary two-sided Mandache logarithmic optimality on 2D refractive indices.** -/
theorem refractive_logType_sharp2D_elementary {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (L M : ℝ≥0) (hL : 0 < L) (hM : 0 < M) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ₁ : δ ≤ elemMandacheNoise2D k ρ M) (hδ₂ : δ ≤ elemNoiseLevel2D k ρ M) :
    (∀ n₁ n₂ : ℂ → ℂ,
      InClass ρ L M (refractiveContrast n₁) → InClass ρ L M (refractiveContrast n₂) →
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖ffData2D hk ρ (refractiveContrast n₁) θ θ' -
          ffData2D hk ρ (refractiveContrast n₂) θ θ'‖ ≤ δ) →
      ∫ z : ℂ, ‖n₁ z - n₂ z‖ ^ 2 ≤
        elemStabilityConst2D k ρ L M * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ))) ∧
    ∃ n₁ n₂ : ℂ → ℂ,
      InClass ρ L M (refractiveContrast n₁) ∧ InClass ρ L M (refractiveContrast n₂) ∧
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖ffData2D hk ρ (refractiveContrast n₁) θ θ' -
          ffData2D hk ρ (refractiveContrast n₂) θ θ'‖ ≤ δ) ∧
      (elemMandacheConst2D k ρ L M *
          (Real.log (elemMandacheC4_2D k ρ M / δ)) ^ (-(5 / 2 : ℝ))) ^ 2 ≤
        ∫ z : ℂ, ‖n₁ z - n₂ z‖ ^ 2 := by
  obtain ⟨hup, η₁, η₂, h₁, h₂, hdata, hlow⟩ :=
    logType_sharp2D_full_elementary hk hρ L M hL hM hδ0 hδ₁ hδ₂
  refine ⟨fun n₁ n₂ hn₁ hn₂ hd => by
      simpa only [refractiveContrast_sub] using hup _ _ hn₁ hn₂ hd,
    refractiveIndexOfContrast η₁, refractiveIndexOfContrast η₂, ?_, ?_, ?_, ?_⟩
  · simpa only [funext (refractiveContrast_ofContrast η₁)] using h₁
  · simpa only [funext (refractiveContrast_ofContrast η₂)] using h₂
  · simpa only [funext (refractiveContrast_ofContrast η₁),
      funext (refractiveContrast_ofContrast η₂)] using hdata
  · have heq : ∀ z : ℂ,
        refractiveIndexOfContrast η₁ z - refractiveIndexOfContrast η₂ z = η₁ z - η₂ z := fun z => by
      unfold refractiveIndexOfContrast; ring
    simpa only [heq] using hlow

end Global2D

/-! ### Section 5: Unified 6-clause refractive-index tomography capstone -/

section Capstone

/-- **Unified 6-Clause Physical Acoustic & Optical Refractive-Index Tomography Capstone:**
1. Exact wavelength-scale Ewald ball radius and optical/acoustic pointwise reductions.
2. Exact wavelength-scale Ewald constant and explicit quadratic Born-vs-nonlinear error budget.
3. Zero-existential wavelength-scale voxel and hat (Q1) Born stability in 3D.
4. Global 3D refractive-index uniqueness, full-aperture & open-cap elementary log-stability.
5. Global 2D refractive-index elementary log-stability & closed-form reconstruction.
6. Two-sided elementary 2D Mandache logarithmic optimality on refractive indices. -/
theorem refractive_index_tomography_closed_form_capstone :
    ((∀ {k : ℝ}, 0 < k → |k| / Real.pi = 2 / wavelength k) ∧
      type_of% @norm_opticalIndex_sub_le ∧
      type_of% @abs_soundSpeed_sub_le) ∧
    ((∀ {k : ℝ}, 0 < k → ewaldConst k = 4 * Real.sqrt (2 * wavelength k / (3 * Real.pi))) ∧
      type_of% @norm_physicalFarField_sub_bornFarField_wavelength_le) ∧
    (type_of% @refractive_voxel_wavelength_stability_3D ∧
      type_of% @refractive_hat_wavelength_stability_3D) ∧
    (type_of% @refractive_uniqueness_3D ∧
      type_of% @refractive_full_aperture_elem_log_stability_3D ∧
      type_of% @refractive_caps_elem_log_stability_3D) ∧
    (type_of% @refractive_full_aperture_elem_log_stability_2D ∧
      type_of% @integral_norm_sq_elemRefractiveRecon2D_sub_le ∧
      type_of% @integral_norm_sq_elemRefractiveRecon2DArcs_sub_le) ∧
    type_of% @refractive_logType_sharp2D_elementary :=
  ⟨⟨fun hk => ewaldBall_radius_eq_two_div_wavelength hk,
    @norm_opticalIndex_sub_le,
    @abs_soundSpeed_sub_le⟩,
   ⟨fun hk => ewaldConst_eq_wavelength hk,
    @norm_physicalFarField_sub_bornFarField_wavelength_le⟩,
   ⟨@refractive_voxel_wavelength_stability_3D,
    @refractive_hat_wavelength_stability_3D⟩,
   ⟨@refractive_uniqueness_3D,
    @refractive_full_aperture_elem_log_stability_3D,
    @refractive_caps_elem_log_stability_3D⟩,
   ⟨@refractive_full_aperture_elem_log_stability_2D,
    @integral_norm_sq_elemRefractiveRecon2D_sub_le,
    @integral_norm_sq_elemRefractiveRecon2DArcs_sub_le⟩,
   @refractive_logType_sharp2D_elementary⟩

end Capstone

end MathlibExt.Analysis.Scattering.RefractiveIndexTomography
