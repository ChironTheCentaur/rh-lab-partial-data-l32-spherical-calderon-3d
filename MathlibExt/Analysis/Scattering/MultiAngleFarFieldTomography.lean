/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import MathlibExt.Analysis.Scattering.SuperEwaldWitnesses

/-!
# Multi-Angle Far-Field 3D Helmholtz Diffraction Tomography & Outgoing Sommerfeld Radiation

Bridge 4, Rung 6 toward the closed-form solution to the nonlinear inverse scattering problem of
diffraction tomography. Builds directly on Rung 4 (`HelmholtzVolumeScattering`) and Rung 5A
(`SuperEwaldWitnesses`) to establish:

1. **Exact `O(r⁻²)` Outgoing 3D Far-Field Expansion & Literal Outgoing Sommerfeld Radiation
   Condition (`norm_helmholtzVolumeRaw_sub_farField_le`, `tendsto_farFieldAmplitude3D`,
   `hasDerivAt_helmholtzVolumeRaw_radial`, `norm_radialDeriv_sub_ik_le`,
   `tendsto_sommerfeld_radiation_3D`):**
   - For any bounded measurable 3D scatterer `X ⊆ closedBall 0 R` (`R > 0`), any `L²`-supported
     contrast `η ∈ SupportedL2 X hX`, any bounded internal wavefield `u ∈ L^∞(X)`, any wavenumber
     `k : ℝ`, and any unit observation direction `ω ∈ S²` (`‖ω‖ = 1`), the outgoing 3D volume
     potential `uˢ(x) = helmholtzVolumeRaw k η u x = k² ∫_X G_k(x - y) η(y) u(y) dy` satisfies
     the quantitative `O(r⁻²)` asymptotic bound for all `r ≥ 2 R`:
     `‖uˢ(rω) - (e^{ikr} / r) A_∞(ω; k, η, u)‖ ≤
        k² (2 R + |k| R²) √(vol X) / (4π r²) * ‖η‖₂ * ‖u‖_∞`,
     where `A_∞(ω; k, η, u) = (k² / (4π)) ∫_X exp(-i k ⟨y, ω⟩) η(y) u(y) dy` agrees identically
     with `(k² / (4π)) 𝓕 (scatteredSourceFun k θ η u) ((k / (2π)) • (ω - θ))`.
   - Differentiating under the integral sign for `r > 2 R` proves the quantitative `O(r⁻²)`
     radial radiation bound
     `‖∂_r uˢ(rω) - i k uˢ(rω)‖ ≤ k² (|k| R + 1) √(vol X) / (π r²) * ‖η‖₂ * ‖u‖_∞`
     and the **literal outgoing Sommerfeld radiation condition**
     `lim_{r → ∞} r (∂_r uˢ(rω) - i k uˢ(rω)) = 0`.
2. **Pairwise-Disjoint Spectral Partition & Multi-Angle Spectral Fusion Operator
   (`jointMask`, `disjointObservedBand`, `spectralFusionCLM`, `norm_spectralFusionCLM_le`,
   `spectralFusionCLM_apply_masked`):**
   - Given any finite family of measurable per-view unobserved frequency masks `Y : ι → Set ℝᵈ`,
     partitions the jointly observed frequency domain `(⋂ j, Y j)ᶜ = ⋃ j, (Y j)ᶜ` into pairwise
     disjoint measurable bands `A_j ⊆ (Y j)ᶜ` and defines the bounded linear spectral fusion
     operator `spectralFusionCLM Y hY : (ι → L²(ℝᵈ)) →L[ℂ] L²(ℝᵈ)`.
   - By Parseval orthogonality of disjoint frequency bands in `L²(ℝᵈ)`, proves
     `‖spectralFusionCLM Y hY‖ ≤ √(Fintype.card ι)` and exact joint-coverage stitching
     `spectralFusionCLM Y hY (fun j => P_{(Y j)ᶜ} f) = P_{(⋂ j, Y j)ᶜ} f`.
3. **Multi-Angle / Multi-Frequency 3D Outgoing Helmholtz Lippmann–Schwinger System & Closed-Form
   Recovery (`multiAngleHelmholtz3DSystem`, `multiAnglePapoulisGerchbergCLM`,
   `multiAngle_helmholtz3D_closedForm_of_jointContraction`,
   `multiAngle_helmholtz3D_closedForm_superResolution`):**
   - Couples `J = Fintype.card ι` illuminations `(k j, θ j)` simultaneously into a single Banach
     Lippmann–Schwinger system on `(SupportedL2 X hX, ι → L^∞(X), ι → L²(ℝ³))`.
   - Whenever the **joint** unobserved mask `⋂ j, Y j` satisfies `‖P_X P_{⋂ j, Y j}‖ ≤ α < 1`
     (in particular, under Pillar #6B Cohen FUP whenever `⋂ j, Y j` is `ν`-line-porous, even if
     individual views `Y j` are unbounded!), proves simultaneous 3D Lippmann–Schwinger PDE
     satisfaction, exact `O(r⁻²)` far-field limits, literal outgoing Sommerfeld radiation for
     EVERY view `j : ι` and EVERY direction `ω ∈ S²`, AND exact `O(n²)` closed-form nonlinear
     recovery of `η` via the fused Inverse Born Series.
4. **Constructive Non-Vacuous Multi-Angle Advantage Witness
   (`twoViewBlindMask`, `exists_nonvacuous_twoView_blindCone_recovery`):**
   - Constructs two explicit 3D frequency masks `Y₀ = {ζ | 0 ≤ ζ 0} ∪ superEwaldMask3D k` and
     `Y₁ = {ζ | ζ 0 < 0} ∪ superEwaldMask3D k` (each unbounded, so single-view FUP cannot apply
     to either view alone), proves `Y₀ ∩ Y₁ = superEwaldMask3D k` is strictly outside the Ewald
     diffraction sphere, and constructs a strictly nonzero 3D contrast `η₀ ≠ 0` recovered
     identically in closed form from the two-view nonlinear scattering data with simultaneous
     PDE satisfaction, exact far-field limits, and Sommerfeld radiation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses

/-! ### Section 1: Outgoing 3D far-field asymptotic expansion & Sommerfeld radiation condition -/

section FarFieldAndSommerfeld

/-- **Physical 3D Far-Field Scattering Pattern (Amplitude):**
`farFieldAmplitude3D k η u ω = (k² / (4π)) ∫_{y ∈ X} exp(-i k ⟨y, ω⟩) η(y) u(y) dy`. -/
def farFieldAmplitude3D (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (ω : R3) : ℂ :=
  ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
    ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η : L2R 3) y * u y)

/-- **Exact Fourier Diffraction Identification of the 3D Far-Field Scattering Pattern:**
For every incident wave direction `θ` and observation direction `ω`, `farFieldAmplitude3D k η u ω`
equals `(k² / (4π))` times the Fourier transform of the demodulated scattered source at
`(k / (2π)) • (ω - θ)`. -/
theorem farFieldAmplitude3D_eq_fourier (k : ℝ) (θ ω : R3) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    farFieldAmplitude3D k η u ω =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        𝓕 (scatteredSourceFun k θ η u) ((k / (2 * Real.pi)) • (ω - θ)) := by
  rw [farFieldAmplitude3D, helmholtzNonlinearFarField_eq_fourier]

/-- Exact squared-norm identity `‖r • ω - y‖² = r² - 2 r ⟨y, ω⟩ + ‖y‖²` for unit `ω`. -/
theorem norm_smul_sub_sq {ω y : R3} (hω : ‖ω‖ = 1) (r : ℝ) :
    ‖r • ω - y‖ ^ 2 = r ^ 2 - 2 * r * ⟪y, ω⟫ + ‖y‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hω, mul_one, sq_abs,
    real_inner_smul_left, real_inner_comm]
  ring

theorem norm_smul_sub_ge_sub {ω y : R3} {R r : ℝ} (hω : ‖ω‖ = 1) (hy : ‖y‖ ≤ R) (hr : 0 ≤ r) :
    r - R ≤ ‖r • ω - y‖ := by
  have h1 : ‖r • ω‖ - ‖y‖ ≤ ‖r • ω - y‖ := norm_sub_norm_le (r • ω) y
  have h2 : ‖r • ω‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hω, mul_one]
  linarith

theorem norm_smul_sub_ge_half {ω y : R3} {R r : ℝ} (hω : ‖ω‖ = 1) (hy : ‖y‖ ≤ R)
    (hR : 0 < R) (hr : 2 * R ≤ r) :
    r / 2 ≤ ‖r • ω - y‖ := by
  have h1 := norm_smul_sub_ge_sub hω hy (by linarith)
  linarith

theorem inner_le_R_of_unit {ω y : R3} {R : ℝ} (hω : ‖ω‖ = 1) (hy : ‖y‖ ≤ R) :
    |⟪y, ω⟫| ≤ R := by
  calc |⟪y, ω⟫| ≤ ‖y‖ * ‖ω‖ := abs_real_inner_le_norm y ω
    _ = ‖y‖ := by rw [hω, mul_one]
    _ ≤ R := hy

/-- Sharp geometric phase-error estimate `0 ≤ ‖r • ω - y‖ - (r - ⟨y, ω⟩) ≤ R² / r`
for `‖ω‖ = 1`, `‖y‖ ≤ R`, and `r ≥ 2 R`. -/
theorem norm_smul_sub_sub_linear_bounds {ω y : R3} {R r : ℝ} (hω : ‖ω‖ = 1) (hy : ‖y‖ ≤ R)
    (hR : 0 < R) (hr : 2 * R ≤ r) :
    0 ≤ ‖r • ω - y‖ - (r - ⟪y, ω⟫) ∧ ‖r • ω - y‖ - (r - ⟪y, ω⟫) ≤ R ^ 2 / r := by
  have hr_pos : 0 < r := by linarith
  have habs : |⟪y, ω⟫| ≤ R := inner_le_R_of_unit hω hy
  have hlin_ge : r - R ≤ r - ⟪y, ω⟫ := by linarith [(abs_le.mp habs).2]
  have hnorm_ge : r - R ≤ ‖r • ω - y‖ := norm_smul_sub_ge_sub hω hy hr_pos.le
  have hsum_ge : r ≤ ‖r • ω - y‖ + (r - ⟪y, ω⟫) := by linarith
  have hsum_pos : 0 < ‖r • ω - y‖ + (r - ⟪y, ω⟫) := lt_of_lt_of_le hr_pos hsum_ge
  have hdiff_sq : (‖r • ω - y‖ - (r - ⟪y, ω⟫)) * (‖r • ω - y‖ + (r - ⟪y, ω⟫)) =
      ‖y‖ ^ 2 - ⟪y, ω⟫ ^ 2 := by
    have hsq := norm_smul_sub_sq (y := y) hω r
    nlinarith
  have hcs : ⟪y, ω⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
    have h1 : |⟪y, ω⟫| ≤ ‖y‖ := by simpa [hω] using abs_real_inner_le_norm y ω
    nlinarith [sq_abs (⟪y, ω⟫), norm_nonneg y, abs_nonneg (⟪y, ω⟫)]
  have hnonneg_num : 0 ≤ ‖y‖ ^ 2 - ⟪y, ω⟫ ^ 2 := sub_nonneg.mpr hcs
  have hle_num : ‖y‖ ^ 2 - ⟪y, ω⟫ ^ 2 ≤ R ^ 2 := by
    have h1 : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
    nlinarith [sq_nonneg (⟪y, ω⟫)]
  have hge0 : 0 ≤ ‖r • ω - y‖ - (r - ⟪y, ω⟫) := by nlinarith
  have hle : ‖r • ω - y‖ - (r - ⟪y, ω⟫) ≤ R ^ 2 / r := by
    rw [le_div_iff₀ hr_pos]
    have h1 : (‖r • ω - y‖ - (r - ⟪y, ω⟫)) * r ≤
        (‖r • ω - y‖ - (r - ⟪y, ω⟫)) * (‖r • ω - y‖ + (r - ⟪y, ω⟫)) :=
      mul_le_mul_of_nonneg_left hsum_ge hge0
    linarith
  exact ⟨hge0, hle⟩

/-- Sharp amplitude-error estimate `|‖r • ω - y‖⁻¹ - r⁻¹| ≤ 2 R / r²` for `r ≥ 2 R`. -/
theorem abs_inv_norm_smul_sub_inv_le {ω y : R3} {R r : ℝ} (hω : ‖ω‖ = 1) (hy : ‖y‖ ≤ R)
    (hR : 0 < R) (hr : 2 * R ≤ r) :
    |‖r • ω - y‖⁻¹ - r⁻¹| ≤ 2 * R / r ^ 2 := by
  have hr_pos : 0 < r := by linarith
  have hhalf : r / 2 ≤ ‖r • ω - y‖ := norm_smul_sub_ge_half hω hy hR hr
  have hnorm_pos : 0 < ‖r • ω - y‖ := lt_of_lt_of_le (by linarith) hhalf
  have hdiff : |r - ‖r • ω - y‖| ≤ R := by
    have h1 : ‖r • ω‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr_pos.le, hω, mul_one]
    have h2 : |‖r • ω‖ - ‖r • ω - y‖| ≤ ‖(r • ω) - (r • ω - y)‖ := abs_norm_sub_norm_le _ _
    have h3 : (r • ω) - (r • ω - y) = y := by abel
    rw [h1, h3] at h2
    exact h2.trans hy
  have heq : ‖r • ω - y‖⁻¹ - r⁻¹ = (r - ‖r • ω - y‖) / (‖r • ω - y‖ * r) := by
    field_simp [hnorm_pos.ne', hr_pos.ne']
  rw [heq, abs_div, abs_of_pos (mul_pos hnorm_pos hr_pos)]
  have hden : r ^ 2 / 2 ≤ ‖r • ω - y‖ * r := by nlinarith
  calc |r - ‖r • ω - y‖| / (‖r • ω - y‖ * r)
      ≤ R / (r ^ 2 / 2) := div_le_div₀ hR.le hdiff (by positivity) hden
    _ = 2 * R / r ^ 2 := by ring

/-- Lipschitz bound `‖exp(i a) - exp(i b)‖ ≤ |a - b|` for real phases `a, b : ℝ`. -/
theorem norm_exp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  let f : ℝ → ℂ := fun t => Complex.exp (Complex.I * (t : ℂ))
  have hderiv : ∀ t : ℝ,
      HasDerivAt f (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
      simpa using h1.const_mul Complex.I
    simpa [f, mul_comm] using h2.cexp
  have hbound : ∀ t ∈ (Set.univ : Set ℝ),
      ‖Complex.I * Complex.exp (Complex.I * (t : ℂ))‖ ≤ 1 := by
    intro t _
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
    (fun t _ => (hderiv t).hasDerivWithinAt) hbound convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [f, Real.norm_eq_abs, one_mul] using hlip

/-- **Quantitative `O(r⁻²)` 3D Outgoing Helmholtz Green's Kernel Asymptotic Bound:**
For `‖ω‖ = 1`, `‖y‖ ≤ R` (`R > 0`), and `r ≥ 2 R`,
`‖G_k(rω - y) - (e^{ikr} / (4πr)) e^{-ik⟨y, ω⟩}‖ ≤ (2R + |k| R²) / (4π r²)`. -/
theorem norm_helmholtzGreen3D_sub_asymptotic_le (k : ℝ) {ω y : R3} {R r : ℝ}
    (hω : ‖ω‖ = 1) (hy : ‖y‖ ≤ R) (hR : 0 < R) (hr : 2 * R ≤ r) :
    ‖helmholtzGreen3D k (r • ω - y) -
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ ≤
      (2 * R + |k| * R ^ 2) / (4 * Real.pi * r ^ 2) := by
  have hr_pos : 0 < r := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hhalf : r / 2 ≤ ‖r • ω - y‖ := norm_smul_sub_ge_half hω hy hR hr
  have hnorm_pos : 0 < ‖r • ω - y‖ := lt_of_lt_of_le (by linarith) hhalf
  set d := ‖r • ω - y‖
  set p := r - ⟪y, ω⟫
  have hexp_comb :
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) =
      Complex.exp (Complex.I * ((k * p : ℝ) : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) := by
    rw [div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2
    dsimp only [p]
    push_cast
    ring
  rw [hexp_comb, helmholtzGreen3D]
  have hG_arg : Complex.I * (k : ℂ) * (d : ℂ) = Complex.I * ((k * d : ℝ) : ℂ) := by
    push_cast; ring
  rw [hG_arg]
  have hsplit :
      Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) / ((4 * Real.pi * d : ℝ) : ℂ) -
        Complex.exp (Complex.I * ((k * p : ℝ) : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) =
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ *
        (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) * (((d⁻¹ - r⁻¹ : ℝ) : ℂ)) +
          ((r⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((k * p : ℝ) : ℂ)))) := by
    have h4pi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    push_cast
    field_simp [h4pi, hd_ne, hr_ne]
    ring
  rw [hsplit, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  have hterm1 :
      ‖Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) * (((d⁻¹ - r⁻¹ : ℝ) : ℂ))‖ ≤
        2 * R / r ^ 2 := by
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_inv_norm_smul_sub_inv_le hω hy hR hr
  have hterm2 :
      ‖((r⁻¹ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((k * p : ℝ) : ℂ)))‖ ≤
        |k| * R ^ 2 / r ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    have hphase := norm_exp_I_mul_sub_le (k * d) (k * p)
    have hkp : |k * d - k * p| ≤ |k| * (R ^ 2 / r) := by
      rw [← mul_sub, abs_mul]
      obtain ⟨h0, hle⟩ := norm_smul_sub_sub_linear_bounds hω hy hR hr
      rw [abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg k)
    calc r⁻¹ * ‖Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((k * p : ℝ) : ℂ))‖
        ≤ r⁻¹ * (|k| * (R ^ 2 / r)) :=
          mul_le_mul_of_nonneg_left (hphase.trans hkp) (inv_nonneg.mpr hr_pos.le)
      _ = |k| * R ^ 2 / r ^ 2 := by ring
  have htri := norm_add_le
    (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) * (((d⁻¹ - r⁻¹ : ℝ) : ℂ)))
    (((r⁻¹ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((k * p : ℝ) : ℂ))))
  calc (4 * Real.pi)⁻¹ *
        ‖Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) * (((d⁻¹ - r⁻¹ : ℝ) : ℂ)) +
          ((r⁻¹ : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((k * d : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((k * p : ℝ) : ℂ)))‖
      ≤ (4 * Real.pi)⁻¹ * (2 * R / r ^ 2 + |k| * R ^ 2 / r ^ 2) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add hterm1 hterm2)) (by positivity)
    _ = (2 * R + |k| * R ^ 2) / (4 * Real.pi * r ^ 2) := by ring

/-- `L¹(X)` integrability and Cauchy–Schwarz bound for `η · u` on a finite-volume scatterer `X`. -/
theorem integrable_eta_mul_u_X {X : Set R3} {hX : MeasurableSet X}
    (hXfin : volume X ≠ ⊤) (η : SupportedL2 X hX) (u : LInfR3 X) :
    Integrable (fun y : R3 => (η : L2R 3) y * u y) ((volume : Measure R3).restrict X) ∧
    ∫ y in X, ‖(η : L2R 3) y * u y‖ ≤ Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hηu_mble : AEStronglyMeasurable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
  have hHolder : ∫⁻ y, ‖(η : L2R 3) y * u y‖ₑ ∂μX ≤
      ENNReal.ofReal (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) := by
    have hmul_eq : (fun y : R3 => ‖(η : L2R 3) y * u y‖ₑ) =
        (fun _ : R3 => (1 : ℝ≥0∞)) * (fun y : R3 => ‖(η : L2R 3) y * u y‖ₑ) := by
      ext y; simp
    rw [hmul_eq]
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
      (aemeasurable_const (b := (1 : ℝ≥0∞))) hηu_mble.eNorm
    have hconst : (∫⁻ _y : R3, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt (volume X).toReal) := by
      simp only [ENNReal.one_rpow, lintegral_const, one_mul, μX, Measure.restrict_apply_univ]
      conv_lhs => rw [← ENNReal.ofReal_toReal hXfin]
      rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.sqrt_eq_rpow]
    have hηu_sq := lintegral_eNorm_sq_mul_le η u
    calc ∫⁻ y, ((fun _ : R3 => (1 : ℝ≥0∞)) * (fun y : R3 => ‖(η : L2R 3) y * u y‖ₑ)) y ∂μX
        ≤ (∫⁻ _y : R3, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
            (∫⁻ y : R3, ‖(η : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
      _ ≤ ENNReal.ofReal (Real.sqrt (volume X).toReal) *
            (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) := by
          rw [hconst]; gcongr
      _ = ENNReal.ofReal (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg η), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            mul_assoc]
  have hint : Integrable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    ⟨hηu_mble, lt_of_le_of_lt hHolder ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have hnorm_int : Integrable (fun y : R3 => ‖(η : L2R 3) y * u y‖) μX := hint.norm
  have hnn : 0 ≤ᵐ[μX] fun y : R3 => ‖(η : L2R 3) y * u y‖ :=
    Eventually.of_forall fun _ => norm_nonneg _
  have hofReal : ENNReal.ofReal (∫ y, ‖(η : L2R 3) y * u y‖ ∂μX) =
      ∫⁻ y, ‖(η : L2R 3) y * u y‖ₑ ∂μX := by
    rw [ofReal_integral_eq_lintegral_ofReal hnorm_int hnn]
    exact lintegral_congr fun y => ofReal_norm _
  have hle_ofReal : ENNReal.ofReal (∫ y, ‖(η : L2R 3) y * u y‖ ∂μX) ≤
      ENNReal.ofReal (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) := by
    rw [hofReal]; exact hHolder
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_ofReal

/-- Integrability of the outgoing 3D Green's kernel integrand at any exterior radius `r ≥ 2 R`. -/
theorem integrable_helmholtzGreen_mul_exterior (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R r : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1) (hr : 2 * R ≤ r) :
    Integrable (fun y : R3 => helmholtzGreen3D k (r • ω - y) * ((η : L2R 3) y * u y))
      ((volume : Measure R3).restrict X) := by
  have hr_pos : 0 < r := by linarith
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  obtain ⟨hηu_int, _⟩ := integrable_eta_mul_u_X hXfin η u
  refine (hηu_int.norm.const_mul (2 * Real.pi * r)⁻¹).mono'
    (((measurable_helmholtzGreen3D k).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hηu_int.1) ?_
  filter_upwards [ae_restrict_mem hX] with y hy
  have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
  have hhalf : r / 2 ≤ ‖r • ω - y‖ := norm_smul_sub_ge_half hω hyR hR hr
  have hG_le : ‖helmholtzGreen3D k (r • ω - y)‖ ≤ (2 * Real.pi * r)⁻¹ := by
    rw [norm_helmholtzGreen3D]
    have hden : 2 * Real.pi * r ≤ 4 * Real.pi * ‖r • ω - y‖ := by nlinarith [Real.pi_pos]
    exact inv_anti₀ (by positivity) hden
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hG_le (norm_nonneg _)

/-- **Quantitative `O(r⁻²)` Outgoing 3D Helmholtz Far-Field Asymptotic Expansion:**
For any bounded measurable 3D scatterer `X ⊆ closedBall 0 R` (`R > 0`), any `η ∈ SupportedL2 X hX`,
any `u ∈ L^∞(X)`, any unit direction `ω ∈ S²`, and every `r ≥ 2 R`:
`‖uˢ(rω) - (e^{ikr} / r) A_∞(ω; k, η, u)‖ ≤
  k² (2 R + |k| R²) √(vol X) / (4π r²) * ‖η‖₂ * ‖u‖_∞`. -/
theorem norm_helmholtzVolumeRaw_sub_farField_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R r : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1) (hr : 2 * R ≤ r) :
    ‖helmholtzVolumeRaw k η u (r • ω) -
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) *
          farFieldAmplitude3D k η u ω‖ ≤
      k ^ 2 * (2 * R + |k| * R ^ 2) * Real.sqrt (volume X).toReal / (4 * Real.pi * r ^ 2) *
        ‖η‖ * ‖u‖ := by
  have hr_pos : 0 < r := by linarith
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  obtain ⟨hηu_int, hηu_bound⟩ := integrable_eta_mul_u_X hXfin η u
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set c_r : ℂ := Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ)
  have hfar_eq :
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) * farFieldAmplitude3D k η u ω =
      ((k ^ 2 : ℝ) : ℂ) *
        ∫ y in X, (c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
          ((η : L2R 3) y * u y) := by
    have hcoeff : Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) *
        ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) = ((k ^ 2 : ℝ) : ℂ) * c_r := by
      dsimp only [c_r]
      have h4pi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast
      field_simp [h4pi, hr_ne]
    rw [farFieldAmplitude3D, ← mul_assoc, hcoeff, mul_assoc, ← integral_const_mul]
    congr 2
    ext y
    ring
  have hG_int : Integrable (fun y : R3 =>
      helmholtzGreen3D k (r • ω - y) * ((η : L2R 3) y * u y)) μX :=
    integrable_helmholtzGreen_mul_exterior k hR hXsub η u hω hr
  have hfar_mble : Continuous (fun y : R3 =>
      c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const))).neg))
  have hfar_int : Integrable (fun y : R3 =>
      (c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
        ((η : L2R 3) y * u y)) μX := by
    refine (hηu_int.norm.const_mul (4 * Real.pi * r)⁻¹).mono'
      (hfar_mble.aestronglyMeasurable.mul hηu_int.1) (Eventually.of_forall fun y => ?_)
    have hcr_norm : ‖c_r‖ = (4 * Real.pi * r)⁻¹ := by
      dsimp only [c_r]
      rw [norm_div, show Complex.I * (k : ℂ) * (r : ℂ) = ((k * r : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 4 * Real.pi * r), one_div]
    have hexp_norm : ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) = ((-(k * ⟪y, ω⟫) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hcr_norm, hexp_norm, mul_one]
  have hsub_eq :
      helmholtzVolumeRaw k η u (r • ω) -
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) * farFieldAmplitude3D k η u ω =
      ((k ^ 2 : ℝ) : ℂ) * ∫ y in X,
        (helmholtzGreen3D k (r • ω - y) -
          c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
          ((η : L2R 3) y * u y) := by
    rw [helmholtzVolumeRaw, hfar_eq, ← mul_sub, ← integral_sub hG_int hfar_int]
    congr 2
    ext y
    ring
  rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  set C_r : ℝ := (2 * R + |k| * R ^ 2) / (4 * Real.pi * r ^ 2)
  have hC_nn : 0 ≤ C_r := by positivity
  have hdiff_int : Integrable (fun y : R3 =>
      (helmholtzGreen3D k (r • ω - y) -
        c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
        ((η : L2R 3) y * u y)) μX := by
    have heq : (fun y : R3 =>
        (helmholtzGreen3D k (r • ω - y) -
          c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
          ((η : L2R 3) y * u y)) =
        (fun y : R3 => helmholtzGreen3D k (r • ω - y) * ((η : L2R 3) y * u y) -
          (c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
            ((η : L2R 3) y * u y)) := by
      ext y; ring
    rw [heq]
    exact hG_int.sub hfar_int
  have hpoint : (fun y : R3 => ‖(helmholtzGreen3D k (r • ω - y) -
        c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
        ((η : L2R 3) y * u y)‖) ≤ᵐ[μX]
      fun y : R3 => C_r * ‖(η : L2R 3) y * u y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_helmholtzGreen3D_sub_asymptotic_le k hω hyR hR hr) (norm_nonneg _)
  have hint_le : ‖∫ y in X,
      (helmholtzGreen3D k (r • ω - y) -
        c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
        ((η : L2R 3) y * u y)‖ ≤ C_r * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) := by
    calc ‖∫ y in X,
            (helmholtzGreen3D k (r • ω - y) -
              c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
              ((η : L2R 3) y * u y)‖
        ≤ ∫ y in X, ‖(helmholtzGreen3D k (r • ω - y) -
            c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
            ((η : L2R 3) y * u y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in X, C_r * ‖(η : L2R 3) y * u y‖ :=
            integral_mono_ae hdiff_int.norm (hηu_int.norm.const_mul C_r) hpoint
      _ = C_r * ∫ y in X, ‖(η : L2R 3) y * u y‖ := integral_const_mul C_r _
      _ ≤ C_r * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left hηu_bound hC_nn
  calc k ^ 2 * ‖∫ y in X,
          (helmholtzGreen3D k (r • ω - y) -
            c_r * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))) *
            ((η : L2R 3) y * u y)‖
      ≤ k ^ 2 * (C_r * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖)) :=
        mul_le_mul_of_nonneg_left hint_le (sq_nonneg k)
    _ = k ^ 2 * (2 * R + |k| * R ^ 2) * Real.sqrt (volume X).toReal / (4 * Real.pi * r ^ 2) *
          ‖η‖ * ‖u‖ := by
        dsimp only [C_r]; ring

/-- **Exact Outgoing 3D Far-Field Scattering Limit:**
`lim_{r → ∞} r · exp(-i k r) · uˢ(r ω) = farFieldAmplitude3D k η u ω` for every unit direction
`ω ∈ S²`. -/
theorem tendsto_farFieldAmplitude3D (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1) :
    Tendsto (fun r : ℝ =>
        (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
          helmholtzVolumeRaw k η u (r • ω))
      atTop (𝓝 (farFieldAmplitude3D k η u ω)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C : ℝ := k ^ 2 * (2 * R + |k| * R ^ 2) * Real.sqrt (volume X).toReal / (4 * Real.pi) *
    ‖η‖ * ‖u‖
  have hzero : Tendsto (fun r : ℝ => C / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
  filter_upwards [Filter.eventually_ge_atTop (2 * R)] with r hr
  have hr_pos : 0 < r := by linarith
  have hfactor :
      (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
          helmholtzVolumeRaw k η u (r • ω) - farFieldAmplitude3D k η u ω =
      (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
        (helmholtzVolumeRaw k η u (r • ω) -
          Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) *
            farFieldAmplitude3D k η u ω) := by
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hexp_inv : Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [mul_sub]
    congr 1
    calc farFieldAmplitude3D k η u ω
        = 1 * farFieldAmplitude3D k η u ω := (one_mul _).symm
      _ = ((r : ℂ) * (r : ℂ)⁻¹) *
            (Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
              Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))) *
            farFieldAmplitude3D k η u ω := by
          rw [mul_inv_cancel₀ hr_ne, hexp_inv, mul_one]
      _ = (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
            (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) *
              farFieldAmplitude3D k η u ω) := by
          rw [div_eq_mul_inv]; ring
  rw [hfactor, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
    show -(Complex.I * (k : ℂ) * (r : ℂ)) = ((-(k * r) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hbd := norm_helmholtzVolumeRaw_sub_farField_le k hR hXsub η u hω hr
  calc r * ‖helmholtzVolumeRaw k η u (r • ω) -
          Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) *
            farFieldAmplitude3D k η u ω‖
      ≤ r * (k ^ 2 * (2 * R + |k| * R ^ 2) * Real.sqrt (volume X).toReal /
          (4 * Real.pi * r ^ 2) * ‖η‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hbd hr_pos.le
    _ = C / r := by
        dsimp only [C]
        field_simp [hr_pos.ne']

/-- Exact closed-form radial derivative of the 3D outgoing Helmholtz Green's kernel
`r ↦ G_k(r • ω - y)`:
`∂_r G_k(rω - y) = G_k(rω - y) * (i k - ‖rω - y‖⁻¹) * ((r - ⟨y, ω⟩) / ‖rω - y‖)`. -/
def helmholtzGreen3DRadialDeriv (k : ℝ) (ω y : R3) (r : ℝ) : ℂ :=
  helmholtzGreen3D k (r • ω - y) *
    (Complex.I * (k : ℂ) - ((‖r • ω - y‖ : ℂ))⁻¹) *
    (((r - ⟪y, ω⟫) / ‖r • ω - y‖ : ℝ) : ℂ)

theorem measurable_helmholtzGreen3DRadialDeriv (k : ℝ) (ω : R3) (r : ℝ) :
    Measurable (fun y : R3 => helmholtzGreen3DRadialDeriv k ω y r) := by
  unfold helmholtzGreen3DRadialDeriv
  have hG : Measurable (fun y : R3 => helmholtzGreen3D k (r • ω - y)) :=
    (measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id)
  have hnormR : Measurable (fun y : R3 => ‖r • ω - y‖) :=
    continuous_norm.measurable.comp (measurable_const.sub measurable_id)
  have hnormC : Measurable (fun y : R3 => (‖r • ω - y‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hnormR
  have hinner : Measurable (fun y : R3 => ⟪y, ω⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hcos : Measurable (fun y : R3 => (((r - ⟪y, ω⟫) / ‖r • ω - y‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((measurable_const.sub hinner).div hnormR)
  exact (hG.mul (measurable_const.sub hnormC.inv)).mul hcos

/-- Exact radial derivative of `r ↦ ‖r • ω - y‖` for unit `ω` away from `y`. -/
theorem hasDerivAt_norm_smul_sub {ω y : R3} (hω : ‖ω‖ = 1) {r : ℝ} (hne : r • ω - y ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖t • ω - y‖) ((r - ⟪y, ω⟫) / ‖r • ω - y‖) r := by
  have hd_pos : 0 < ‖r • ω - y‖ := norm_pos_iff.mpr hne
  let q : ℝ → ℝ := fun t => t ^ 2 - 2 * t * ⟪y, ω⟫ + ‖y‖ ^ 2
  have hq_eq : ∀ t : ℝ, ‖t • ω - y‖ = Real.sqrt (q t) := fun t => by
    dsimp only [q]
    rw [← norm_smul_sub_sq hω t, Real.sqrt_sq (norm_nonneg _)]
  have hq_deriv : HasDerivAt q (2 * r - 2 * ⟪y, ω⟫) r := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r)
    have h2 : HasDerivAt (fun t : ℝ => 2 * t * ⟪y, ω⟫) (2 * ⟪y, ω⟫) r := by
      have hid := (hasDerivAt_id r).const_mul (2 : ℝ)
      simpa using hid.mul_const (⟪y, ω⟫)
    simpa [q] using (h1.sub h2).add_const (‖y‖ ^ 2)
  have hq_ne : q r ≠ 0 := by
    dsimp only [q]
    rw [← norm_smul_sub_sq hω r]
    exact (sq_pos_of_pos hd_pos).ne'
  have hsqrt := hq_deriv.sqrt hq_ne
  have hfun : (fun t : ℝ => ‖t • ω - y‖) = fun t : ℝ => Real.sqrt (q t) := funext hq_eq
  rw [hfun]
  have hval : (2 * r - 2 * ⟪y, ω⟫) / (2 * Real.sqrt (q r)) = (r - ⟪y, ω⟫) / ‖r • ω - y‖ := by
    rw [← hq_eq r]
    field_simp [hd_pos.ne']
  simpa [hval] using hsqrt

/-- Exact radial derivative of the 3D outgoing Helmholtz Green's kernel `r ↦ G_k(r • ω - y)`. -/
theorem hasDerivAt_helmholtzGreen3D_radial (k : ℝ) {ω y : R3} (hω : ‖ω‖ = 1) {r : ℝ}
    (hne : r • ω - y ≠ 0) :
    HasDerivAt (fun t : ℝ => helmholtzGreen3D k (t • ω - y))
      (helmholtzGreen3DRadialDeriv k ω y r) r := by
  have hd_pos : 0 < ‖r • ω - y‖ := norm_pos_iff.mpr hne
  have hdR := hasDerivAt_norm_smul_sub hω hne
  have hdC : HasDerivAt (fun t : ℝ => (‖t • ω - y‖ : ℂ))
      (((r - ⟪y, ω⟫) / ‖r • ω - y‖ : ℝ) : ℂ) r :=
    (Complex.ofRealCLM.hasFDerivAt (x := ‖r • ω - y‖)).comp_hasDerivAt r hdR
  set d : ℂ := (‖r • ω - y‖ : ℂ)
  set d' : ℂ := (((r - ⟪y, ω⟫) / ‖r • ω - y‖ : ℝ) : ℂ)
  have hnum : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (‖t • ω - y‖ : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * d) * (Complex.I * (k : ℂ) * d')) r := by
    have hmul : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (‖t • ω - y‖ : ℂ))
        (Complex.I * (k : ℂ) * d') r := hdC.const_mul (Complex.I * (k : ℂ))
    exact hmul.cexp
  have hden : HasDerivAt (fun t : ℝ => ((4 * Real.pi : ℝ) : ℂ) * (‖t • ω - y‖ : ℂ))
      (((4 * Real.pi : ℝ) : ℂ) * d') r :=
    hdC.const_mul ((4 * Real.pi : ℝ) : ℂ)
  have hden_ne : ((4 * Real.pi : ℝ) : ℂ) * d ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (Complex.ofReal_ne_zero.mpr hd_pos.ne')
  have hdiv := hnum.div hden hden_ne
  have hfun : (fun t : ℝ => helmholtzGreen3D k (t • ω - y)) =
      fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (‖t • ω - y‖ : ℂ)) /
        (((4 * Real.pi : ℝ) : ℂ) * (‖t • ω - y‖ : ℂ)) := by
    ext t
    simp [helmholtzGreen3D]
  rw [hfun]
  have hval :
      (Complex.exp (Complex.I * (k : ℂ) * d) * (Complex.I * (k : ℂ) * d') *
          (((4 * Real.pi : ℝ) : ℂ) * d) -
        Complex.exp (Complex.I * (k : ℂ) * d) * (((4 * Real.pi : ℝ) : ℂ) * d')) /
        (((4 * Real.pi : ℝ) : ℂ) * d) ^ 2 =
      helmholtzGreen3DRadialDeriv k ω y r := by
    unfold helmholtzGreen3DRadialDeriv helmholtzGreen3D
    have h4pi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hd_ne : d ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
    change _ = Complex.exp (Complex.I * (k : ℂ) * d) / ((4 * Real.pi * ‖r • ω - y‖ : ℝ) : ℂ) *
      (Complex.I * (k : ℂ) - d⁻¹) * d'
    have hcast : ((4 * Real.pi * ‖r • ω - y‖ : ℝ) : ℂ) = ((4 * Real.pi : ℝ) : ℂ) * d := by
      dsimp only [d]; push_cast; ring
    rw [hcast]
    field_simp [h4pi, hd_ne]
  rwa [hval] at hdiv

/-- Uniform radial-derivative kernel bound for all `r ≥ 2 R` and `‖y‖ ≤ R`. -/
theorem norm_helmholtzGreen3DRadialDeriv_le (k : ℝ) {ω y : R3} {R r : ℝ}
    (hω : ‖ω‖ = 1) (hy : ‖y‖ ≤ R) (hR : 0 < R) (hr : 2 * R ≤ r) :
    ‖helmholtzGreen3DRadialDeriv k ω y r‖ ≤ (2 * Real.pi * r)⁻¹ * (|k| + 2 / r) := by
  have hr_pos : 0 < r := by linarith
  have hhalf : r / 2 ≤ ‖r • ω - y‖ := norm_smul_sub_ge_half hω hy hR hr
  have hd_pos : 0 < ‖r • ω - y‖ := lt_of_lt_of_le (by linarith) hhalf
  have hG_le : ‖helmholtzGreen3D k (r • ω - y)‖ ≤ (2 * Real.pi * r)⁻¹ := by
    rw [norm_helmholtzGreen3D]
    have hden : 2 * Real.pi * r ≤ 4 * Real.pi * ‖r • ω - y‖ := by nlinarith [Real.pi_pos]
    exact inv_anti₀ (by positivity) hden
  have hmid : ‖Complex.I * (k : ℂ) - ((‖r • ω - y‖ : ℂ))⁻¹‖ ≤ |k| + 2 / r := by
    have hinv : ‖((‖r • ω - y‖ : ℂ))⁻¹‖ ≤ 2 / r := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd_pos]
      have h1 : ‖r • ω - y‖⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ (by positivity) hhalf
      have h2 : (r / 2)⁻¹ = 2 / r := by field_simp [hr_pos.ne']
      linarith
    calc ‖Complex.I * (k : ℂ) - ((‖r • ω - y‖ : ℂ))⁻¹‖
        ≤ ‖Complex.I * (k : ℂ)‖ + ‖((‖r • ω - y‖ : ℂ))⁻¹‖ := norm_sub_le _ _
      _ = |k| + ‖((‖r • ω - y‖ : ℂ))⁻¹‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |k| + 2 / r := by linarith
  have hcos : ‖(((r - ⟪y, ω⟫) / ‖r • ω - y‖ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
    have habs : |⟪y, ω⟫| ≤ R := inner_le_R_of_unit hω hy
    have hlin_nn : 0 ≤ r - ⟪y, ω⟫ := by linarith [(abs_le.mp habs).2]
    rw [abs_of_nonneg hlin_nn]
    linarith [(norm_smul_sub_sub_linear_bounds hω hy hR hr).1]
  unfold helmholtzGreen3DRadialDeriv
  rw [norm_mul, norm_mul]
  calc ‖helmholtzGreen3D k (r • ω - y)‖ * ‖Complex.I * (k : ℂ) - ((‖r • ω - y‖ : ℂ))⁻¹‖ *
        ‖(((r - ⟪y, ω⟫) / ‖r • ω - y‖ : ℝ) : ℂ)‖
      ≤ ((2 * Real.pi * r)⁻¹ * (|k| + 2 / r)) * 1 := by
        gcongr
    _ = (2 * Real.pi * r)⁻¹ * (|k| + 2 / r) := mul_one _

/-- **Sharp `O(r⁻²)` Outgoing Sommerfeld Kernel Cancellation Bound:**
`‖(∂_r - i k) G_k(rω - y)‖ ≤ (|k| R + 1) / (π r²)` for all `‖ω‖ = 1`, `‖y‖ ≤ R`, `r ≥ 2 R`. -/
theorem norm_sommerfeldKernel_le (k : ℝ) {ω y : R3} {R r : ℝ}
    (hω : ‖ω‖ = 1) (hy : ‖y‖ ≤ R) (hR : 0 < R) (hr : 2 * R ≤ r) :
    ‖helmholtzGreen3DRadialDeriv k ω y r -
        Complex.I * (k : ℂ) * helmholtzGreen3D k (r • ω - y)‖ ≤
      (|k| * R + 1) / (Real.pi * r ^ 2) := by
  have hr_pos : 0 < r := by linarith
  have hhalf : r / 2 ≤ ‖r • ω - y‖ := norm_smul_sub_ge_half hω hy hR hr
  have hd_pos : 0 < ‖r • ω - y‖ := lt_of_lt_of_le (by linarith) hhalf
  set d := ‖r • ω - y‖
  set c := (r - ⟪y, ω⟫) / d
  have hsplit :
      helmholtzGreen3DRadialDeriv k ω y r - Complex.I * (k : ℂ) * helmholtzGreen3D k (r • ω - y) =
      helmholtzGreen3D k (r • ω - y) *
        (Complex.I * (k : ℂ) * (((c - 1 : ℝ) : ℂ)) - (((d⁻¹ * c : ℝ) : ℂ))) := by
    unfold helmholtzGreen3DRadialDeriv
    change helmholtzGreen3D k (r • ω - y) * (Complex.I * (k : ℂ) - (d : ℂ)⁻¹) * (c : ℂ) -
        Complex.I * (k : ℂ) * helmholtzGreen3D k (r • ω - y) = _
    push_cast
    ring
  rw [hsplit, norm_mul]
  have hG_le : ‖helmholtzGreen3D k (r • ω - y)‖ ≤ (2 * Real.pi * r)⁻¹ := by
    rw [norm_helmholtzGreen3D]
    have hden : 2 * Real.pi * r ≤ 4 * Real.pi * d := by nlinarith [Real.pi_pos]
    exact inv_anti₀ (by positivity) hden
  obtain ⟨hphase0, hphase_le⟩ := norm_smul_sub_sub_linear_bounds hω hy hR hr
  have hc_sub1 : |c - 1| ≤ 2 * R / r := by
    have hcm1 : c - 1 = -((d - (r - ⟪y, ω⟫)) / d) := by
      dsimp only [c]; field_simp [hd_pos.ne']; ring
    rw [hcm1, abs_neg, abs_div, abs_of_nonneg hphase0, abs_of_pos hd_pos]
    have hstep1 : (d - (r - ⟪y, ω⟫)) / d ≤ (R ^ 2 / r) / (r / 2) :=
      div_le_div₀ (by positivity) hphase_le (by positivity) hhalf
    have hstep2 : (R ^ 2 / r) / (r / 2) = (2 * R / r) * (R / r) := by
      field_simp [hr_pos.ne']
    have hRr : R / r ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
    calc (d - (r - ⟪y, ω⟫)) / d
        ≤ (2 * R / r) * (R / r) := by linarith
      _ ≤ (2 * R / r) * 1 := mul_le_mul_of_nonneg_left hRr (by positivity)
      _ = 2 * R / r := mul_one _
  have hc_abs : |c| ≤ 1 := by
    dsimp only [c]
    rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
    have habs : |⟪y, ω⟫| ≤ R := inner_le_R_of_unit hω hy
    rw [abs_of_nonneg (by linarith [(abs_le.mp habs).2] : 0 ≤ r - ⟪y, ω⟫)]
    linarith
  have hdinv_le : d⁻¹ ≤ 2 / r := by
    have h1 : d⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ (by positivity) hhalf
    have h2 : (r / 2)⁻¹ = 2 / r := by field_simp [hr_pos.ne']
    linarith
  have hbrack :
      ‖Complex.I * (k : ℂ) * (((c - 1 : ℝ) : ℂ)) - (((d⁻¹ * c : ℝ) : ℂ))‖ ≤
        (|k| * (2 * R / r) + 2 / r) := by
    have h1 : ‖Complex.I * (k : ℂ) * (((c - 1 : ℝ) : ℂ))‖ ≤ |k| * (2 * R / r) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hc_sub1 (abs_nonneg k)
    have h2 : ‖(((d⁻¹ * c : ℝ) : ℂ))‖ ≤ 2 / r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
      calc d⁻¹ * |c| ≤ (2 / r) * 1 := mul_le_mul hdinv_le hc_abs (abs_nonneg c) (by positivity)
        _ = 2 / r := mul_one _
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  calc ‖helmholtzGreen3D k (r • ω - y)‖ *
        ‖Complex.I * (k : ℂ) * (((c - 1 : ℝ) : ℂ)) - (((d⁻¹ * c : ℝ) : ℂ))‖
      ≤ (2 * Real.pi * r)⁻¹ * (|k| * (2 * R / r) + 2 / r) :=
        mul_le_mul hG_le hbrack (norm_nonneg _) (by positivity)
    _ = (|k| * R + 1) / (Real.pi * r ^ 2) := by
        field_simp [Real.pi_ne_zero, hr_pos.ne']

/-- **Differentiation Under the Integral Sign for the Exterior 3D Helmholtz Volume Potential:**
For every `r₀ > 2 R` and every unit direction `ω ∈ S²`, the radial profile
`r ↦ helmholtzVolumeRaw k η u (r • ω)` is differentiable at `r₀` with exact derivative
`k² ∫_{y ∈ X} ∂_r G_k(r₀ ω - y) η(y) u(y) dy`. -/
theorem hasDerivAt_helmholtzVolumeRaw_radial (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R r₀ : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1) (hr₀ : 2 * R < r₀) :
    HasDerivAt (fun r : ℝ => helmholtzVolumeRaw k η u (r • ω))
      (((k ^ 2 : ℝ) : ℂ) *
        ∫ y in X, helmholtzGreen3DRadialDeriv k ω y r₀ * ((η : L2R 3) y * u y)) r₀ := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  obtain ⟨hηu_int, _⟩ := integrable_eta_mul_u_X hXfin η u
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set ε : ℝ := (r₀ - 2 * R) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hball_ge : ∀ r ∈ Metric.ball r₀ ε, 2 * R ≤ r := by
    intro r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have h1 := (abs_lt.mp hr).1
    dsimp only [ε] at h1
    linarith
  set M_bd : ℝ := (4 * Real.pi * R)⁻¹ * (|k| + 1 / R)
  have hdom : Integrable (fun y : R3 => M_bd * ‖(η : L2R 3) y * u y‖) μX :=
    hηu_int.norm.const_mul M_bd
  have hF_meas : ∀ᶠ r in 𝓝 r₀,
      AEStronglyMeasurable (fun y : R3 => helmholtzGreen3D k (r • ω - y) * ((η : L2R 3) y * u y))
        μX :=
    Eventually.of_forall fun r =>
      ((measurable_helmholtzGreen3D k).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hηu_int.1
  have hF_int : Integrable (fun y : R3 =>
      helmholtzGreen3D k (r₀ • ω - y) * ((η : L2R 3) y * u y)) μX :=
    integrable_helmholtzGreen_mul_exterior k hR hXsub η u hω hr₀.le
  have hF'_meas : AEStronglyMeasurable (fun y : R3 =>
      helmholtzGreen3DRadialDeriv k ω y r₀ * ((η : L2R 3) y * u y)) μX :=
    (measurable_helmholtzGreen3DRadialDeriv k ω r₀).aestronglyMeasurable.mul hηu_int.1
  have h_bound : ∀ᵐ y ∂μX, ∀ r ∈ Metric.ball r₀ ε,
      ‖helmholtzGreen3DRadialDeriv k ω y r * ((η : L2R 3) y * u y)‖ ≤
        M_bd * ‖(η : L2R 3) y * u y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy r hr
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    have hr2R : 2 * R ≤ r := hball_ge r hr
    have hr_pos : 0 < r := by linarith
    have h1 := norm_helmholtzGreen3DRadialDeriv_le k hω hyR hR hr2R
    have h2 : (2 * Real.pi * r)⁻¹ ≤ (4 * Real.pi * R)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
    have h3 : |k| + 2 / r ≤ |k| + 1 / R := by
      have : 2 / r ≤ 1 / R := by
        rw [div_le_div_iff₀ hr_pos hR]
        linarith
      linarith
    have hker : ‖helmholtzGreen3DRadialDeriv k ω y r‖ ≤ M_bd :=
      h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hker (norm_nonneg _)
  have h_diff : ∀ᵐ y ∂μX, ∀ r ∈ Metric.ball r₀ ε,
      HasDerivAt (fun t : ℝ => helmholtzGreen3D k (t • ω - y) * ((η : L2R 3) y * u y))
        (helmholtzGreen3DRadialDeriv k ω y r * ((η : L2R 3) y * u y)) r := by
    filter_upwards [ae_restrict_mem hX] with y hy r hr
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    have hr2R : 2 * R ≤ r := hball_ge r hr
    have hhalf : r / 2 ≤ ‖r • ω - y‖ := norm_smul_sub_ge_half hω hyR hR hr2R
    have hne : r • ω - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hhalf)
    exact (hasDerivAt_helmholtzGreen3D_radial k hω hne).mul_const ((η : L2R 3) y * u y)
  have hIntDeriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds r₀ hε) hF_meas hF_int hF'_meas h_bound hdom h_diff).2
  exact hIntDeriv.const_mul ((k ^ 2 : ℝ) : ℂ)

/-- **Quantitative `O(r⁻²)` Outgoing Sommerfeld Radiation Bound:**
For every bounded measurable 3D scatterer `X ⊆ closedBall 0 R` (`R > 0`), `η ∈ SupportedL2 X hX`,
`u ∈ L^∞(X)`, unit direction `ω ∈ S²`, and every `r > 2 R`:
`‖∂_r uˢ(rω) - i k uˢ(rω)‖ ≤ k² (|k| R + 1) √(vol X) / (π r²) * ‖η‖₂ * ‖u‖_∞`. -/
theorem norm_radialDeriv_sub_ik_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R r : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1) (hr : 2 * R < r) :
    ‖deriv (fun t : ℝ => helmholtzVolumeRaw k η u (t • ω)) r -
        Complex.I * (k : ℂ) * helmholtzVolumeRaw k η u (r • ω)‖ ≤
      k ^ 2 * (|k| * R + 1) * Real.sqrt (volume X).toReal / (Real.pi * r ^ 2) *
        ‖η‖ * ‖u‖ := by
  have hr_pos : 0 < r := by linarith
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  obtain ⟨hηu_int, hηu_bound⟩ := integrable_eta_mul_u_X hXfin η u
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hderiv := hasDerivAt_helmholtzVolumeRaw_radial k hR hXsub η u hω hr
  rw [hderiv.deriv]
  have hG_int : Integrable (fun y : R3 =>
      helmholtzGreen3D k (r • ω - y) * ((η : L2R 3) y * u y)) μX :=
    integrable_helmholtzGreen_mul_exterior k hR hXsub η u hω hr.le
  have hG'_int : Integrable (fun y : R3 =>
      helmholtzGreen3DRadialDeriv k ω y r * ((η : L2R 3) y * u y)) μX := by
    refine (hηu_int.norm.const_mul ((2 * Real.pi * r)⁻¹ * (|k| + 2 / r))).mono'
      ((measurable_helmholtzGreen3DRadialDeriv k ω r).aestronglyMeasurable.mul hηu_int.1) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_helmholtzGreen3DRadialDeriv_le k hω hyR hR hr.le) (norm_nonneg _)
  have hsub_eq :
      ((k ^ 2 : ℝ) : ℂ) *
          (∫ y in X, helmholtzGreen3DRadialDeriv k ω y r * ((η : L2R 3) y * u y)) -
        Complex.I * (k : ℂ) * helmholtzVolumeRaw k η u (r • ω) =
      ((k ^ 2 : ℝ) : ℂ) *
        ∫ y in X,
          (helmholtzGreen3DRadialDeriv k ω y r -
            Complex.I * (k : ℂ) * helmholtzGreen3D k (r • ω - y)) *
            ((η : L2R 3) y * u y) := by
    rw [helmholtzVolumeRaw]
    have hpull : Complex.I * (k : ℂ) *
        (((k ^ 2 : ℝ) : ℂ) * ∫ y in X, helmholtzGreen3D k (r • ω - y) * ((η : L2R 3) y * u y)) =
        ((k ^ 2 : ℝ) : ℂ) *
          ∫ y in X, (Complex.I * (k : ℂ) * helmholtzGreen3D k (r • ω - y)) *
            ((η : L2R 3) y * u y) := by
      rw [← mul_assoc, mul_comm (Complex.I * (k : ℂ)) ((k ^ 2 : ℝ) : ℂ), mul_assoc,
        ← integral_const_mul]
      congr 2; ext y; ring
    rw [hpull, ← mul_sub, ← integral_sub hG'_int (by
      have heq : (fun y : R3 => (Complex.I * (k : ℂ) * helmholtzGreen3D k (r • ω - y)) *
            ((η : L2R 3) y * u y)) =
          fun y => Complex.I * (k : ℂ) * (helmholtzGreen3D k (r • ω - y) *
            ((η : L2R 3) y * u y)) := by ext y; ring
      rw [heq]; exact hG_int.const_mul _)]
    congr 2; ext y; ring
  rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  set C_s : ℝ := (|k| * R + 1) / (Real.pi * r ^ 2)
  have hCs_nn : 0 ≤ C_s := by positivity
  have hdiff_int : Integrable (fun y : R3 =>
      (helmholtzGreen3DRadialDeriv k ω y r -
        Complex.I * (k : ℂ) * helmholtzGreen3D k (r • ω - y)) *
        ((η : L2R 3) y * u y)) μX := by
    have heq : (fun y : R3 =>
        (helmholtzGreen3DRadialDeriv k ω y r -
          Complex.I * (k : ℂ) * helmholtzGreen3D k (r • ω - y)) *
          ((η : L2R 3) y * u y)) =
        fun y => helmholtzGreen3DRadialDeriv k ω y r * ((η : L2R 3) y * u y) -
          Complex.I * (k : ℂ) * (helmholtzGreen3D k (r • ω - y) * ((η : L2R 3) y * u y)) := by
      ext y; ring
    rw [heq]
    exact hG'_int.sub (hG_int.const_mul _)
  have hpoint : (fun y : R3 =>
        ‖(helmholtzGreen3DRadialDeriv k ω y r -
          Complex.I * (k : ℂ) * helmholtzGreen3D k (r • ω - y)) *
          ((η : L2R 3) y * u y)‖) ≤ᵐ[μX]
      fun y : R3 => C_s * ‖(η : L2R 3) y * u y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_sommerfeldKernel_le k hω hyR hR hr.le) (norm_nonneg _)
  have hint_le : ‖∫ y in X,
      (helmholtzGreen3DRadialDeriv k ω y r -
        Complex.I * (k : ℂ) * helmholtzGreen3D k (r • ω - y)) *
        ((η : L2R 3) y * u y)‖ ≤ C_s * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) := by
    calc ‖∫ y in X,
            (helmholtzGreen3DRadialDeriv k ω y r -
              Complex.I * (k : ℂ) * helmholtzGreen3D k (r • ω - y)) *
              ((η : L2R 3) y * u y)‖
        ≤ ∫ y in X, ‖(helmholtzGreen3DRadialDeriv k ω y r -
            Complex.I * (k : ℂ) * helmholtzGreen3D k (r • ω - y)) *
            ((η : L2R 3) y * u y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in X, C_s * ‖(η : L2R 3) y * u y‖ :=
            integral_mono_ae hdiff_int.norm (hηu_int.norm.const_mul C_s) hpoint
      _ = C_s * ∫ y in X, ‖(η : L2R 3) y * u y‖ := integral_const_mul C_s _
      _ ≤ C_s * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left hηu_bound hCs_nn
  calc k ^ 2 * ‖∫ y in X,
          (helmholtzGreen3DRadialDeriv k ω y r -
            Complex.I * (k : ℂ) * helmholtzGreen3D k (r • ω - y)) *
            ((η : L2R 3) y * u y)‖
      ≤ k ^ 2 * (C_s * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖)) :=
        mul_le_mul_of_nonneg_left hint_le (sq_nonneg k)
    _ = k ^ 2 * (|k| * R + 1) * Real.sqrt (volume X).toReal / (Real.pi * r ^ 2) *
          ‖η‖ * ‖u‖ := by
        dsimp only [C_s]; ring

/-- **Literal 3D Outgoing Sommerfeld Radiation Condition:**
For every bounded measurable 3D scatterer `X ⊆ closedBall 0 R` (`R > 0`), `η ∈ SupportedL2 X hX`,
`u ∈ L^∞(X)`, and EVERY unit direction `ω ∈ S²`:
`lim_{r → ∞} r · (∂_r uˢ(r ω) - i k uˢ(r ω)) = 0`. -/
theorem tendsto_sommerfeld_radiation_3D (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1) :
    Tendsto (fun r : ℝ =>
        (r : ℂ) * (deriv (fun t : ℝ => helmholtzVolumeRaw k η u (t • ω)) r -
          Complex.I * (k : ℂ) * helmholtzVolumeRaw k η u (r • ω)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set C : ℝ := k ^ 2 * (|k| * R + 1) * Real.sqrt (volume X).toReal / Real.pi * ‖η‖ * ‖u‖
  have hzero : Tendsto (fun r : ℝ => C / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
  filter_upwards [Filter.eventually_gt_atTop (2 * R)] with r hr
  have hr_pos : 0 < r := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  have hbd := norm_radialDeriv_sub_ik_le k hR hXsub η u hω hr
  calc r * ‖deriv (fun t : ℝ => helmholtzVolumeRaw k η u (t • ω)) r -
          Complex.I * (k : ℂ) * helmholtzVolumeRaw k η u (r • ω)‖
      ≤ r * (k ^ 2 * (|k| * R + 1) * Real.sqrt (volume X).toReal / (Real.pi * r ^ 2) *
          ‖η‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hbd hr_pos.le
    _ = C / r := by
        dsimp only [C]
        field_simp [hr_pos.ne']

end FarFieldAndSommerfeld

/-! ### Section 2: Pairwise-disjoint spectral partition & multi-angle spectral fusion operator -/

section SpectralFusion

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- Joint unobserved frequency mask `⋂ j, Y j` of a multi-view acquisition `Y : ι → Set ℝᵈ`. -/
def jointMask {ι : Type*} (Y : ι → Set ℝᵈ) : Set ℝᵈ :=
  ⋂ j : ι, Y j

theorem measurableSet_jointMask {ι : Type*} [Countable ι] (Y : ι → Set ℝᵈ)
    (hY : ∀ j, MeasurableSet (Y j)) : MeasurableSet (jointMask Y) :=
  MeasurableSet.iInter hY

/-- Pairwise-disjoint measurable partition of the jointly observed frequency domain `(⋂ j, Y j)ᶜ`
into per-view exclusive bands `A_j ⊆ (Y j)ᶜ`. -/
def disjointObservedBand {ι : Type*} [Fintype ι] (Y : ι → Set ℝᵈ) (j : ι) : Set ℝᵈ :=
  let e := Fintype.equivFin ι
  (Y j)ᶜ ∩ ⋂ (i : ι) (_ : e i < e j), Y i

theorem measurableSet_disjointObservedBand {ι : Type*} [Fintype ι] (Y : ι → Set ℝᵈ)
    (hY : ∀ j, MeasurableSet (Y j)) (j : ι) :
    MeasurableSet (disjointObservedBand Y j) :=
  (hY j).compl.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hY i)

theorem disjointObservedBand_subset_compl {ι : Type*} [Fintype ι] (Y : ι → Set ℝᵈ) (j : ι) :
    disjointObservedBand Y j ⊆ (Y j)ᶜ :=
  Set.inter_subset_left

theorem pairwise_disjoint_disjointObservedBand {ι : Type*} [Fintype ι] (Y : ι → Set ℝᵈ) :
    Pairwise (Function.onFun Disjoint (disjointObservedBand Y)) := by
  intro j₁ j₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ξ h₁ h₂
  let e := Fintype.equivFin ι
  have he_ne : e j₁ ≠ e j₂ := fun h => hne (e.injective h)
  rcases lt_or_gt_of_ne he_ne with hlt | hgt
  · have hmem : ξ ∈ Y j₁ := by
      have hi := h₂.2
      rw [Set.mem_iInter₂] at hi
      exact hi j₁ hlt
    exact h₁.1 hmem
  · have hmem : ξ ∈ Y j₂ := by
      have hi := h₁.2
      rw [Set.mem_iInter₂] at hi
      exact hi j₂ hgt
    exact h₂.1 hmem

theorem iUnion_disjointObservedBand {ι : Type*} [Fintype ι] (Y : ι → Set ℝᵈ) :
    (⋃ j : ι, disjointObservedBand Y j) = (jointMask Y)ᶜ := by
  ext ξ
  simp only [Set.mem_iUnion, Set.mem_compl_iff, jointMask, Set.mem_iInter]
  constructor
  · rintro ⟨j, hj⟩ hall
    exact hj.1 (hall j)
  · intro hnot
    push Not at hnot
    let e := Fintype.equivFin ι
    classical
    let s : Finset (Fin (Fintype.card ι)) := Finset.univ.filter fun n => ξ ∉ Y (e.symm n)
    have hs_ne : s.Nonempty := by
      obtain ⟨j, hj⟩ := hnot
      refine ⟨e j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa using hj
    let n₀ := s.min' hs_ne
    have hn₀_mem : n₀ ∈ s := Finset.min'_mem s hs_ne
    refine ⟨e.symm n₀, (Finset.mem_filter.mp hn₀_mem).2, ?_⟩
    rw [Set.mem_iInter₂]
    intro i hi
    by_contra hnoti
    have hi_mem : e i ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa using hnoti
    have hle : n₀ ≤ e i := Finset.min'_le s (e i) hi_mem
    have he_eq : e (e.symm n₀) = n₀ := e.apply_symm_apply n₀
    rw [he_eq] at hi
    exact not_lt_of_ge hle hi

theorem spatialProj_comp_spatialProj (A B : Set ℝᵈ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (spatialProj A hA).comp (spatialProj B hB) = spatialProj (A ∩ B) (hA.inter hB) := by
  ext1 f
  apply Lp.ext
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [spatialProj_coeFn A hA (spatialProj B hB f),
    spatialProj_coeFn B hB f, spatialProj_coeFn (A ∩ B) (hA.inter hB) f] with x h1 h2 h3
  rw [h1, h3]
  by_cases hxA : x ∈ A
  · by_cases hxB : x ∈ B
    · simp [hxA, hxB, h2]
    · simp [hxA, hxB, h2]
  · simp [hxA]

theorem spectralProj_comp_spectralProj (A B : Set ℝᵈ) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (f : L2R d) :
    spectralProj A hA (spectralProj B hB f) = spectralProj (A ∩ B) (hA.inter hB) f := by
  change 𝓕⁻ (spatialProj A hA (𝓕 (𝓕⁻ (spatialProj B hB (𝓕 f))))) =
    𝓕⁻ (spatialProj (A ∩ B) (hA.inter hB) (𝓕 f))
  rw [fourier_fourierInv_eq]
  have h := congrArg (fun T : L2R d →L[ℂ] L2R d => T (𝓕 f)) (spatialProj_comp_spatialProj A B hA hB)
  simpa [ContinuousLinearMap.comp_apply] using congrArg (fun g : L2R d => 𝓕⁻ g) h

theorem spectralProj_comp_of_subset {A B : Set ℝᵈ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) (f : L2R d) :
    spectralProj A hA (spectralProj B hB f) = spectralProj A hA f := by
  rw [spectralProj_comp_spectralProj A B hA hB f]
  have hinter : A ∩ B = A := Set.inter_eq_left.mpr hAB
  change 𝓕⁻ (spatialProj (A ∩ B) (hA.inter hB) (𝓕 f)) = 𝓕⁻ (spatialProj A hA (𝓕 f))
  congr 1
  apply Lp.ext
  filter_upwards [spatialProj_coeFn (A ∩ B) (hA.inter hB) (𝓕 f),
    spatialProj_coeFn A hA (𝓕 f)] with x h1 h2
  rw [h1, h2, hinter]

theorem sum_spatialProj_disjoint {ι : Type*} (s : Finset ι) (A : ι → Set ℝᵈ)
    (hA : ∀ j, MeasurableSet (A j)) (hdisj : Pairwise (Function.onFun Disjoint A)) (f : L2R d) :
    ∑ j ∈ s, spatialProj (A j) (hA j) f =
      spatialProj (⋃ j ∈ s, A j)
        (MeasurableSet.biUnion s.countable_toSet fun j _ => hA j) f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝᵈ),
      spatialProj_coeFn (⋃ j ∈ (∅ : Finset ι), A j)
        (MeasurableSet.biUnion (Finset.countable_toSet ∅) fun j _ => hA j) f] with x h1 h2
    rw [h1, h2]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih]
    apply Lp.ext
    set B : Set ℝᵈ := ⋃ j ∈ s, A j
    have hB : MeasurableSet B := MeasurableSet.biUnion s.countable_toSet fun j _ => hA j
    have hAB_disj : Disjoint (A a) B := by
      rw [Set.disjoint_left]
      intro x hxa hxb
      rw [Set.mem_iUnion₂] at hxb
      obtain ⟨j, hjs, hxj⟩ := hxb
      have hne : a ≠ j := fun h => ha (h ▸ hjs)
      exact Set.disjoint_left.mp (hdisj hne) hxa hxj
    have hunion_eq : (⋃ j ∈ insert a s, A j) = A a ∪ B := by
      ext x; simp [B]
    filter_upwards [Lp.coeFn_add (spatialProj (A a) (hA a) f) (spatialProj B hB f),
      spatialProj_coeFn (A a) (hA a) f, spatialProj_coeFn B hB f,
      spatialProj_coeFn (⋃ j ∈ insert a s, A j) _ f] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, h4, hunion_eq]
    by_cases hxa : x ∈ A a
    · have hxb : x ∉ B := Set.disjoint_left.mp hAB_disj hxa
      simp [hxa, hxb]
    · by_cases hxb : x ∈ B
      · simp [hxa, hxb]
      · simp [hxa, hxb]

theorem sum_spectralProj_disjoint {ι : Type*} [Fintype ι] (A : ι → Set ℝᵈ)
    (hA : ∀ j, MeasurableSet (A j)) (hdisj : Pairwise (Function.onFun Disjoint A)) (f : L2R d) :
    ∑ j : ι, spectralProj (A j) (hA j) f =
      spectralProj (⋃ j : ι, A j) (MeasurableSet.iUnion hA) f := by
  have hunion : (⋃ j ∈ (Finset.univ : Finset ι), A j) = ⋃ j : ι, A j := by
    ext x; simp
  have hsum := sum_spatialProj_disjoint Finset.univ A hA hdisj (𝓕 f)
  change ∑ j : ι, fourierInvCLM d (spatialProj (A j) (hA j) (𝓕 f)) =
    fourierInvCLM d (spatialProj (⋃ j : ι, A j) (MeasurableSet.iUnion hA) (𝓕 f))
  rw [← map_sum (fourierInvCLM d), hsum]
  congr 1
  apply Lp.ext
  filter_upwards [spatialProj_coeFn (⋃ j ∈ (Finset.univ : Finset ι), A j) _ (𝓕 f),
    spatialProj_coeFn (⋃ j : ι, A j) (MeasurableSet.iUnion hA) (𝓕 f)] with x h1 h2
  rw [h1, h2, hunion]

/-- Orthogonality of spatial projections onto disjoint measurable sets in `L²(ℝᵈ)`. -/
theorem inner_spatialProj_disjoint {A B : Set ℝᵈ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdisj : Disjoint A B) (f g : L2R d) :
    inner ℂ (spatialProj A hA f) (spatialProj B hB g) = 0 := by
  rw [L2.inner_def]
  have hzero : (fun x : ℝᵈ => inner ℂ ((spatialProj A hA f) x) ((spatialProj B hB g) x))
      =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [spatialProj_coeFn A hA f, spatialProj_coeFn B hB g] with x h1 h2
    rw [h1, h2]
    by_cases hxA : x ∈ A
    · have hxB : x ∉ B := Set.disjoint_left.mp hdisj hxA
      simp [hxA, hxB]
    · simp [hxA]
  rw [integral_congr_ae hzero, integral_zero]

/-- Parseval orthogonality of spectral projections onto disjoint frequency bands in `L²(ℝᵈ)`. -/
theorem inner_spectralProj_disjoint {A B : Set ℝᵈ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdisj : Disjoint A B) (f g : L2R d) :
    inner ℂ (spectralProj A hA f) (spectralProj B hB g) = 0 := by
  have hiso := (Lp.fourierTransformₗᵢ ℝᵈ ℂ).inner_map_map
    (spectralProj A hA f) (spectralProj B hB g)
  have heq : inner ℂ (spectralProj A hA f) (spectralProj B hB g) =
      inner ℂ (𝓕 (spectralProj A hA f)) (𝓕 (spectralProj B hB g)) := hiso.symm
  rw [heq, fourier_spectralProj, fourier_spectralProj]
  exact inner_spatialProj_disjoint hA hB hdisj (𝓕 f) (𝓕 g)

/-- **Pythagorean Identity for Pairwise-Disjoint Spectral Bands in `L²(ℝᵈ)`:**
`‖∑ j ∈ s, P_{A_j} (ϕ j)‖² = ∑ j ∈ s, ‖P_{A_j} (ϕ j)‖²`. -/
theorem norm_sum_spectralProj_disjoint_sq {ι : Type*} (s : Finset ι) (A : ι → Set ℝᵈ)
    (hA : ∀ j, MeasurableSet (A j)) (hdisj : Pairwise (Function.onFun Disjoint A))
    (ϕ : ι → L2R d) :
    ‖∑ j ∈ s, spectralProj (A j) (hA j) (ϕ j)‖ ^ 2 =
      ∑ j ∈ s, ‖spectralProj (A j) (hA j) (ϕ j)‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have horth : inner ℂ (spectralProj (A a) (hA a) (ϕ a))
        (∑ j ∈ s, spectralProj (A j) (hA j) (ϕ j)) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : a ≠ j := fun h => ha (h ▸ hj)
      exact inner_spectralProj_disjoint (hA a) (hA j) (hdisj hne) (ϕ a) (ϕ j)
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    simp only [← sq] at hpyth
    rw [hpyth, ih]

/-- **Multi-Angle Spectral Fusion Operator `spectralFusionCLM : (ι → L²(ℝᵈ)) →L[ℂ] L²(ℝᵈ)`:**
Stitches per-view masked frequency measurements `ϕ : ι → L²(ℝᵈ)` along the pairwise-disjoint
observed bands `disjointObservedBand Y j ⊆ (Y j)ᶜ`. -/
def spectralFusionCLM {ι : Type*} [Fintype ι] (Y : ι → Set ℝᵈ)
    (hY : ∀ j, MeasurableSet (Y j)) : (ι → L2R d) →L[ℂ] L2R d :=
  ∑ j : ι,
    (spectralProj (disjointObservedBand Y j) (measurableSet_disjointObservedBand Y hY j)).comp
      (ContinuousLinearMap.proj j)

theorem spectralFusionCLM_apply {ι : Type*} [Fintype ι] (Y : ι → Set ℝᵈ)
    (hY : ∀ j, MeasurableSet (Y j)) (ϕ : ι → L2R d) :
    spectralFusionCLM Y hY ϕ =
      ∑ j : ι, spectralProj (disjointObservedBand Y j)
        (measurableSet_disjointObservedBand Y hY j) (ϕ j) := by
  simp [spectralFusionCLM]

/-- **Sharp Parseval Norm Bound on Spectral Fusion:** `‖spectralFusionCLM Y hY‖ ≤ √|ι|`. -/
theorem norm_spectralFusionCLM_le {ι : Type*} [Fintype ι] (Y : ι → Set ℝᵈ)
    (hY : ∀ j, MeasurableSet (Y j)) :
    ‖spectralFusionCLM Y hY‖ ≤ Real.sqrt (Fintype.card ι : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun ϕ => ?_
  rw [spectralFusionCLM_apply]
  have hsq : ‖∑ j : ι, spectralProj (disjointObservedBand Y j)
      (measurableSet_disjointObservedBand Y hY j) (ϕ j)‖ ^ 2 ≤
      (Real.sqrt (Fintype.card ι : ℝ) * ‖ϕ‖) ^ 2 := by
    rw [norm_sum_spectralProj_disjoint_sq Finset.univ (disjointObservedBand Y)
      (measurableSet_disjointObservedBand Y hY) (pairwise_disjoint_disjointObservedBand Y) ϕ]
    calc ∑ j : ι, ‖spectralProj (disjointObservedBand Y j)
            (measurableSet_disjointObservedBand Y hY j) (ϕ j)‖ ^ 2
        ≤ ∑ _j : ι, ‖ϕ‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 : ‖spectralProj (disjointObservedBand Y j)
              (measurableSet_disjointObservedBand Y hY j) (ϕ j)‖ ≤ ‖ϕ‖ :=
            (norm_spectralProj_apply_le _ _ _).trans (norm_le_pi_norm ϕ j)
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (Fintype.card ι : ℝ) * ‖ϕ‖ ^ 2 := by simp
      _ = (Real.sqrt (Fintype.card ι : ℝ) * ‖ϕ‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hnn : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖ϕ‖ := by positivity
  nlinarith [norm_nonneg (∑ j : ι, spectralProj (disjointObservedBand Y j)
    (measurableSet_disjointObservedBand Y hY j) (ϕ j))]

/-- **Exact Joint-Coverage Stitching Identity:**
Fusing per-view masked data `fun j => P_{(Y j)ᶜ} f` yields the exact jointly-observed frequency
projection `P_{(⋂ j, Y j)ᶜ} f`. -/
theorem spectralFusionCLM_apply_masked {ι : Type*} [Fintype ι] (Y : ι → Set ℝᵈ)
    (hY : ∀ j, MeasurableSet (Y j)) (f : L2R d) :
    spectralFusionCLM Y hY (fun j => spectralProj (Y j)ᶜ (hY j).compl f) =
      spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl f := by
  rw [spectralFusionCLM_apply]
  have hterm : ∀ j : ι,
      spectralProj (disjointObservedBand Y j) (measurableSet_disjointObservedBand Y hY j)
        (spectralProj (Y j)ᶜ (hY j).compl f) =
      spectralProj (disjointObservedBand Y j) (measurableSet_disjointObservedBand Y hY j) f :=
    fun j => spectralProj_comp_of_subset _ _ (disjointObservedBand_subset_compl Y j) f
  simp_rw [hterm]
  rw [sum_spectralProj_disjoint (disjointObservedBand Y)
    (measurableSet_disjointObservedBand Y hY) (pairwise_disjoint_disjointObservedBand Y) f]
  have hunion := iUnion_disjointObservedBand Y
  have hU_mble : MeasurableSet (⋃ j : ι, disjointObservedBand Y j) :=
    MeasurableSet.iUnion (measurableSet_disjointObservedBand Y hY)
  have hJ_mble : MeasurableSet (jointMask Y)ᶜ := (measurableSet_jointMask Y hY).compl
  change 𝓕⁻ (spatialProj (⋃ j, disjointObservedBand Y j) hU_mble (𝓕 f)) =
    𝓕⁻ (spatialProj (jointMask Y)ᶜ hJ_mble (𝓕 f))
  congr 1
  apply Lp.ext
  filter_upwards [spatialProj_coeFn (⋃ j, disjointObservedBand Y j) hU_mble (𝓕 f),
    spatialProj_coeFn (jointMask Y)ᶜ hJ_mble (𝓕 f)] with x h1 h2
  rw [h1, h2, hunion]

end SpectralFusion

/-! ### Section 3: Multi-angle / multi-frequency 3D Helmholtz system & closed-form recovery -/

section MultiAngleHelmholtz3D

/-- Maximum wavenumber magnitude `max_{j : ι} |k j|` across a finite multi-view family. -/
def maxWavenumber {ι : Type*} [Fintype ι] (k : ι → ℝ) : ℝ :=
  ((Finset.univ.sup fun j : ι => ‖k j‖₊ : NNReal) : ℝ)

theorem maxWavenumber_nonneg {ι : Type*} [Fintype ι] (k : ι → ℝ) : 0 ≤ maxWavenumber k :=
  NNReal.coe_nonneg _

theorem abs_le_maxWavenumber {ι : Type*} [Fintype ι] (k : ι → ℝ) (j : ι) :
    |k j| ≤ maxWavenumber k := by
  have h1 : ‖k j‖₊ ≤ Finset.univ.sup fun i : ι => ‖k i‖₊ :=
    Finset.le_sup (f := fun i : ι => ‖k i‖₊) (Finset.mem_univ j)
  have h2 : (‖k j‖₊ : ℝ) ≤ maxWavenumber k := NNReal.coe_le_coe.mpr h1
  simpa [Real.norm_eq_abs] using h2

theorem sq_le_maxWavenumber_sq {ι : Type*} [Fintype ι] (k : ι → ℝ) (j : ι) :
    k j ^ 2 ≤ maxWavenumber k ^ 2 := by
  have h := abs_le_maxWavenumber k j
  rw [← sq_abs (k j)]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- **Multi-View 3D Outgoing Helmholtz Volume-Integral Bilinear Propagator** on
`SupportedL2 X hX →L[ℂ] (ι → LInfR3 X) →L[ℂ] (ι → LInfR3 X)`. -/
def multiAngleVolumeBilin {ι : Type*} [Fintype ι] (k : ι → ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    SupportedL2 X hX →L[ℂ] (ι → LInfR3 X) →L[ℂ] (ι → LInfR3 X) :=
  LinearMap.mkContinuous
    { toFun := fun η =>
        ContinuousLinearMap.pi fun j =>
          (helmholtzVolumeBilin (k j) hX hR hXsub η).comp (ContinuousLinearMap.proj j)
      map_add' := fun η₁ η₂ => by
        ext1 u; ext1 j
        simp [map_add]
      map_smul' := fun c η => by
        ext1 u; ext1 j
        simp [map_smul] }
    (maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)))
    fun η => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      change ‖fun j : ι => helmholtzVolumeBilin (k j) hX hR hXsub η (u j)‖ ≤ _
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      have hG := norm_helmholtzVolumeBilin_le (k j) hX hR hXsub
      have hkj : k j ^ 2 ≤ maxWavenumber k ^ 2 := sq_le_maxWavenumber_sq k j
      have huj : ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u j
      calc ‖helmholtzVolumeBilin (k j) hX hR hXsub η (u j)‖
          ≤ ‖helmholtzVolumeBilin (k j) hX hR hXsub η‖ * ‖u j‖ :=
            (helmholtzVolumeBilin (k j) hX hR hXsub η).le_opNorm (u j)
        _ ≤ (‖helmholtzVolumeBilin (k j) hX hR hXsub‖ * ‖η‖) * ‖u‖ := by
            gcongr
            exact (helmholtzVolumeBilin (k j) hX hR hXsub).le_opNorm η
        _ ≤ (k j ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖) * ‖u‖ := by gcongr
        _ ≤ (maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖) * ‖u‖ := by gcongr

theorem multiAngleVolumeBilin_apply {ι : Type*} [Fintype ι] (k : ι → ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : ι → LInfR3 X) (j : ι) :
    multiAngleVolumeBilin k hX hR hXsub η u j =
      helmholtzVolumeBilin (k j) hX hR hXsub η (u j) := rfl

theorem norm_multiAngleVolumeBilin_le {ι : Type*} [Fintype ι] (k : ι → ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    ‖multiAngleVolumeBilin k hX hR hXsub‖ ≤
      maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **Multi-View Frequency-Masked 3D Helmholtz Measurement Operator** on
`SupportedL2 X hX →L[ℂ] (ι → LInfR3 X) →L[ℂ] (ι → L2R 3)`, with uniform norm bound `≤ 1`. -/
def multiAngleMeasBilin {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3) {X : Set R3}
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) :
    SupportedL2 X hX →L[ℂ] (ι → LInfR3 X) →L[ℂ] (ι → L2R 3) :=
  LinearMap.mkContinuous
    { toFun := fun η =>
        ContinuousLinearMap.pi fun j =>
          (helmholtzMaskedMeasBilin (k j) (θ j) hX (hY j) η).comp (ContinuousLinearMap.proj j)
      map_add' := fun η₁ η₂ => by
        ext1 u; ext1 j
        simp [map_add]
      map_smul' := fun c η => by
        ext1 u; ext1 j
        simp [map_smul] }
    1
    fun η => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      change ‖fun j : ι => helmholtzMaskedMeasBilin (k j) (θ j) hX (hY j) η (u j)‖ ≤ _
      rw [one_mul, pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      have hM := norm_helmholtzMaskedMeasBilin_le_one (k j) (θ j) hX (hY j)
      have huj : ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u j
      calc ‖helmholtzMaskedMeasBilin (k j) (θ j) hX (hY j) η (u j)‖
          ≤ ‖helmholtzMaskedMeasBilin (k j) (θ j) hX (hY j) η‖ * ‖u j‖ :=
            (helmholtzMaskedMeasBilin (k j) (θ j) hX (hY j) η).le_opNorm (u j)
        _ ≤ (‖helmholtzMaskedMeasBilin (k j) (θ j) hX (hY j)‖ * ‖η‖) * ‖u‖ := by
            gcongr
            exact (helmholtzMaskedMeasBilin (k j) (θ j) hX (hY j)).le_opNorm η
        _ ≤ (1 * ‖η‖) * ‖u‖ := by gcongr
        _ = ‖η‖ * ‖u‖ := by rw [one_mul]

theorem multiAngleMeasBilin_apply {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3) {X : Set R3}
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    (η : SupportedL2 X hX) (u : ι → LInfR3 X) (j : ι) :
    multiAngleMeasBilin k θ hX Y hY η u j =
      helmholtzMaskedMeasBilin (k j) (θ j) hX (hY j) η (u j) := rfl

theorem norm_multiAngleMeasBilin_le_one {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) :
    ‖multiAngleMeasBilin k θ hX Y hY‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Family of incident plane waves `fun j => incidentPlaneWave (k j) (θ j) X`, with norm `≤ 1`. -/
def multiAngleIncidentWave {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3) (X : Set R3) :
    ι → LInfR3 X :=
  fun j => incidentPlaneWave (k j) (θ j) X

theorem norm_multiAngleIncidentWave_le_one {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3)
    (X : Set R3) :
    ‖multiAngleIncidentWave k θ X‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  exact norm_incidentPlaneWave_le_one (k j) (θ j) X

/-- **Concrete Multi-Angle / Multi-Frequency 3D Outgoing Helmholtz Lippmann–Schwinger System:**
Couples `J = Fintype.card ι` views `(k j, θ j, Y j)` simultaneously into a single Banach-space
nonlinear scattering system on `(SupportedL2 X hX, ι → L^∞(X), ι → L²(ℝ³))`. -/
def multiAngleHelmholtz3DSystem {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (ι → LInfR3 X) (ι → L2R 3) where
  G := multiAngleVolumeBilin k hX hR hXsub
  M := multiAngleMeasBilin k θ hX Y hY
  u₀ := multiAngleIncidentWave k θ X

theorem multiAngleHelmholtz3DSystem_firstBorn {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) :
    (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).firstBorn η =
      fun j => spectralProj (Y j)ᶜ (hY j).compl (η : L2R 3) := by
  funext j
  exact helmholtzMaskedMeasBilin_incidentPlaneWave (k j) (θ j) hX (hY j) η

/-- **Closed-Form Fused Multi-Angle Papoulis–Gerchberg Left Inverse:**
`K_multi = papoulisGerchbergCLM X (⋂ j, Y j) ∘ spectralFusionCLM Y`. -/
def multiAnglePapoulisGerchbergCLM {ι : Type*} [Fintype ι] {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1) :
    (ι → L2R 3) →L[ℂ] SupportedL2 X hX :=
  (papoulisGerchbergCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) hT).comp
    (spectralFusionCLM Y hY)

theorem multiAnglePapoulisGerchbergCLM_leftInverse {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η : SupportedL2 X hX) :
    multiAnglePapoulisGerchbergCLM hX Y hY hT
      ((multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).firstBorn η) = η := by
  rw [multiAnglePapoulisGerchbergCLM, ContinuousLinearMap.comp_apply,
    multiAngleHelmholtz3DSystem_firstBorn, spectralFusionCLM_apply_masked]
  exact papoulisGerchbergCLM_leftInverse X (jointMask Y) hX (measurableSet_jointMask Y hY) hT η

theorem norm_multiAnglePapoulisGerchbergCLM_le {ι : Type*} [Fintype ι] {X : Set R3}
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα : α < 1) :
    ‖multiAnglePapoulisGerchbergCLM hX Y hY (hnorm.trans_lt hα)‖ ≤
      Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ := by
  have h1m : 0 < 1 - α := sub_pos.mpr hα
  calc ‖multiAnglePapoulisGerchbergCLM hX Y hY (hnorm.trans_lt hα)‖
      ≤ ‖papoulisGerchbergCLM X (jointMask Y) hX (measurableSet_jointMask Y hY)
            (hnorm.trans_lt hα)‖ * ‖spectralFusionCLM Y hY‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - α)⁻¹ * Real.sqrt (Fintype.card ι : ℝ) :=
        mul_le_mul
          (norm_papoulisGerchbergCLM_le X (jointMask Y) hX (measurableSet_jointMask Y hY) hnorm hα)
          (norm_spectralFusionCLM_le Y hY) (norm_nonneg _) (inv_nonneg.mpr h1m.le)
    _ = Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ := mul_comm _ _

/-- **Multi-Angle / Multi-Frequency 3D Outgoing Helmholtz Closed-Form Recovery from Joint
Spatial–Spectral Contraction:**
Whenever the **joint** unobserved mask `⋂ j, Y j` satisfies `‖P_X P_{⋂ j, Y j}‖ ≤ α < 1`, the
explicit fused Papoulis–Gerchberg left inverse `K_multi` satisfies `‖K_multi‖ ≤ √|ι| (1 - α)⁻¹`,
and for EVERY `L²` scatterer contrast `η ∈ SupportedL2 X hX` below the explicit physical threshold:
1. For EVERY view `j : ι`, the internal field `u_j = S.totalField η j` solves the literal 3D
   outgoing Helmholtz Lippmann–Schwinger volume-integral equation a.e. on `X`;
2. For EVERY view `j : ι` and EVERY unit direction `ω ∈ S²`, the scattered field obeys the exact
   outgoing far-field asymptotic limit `r e^{-i k_j r} uˢ_j(rω) → A_∞(ω; k_j, η, u_j)`;
3. For EVERY view `j : ι` and EVERY unit direction `ω ∈ S²`, the scattered field obeys the literal
   outgoing Sommerfeld radiation condition `r (∂_r uˢ_j(rω) - i k_j uˢ_j(rω)) → 0`;
4. AND the `O(n²)` closed-form Inverse Born Series `S.invBornTerm K_multi (S.forwardMap η)`
   converges absolutely and recovers `η` identically from the multi-view scattering data alone! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem multiAngle_helmholtz3D_closedForm_of_jointContraction {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα : α < 1) :
    let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
    ∃ K_multi : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
      ‖K_multi‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ ∧
      (∀ η : SupportedL2 X hX, K_multi (S.firstBorn η) = η) ∧
      (∀ η : SupportedL2 X hX,
        maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
          sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹) / 2 →
        (∀ j : ι,
          ((S.totalField η j : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
            fun x => planeWaveFun (k j) (θ j) x +
              helmholtzVolumeRaw (k j) η (S.totalField η j) x)) ∧
        (∀ (j : ι) (ω : R3), ‖ω‖ = 1 →
          Tendsto (fun r : ℝ =>
              (r : ℂ) * Complex.exp (-(Complex.I * (k j : ℂ) * (r : ℂ))) *
                helmholtzVolumeRaw (k j) η (S.totalField η j) (r • ω))
            atTop (𝓝 (farFieldAmplitude3D (k j) η (S.totalField η j) ω))) ∧
        (∀ (j : ι) (ω : R3), ‖ω‖ = 1 →
          Tendsto (fun r : ℝ =>
              (r : ℂ) *
                (deriv (fun t : ℝ => helmholtzVolumeRaw (k j) η (S.totalField η j) (t • ω)) r -
                  Complex.I * (k j : ℂ) *
                    helmholtzVolumeRaw (k j) η (S.totalField η j) (r • ω)))
            atTop (𝓝 0)) ∧
        HasSum (S.invBornTerm K_multi (S.forwardMap η)) η) := by
  dsimp only
  set S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
  have hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1 :=
    hnorm.trans_lt hα
  set K_multi := multiAnglePapoulisGerchbergCLM hX Y hY hT
  have hK_norm : ‖K_multi‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ :=
    norm_multiAnglePapoulisGerchbergCLM_le hX Y hY hnorm hα
  have hK_left : ∀ η : SupportedL2 X hX, K_multi (S.firstBorn η) = η :=
    multiAnglePapoulisGerchbergCLM_leftInverse k θ hX Y hY hR hXsub hT
  refine ⟨K_multi, hK_norm, hK_left, fun η hη => ?_⟩
  have h1m_pos : 0 < 1 - α := sub_pos.mpr hα
  have hG_le : ‖S.G‖ ≤ maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
    norm_multiAngleVolumeBilin_le k hX hR hXsub
  have hM_le : ‖S.M‖ ≤ 1 := norm_multiAngleMeasBilin_le_one k θ hX Y hY
  have hu_le : ‖S.u₀‖ ≤ 1 := norm_multiAngleIncidentWave_le_one k θ X
  have hr_le : ‖K_multi‖ * ‖S.M‖ * ‖S.u₀‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ := by
    have hMu : ‖S.M‖ * ‖S.u₀‖ ≤ 1 := by
      calc ‖S.M‖ * ‖S.u₀‖ ≤ 1 * 1 := mul_le_mul hM_le hu_le (norm_nonneg S.u₀) zero_le_one
        _ = 1 := one_mul 1
    calc ‖K_multi‖ * ‖S.M‖ * ‖S.u₀‖
        = ‖K_multi‖ * (‖S.M‖ * ‖S.u₀‖) := by ring
      _ ≤ ‖K_multi‖ * 1 := mul_le_mul_of_nonneg_left hMu (norm_nonneg K_multi)
      _ = ‖K_multi‖ := mul_one _
      _ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ := hK_norm
  have hrad_le : sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹) ≤
      sharpDataRadius (‖K_multi‖ * ‖S.M‖ * ‖S.u₀‖) :=
    sharpDataRadius_anti (by positivity) hr_le
  have hGη : ‖S.G‖ * ‖η‖ < sharpDataRadius (‖K_multi‖ * ‖S.M‖ * ‖S.u₀‖) / 2 := by
    calc ‖S.G‖ * ‖η‖
        ≤ maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ :=
          mul_le_mul_of_nonneg_right hG_le (norm_nonneg η)
      _ < sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹) / 2 := hη
      _ ≤ sharpDataRadius (‖K_multi‖ * ‖S.M‖ * ‖S.u₀‖) / 2 :=
          div_le_div_of_nonneg_right hrad_le zero_le_two
  have hGη_lt1 : ‖S.G‖ * ‖η‖ < 1 := by
    have hsr_le1 : sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹) ≤ 1 :=
      sharpDataRadius_le_one (by positivity)
    have hlt := (mul_le_mul_of_nonneg_right hG_le (norm_nonneg η)).trans_lt hη
    linarith
  refine ⟨?_, ?_, ?_, S.inverseBornSeries_recovers_of_contrast_bound K_multi hK_left hGη⟩
  · intro j
    have hLS : S.totalField η = S.u₀ + S.G η (S.totalField η) := S.lippmannSchwinger_eq hGη_lt1
    have hLSj : S.totalField η j =
        incidentPlaneWave (k j) (θ j) X +
          helmholtzVolumeOp (k j) hX hR hXsub η (S.totalField η j) := by
      have h := congrFun hLS j
      simpa [S, multiAngleHelmholtz3DSystem, multiAngleIncidentWave, multiAngleVolumeBilin_apply,
        helmholtzVolumeBilin_apply] using h
    conv_lhs => rw [hLSj]
    filter_upwards [Lp.coeFn_add (incidentPlaneWave (k j) (θ j) X)
        (helmholtzVolumeOp (k j) hX hR hXsub η (S.totalField η j)),
      incidentPlaneWave_coeFn (k j) (θ j) X,
      helmholtzVolumeOp_coeFn (k j) hX hR hXsub η (S.totalField η j)] with x hx1 hx2 hx3
    rw [hx1, Pi.add_apply, hx2, hx3]
  · intro j ω hω
    exact tendsto_farFieldAmplitude3D (k j) hR hXsub η (S.totalField η j) hω
  · intro j ω hω
    exact tendsto_sommerfeld_radiation_3D (k j) hR hXsub η (S.totalField η j) hω

-- Discharges `hnorm` itself on super-Ewald (FUP) masks, where it holds, so the deprecated
-- carrier is used legitimately; the deprecation (atlas-lean PR #728) is about Ewald apertures.
set_option linter.deprecated false in
/-- **Zero-Abstract-Hypothesis Multi-Angle / Multi-Frequency 3D Outgoing Helmholtz Super-Resolution
Theorem (Pillar #6B Cohen FUP on Joint Mask `⋂ j, Y j` × Rung 1 Inverse Born × Rung 6 Far-Field
& Sommerfeld Radiation):**
Individual view masks `Y j` may be completely unbounded or non-porous; ONLY their joint unobserved
intersection `jointMask Y = ⋂ j, Y j` needs to lie in `[-h⁻¹, h⁻¹]³` and be `ν`-line-porous! -/
theorem multiAngle_helmholtz3D_closedForm_superResolution (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ {ι : Type*} [Fintype ι] (h : ℝ) (X : Set R3) (Y : ι → Set R3)
        (hX : MeasurableSet X) (hY : ∀ j, MeasurableSet (Y j)),
        h ∈ Set.Ioo 0 h₀ →
        ∀ (hXcube : X ⊆ cube (-1) 1), PorousOnBalls ν h 1 X →
        jointMask Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ (jointMask Y) →
        C * h ^ β < 1 ∧
        ∀ (k : ι → ℝ) (θ : ι → R3),
          let S := multiAngleHelmholtz3DSystem k θ hX Y hY (Real.sqrt_pos.mpr (by norm_num))
            (cube_subset_closedBall_sqrt3 hXcube)
          ∃ K_multi : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
            ‖K_multi‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - C * h ^ β)⁻¹ ∧
            (∀ η : SupportedL2 X hX, K_multi (S.firstBorn η) = η) ∧
            (∀ η : SupportedL2 X hX,
              maxWavenumber k ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) * ‖η‖ <
                sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - C * h ^ β)⁻¹) / 2 →
              (∀ j : ι,
                ((S.totalField η j : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
                  fun x => planeWaveFun (k j) (θ j) x +
                    helmholtzVolumeRaw (k j) η (S.totalField η j) x)) ∧
              (∀ (j : ι) (ω : R3), ‖ω‖ = 1 →
                Tendsto (fun r : ℝ =>
                    (r : ℂ) * Complex.exp (-(Complex.I * (k j : ℂ) * (r : ℂ))) *
                      helmholtzVolumeRaw (k j) η (S.totalField η j) (r • ω))
                  atTop (𝓝 (farFieldAmplitude3D (k j) η (S.totalField η j) ω))) ∧
              (∀ (j : ι) (ω : R3), ‖ω‖ = 1 →
                Tendsto (fun r : ℝ =>
                    (r : ℂ) *
                      (deriv (fun t : ℝ =>
                          helmholtzVolumeRaw (k j) η (S.totalField η j) (t • ω)) r -
                        Complex.I * (k j : ℂ) *
                          helmholtzVolumeRaw (k j) η (S.totalField η j) (r • ω)))
                  atTop (𝓝 0)) ∧
              HasSum (S.invBornTerm K_multi (S.forwardMap η)) η) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le,
    fun {ι} _ h X Y hX hY hh hXcube hXpor hYcube hYpor => ?_⟩
  obtain ⟨hnorm, hCh_lt⟩ :=
    hFUP h X (jointMask Y) hX (measurableSet_jointMask Y hY) hh hXcube hXpor hYcube hYpor
  refine ⟨hCh_lt, fun k θ => ?_⟩
  exact multiAngle_helmholtz3D_closedForm_of_jointContraction k θ hX Y hY
    (Real.sqrt_pos.mpr (by norm_num)) (cube_subset_closedBall_sqrt3 hXcube) hnorm hCh_lt

end MultiAngleHelmholtz3D

/-! ### Section 4: Constructive non-vacuous two-view blind-cone multi-angle advantage witness -/

section TwoViewBlindConeWitness

/-- Two complementary half-space blind masks around `superEwaldMask3D k`:
view `0` misses the entire half-space `{ζ | 0 ≤ ζ 0}` plus `superEwaldMask3D k`,
view `1` misses the entire half-space `{ζ | ζ 0 < 0}` plus `superEwaldMask3D k`.
Neither mask is bounded (so single-view FUP cannot apply to either view alone), yet their joint
unobserved intersection is identically `superEwaldMask3D k`. -/
def twoViewBlindMask (k : ℝ) : Fin 2 → Set R3
  | ⟨0, _⟩ => {ζ : R3 | (0 : ℝ) ≤ ζ 0} ∪ superEwaldMask3D k
  | ⟨1, _⟩ => {ζ : R3 | ζ 0 < (0 : ℝ)} ∪ superEwaldMask3D k

theorem measurableSet_twoViewBlindMask (k : ℝ) (j : Fin 2) :
    MeasurableSet (twoViewBlindMask k j) := by
  have hproj : Measurable (fun ζ : R3 => ζ 0) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable
  fin_cases j
  · exact (measurableSet_le measurable_const hproj).union (measurableSet_superEwaldMask3D k)
  · exact (measurableSet_lt hproj measurable_const).union (measurableSet_superEwaldMask3D k)

/-- Neither single view of `twoViewBlindMask k` is bounded in `ℝ³` (each contains an unbounded
half-space, so single-view FUP `Y_j ⊆ cube (-h⁻¹) h⁻¹` is impossible for BOTH views). -/
theorem twoViewBlindMask_unbounded (k : ℝ) (j : Fin 2) (B : ℝ) :
    ∃ ζ ∈ twoViewBlindMask k j, B < ‖ζ‖ := by
  set M : ℝ := max B 0 + 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith [le_max_right B 0]
  have hB_lt : B < M := by dsimp only [M]; linarith [le_max_left B 0]
  have he : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  fin_cases j
  · refine ⟨M • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), Or.inl ?_, ?_⟩
    · change (0 : ℝ) ≤ (M • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0
      simp [hM_pos.le]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos, he, mul_one]
      exact hB_lt
  · refine ⟨(-M) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), Or.inl ?_, ?_⟩
    · change ((-M) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 < (0 : ℝ)
      simp [hM_pos]
    · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hM_pos, he, mul_one]
      exact hB_lt

/-- **Exact Cancellation of Half-Space Blind Cones Under Two-View Fusion:**
`jointMask (twoViewBlindMask k) = superEwaldMask3D k`. -/
theorem jointMask_twoViewBlindMask (k : ℝ) :
    jointMask (twoViewBlindMask k) = superEwaldMask3D k := by
  ext ζ
  simp only [jointMask, Set.mem_iInter, Fin.forall_fin_two]
  change (ζ ∈ ({ζ : R3 | (0 : ℝ) ≤ ζ 0} ∪ superEwaldMask3D k) ∧
      ζ ∈ ({ζ : R3 | ζ 0 < (0 : ℝ)} ∪ superEwaldMask3D k)) ↔ ζ ∈ superEwaldMask3D k
  constructor
  · rintro ⟨h0 | hS, h1 | hS⟩
    · change (0 : ℝ) ≤ ζ 0 at h0
      change ζ 0 < (0 : ℝ) at h1
      exact absurd h1 (not_lt_of_ge h0)
    · exact hS
    · exact hS
    · exact hS
  · intro hS
    exact ⟨Or.inr hS, Or.inr hS⟩

/-- Certificate packaging a **strictly nonzero** 3D scatterer contrast `η₀ ≠ 0` and closed-form
fused left inverse `K_multi` for `multiAngleHelmholtz3DSystem` satisfying simultaneously:
1. `K_multi (S.firstBorn η) = η` for all `η ∈ SupportedL2 X hX`;
2. Literal 3D outgoing Helmholtz Lippmann–Schwinger PDE a.e. on `X` for EVERY view `j : ι`;
3. Exact outgoing 3D far-field limit `r e^{-i k_j r} uˢ_j(rω) → A_∞(ω)` for EVERY view & `ω ∈ S²`;
4. Literal outgoing Sommerfeld radiation `r (∂_r uˢ_j(rω) - i k_j uˢ_j(rω)) → 0` for EVERY view &
   `ω ∈ S²`;
5. Exact `O(n²)` closed-form nonlinear Inverse Born recovery `HasSum (S.invBornTerm ...) η₀`. -/
def NonzeroMultiAngleHelmholtz3DWitness {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    (hXcube : X ⊆ cube (-1) 1) : Prop :=
  let S := multiAngleHelmholtz3DSystem k θ hX Y hY (Real.sqrt_pos.mpr (by norm_num))
    (cube_subset_closedBall_sqrt3 hXcube)
  ∃ (η₀ : SupportedL2 X hX) (K_multi : (ι → L2R 3) →L[ℂ] SupportedL2 X hX),
    η₀ ≠ 0 ∧ 0 < ‖η₀‖ ∧
    (∀ η : SupportedL2 X hX, K_multi (S.firstBorn η) = η) ∧
    (∀ j : ι,
      ((S.totalField η₀ j : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
        fun x => planeWaveFun (k j) (θ j) x +
          helmholtzVolumeRaw (k j) η₀ (S.totalField η₀ j) x)) ∧
    (∀ (j : ι) (ω : R3), ‖ω‖ = 1 →
      Tendsto (fun r : ℝ =>
          (r : ℂ) * Complex.exp (-(Complex.I * (k j : ℂ) * (r : ℂ))) *
            helmholtzVolumeRaw (k j) η₀ (S.totalField η₀ j) (r • ω))
        atTop (𝓝 (farFieldAmplitude3D (k j) η₀ (S.totalField η₀ j) ω))) ∧
    (∀ (j : ι) (ω : R3), ‖ω‖ = 1 →
      Tendsto (fun r : ℝ =>
          (r : ℂ) *
            (deriv (fun t : ℝ => helmholtzVolumeRaw (k j) η₀ (S.totalField η₀ j) (t • ω)) r -
              Complex.I * (k j : ℂ) *
                helmholtzVolumeRaw (k j) η₀ (S.totalField η₀ j) (r • ω)))
        atTop (𝓝 0)) ∧
    HasSum (S.invBornTerm K_multi (S.forwardMap η₀)) η₀

@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem nonzeroMultiAngleHelmholtz3DWitness_of_jointContraction {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) (hXcube : X ⊆ cube (-1) 1)
    (hXpos : 0 < volume X) (hXfin : volume X ≠ ⊤) {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα : α < 1) :
    NonzeroMultiAngleHelmholtz3DWitness k θ hX Y hY hXcube := by
  unfold NonzeroMultiAngleHelmholtz3DWitness
  dsimp only
  obtain ⟨K_multi, _, hK_left, hK_rec⟩ :=
    multiAngle_helmholtz3D_closedForm_of_jointContraction k θ hX Y hY
      (Real.sqrt_pos.mpr (by norm_num)) (cube_subset_closedBall_sqrt3 hXcube) hnorm hα
  have h1m_pos : 0 < 1 - α := sub_pos.mpr hα
  have hrad_pos : 0 < sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹) / 2 :=
    half_pos (sharpDataRadius_pos (by positivity))
  obtain ⟨η₀, hη₀_ne, hη₀_pos, hη₀_bd⟩ := exists_nonzero_scaled_below
    (supportedIndicator X hX hXfin) (norm_supportedIndicator_pos X hX hXpos hXfin)
    (by positivity : 0 ≤ maxWavenumber k ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi))) hrad_pos
  obtain ⟨hPDE, hFF, hSomm, hSum⟩ := hK_rec η₀ hη₀_bd
  exact ⟨η₀, K_multi, hη₀_ne, hη₀_pos, hK_left, hPDE, hFF, hSomm, hSum⟩

-- Discharges `hnorm` itself on super-Ewald (FUP) masks, where it holds, so the deprecated
-- carrier is used legitimately; the deprecation (atlas-lean PR #728) is about Ewald apertures.
set_option linter.deprecated false in
/-- **Constructive Non-Vacuous Two-View Blind-Cone Super-Ewald 3D Helmholtz Recovery Witness:**
For **EVERY** wavenumber pair `k : Fin 2 → ℝ` and **EVERY** illumination pair `θ : Fin 2 → ℝ³`,
letting `Y := twoViewBlindMask (maxWavenumber k)`:
1. Both per-view masks `Y 0` and `Y 1` are **unbounded** (each missing an entire half-space, so
   single-view FUP cannot apply to either view alone);
2. Their joint unobserved mask `jointMask Y = superEwaldMask3D (maxWavenumber k)` has positive
   volume and lies **100% strictly outside the Ewald diffraction spheres of BOTH views**
   (`∀ j, ∀ ζ ∈ jointMask Y, |k j| / π < ‖ζ‖`);
3. There exists an explicit positive-volume 3D scatterer `X ⊆ [-1, 1]³` admitting a
   `NonzeroMultiAngleHelmholtz3DWitness`: a **strictly nonzero** scatterer contrast `η₀ ≠ 0`
   solving the literal 3D outgoing Helmholtz Lippmann–Schwinger PDE, obeying exact outgoing 3D
   far-field limits AND the literal outgoing Sommerfeld radiation condition for **BOTH** views and
   **EVERY** unit direction `ω ∈ S²`, AND recovered **identically in closed form** by the `O(n²)`
   fused Inverse Born Series from its two-view nonlinear scattering data! -/
theorem exists_nonvacuous_twoView_blindCone_recovery (k : Fin 2 → ℝ) (θ : Fin 2 → R3) :
    let Y := twoViewBlindMask (maxWavenumber k)
    let hY := measurableSet_twoViewBlindMask (maxWavenumber k)
    ∃ (X : Set R3) (hX : MeasurableSet X) (hXcube : X ⊆ cube (-1) 1),
      0 < volume X ∧
      (∀ j : Fin 2, ∀ B : ℝ, ∃ ζ ∈ Y j, B < ‖ζ‖) ∧
      0 < volume (jointMask Y) ∧
      (∀ j : Fin 2, ∀ ζ ∈ jointMask Y, |k j| / Real.pi < ‖ζ‖) ∧
      NonzeroMultiAngleHelmholtz3DWitness k θ hX Y hY hXcube := by
  dsimp only
  set kM := maxWavenumber k
  set Y := twoViewBlindMask kM
  have hY := measurableSet_twoViewBlindMask kM
  obtain ⟨β, C, h₀, _, _, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) (1 / 4) (by norm_num)
  set h : ℝ := min (h₀ / 2) ((|kM| / Real.pi + 3)⁻¹ / 2)
  have hh_pos : 0 < h := lt_min (half_pos hh₀_pos) (half_pos (inv_pos.mpr (by positivity)))
  have hh_lt_h₀ : h < h₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hh₀_pos)
  have hh_lt_k : h < (|kM| / Real.pi + 3)⁻¹ :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (inv_pos.mpr (by positivity)))
  have hh_le1 : h / 8 ≤ 1 := by linarith [hh_lt_h₀, hh₀_le]
  set X : Set R3 := Metric.closedBall (0 : R3) (h / 8)
  have hX : MeasurableSet X := measurableSet_closedBall
  have hXcube : X ⊆ cube (-1) 1 := closedBall_zero_subset_cube hh_le1
  have hXpos : 0 < volume X := by
    rw [volume_closedBall_R3 _ (by positivity)]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hXfin : volume X ≠ ⊤ := measure_closedBall_lt_top.ne
  have hXpor : PorousOnBalls (1 / 4) h 1 X :=
    porousOnBalls_closedBall (by norm_num) hh_pos.le le_rfl (0 : R3)
  have hJ_eq : jointMask Y = superEwaldMask3D kM := jointMask_twoViewBlindMask kM
  have hYcube : jointMask Y ⊆ cube (-h⁻¹) h⁻¹ := by
    rw [hJ_eq]; exact superEwaldMask3D_subset_cube kM hh_pos hh_lt_k
  have hYpor : PorousOnLines (1 / 4) 1 h⁻¹ (jointMask Y) := by
    rw [hJ_eq]; exact porousOnLines_superEwaldMask3D kM h
  obtain ⟨hnorm, hCh_lt⟩ :=
    hFUP h X (jointMask Y) hX (measurableSet_jointMask Y hY) ⟨hh_pos, hh_lt_h₀⟩
      hXcube hXpor hYcube hYpor
  refine ⟨X, hX, hXcube, hXpos, twoViewBlindMask_unbounded kM, ?_, ?_,
    nonzeroMultiAngleHelmholtz3DWitness_of_jointContraction k θ hX Y hY hXcube hXpos hXfin
      hnorm hCh_lt⟩
  · rw [hJ_eq]; exact volume_superEwaldMask3D_pos kM
  · intro j ζ hζ
    rw [hJ_eq] at hζ
    have hgt := superEwaldMask3D_outside_ewaldBall kM hζ
    have hk_le : |k j| ≤ |kM| := by
      rw [abs_of_nonneg (maxWavenumber_nonneg k)]
      exact abs_le_maxWavenumber k j
    have hdiv : |k j| / Real.pi ≤ |kM| / Real.pi :=
      div_le_div_of_nonneg_right hk_le Real.pi_pos.le
    exact lt_of_le_of_lt hdiv hgt

end TwoViewBlindConeWitness

end MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
