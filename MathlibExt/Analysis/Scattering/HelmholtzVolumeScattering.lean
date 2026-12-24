/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

/-!
# Concrete 3D Outgoing Helmholtz Lippmann–Schwinger Volume Scattering & Super-Resolution

Bridge 4, Rung 4 (Concrete 3D Physical PDE Instantiation): anchors the closed-form super-resolved
nonlinear diffraction tomography framework (`InverseBornSeries`, `DiffractionTomographyConvergence`)
directly onto the **literal 3D outgoing Helmholtz volume-integral Lippmann–Schwinger equation**
`(Δ + k²(1 + η)) u = 0` on bounded measurable 3D scatterers `X ⊆ closedBall 0 R ⊂ ℝ³`:

$$u(x) = e^{i k \langle x, \theta \rangle} +
  k^2 \int_X \frac{e^{i k \|x - y\|}}{4\pi \|x - y\|} \, \eta(y) \, u(y)\,dy.$$

## Main results

1. **Exact 3D ball volume and outgoing Helmholtz Green's function (`volume_ball_R3`,
   `helmholtzGreen3D`, `lintegral_eNorm_sq_helmholtzGreen3D_ball`)**:
   - Proves `volume (ball x r) = ENNReal.ofReal (4 * π / 3 * r ^ 3)` on
     `ℝ³ = EuclideanSpace ℝ (Fin 3)`.
   - Proves the **exact layer-cake `L²` identity** for the 3D outgoing Helmholtz Green's kernel
     `G_k(z) = exp (i k ‖z‖) / (4 π ‖z‖)` on any ball `B(0, R)` (`R > 0`):
     `∫⁻ z in ball 0 R, ‖G_k(z)‖ₑ ^ 2 = ENNReal.ofReal (R / (4 * π))`.
   - Deduces the translation-invariant scatterer-domain bound
     `∫⁻ y in X, ‖G_k(x - y)‖ₑ ^ 2 ≤ ENNReal.ofReal (R / (2 * π))` for all `x ∈ X ⊆ closedBall 0 R`.
2. **Concrete 3D Helmholtz Volume-Integral Operator on `L²_X(ℝ³) × L^∞(X) → L^∞(X)`
   (`helmholtzVolumeBilin`, `norm_helmholtzVolumeBilin_le`)**:
   - Because `G_k(x - ·) ∈ L²(X)` uniformly in `x ∈ X`, choosing
     `(E, U) = (SupportedL2 X hX, L^∞(X))` produces a bounded bilinear volume-integral operator
     with explicit physical norm bound `‖V_{k, X}‖ ≤ k ^ 2 * √(R / (2 * π))` and **zero `L^∞`
     restriction on the scatterer contrast `η ∈ L²_X(ℝ³)`**.
3. **Concrete plane-wave illumination, nonlinear far-field diffraction identity, and Ewald-masked
   measurement operator (`incidentPlaneWave`, `helmholtzMaskedMeasBilin`,
   `helmholtzNonlinearFarField_eq_fourier`, `helmholtz3DSystem`)**:
   - Incident plane wave `u₀(x) = exp (i k ⟨x, θ⟩)` satisfies `‖u₀‖_∞ ≤ 1`.
   - Nonlinear frequency-masked measurement `M(η)(u) = P_{Yᶜ}(1_X · η · u · e^{-i k ⟨·, θ⟩})` has
     `‖M‖ ≤ 1`, realizes the exact 3D nonlinear far-field scattering amplitude
     `∫ x in X, exp (-i k ⟨x, ω⟩) η(x) u(x)` on the Fourier side at `(k / (2π)) • (ω - θ)`, and
     linearizes **identically** to `M(η)(u₀) = P_{Yᶜ} η`.
4. **Zero-abstract-hypothesis Closed-Form Super-Resolved 3D Nonlinear Helmholtz Diffraction
   Tomography (`helmholtz3D_closedForm_superResolution`)**:
   - Composes Pillar #6B (Cohen FUP) + Rung 3 (`papoulisGerchbergCLM`) + Rung 1
     (`InverseBornSeries`) directly onto `helmholtz3DSystem`: for every `ν`-porous 3D scatterer
     `X ⊆ [-1, 1]³` and `ν`-line-porous unobserved frequency mask `Y ⊆ [-h⁻¹, h⁻¹]³` at subcritical
     scale `h ∈ (0, h₀(ν))`, every `L²` scatterer contrast `η ∈ SupportedL2 X hX` satisfying the
     explicit physical threshold
     `k ^ 2 * √(√3 / (2 * π)) * ‖η‖₂ < sharpDataRadius ((1 - C * h ^ β)⁻¹) / 2`
     solves the literal 3D outgoing Helmholtz Lippmann–Schwinger volume-integral equation a.e. on
     `X` AND is recovered **exactly in closed form** by the `O(n²)` FUP-preconditioned Inverse
     Born Series from its nonlinear frequency-masked scattering data alone.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

/-- Three-dimensional Euclidean space `ℝ³ = EuclideanSpace ℝ (Fin 3)`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Bounded measurable wavefields `L^∞(X)` on a scatterer region `X ⊆ ℝ³`. -/
abbrev LInfR3 (X : Set R3) := Lp ℂ ∞ ((volume : Measure R3).restrict X)

/-! ### Section 1: Exact 3D ball volume and outgoing Helmholtz Green's kernel -/

section GreenKernel3D

/-- Exact volume of a Euclidean ball in `ℝ³`: `volume (ball x r) = (4 π / 3) r³` for `r ≥ 0`. -/
theorem volume_ball_R3 (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (4 * Real.pi / 3 * r ^ 3) := by
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  have hGamma : Real.Gamma (((3 : ℕ) : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    have h1 : (((3 : ℕ) : ℝ) / 2 + 1) = (3 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num)]
    have h2 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hconst : Real.sqrt Real.pi ^ 3 / Real.Gamma (((3 : ℕ) : ℝ) / 2 + 1) =
      4 * Real.pi / 3 := by
    rw [hGamma]
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hcube : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      rw [pow_succ, hsq]
    rw [hcube]
    field_simp [hsqrt_pos.ne']
  rw [hconst, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  congr 1
  ring

theorem volume_closedBall_R3 (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (4 * Real.pi / 3 * r ^ 3) := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_R3 x hr]

/-- **3D Outgoing Helmholtz Green's Function** `G_k(z) = exp (i k ‖z‖) / (4 π ‖z‖)`
(totalized to `0` at `z = 0`). -/
def helmholtzGreen3D (k : ℝ) (z : R3) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (‖z‖ : ℂ)) / ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)

theorem norm_helmholtzGreen3D (k : ℝ) (z : R3) :
    ‖helmholtzGreen3D k z‖ = (4 * Real.pi * ‖z‖)⁻¹ := by
  unfold helmholtzGreen3D
  rw [norm_div]
  have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * (‖z‖ : ℂ))‖ = 1 := by
    have harg : Complex.I * (k : ℂ) * (‖z‖ : ℂ) = ((k * ‖z‖ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hden : ‖((4 * Real.pi * ‖z‖ : ℝ) : ℂ)‖ = 4 * Real.pi * ‖z‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hexp, hden, one_div]

theorem measurable_helmholtzGreen3D (k : ℝ) : Measurable (helmholtzGreen3D k) := by
  unfold helmholtzGreen3D
  have hnorm : Measurable (fun z : R3 => (‖z‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp continuous_norm.measurable
  have hnum : Measurable (fun z : R3 => Complex.exp (Complex.I * (k : ℂ) * (‖z‖ : ℂ))) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul hnorm)
  have hden : Measurable (fun z : R3 => ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_const.mul continuous_norm.measurable)
  exact hnum.div hden

/-- **Exact Layer-Cake Identity for `‖z‖⁻²` on a 3D ball `B(0, R)` (`R > 0`):**
`∫⁻ z in ball 0 R, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) = ENNReal.ofReal (4 * π * R)`. -/
theorem lintegral_inv_norm_sq_ball_R3 {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in Metric.ball (0 : R3) R, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) =
      ENNReal.ofReal (4 * Real.pi * R) := by
  set μB : Measure R3 := (volume : Measure R3).restrict (Metric.ball (0 : R3) R)
  set f : R3 → ℝ := fun z => (‖z‖ ^ 2)⁻¹
  have hf_nn : 0 ≤ᵐ[μB] f := Eventually.of_forall fun z => by dsimp only [f]; positivity
  have hf_mble : AEMeasurable f μB :=
    ((continuous_norm.pow 2).measurable.inv).aemeasurable
  rw [lintegral_eq_lintegral_meas_lt μB hf_nn hf_mble]
  have hlevel : ∀ t : ℝ, 0 < t →
      μB {z : R3 | t < f z} =
        ENNReal.ofReal (4 * Real.pi / 3 * (min R (Real.sqrt t⁻¹)) ^ 3) := by
    intro t ht
    have hset_eq : {z : R3 | t < f z} ∩ Metric.ball (0 : R3) R =
        Metric.ball (0 : R3) (min R (Real.sqrt t⁻¹)) \ {(0 : R3)} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
        Set.mem_sdiff, Set.mem_singleton_iff, f]
      constructor
      · rintro ⟨hzf, hzR⟩
        have hz0 : z ≠ 0 := by
          rintro rfl
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            inv_zero] at hzf
          linarith
        have hnz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hsq_lt : ‖z‖ ^ 2 < t⁻¹ := by
          rw [lt_inv_comm₀ (sq_pos_of_pos hnz_pos) ht]
          exact hzf
        have hlt_sqrt : ‖z‖ < Real.sqrt t⁻¹ := by
          rw [← Real.sqrt_sq hnz_pos.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
        exact ⟨lt_min hzR hlt_sqrt, hz0⟩
      · rintro ⟨hzmin, hz0⟩
        have hnz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hzR : ‖z‖ < R := lt_of_lt_of_le hzmin (min_le_left _ _)
        have hzs : ‖z‖ < Real.sqrt t⁻¹ := lt_of_lt_of_le hzmin (min_le_right _ _)
        have hsq_lt : ‖z‖ ^ 2 < t⁻¹ := by
          calc ‖z‖ ^ 2 < Real.sqrt t⁻¹ ^ 2 := pow_lt_pow_left₀ hzs hnz_pos.le two_ne_zero
            _ = t⁻¹ := Real.sq_sqrt (inv_nonneg.mpr ht.le)
        have hzf : t < (‖z‖ ^ 2)⁻¹ := (lt_inv_comm₀ ht (sq_pos_of_pos hnz_pos)).mpr hsq_lt
        exact ⟨hzf, hzR⟩
    have hmeas_lt : MeasurableSet {z : R3 | t < f z} :=
      measurableSet_lt measurable_const ((continuous_norm.pow 2).measurable.inv)
    rw [Measure.restrict_apply hmeas_lt, hset_eq,
      measure_sdiff_null (measure_singleton (0 : R3))]
    exact volume_ball_R3 0 (le_min hR.le (Real.sqrt_nonneg _))
  have hcongr : (∫⁻ t in Set.Ioi (0 : ℝ), μB {z : R3 | t < f z}) =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (4 * Real.pi / 3 * (min R (Real.sqrt t⁻¹)) ^ 3) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    exact hlevel t ht
  rw [hcongr]
  set c : ℝ := (R ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (sq_pos_of_pos hR)
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) c ∪ Set.Ioi c :=
    (Set.Ioc_union_Ioi_eq_Ioi hc.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) c) (Set.Ioi c) := Set.Ioc_disjoint_Ioi_same
  rw [hunion, lintegral_union measurableSet_Ioi hdisj]
  have hpart1 : (∫⁻ t in Set.Ioc (0 : ℝ) c,
      ENNReal.ofReal (4 * Real.pi / 3 * (min R (Real.sqrt t⁻¹)) ^ 3)) =
      ENNReal.ofReal (4 * Real.pi / 3 * R) := by
    have heq1 : (∫⁻ t in Set.Ioc (0 : ℝ) c,
        ENNReal.ofReal (4 * Real.pi / 3 * (min R (Real.sqrt t⁻¹)) ^ 3)) =
        ∫⁻ _ in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hR_le : R ≤ Real.sqrt t⁻¹ := by
        have hsq : R ^ 2 ≤ t⁻¹ := (le_inv_comm₀ ht.1 (sq_pos_of_pos hR)).mp ht.2
        rw [← Real.sqrt_sq hR.le]
        exact Real.sqrt_le_sqrt hsq
      rw [min_eq_left hR_le]
    rw [heq1, setLIntegral_const, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi / 3 * R ^ 3)]
    congr 1
    dsimp only [c]
    field_simp [hR.ne']
  have hpart2 : (∫⁻ t in Set.Ioi c,
      ENNReal.ofReal (4 * Real.pi / 3 * (min R (Real.sqrt t⁻¹)) ^ 3)) =
      ENNReal.ofReal (8 * Real.pi / 3 * R) := by
    have heq2 : (∫⁻ t in Set.Ioi c,
        ENNReal.ofReal (4 * Real.pi / 3 * (min R (Real.sqrt t⁻¹)) ^ 3)) =
        ∫⁻ t in Set.Ioi c,
          ENNReal.ofReal (4 * Real.pi / 3) * ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht_pos : 0 < t := hc.trans ht
      have hlt_R : Real.sqrt t⁻¹ < R := by
        have hsq : t⁻¹ < R ^ 2 := (inv_lt_comm₀ ht_pos (sq_pos_of_pos hR)).mpr ht
        calc Real.sqrt t⁻¹ < Real.sqrt (R ^ 2) := Real.sqrt_lt_sqrt (inv_nonneg.mpr ht_pos.le) hsq
          _ = R := Real.sqrt_sq hR.le
      rw [min_eq_right hlt_R.le, ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi / 3)]
      congr 2
      rw [Real.sqrt_eq_rpow, Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      congr 1
      norm_num
    rw [heq2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hint : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Set.Ioi c) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hc
    have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi c)]
        (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (hc.trans ht).le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hc]
    have hpow : c ^ (-(3 / 2 : ℝ) + 1) = R := by
      dsimp only [c]
      rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (inv_nonneg.mpr (sq_nonneg R)), Real.inv_rpow (sq_nonneg R), inv_inv,
        ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
      norm_num
    rw [hpow, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi / 3)]
    congr 1
    ring
  rw [hpart1, hpart2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **Exact `L²` Norm of the 3D Outgoing Helmholtz Green's Kernel on `B(0, R)` (`R > 0`):**
`∫⁻ z in ball 0 R, ‖G_k(z)‖ₑ ^ 2 = ENNReal.ofReal (R / (4 * π))`. -/
theorem lintegral_eNorm_sq_helmholtzGreen3D_ball (k : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in Metric.ball (0 : R3) R, ‖helmholtzGreen3D k z‖ₑ ^ 2 =
      ENNReal.ofReal (R / (4 * Real.pi)) := by
  have heq : ∀ z : R3, ‖helmholtzGreen3D k z‖ₑ ^ 2 =
      ENNReal.ofReal ((16 * Real.pi ^ 2)⁻¹) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) := fun z => by
    rw [← ofReal_norm, norm_helmholtzGreen3D,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [inv_pow, mul_pow, mul_inv]
    ring
  simp_rw [heq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_norm_sq_ball_R3 hR,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

theorem lintegral_eNorm_sq_helmholtzGreen3D_closedBall (k : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in Metric.closedBall (0 : R3) R, ‖helmholtzGreen3D k z‖ₑ ^ 2 =
      ENNReal.ofReal (R / (4 * Real.pi)) := by
  have hdiff : volume (Metric.closedBall (0 : R3) R \ Metric.ball (0 : R3) R) = 0 := by
    rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]
  have hae : (Metric.closedBall (0 : R3) R : Set R3) =ᵐ[volume] Metric.ball (0 : R3) R := by
    rw [ae_eq_set]
    exact ⟨hdiff, by rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]⟩
  rw [Measure.restrict_congr_set hae]
  exact lintegral_eNorm_sq_helmholtzGreen3D_ball k hR

/-- **Translation-invariant 3D Helmholtz Green's kernel `L²` bound on any bounded measurable
scatterer `X ⊆ closedBall 0 R` (`R > 0`):** for EVERY `x ∈ X`,
`∫⁻ y in X, ‖G_k(x - y)‖ₑ ^ 2 ≤ ENNReal.ofReal (R / (2 * π))`. -/
theorem lintegral_eNorm_sq_helmholtzGreen3D_sub_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {x : R3} (hx : x ∈ X) :
    ∫⁻ y in X, ‖helmholtzGreen3D k (x - y)‖ₑ ^ 2 ≤
      ENNReal.ofReal (R / (2 * Real.pi)) := by
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hx
  calc ∫⁻ y in X, ‖helmholtzGreen3D k (x - y)‖ₑ ^ 2
      = ∫⁻ y : R3, X.indicator (fun y => ‖helmholtzGreen3D k (x - y)‖ₑ ^ 2) y :=
        (lintegral_indicator hX _).symm
    _ ≤ ∫⁻ y : R3, (Metric.closedBall (0 : R3) (2 * R)).indicator
          (fun z => ‖helmholtzGreen3D k z‖ₑ ^ 2) (x - y) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ X
        · have hyR : ‖y‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
          have hxy : x - y ∈ Metric.closedBall (0 : R3) (2 * R) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
              _ ≤ R + R := add_le_add hxR hyR
              _ = 2 * R := by ring
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
        · rw [Set.indicator_of_notMem hy]
          exact bot_le
    _ = ∫⁻ z : R3, (Metric.closedBall (0 : R3) (2 * R)).indicator
          (fun z => ‖helmholtzGreen3D k z‖ₑ ^ 2) z :=
        ((volume : Measure R3).measurePreserving_sub_left x).lintegral_comp_emb
          (MeasurableEquiv.subLeft x).measurableEmbedding _
    _ = ∫⁻ z in Metric.closedBall (0 : R3) (2 * R), ‖helmholtzGreen3D k z‖ₑ ^ 2 :=
        lintegral_indicator measurableSet_closedBall _
    _ = ENNReal.ofReal ((2 * R) / (4 * Real.pi)) :=
        lintegral_eNorm_sq_helmholtzGreen3D_closedBall k (by positivity)
    _ = ENNReal.ofReal (R / (2 * Real.pi)) := by congr 1; ring

end GreenKernel3D

/-! ### Section 2: Concrete 3D Helmholtz volume-integral operator `L²_X →L L^∞(X) →L L^∞(X)` -/

section HelmholtzVolumeOperator

theorem lintegral_eNorm_sq_mul_le {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    (∫⁻ y in X, ‖(η : L2R 3) y * u y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖ := by
  have hmeas_mul : AEStronglyMeasurable (fun y : R3 => u y * (η : L2R 3) y)
      ((volume : Measure R3).restrict X) :=
    (Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable (η : L2R 3)).restrict
  have heLp_eq : (∫⁻ y in X, ‖(η : L2R 3) y * u y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      eLpNorm (fun y : R3 => u y * (η : L2R 3) y) 2 ((volume : Measure R3).restrict X) := by
    have hcomm : (fun y : R3 => ‖(η : L2R 3) y * u y‖ₑ ^ (2 : ℝ)) =
        fun y : R3 => ‖u y * (η : L2R 3) y‖ₑ ^ (2 : ℝ) := by
      ext y; rw [mul_comm]
    rw [hcomm, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmeas_mul,
      eLpNorm'_eq_lintegral_eNorm]
    simp
  rw [heLp_eq]
  have htop := eLpNorm_le_eLpNorm_top_mul_eLpNorm (g := ((η : L2R 3) : R3 → ℂ)) 2
    (fun a b : ℂ => a * b) 1 continuous_mul (Lp.aestronglyMeasurable u)
    (Eventually.of_forall fun y => by simp)
  rw [ENNReal.coe_one, one_mul] at htop
  have hη_res : eLpNorm ((η : L2R 3) : R3 → ℂ) 2 ((volume : Measure R3).restrict X) ≤
      eLpNorm ((η : L2R 3) : R3 → ℂ) 2 volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have hu_eq : eLpNorm (u : R3 → ℂ) ∞ ((volume : Measure R3).restrict X) = ENNReal.ofReal ‖u‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_ne_top]
  have hη_eq : eLpNorm ((η : L2R 3) : R3 → ℂ) 2 volume = ENNReal.ofReal ‖η‖ := by
    change eLpNorm ((η : L2R 3) : R3 → ℂ) 2 volume = ENNReal.ofReal ‖(η : L2R 3)‖
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (η : L2R 3)).eLpNorm_ne_top]
  calc eLpNorm (fun y : R3 => u y * (η : L2R 3) y) 2 ((volume : Measure R3).restrict X)
      ≤ eLpNorm (u : R3 → ℂ) ∞ ((volume : Measure R3).restrict X) *
          eLpNorm ((η : L2R 3) : R3 → ℂ) 2 ((volume : Measure R3).restrict X) := htop
    _ ≤ eLpNorm (u : R3 → ℂ) ∞ ((volume : Measure R3).restrict X) *
          eLpNorm ((η : L2R 3) : R3 → ℂ) 2 volume := by
        gcongr
    _ = ENNReal.ofReal ‖u‖ * ENNReal.ofReal ‖η‖ := by rw [hu_eq, hη_eq]
    _ = ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖ := mul_comm _ _

/-- Pointwise 3D Helmholtz volume-integral potential:
`(helmholtzVolumeRaw k X η u) x = k² ∫_{y ∈ X} G_k(x - y) η(y) u(y) dy`. -/
def helmholtzVolumeRaw (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (x : R3) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) * ∫ y in X, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)

theorem integrable_helmholtzGreen_mul (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {x : R3} (hx : x ∈ X) :
    Integrable (fun y : R3 => helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y))
      ((volume : Measure R3).restrict X) ∧
    ‖∫ y in X, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ ≤
      Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hG_mble : Measurable (fun y : R3 => helmholtzGreen3D k (x - y)) :=
    (measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id)
  have hηu_mble : AEStronglyMeasurable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
  have hprod_mble : AEStronglyMeasurable
      (fun y : R3 => helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)) μX :=
    hG_mble.aestronglyMeasurable.mul hηu_mble
  have hHolder : ∫⁻ y, ‖helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX ≤
      ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
    have hmul_eq : (fun y : R3 => ‖helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ₑ) =
        (fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ) *
        (fun y : R3 => ‖(η : L2R 3) y * u y‖ₑ) := by
      ext y; simp
    rw [hmul_eq]
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
      hG_mble.eNorm.aemeasurable hηu_mble.eNorm
    have hG_sq : (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
      have hr2 : (fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ)) =
          fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℕ) := by
        ext y; exact ENNReal.rpow_two _
      rw [hr2]
      calc (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℕ) ∂μX) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (R / (2 * Real.pi))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow
              (lintegral_eNorm_sq_helmholtzGreen3D_sub_le k hX hR hXsub hx) (by norm_num)
        _ = ENNReal.ofReal ((R / (2 * Real.pi)) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
            rw [Real.sqrt_eq_rpow]
    have hηu_sq := lintegral_eNorm_sq_mul_le η u
    calc ∫⁻ y, ((fun y => ‖helmholtzGreen3D k (x - y)‖ₑ) *
          (fun y => ‖(η : L2R 3) y * u y‖ₑ)) y ∂μX
        ≤ (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖(η : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
      _ ≤ ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) *
            (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) :=
          mul_le_mul' hG_sq hηu_sq
      _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg η), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            mul_assoc]
  have hint : Integrable
      (fun y : R3 => helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)) μX :=
    ⟨hprod_mble, lt_of_le_of_lt hHolder ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  calc ‖∫ y in X, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖
      ≤ ∫ y in X, ‖helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ :=
        norm_integral_le_integral_norm _
    _ = (∫⁻ y, ‖helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX).toReal :=
        integral_norm_eq_lintegral_eNorm hprod_mble
    _ ≤ (ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder
    _ = Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ :=
        ENNReal.toReal_ofReal (by positivity)

theorem helmholtzVolumeRaw_norm_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {x : R3} (hx : x ∈ X) :
    ‖helmholtzVolumeRaw k η u x‖ ≤
      k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by
  unfold helmholtzVolumeRaw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  have hbd := (integrable_helmholtzGreen_mul k hR hXsub η u hx).2
  calc k ^ 2 * ‖∫ y in X, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖
      ≤ k ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hbd (sq_nonneg k)
    _ = k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by ring

theorem aestronglyMeasurable_helmholtzVolumeRaw (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    AEStronglyMeasurable (helmholtzVolumeRaw k η u) ((volume : Measure R3).restrict X) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hG_prod : Measurable (fun p : R3 × R3 => helmholtzGreen3D k (p.1 - p.2)) :=
    (measurable_helmholtzGreen3D k).comp (measurable_fst.sub measurable_snd)
  have hηu_prod : AEStronglyMeasurable (fun p : R3 × R3 => (η : L2R 3) p.2 * u p.2)
      (μX.prod μX) :=
    ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)).comp_snd
  have hint_mble : AEStronglyMeasurable
      (fun x : R3 => ∫ y, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y) ∂μX) μX :=
    (hG_prod.aestronglyMeasurable.mul hηu_prod).integral_prod_right'
  exact aestronglyMeasurable_const.mul hint_mble

theorem memLp_helmholtzVolumeRaw (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    MemLp (helmholtzVolumeRaw k η u) ∞ ((volume : Measure R3).restrict X) := by
  have hmeas := aestronglyMeasurable_helmholtzVolumeRaw k η u
  have hae : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      ‖helmholtzVolumeRaw k η u x‖ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by
    filter_upwards [ae_restrict_mem hX] with x hx
    exact helmholtzVolumeRaw_norm_le k hR hXsub η u hx
  have hle : eLpNorm (helmholtzVolumeRaw k η u) ∞ ((volume : Measure R3).restrict X) ≤
      ENNReal.ofReal (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
    rw [eLpNorm_exponent_top hmeas]
    exact eLpNormEssSup_le_of_ae_bound hae
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- **Concrete 3D Helmholtz volume-integral operator `V_{k, X}(η) : L^∞(X) →L[ℂ] L^∞(X)`**
for a fixed `L²` scatterer contrast `η ∈ SupportedL2 X hX`. -/
def helmholtzVolumeOp (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) : LInfR3 X →L[ℂ] LInfR3 X :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_helmholtzVolumeRaw k hR hXsub η u).toLp (helmholtzVolumeRaw k η u)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(memLp_helmholtzVolumeRaw k hR hXsub η (u + v)).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_helmholtzVolumeRaw k hR hXsub η u).toLp (helmholtzVolumeRaw k η u))
            ((memLp_helmholtzVolumeRaw k hR hXsub η v).toLp (helmholtzVolumeRaw k η v)),
          (memLp_helmholtzVolumeRaw k hR hXsub η u).coeFn_toLp,
          (memLp_helmholtzVolumeRaw k hR hXsub η v).coeFn_toLp,
          ae_restrict_mem hX] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold helmholtzVolumeRaw
        have hcongr : (fun y : R3 => helmholtzGreen3D k (x - y) * ((η : L2R 3) y * (u + v) y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 =>
              helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y) +
              helmholtzGreen3D k (x - y) * ((η : L2R 3) y * v y) := by
          filter_upwards [Lp.coeFn_add u v] with y hy
          rw [hy, Pi.add_apply]; ring
        rw [integral_congr_ae hcongr,
          integral_add (integrable_helmholtzGreen_mul k hR hXsub η u hx).1
            (integrable_helmholtzGreen_mul k hR hXsub η v hx).1, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_helmholtzVolumeRaw k hR hXsub η (c • u)).coeFn_toLp,
          Lp.coeFn_smul c
            ((memLp_helmholtzVolumeRaw k hR hXsub η u).toLp (helmholtzVolumeRaw k η u)),
          (memLp_helmholtzVolumeRaw k hR hXsub η u).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        unfold helmholtzVolumeRaw
        have hcongr : (fun y : R3 => helmholtzGreen3D k (x - y) * ((η : L2R 3) y * (c • u) y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => c * (helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)) := by
          filter_upwards [Lp.coeFn_smul c u] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul, smul_eq_mul]; ring }
    (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖)
    fun u => by
      change ‖(memLp_helmholtzVolumeRaw k hR hXsub η u).toLp (helmholtzVolumeRaw k η u)‖ ≤ _
      rw [Lp.norm_toLp, eLpNorm_exponent_top (aestronglyMeasurable_helmholtzVolumeRaw k η u)]
      have hae : ∀ᵐ x ∂((volume : Measure R3).restrict X),
          ‖helmholtzVolumeRaw k η u x‖ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by
        filter_upwards [ae_restrict_mem hX] with x hx
        exact helmholtzVolumeRaw_norm_le k hR hXsub η u hx
      have hle := eLpNormEssSup_le_of_ae_bound hae
      calc (eLpNormEssSup (helmholtzVolumeRaw k η u) ((volume : Measure R3).restrict X)).toReal
          ≤ (ENNReal.ofReal (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ :=
            ENNReal.toReal_ofReal (by positivity)

theorem helmholtzVolumeOp_coeFn (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    (helmholtzVolumeOp k hX hR hXsub η u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      helmholtzVolumeRaw k η u := by
  simp only [helmholtzVolumeOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_helmholtzVolumeRaw k hR hXsub η u).coeFn_toLp

theorem norm_helmholtzVolumeOp_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) :
    ‖helmholtzVolumeOp k hX hR hXsub η‖ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **Concrete 3D Helmholtz bilinear multiple-scattering propagator**
`helmholtzVolumeBilin : SupportedL2 X hX →L[ℂ] LInfR3 X →L[ℂ] LInfR3 X`
mapping `(η, u) ↦ (x ↦ k² ∫_{y ∈ X} G_k(x - y) η(y) u(y) dy)`, with explicit physical operator
norm bound `≤ k² √(R / (2π))`. -/
def helmholtzVolumeBilin (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    SupportedL2 X hX →L[ℂ] LInfR3 X →L[ℂ] LInfR3 X :=
  LinearMap.mkContinuous
    { toFun := helmholtzVolumeOp k hX hR hXsub
      map_add' := fun η₁ η₂ => by
        ext1 u
        apply Lp.ext
        rw [add_apply]
        filter_upwards [helmholtzVolumeOp_coeFn k hX hR hXsub (η₁ + η₂) u,
          Lp.coeFn_add (helmholtzVolumeOp k hX hR hXsub η₁ u)
            (helmholtzVolumeOp k hX hR hXsub η₂ u),
          helmholtzVolumeOp_coeFn k hX hR hXsub η₁ u,
          helmholtzVolumeOp_coeFn k hX hR hXsub η₂ u,
          ae_restrict_mem hX] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold helmholtzVolumeRaw
        have hcongr : (fun y : R3 =>
              helmholtzGreen3D k (x - y) * (((η₁ + η₂ : SupportedL2 X hX) : L2R 3) y * u y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 =>
              helmholtzGreen3D k (x - y) * ((η₁ : L2R 3) y * u y) +
              helmholtzGreen3D k (x - y) * ((η₂ : L2R 3) y * u y) := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (η₁ : L2R 3) (η₂ : L2R 3))] with y hy
          change helmholtzGreen3D k (x - y) * (((η₁ : L2R 3) + (η₂ : L2R 3)) y * u y) = _
          rw [hy, Pi.add_apply]; ring
        rw [integral_congr_ae hcongr,
          integral_add (integrable_helmholtzGreen_mul k hR hXsub η₁ u hx).1
            (integrable_helmholtzGreen_mul k hR hXsub η₂ u hx).1, mul_add]
      map_smul' := fun c η => by
        ext1 u
        apply Lp.ext
        simp only [RingHom.id_apply, smul_apply]
        filter_upwards [helmholtzVolumeOp_coeFn k hX hR hXsub (c • η) u,
          Lp.coeFn_smul c (helmholtzVolumeOp k hX hR hXsub η u),
          helmholtzVolumeOp_coeFn k hX hR hXsub η u] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        unfold helmholtzVolumeRaw
        have hcongr : (fun y : R3 =>
              helmholtzGreen3D k (x - y) * (((c • η : SupportedL2 X hX) : L2R 3) y * u y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => c * (helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)) := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (η : L2R 3))] with y hy
          change helmholtzGreen3D k (x - y) * ((c • (η : L2R 3)) y * u y) = _
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul, smul_eq_mul]; ring }
    (k ^ 2 * Real.sqrt (R / (2 * Real.pi)))
    fun η => norm_helmholtzVolumeOp_le k hX hR hXsub η

theorem helmholtzVolumeBilin_apply (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) :
    helmholtzVolumeBilin k hX hR hXsub η = helmholtzVolumeOp k hX hR hXsub η := by
  simp only [helmholtzVolumeBilin, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

theorem norm_helmholtzVolumeBilin_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    ‖helmholtzVolumeBilin k hX hR hXsub‖ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end HelmholtzVolumeOperator

/-! ### Section 3: Plane-wave illumination, Ewald-masked far-field data & 3D Helmholtz system -/

section HelmholtzDiffractionSystem

/-- Pointwise incident plane wave `x ↦ exp (i k ⟨x, θ⟩)` on `ℝ³`. -/
def planeWaveFun (k : ℝ) (θ : R3) (x : R3) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ))

theorem norm_planeWaveFun (k : ℝ) (θ x : R3) : ‖planeWaveFun k θ x‖ = 1 := by
  unfold planeWaveFun
  have harg : Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ) = ((k * ⟪x, θ⟫ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem continuous_planeWaveFun (k : ℝ) (θ : R3) : Continuous (planeWaveFun k θ) := by
  unfold planeWaveFun
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))

theorem memLp_planeWaveFun (k : ℝ) (θ : R3) (X : Set R3) :
    MemLp (planeWaveFun k θ) ∞ ((volume : Measure R3).restrict X) := by
  have hmeas : AEStronglyMeasurable (planeWaveFun k θ) ((volume : Measure R3).restrict X) :=
    (continuous_planeWaveFun k θ).aestronglyMeasurable
  rw [MemLp, eLpNorm_exponent_top hmeas]
  refine lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound (C := 1)
    (Eventually.of_forall fun x => (norm_planeWaveFun k θ x).le)) ENNReal.ofReal_lt_top

/-- **Incident 3D plane wave** `u₀(x) = exp (i k ⟨x, θ⟩)` in `L^∞(X)` with `‖u₀‖_∞ ≤ 1`. -/
def incidentPlaneWave (k : ℝ) (θ : R3) (X : Set R3) : LInfR3 X :=
  (memLp_planeWaveFun k θ X).toLp (planeWaveFun k θ)

theorem incidentPlaneWave_coeFn (k : ℝ) (θ : R3) (X : Set R3) :
    (incidentPlaneWave k θ X : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] planeWaveFun k θ :=
  (memLp_planeWaveFun k θ X).coeFn_toLp

theorem norm_incidentPlaneWave_le_one (k : ℝ) (θ : R3) (X : Set R3) :
    ‖incidentPlaneWave k θ X‖ ≤ 1 := by
  rw [incidentPlaneWave, Lp.norm_toLp,
    eLpNorm_exponent_top (continuous_planeWaveFun k θ).aestronglyMeasurable]
  have hle := eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure R3).restrict X) (C := 1)
    (Eventually.of_forall fun x => (norm_planeWaveFun k θ x).le)
  calc (eLpNormEssSup (planeWaveFun k θ) ((volume : Measure R3).restrict X)).toReal
      ≤ (ENNReal.ofReal 1).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = 1 := by simp

/-- Demodulated scattered source density `x ↦ 1_X(x) η(x) u(x) exp (-i k ⟨x, θ⟩)` on `ℝ³`. -/
def scatteredSourceFun (k : ℝ) (θ : R3) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) : R3 → ℂ :=
  X.indicator fun x => (η : L2R 3) x * u x * planeWaveFun (-k) θ x

/-- **Exact 3D Nonlinear Far-Field Scattering Amplitude Identity:**
For every observation direction `ω ∈ ℝ³`, the Fourier transform of the demodulated scattered source
`scatteredSourceFun k θ η u` at momentum transfer `(k / (2π)) • (ω - θ)` equals the literal 3D
nonlinear far-field integral `∫ x in X, exp (-i k ⟨x, ω⟩) * (η(x) * u(x))`. -/
theorem helmholtzNonlinearFarField_eq_fourier (k : ℝ) (θ ω : R3) {X : Set R3}
    {hX : MeasurableSet X} (η : SupportedL2 X hX) (u : LInfR3 X) :
    𝓕 (scatteredSourceFun k θ η u) ((k / (2 * Real.pi)) • (ω - θ)) =
      ∫ x in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪x, ω⟫ : ℂ))) *
        ((η : L2R 3) x * u x) := by
  rw [Real.fourier_eq, ← integral_indicator hX]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ X
  · simp only [scatteredSourceFun, Set.indicator_of_mem hx, planeWaveFun,
      Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, real_inner_smul_right]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp1 : Complex.exp (↑(2 * Real.pi * -((k / (2 * Real.pi)) * ⟪x, ω - θ⟫)) * Complex.I) =
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪x, ω - θ⟫ : ℂ))) := by
      congr 1; push_cast; field_simp [hpi]
    rw [hexp1, ← mul_assoc, mul_comm (Complex.exp _) ((η : L2R 3) x * u x), mul_assoc,
      ← Complex.exp_add, mul_comm ((η : L2R 3) x * u x)]
    congr 2
    rw [inner_sub_right]
    push_cast
    ring
  · simp [scatteredSourceFun, Set.indicator_of_notMem hx]

theorem eLpNorm_scatteredSourceFun_le (k : ℝ) (θ : R3) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    eLpNorm (scatteredSourceFun k θ η u) 2 volume ≤
      ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖ := by
  unfold scatteredSourceFun
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet]
  have hmeas_dem : AEStronglyMeasurable
      (fun x : R3 => (η : L2R 3) x * u x * planeWaveFun (-k) θ x)
      ((volume : Measure R3).restrict X) :=
    ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)).mul
      (continuous_planeWaveFun (-k) θ).aestronglyMeasurable
  have hmeas_mul : AEStronglyMeasurable (fun x : R3 => u x * (η : L2R 3) x)
      ((volume : Measure R3).restrict X) :=
    (Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable (η : L2R 3)).restrict
  have heq : eLpNorm (fun x : R3 => (η : L2R 3) x * u x * planeWaveFun (-k) θ x) 2
        ((volume : Measure R3).restrict X) =
      eLpNorm (fun x : R3 => u x * (η : L2R 3) x) 2 ((volume : Measure R3).restrict X) := by
    refine eLpNorm_congr_eNorm_ae hmeas_dem hmeas_mul (Eventually.of_forall fun x => ?_)
    rw [← ofReal_norm, ← ofReal_norm, norm_mul,
      norm_planeWaveFun, mul_one, mul_comm ((η : L2R 3) x)]
  rw [heq]
  have htop := eLpNorm_le_eLpNorm_top_mul_eLpNorm (g := ((η : L2R 3) : R3 → ℂ)) 2
    (fun a b : ℂ => a * b) 1 continuous_mul (Lp.aestronglyMeasurable u)
    (Eventually.of_forall fun y => by simp)
  rw [ENNReal.coe_one, one_mul] at htop
  have hη_res : eLpNorm ((η : L2R 3) : R3 → ℂ) 2 ((volume : Measure R3).restrict X) ≤
      eLpNorm ((η : L2R 3) : R3 → ℂ) 2 volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have hu_eq : eLpNorm (u : R3 → ℂ) ∞ ((volume : Measure R3).restrict X) = ENNReal.ofReal ‖u‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_ne_top]
  have hη_eq : eLpNorm ((η : L2R 3) : R3 → ℂ) 2 volume = ENNReal.ofReal ‖η‖ := by
    change eLpNorm ((η : L2R 3) : R3 → ℂ) 2 volume = ENNReal.ofReal ‖(η : L2R 3)‖
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (η : L2R 3)).eLpNorm_ne_top]
  calc eLpNorm (fun x : R3 => u x * (η : L2R 3) x) 2 ((volume : Measure R3).restrict X)
      ≤ eLpNorm (u : R3 → ℂ) ∞ ((volume : Measure R3).restrict X) *
          eLpNorm ((η : L2R 3) : R3 → ℂ) 2 ((volume : Measure R3).restrict X) := htop
    _ ≤ eLpNorm (u : R3 → ℂ) ∞ ((volume : Measure R3).restrict X) *
          eLpNorm ((η : L2R 3) : R3 → ℂ) 2 volume := by gcongr
    _ = ENNReal.ofReal ‖u‖ * ENNReal.ofReal ‖η‖ := by rw [hu_eq, hη_eq]
    _ = ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖ := mul_comm _ _

theorem memLp_scatteredSourceFun (k : ℝ) (θ : R3) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    MemLp (scatteredSourceFun k θ η u) 2 volume :=
  lt_of_le_of_lt (eLpNorm_scatteredSourceFun_le k θ η u)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Demodulated scattered-source bilinear map `SupportedL2 X →L L^∞(X) →L L²(ℝ³)`. -/
def scatteredSourceOp (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    (η : SupportedL2 X hX) : LInfR3 X →L[ℂ] L2R 3 :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_scatteredSourceFun k θ η u).toLp (scatteredSourceFun k θ η u)
      map_add' := fun u v => by
        apply Lp.ext
        have hres : (fun x : R3 => (u + v) x) =ᵐ[(volume : Measure R3).restrict X]
            fun x => u x + v x := Lp.coeFn_add u v
        have hvol : ∀ᵐ x ∂(volume : Measure R3), x ∈ X → (u + v) x = u x + v x :=
          (ae_restrict_iff' hX).mp hres
        filter_upwards [(memLp_scatteredSourceFun k θ η (u + v)).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_scatteredSourceFun k θ η u).toLp (scatteredSourceFun k θ η u))
            ((memLp_scatteredSourceFun k θ η v).toLp (scatteredSourceFun k θ η v)),
          (memLp_scatteredSourceFun k θ η u).coeFn_toLp,
          (memLp_scatteredSourceFun k θ η v).coeFn_toLp, hvol] with x h1 h2 h3 h4 huv
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ X
        · simp only [scatteredSourceFun, Set.indicator_of_mem hx, huv hx]; ring
        · simp [scatteredSourceFun, Set.indicator_of_notMem hx]
      map_smul' := fun c u => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        have hvol : ∀ᵐ x ∂(volume : Measure R3), x ∈ X → (c • u) x = c * u x :=
          (ae_restrict_iff' hX).mp (Lp.coeFn_smul c u)
        filter_upwards [(memLp_scatteredSourceFun k θ η (c • u)).coeFn_toLp,
          Lp.coeFn_smul c
            ((memLp_scatteredSourceFun k θ η u).toLp (scatteredSourceFun k θ η u)),
          (memLp_scatteredSourceFun k θ η u).coeFn_toLp, hvol] with x h1 h2 h3 hcu
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
        by_cases hx : x ∈ X
        · simp only [scatteredSourceFun, Set.indicator_of_mem hx, hcu hx]; ring
        · simp [scatteredSourceFun, Set.indicator_of_notMem hx] }
    ‖η‖
    fun u => by
      change ‖(memLp_scatteredSourceFun k θ η u).toLp (scatteredSourceFun k θ η u)‖ ≤ _
      rw [Lp.norm_toLp]
      have hfin : ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      calc (eLpNorm (scatteredSourceFun k θ η u) 2 volume).toReal
          ≤ (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖).toReal :=
            ENNReal.toReal_mono hfin (eLpNorm_scatteredSourceFun_le k θ η u)
        _ = ‖η‖ * ‖u‖ := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg η),
              ENNReal.toReal_ofReal (norm_nonneg u)]

theorem scatteredSourceOp_coeFn (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    (scatteredSourceOp k θ hX η u : R3 → ℂ) =ᵐ[volume] scatteredSourceFun k θ η u := by
  simp only [scatteredSourceOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_scatteredSourceFun k θ η u).coeFn_toLp

theorem norm_scatteredSourceOp_le (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    (η : SupportedL2 X hX) : ‖scatteredSourceOp k θ hX η‖ ≤ ‖η‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg η) _

theorem scatteredSourceOp_incidentPlaneWave (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    (η : SupportedL2 X hX) :
    scatteredSourceOp k θ hX η (incidentPlaneWave k θ X) = (η : L2R 3) := by
  apply Lp.ext
  have hu0 : ∀ᵐ x ∂(volume : Measure R3),
      x ∈ X → incidentPlaneWave k θ X x = planeWaveFun k θ x :=
    (ae_restrict_iff' hX).mp (incidentPlaneWave_coeFn k θ X)
  have hPη : ((η : L2R 3) : R3 → ℂ) =ᵐ[volume] X.indicator ((η : L2R 3) : R3 → ℂ) := by
    have hsp := spatialProj_apply_of_mem_supportedL2 X hX η
    conv_lhs => rw [← hsp]
    exact spatialProj_coeFn X hX (η : L2R 3)
  filter_upwards [scatteredSourceOp_coeFn k θ hX η (incidentPlaneWave k θ X), hu0, hPη]
    with x h1 h2 h3
  rw [h1, h3]
  by_cases hx : x ∈ X
  · simp only [scatteredSourceFun, Set.indicator_of_mem hx, h2 hx, planeWaveFun, mul_assoc,
      ← Complex.exp_add]
    have hzero : Complex.I * ((k : ℂ) * (⟪x, θ⟫ : ℂ)) +
        Complex.I * (((-k : ℝ) : ℂ) * (⟪x, θ⟫ : ℂ)) = 0 := by push_cast; ring
    rw [hzero, Complex.exp_zero, mul_one]
  · simp [scatteredSourceFun, Set.indicator_of_notMem hx]

/-- **Concrete Nonlinear Frequency-Masked 3D Helmholtz Measurement Operator:**
`M(η)(u) = P_{Yᶜ} (1_X · η · u · e^{-i k ⟨·, θ⟩}) : SupportedL2 X →L[ℂ] L^∞(X) →L[ℂ] L²(ℝ³)`.
Has norm `≤ 1` and linearizes identically to `M(η)(u₀) = P_{Yᶜ} η`. -/
def helmholtzMaskedMeasBilin (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    SupportedL2 X hX →L[ℂ] LInfR3 X →L[ℂ] L2R 3 :=
  LinearMap.mkContinuous
    { toFun := fun η => (spectralProj Yᶜ hY.compl).comp (scatteredSourceOp k θ hX η)
      map_add' := fun η₁ η₂ => by
        ext1 u
        simp only [ContinuousLinearMap.comp_apply, add_apply]
        rw [← map_add (spectralProj Yᶜ hY.compl)]
        congr 1
        apply Lp.ext
        filter_upwards [scatteredSourceOp_coeFn k θ hX (η₁ + η₂) u,
          Lp.coeFn_add (scatteredSourceOp k θ hX η₁ u) (scatteredSourceOp k θ hX η₂ u),
          scatteredSourceOp_coeFn k θ hX η₁ u, scatteredSourceOp_coeFn k θ hX η₂ u,
          Lp.coeFn_add (η₁ : L2R 3) (η₂ : L2R 3)] with x h1 h2 h3 h4 hη
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ X
        · simp only [scatteredSourceFun, Set.indicator_of_mem hx]
          change ((η₁ : L2R 3) + (η₂ : L2R 3)) x * u x * planeWaveFun (-k) θ x = _
          rw [hη, Pi.add_apply]; ring
        · simp [scatteredSourceFun, Set.indicator_of_notMem hx]
      map_smul' := fun c η => by
        ext1 u
        simp only [RingHom.id_apply, ContinuousLinearMap.comp_apply, smul_apply]
        rw [← map_smul (spectralProj Yᶜ hY.compl)]
        congr 1
        apply Lp.ext
        filter_upwards [scatteredSourceOp_coeFn k θ hX (c • η) u,
          Lp.coeFn_smul c (scatteredSourceOp k θ hX η u),
          scatteredSourceOp_coeFn k θ hX η u,
          Lp.coeFn_smul c (η : L2R 3)] with x h1 h2 h3 hη
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
        by_cases hx : x ∈ X
        · simp only [scatteredSourceFun, Set.indicator_of_mem hx]
          change (c • (η : L2R 3)) x * u x * planeWaveFun (-k) θ x = _
          rw [hη, Pi.smul_apply, smul_eq_mul]; ring
        · simp [scatteredSourceFun, Set.indicator_of_notMem hx] }
    1
    fun η => by
      change ‖(spectralProj Yᶜ hY.compl).comp (scatteredSourceOp k θ hX η)‖ ≤ 1 * ‖η‖
      rw [one_mul]
      calc ‖(spectralProj Yᶜ hY.compl).comp (scatteredSourceOp k θ hX η)‖
          ≤ ‖spectralProj Yᶜ hY.compl‖ * ‖scatteredSourceOp k θ hX η‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖η‖ :=
            mul_le_mul (norm_spectralProj_le_one Yᶜ hY.compl)
              (norm_scatteredSourceOp_le k θ hX η) (norm_nonneg _) zero_le_one
        _ = ‖η‖ := one_mul _

theorem norm_helmholtzMaskedMeasBilin_le_one (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    ‖helmholtzMaskedMeasBilin k θ hX hY‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem helmholtzMaskedMeasBilin_incidentPlaneWave (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (η : SupportedL2 X hX) :
    helmholtzMaskedMeasBilin k θ hX hY η (incidentPlaneWave k θ X) =
      spectralProj Yᶜ hY.compl (η : L2R 3) := by
  simp only [helmholtzMaskedMeasBilin, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousLinearMap.comp_apply, scatteredSourceOp_incidentPlaneWave]

/-- **Concrete 3D Outgoing Helmholtz Lippmann–Schwinger Scattering System** on a bounded measurable
3D scatterer `X ⊆ closedBall 0 R` (`R > 0`) with incident plane wave `exp (i k ⟨x, θ⟩)` and
unobserved frequency mask `Y`. -/
def helmholtz3DSystem (k : ℝ) (θ : R3) {X Y : Set R3} (hX : MeasurableSet X)
    (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (LInfR3 X) (L2R 3) where
  G := helmholtzVolumeBilin k hX hR hXsub
  M := helmholtzMaskedMeasBilin k θ hX hY
  u₀ := incidentPlaneWave k θ X

/-- Any subset of the 3D unit cube `[-1, 1]³` lies inside `closedBall 0 √3`. -/
theorem cube_subset_closedBall_sqrt3 {X : Set R3} (hXcube : X ⊆ cube (-1) 1) :
    X ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3) := by
  intro x hx
  have hmem := hXcube hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord : ∀ i : Fin 3, x i ^ 2 ≤ 1 := fun i => by
    have hi : x i ∈ Set.Icc (-1 : ℝ) 1 := hmem i (Set.mem_univ i)
    nlinarith [hi.1, hi.2]
  have hsq : ‖x‖ ^ 2 ≤ 3 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 3, ‖x i‖ ^ 2
        = ∑ i : Fin 3, x i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => hcoord i
      _ = 3 := by norm_num
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hsq

/-- **Closed-Form Super-Resolved 3D Helmholtz Recovery from Spatial-Spectral Contraction:**
Given any bounded measurable 3D scatterer `X ⊆ closedBall 0 R` (`R > 0`) and frequency mask `Y`
satisfying `‖P_X P_Y‖ ≤ α < 1`, the concrete 3D outgoing Helmholtz system `helmholtz3DSystem` admits
a closed-form Papoulis–Gerchberg left inverse `K_SR` with `‖K_SR‖ ≤ (1 - α)⁻¹` such that every
`η ∈ SupportedL2 X hX` below the explicit physical threshold solves the literal 3D Lippmann–
Schwinger volume-integral equation a.e. on `X` AND is recovered identically by the `O(n²)`
closed-form Inverse Born Series. -/
theorem helmholtz3D_closedForm_of_contraction (k : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α : ℝ}
    (hnorm : ‖(spatialProj X hX).comp (spectralProj Y hY)‖ ≤ α) (hα : α < 1) :
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    ∃ K_SR : L2R 3 →L[ℂ] SupportedL2 X hX,
      ‖K_SR‖ ≤ (1 - α)⁻¹ ∧
      (∀ η : SupportedL2 X hX, K_SR (S.firstBorn η) = η) ∧
      (∀ η : SupportedL2 X hX,
        k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ < sharpDataRadius ((1 - α)⁻¹) / 2 →
        ((S.totalField η : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
          fun x => planeWaveFun k θ x +
            ((k ^ 2 : ℝ) : ℂ) *
              ∫ y in X, helmholtzGreen3D k (x - y) *
                ((η : L2R 3) y * (S.totalField η) y)) ∧
        HasSum (S.invBornTerm K_SR (S.forwardMap η)) η) := by
  dsimp only
  set S := helmholtz3DSystem k θ hX hY hR hXsub
  have hfirst : ∀ η : SupportedL2 X hX, S.firstBorn η = spectralProj Yᶜ hY.compl (η : L2R 3) :=
    fun η => helmholtzMaskedMeasBilin_incidentPlaneWave k θ hX hY η
  obtain ⟨K_SR, hK_norm, hK_left, hK_rec, _, _⟩ :=
    nonlinear_diffraction_tomography_of_contraction hX hY hnorm hα S hfirst
  refine ⟨K_SR, hK_norm, hK_left, fun η hη => ?_⟩
  have h1m_pos : 0 < 1 - α := sub_pos.mpr hα
  have hG_le : ‖S.G‖ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
    norm_helmholtzVolumeBilin_le k hX hR hXsub
  have hM_le : ‖S.M‖ ≤ 1 := norm_helmholtzMaskedMeasBilin_le_one k θ hX hY
  have hu_le : ‖S.u₀‖ ≤ 1 := norm_incidentPlaneWave_le_one k θ X
  have hr_le : (1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖ ≤ (1 - α)⁻¹ := by
    have hMu : ‖S.M‖ * ‖S.u₀‖ ≤ 1 := by
      calc ‖S.M‖ * ‖S.u₀‖ ≤ 1 * 1 :=
            mul_le_mul hM_le hu_le (norm_nonneg S.u₀) zero_le_one
        _ = 1 := one_mul 1
    calc (1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖
        = (1 - α)⁻¹ * (‖S.M‖ * ‖S.u₀‖) := by ring
      _ ≤ (1 - α)⁻¹ * 1 := mul_le_mul_of_nonneg_left hMu (inv_nonneg.mpr h1m_pos.le)
      _ = (1 - α)⁻¹ := mul_one _
  have hrad_le : sharpDataRadius ((1 - α)⁻¹) ≤
      sharpDataRadius ((1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖) :=
    sharpDataRadius_anti
      (mul_nonneg (mul_nonneg (inv_nonneg.mpr h1m_pos.le) (norm_nonneg S.M)) (norm_nonneg S.u₀))
      hr_le
  have hGη : ‖S.G‖ * ‖η‖ < sharpDataRadius ((1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖) / 2 := by
    calc ‖S.G‖ * ‖η‖
        ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ :=
          mul_le_mul_of_nonneg_right hG_le (norm_nonneg η)
      _ < sharpDataRadius ((1 - α)⁻¹) / 2 := hη
      _ ≤ sharpDataRadius ((1 - α)⁻¹ * ‖S.M‖ * ‖S.u₀‖) / 2 :=
          div_le_div_of_nonneg_right hrad_le zero_le_two
  have hGη_lt1 : ‖S.G‖ * ‖η‖ < 1 := by
    have hsr_le1 : sharpDataRadius ((1 - α)⁻¹) ≤ 1 := by
      have hpos : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr h1m_pos.le
      calc sharpDataRadius ((1 - α)⁻¹)
          ≤ sharpDataRadius 0 := sharpDataRadius_anti le_rfl hpos
        _ = 1 := by simp [sharpDataRadius]
    have hlt := mul_le_mul_of_nonneg_right hG_le (norm_nonneg η) |>.trans_lt hη
    linarith
  refine ⟨?_, hK_rec η hGη⟩
  have hLS : S.totalField η = S.u₀ + S.G η (S.totalField η) :=
    S.lippmannSchwinger_eq hGη_lt1
  have hGapp : S.G η (S.totalField η) = helmholtzVolumeOp k hX hR hXsub η (S.totalField η) :=
    congrArg (fun L => L (S.totalField η)) (helmholtzVolumeBilin_apply k hX hR hXsub η)
  have hLS' : S.totalField η =
      incidentPlaneWave k θ X + helmholtzVolumeOp k hX hR hXsub η (S.totalField η) := by
    rw [← hGapp]; exact hLS
  conv_lhs => rw [hLS']
  filter_upwards [Lp.coeFn_add (incidentPlaneWave k θ X)
      (helmholtzVolumeOp k hX hR hXsub η (S.totalField η)),
    incidentPlaneWave_coeFn k θ X,
    helmholtzVolumeOp_coeFn k hX hR hXsub η (S.totalField η)] with x hx1 hx2 hx3
  rw [hx1, Pi.add_apply, hx2, hx3]
  rfl

/-- **Zero-Abstract-Hypothesis Closed-Form Super-Resolved 3D Nonlinear Helmholtz Diffraction
Tomography Theorem (Pillar #6B Cohen FUP × Rung 1 Inverse Born × Rung 4 Concrete 3D Helmholtz):**

For every porosity `ν > 0`, there exist `β > 0`, `C > 0`, and a subcritical scale threshold
`h₀ ∈ (0, 1/100]` (depending ONLY on `ν`) such that for EVERY scale `h ∈ (0, h₀)`, EVERY measurable
`ν`-ball-porous 3D scatterer `X ⊆ [-1, 1]³`, EVERY measurable `ν`-line-porous unobserved 3D
frequency mask `Y ⊆ [-h⁻¹, h⁻¹]³` (including missing high frequencies strictly beyond the Ewald
diffraction sphere `‖ζ‖ > k / π`), EVERY wavenumber `k : ℝ`, and EVERY illumination direction
`θ : ℝ³`:

1. `C * h ^ β < 1`, and letting
   `S := helmholtz3DSystem k θ hX hY _ (cube_subset_closedBall_sqrt3 hXcube)` and
   `K_SR := papoulisGerchbergCLM X Y hX hY hT`:
2. **Exact 3D Outgoing Helmholtz Lippmann–Schwinger PDE Equation & Exact Closed-Form Recovery:**
   For EVERY `L²` scatterer contrast `η ∈ SupportedL2 X hX` satisfying the explicit physical
   condition
   $$k^2 \sqrt{\frac{\sqrt{3}}{2\pi}} \, \|\eta\|_{L^2(\mathbb{R}^3)} <
     \frac{1}{2} \, \mathrm{sharpDataRadius}\!\big((1 - C h^\beta)^{-1}\big),$$
   - the total internal wavefield `u := S.totalField η ∈ L^∞(X)` solves the **literal 3D outgoing
     Helmholtz volume-integral Lippmann–Schwinger equation** a.e. on `X`:
     $$u(x) = e^{i k \langle x, \theta \rangle} +
       k^2 \int_X \frac{e^{i k \|x - y\|}}{4\pi \|x - y\|} \, \eta(y) \, u(y)\,dy,$$
   - AND the `O(n²)` FUP-preconditioned **Closed-Form Inverse Born Series**
     `S.invBornTerm K_SR (S.forwardMap η)` converges absolutely and **recovers `η` identically**
     from ONLY its frequency-masked 3D nonlinear Helmholtz scattering data `S.forwardMap η`! -/
theorem helmholtz3D_closedForm_superResolution (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y : Set R3) (hX : MeasurableSet X) (hY : MeasurableSet Y),
        h ∈ Set.Ioo 0 h₀ →
        ∀ (hXcube : X ⊆ cube (-1) 1), PorousOnBalls ν h 1 X →
        Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y →
        C * h ^ β < 1 ∧
        ∀ (k : ℝ) (θ : R3),
          let S := helmholtz3DSystem k θ hX hY (Real.sqrt_pos.mpr (by norm_num))
            (cube_subset_closedBall_sqrt3 hXcube)
          ∃ K_SR : L2R 3 →L[ℂ] SupportedL2 X hX,
            ‖K_SR‖ ≤ (1 - C * h ^ β)⁻¹ ∧
            (∀ η : SupportedL2 X hX, K_SR (S.firstBorn η) = η) ∧
            (∀ η : SupportedL2 X hX,
              k ^ 2 * Real.sqrt (Real.sqrt 3 / (2 * Real.pi)) * ‖η‖ <
                sharpDataRadius ((1 - C * h ^ β)⁻¹) / 2 →
              ((S.totalField η : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
                fun x => planeWaveFun k θ x +
                  ((k ^ 2 : ℝ) : ℂ) *
                    ∫ y in X, helmholtzGreen3D k (x - y) *
                      ((η : L2R 3) y * (S.totalField η) y)) ∧
              HasSum (S.invBornTerm K_SR (S.forwardMap η)) η) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le,
    fun h X Y hX hY hh hXcube hXpor hYcube hYpor => ?_⟩
  obtain ⟨hnorm, hCh_lt⟩ := hFUP h X Y hX hY hh hXcube hXpor hYcube hYpor
  refine ⟨hCh_lt, fun k θ => ?_⟩
  exact helmholtz3D_closedForm_of_contraction k θ hX hY (Real.sqrt_pos.mpr (by norm_num))
    (cube_subset_closedBall_sqrt3 hXcube) hnorm hCh_lt

end HelmholtzDiffractionSystem

end MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
