/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
public import MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D

/-!
# Dual Runge density for square-integrable contrasts (3D)

Rung 5 of extending plane-wave uniqueness (#747) from bounded to square-integrable contrasts.
`RungeDensityPropertyC3D.integral_mul_cgoWaveR_eq_zero` moves orthogonality from the total fields
of plane waves to the Faddeev–Hähner CGO waves of a bounded contrast `η ∈ L^∞(X)`. Here
`η ∈ L²(X)` (`SupportedL2 X hX`), non-resonant at `k > 0`, and the CGO remainder is the `L²`
remainder of `SquareIntegrableFaddeevRemainder3D` / `SquareIntegrableCGOProducts3D`.

## Route

The proof of the bounded case uses boundedness of `η` in only two places, both replaced here:

* **Fixed-point equation:** `cgoRemainderG_solves` (Neumann series in `‖η‖∞`) is replaced by
  ANY `r ∈ L²(𝕋³)` with `r = G_{ζ,b}(M + g)`, `M =ᵐ Q r`, `g` the `L²` source
  (`torusSourceL2`), `Q = k² 1_X η ∘ Q_L` (`torusContrastL2`). The `ℓ¹` solution of R3 is one.
* **Integrability:** `η U, η W ∈ L²(X)` because `U ∈ L^∞(X)` and `W` is bounded
  (`helmholtzVolumeRaw_norm_le_of_norm_le`); `η U w` is then integrable as a product of two
  `L²(X)` functions. No bound on `r` is needed.

The transposed equation (`transposeH`, `farField_transposeH_eq_zero`), Rellich and the test
identity (`eigen_pairing_volumeRaw`) are already stated for `SupportedL2` contrasts upstream.

## Main results

* `integral_transposeH_mul_cgoPlaneWave_eq_zero`: `∫_X h e^{iζ·x} = 0` once `G h` vanishes
  outside the ball.
* `integral_transposeH_mul_cgoTail_eq`: the Parseval transfer `∫_X h e^{iζ·x} φ r = L³ ∫ K F`
  for any `r = G_{ζ,b} F`.
* `kernel_mul_fixedPoint_ae`, `integral_kernel_mul_fixedPoint`,
  `integral_transposeH_mul_tail_eq_of_fixedPoint`: for a fixed point `r = G_{ζ,b}(Q r + g)` the
  transfer reads `∫_X h e^{iζ·x} φ r = ∫_X η W w`.
* `integral_mul_eq_zero_of_split`: the final cancellation, for any `L²(μ)` functions.
* **`integral_mul_cgoWaveR_eq_zero_of_fixedPoint`:** dual Runge density for `L²` contrasts and
  any `L²` solution of the periodic Faddeev equation.
* **`exists_integral_mul_cgoWaveR_cgoRemainderL2_eq_zero`:** the same for `cgoRemainderL2`, for
  every admissible `ζ` at level `c ≥ c₀(η, b, L)`, uniformly in `g`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace Laplacian

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D
open MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D
open MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D

variable {k : ℝ} {X : Set R3} {hX : MeasurableSet X} {R : ℝ}

/-! ### Section 1: the two pairings of the transposed solution -/

section Pairings

/-- **Step 1:** if the volume potential `W = G h` vanishes outside `closedBall 0 R`, then
`∫_X h e^{iζ·x} = 0` for every `ζ` with `ζ · ζ = k²`. -/
theorem integral_transposeH_mul_cgoPlaneWave_eq_zero (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (h : SupportedL2 X hX)
    (hW0 : ∀ x : R3, R < ‖x‖ → helmholtzVolumeRaw k h (oneX X) x = 0)
    {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) :
    ∫ y in X, (h : L2R 3) y * cgoPlaneWave ζ y = 0 := by
  have hk2 : ((k : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne')
  have hP := eigen_pairing_volumeRaw k hR hXsub h (oneX X) hW0 (contDiff_cgoPlaneWave ζ) 0
    (fun x => by
      have := laplacian_cgoPlaneWave ζ x
      rw [hζ] at this
      linear_combination this)
  rw [zero_mul] at hP
  have h2 : ∫ y in X, ((h : L2R 3) y * oneX X y) * cgoPlaneWave ζ y = 0 :=
    (mul_eq_zero.mp hP.symm).resolve_left hk2
  rw [← h2]
  refine integral_congr_ae ?_
  filter_upwards [oneX_coeFn X] with y hy
  rw [hy, mul_one]

/-- **Step 2 (Parseval transfer):** if `W = G h` vanishes outside the ball, then for every
`r = G_{ζ,b} F` (`F ∈ L²(𝕋³)`, `L > 2R`),
`∫_X h e^{iζ·x} e^{iπ⟨b₂,x⟩/L} r(Q_L⁻¹ x) = L³ ∫_{𝕋³} K F` with
`K = (W e^{iζ·x} e^{iπ⟨b₂,x⟩/L} / k²) ∘ Q_L`. -/
theorem integral_transposeH_mul_cgoTail_eq (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (h : SupportedL2 X hX)
    (hW0 : ∀ x : R3, R < ‖x‖ → helmholtzVolumeRaw k h (oneX X) x = 0)
    {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (F : L2Torus3) :
    ∫ y in X, (h : L2R 3) y * (cgoPlaneWave ζ y *
        (halfPhase b L y * faddeevTorusOpG ζ b hadm hL F (boxToTorus b L y))) =
      ((L ^ 3 : ℝ) : ℂ) * ∫ τ, (helmholtzVolumeRaw k h (oneX X) (torusToBox b L τ) *
        cgoPlaneWave ζ (torusToBox b L τ) * halfPhase b L (torusToBox b L τ) / (k : ℂ) ^ 2) *
        F τ ∂torusMeasure3 := by
  set W : R3 → ℂ := helmholtzVolumeRaw k h (oneX X) with hWdef
  set r : L2Torus3 := faddeevTorusOpG ζ b hadm hL F with hr
  set μ := torusMeasure3
  have hk2 : ((k : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne')
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  have hballbox : Metric.closedBall (0 : R3) R ⊆ boxSet b L := closedBall_subset_boxSet hRL b
  have hL3 : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL 3).ne'
  set CE : ℝ := Real.exp (‖ζ.im‖ * R) with hCE
  have hCE0 : 0 ≤ CE := (Real.exp_pos _).le
  have hE0bd : ∀ x : R3, ‖x‖ ≤ R → ‖cgoPlaneWave ζ x‖ ≤ CE := fun x hx =>
    (norm_cgoPlaneWave_le ζ x).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
  set CW : ℝ := k ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * ‖h‖ * ‖oneX X‖) with hCW
  have hCW0 : 0 ≤ CW := by positivity
  have hWbd : ∀ x : R3, ‖W x‖ ≤ CW := by
    intro x
    by_cases hx : ‖x‖ ≤ R
    · exact helmholtzVolumeRaw_norm_le_of_norm_le k hR hXsub h (oneX X) hx
    · rw [hW0 x (lt_of_not_ge hx), norm_zero]; exact hCW0
  have hWmeas : AEStronglyMeasurable W volume :=
    aestronglyMeasurable_helmholtzVolumeRaw_volume k h (oneX X)
  have hE0meas : Continuous (cgoPlaneWave ζ) := continuous_cgoPlaneWave ζ
  have hpmeas : Measurable (halfPhase b L) := measurable_halfPhase b L
  have hrX := memLp_comp_boxToTorus_restrict hL hXbox r
  obtain ⟨FA, hFA⟩ : ∃ FA : R3 → ℂ,
      FA = X.indicator (fun y => (h : L2R 3) y * cgoPlaneWave ζ y * halfPhase b L y) :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : UnitAddTorus (Fin 3) → ℂ, A = fun τ => FA (torusToBox b L τ) :=
    ⟨_, rfl⟩
  obtain ⟨FK, hFK⟩ : ∃ FK : R3 → ℂ,
      FK = fun y => W y * cgoPlaneWave ζ y * halfPhase b L y / (k : ℂ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : UnitAddTorus (Fin 3) → ℂ, K = fun τ => FK (torusToBox b L τ) :=
    ⟨_, rfl⟩
  have hFAmem : MemLp FA 2 volume := by
    have hmeas : AEStronglyMeasurable FA volume := by
      rw [hFA, aestronglyMeasurable_indicator_iff hX]
      exact ((Lp.aestronglyMeasurable (h : L2R 3)).restrict.mul
        hE0meas.aestronglyMeasurable).mul hpmeas.aestronglyMeasurable
    refine ((Lp.memLp (h : L2R 3)).const_mul (CE : ℂ)).of_le hmeas
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ X
    · have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
      rw [hFA, Set.indicator_of_mem hy, norm_mul, norm_mul, norm_halfPhase, mul_one, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hCE0, mul_comm CE]
      exact mul_le_mul_of_nonneg_left (hE0bd y hyR) (norm_nonneg _)
    · rw [hFA, Set.indicator_of_notMem hy, norm_zero]; positivity
  have hAmem : MemLp A 2 μ := by
    rw [hA]; exact memLp_comp_torusToBox hL (hFAmem.restrict _)
  have hFKmeas : AEStronglyMeasurable FK volume := by
    rw [hFK]
    exact aestronglyMeasurable_div_const'
      ((hWmeas.mul hE0meas.aestronglyMeasurable).mul hpmeas.aestronglyMeasurable) _
  have hFKbd : ∀ x, ‖FK x‖ ≤ CW * CE / k ^ 2 := by
    intro x
    simp only [hFK]
    rw [norm_div, norm_mul, norm_mul, norm_halfPhase, mul_one, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    by_cases hx : ‖x‖ ≤ R
    · exact mul_le_mul (hWbd x) (hE0bd x hx) (norm_nonneg _) hCW0
    · rw [hW0 x (lt_of_not_ge hx), norm_zero, zero_mul]; positivity
  have hKmem : MemLp K 2 μ := by
    rw [hK]
    exact MemLp.of_bound
      (hFKmeas.comp_quasiMeasurePreserving (quasiMeasurePreserving_torusToBox hL))
      (CW * CE / k ^ 2) (Eventually.of_forall fun τ => hFKbd _)
  have hmode : ∀ n, ∫ τ, UnitAddTorus.mFourier n τ * A τ ∂μ =
      faddeevEigG ζ b L n * ∫ τ, UnitAddTorus.mFourier n τ * K τ ∂μ := by
    intro n
    obtain ⟨En, hEn⟩ : ∃ En : R3 → ℂ, En = fun y => cgoPlaneWave ζ y * shiftedMode b L n y :=
      ⟨_, rfl⟩
    have hEnc : Continuous En := by
      rw [hEn]; exact (contDiff_cgoPlaneWave_mul_shiftedMode ζ b L n).continuous
    have hAn : ∫ τ, UnitAddTorus.mFourier n τ * A τ ∂μ =
        (L ^ 3)⁻¹ • ∫ y in X, (h : L2R 3) y * En y := by
      have hpt : ∀ τ, UnitAddTorus.mFourier n τ * A τ =
          X.indicator (fun y => (h : L2R 3) y * En y) (torusToBox b L τ) := by
        intro τ
        by_cases hx : torusToBox b L τ ∈ X
        · simp only [hA, hFA, hEn, Set.indicator_of_mem hx, shiftedMode_torusToBox hL]
          ring
        · simp only [hA, hFA, Set.indicator_of_notMem hx, mul_zero]
      simp_rw [hpt]
      rw [integral_torusToBox b hL (f := X.indicator (fun y => (h : L2R 3) y * En y))
          (aestronglyMeasurable_indicator_box hX hXbox
          ((Lp.aestronglyMeasurable (h : L2R 3)).restrict.mul hEnc.aestronglyMeasurable)),
        setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox]
    have hKn : ∫ τ, UnitAddTorus.mFourier n τ * K τ ∂μ =
        (L ^ 3)⁻¹ • ((∫ y, W y * En y) / (k : ℂ) ^ 2) := by
      have hpt : ∀ τ, UnitAddTorus.mFourier n τ * K τ =
          (fun y => W y * En y / (k : ℂ) ^ 2) (torusToBox b L τ) := by
        intro τ
        simp only [hK, hFK, hEn, shiftedMode_torusToBox hL]
        ring
      simp_rw [hpt]
      rw [integral_torusToBox b hL (f := fun y => W y * En y / (k : ℂ) ^ 2)
          (aestronglyMeasurable_div_const' (hWmeas.mul hEnc.aestronglyMeasurable) _).restrict,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          have hxR : R < ‖x‖ := by
            by_contra hcon
            exact hx (hballbox (by
              rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.mp hcon))
          rw [hW0 x hxR, zero_mul, zero_div]),
        integral_div]
    have hP := eigen_pairing_volumeRaw k hR hXsub h (oneX X) hW0
      (contDiff_cgoPlaneWave_mul_shiftedMode ζ b L n) (faddeevEigG ζ b L n)
      (fun x => helmholtz_planeWave_mul_shiftedModeG ζ b hζ L n x)
    have hone : ∫ y in X, ((h : L2R 3) y * oneX X y) * En y =
        ∫ y in X, (h : L2R 3) y * En y := by
      refine integral_congr_ae ?_
      filter_upwards [oneX_coeFn X] with y hy
      rw [hy, mul_one]
    simp only [hEn] at hone hAn hKn
    rw [hone] at hP
    have hI : ∫ y in X, (h : L2R 3) y * (cgoPlaneWave ζ y * shiftedMode b L n y) =
        faddeevEigG ζ b L n * (∫ y, W y * (cgoPlaneWave ζ y * shiftedMode b L n y)) /
          (k : ℂ) ^ 2 := by
      rw [eq_div_iff hk2, hWdef]
      linear_combination -hP
    rw [hAn, hKn, Complex.real_smul, Complex.real_smul, hI]
    ring
  have hPars := integral_mul_faddeevTorusOpG hadm hL hAmem hKmem hmode F
  have hLHS : ∫ y in X, (h : L2R 3) y * (cgoPlaneWave ζ y *
        (halfPhase b L y * r (boxToTorus b L y))) =
      ((L ^ 3 : ℝ) : ℂ) * ∫ τ, A τ * r τ ∂μ := by
    have hpt : ∀ τ, A τ * r τ = X.indicator (fun y => (h : L2R 3) y * (cgoPlaneWave ζ y *
        (halfPhase b L y * r (boxToTorus b L y)))) (torusToBox b L τ) := by
      intro τ
      by_cases hx : torusToBox b L τ ∈ X
      · simp only [hA, hFA, Set.indicator_of_mem hx, boxToTorus_torusToBox hL]
        ring
      · simp only [hA, hFA, Set.indicator_of_notMem hx, zero_mul]
    simp_rw [hpt]
    rw [integral_torusToBox b hL (f := X.indicator (fun y => (h : L2R 3) y * (cgoPlaneWave ζ y *
        (halfPhase b L y * r (boxToTorus b L y))))) (aestronglyMeasurable_indicator_box hX hXbox
        ((Lp.aestronglyMeasurable (h : L2R 3)).restrict.mul
          (hE0meas.aestronglyMeasurable.mul
            (hpmeas.aestronglyMeasurable.mul hrX.aestronglyMeasurable)))),
      setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox, Complex.real_smul,
      ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hL3, one_mul]
  rw [hLHS, hPars, hK, hFK]

end Pairings

/-! ### Section 2: dual Runge density for `L²` contrasts -/

section Core

/-- The `L²` source and multiplier against the transfer kernel: pointwise on `𝕋³`,
`K (Q r + conj(φ) Q) = (1_X η W w) ∘ Q_L` with `w` the CGO wave of `r`. -/
theorem kernel_mul_fixedPoint_ae (k : ℝ) (hX : MeasurableSet X) (η : L2R 3) (W : R3 → ℂ)
    (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) (hk : 0 < k)
    (r M : L2Torus3)
    (hM : (M : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      fun τ => torusContrastL2 k X η b L τ * r τ) :
    ∀ᵐ τ ∂torusMeasure3, (W (torusToBox b L τ) * cgoPlaneWave ζ (torusToBox b L τ) *
        halfPhase b L (torusToBox b L τ) / (k : ℂ) ^ 2) * (M + torusSourceL2 k hX η b hL) τ =
      X.indicator (fun y => η y * W y * cgoWaveR ζ b L r y) (torusToBox b L τ) := by
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hsrc : (torusSourceL2 k hX η b hL : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      torusSourceFunL2 k X η b L := (memLp_torusSourceFunL2 k hX η b hL).coeFn_toLp
  filter_upwards [Lp.coeFn_add M (torusSourceL2 k hX η b hL), hM, hsrc] with τ h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  by_cases hx : torusToBox b L τ ∈ X
  · have hpc : halfPhase b L (torusToBox b L τ) *
        conj (halfPhase b L (torusToBox b L τ)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_halfPhase]; simp
    simp only [torusSourceFunL2, torusContrastL2, Set.indicator_of_mem hx, cgoWaveR,
      boxToTorus_torusToBox hL]
    push_cast
    field_simp
    linear_combination (W (torusToBox b L τ) * cgoPlaneWave ζ (torusToBox b L τ) *
      η (torusToBox b L τ)) * hpc
  · simp only [torusSourceFunL2, torusContrastL2, Set.indicator_of_notMem hx]
    ring

/-- The torus side of the Parseval transfer, read back on `X`:
`∫_{𝕋³} K (M + g) = L⁻³ ∫_X η W w` for `M =ᵐ Q r`. -/
theorem integral_kernel_mul_fixedPoint (hk : 0 < k) (hX : MeasurableSet X)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : L2R 3) {W : R3 → ℂ}
    (hWmeas : AEStronglyMeasurable W volume) (ζ : ComplexVec3)
    {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (r M : L2Torus3)
    (hM : (M : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      fun τ => torusContrastL2 k X η b L τ * r τ) :
    ∫ τ, (W (torusToBox b L τ) * cgoPlaneWave ζ (torusToBox b L τ) *
        halfPhase b L (torusToBox b L τ) / (k : ℂ) ^ 2) *
        (M + torusSourceL2 k hX η b hL) τ ∂torusMeasure3 =
      ((L ^ 3)⁻¹ : ℝ) • ∫ y in X, η y * W y * cgoWaveR ζ b L r y := by
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  have hηm : AEStronglyMeasurable (fun y => η y) ((volume : Measure R3).restrict X) :=
    (Lp.aestronglyMeasurable η).restrict
  have hwm := (memLp_cgoWaveR hX hXsub ζ (b := b) hL hRL r).aestronglyMeasurable
  rw [integral_congr_ae (kernel_mul_fixedPoint_ae k hX η W ζ b hL hk r M hM),
    integral_torusToBox b hL (f := X.indicator (fun y => η y * W y * cgoWaveR ζ b L r y))
      (aestronglyMeasurable_indicator_box hX hXbox ((hηm.mul hWmeas.restrict).mul hwm)),
    setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox]

/-- **Step 2 for a fixed point:** if `r = G_{ζ,b}(M + g)` with `M =ᵐ Q r`, then
`∫_X h e^{iζ·x} φ r = ∫_X η W w`, `W = G h`, `w` the CGO wave of `r`. -/
theorem integral_transposeH_mul_tail_eq_of_fixedPoint (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (h : SupportedL2 X hX)
    (hW0 : ∀ x : R3, R < ‖x‖ → helmholtzVolumeRaw k h (oneX X) x = 0)
    {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (η : L2R 3)
    (r M : L2Torus3)
    (hM : (M : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      fun τ => torusContrastL2 k X η b L τ * r τ)
    (hfix : r = faddeevTorusOpG ζ b hadm hL (M + torusSourceL2 k hX η b hL)) :
    ∫ y in X, (h : L2R 3) y * (cgoPlaneWave ζ y * (halfPhase b L y * r (boxToTorus b L y))) =
      ∫ y in X, η y * helmholtzVolumeRaw k h (oneX X) y * cgoWaveR ζ b L r y := by
  have hL3 : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL 3).ne'
  have hT := integral_transposeH_mul_cgoTail_eq hk hR hXsub h hW0 hζ hadm hL hRL
    (M + torusSourceL2 k hX η b hL)
  rw [← hfix] at hT
  rw [hT, integral_kernel_mul_fixedPoint hk hX hXsub η
    (aestronglyMeasurable_helmholtzVolumeRaw_volume k h (oneX X)) ζ hL hRL r M hM,
    Complex.real_smul, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hL3, one_mul]

/-- **Assembly:** if `h = g + e U` and `w = E + T` on `μ`, `∫ h E = 0`, `∫ h T = ∫ e W w`
and `W = U` a.e., then `∫ g w = 0` (all products of two `L²(μ)` functions). -/
theorem integral_mul_eq_zero_of_split {μ : Measure R3} {g h e U W w E T : R3 → ℂ}
    (hh : MemLp h 2 μ) (hw : MemLp w 2 μ) (hE : MemLp E 2 μ) (hT : MemLp T 2 μ)
    (heU : MemLp (fun y => U y * e y) 2 μ) (hwET : ∀ y, w y = E y + T y)
    (hhg : ∀ᵐ y ∂μ, h y = g y + e y * U y) (hWU : W =ᵐ[μ] U)
    (hI1 : ∫ y, h y * E y ∂μ = 0) (hI2 : ∫ y, h y * T y ∂μ = ∫ y, e y * W y * w y ∂μ) :
    ∫ y, g y * w y ∂μ = 0 := by
  have hsplit : ∫ y, h y * w y ∂μ = (∫ y, h y * E y ∂μ) + ∫ y, h y * T y ∂μ := by
    rw [← integral_add (f := fun y => h y * E y) (g := fun y => h y * T y)
      (hh.integrable_mul hE) (hh.integrable_mul hT)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hwET y]
    ring
  have hWU' : ∫ y, e y * W y * w y ∂μ = ∫ y, U y * e y * w y ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hWU] with y hy
    rw [hy]; ring
  have hg : ∫ y, g y * w y ∂μ = (∫ y, h y * w y ∂μ) - ∫ y, U y * e y * w y ∂μ := by
    rw [← integral_sub (f := fun y => h y * w y) (g := fun y => U y * e y * w y)
      (hh.integrable_mul hw) (heU.integrable_mul hw)]
    refine integral_congr_ae ?_
    filter_upwards [hhg] with y hy
    rw [hy]
    ring
  rw [hg, hsplit, hI1, hI2, hWU']
  ring

/-- **Dual Runge density for square-integrable contrasts (3D).** Let `η ∈ L²(X)` be
non-resonant at `k > 0` (`IsUnit (1 - G η)`, as provided for every passive `L²` contrast by
#749). If `g ∈ L²(X)` is orthogonal, `∫_X g u^θ = 0`, to the total fields of ALL unit plane
waves, then `g` is orthogonal to the CGO wave `w = e^{iζ·x} (1 + e^{iπ⟨b₂,x⟩/L} r)` for every
complex direction `ζ` with `ζ · ζ = k²` admissible for `b`, every box `L > 2R`, and every
`r ∈ L²(𝕋³)` solving the periodic Faddeev equation `r = G_{ζ,b}(Q r + conj(φ) Q)` of `η`. -/
theorem integral_mul_cgoWaveR_eq_zero_of_fixedPoint (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)) (g : SupportedL2 X hX)
    (horth : ∀ θ : R3, ‖θ‖ = 1 →
      ∫ y in X, (g : L2R 3) y * totalField k hX hR hXsub η θ y = 0)
    {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    (r M : L2Torus3)
    (hM : (M : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      fun τ => torusContrastL2 k X (η : L2R 3) b L τ * r τ)
    (hfix : r = faddeevTorusOpG ζ b hadm hL (M + torusSourceL2 k hX (η : L2R 3) b hL)) :
    ∫ y in X, (g : L2R 3) y * cgoWaveR ζ b L r y = 0 := by
  set U := transposeU k hR hXsub η g
  set h := transposeH k hR hXsub η g
  set W : R3 → ℂ := helmholtzVolumeRaw k h (oneX X)
  set wR : R3 → ℂ := cgoWaveR ζ b L r with hwR
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have : IsFiniteMeasure (volume.restrict X) := isFiniteMeasure_restrict.mpr hXfin
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  -- Rellich: `W` vanishes outside the ball; on `X` it is `U`
  have hW0 : ∀ x : R3, R < ‖x‖ → W x = 0 := fun x hx =>
    helmholtzVolumeRaw_eq_zero_of_farField_eq_zero hk hR.le hXsub h (oneX X)
      (fun ω hω => farField_transposeH_eq_zero hR hXsub η hunit g horth ω hω) hx
  have hWU : W =ᵐ[(volume.restrict X)] U := helmholtzVolumeRaw_transposeH_ae hR hXsub η hunit g
  have hhX : ∀ᵐ y ∂(volume.restrict X),
      (h : L2R 3) y = (g : L2R 3) y + (η : L2R 3) y * U y := by
    filter_upwards [ae_restrict_of_ae (transposeH_coeFn hR hXsub η g), ae_restrict_mem hX]
      with y h1 hyX
    rw [h1, Set.indicator_of_mem hyX]
  -- bounds
  have hE0meas : Continuous (cgoPlaneWave ζ) := continuous_cgoPlaneWave ζ
  have hpmeas : Measurable (halfPhase b L) := measurable_halfPhase b L
  have hrX := memLp_comp_boxToTorus_restrict hL hXbox r
  have hhL2 : MemLp (fun y => (h : L2R 3) y) 2 (volume.restrict X) :=
    (Lp.memLp (h : L2R 3)).restrict X
  have hηL2 : MemLp (fun y => (η : L2R 3) y) 2 (volume.restrict X) :=
    (Lp.memLp (η : L2R 3)).restrict X
  have hwL2 : MemLp wR 2 (volume.restrict X) := memLp_cgoWaveR hX hXsub ζ hL hRL r
  have hE0X : ∀ᵐ y ∂(volume.restrict X), ‖cgoPlaneWave ζ y‖ ≤ Real.exp (‖ζ.im‖ * R) := by
    filter_upwards [ae_restrict_mem hX] with y hy
    exact norm_cgoPlaneWave_le_of_mem hXsub ζ hy
  -- Step 1
  have hI1 : ∫ y in X, (h : L2R 3) y * cgoPlaneWave ζ y = 0 :=
    integral_transposeH_mul_cgoPlaneWave_eq_zero hk hR hXsub h hW0 hζ
  -- Step 2
  have hI2 := integral_transposeH_mul_tail_eq_of_fixedPoint hk hR hXsub h hW0 hζ hadm hL hRL
    (η : L2R 3) r M hM hfix
  -- Step 3: assemble
  have hE0L2 : MemLp (cgoPlaneWave ζ) 2 (volume.restrict X) :=
    MemLp.of_bound hE0meas.aestronglyMeasurable _ hE0X
  have hphr : MemLp (fun y => cgoPlaneWave ζ y * (halfPhase b L y * r (boxToTorus b L y))) 2
      (volume.restrict X) :=
    memLp_mul_of_bound (memLp_mul_of_bound hrX hpmeas.aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_halfPhase b L x).le))
      hE0meas.aestronglyMeasurable hE0X
  exact integral_mul_eq_zero_of_split hhL2 hwL2 hE0L2 hphr
    (memLp_mul_of_bound hηL2 (Lp.aestronglyMeasurable U) (ae_norm_le_LInfR3_norm U))
    (fun y => by simp only [hwR, cgoWaveR]; ring) hhX hWU hI1 hI2

/-- **Dual Runge density with the `L²` CGO remainder.** For `η ∈ L²(X)` non-resonant at
`k > 0`, a frame `b` and a box `L > 2R`, there is a level `c₀ ≥ 1` such that every `g ∈ L²(X)`
orthogonal to all plane-wave total fields is orthogonal to the CGO wave built from
`cgoRemainderL2` for every admissible `ζ` at level `c ≥ c₀` with `ζ · ζ = k²`. -/
theorem exists_integral_mul_cgoWaveR_cgoRemainderL2_eq_zero (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) :
    ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ g : SupportedL2 X hX,
      (∀ θ : R3, ‖θ‖ = 1 → ∫ y in X, (g : L2R 3) y * totalField k hX hR hXsub η θ y = 0) →
      ∀ (ζ : ComplexVec3) (c : ℝ) (hadm : FaddeevAdmissible ζ b c), c₀ ≤ c →
        cdot ζ ζ = (k : ℂ) ^ 2 →
        ∫ y in X, (g : L2R 3) y *
          cgoWaveR ζ b L (cgoRemainderL2 k hX (η : L2R 3) ζ b hadm hL) y = 0 := by
  obtain ⟨c₀, K₁, K₂, hc₀, -, -, hall⟩ := exists_norm_cgoRemainderL2_le k hX (η : L2R 3) b hL
  refine ⟨c₀, hc₀, fun g horth ζ c hadm hc hζ => ?_⟩
  obtain ⟨-, -, a, hra, hfix⟩ := hall ζ c hadm hc hζ
  rw [add_comm] at hfix
  rw [hra]
  exact integral_mul_cgoWaveR_eq_zero_of_fixedPoint hk hR hXsub η hunit g horth hζ hadm hL hRL
    (synthL1 a) _ (potMulL1_coeFn _ (memLp_torusContrastL2 k hX (η : L2R 3) b hL) a) hfix

end Core

end MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D
