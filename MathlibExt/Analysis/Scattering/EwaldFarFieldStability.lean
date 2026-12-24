/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HatVisibilityMargin

/-!
# Born-branch stability from real far-field data on `S² × S²`

The Born branch of the diffraction-tomography master theorem, and its visible-model-class repair
(`RestrictedVisibilityBornInversion3D`, `VoxelVisibilityMargin`, `HatVisibilityMargin`),
measure the contrast through **masked spectra** `P_{(Y j)ᶜ} (η u e^{-ik⟨·,θ⟩})`: the full Fourier
transform of the scattered source on a set `(Y j)ᶜ` of positive measure. One plane-wave
experiment does not produce that: it produces the far-field pattern `A(ω; θ)` for `ω ∈ S²`,
which is the Fourier transform of the source on the Ewald *sphere* `(k/2π)(S² - θ)`, a null set.

This file replaces the masked-spectra data model by the physical one. The data are the far-field
patterns `A_η(ω, θ)` for **all** unit incidence and observation directions `(ω, θ) ∈ S² × S²` at
one wavenumber `k ≠ 0`, measured in the sup norm. No mask, no FUP hypothesis.

* **Born data.** `bornFarField k η ω θ = farFieldAmplitude3D k η u₀ ω` with `u₀` the incident plane
  wave in direction `θ` equals `(k²/4π) 𝓕η((k/2π)(ω - θ))`, and the momentum transfers
  `(k/2π)(ω - θ)` fill the Ewald ball `closedBall 0 (|k|/π)`. Hence
  `‖P_{ewaldBall k} η‖ ≤ ewaldConst k · sup_{S²×S²} |bornFarField k η|` with
  `ewaldConst k = √vol(ewaldBall k) · 4π/k²`.
* **Any class visible through the Ewald ball** (margin `c`: `c‖η‖ ≤ ‖P_{ewaldBall k} η‖`) is then
  determined, with Lipschitz stability, by the Born far fields on `S² × S²`. Voxel classes with
  mesh `≥ √3/4` wavelengths have `c = (2/π)³`, hat (Q1) classes `c = (2/π)⁶`.
* **Exact nonlinear far fields.** For each `(ω, θ)` the exact far field is the forward map of a
  scalar Lippmann–Schwinger system `farFieldSystem` (same Green coupling and incident wave as the
  repo's `helmholtz3DSystem`, measurement = far-field evaluation at `ω`). Its nonlinear part is
  Lipschitz with constant `O(r)` on the ball `‖η‖ ≤ r`, so for small contrasts in a visible class

    `‖η₁ - η₂‖ ≤ (2 ewaldConst k / c) · sup_{(ω,θ) ∈ S²×S²} |A_{η₁}(ω, θ) - A_{η₂}(ω, θ)|`.

  In particular the exact far-field map is injective on the small ball of every voxel / hat class
  with mesh `≥ √3/4` wavelengths.

Standard facts (Fourier diffraction theorem, Ewald-ball coverage, local Lipschitz stability for
finite-dimensional contrasts); no novelty is claimed. What is new here is only that the data are
the physical far fields on `S² × S²` rather than masked spectra.

* `norm_spectralProj_le_of_fourier_le`: an `L∞` bound on `𝓕g` over `Ω` bounds `‖P_Ω g‖`.
* `bornFarField_eq_fourier`, `exists_unit_dirs_of_mem_ewaldBall`.
* `norm_spectralProj_ewaldBall_le`: the Ewald-ball spectrum is controlled by the Born far field.
* `farFieldBilin`, `farFieldSystem`, `farFieldSystem_forwardMap`, `farFieldSystem_firstBorn`.
* `norm_sub_le_of_bornFarField`, `eq_of_bornFarField_eq`: linear (Born) stability / uniqueness.
* `norm_sub_le_of_farField`, `eq_of_farField_eq`: nonlinear stability / uniqueness.
* `voxel_*`, `hat_*`: the voxel and hat specialisations; `voxel_exists_stability_radius` and
  `hat_exists_stability_radius` package them with an explicit radius `r > 0`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.EwaldFarFieldStability

open MeasureTheory FourierTransform Metric Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.VoxelVisibilityMargin
open MathlibExt.Analysis.Scattering.HatVisibilityMargin

/-! ### Section 1: `L²` facts -/

section L2Facts

variable {d : ℕ}

theorem integrable_of_mem_supportedL2 {X : Set (EuclideanSpace ℝ (Fin d))} {hX : MeasurableSet X}
    (hXfin : volume X ≠ ⊤) (η : SupportedL2 X hX) :
    Integrable ((η : L2R d) : EuclideanSpace ℝ (Fin d) → ℂ) volume := by
  have hind : ((η : L2R d) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      X.indicator ((η : L2R d) : EuclideanSpace ℝ (Fin d) → ℂ) := by
    have h := spatialProj_coeFn X hX (η : L2R d)
    rwa [spatialProj_apply_of_mem_supportedL2] at h
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict X) :=
    isFiniteMeasure_restrict.mpr hXfin
  have hon : IntegrableOn ((η : L2R d) : EuclideanSpace ℝ (Fin d) → ℂ) X volume :=
    ((Lp.memLp (η : L2R d)).restrict X).integrable one_le_two
  exact ((integrable_indicator_iff hX).mpr hon).congr hind.symm

theorem fourier_congr_ae {f g : EuclideanSpace ℝ (Fin d) → ℂ} (h : f =ᵐ[volume] g)
    (ξ : EuclideanSpace ℝ (Fin d)) : 𝓕 f ξ = 𝓕 g ξ := by
  rw [Real.fourier_eq, Real.fourier_eq]
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

theorem spectralProj_congr {A B : Set (EuclideanSpace ℝ (Fin d))} (hAB : A = B)
    (hA : MeasurableSet A) (hB : MeasurableSet B) : spectralProj A hA = spectralProj B hB := by
  subst hAB; rfl

/-- A smaller band sees less: `‖P_A g‖ ≤ ‖P_B g‖` for `A ⊆ B`. -/
theorem norm_spectralProj_mono {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : A ⊆ B) (g : L2R d) :
    ‖spectralProj A hA g‖ ≤ ‖spectralProj B hB g‖ := by
  calc ‖spectralProj A hA g‖ = ‖𝓕 (spectralProj A hA g)‖ := (Lp.norm_fourier_eq _).symm
    _ = ‖spatialProj A hA (𝓕 g)‖ := by rw [fourier_spectralProj]
    _ ≤ ‖spectralProj B hB g‖ := norm_spatialProj_fourier_le_norm_spectralProj hA hB hAB g

/-- **Sup-norm data bound the band energy:** if the integral Fourier transform of `g` is bounded
by `M` on a band `Ω` of finite volume, then `‖P_Ω g‖ ≤ √vol(Ω) · M`. -/
theorem norm_spectralProj_le_of_fourier_le {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (hΩfin : volume Ω ≠ ⊤) (g : L2R d)
    (hg : Integrable (g : EuclideanSpace ℝ (Fin d) → ℂ) volume) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ξ ∈ Ω, ‖𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ≤ M) :
    ‖spectralProj Ω hΩ g‖ ≤ Real.sqrt (volume Ω).toReal * M := by
  have hF : 𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      ((𝓕 g : L2R d) : EuclideanSpace ℝ (Fin d) → ℂ) := by
    have h := fourier_ae_eq_L2_Rd hg (Lp.memLp g)
    rwa [Lp.toLp_coeFn] at h
  have hsq : ‖spectralProj Ω hΩ g‖ ^ 2 =
      ∫ ξ in Ω, ‖𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2 := by
    rw [← Lp.norm_fourier_eq, fourier_spectralProj, norm_spatialProj_sq]
    exact integral_congr_ae (ae_restrict_of_ae (hF.mono fun ξ hξ => by simp only [hξ]))
  have hle : ∫ ξ in Ω, ‖𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2 ≤
      ∫ _ξ in Ω, M ^ 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) ?_ ?_
    · have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
        isFiniteMeasure_restrict.mpr hΩfin
      exact integrable_const _
    · filter_upwards [ae_restrict_mem hΩ] with ξ hξ
      have h0 := hM ξ hξ
      have := norm_nonneg (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ)
      nlinarith
  rw [setIntegral_const, smul_eq_mul, measureReal_def] at hle
  have hsq' : ‖spectralProj Ω hΩ g‖ ^ 2 ≤ (Real.sqrt (volume Ω).toReal * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact hsq ▸ hle
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq'

end L2Facts

/-! ### Section 2: Born far fields and the Ewald ball -/

section BornFarField

variable {X : Set R3} {hX : MeasurableSet X}

/-- The **Ewald ball** `closedBall 0 (|k|/π)`: the momentum transfers `(k/2π)(ω - θ)` reached by
plane-wave far fields at wavenumber `k` (repo convention `𝓕 f(ξ) = ∫ e^{-2πi⟨x,ξ⟩} f`). -/
def ewaldBall (k : ℝ) : Set R3 := closedBall (0 : R3) (|k| / π)

theorem measurableSet_ewaldBall (k : ℝ) : MeasurableSet (ewaldBall k) := measurableSet_closedBall

theorem volume_ewaldBall_ne_top (k : ℝ) : volume (ewaldBall k) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

/-- The stability constant `√vol(ewaldBall k) · 4π/k²` of the Ewald-ball read-out. -/
def ewaldConst (k : ℝ) : ℝ := Real.sqrt (volume (ewaldBall k)).toReal * (4 * π / k ^ 2)

theorem ewaldConst_nonneg (k : ℝ) : 0 ≤ ewaldConst k := by
  unfold ewaldConst; positivity

/-- **Born far field** for incidence `θ` and observation `ω`: the physical far-field amplitude
`farFieldAmplitude3D` of the contrast `η` driven by the incident plane wave alone. -/
def bornFarField (k : ℝ) (η : SupportedL2 X hX) (ω θ : R3) : ℂ :=
  farFieldAmplitude3D k η (incidentPlaneWave k θ X) ω

theorem scatteredSourceFun_incidentPlaneWave_ae (k : ℝ) (θ : R3) (η : SupportedL2 X hX) :
    scatteredSourceFun k θ η (incidentPlaneWave k θ X) =ᵐ[volume]
      ((η : L2R 3) : R3 → ℂ) := by
  have h := scatteredSourceOp_coeFn k θ hX η (incidentPlaneWave k θ X)
  rw [scatteredSourceOp_incidentPlaneWave] at h
  exact h.symm

/-- **Fourier diffraction theorem for the repo's far field:**
`bornFarField k η ω θ = (k²/4π) 𝓕η((k/2π)(ω - θ))`. -/
theorem bornFarField_eq_fourier (k : ℝ) (η : SupportedL2 X hX) (ω θ : R3) :
    bornFarField k η ω θ =
      ((k ^ 2 / (4 * π) : ℝ) : ℂ) *
        𝓕 ((η : L2R 3) : R3 → ℂ) ((k / (2 * π)) • (ω - θ)) := by
  rw [bornFarField, farFieldAmplitude3D_eq_fourier k θ ω,
    fourier_congr_ae (scatteredSourceFun_incidentPlaneWave_ae k θ η)]

/-- **Ewald coverage, signed wavenumber:** every `ξ` in the Ewald ball is a momentum transfer
`(k/2π)(ω - θ)` of two unit directions. -/
theorem exists_unit_dirs_of_mem_ewaldBall {k : ℝ} (hk : k ≠ 0) {ξ : R3}
    (hξ : ξ ∈ ewaldBall k) :
    ∃ ω θ : R3, ‖ω‖ = 1 ∧ ‖θ‖ = 1 ∧ (k / (2 * π)) • (ω - θ) = ξ := by
  have hka : 0 < |k| := abs_pos.mpr hk
  have hpi : 0 < π := Real.pi_pos
  have h2 : ‖(2 * π) • ξ‖ ≤ 2 * |k| := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * π)]
    have h := mem_closedBall_zero_iff.mp hξ
    have := (le_div_iff₀ hpi).mp h
    nlinarith
  obtain ⟨ω, θ, hω, hθ, hcov⟩ := ewald_ball_coverage (d := 3) (by norm_num) hka h2
  have key : ∀ a b : R3, |k| • (a - b) = (2 * π) • ξ → (|k| / (2 * π)) • (a - b) = ξ := by
    intro a b hab
    calc (|k| / (2 * π)) • (a - b) = (2 * π)⁻¹ • (|k| • (a - b)) := by
          rw [smul_smul]; ring_nf
      _ = ξ := by rw [hab, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rcases le_or_gt 0 k with hk0 | hk0
  · refine ⟨ω, θ, hω, hθ, ?_⟩
    have := key ω θ hcov
    rwa [abs_of_nonneg hk0] at this
  · refine ⟨θ, ω, hθ, hω, ?_⟩
    have := key ω θ hcov
    rw [abs_of_neg hk0] at this
    rw [← this, show θ - ω = -(ω - θ) by abel, smul_neg, ← neg_smul]
    congr 1
    ring

/-- The Born far field on `S² × S²` bounds the Fourier transform on the whole Ewald ball. -/
theorem norm_fourier_le_of_bornFarField_le {k : ℝ} (hk : k ≠ 0) (η : SupportedL2 X hX)
    {M : ℝ} (hM : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖bornFarField k η ω θ‖ ≤ M)
    {ξ : R3} (hξ : ξ ∈ ewaldBall k) :
    ‖𝓕 ((η : L2R 3) : R3 → ℂ) ξ‖ ≤ 4 * π / k ^ 2 * M := by
  obtain ⟨ω, θ, hω, hθ, rfl⟩ := exists_unit_dirs_of_mem_ewaldBall hk hξ
  have hc : 0 < k ^ 2 / (4 * π) := by positivity
  have h := hM ω θ hω hθ
  rw [bornFarField_eq_fourier, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc] at h
  rw [show 4 * π / k ^ 2 = (k ^ 2 / (4 * π))⁻¹ by field_simp]
  rw [le_inv_mul_iff₀ hc]
  exact h

/-- **The Ewald-ball spectrum is read off the Born far fields on `S² × S²`:**
`‖P_{ewaldBall k} η‖ ≤ ewaldConst k · M` whenever `|bornFarField k η ω θ| ≤ M` on `S² × S²`. -/
theorem norm_spectralProj_ewaldBall_le {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤)
    (η : SupportedL2 X hX) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖bornFarField k η ω θ‖ ≤ M) :
    ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) (η : L2R 3)‖ ≤ ewaldConst k * M := by
  have h := norm_spectralProj_le_of_fourier_le (measurableSet_ewaldBall k)
    (volume_ewaldBall_ne_top k) (η : L2R 3) (integrable_of_mem_supportedL2 hXfin η)
    (by positivity : 0 ≤ 4 * π / k ^ 2 * M)
    (fun ξ hξ => norm_fourier_le_of_bornFarField_le hk η hM hξ)
  rw [ewaldConst, mul_assoc]
  exact h

end BornFarField

/-! ### Section 3: The far-field measurement as a bounded bilinear map -/

section FarFieldBilin

variable {X : Set R3} {hX : MeasurableSet X}

/-- The far-field kernel `e^{-ik⟨y,ω⟩}`. -/
def farFieldKernel (k : ℝ) (ω y : R3) : ℂ := Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))

theorem norm_farFieldKernel (k : ℝ) (ω y : R3) : ‖farFieldKernel k ω y‖ = 1 := by
  unfold farFieldKernel
  rw [show -(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) = ((-(k * ⟪y, ω⟫) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_farFieldKernel (k : ℝ) (ω : R3) : Continuous (farFieldKernel k ω) := by
  unfold farFieldKernel
  fun_prop

theorem farFieldAmplitude3D_eq_kernel (k : ℝ) (η : SupportedL2 X hX) (u : LInfR3 X) (ω : R3) :
    farFieldAmplitude3D k η u ω = ((k ^ 2 / (4 * π) : ℝ) : ℂ) *
      ∫ y in X, farFieldKernel k ω y * ((η : L2R 3) y * u y) := rfl

theorem integrable_farFieldKernel_mul (k : ℝ) (hXfin : volume X ≠ ⊤) (η : SupportedL2 X hX)
    (u : LInfR3 X) (ω : R3) :
    Integrable (fun y => farFieldKernel k ω y * ((η : L2R 3) y * u y))
      ((volume : Measure R3).restrict X) := by
  have hint := (integrable_eta_mul_u_X hXfin η u).1
  refine hint.mono ((continuous_farFieldKernel k ω).aestronglyMeasurable.mul
    hint.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_farFieldKernel, one_mul]

theorem norm_farFieldAmplitude3D_le (k : ℝ) (hXfin : volume X ≠ ⊤) (η : SupportedL2 X hX)
    (u : LInfR3 X) (ω : R3) :
    ‖farFieldAmplitude3D k η u ω‖ ≤
      k ^ 2 / (4 * π) * Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖ := by
  rw [farFieldAmplitude3D_eq_kernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have h2 := (integrable_eta_mul_u_X hXfin η u).2
  have h1 : ‖∫ y in X, farFieldKernel k ω y * ((η : L2R 3) y * u y)‖ ≤
      ∫ y in X, ‖(η : L2R 3) y * u y‖ := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [norm_mul, norm_farFieldKernel, one_mul]
  calc k ^ 2 / (4 * π) * ‖∫ y in X, farFieldKernel k ω y * ((η : L2R 3) y * u y)‖
      ≤ k ^ 2 / (4 * π) * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) := by
        gcongr; exact h1.trans h2
    _ = _ := by ring

/-- **The far-field measurement at `ω`** as a bounded bilinear map
`(η, u) ↦ farFieldAmplitude3D k η u ω`, of norm `≤ (k²/4π) √vol(X)`. -/
def farFieldBilin (k : ℝ) (hXfin : volume X ≠ ⊤) (ω : R3) :
    SupportedL2 X hX →L[ℂ] LInfR3 X →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun η u => farFieldAmplitude3D k η u ω)
      (fun η₁ η₂ u => by
        simp only [farFieldAmplitude3D_eq_kernel]
        rw [← mul_add, ← integral_add (integrable_farFieldKernel_mul k hXfin η₁ u ω)
          (integrable_farFieldKernel_mul k hXfin η₂ u ω)]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (η₁ : L2R 3) (η₂ : L2R 3))] with y hy
        change farFieldKernel k ω y * (((η₁ : L2R 3) + (η₂ : L2R 3)) y * u y) = _
        rw [hy, Pi.add_apply]; ring)
      (fun c η u => by
        simp only [farFieldAmplitude3D_eq_kernel, smul_eq_mul]
        have hI : ∫ y in X, farFieldKernel k ω y * (((c • η : SupportedL2 X hX) : L2R 3) y * u y) =
            c * ∫ y in X, farFieldKernel k ω y * ((η : L2R 3) y * u y) := by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (η : L2R 3))] with y hy
          change farFieldKernel k ω y * ((c • (η : L2R 3)) y * u y) = _
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [hI]; ring)
      (fun η u₁ u₂ => by
        simp only [farFieldAmplitude3D_eq_kernel]
        rw [← mul_add, ← integral_add (integrable_farFieldKernel_mul k hXfin η u₁ ω)
          (integrable_farFieldKernel_mul k hXfin η u₂ ω)]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u₁ u₂] with y hy
        rw [hy, Pi.add_apply]; ring)
      (fun c η u => by
        simp only [farFieldAmplitude3D_eq_kernel, smul_eq_mul]
        have hI : ∫ y in X, farFieldKernel k ω y * ((η : L2R 3) y * (c • u) y) =
            c * ∫ y in X, farFieldKernel k ω y * ((η : L2R 3) y * u y) := by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c u] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [hI]; ring))
    (k ^ 2 / (4 * π) * Real.sqrt (volume X).toReal)
    (fun η u => norm_farFieldAmplitude3D_le k hXfin η u ω)

theorem farFieldBilin_apply (k : ℝ) (hXfin : volume X ≠ ⊤) (ω : R3) (η : SupportedL2 X hX)
    (u : LInfR3 X) : farFieldBilin k hXfin ω η u = farFieldAmplitude3D k η u ω := rfl

theorem norm_farFieldBilin_le (k : ℝ) (hXfin : volume X ≠ ⊤) (ω : R3) :
    ‖farFieldBilin (hX := hX) k hXfin ω‖ ≤ k ^ 2 / (4 * π) * Real.sqrt (volume X).toReal :=
  LinearMap.mkContinuous₂_norm_le _ (by positivity) _

theorem bornFarField_sub (k : ℝ) (hXfin : volume X ≠ ⊤) (η₁ η₂ : SupportedL2 X hX)
    (ω θ : R3) :
    bornFarField k (η₁ - η₂) ω θ = bornFarField k η₁ ω θ - bornFarField k η₂ ω θ := by
  simp only [bornFarField, ← farFieldBilin_apply k hXfin ω, map_sub,
    sub_apply]

end FarFieldBilin

/-! ### Section 4: Exact nonlinear far fields on `S² × S²` -/

section FarFieldSystem

variable {X : Set R3} {hX : MeasurableSet X}

/-- **Scalar Lippmann–Schwinger system of one far-field measurement** `(ω, θ)`: the repo's 3D
Green coupling `helmholtzVolumeBilin`, incident plane wave in direction `θ`, and measurement = the
far-field amplitude at `ω`. Its total field is the Lippmann–Schwinger field of `helmholtz3DSystem`
(`farFieldSystem_totalField`); its forward map is the exact nonlinear far field `A_η(ω; θ)`. -/
def farFieldSystem (k : ℝ) (hX : MeasurableSet X) (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (ω θ : R3) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (LInfR3 X) ℂ where
  G := helmholtzVolumeBilin k hX hR hXsub
  M := farFieldBilin k hXfin ω
  u₀ := incidentPlaneWave k θ X

/-- The exact nonlinear far-field pattern `A_η(ω; θ)` at wavenumber `k`. -/
def farField (k : ℝ) (hX : MeasurableSet X) (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) (ω θ : R3) : ℂ :=
  (farFieldSystem k hX hXfin hR hXsub ω θ).forwardMap η

theorem farFieldSystem_totalField (k : ℝ) (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (ω θ : R3) {Y : Set R3} (hY : MeasurableSet Y)
    (η : SupportedL2 X hX) :
    (farFieldSystem k hX hXfin hR hXsub ω θ).totalField η =
      (helmholtz3DSystem k θ hX hY hR hXsub).totalField η := by
  simp only [totalField]
  congr 1
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [bornFieldTerm_succ, ih]; rfl

theorem farField_eq (k : ℝ) (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) (ω θ : R3) :
    farField k hX hXfin hR hXsub η ω θ =
      farFieldAmplitude3D k η ((farFieldSystem k hX hXfin hR hXsub ω θ).totalField η) ω := rfl

theorem farFieldSystem_firstBorn (k : ℝ) (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (ω θ : R3) (η : SupportedL2 X hX) :
    (farFieldSystem k hX hXfin hR hXsub ω θ).firstBorn η = bornFarField k η ω θ := rfl

/-- The Green-coupling bound `g = k² √(R/2π)`. -/
def greenBound (k R : ℝ) : ℝ := k ^ 2 * Real.sqrt (R / (2 * π))

/-- The far-field measurement bound `m = (k²/4π) √vol(X)`. -/
def measBound (k : ℝ) (X : Set R3) : ℝ := k ^ 2 / (4 * π) * Real.sqrt (volume X).toReal

theorem greenBound_nonneg (k R : ℝ) : 0 ≤ greenBound k R := by unfold greenBound; positivity

theorem measBound_nonneg (k : ℝ) (X : Set R3) : 0 ≤ measBound k X := by
  unfold measBound; positivity

/-- `t (2 - t)/(1 - t)² ≤ 8 t` for `0 ≤ t ≤ 1/2`. -/
theorem lipFactor_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    t * (2 - t) / (1 - t) ^ 2 ≤ 8 * t := by
  have h1 : 0 < (1 - t) ^ 2 := by nlinarith
  have h2 : 0 ≤ 6 - 15 * t + 8 * t ^ 2 := by nlinarith
  rw [div_le_iff₀ h1]
  nlinarith [mul_nonneg ht0 h2]

/-- **Lipschitz bound on the multiple-scattering part of the far field:** on the ball `‖η‖ ≤ r`
with `2 g r ≤ 1`,
`|(A_{η₁} - B_{η₁})(ω,θ) - (A_{η₂} - B_{η₂})(ω,θ)| ≤ 8 m g r ‖η₁ - η₂‖`. -/
theorem norm_farField_sub_born_sub_le (k : ℝ) (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (ω θ : R3) {r : ℝ} (hr : 0 ≤ r)
    (hgr : 2 * (greenBound k R * r) ≤ 1) {η₁ η₂ : SupportedL2 X hX}
    (h₁ : ‖η₁‖ ≤ r) (h₂ : ‖η₂‖ ≤ r) :
    ‖(farField k hX hXfin hR hXsub η₁ ω θ - bornFarField k η₁ ω θ) -
        (farField k hX hXfin hR hXsub η₂ ω θ - bornFarField k η₂ ω θ)‖ ≤
      8 * measBound k X * greenBound k R * r * ‖η₁ - η₂‖ := by
  set S := farFieldSystem k hX hXfin hR hXsub ω θ
  have hG : ‖S.G‖ ≤ greenBound k R := norm_helmholtzVolumeBilin_le k hX hR hXsub
  have hM : ‖S.M‖ ≤ measBound k X := norm_farFieldBilin_le k hXfin ω
  have hu : ‖S.u₀‖ ≤ 1 := norm_incidentPlaneWave_le_one k θ X
  have ht0 : 0 ≤ ‖S.G‖ * r := by positivity
  have ht : ‖S.G‖ * r ≤ 1 / 2 := by
    have : ‖S.G‖ * r ≤ greenBound k R * r := by gcongr
    linarith
  have hgr' : ‖S.G‖ * r < 1 := by linarith
  have h1 : ‖S.G‖ * ‖η₁‖ < 1 := lt_of_le_of_lt (by gcongr) hgr'
  have h2 : ‖S.G‖ * ‖η₂‖ < 1 := lt_of_le_of_lt (by gcongr) hgr'
  have hsplit : (farField k hX hXfin hR hXsub η₁ ω θ - bornFarField k η₁ ω θ) -
      (farField k hX hXfin hR hXsub η₂ ω θ - bornFarField k η₂ ω θ) =
      S.nonlinearPart η₁ - S.nonlinearPart η₂ := by
    simp only [farField, ← farFieldSystem_firstBorn k hXfin hR hXsub ω θ]
    rw [S.forwardMap_eq_firstBorn_add_nonlinearPart h1,
      S.forwardMap_eq_firstBorn_add_nonlinearPart h2]
    ring
  rw [hsplit]
  have hL := S.norm_nonlinearPart_sub_le hr hgr' h₁ h₂
  have hfac : ‖S.G‖ * r * (2 - ‖S.G‖ * r) / (1 - ‖S.G‖ * r) ^ 2 ≤ 8 * (‖S.G‖ * r) :=
    lipFactor_le ht0 ht
  calc ‖S.nonlinearPart η₁ - S.nonlinearPart η₂‖
      ≤ ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * r * (2 - ‖S.G‖ * r) / (1 - ‖S.G‖ * r) ^ 2 * ‖η₁ - η₂‖ := hL
    _ = ‖S.M‖ * ‖S.u₀‖ * (‖S.G‖ * r * (2 - ‖S.G‖ * r) / (1 - ‖S.G‖ * r) ^ 2) * ‖η₁ - η₂‖ := by
        ring
    _ ≤ ‖S.M‖ * ‖S.u₀‖ * (8 * (‖S.G‖ * r)) * ‖η₁ - η₂‖ := by gcongr
    _ ≤ measBound k X * 1 * (8 * (greenBound k R * r)) * ‖η₁ - η₂‖ := by
        have hm0 := measBound_nonneg k X
        gcongr
    _ = 8 * measBound k X * greenBound k R * r * ‖η₁ - η₂‖ := by ring

end FarFieldSystem

/-! ### Section 5: Stability and uniqueness from far fields on `S² × S²` -/

section Stability

variable {X : Set R3} {hX : MeasurableSet X}

/-- **Linear (Born) stability for any class visible through the Ewald ball.** If
`c ‖η₁ - η₂‖ ≤ ‖P_{ewaldBall k} (η₁ - η₂)‖` and the Born far fields differ by at most `M` on
`S² × S²`, then `c ‖η₁ - η₂‖ ≤ ewaldConst k · M`. -/
theorem norm_sub_le_of_bornFarField {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤)
    {c : ℝ} {η₁ η₂ : SupportedL2 X hX}
    (hvis : c * ‖η₁ - η₂‖ ≤
      ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) ((η₁ - η₂ : SupportedL2 X hX) :
        L2R 3)‖)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖bornFarField k η₁ ω θ - bornFarField k η₂ ω θ‖ ≤ M) :
    c * ‖η₁ - η₂‖ ≤ ewaldConst k * M :=
  hvis.trans (norm_spectralProj_ewaldBall_le hk hXfin (η₁ - η₂) hM0 fun ω θ hω hθ => by
    rw [bornFarField_sub k hXfin]; exact hM ω θ hω hθ)

/-- **Born uniqueness:** equal Born far fields on `S² × S²` force equal contrasts in any class
visible through the Ewald ball with a positive margin. -/
theorem eq_of_bornFarField_eq {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤)
    {c : ℝ} (hc : 0 < c) {η₁ η₂ : SupportedL2 X hX}
    (hvis : c * ‖η₁ - η₂‖ ≤
      ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) ((η₁ - η₂ : SupportedL2 X hX) :
        L2R 3)‖)
    (heq : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → bornFarField k η₁ ω θ = bornFarField k η₂ ω θ) :
    η₁ = η₂ := by
  have h := norm_sub_le_of_bornFarField hk hXfin hvis le_rfl fun ω θ hω hθ => by
    rw [heq ω θ hω hθ, sub_self, norm_zero]
  rw [mul_zero] at h
  have h0 : ‖η₁ - η₂‖ = 0 := le_antisymm
    (by nlinarith [norm_nonneg (η₁ - η₂)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **NONLINEAR STABILITY FROM REAL FAR FIELDS.** Let `η₁, η₂` lie in the ball `‖η‖ ≤ r` with
`2 g r ≤ 1` and `16 · ewaldConst k · m · g · r ≤ c`, where `g = k² √(R/2π)` bounds the Green
coupling and `m = (k²/4π) √vol(X)` the far-field measurement. If the difference is visible through
the Ewald ball with margin `c`, then for exact nonlinear far fields differing by at most `M` on
`S² × S²`:

  `‖η₁ - η₂‖ ≤ (2 · ewaldConst k / c) · M`. -/
theorem norm_sub_le_of_farField {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 ≤ r)
    (hgr : 2 * (greenBound k R * r) ≤ 1)
    (hsmall : 16 * ewaldConst k * measBound k X * greenBound k R * r ≤ c)
    {η₁ η₂ : SupportedL2 X hX} (h₁ : ‖η₁‖ ≤ r) (h₂ : ‖η₂‖ ≤ r)
    (hvis : c * ‖η₁ - η₂‖ ≤
      ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) ((η₁ - η₂ : SupportedL2 X hX) :
        L2R 3)‖)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖farField k hX hXfin hR hXsub η₁ ω θ - farField k hX hXfin hR hXsub η₂ ω θ‖ ≤ M) :
    ‖η₁ - η₂‖ ≤ 2 * ewaldConst k / c * M := by
  set L := 8 * measBound k X * greenBound k R * r * ‖η₁ - η₂‖ with hL
  have hL0 : 0 ≤ L := by
    have := measBound_nonneg k X; have := greenBound_nonneg k R; positivity
  have hborn : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖bornFarField k η₁ ω θ - bornFarField k η₂ ω θ‖ ≤ M + L := by
    intro ω θ hω hθ
    have hR1 := norm_farField_sub_born_sub_le k hXfin hR hXsub ω θ hr hgr h₁ h₂
    have heq : bornFarField k η₁ ω θ - bornFarField k η₂ ω θ =
        (farField k hX hXfin hR hXsub η₁ ω θ - farField k hX hXfin hR hXsub η₂ ω θ) -
          ((farField k hX hXfin hR hXsub η₁ ω θ - bornFarField k η₁ ω θ) -
            (farField k hX hXfin hR hXsub η₂ ω θ - bornFarField k η₂ ω θ)) := by ring
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add (hM ω θ hω hθ) hR1)
  have h := norm_sub_le_of_bornFarField hk hXfin hvis (by positivity) hborn
  have hE := ewaldConst_nonneg k
  -- c ‖δ‖ ≤ E M + E L and E L ≤ (c/2) ‖δ‖
  have hEL : ewaldConst k * L ≤ c / 2 * ‖η₁ - η₂‖ := by
    have hδ := norm_nonneg (η₁ - η₂)
    calc ewaldConst k * L
        = (16 * ewaldConst k * measBound k X * greenBound k R * r) * ‖η₁ - η₂‖ / 2 := by
          rw [hL]; ring
      _ ≤ c * ‖η₁ - η₂‖ / 2 := by gcongr
      _ = c / 2 * ‖η₁ - η₂‖ := by ring
  have hmain : c / 2 * ‖η₁ - η₂‖ ≤ ewaldConst k * M := by nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith

/-- **Nonlinear uniqueness from real far fields:** equal exact far fields on `S² × S²` force
equal contrasts on the small ball of any class visible through the Ewald ball. -/
theorem eq_of_farField_eq {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 ≤ r)
    (hgr : 2 * (greenBound k R * r) ≤ 1)
    (hsmall : 16 * ewaldConst k * measBound k X * greenBound k R * r ≤ c)
    {η₁ η₂ : SupportedL2 X hX} (h₁ : ‖η₁‖ ≤ r) (h₂ : ‖η₂‖ ≤ r)
    (hvis : c * ‖η₁ - η₂‖ ≤
      ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) ((η₁ - η₂ : SupportedL2 X hX) :
        L2R 3)‖)
    (heq : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      farField k hX hXfin hR hXsub η₁ ω θ = farField k hX hXfin hR hXsub η₂ ω θ) :
    η₁ = η₂ := by
  have h := norm_sub_le_of_farField hk hXfin hR hXsub hc hr hgr hsmall h₁ h₂ hvis le_rfl
    fun ω θ hω hθ => by rw [heq ω θ hω hθ, sub_self, norm_zero]
  rw [mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- **The smallness conditions are satisfiable:** for `c > 0` there is `r > 0` with `2 g r ≤ 1`
and `A r ≤ c`. -/
theorem exists_small_radius {g A c : ℝ} (hg : 0 ≤ g) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ 2 * (g * r) ≤ 1 ∧ A * r ≤ c := by
  refine ⟨min (1 / (2 * (g + 1))) (c / (A + 1)), by positivity, ?_, ?_⟩
  · have h1 : min (1 / (2 * (g + 1))) (c / (A + 1)) ≤ 1 / (2 * (g + 1)) := min_le_left _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (g + 1))).mp h1
    have h3 : 0 ≤ min (1 / (2 * (g + 1))) (c / (A + 1)) := by positivity
    nlinarith
  · have h1 : min (1 / (2 * (g + 1))) (c / (A + 1)) ≤ c / (A + 1) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < A + 1)).mp h1
    have h3 : 0 ≤ min (1 / (2 * (g + 1))) (c / (A + 1)) := by positivity
    nlinarith

end Stability

/-! ### Section 6: Voxel and hat classes -/

section Classes

variable {κ : Type*} [Fintype κ] {X : Set R3} {hX : MeasurableSet X}

theorem jointMask_ewald_compl (k : ℝ) :
    (jointMask (fun _ : Unit => (ewaldBall k)ᶜ))ᶜ = ewaldBall k := by
  simp [jointMask, Set.iUnion_const]

/-- A class visible to the single band `ewaldBall k` (written as a one-view mask) has the margin
inequality for `P_{ewaldBall k}`. -/
theorem visible_ewald_of_visibleOn {V : Submodule ℂ (L2R 3)} {c : ℝ}
    (k : ℝ) (hV : VisibleOn (fun _ : Unit => (ewaldBall k)ᶜ)
      (fun _ => (measurableSet_ewaldBall k).compl) V c)
    {g : L2R 3} (hg : g ∈ V) :
    c * ‖g‖ ≤ ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) g‖ := by
  have h := hV ⟨g, hg⟩
  rwa [spectralProj_congr (jointMask_ewald_compl k)] at h

theorem ewald_compl_compl (k : ℝ) : closedBall (0 : R3) (|k| / π) ⊆
    ((fun _ : Unit => (ewaldBall k)ᶜ) ())ᶜ := by
  simp [ewaldBall]

/-- **Voxel margin through the Ewald ball:** mesh `≥ √3/4` wavelengths gives margin `(2/π)³`. -/
theorem voxel_visible_ewald {k : ℝ} {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ}
    (hn : Function.Injective n) (hmesh : Real.sqrt 3 / (2 * h) ≤ |k| / π)
    {g : L2R 3} (hg : g ∈ voxelClass hh n) :
    (2 / π) ^ 3 * ‖g‖ ≤ ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) g‖ :=
  visible_ewald_of_visibleOn k
    (visibleOn_voxelClass_of_closedBall hh hn _ _ (j₀ := ()) (by exact_mod_cast hmesh)
      (ewald_compl_compl k)) hg

/-- **Hat (Q1) margin through the Ewald ball:** mesh `≥ √3/4` wavelengths gives `(2/π)⁶`. -/
theorem hat_visible_ewald {k : ℝ} {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ}
    (hn : Function.Injective n) (hmesh : Real.sqrt 3 / (2 * h) ≤ |k| / π)
    {g : L2R 3} (hg : g ∈ hatClass hh n) :
    (2 / π) ^ (2 * 3) * ‖g‖ ≤ ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) g‖ :=
  visible_ewald_of_visibleOn k
    (visibleOn_hatClass_of_closedBall hh hn _ _ (j₀ := ()) (by exact_mod_cast hmesh)
      (ewald_compl_compl k)) hg

theorem coe_sub_mem {V : Submodule ℂ (L2R 3)} {η₁ η₂ : SupportedL2 X hX}
    (h₁ : (η₁ : L2R 3) ∈ V) (h₂ : (η₂ : L2R 3) ∈ V) :
    ((η₁ - η₂ : SupportedL2 X hX) : L2R 3) ∈ V := by
  rw [Submodule.coe_sub]; exact V.sub_mem h₁ h₂

/-- **Voxel contrasts from Born far fields on `S² × S²`, Lipschitz:**
`(2/π)³ ‖η₁ - η₂‖ ≤ ewaldConst k · sup_{S²×S²} |B_{η₁} - B_{η₂}|`. -/
theorem voxel_norm_sub_le_of_bornFarField {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤)
    {h : ℝ} (hh : 0 < h) {n : κ → Fin 3 → ℤ} (hn : Function.Injective n)
    (hmesh : Real.sqrt 3 / (2 * h) ≤ |k| / π) {η₁ η₂ : SupportedL2 X hX}
    (h₁ : (η₁ : L2R 3) ∈ voxelClass hh n) (h₂ : (η₂ : L2R 3) ∈ voxelClass hh n)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖bornFarField k η₁ ω θ - bornFarField k η₂ ω θ‖ ≤ M) :
    (2 / π) ^ 3 * ‖η₁ - η₂‖ ≤ ewaldConst k * M :=
  norm_sub_le_of_bornFarField hk hXfin (voxel_visible_ewald hh hn hmesh (coe_sub_mem h₁ h₂))
    hM0 hM

/-- **VOXEL CONTRASTS FROM EXACT FAR FIELDS ON `S² × S²`.** For voxel contrasts on a mesh of at
least `√3/4` wavelengths, in the ball `‖η‖ ≤ r` with `2 g r ≤ 1` and
`16 ewaldConst · m · g · r ≤ (2/π)³`:

  `‖η₁ - η₂‖ ≤ 2 (π/2)³ ewaldConst k · sup_{(ω,θ) ∈ S²×S²} |A_{η₁}(ω,θ) - A_{η₂}(ω,θ)|`. -/
theorem voxel_norm_sub_le_of_farField {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {h : ℝ} (hh : 0 < h)
    {n : κ → Fin 3 → ℤ} (hn : Function.Injective n) (hmesh : Real.sqrt 3 / (2 * h) ≤ |k| / π)
    {r : ℝ} (hr : 0 ≤ r) (hgr : 2 * (greenBound k R * r) ≤ 1)
    (hsmall : 16 * ewaldConst k * measBound k X * greenBound k R * r ≤ (2 / π) ^ 3)
    {η₁ η₂ : SupportedL2 X hX} (hv₁ : (η₁ : L2R 3) ∈ voxelClass hh n)
    (hv₂ : (η₂ : L2R 3) ∈ voxelClass hh n) (h₁ : ‖η₁‖ ≤ r) (h₂ : ‖η₂‖ ≤ r)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖farField k hX hXfin hR hXsub η₁ ω θ - farField k hX hXfin hR hXsub η₂ ω θ‖ ≤ M) :
    ‖η₁ - η₂‖ ≤ 2 * (π / 2) ^ 3 * ewaldConst k * M := by
  have h := norm_sub_le_of_farField hk hXfin hR hXsub (by positivity) hr hgr hsmall h₁ h₂
    (voxel_visible_ewald hh hn hmesh (coe_sub_mem hv₁ hv₂)) hM0 hM
  have he : 2 * ewaldConst k / (2 / π) ^ 3 * M = 2 * (π / 2) ^ 3 * ewaldConst k * M := by
    rw [div_eq_mul_inv, inv_two_div_pi_pow]; ring
  rwa [he] at h

/-- **Voxel uniqueness from exact far fields on `S² × S²`.** -/
theorem voxel_eq_of_farField_eq {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {h : ℝ} (hh : 0 < h)
    {n : κ → Fin 3 → ℤ} (hn : Function.Injective n) (hmesh : Real.sqrt 3 / (2 * h) ≤ |k| / π)
    {r : ℝ} (hr : 0 ≤ r) (hgr : 2 * (greenBound k R * r) ≤ 1)
    (hsmall : 16 * ewaldConst k * measBound k X * greenBound k R * r ≤ (2 / π) ^ 3)
    {η₁ η₂ : SupportedL2 X hX} (hv₁ : (η₁ : L2R 3) ∈ voxelClass hh n)
    (hv₂ : (η₂ : L2R 3) ∈ voxelClass hh n) (h₁ : ‖η₁‖ ≤ r) (h₂ : ‖η₂‖ ≤ r)
    (heq : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      farField k hX hXfin hR hXsub η₁ ω θ = farField k hX hXfin hR hXsub η₂ ω θ) :
    η₁ = η₂ :=
  eq_of_farField_eq hk hXfin hR hXsub (by positivity) hr hgr hsmall h₁ h₂
    (voxel_visible_ewald hh hn hmesh (coe_sub_mem hv₁ hv₂)) heq

/-- **HAT (Q1) CONTRASTS FROM EXACT FAR FIELDS ON `S² × S²`**, margin `(2/π)⁶`:

  `‖η₁ - η₂‖ ≤ 2 (π/2)⁶ ewaldConst k · sup_{S²×S²} |A_{η₁} - A_{η₂}|`. -/
theorem hat_norm_sub_le_of_farField {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {h : ℝ} (hh : 0 < h)
    {n : κ → Fin 3 → ℤ} (hn : Function.Injective n) (hmesh : Real.sqrt 3 / (2 * h) ≤ |k| / π)
    {r : ℝ} (hr : 0 ≤ r) (hgr : 2 * (greenBound k R * r) ≤ 1)
    (hsmall : 16 * ewaldConst k * measBound k X * greenBound k R * r ≤ (2 / π) ^ (2 * 3))
    {η₁ η₂ : SupportedL2 X hX} (hv₁ : (η₁ : L2R 3) ∈ hatClass hh n)
    (hv₂ : (η₂ : L2R 3) ∈ hatClass hh n) (h₁ : ‖η₁‖ ≤ r) (h₂ : ‖η₂‖ ≤ r)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖farField k hX hXfin hR hXsub η₁ ω θ - farField k hX hXfin hR hXsub η₂ ω θ‖ ≤ M) :
    ‖η₁ - η₂‖ ≤ 2 * (π / 2) ^ (2 * 3) * ewaldConst k * M := by
  have h := norm_sub_le_of_farField hk hXfin hR hXsub (by positivity) hr hgr hsmall h₁ h₂
    (hat_visible_ewald hh hn hmesh (coe_sub_mem hv₁ hv₂)) hM0 hM
  have he : 2 * ewaldConst k / (2 / π) ^ (2 * 3) * M =
      2 * (π / 2) ^ (2 * 3) * ewaldConst k * M := by
    rw [div_eq_mul_inv, inv_two_div_pi_pow]; ring
  rwa [he] at h

/-- **Non-vacuous form (voxels).** For every wavenumber `k ≠ 0`, bounded scatterer and voxel mesh
of at least `√3/4` wavelengths there is a radius `r > 0` such that on the ball `‖η‖ ≤ r` of the
voxel class the exact far fields on `S² × S²` determine the contrast with the Lipschitz constant
`2 (π/2)³ ewaldConst k`. -/
theorem voxel_exists_stability_radius {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {h : ℝ} (hh : 0 < h)
    {n : κ → Fin 3 → ℤ} (hn : Function.Injective n) (hmesh : Real.sqrt 3 / (2 * h) ≤ |k| / π) :
    ∃ r : ℝ, 0 < r ∧ ∀ η₁ η₂ : SupportedL2 X hX, (η₁ : L2R 3) ∈ voxelClass hh n →
      (η₂ : L2R 3) ∈ voxelClass hh n → ‖η₁‖ ≤ r → ‖η₂‖ ≤ r → ∀ M : ℝ, 0 ≤ M →
      (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
        ‖farField k hX hXfin hR hXsub η₁ ω θ - farField k hX hXfin hR hXsub η₂ ω θ‖ ≤ M) →
      ‖η₁ - η₂‖ ≤ 2 * (π / 2) ^ 3 * ewaldConst k * M := by
  have hA : 0 ≤ 16 * ewaldConst k * measBound k X * greenBound k R := by
    have := ewaldConst_nonneg k; have := measBound_nonneg k X; have := greenBound_nonneg k R
    positivity
  obtain ⟨r, hr0, hgr, hsmall⟩ :=
    exists_small_radius (greenBound_nonneg k R) hA (by positivity : (0 : ℝ) < (2 / π) ^ 3)
  exact ⟨r, hr0, fun η₁ η₂ hv₁ hv₂ h₁ h₂ M hM0 hM =>
    voxel_norm_sub_le_of_farField hk hXfin hR hXsub hh hn hmesh hr0.le hgr hsmall hv₁ hv₂ h₁ h₂
      hM0 hM⟩

/-- **Non-vacuous form (hat / Q1 elements)**, Lipschitz constant `2 (π/2)⁶ ewaldConst k`. -/
theorem hat_exists_stability_radius {k : ℝ} (hk : k ≠ 0) (hXfin : volume X ≠ ⊤) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {h : ℝ} (hh : 0 < h)
    {n : κ → Fin 3 → ℤ} (hn : Function.Injective n) (hmesh : Real.sqrt 3 / (2 * h) ≤ |k| / π) :
    ∃ r : ℝ, 0 < r ∧ ∀ η₁ η₂ : SupportedL2 X hX, (η₁ : L2R 3) ∈ hatClass hh n →
      (η₂ : L2R 3) ∈ hatClass hh n → ‖η₁‖ ≤ r → ‖η₂‖ ≤ r → ∀ M : ℝ, 0 ≤ M →
      (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
        ‖farField k hX hXfin hR hXsub η₁ ω θ - farField k hX hXfin hR hXsub η₂ ω θ‖ ≤ M) →
      ‖η₁ - η₂‖ ≤ 2 * (π / 2) ^ (2 * 3) * ewaldConst k * M := by
  have hA : 0 ≤ 16 * ewaldConst k * measBound k X * greenBound k R := by
    have := ewaldConst_nonneg k; have := measBound_nonneg k X; have := greenBound_nonneg k R
    positivity
  obtain ⟨r, hr0, hgr, hsmall⟩ :=
    exists_small_radius (greenBound_nonneg k R) hA (by positivity : (0 : ℝ) < (2 / π) ^ (2 * 3))
  exact ⟨r, hr0, fun η₁ η₂ hv₁ hv₂ h₁ h₂ M hM0 hM =>
    hat_norm_sub_le_of_farField hk hXfin hR hXsub hh hn hmesh hr0.le hgr hsmall hv₁ hv₂ h₁ h₂
      hM0 hM⟩

end Classes

end MathlibExt.Analysis.Scattering.EwaldFarFieldStability
