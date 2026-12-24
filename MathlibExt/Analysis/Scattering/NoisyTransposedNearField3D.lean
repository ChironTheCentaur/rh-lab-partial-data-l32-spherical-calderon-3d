/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound
public import MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D

/-!
# The transposed volume potential is small near the scatterer under noisy orthogonality

Rung R3a of the noisy plane-wave stability line (first step of the noisy dual Runge argument).
The exact dual Runge lemma `RungeDensityPropertyC3D.integral_mul_cgoWaveR_eq_zero` starts from
`∫_X g u^θ = 0` for every plane-wave total field `u^θ` of a non-resonant contrast `η`, builds the
transposed solution `h = transposeH g` (`h - η G h = g`), shows that the far field of the volume
potential `W = G h` vanishes, and concludes `W = 0` outside the ball by Rellich.

Here the orthogonality is only approximate, `‖∫_X g u^θ‖ ≤ ε`. The far-field computation is exact
(`farField_transposeH_eq`):

  `farFieldAmplitude3D k h 1 ω = (k²/4π) ∫_X g u^{-ω}`,

so the source `S = 1_X h` of `W = k² G S` has far-field data `|∫ S e^{-ik⟨·,ω⟩}| ≤ ε` on the unit
sphere (`integral_transposeSource_mul_exp`). The far-to-near-field estimates of rung R2
(`HelmholtzSpectralFactorFarField`, `HelmholtzVolumeGradientBound`) then bound `W` and its
derivative at every point `|x| ≥ R + d`. This is what the cutoff commutator of the noisy dual Runge
step needs on the shell where the cutoff varies.

## Main results

* `farField_transposeH_eq`: the far field of `G h` is `(k²/4π) ∫_X g u^{-ω}`, for every `g`.
* `helmholtzVolumeRaw_transposeH_eq`: `W(x) = k² ∫ G_k(x - y) S(y) dy`, `S = 1_X h`.
* `norm_helmholtzVolumeRaw_transposeH_le`: `|W(x)|` at `|x| ≥ R + d` from `ε`.
* `norm_fderiv_helmholtzVolumeRaw_transposeH_le`: `W` is differentiable at `|x| ≥ R + d` and
  `‖DW(x)‖` is bounded from `ε`.

Both bounds have the shape `k² (ε ^ (1 - L/τ) (‖S‖₁ e^{2kRe^τ}) ^ (L/τ) I₁ + e^{-π d K/2} ‖S‖₁ I₂)`
with the constants `I₁, I₂` of rung R2 and `L = log(1 + 4πK/k) ≤ τ`.

## Not in this file

The cutoff test identity with the commutator moved onto `W` and the noisy torus Parseval transfer
(rungs R3b, R3c), and the bound of `‖S‖₁` by `‖g‖`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField
open MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound

variable {k : ℝ} {X : Set R3} {hX : MeasurableSet X} {R : ℝ}

/-! ### The far field of the transposed potential -/

/-- **The far field of the transposed potential is a total-field pairing:** for a non-resonant
`η` and every `g ∈ L²(X)`, `farFieldAmplitude3D k h 1 ω = (k²/4π) ∫_X g u^{-ω}`,
`h = transposeH g`. -/
theorem farField_transposeH_eq (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (g : SupportedL2 X hX) (ω : R3) :
    farFieldAmplitude3D k (transposeH k hR hXsub η g) (oneX X) ω =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ y in X, (g : L2R 3) y * totalField k hX hR hXsub η (-ω) y := by
  obtain ⟨T, hT⟩ : ∃ T, T = helmholtzVolumeBilin k hX hR hXsub η := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = transposeU k hR hXsub η g := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = transposeH k hR hXsub η g := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = totalField k hX hR hXsub η (-ω) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = incidentPlaneWave k (-ω) X := ⟨_, rfl⟩
  rw [← hh, ← hu]
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hue : u - T u = e := by
    rw [hu, hT, he]; exact lsResolvent_spec hR hXsub η hunit _
  have hstep1 : ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
        ((h : L2R 3) y * oneX X y) =
      ∫ y in X, ((h : L2R 3) y * u y - (h : L2R 3) y * T u y) := by
    refine integral_congr_ae ?_
    filter_upwards [oneX_coeFn X, incidentPlaneWave_coeFn k (-ω) X, Lp.coeFn_sub u (T u)]
      with y h1 h2 h3
    have h4 : (e : R3 → ℂ) y = u y - T u y := by
      rw [← hue, h3, Pi.sub_apply]
    rw [← mul_sub, ← h4, he, h2, h1, planeWaveFun, inner_neg_right]
    push_cast
    ring_nf
  have hint1 := (integrable_eta_mul_u_X hXfin h u).1
  have hint2 := (integrable_eta_mul_u_X hXfin h (T u)).1
  have hstep2 : ∫ y in X, (h : L2R 3) y * u y =
      (∫ y in X, (g : L2R 3) y * u y) + ∫ y in X, U y * ((η : L2R 3) y * u y) := by
    refine Eq.trans ?_ (integral_add (integrable_eta_mul_u_X hXfin g u).1
      (integrable_lInf_mul_eta_mul hXsub U η u))
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (transposeH_coeFn hR hXsub η g), ae_restrict_mem hX]
      with y h1 hyX
    rw [hh, show ((transposeH k hR hXsub η g : SupportedL2 X hX) : L2R 3) y = _ from h1,
      Set.indicator_of_mem hyX, hU]
    ring
  have hstep3 : ∫ y in X, (h : L2R 3) y * T u y = ∫ y in X, U y * ((η : L2R 3) y * u y) := by
    have hsym := integral_dampedAbsorptionVolumeRaw_symm_two k 0 k hR hXsub h η (oneX X) u
    simp only [dampedAbsorptionVolumeRaw_zero] at hsym
    have hTu : (T u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] helmholtzVolumeRaw k η u := by
      rw [hT, helmholtzVolumeBilin_apply]
      exact helmholtzVolumeOp_coeFn k hX hR hXsub η u
    calc ∫ y in X, (h : L2R 3) y * T u y
        = ∫ y in X, helmholtzVolumeRaw k η u y * ((h : L2R 3) y * oneX X y) := by
          refine integral_congr_ae ?_
          filter_upwards [hTu, oneX_coeFn X] with y h1 h2
          rw [h1, h2]; ring
      _ = ∫ y in X, helmholtzVolumeRaw k h (oneX X) y * ((η : L2R 3) y * u y) := hsym
      _ = ∫ y in X, U y * ((η : L2R 3) y * u y) := by
          refine integral_congr_ae ?_
          filter_upwards [helmholtzVolumeRaw_transposeH_ae hR hXsub η hunit g] with y h1
          rw [hh, h1, hU]
  unfold farFieldAmplitude3D
  rw [hstep1, integral_sub hint1 hint2, hstep2, hstep3]
  ring

/-! ### The source of the transposed potential -/

/-- The source `S = 1_X h` of the transposed potential, `h = transposeH g`. -/
def transposeSource (k : ℝ) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η g : SupportedL2 X hX) : R3 → ℂ :=
  X.indicator fun y => ((transposeH k hR hXsub η g : SupportedL2 X hX) : L2R 3) y * oneX X y

theorem integrable_transposeSource (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η g : SupportedL2 X hX) : Integrable (transposeSource k hR hXsub η g) :=
  (integrableOn_mul_lInfR3 hR hXsub _ (oneX X)).integrable_indicator hX

theorem transposeSource_eq_zero (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η g : SupportedL2 X hX) (y : R3) (hy : R < ‖y‖) : transposeSource k hR hXsub η g y = 0 := by
  refine Set.indicator_of_notMem (fun hyX => ?_) _
  have := hXsub hyX
  rw [mem_closedBall, dist_zero_right] at this
  linarith

/-- The transposed potential is `k²` times the volume potential of its source on `ℝ³`. -/
theorem helmholtzVolumeRaw_transposeH_eq (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η g : SupportedL2 X hX) :
    helmholtzVolumeRaw k (transposeH k hR hXsub η g) (oneX X) = fun x =>
      ((k ^ 2 : ℝ) : ℂ) *
        ∫ y : R3, helmholtzGreen3D k (x - y) * transposeSource k hR hXsub η g y := by
  funext x
  rw [helmholtzVolumeRaw, ← integral_indicator hX]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [transposeSource]
  by_cases hy : y ∈ X
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]

/-- **The far-field data of the source is the total-field pairing:**
`∫ S(y) e^{-ik⟨y, ω⟩} dy = ∫_X g u^{-ω}`. -/
theorem integral_transposeSource_mul_exp (hk : k ≠ 0) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)) (g : SupportedL2 X hX)
    (ω : R3) :
    ∫ y : R3, transposeSource k hR hXsub η g y *
        Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ))) =
      ∫ y in X, (g : L2R 3) y * totalField k hX hR hXsub η (-ω) y := by
  have hπ := Real.pi_pos
  have hc : ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have h := farField_transposeH_eq hR hXsub η hunit g ω
  unfold farFieldAmplitude3D at h
  rw [← mul_right_inj' hc, ← h, transposeSource, ← integral_indicator hX]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ X
  · simp only [Set.indicator_of_mem hy]; ring
  · simp only [Set.indicator_of_notMem hy, zero_mul]

/-! ### Near-field bounds under noisy orthogonality -/

/-- **The transposed potential is small outside `B_{R+d}`.** Let `k > 0`, `η` non-resonant, and
`‖∫_X g u^θ‖ ≤ ε` for every unit `θ`. For `|x| ≥ R + d`, `d > 0`, `K ≥ k/π`, `0 < τ`,
`L = log(1 + 4πK/k) ≤ τ`:
`|W(x)| ≤ k² (ε ^ (1 - L/τ) (‖S‖₁ e^{2kRe^τ}) ^ (L/τ) ∫ B_d + e^{-π d K/2} ‖S‖₁ ∫ B_{d/2})`. -/
theorem norm_helmholtzVolumeRaw_transposeH_le (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)) (g : SupportedL2 X hX) {ε : ℝ}
    (horth : ∀ θ : R3, ‖θ‖ = 1 →
      ‖∫ y in X, (g : L2R 3) y * totalField k hX hR hXsub η θ y‖ ≤ ε)
    {d : ℝ} (hd : 0 < d) {x : R3} (hx : R + d ≤ ‖x‖) {K τ : ℝ} (hK : k / Real.pi ≤ K)
    (hτ : 0 < τ) (hKτ : Real.log (1 + 4 * Real.pi * K / k) ≤ τ) :
    ‖helmholtzVolumeRaw k (transposeH k hR hXsub η g) (oneX X) x‖ ≤
      k ^ 2 * (ε ^ (1 - Real.log (1 + 4 * Real.pi * K / k) / τ) *
          ((∫ y : R3, ‖transposeSource k hR hXsub η g y‖) * Real.exp (2 * k * R * Real.exp τ)) ^
            (Real.log (1 + 4 * Real.pi * K / k) / τ) *
          (∫ ξ : R2, helmholtzBoundRadial k d ‖ξ‖) +
        Real.exp (-(Real.pi * d * K / 2)) * (∫ y : R3, ‖transposeSource k hR hXsub η g y‖) *
          ∫ ξ : R2, helmholtzBoundRadial k (d / 2) ‖ξ‖) := by
  have hdata : ∀ ω : R3, ‖ω‖ = 1 →
      ‖∫ y : R3, transposeSource k hR hXsub η g y *
        Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤ ε := fun ω hω => by
    rw [integral_transposeSource_mul_exp hk.ne' hR hXsub η hunit g ω]
    exact horth (-ω) (by rw [norm_neg, hω])
  have hb := norm_integral_helmholtzGreen3D_mul_le_of_farField_of_norm hk hR
    (integrable_transposeSource hR hXsub η g) (transposeSource_eq_zero hR hXsub η g) hdata hd hx
    hK hτ hKτ
  rw [helmholtzVolumeRaw_transposeH_eq hR hXsub η g, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- **The gradient of the transposed potential is small outside `B_{R+d}`.** With the hypotheses
of `norm_helmholtzVolumeRaw_transposeH_le`, `W` is differentiable at `x` and
`‖DW(x)‖ ≤ k² (ε ^ (1 - L/τ) (‖S‖₁ e^{2kRe^τ}) ^ (L/τ) ∫ (4π|ξ|+k) B_d
  + e^{-π d K/2} ‖S‖₁ ∫ (4π|ξ|+k) B_{d/2})`. -/
theorem norm_fderiv_helmholtzVolumeRaw_transposeH_le (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)) (g : SupportedL2 X hX) {ε : ℝ}
    (horth : ∀ θ : R3, ‖θ‖ = 1 →
      ‖∫ y in X, (g : L2R 3) y * totalField k hX hR hXsub η θ y‖ ≤ ε)
    {d : ℝ} (hd : 0 < d) {x : R3} (hx : R + d ≤ ‖x‖) {K τ : ℝ} (hK : k / Real.pi ≤ K)
    (hτ : 0 < τ) (hKτ : Real.log (1 + 4 * Real.pi * K / k) ≤ τ) :
    DifferentiableAt ℝ (helmholtzVolumeRaw k (transposeH k hR hXsub η g) (oneX X)) x ∧
    ‖fderiv ℝ (helmholtzVolumeRaw k (transposeH k hR hXsub η g) (oneX X)) x‖ ≤
      k ^ 2 * (ε ^ (1 - Real.log (1 + 4 * Real.pi * K / k) / τ) *
          ((∫ y : R3, ‖transposeSource k hR hXsub η g y‖) * Real.exp (2 * k * R * Real.exp τ)) ^
            (Real.log (1 + 4 * Real.pi * K / k) / τ) *
          (∫ ξ : R2, (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k d ‖ξ‖) +
        Real.exp (-(Real.pi * d * K / 2)) * (∫ y : R3, ‖transposeSource k hR hXsub η g y‖) *
          ∫ ξ : R2, (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (d / 2) ‖ξ‖) := by
  have hdata : ∀ ω : R3, ‖ω‖ = 1 →
      ‖∫ y : R3, transposeSource k hR hXsub η g y *
        Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤ ε := fun ω hω => by
    rw [integral_transposeSource_mul_exp hk.ne' hR hXsub η hunit g ω]
    exact horth (-ω) (by rw [norm_neg, hω])
  obtain ⟨hdiff, hb⟩ := norm_fderiv_integral_helmholtzGreen3D_mul_le_of_farField_of_norm hk hR
    (integrable_transposeSource hR hXsub η g) (transposeSource_eq_zero hR hXsub η g) hdata hd hx
    hK hτ hKτ
  rw [helmholtzVolumeRaw_transposeH_eq hR hXsub η g]
  refine ⟨hdiff.const_mul _, ?_⟩
  rw [fderiv_const_mul hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D
