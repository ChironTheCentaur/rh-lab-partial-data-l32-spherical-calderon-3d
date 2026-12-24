/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CutoffTestIdentity3D
public import MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D
public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D
public import MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D

/-!
# Noisy dual Runge density (3D)

Rungs R3b and R3c of the noisy plane-wave stability line. The exact dual Runge lemma
`RungeDensityPropertyC3D.integral_mul_cgoWaveR_eq_zero` shows `∫_X g w = 0` for every CGO wave `w`
when `g` is orthogonal to all plane-wave total fields. Its proof tests the transposed volume
potential `W = G h` against Helmholtz eigenfunctions, using `W = 0` outside the ball.

Under noisy orthogonality `W` is only small outside the ball (rung R3a). Here the cutoff test
identity of `CutoffTestIdentity3D` (rung R3b) replaces the exact test identity, and the torus
Parseval argument is rerun with the commutator pairing as error (rung R3c). The error is EXACT:

  `∫_X g w = k⁻² ∫_{ℝ³} ρ w`,  `ρ = 2 ∇χ · ∇W + W Δχ` (supported on the cutoff shell),

and no resolvent bound is needed: the commutator part of the torus mode relation is the Fourier
coefficient of a fixed function, so it passes through Parseval as `∫ P r`.

## Main results

* `integral_mul_cgoWaveR_eq_of_testIdentity` (R3c, abstract): if a bounded compactly supported
  `V` equals `U` on `X`, `h = g + η U` on `X`, and `V` satisfies the cutoff test identity with error
  `ρ`, then `∫_X g w = k⁻² ∫ ρ w`.
* `cutoff_test_identity_volumeRaw` (R3b, concrete): the cutoff test identity for a volume
  potential that is differentiable with bounded derivative on the cutoff shell.
* `integral_mul_cgoWaveR_eq_commutator` : the two combined for the transposed potential.

* `norm_integral_mul_cgoWaveR_le` : the commutator pairing bounded by the far-field bounds of
  rung R3a on the cutoff shell, for every admissible spectral cut `K` and strip `τ`.
* `integral_norm_transposeSource_le` : the source mass `‖1_X h‖₁ ≤ C_S ‖g‖`.
* `noisyDualRunge` (R3c): `NoisyDualRunge` holds with the explicit modulus
  `noisyDualRungeModulus` (the infimum over spectral cuts `K ≥ k/π` of the shell bound), and
  `tendsto_noisyDualRungeModulus`: that modulus tends to `0` as `ε → 0`.
* `shellM₁_le_elem`, `shellM₂_le_elem` (rung `AG2`): the cutoff `χ` is the explicit `C^∞`
  radial cutoff of `SmoothRadialCutoff3D` (no `ContDiffBump`), so `sup ‖Dχ‖` and `sup ‖Δχ‖`
  have the elementary closed-form bounds `elemShellM₁3D (R + d) d`, `elemShellM₂3D (R + d) d`.

## Not in this file

R4 (choice of `s(δ)` and the `L²` estimate) and R5 (capstone clause).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyDualRunge3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace Laplacian SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.CutoffTestIdentity3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D

/-! ### R3b for a volume potential -/

section VolumeTest

/-- **Cutoff test identity for a volume potential (rung R3b).** For `W = G(η u)` differentiable
with bounded derivative on the shell `r₁ ≤ ‖x‖ ≤ r₂` (`R < r₁ ≤ r₂`) and a smooth cutoff `χ`
(`χ = 1` on `‖x‖ < r₁`, `χ = 0` on `‖x‖ > r₂`): for every smooth `E` with `(Δ + k²) E = -λ E`,
`λ ∫ χ W E = k² ∫_X η u E - ∫ ρ E`, `ρ = 2 ∇χ · ∇W + W Δχ`. -/
theorem cutoff_test_identity_volumeRaw (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u : LInfR3 X) {r₁ r₂ CD : ℝ} (hRr : R < r₁) (hr : r₁ ≤ r₂) (hCD : 0 ≤ CD)
    (hWd : ∀ x : R3, r₁ ≤ ‖x‖ → DifferentiableAt ℝ (helmholtzVolumeRaw k η u) x)
    (hDW : ∀ x : R3, r₁ ≤ ‖x‖ → ‖x‖ ≤ r₂ → ‖fderiv ℝ (helmholtzVolumeRaw k η u) x‖ ≤ CD)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ1 : ∀ x : R3, ‖x‖ < r₁ → χ x = 1)
    (hχ0 : ∀ x : R3, r₂ < ‖x‖ → χ x = 0)
    {E : R3 → ℂ} (hE : ContDiff ℝ (↑(⊤ : ℕ∞)) E) (lam : ℂ)
    (hEig : ∀ x, Δ E x + (k : ℂ) ^ 2 * E x = -lam * E x) :
    lam * ∫ x, χ x * helmholtzVolumeRaw k η u x * E x =
      (k : ℂ) ^ 2 * (∫ y in X, ((η : L2R 3) y * u y) * E y) -
        ∫ x, cutoffCommutator χ (helmholtzVolumeRaw k η u) x * E x := by
  have hr₂ : 0 < r₂ := by linarith
  have hXsub₂ : X ⊆ Metric.closedBall (0 : R3) r₂ :=
    hXsub.trans (closedBall_subset_closedBall (by linarith))
  have hS : ∫ y in X, ((η : L2R 3) y * u y) * E y =
      ∫ y, X.indicator (fun y => (η : L2R 3) y * u y) y * E y := by
    rw [← integral_indicator hX]
    congr 1
    funext y
    by_cases hy : y ∈ X
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  rw [hS]
  refine cutoff_test_identity hRr hCD (fun φ => ?_) (fun x hx => ?_)
    (aestronglyMeasurable_helmholtzVolumeRaw_volume k η u)
    (fun x hx => helmholtzVolumeRaw_norm_le_of_norm_le k hr₂ hXsub₂ η u hx) hWd hDW hχ hχ1 hχ0
    hE lam hEig
  · have h := helmholtz_volumeRaw_distributional k hR hXsub η u φ
    simp only [SchwartzMap.laplacian_apply] at h
    rw [h, ← integral_indicator hX]
    congr 2
    funext y
    by_cases hy : y ∈ X
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  · refine Set.indicator_of_notMem (fun hxX => ?_) _
    have := hXsub hxX
    rw [mem_closedBall, dist_zero_right] at this
    linarith

end VolumeTest

/-! ### R3c: the torus Parseval argument with a commutator error -/

section Core

/-- Integrability of a function bounded on `closedBall 0 r` and vanishing outside it. -/
theorem integrable_of_bound_closedBall' {F : R3 → ℂ} (hF : AEStronglyMeasurable F volume)
    {r C : ℝ} (h0 : ∀ x, r < ‖x‖ → F x = 0) (hb : ∀ x, ‖x‖ ≤ r → ‖F x‖ ≤ C) : Integrable F :=
  integrable_of_bound_closedBall hF h0 hb

/-- The CGO wave is integrable on every ball inside the box. -/
theorem integrableOn_cgoWaveR {R' : ℝ} (ζ : ComplexVec3) {b : OrthonormalBasis (Fin 3) ℝ R3}
    {L : ℝ} (hL : 0 < L) (hRL : 2 * R' < L) (r : L2Torus3) :
    IntegrableOn (cgoWaveR ζ b L r) (Metric.closedBall (0 : R3) R') := by
  have hfin : volume (Metric.closedBall (0 : R3) R') ≠ ⊤ := measure_closedBall_lt_top.ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict (Metric.closedBall (0 : R3) R')) :=
    isFiniteMeasure_restrict.mpr hfin
  exact (memLp_cgoWaveR measurableSet_closedBall (subset_refl _) ζ hL hRL r).integrable
    one_le_two

/-- `ρ · w` is integrable for `ρ` bounded and supported in a ball inside the box. -/
theorem integrable_mul_cgoWaveR {R' : ℝ} {ρ : R3 → ℂ} (hρm : AEStronglyMeasurable ρ volume)
    {Cρ : ℝ} (hρb : ∀ x, ‖ρ x‖ ≤ Cρ) (hρ0 : ∀ x, R' < ‖x‖ → ρ x = 0) (ζ : ComplexVec3)
    {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ} (hL : 0 < L) (hRL : 2 * R' < L)
    (r : L2Torus3) : Integrable (fun x => ρ x * cgoWaveR ζ b L r x) := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero
    (s := Metric.closedBall (0 : R3) R') ?_ fun x hx => ?_
  · exact (integrableOn_cgoWaveR ζ hL hRL r).bdd_mul hρm.restrict
      (Eventually.of_forall fun x => hρb x)
  · rw [hρ0 x (by rwa [mem_closedBall_zero_iff, not_le] at hx), zero_mul]

/-- **Noisy dual Runge identity (abstract form, rung R3c).** Let `η ∈ L^∞(X)`, `g, h ∈ L²(X)`,
`U ∈ L^∞(X)` with `h = g + η U` on `X`. Let `V` be bounded measurable, `V = 0` outside
`closedBall 0 R'`, `V = U` on `X`, and let `ρ` be bounded measurable, `ρ = 0` outside
`closedBall 0 R'`, such that for every smooth `E` with `(Δ + k²) E = -λ E`
`λ ∫ V E = k² ∫_X h E - ∫ ρ E`. Then for the CGO wave `w` of `η` (box `L > 2R'`)
`∫_X g w = (∫ ρ w) / k²`. -/
theorem integral_mul_cgoWaveR_eq_of_testIdentity {k : ℝ} (hk : 0 < k) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : LInfR3 X) (g h : SupportedL2 X hX) (U : LInfR3 X)
    (hhX : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      (h : L2R 3) y = (g : L2R 3) y + η y * U y)
    {R' : ℝ} (hRR : R ≤ R') {V ρ : R3 → ℂ} (hVm : AEStronglyMeasurable V volume) {CV : ℝ}
    (hVb : ∀ x, ‖V x‖ ≤ CV) (hV0 : ∀ x, R' < ‖x‖ → V x = 0)
    (hVU : V =ᵐ[(volume : Measure R3).restrict X] U)
    (hρm : AEStronglyMeasurable ρ volume) {Cρ : ℝ} (hρb : ∀ x, ‖ρ x‖ ≤ Cρ)
    (hρ0 : ∀ x, R' < ‖x‖ → ρ x = 0)
    (htest : ∀ E : R3 → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) E → ∀ lam : ℂ,
      (∀ x, Δ E x + (k : ℂ) ^ 2 * E x = -lam * E x) →
      lam * ∫ x, V x * E x = (k : ℂ) ^ 2 * (∫ y in X, (h : L2R 3) y * E y) - ∫ x, ρ x * E x)
    {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R' < L)
    (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) :
    ∫ y in X, (g : L2R 3) y * cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) y =
      (∫ x, ρ x * cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) x) / (k : ℂ) ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r, r = cgoRemainderG ζ b k hX η hadm hL := ⟨_, rfl⟩
  rw [← hr]
  obtain ⟨wR, hwR⟩ : ∃ wR : R3 → ℂ, wR = cgoWaveR ζ b L r := ⟨_, rfl⟩
  rw [← hwR]
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hk2 : ((k : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 hk0
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := isFiniteMeasure_restrict.mpr hXfin
  have hXsub' : X ⊆ Metric.closedBall (0 : R3) R' := hXsub.trans (closedBall_subset_closedBall hRR)
  have hRL0 : 2 * R < L := lt_of_le_of_lt (by linarith) hRL
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL0 b)
  have hballbox : Metric.closedBall (0 : R3) R' ⊆ boxSet b L := closedBall_subset_boxSet hRL b
  have hL3 : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL 3).ne'
  have hout : ∀ x : R3, x ∉ boxSet b L → R' < ‖x‖ := fun x hx => by
    by_contra hcon
    exact hx (hballbox (by rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.mp hcon))
  -- bounds on the CGO plane wave
  obtain ⟨CE, hCE⟩ : ∃ CE, CE = Real.exp (‖ζ.im‖ * R') := ⟨_, rfl⟩
  have hCE0 : 0 ≤ CE := hCE ▸ (Real.exp_pos _).le
  have hE0bd : ∀ x : R3, ‖x‖ ≤ R' → ‖cgoPlaneWave ζ x‖ ≤ CE := fun x hx => by
    rw [hCE]
    exact (norm_cgoPlaneWave_le ζ x).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
  have hE0X : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖cgoPlaneWave ζ y‖ ≤ CE := by
    filter_upwards [ae_restrict_mem hX] with y hy
    exact hE0bd y (by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub' hy)
  have hE0meas : Continuous (cgoPlaneWave ζ) := continuous_cgoPlaneWave ζ
  have hpmeas : Measurable (halfPhase b L) := measurable_halfPhase b L
  have hrX := memLp_comp_boxToTorus_restrict hL hXbox r
  have hhL2 : MemLp (fun y => (h : L2R 3) y) 2 ((volume : Measure R3).restrict X) :=
    (Lp.memLp (h : L2R 3)).restrict X
  have hwL2 : MemLp wR 2 ((volume : Measure R3).restrict X) := by
    rw [hwR]; exact memLp_cgoWaveR hX hXsub ζ hL hRL0 r
  -- `ρ`-pairings are integrable
  have hρE0 : Integrable (fun x => ρ x * cgoPlaneWave ζ x) := by
    refine integrable_of_bound_closedBall' (hρm.mul hE0meas.aestronglyMeasurable) (r := R')
      (C := Cρ * CE) (fun x hx => by rw [hρ0 x hx, zero_mul]) (fun x hx => ?_)
    rw [norm_mul]
    exact mul_le_mul (hρb x) (hE0bd x hx) (norm_nonneg _) ((norm_nonneg _).trans (hρb x))
  have hρw : Integrable (fun x => ρ x * wR x) := by
    rw [hwR]; exact integrable_mul_cgoWaveR hρm hρb hρ0 ζ hL hRL r
  have hρE0pr : Integrable (fun x => ρ x * (cgoPlaneWave ζ x *
      (halfPhase b L x * r (boxToTorus b L x)))) := by
    refine (hρw.sub hρE0).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, hwR, cgoWaveR]
    ring
  -- Step 1: `∫_X h e^{iζ·x} = (∫ ρ e^{iζ·x}) / k²`
  have hI1 : ∫ y in X, (h : L2R 3) y * cgoPlaneWave ζ y =
      (∫ x, ρ x * cgoPlaneWave ζ x) / (k : ℂ) ^ 2 := by
    have hP := htest (cgoPlaneWave ζ) (contDiff_cgoPlaneWave ζ) 0 (fun x => by
      have := laplacian_cgoPlaneWave ζ x
      rw [hζ] at this
      linear_combination this)
    rw [zero_mul] at hP
    rw [eq_div_iff hk2]
    linear_combination -hP
  -- Step 2: the Parseval chain with the commutator error
  obtain ⟨FA, hFA⟩ : ∃ FA : R3 → ℂ,
      FA = X.indicator (fun y => (h : L2R 3) y * cgoPlaneWave ζ y * halfPhase b L y) :=
    ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : UnitAddTorus (Fin 3) → ℂ, A = fun τ => FA (torusToBox b L τ) :=
    ⟨_, rfl⟩
  obtain ⟨FK, hFK⟩ : ∃ FK : R3 → ℂ,
      FK = fun y => V y * cgoPlaneWave ζ y * halfPhase b L y / (k : ℂ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : UnitAddTorus (Fin 3) → ℂ, K = fun τ => FK (torusToBox b L τ) :=
    ⟨_, rfl⟩
  obtain ⟨FP, hFP⟩ : ∃ FP : R3 → ℂ,
      FP = fun y => ρ y * cgoPlaneWave ζ y * halfPhase b L y / (k : ℂ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : UnitAddTorus (Fin 3) → ℂ, P = fun τ => FP (torusToBox b L τ) :=
    ⟨_, rfl⟩
  have hFAmem : MemLp FA 2 volume := by
    have hmeas : AEStronglyMeasurable FA volume := by
      rw [hFA, aestronglyMeasurable_indicator_iff hX]
      exact ((Lp.aestronglyMeasurable (h : L2R 3)).restrict.mul
        hE0meas.aestronglyMeasurable).mul hpmeas.aestronglyMeasurable
    refine ((Lp.memLp (h : L2R 3)).const_mul (CE : ℂ)).of_le hmeas
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ X
    · have hyR : ‖y‖ ≤ R' := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hXsub' hy
      rw [hFA, Set.indicator_of_mem hy, norm_mul, norm_mul, norm_halfPhase, mul_one, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hCE0, mul_comm CE]
      exact mul_le_mul_of_nonneg_left (hE0bd y hyR) (norm_nonneg _)
    · rw [hFA, Set.indicator_of_notMem hy, norm_zero]; positivity
  have hAmem : MemLp A 2 torusMeasure3 := by
    rw [hA]; exact memLp_comp_torusToBox hL (hFAmem.restrict _)
  have hbd3 : ∀ {F : R3 → ℂ} {C : ℝ}, (∀ x, ‖F x‖ ≤ C) → (∀ x, R' < ‖x‖ → F x = 0) →
      ∀ x, ‖F x * cgoPlaneWave ζ x * halfPhase b L x / (k : ℂ) ^ 2‖ ≤ C * CE / k ^ 2 := by
    intro F C hFb hF0 x
    rw [norm_div, norm_mul, norm_mul, norm_halfPhase, mul_one, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    by_cases hx : ‖x‖ ≤ R'
    · exact mul_le_mul (hFb x) (hE0bd x hx) (norm_nonneg _) ((norm_nonneg _).trans (hFb x))
    · rw [hF0 x (lt_of_not_ge hx), norm_zero, zero_mul]
      exact mul_nonneg ((norm_nonneg _).trans (hFb x)) hCE0
  have hFKmeas : AEStronglyMeasurable FK volume := by
    rw [hFK]
    exact aestronglyMeasurable_div_const'
      ((hVm.mul hE0meas.aestronglyMeasurable).mul hpmeas.aestronglyMeasurable) _
  have hFPmeas : AEStronglyMeasurable FP volume := by
    rw [hFP]
    exact aestronglyMeasurable_div_const'
      ((hρm.mul hE0meas.aestronglyMeasurable).mul hpmeas.aestronglyMeasurable) _
  have hKmem : MemLp K 2 torusMeasure3 := by
    rw [hK]
    exact MemLp.of_bound
      (hFKmeas.comp_quasiMeasurePreserving (quasiMeasurePreserving_torusToBox hL))
      (CV * CE / k ^ 2) (Eventually.of_forall fun τ => by
        rw [hFK]; exact hbd3 hVb hV0 _)
  have hPmem : MemLp P 2 torusMeasure3 := by
    rw [hP]
    exact MemLp.of_bound
      (hFPmeas.comp_quasiMeasurePreserving (quasiMeasurePreserving_torusToBox hL))
      (Cρ * CE / k ^ 2) (Eventually.of_forall fun τ => by
        rw [hFP]; exact hbd3 hρb hρ0 _)
  have hAPmem : MemLp (fun τ => A τ - P τ) 2 torusMeasure3 := hAmem.sub hPmem
  have hmF : ∀ (n : Fin 3 → ℤ) τ, ‖UnitAddTorus.mFourier n τ‖ ≤ 1 := fun n τ =>
    ((UnitAddTorus.mFourier n).norm_coe_le_norm τ).trans_eq UnitAddTorus.mFourier_norm
  have hmode : ∀ n, ∫ τ, UnitAddTorus.mFourier n τ * (A τ - P τ) ∂torusMeasure3 =
      faddeevEigG ζ b L n * ∫ τ, UnitAddTorus.mFourier n τ * K τ ∂torusMeasure3 := by
    intro n
    obtain ⟨En, hEn⟩ : ∃ En : R3 → ℂ, En = fun y => cgoPlaneWave ζ y * shiftedMode b L n y :=
      ⟨_, rfl⟩
    have hEnc : Continuous En := by
      rw [hEn]; exact (contDiff_cgoPlaneWave_mul_shiftedMode ζ b L n).continuous
    have hAn : ∫ τ, UnitAddTorus.mFourier n τ * A τ ∂torusMeasure3 =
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
    have hboxint : ∀ F : R3 → ℂ, AEStronglyMeasurable F volume →
        (∀ x, R' < ‖x‖ → F x = 0) →
        ∫ τ, (fun y => F y * En y / (k : ℂ) ^ 2) (torusToBox b L τ) ∂torusMeasure3 =
          (L ^ 3)⁻¹ • ((∫ y, F y * En y) / (k : ℂ) ^ 2) := by
      intro F hFm hF0
      rw [integral_torusToBox b hL (f := fun y => F y * En y / (k : ℂ) ^ 2)
          (aestronglyMeasurable_div_const' (hFm.mul hEnc.aestronglyMeasurable) _).restrict,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [hF0 x (hout x hx), zero_mul, zero_div]),
        integral_div]
    have hKn : ∫ τ, UnitAddTorus.mFourier n τ * K τ ∂torusMeasure3 =
        (L ^ 3)⁻¹ • ((∫ y, V y * En y) / (k : ℂ) ^ 2) := by
      rw [← hboxint V hVm hV0]
      congr 1
      funext τ
      simp only [hK, hFK, hEn, shiftedMode_torusToBox hL]
      ring
    have hPn : ∫ τ, UnitAddTorus.mFourier n τ * P τ ∂torusMeasure3 =
        (L ^ 3)⁻¹ • ((∫ y, ρ y * En y) / (k : ℂ) ^ 2) := by
      rw [← hboxint ρ hρm hρ0]
      congr 1
      funext τ
      simp only [hP, hFP, hEn, shiftedMode_torusToBox hL]
      ring
    have hmFm : ∀ m : Fin 3 → ℤ, AEStronglyMeasurable (fun τ => UnitAddTorus.mFourier m τ)
        torusMeasure3 := fun m => (UnitAddTorus.mFourier m).continuous.aestronglyMeasurable
    have hsplit : ∫ τ, UnitAddTorus.mFourier n τ * (A τ - P τ) ∂torusMeasure3 =
        (∫ τ, UnitAddTorus.mFourier n τ * A τ ∂torusMeasure3) -
          ∫ τ, UnitAddTorus.mFourier n τ * P τ ∂torusMeasure3 := by
      rw [← integral_sub ((hAmem.integrable one_le_two).bdd_mul (hmFm n)
          (Eventually.of_forall (hmF n)))
        ((hPmem.integrable one_le_two).bdd_mul (hmFm n) (Eventually.of_forall (hmF n)))]
      congr 1
      funext τ
      ring
    have key := htest En (by rw [hEn]; exact contDiff_cgoPlaneWave_mul_shiftedMode ζ b L n)
      (faddeevEigG ζ b L n) (fun x => by
        rw [hEn]; exact helmholtz_planeWave_mul_shiftedModeG ζ b hζ L n x)
    rw [hsplit, hAn, hPn, hKn, Complex.real_smul, Complex.real_smul, Complex.real_smul]
    field_simp
    linear_combination (-((1 / L ^ 3 : ℝ) : ℂ)) * key
  -- fixed-point equation of the remainder and Parseval
  obtain ⟨Mr, hMr⟩ : ∃ Mr : L2Torus3, Mr = torusContrastMulCLM k hX η b hL r := ⟨_, rfl⟩
  obtain ⟨src, hsrc⟩ : ∃ src : L2Torus3, src = torusSource k hX η b hL := ⟨_, rfl⟩
  have hfix : r = faddeevTorusOpG ζ b hadm hL (Mr + src) := by
    have hsol := cgoRemainderG_solves ζ b k hX η hadm hL hc
    rw [hMr, hsrc, map_add, hr, ← hsol]
    abel
  have hPars := integral_mul_faddeevTorusOpG hadm hL hAPmem hKmem hmode (Mr + src)
  rw [← hfix] at hPars
  have hsrc_ae : (src : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3] fun τ =>
      conj (halfPhase b L (torusToBox b L τ)) * torusContrastFun k η b L τ := by
    rw [hsrc]; unfold torusSource; exact MemLp.coeFn_toLp _
  have hAr : Integrable (fun τ => A τ * r τ) torusMeasure3 := hAmem.integrable_mul (Lp.memLp r)
  have hPr : Integrable (fun τ => P τ * r τ) torusMeasure3 := hPmem.integrable_mul (Lp.memLp r)
  have hAPr : ∫ τ, (A τ - P τ) * r τ ∂torusMeasure3 =
      (∫ τ, A τ * r τ ∂torusMeasure3) - ∫ τ, P τ * r τ ∂torusMeasure3 := by
    rw [← integral_sub hAr hPr]
    congr 1
    funext τ
    ring
  have hLHS : ∫ y in X, (h : L2R 3) y * (cgoPlaneWave ζ y *
        (halfPhase b L y * r (boxToTorus b L y))) =
      ((L ^ 3 : ℝ) : ℂ) * ∫ τ, A τ * r τ ∂torusMeasure3 := by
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
  have hrbox : MemLp (fun x => r (boxToTorus b L x)) 2
      ((volume : Measure R3).restrict (boxSet b L)) :=
    (memLp_comp_boxToTorus hL (Lp.memLp r)).mono_measure (Measure.restrict_mono subset_rfl le_rfl)
  have hPLHS : (∫ x, ρ x * (cgoPlaneWave ζ x * (halfPhase b L x * r (boxToTorus b L x)))) /
        (k : ℂ) ^ 2 = ((L ^ 3 : ℝ) : ℂ) * ∫ τ, P τ * r τ ∂torusMeasure3 := by
    have hpt : ∀ τ, P τ * r τ = (fun y => ρ y * (cgoPlaneWave ζ y *
        (halfPhase b L y * r (boxToTorus b L y))) / (k : ℂ) ^ 2) (torusToBox b L τ) := by
      intro τ
      simp only [hP, hFP, boxToTorus_torusToBox hL]
      ring
    simp_rw [hpt]
    rw [integral_torusToBox b hL (f := fun y => ρ y * (cgoPlaneWave ζ y *
        (halfPhase b L y * r (boxToTorus b L y))) / (k : ℂ) ^ 2)
        (aestronglyMeasurable_div_const' (hρm.restrict.mul (hE0meas.aestronglyMeasurable.mul
          (hpmeas.aestronglyMeasurable.mul hrbox.aestronglyMeasurable))) _),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [hρ0 x (hout x hx), zero_mul, zero_div]),
      integral_div, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hL3,
      one_mul]
  have hRHS : ∫ τ, K τ * (Mr + src) τ ∂torusMeasure3 =
      ((L ^ 3)⁻¹ : ℝ) • ∫ y in X, η y * V y * wR y := by
    have hpt : ∀ᵐ τ ∂torusMeasure3, K τ * (Mr + src) τ =
        X.indicator (fun y => η y * V y * wR y) (torusToBox b L τ) := by
      filter_upwards [Lp.coeFn_add Mr src, torusContrastMulCLM_coeFn k hX η b hL r, hsrc_ae]
        with τ h1 h2 h3
      rw [h1, Pi.add_apply, hMr, h2, h3]
      by_cases hx : torusToBox b L τ ∈ X
      · have hpc : halfPhase b L (torusToBox b L τ) *
            conj (halfPhase b L (torusToBox b L τ)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_halfPhase]; simp
        simp only [hK, hFK, torusContrastFun, Set.indicator_of_mem hx, hwR, cgoWaveR,
          boxToTorus_torusToBox hL]
        push_cast
        field_simp
        linear_combination (V (torusToBox b L τ) * cgoPlaneWave ζ (torusToBox b L τ) *
          η (torusToBox b L τ)) * hpc
      · simp only [torusContrastFun, Set.indicator_of_notMem hx]
        ring
    rw [integral_congr_ae hpt, integral_torusToBox b hL
      (f := X.indicator (fun y => η y * V y * wR y)) (aestronglyMeasurable_indicator_box hX
        hXbox (((Lp.aestronglyMeasurable η).mul hVm.restrict).mul hwL2.aestronglyMeasurable)),
      setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox]
  have hI2 : ∫ y in X, (h : L2R 3) y * (cgoPlaneWave ζ y *
        (halfPhase b L y * r (boxToTorus b L y))) =
      (∫ y in X, η y * V y * wR y) +
        (∫ x, ρ x * (cgoPlaneWave ζ x * (halfPhase b L x * r (boxToTorus b L x)))) /
          (k : ℂ) ^ 2 := by
    rw [hLHS, hPLHS, show (∫ τ, A τ * r τ ∂torusMeasure3) =
      (∫ τ, (A τ - P τ) * r τ ∂torusMeasure3) + ∫ τ, P τ * r τ ∂torusMeasure3 by
        rw [hAPr]; ring, hPars, hRHS, Complex.real_smul, mul_add, ← mul_assoc,
      Complex.ofReal_inv, mul_inv_cancel₀ hL3, one_mul]
  -- Step 3: assemble
  have hE0L2 : MemLp (cgoPlaneWave ζ) 2 ((volume : Measure R3).restrict X) :=
    MemLp.of_bound hE0meas.aestronglyMeasurable CE hE0X
  have hηbd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖η y‖ ≤ ‖η‖ :=
    ae_norm_le_LInfR3_norm η
  have hUbd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖U y‖ ≤ ‖U‖ :=
    ae_norm_le_LInfR3_norm U
  have hηU : MemLp (fun y => η y * U y) 2 ((volume : Measure R3).restrict X) := by
    refine MemLp.of_bound ((Lp.aestronglyMeasurable η).mul (Lp.aestronglyMeasurable U))
      (‖η‖ * ‖U‖) ?_
    filter_upwards [hηbd, hUbd] with y h1 h2
    rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  have hphr : MemLp (fun y => cgoPlaneWave ζ y * (halfPhase b L y * r (boxToTorus b L y))) 2
      ((volume : Measure R3).restrict X) :=
    memLp_mul_of_bound (memLp_mul_of_bound hrX hpmeas.aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_halfPhase b L x).le))
      hE0meas.aestronglyMeasurable hE0X
  have hint_hw : Integrable (fun y => (h : L2R 3) y * wR y) ((volume : Measure R3).restrict X) :=
    hhL2.integrable_mul hwL2
  have hint_ηUw : Integrable (fun y => η y * U y * wR y) ((volume : Measure R3).restrict X) :=
    hηU.integrable_mul hwL2
  have hint_hE0 : Integrable (fun y => (h : L2R 3) y * cgoPlaneWave ζ y)
      ((volume : Measure R3).restrict X) := hhL2.integrable_mul hE0L2
  have hint_hphr : Integrable (fun y => (h : L2R 3) y *
      (cgoPlaneWave ζ y * (halfPhase b L y * r (boxToTorus b L y))))
      ((volume : Measure R3).restrict X) := hhL2.integrable_mul hphr
  have hsplit_h : ∫ y in X, (h : L2R 3) y * wR y =
      (∫ y in X, (h : L2R 3) y * cgoPlaneWave ζ y) + ∫ y in X, (h : L2R 3) y *
        (cgoPlaneWave ζ y * (halfPhase b L y * r (boxToTorus b L y))) := by
    rw [← integral_add hint_hE0 hint_hphr]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hwR, cgoWaveR]
    ring
  have hVUint : ∫ y in X, η y * V y * wR y = ∫ y in X, η y * U y * wR y := by
    refine integral_congr_ae ?_
    filter_upwards [hVU] with y hy
    rw [hy]
  have hg : ∫ y in X, (g : L2R 3) y * wR y =
      (∫ y in X, (h : L2R 3) y * wR y) - ∫ y in X, η y * U y * wR y := by
    rw [← integral_sub hint_hw hint_ηUw]
    refine integral_congr_ae ?_
    filter_upwards [hhX] with y hy
    rw [hy]
    ring
  have hρsplit : ∫ x, ρ x * wR x = (∫ x, ρ x * cgoPlaneWave ζ x) +
      ∫ x, ρ x * (cgoPlaneWave ζ x * (halfPhase b L x * r (boxToTorus b L x))) := by
    rw [← integral_add hρE0 hρE0pr]
    congr 1
    funext x
    simp only [hwR, cgoWaveR]
    ring
  rw [hg, hsplit_h, hI1, hI2, hVUint, hρsplit]
  ring

end Core

/-! ### R3b + R3c for the transposed potential -/

section Transposed

open MathlibExt.Analysis.Scattering.NoisyTransposedNearField3D
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum

/-- The commutator is measurable when `W` is. -/
theorem aestronglyMeasurable_cutoffCommutator {χ W : R3 → ℂ} (hχ2 : ContDiff ℝ 2 χ)
    (hWm : AEStronglyMeasurable W volume) :
    AEStronglyMeasurable (cutoffCommutator χ W) volume := by
  have hc : ∀ i, Continuous (fun y => fderiv ℝ χ y (e3 i)) := fun i =>
    (hχ2.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hm : ∀ i, Measurable (fun y => fderiv ℝ W y (e3 i)) := fun i =>
    measurable_fderiv_apply_const ℝ W _
  have h : cutoffCommutator χ W = fun x =>
      2 * (fderiv ℝ χ x (e3 0) * fderiv ℝ W x (e3 0) + fderiv ℝ χ x (e3 1) * fderiv ℝ W x (e3 1) +
        fderiv ℝ χ x (e3 2) * fderiv ℝ W x (e3 2)) + W x * Δ χ x := by
    funext x
    rw [cutoffCommutator, Fin.sum_univ_three]
  rw [h]
  exact (aestronglyMeasurable_const.mul
    ((((hc 0).aestronglyMeasurable.mul (hm 0).aestronglyMeasurable).add
      ((hc 1).aestronglyMeasurable.mul (hm 1).aestronglyMeasurable)).add
      ((hc 2).aestronglyMeasurable.mul (hm 2).aestronglyMeasurable))).add
    (hWm.mul (continuous_laplacian_of_contDiff hχ2).aestronglyMeasurable)

/-- The shape of the near-field bounds of rung R3a on `‖x‖ ≥ R + d`: data `ε`, source mass `S`,
spectral cut `K`, strip width `τ`, radial integrals `I₁, I₂`:
`k² (ε^{1-L/τ} (S e^{2kRe^τ})^{L/τ} I₁ + e^{-πdK/2} S I₂)`, `L = log(1 + 4πK/k)`. -/
def farFieldShellBound (k R d ε S K τ I₁ I₂ : ℝ) : ℝ :=
  k ^ 2 * (ε ^ (1 - Real.log (1 + 4 * Real.pi * K / k) / τ) *
      (S * Real.exp (2 * k * R * Real.exp τ)) ^ (Real.log (1 + 4 * Real.pi * K / k) / τ) * I₁ +
    Real.exp (-(Real.pi * d * K / 2)) * S * I₂)

/-- The radial integrals of the value bound of rung R3a. -/
def valueIntegral (k d : ℝ) : ℝ := ∫ ξ : R2, helmholtzBoundRadial k d ‖ξ‖

/-- The radial integrals of the gradient bound of rung R3a. -/
def gradientIntegral (k d : ℝ) : ℝ :=
  ∫ ξ : R2, (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k d ‖ξ‖

theorem admissible_default {k : ℝ} (hk : 0 < k) :
    0 < Real.log (1 + 4 * Real.pi * (k / Real.pi) / k) + 1 ∧
    Real.log (1 + 4 * Real.pi * (k / Real.pi) / k) ≤
      Real.log (1 + 4 * Real.pi * (k / Real.pi) / k) + 1 := by
  have hπ := Real.pi_pos
  have h1 : 0 ≤ Real.log (1 + 4 * Real.pi * (k / Real.pi) / k) :=
    Real.log_nonneg (by have : 0 ≤ 4 * Real.pi * (k / Real.pi) / k := by positivity
                        linarith)
  constructor <;> linarith

/-- **Noisy dual Runge identity for the transposed potential (R3b + R3c).** Let `η ∈ L^∞(X)` be
non-resonant at `k > 0` and `‖∫_X g u^θ‖ ≤ ε` for every unit `θ`. Let `χ` be a smooth cutoff,
`χ = 1` on `‖x‖ < R + d`, `χ = 0` on `‖x‖ > R + 2d` (`d > 0`), and let the box satisfy
`L > 2(R + 2d)`. Then for the CGO wave `w` of `η`
`∫_X g w = k⁻² ∫ ρ w`, `ρ = 2 ∇χ · ∇W + W Δχ`, `W = G h` the transposed potential. -/
theorem integral_mul_cgoWaveR_eq_commutator {k : ℝ} (hk : 0 < k) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (g : SupportedL2 X hX) {ε : ℝ}
    (horth : ∀ θ : R3, ‖θ‖ = 1 → ‖∫ y in X, (g : L2R 3) y *
      totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) θ y‖ ≤ ε)
    {d : ℝ} (hd : 0 < d) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχ1 : ∀ x : R3, ‖x‖ < R + d → χ x = 1) (hχ0 : ∀ x : R3, R + 2 * d < ‖x‖ → χ x = 0)
    {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * (R + 2 * d) < L)
    (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) :
    ∫ y in X, (g : L2R 3) y * cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) y =
      (∫ x, cutoffCommutator χ (helmholtzVolumeRaw k
          (transposeH k hR hXsub (lInfToSupportedL2 hX hR hXsub η) g) (oneX X)) x *
        cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) x) / (k : ℂ) ^ 2 := by
  obtain ⟨ηs, hηs⟩ : ∃ ηs, ηs = lInfToSupportedL2 hX hR hXsub η := ⟨_, rfl⟩
  rw [← hηs] at hunit horth ⊢
  obtain ⟨h, hh⟩ : ∃ h, h = transposeH k hR hXsub ηs g := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = transposeU k hR hXsub ηs g := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : R3 → ℂ, W = helmholtzVolumeRaw k h (oneX X) := ⟨_, rfl⟩
  rw [← hh, ← hW]
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hr₂ : 0 < R + 2 * d := by linarith
  have hXsub₂ : X ⊆ Metric.closedBall (0 : R3) (R + 2 * d) :=
    hXsub.trans (closedBall_subset_closedBall (by linarith))
  -- the gradient of `W` on the shell, from rung R3a
  obtain ⟨hτ, hKτ⟩ := admissible_default hk
  have hR3a : ∀ x : R3, R + d ≤ ‖x‖ → DifferentiableAt ℝ W x ∧
      ‖fderiv ℝ W x‖ ≤ farFieldShellBound k R d ε
        (∫ y : R3, ‖transposeSource k hR hXsub ηs g y‖) (k / Real.pi)
        (Real.log (1 + 4 * Real.pi * (k / Real.pi) / k) + 1) (gradientIntegral k d)
        (gradientIntegral k (d / 2)) := by
    intro x hx
    rw [hW, hh]
    exact norm_fderiv_helmholtzVolumeRaw_transposeH_le hk hR hXsub ηs hunit g horth hd hx le_rfl
      hτ hKτ
  obtain ⟨CD, hCD⟩ : ∃ CD, CD = max (farFieldShellBound k R d ε
      (∫ y : R3, ‖transposeSource k hR hXsub ηs g y‖) (k / Real.pi)
      (Real.log (1 + 4 * Real.pi * (k / Real.pi) / k) + 1) (gradientIntegral k d)
      (gradientIntegral k (d / 2))) 0 := ⟨_, rfl⟩
  have hCD0 : 0 ≤ CD := hCD ▸ le_max_right _ _
  have hDW : ∀ x : R3, R + d ≤ ‖x‖ → ‖x‖ ≤ R + 2 * d → ‖fderiv ℝ W x‖ ≤ CD := fun x hx _ =>
    (hR3a x hx).2.trans (hCD ▸ le_max_left _ _)
  -- bounds for `W`, `χ` and the derivatives of `χ` on `closedBall 0 (R + 2d)`
  obtain ⟨CW, hCW⟩ : ∃ CW, CW = k ^ 2 * (Real.sqrt ((R + 2 * d) / (2 * Real.pi)) * ‖h‖ *
      ‖oneX X‖) := ⟨_, rfl⟩
  have hCW0 : 0 ≤ CW := by rw [hCW]; positivity
  have hWb : ∀ x : R3, ‖x‖ ≤ R + 2 * d → ‖W x‖ ≤ CW := fun x hx => by
    rw [hW, hCW]; exact helmholtzVolumeRaw_norm_le_of_norm_le k hr₂ hXsub₂ h (oneX X) hx
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_bound_closedBall hχ.continuous (R + 2 * d)
  obtain ⟨M2, hM20, hM2⟩ := exists_bound_closedBall (continuous_laplacian_of_contDiff hχ2)
    (R + 2 * d)
  obtain ⟨M1', hM1'⟩ := (isCompact_closedBall (0 : R3) (R + 2 * d)).exists_bound_of_continuousOn
    (hχ2.continuous_fderiv two_ne_zero).continuousOn
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = max M1' 0 := ⟨_, rfl⟩
  have hM10 : 0 ≤ M1 := hM1 ▸ le_max_right _ _
  have hDχ : ∀ x : R3, ‖x‖ ≤ R + 2 * d → ‖fderiv ℝ χ x‖ ≤ M1 := fun x hx =>
    (hM1' x (by simpa using hx)).trans (hM1 ▸ le_max_left _ _)
  have hWm : AEStronglyMeasurable W volume := by
    rw [hW]; exact aestronglyMeasurable_helmholtzVolumeRaw_volume k h (oneX X)
  -- apply the abstract identity
  refine integral_mul_cgoWaveR_eq_of_testIdentity hk hXsub η g h U ?_ (R' := R + 2 * d)
    (by linarith) (V := fun x => χ x * W x) (hχ.continuous.aestronglyMeasurable.mul hWm)
    (CV := Cχ * CW) (fun x => ?_) (fun x hx => by rw [hχ0 x hx, zero_mul]) ?_
    (aestronglyMeasurable_cutoffCommutator hχ2 hWm) (Cρ := 6 * M1 * CD + CW * M2)
    (fun x => ?_) (fun x hx => cutoffCommutator_eq_zero_of_gt hχ2 W hχ0 hx)
    (fun E hE lam hEig => ?_)
    hζ hadm hL hRL hc
  · -- `h = g + η U` on `X`
    have hηX : ∀ᵐ y ∂((volume : Measure R3).restrict X), (ηs : L2R 3) y = η y := by
      filter_upwards [ae_restrict_of_ae (contrastExtL2_coeFn hX hR hXsub η), ae_restrict_mem hX]
        with y h1 hyX
      rw [hηs, lInfToSupportedL2_coe, h1, contrastExt, Set.indicator_of_mem hyX]
    filter_upwards [ae_restrict_of_ae (transposeH_coeFn (k := k) hR hXsub ηs g),
      ae_restrict_mem hX, hηX] with y h1 hyX h2
    rw [hh, h1, Set.indicator_of_mem hyX, h2, hU]
  · -- `‖χ W‖ ≤ Cχ CW`
    by_cases hx : ‖x‖ ≤ R + 2 * d
    · rw [norm_mul]
      exact mul_le_mul (hCχ x hx) (hWb x hx) (norm_nonneg _) hCχ0
    · rw [hχ0 x (lt_of_not_ge hx), zero_mul, norm_zero]
      exact mul_nonneg hCχ0 hCW0
  · -- `χ W = U` on `X`
    filter_upwards [helmholtzVolumeRaw_transposeH_ae hR hXsub ηs hunit g, ae_restrict_mem hX]
      with y h1 hyX
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hyX
    rw [hχ1 y (by linarith), one_mul, hW, hh, h1, hU]
  · -- size of the commutator
    by_cases h1 : ‖x‖ < R + d
    · rw [cutoffCommutator_eq_zero_of_lt hχ2 W hχ1 h1, norm_zero]; positivity
    by_cases h2 : R + 2 * d < ‖x‖
    · rw [cutoffCommutator_eq_zero_of_gt hχ2 W hχ0 h2, norm_zero]; positivity
    push Not at h1 h2
    refine (norm_cutoffCommutator_le χ W x).trans ?_
    have := hDW x h1 h2
    have := hDχ x h2
    have := hWb x h2
    have := hM2 x h2
    gcongr
  · -- the cutoff test identity (R3b)
    have hT := cutoff_test_identity_volumeRaw k hR hXsub h (oneX X) (r₁ := R + d)
      (r₂ := R + 2 * d) (by linarith) (by linarith) hCD0
      (fun x hx => by rw [← hW]; exact (hR3a x hx).1)
      (fun x hx hx' => by rw [← hW]; exact hDW x hx hx')
      hχ hχ1 hχ0 hE lam hEig
    rw [← hW] at hT
    have hone : ∫ y in X, ((h : L2R 3) y * oneX X y) * E y = ∫ y in X, (h : L2R 3) y * E y := by
      refine integral_congr_ae ?_
      filter_upwards [oneX_coeFn X] with y hy
      rw [hy, mul_one]
    rw [hone] at hT
    exact hT

/-- The cutoff shell `R + d ≤ ‖x‖ ≤ R + 2d`. -/
def cutoffShell (R d : ℝ) : Set R3 := {x | R + d ≤ ‖x‖ ∧ ‖x‖ ≤ R + 2 * d}

theorem measurableSet_cutoffShell (R d : ℝ) : MeasurableSet (cutoffShell R d) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

/-- **Noisy dual Runge bound (R3c).** With the hypotheses of
`integral_mul_cgoWaveR_eq_commutator`, `‖Dχ‖ ≤ M₁`, `‖Δχ‖ ≤ M₂` and any admissible spectral cut
`K ≥ k/π`, strip `τ ≥ log(1 + 4πK/k)`:
`‖∫_X g w‖ ≤ (6 M₁ B_∇ + B_W M₂) ∫_{shell} ‖w‖ / k²`, with the R3a bounds
`B_W = farFieldShellBound … (valueIntegral …)`, `B_∇ = farFieldShellBound … (gradientIntegral …)`
of `W` and `DW` on the shell (source mass `S = ‖1_X h‖₁`). -/
theorem norm_integral_mul_cgoWaveR_le {k : ℝ} (hk : 0 < k) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (g : SupportedL2 X hX) {ε : ℝ}
    (horth : ∀ θ : R3, ‖θ‖ = 1 → ‖∫ y in X, (g : L2R 3) y *
      totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) θ y‖ ≤ ε)
    {d : ℝ} (hd : 0 < d) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχ1 : ∀ x : R3, ‖x‖ < R + d → χ x = 1) (hχ0 : ∀ x : R3, R + 2 * d < ‖x‖ → χ x = 0)
    {M₁ M₂ : ℝ} (hM₁ : ∀ x, ‖fderiv ℝ χ x‖ ≤ M₁) (hM₂ : ∀ x, ‖Δ χ x‖ ≤ M₂)
    {K τ : ℝ} (hK : k / Real.pi ≤ K) (hτ : 0 < τ)
    (hKτ : Real.log (1 + 4 * Real.pi * K / k) ≤ τ)
    {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * (R + 2 * d) < L)
    (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) :
    ‖∫ y in X, (g : L2R 3) y * cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) y‖ ≤
      (6 * M₁ * farFieldShellBound k R d ε
          (∫ y : R3, ‖transposeSource k hR hXsub (lInfToSupportedL2 hX hR hXsub η) g y‖) K τ
          (gradientIntegral k d) (gradientIntegral k (d / 2)) +
        farFieldShellBound k R d ε
          (∫ y : R3, ‖transposeSource k hR hXsub (lInfToSupportedL2 hX hR hXsub η) g y‖) K τ
          (valueIntegral k d) (valueIntegral k (d / 2)) * M₂) *
        (∫ x in cutoffShell R d, ‖cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) x‖) /
          k ^ 2 := by
  rw [integral_mul_cgoWaveR_eq_commutator hk hR hXsub η hunit g horth hd hχ hχ1 hχ0 hζ hadm hL
    hRL hc]
  obtain ⟨ηs, hηs⟩ : ∃ ηs, ηs = lInfToSupportedL2 hX hR hXsub η := ⟨_, rfl⟩
  rw [← hηs] at hunit horth ⊢
  obtain ⟨W, hW⟩ : ∃ W : R3 → ℂ,
      W = helmholtzVolumeRaw k (transposeH k hR hXsub ηs g) (oneX X) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : R3 → ℂ, w = cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) :=
    ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∫ y : R3, ‖transposeSource k hR hXsub ηs g y‖ := ⟨_, rfl⟩
  rw [← hW, ← hw, ← hS]
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0)
  obtain ⟨Cρ, hCρ⟩ : ∃ Cρ, Cρ = 6 * M₁ * farFieldShellBound k R d ε S K τ
      (gradientIntegral k d) (gradientIntegral k (d / 2)) +
    farFieldShellBound k R d ε S K τ (valueIntegral k d) (valueIntegral k (d / 2)) * M₂ :=
    ⟨_, rfl⟩
  rw [← hCρ]
  -- the commutator on the shell
  have hρshell : ∀ x ∈ cutoffShell R d, ‖cutoffCommutator χ W x‖ ≤ Cρ := by
    rintro x ⟨h1, h2⟩
    have hWv := norm_helmholtzVolumeRaw_transposeH_le hk hR hXsub ηs hunit g horth hd h1 hK hτ hKτ
    obtain ⟨-, hWd⟩ := norm_fderiv_helmholtzVolumeRaw_transposeH_le hk hR hXsub ηs hunit g horth
      hd h1 hK hτ hKτ
    rw [← hW, ← hS] at hWv hWd
    refine (norm_cutoffCommutator_le χ W x).trans ?_
    rw [hCρ]
    have hDχ := hM₁ x
    have hΔχ := hM₂ x
    have hBW : ‖W x‖ ≤ farFieldShellBound k R d ε S K τ (valueIntegral k d)
        (valueIntegral k (d / 2)) := hWv
    have hBD : ‖fderiv ℝ W x‖ ≤ farFieldShellBound k R d ε S K τ (gradientIntegral k d)
        (gradientIntegral k (d / 2)) := hWd
    have hBW0 := (norm_nonneg _).trans hBW
    gcongr
  have hρ0 : ∀ x, x ∉ cutoffShell R d → cutoffCommutator χ W x = 0 := by
    intro x hx
    simp only [cutoffShell, Set.mem_ofPred_eq, not_and_or, not_le] at hx
    rcases hx with h | h
    · exact cutoffCommutator_eq_zero_of_lt hχ2 W hχ1 h
    · exact cutoffCommutator_eq_zero_of_gt hχ2 W hχ0 h
  have hWm : AEStronglyMeasurable W volume := by
    rw [hW]; exact aestronglyMeasurable_helmholtzVolumeRaw_volume k _ (oneX X)
  have hρm := aestronglyMeasurable_cutoffCommutator hχ2 hWm
  have hρb : ∀ x, ‖cutoffCommutator χ W x‖ ≤ max Cρ 0 := fun x => by
    by_cases hx : x ∈ cutoffShell R d
    · exact (hρshell x hx).trans (le_max_left _ _)
    · rw [hρ0 x hx, norm_zero]; exact le_max_right _ _
  have hshell_ball : cutoffShell R d ⊆ Metric.closedBall (0 : R3) (R + 2 * d) := fun x hx => by
    rw [mem_closedBall_zero_iff]; exact hx.2
  have hint : Integrable (fun x => cutoffCommutator χ W x * w x) := by
    rw [hw]
    exact integrable_mul_cgoWaveR hρm hρb (fun x hx => hρ0 x fun h => by
      have := h.2; linarith) ζ hL hRL _
  have hwint : IntegrableOn (fun x => ‖w x‖) (cutoffShell R d) := by
    rw [hw]; exact ((integrableOn_cgoWaveR ζ hL hRL _).mono_set hshell_ball).norm
  have hk2 : (0 : ℝ) < k ^ 2 := by positivity
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
  refine div_le_div_of_nonneg_right ?_ hk2.le
  calc ‖∫ x, cutoffCommutator χ W x * w x‖
      ≤ ∫ x, ‖cutoffCommutator χ W x * w x‖ := norm_integral_le_integral_norm _
    _ = ∫ x in cutoffShell R d, ‖cutoffCommutator χ W x * w x‖ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hρ0 x hx, zero_mul, norm_zero]).symm
    _ ≤ ∫ x in cutoffShell R d, Cρ * ‖w x‖ :=
        setIntegral_mono_on hint.norm.integrableOn (hwint.const_mul Cρ)
          (measurableSet_cutoffShell R d) fun x hx => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hρshell x hx) (norm_nonneg _)
    _ = Cρ * ∫ x in cutoffShell R d, ‖w x‖ := integral_const_mul _ _

/-- The constant of the source-mass bound `‖1_X h‖₁ ≤ C_S ‖g‖`. -/
def sourceMassConst (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) : ℝ :=
  (volume X).toReal ^ (1 / 2 : ℝ) * (1 + ‖η‖ * (‖lsResolvent k hX hR hXsub η‖ *
    (‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖oneX X‖)))

/-- **Source mass of the transposed potential:** `‖1_X h‖₁ ≤ C_S ‖g‖`. -/
theorem integral_norm_transposeSource_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η g : SupportedL2 X hX) :
    ∫ y : R3, ‖transposeSource k hR hXsub η g y‖ ≤ sourceMassConst k hX hR hXsub η * ‖g‖ := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  obtain ⟨h, hh⟩ : ∃ h, h = transposeH k hR hXsub η g := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = transposeU k hR hXsub η g := ⟨_, rfl⟩
  -- `∫ ‖S‖ = ∫_X ‖h‖ ≤ |X|^{1/2} ‖h‖`
  have h1 : ∫ y : R3, ‖transposeSource k hR hXsub η g y‖ = ∫ y in X, ‖(h : L2R 3) y‖ := by
    have hfun : (fun y => ‖transposeSource k hR hXsub η g y‖) =
        X.indicator fun y => ‖(h : L2R 3) y * oneX X y‖ := by
      funext y; rw [transposeSource, norm_indicator_eq_indicator_norm, hh]
    rw [hfun, integral_indicator hX]
    refine integral_congr_ae ?_
    filter_upwards [oneX_coeFn X] with y hy
    rw [hy, mul_one]
  have h2 : ∫ y in X, ‖(h : L2R 3) y‖ ≤ (volume X).toReal ^ (1 / 2 : ℝ) * ‖h‖ := by
    have hm : AEStronglyMeasurable (fun y => (h : L2R 3) y) ((volume : Measure R3).restrict X) :=
      (Lp.aestronglyMeasurable (h : L2R 3)).restrict
    have hc := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := (volume : Measure R3).restrict X)
      (p := 1) (q := 2) (by norm_num) hm
    have hle2 : eLpNorm (fun y => (h : L2R 3) y) 2 ((volume : Measure R3).restrict X) ≤
        eLpNorm (fun y => (h : L2R 3) y) 2 volume := eLpNorm_restrict_le _ _ _ _
    have hfin2 : eLpNorm (fun y => (h : L2R 3) y) 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top (h : L2R 3)
    rw [Measure.restrict_apply_univ] at hc
    have hint : ∫ y in X, ‖(h : L2R 3) y‖ =
        (eLpNorm (fun y => (h : L2R 3) y) 1 ((volume : Measure R3).restrict X)).toReal := by
      rw [integral_norm_eq_lintegral_eNorm hm, eLpNorm_one_eq_lintegral_eNorm]
      exact hm
    rw [hint]
    have hnorm : ‖h‖ = (eLpNorm (fun y => (h : L2R 3) y) 2 volume).toReal := by
      rw [show ‖h‖ = ‖(h : L2R 3)‖ from rfl, Lp.norm_def]
    rw [hnorm]
    norm_num at hc
    calc (eLpNorm (fun y => (h : L2R 3) y) 1 ((volume : Measure R3).restrict X)).toReal
        ≤ (eLpNorm (fun y => (h : L2R 3) y) 2 volume * volume X ^ (1 / 2 : ℝ)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hfin2
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hXfin))
            (hc.trans (by gcongr))
      _ = (volume X).toReal ^ (1 / 2 : ℝ) *
          (eLpNorm (fun y => (h : L2R 3) y) 2 volume).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, mul_comm]
  -- `‖h‖ ≤ ‖g‖ + ‖η‖ ‖U‖`
  have h3 : ‖h‖ ≤ ‖g‖ + ‖η‖ * ‖U‖ := by
    rw [hh, transposeH]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [show ‖supportedOf hX _ (memLp_indicator_eta_mul η (transposeU k hR hXsub η g))
        (indicator_notMem_eq_zero _)‖ = ‖(memLp_indicator_eta_mul η
          (transposeU k hR hXsub η g)).toLp _‖ from rfl, Lp.norm_toLp, ← hU]
    have hb : eLpNorm (X.indicator fun y => (η : L2R 3) y * U y) 2 volume ≤
        ENNReal.ofReal ‖U‖ * eLpNorm (fun y => (η : L2R 3) y) 2 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (memLp_indicator_eta_mul η U).aestronglyMeasurable ?_ 2
      have hU' := ae_norm_le_LInfR3_norm U
      rw [ae_restrict_iff' hX] at hU'
      filter_upwards [hU'] with y hy
      by_cases hyX : y ∈ X
      · rw [Set.indicator_of_mem hyX, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hy hyX) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hyX, norm_zero]; positivity
    have hfin : eLpNorm (fun y => (η : L2R 3) y) 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top _
    calc (eLpNorm (X.indicator fun y => (η : L2R 3) y * U y) 2 volume).toReal
        ≤ (ENNReal.ofReal ‖U‖ * eLpNorm (fun y => (η : L2R 3) y) 2 volume).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb
      _ = ‖U‖ * ‖(η : L2R 3)‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
          congr 1
      _ = ‖η‖ * ‖U‖ := by rw [mul_comm]; rfl
  -- `‖U‖ ≤ ‖(1 - Gη)⁻¹‖ ‖G‖ ‖g‖ ‖1‖`
  have h4 : ‖U‖ ≤ ‖lsResolvent k hX hR hXsub η‖ *
      (‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖oneX X‖ * ‖g‖) := by
    rw [hU, transposeU]
    refine ((lsResolvent k hX hR hXsub η).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc ‖helmholtzVolumeBilin k hX hR hXsub g (oneX X)‖
        ≤ ‖helmholtzVolumeBilin k hX hR hXsub g‖ * ‖oneX X‖ := (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖g‖ * ‖oneX X‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖oneX X‖ * ‖g‖ := by ring
  rw [h1, sourceMassConst]
  refine h2.trans ?_
  have hV : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) := by positivity
  calc (volume X).toReal ^ (1 / 2 : ℝ) * ‖h‖
      ≤ (volume X).toReal ^ (1 / 2 : ℝ) * (‖g‖ + ‖η‖ * ‖U‖) := by gcongr
    _ ≤ (volume X).toReal ^ (1 / 2 : ℝ) * (‖g‖ + ‖η‖ * (‖lsResolvent k hX hR hXsub η‖ *
        (‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖oneX X‖ * ‖g‖))) := by gcongr
    _ = _ := by ring

/-! ### The explicit modulus -/

/-- The strip width paired with the spectral cut `K`: `τ(K) = log (1 + 4πK/k) + 1`. -/
def stripWidth (k K : ℝ) : ℝ := Real.log (1 + 4 * Real.pi * K / k) + 1

theorem stripWidth_spec {k K : ℝ} (hk : 0 < k) (hK : k / Real.pi ≤ K) :
    0 < stripWidth k K ∧ Real.log (1 + 4 * Real.pi * K / k) ≤ stripWidth k K ∧
      0 ≤ Real.log (1 + 4 * Real.pi * K / k) := by
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have h0 : 0 ≤ Real.log (1 + 4 * Real.pi * K / k) :=
    Real.log_nonneg (by have : 0 ≤ 4 * Real.pi * K / k := by positivity
                        linarith)
  exact ⟨by unfold stripWidth; linarith, by unfold stripWidth; linarith, h0⟩

theorem valueIntegral_nonneg (k d : ℝ) : 0 ≤ valueIntegral k d :=
  integral_nonneg fun ξ => by unfold helmholtzBoundRadial; positivity

theorem gradientIntegral_nonneg {k : ℝ} (hk : 0 ≤ k) (d : ℝ) : 0 ≤ gradientIntegral k d :=
  integral_nonneg fun ξ => by unfold helmholtzBoundRadial; positivity

/-- The commutator bound at spectral cut `K`, strip `τ(K)`, noise `ε` and source mass `S`,
times the shell mass `Cw` of the CGO wave, over `k²`. -/
def dualRungeTerm (k R d M₁ M₂ S Cw ε K : ℝ) : ℝ :=
  (6 * M₁ * farFieldShellBound k R d ε S K (stripWidth k K)
      (gradientIntegral k d) (gradientIntegral k (d / 2)) +
    farFieldShellBound k R d ε S K (stripWidth k K)
      (valueIntegral k d) (valueIntegral k (d / 2)) * M₂) * Cw / k ^ 2

/-- **The noisy dual Runge modulus:** the best commutator bound over all spectral cuts. -/
def dualRungeModulus (k R d M₁ M₂ S Cw ε : ℝ) : ℝ :=
  ⨅ K : {K : ℝ // k / Real.pi ≤ K}, dualRungeTerm k R d M₁ M₂ S Cw |ε| (K : ℝ)

theorem farFieldShellBound_nonneg {k : ℝ} (hk : 0 < k) (R d : ℝ) {ε S : ℝ} (hε : 0 ≤ ε)
    (hS : 0 ≤ S) (K τ : ℝ) {I₁ I₂ : ℝ} (hI₁ : 0 ≤ I₁) (hI₂ : 0 ≤ I₂) :
    0 ≤ farFieldShellBound k R d ε S K τ I₁ I₂ := by
  unfold farFieldShellBound; positivity

theorem farFieldShellBound_mono {k : ℝ} (hk : 0 < k) (R d : ℝ) {ε S S' : ℝ} (hε : 0 ≤ ε)
    (hS : 0 ≤ S) (hSS : S ≤ S') {K : ℝ} (hK : k / Real.pi ≤ K) {I₁ I₂ : ℝ} (hI₁ : 0 ≤ I₁)
    (hI₂ : 0 ≤ I₂) :
    farFieldShellBound k R d ε S K (stripWidth k K) I₁ I₂ ≤
      farFieldShellBound k R d ε S' K (stripWidth k K) I₁ I₂ := by
  obtain ⟨hτ, -, hl⟩ := stripWidth_spec hk hK
  have hq : 0 ≤ Real.log (1 + 4 * Real.pi * K / k) / stripWidth k K := div_nonneg hl hτ.le
  unfold farFieldShellBound
  have h1 : (S * Real.exp (2 * k * R * Real.exp (stripWidth k K))) ^
      (Real.log (1 + 4 * Real.pi * K / k) / stripWidth k K) ≤
      (S' * Real.exp (2 * k * R * Real.exp (stripWidth k K))) ^
      (Real.log (1 + 4 * Real.pi * K / k) / stripWidth k K) :=
    Real.rpow_le_rpow (by positivity) (by gcongr) hq
  gcongr

theorem dualRungeTerm_nonneg {k : ℝ} (hk : 0 < k) (R d : ℝ) {M₁ M₂ S Cw ε : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hS : 0 ≤ S) (hCw : 0 ≤ Cw) (hε : 0 ≤ ε) (K : ℝ) :
    0 ≤ dualRungeTerm k R d M₁ M₂ S Cw ε K := by
  have := farFieldShellBound_nonneg hk R d hε hS K (stripWidth k K)
    (gradientIntegral_nonneg hk.le d) (gradientIntegral_nonneg hk.le (d / 2))
  have := farFieldShellBound_nonneg hk R d hε hS K (stripWidth k K)
    (valueIntegral_nonneg k d) (valueIntegral_nonneg k (d / 2))
  unfold dualRungeTerm; positivity

theorem dualRungeModulus_nonneg {k : ℝ} (hk : 0 < k) (R d : ℝ) {M₁ M₂ S Cw : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hS : 0 ≤ S) (hCw : 0 ≤ Cw) (ε : ℝ) :
    0 ≤ dualRungeModulus k R d M₁ M₂ S Cw ε := by
  have : Nonempty {K : ℝ // k / Real.pi ≤ K} := ⟨⟨k / Real.pi, le_rfl⟩⟩
  exact le_ciInf fun K => dualRungeTerm_nonneg hk R d hM₁ hM₂ hS hCw (abs_nonneg ε) K

theorem dualRungeModulus_le {k : ℝ} (hk : 0 < k) (R d : ℝ) {M₁ M₂ S Cw : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hS : 0 ≤ S) (hCw : 0 ≤ Cw) (ε : ℝ) {K : ℝ}
    (hK : k / Real.pi ≤ K) :
    dualRungeModulus k R d M₁ M₂ S Cw ε ≤ dualRungeTerm k R d M₁ M₂ S Cw |ε| K := by
  have hbdd : BddBelow (Set.range fun K' : {K : ℝ // k / Real.pi ≤ K} =>
      dualRungeTerm k R d M₁ M₂ S Cw |ε| (K' : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨K', rfl⟩
    exact dualRungeTerm_nonneg hk R d hM₁ hM₂ hS hCw (abs_nonneg ε) _
  exact ciInf_le hbdd (⟨K, hK⟩ : {K : ℝ // k / Real.pi ≤ K})

/-- **The modulus tends to `0` with the noise level.** -/
theorem tendsto_dualRungeModulus {k : ℝ} (hk : 0 < k) (R : ℝ) {d : ℝ} (hd : 0 < d)
    {M₁ M₂ S Cw : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hS : 0 ≤ S) (hCw : 0 ≤ Cw) :
    Tendsto (fun ε => dualRungeModulus k R d M₁ M₂ S Cw ε) (𝓝 0) (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun ε =>
    ha.trans_le (dualRungeModulus_nonneg hk R d hM₁ hM₂ hS hCw ε), fun b hb => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (6 * M₁ * k ^ 2 * S * gradientIntegral k (d / 2) +
      k ^ 2 * S * valueIntegral k (d / 2) * M₂) * Cw / k ^ 2 := ⟨_, rfl⟩
  have hlin : Tendsto (fun K : ℝ => -(Real.pi * d * K / 2)) atTop atBot := by
    have h : Tendsto (fun K : ℝ => Real.pi * d / 2 * K) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    exact (tendsto_neg_atTop_atBot.comp h).congr fun K => by simp only [Function.comp]; ring
  have htail : Tendsto (fun K : ℝ => Real.exp (-(Real.pi * d * K / 2)) * B) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const B
  obtain ⟨K, hKb, hK⟩ := ((htail.eventually (gt_mem_nhds hb)).and
    (eventually_ge_atTop (k / Real.pi))).exists
  obtain ⟨hτ, -, hl⟩ := stripWidth_spec hk hK
  obtain ⟨q, hq⟩ : ∃ q, q = Real.log (1 + 4 * Real.pi * K / k) / stripWidth k K := ⟨_, rfl⟩
  have hq1 : 0 < 1 - q := by
    rw [hq, sub_pos, div_lt_one hτ]; unfold stripWidth; linarith
  obtain ⟨P, hP⟩ : ∃ P, P = (6 * M₁ * (k ^ 2 * ((S * Real.exp (2 * k * R *
      Real.exp (stripWidth k K))) ^ q * gradientIntegral k d)) +
      k ^ 2 * ((S * Real.exp (2 * k * R * Real.exp (stripWidth k K))) ^ q *
        valueIntegral k d) * M₂) * Cw / k ^ 2 := ⟨_, rfl⟩
  have hsplit : ∀ ε, dualRungeTerm k R d M₁ M₂ S Cw ε K =
      ε ^ (1 - q) * P + Real.exp (-(Real.pi * d * K / 2)) * B := by
    intro ε
    rw [hP, hB, dualRungeTerm, farFieldShellBound, farFieldShellBound, ← hq]
    ring
  have hc : Tendsto (fun ε : ℝ => |ε| ^ (1 - q) * P + Real.exp (-(Real.pi * d * K / 2)) * B)
      (𝓝 0) (𝓝 (Real.exp (-(Real.pi * d * K / 2)) * B)) := by
    have h := (((continuous_abs.rpow_const fun _ => Or.inr hq1.le).tendsto 0).mul_const
      P).add_const (Real.exp (-(Real.pi * d * K / 2)) * B)
    simpa [abs_zero, Real.zero_rpow hq1.ne'] using h
  filter_upwards [hc.eventually (gt_mem_nhds hKb)] with ε hε
  refine (dualRungeModulus_le hk R d hM₁ hM₂ hS hCw ε hK).trans_lt ?_
  rw [hsplit]; exact hε

theorem dualRungeTerm_mono {k : ℝ} (hk : 0 < k) (R d : ℝ) {M₁ M₂ S S' Cw ε : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hCw : 0 ≤ Cw) (hε : 0 ≤ ε) (hS : 0 ≤ S) (hSS : S ≤ S')
    {K : ℝ} (hK : k / Real.pi ≤ K) :
    dualRungeTerm k R d M₁ M₂ S Cw ε K ≤ dualRungeTerm k R d M₁ M₂ S' Cw ε K := by
  have h1 := farFieldShellBound_mono hk R d hε hS hSS hK
    (gradientIntegral_nonneg hk.le d) (gradientIntegral_nonneg hk.le (d / 2))
  have h2 := farFieldShellBound_mono hk R d hε hS hSS hK
    (valueIntegral_nonneg k d) (valueIntegral_nonneg k (d / 2))
  unfold dualRungeTerm
  gcongr

/-! ### The concrete cutoff and the modulus of `NoisyDualRunge` -/

theorem shellGap_pos {R L : ℝ} (hRL : 2 * R < L) : 0 < (L - 2 * R) / 8 := by
  have : 0 < L - 2 * R := by linarith
  positivity

/-- The profile of the cutoff: the explicit `C^∞` radial cutoff
`SmoothRadialCutoff3D.smoothRadialCutoff3D (R + d) d`, `1` on `‖x‖ ≤ R + d` and `0` on
`‖x‖ ≥ R + 2d`. It carries the `ContDiffBump` API (`nonneg`, `le_one`, `contDiff`, ...) but no
abstract bump function, so its derivative bounds are elementary (rung `AG2`). -/
def shellBump {R d : ℝ} (hR : 0 < R) (hd : 0 < d) : SmoothRadialCutoff3D.RadialCutoff3D :=
  ⟨R + d, d, by linarith, hd⟩

/-- The complex cutoff `χ` of rung R3b. -/
def shellCutoff {R d : ℝ} (hR : 0 < R) (hd : 0 < d) : R3 → ℂ :=
  fun x => ((shellBump hR hd x : ℝ) : ℂ)

theorem contDiff_shellCutoff {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (shellCutoff hR hd) :=
  Complex.ofRealCLM.contDiff.comp (shellBump hR hd).contDiff

theorem shellCutoff_eq_one {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (x : R3) (hx : ‖x‖ < R + d) :
    shellCutoff hR hd x = 1 := by
  rw [shellCutoff, (shellBump hR hd).one_of_mem_closedBall, Complex.ofReal_one]
  rw [mem_closedBall, dist_zero_right]; exact hx.le

theorem shellCutoff_eq_zero {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (x : R3)
    (hx : R + 2 * d < ‖x‖) : shellCutoff hR hd x = 0 := by
  rw [shellCutoff, (shellBump hR hd).zero_of_le_dist, Complex.ofReal_zero]
  rw [dist_zero_right]; change R + d + d ≤ ‖x‖; linarith

theorem hasCompactSupport_shellCutoff {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    HasCompactSupport (shellCutoff hR hd) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : R3) (R + 2 * d)) fun x hx =>
    shellCutoff_eq_zero hR hd x (by rw [mem_closedBall_zero_iff, not_le] at hx; exact hx)

/-- `M₁ = sup ‖Dχ‖`. -/
def shellM₁ {R d : ℝ} (hR : 0 < R) (hd : 0 < d) : ℝ :=
  ⨆ x, ‖fderiv ℝ (shellCutoff hR hd) x‖

/-- `M₂ = sup ‖Δχ‖`. -/
def shellM₂ {R d : ℝ} (hR : 0 < R) (hd : 0 < d) : ℝ :=
  ⨆ x, ‖Δ (shellCutoff hR hd) x‖

theorem norm_fderiv_shellCutoff_le {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (x : R3) :
    ‖fderiv ℝ (shellCutoff hR hd) x‖ ≤ shellM₁ hR hd := by
  have hc : Continuous (fderiv ℝ (shellCutoff hR hd)) :=
    (contDiff_shellCutoff hR hd).continuous_fderiv (by simp)
  exact le_ciSup (hc.norm.bddAbove_range_of_hasCompactSupport
    ((hasCompactSupport_shellCutoff hR hd).fderiv (𝕜 := ℝ)).norm) x

theorem norm_laplacian_shellCutoff_le {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (x : R3) :
    ‖Δ (shellCutoff hR hd) x‖ ≤ shellM₂ hR hd := by
  have h2 : ContDiff ℝ 2 (shellCutoff hR hd) := (contDiff_shellCutoff hR hd).of_le (by simp)
  have hc : Continuous (Δ (shellCutoff hR hd)) := continuous_laplacian_of_contDiff h2
  have hs : HasCompactSupport (Δ (shellCutoff hR hd)) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) (R + 2 * d)) fun y hy =>
      laplacian_eq_zero_of_isOpen h2 (U := {z : R3 | R + 2 * d < ‖z‖})
        (isOpen_lt continuous_const continuous_norm) (c := 0)
        (fun z hz => shellCutoff_eq_zero hR hd z hz)
        (by rw [mem_closedBall_zero_iff, not_le] at hy; exact hy)
  exact le_ciSup (hc.norm.bddAbove_range_of_hasCompactSupport hs.norm) x

theorem shellCutoff_eq_smoothRadialCutoff3DC {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    shellCutoff hR hd = SmoothRadialCutoff3D.smoothRadialCutoff3DC (R + d) d :=
  rfl

/-- **Elementary bound on `M₁`** (rung `AG2`): `sup ‖Dχ‖ ≤ elemShellM₁3D (R + d) d`. -/
theorem shellM₁_le_elem {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    shellM₁ hR hd ≤ SmoothRadialCutoff3D.elemShellM₁3D (R + d) d :=
  ciSup_le fun x => by
    rw [shellCutoff_eq_smoothRadialCutoff3DC]
    exact SmoothRadialCutoff3D.norm_fderiv_smoothRadialCutoff3DC_le (by linarith) hd x

/-- **Elementary bound on `M₂`** (rung `AG2`): `sup ‖Δχ‖ ≤ elemShellM₂3D (R + d) d`. -/
theorem shellM₂_le_elem {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    shellM₂ hR hd ≤ SmoothRadialCutoff3D.elemShellM₂3D (R + d) d :=
  ciSup_le fun x => by
    rw [shellCutoff_eq_smoothRadialCutoff3DC]
    exact SmoothRadialCutoff3D.norm_laplacian_smoothRadialCutoff3DC_le (by linarith) hd x

theorem sourceMassConst_nonneg (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) :
    0 ≤ sourceMassConst k hX hR hXsub η := by
  unfold sourceMassConst; positivity

/-- The mass of the CGO wave on the cutoff shell `R + d ≤ ‖x‖ ≤ R + 2d`. -/
def cgoShellMass (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    (ζf : R3 → ℝ → ComplexVec3)
    (hadm : ∀ (ξ : R3) (s : ℝ), 0 < s → FaddeevAdmissible (ζf ξ s) (cgoFrame ξ) s)
    {L : ℝ} (hL : 0 < L) (R d : ℝ) (ξ : R3) (s : ℝ) : ℝ :=
  if hs : 0 < s then
    ∫ x in cutoffShell R d, ‖cgoWaveR (ζf ξ s) (cgoFrame ξ) L
      (cgoRemainderG (ζf ξ s) (cgoFrame ξ) k hX η (hadm ξ s hs) hL) x‖
  else 0

theorem cgoShellMass_nonneg (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    (ζf : R3 → ℝ → ComplexVec3)
    (hadm : ∀ (ξ : R3) (s : ℝ), 0 < s → FaddeevAdmissible (ζf ξ s) (cgoFrame ξ) s)
    {L : ℝ} (hL : 0 < L) (R d : ℝ) (ξ : R3) (s : ℝ) :
    0 ≤ cgoShellMass k hX η ζf hadm hL R d ξ s := by
  unfold cgoShellMass
  split_ifs
  · exact integral_nonneg fun _ => norm_nonneg _
  · exact le_rfl

/-- **The explicit modulus of the noisy dual Runge property**, with the gap
`d = (L - 2R)/8`, the bump cutoff of that gap and the source-mass constant. -/
def noisyDualRungeModulus (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) (ζf : R3 → ℝ → ComplexVec3)
    (hadm : ∀ (ξ : R3) (s : ℝ), 0 < s → FaddeevAdmissible (ζf ξ s) (cgoFrame ξ) s)
    {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) : R3 → ℝ → ℝ → ℝ → ℝ :=
  fun ξ s ε G => dualRungeModulus k R ((L - 2 * R) / 8)
    (shellM₁ hR (shellGap_pos hRL)) (shellM₂ hR (shellGap_pos hRL))
    (sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) * |G|)
    (cgoShellMass k hX η ζf hadm hL R ((L - 2 * R) / 8) ξ s) ε

/-- **Rung R3c: the noisy dual Runge property** for every potential with `1 - G η`
invertible, on a torus of side `L > 2R`. -/
theorem noisyDualRunge {k : ℝ} (hk : 0 < k) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ζf : R3 → ℝ → ComplexVec3) (hζf : ∀ ξ s, cdot (ζf ξ s) (ζf ξ s) = (k : ℂ) ^ 2)
    (hadm : ∀ (ξ : R3) (s : ℝ), 0 < s → FaddeevAdmissible (ζf ξ s) (cgoFrame ξ) s)
    {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) :
    NoisyDualRunge k hX hR hXsub η ζf hadm hL
      (noisyDualRungeModulus k hX hR hXsub η ζf hadm hL hRL) := by
  intro ξ s hs hc g ε G hG horth
  have hd := shellGap_pos hRL
  have hRL' : 2 * (R + 2 * ((L - 2 * R) / 8)) < L := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : R3, ‖θ‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hε : 0 ≤ ε := (norm_nonneg _).trans (horth θ hθ)
  have hM₁ : 0 ≤ shellM₁ hR hd := (norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0)
  have hM₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  have hCw := cgoShellMass_nonneg k hX η ζf hadm hL R ((L - 2 * R) / 8) ξ s
  have hSle := integral_norm_transposeSource_le k hR hXsub (lInfToSupportedL2 hX hR hXsub η) g
  have hS0 : 0 ≤ ∫ y : R3, ‖transposeSource k hR hXsub (lInfToSupportedL2 hX hR hXsub η) g y‖ :=
    integral_nonneg fun _ => norm_nonneg _
  have hSG : ∫ y : R3, ‖transposeSource k hR hXsub (lInfToSupportedL2 hX hR hXsub η) g y‖ ≤
      sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) * |G| :=
    hSle.trans (mul_le_mul_of_nonneg_left (hG.trans (le_abs_self G))
      (sourceMassConst_nonneg k hX hR hXsub _))
  have : Nonempty {K : ℝ // k / Real.pi ≤ K} := ⟨⟨k / Real.pi, le_rfl⟩⟩
  change _ ≤ dualRungeModulus k R ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) _ _ ε
  refine le_ciInf fun K => ?_
  obtain ⟨hτ, hKτ, -⟩ := stripWidth_spec hk K.2
  have hb := norm_integral_mul_cgoWaveR_le hk hR hXsub η hunit g horth hd
    (contDiff_shellCutoff hR hd) (shellCutoff_eq_one hR hd) (shellCutoff_eq_zero hR hd)
    (norm_fderiv_shellCutoff_le hR hd) (norm_laplacian_shellCutoff_le hR hd) K.2 hτ hKτ
    (hζf ξ s) (hadm ξ s hs) hL hRL' hc
  rw [abs_of_nonneg hε]
  refine le_trans ?_ (dualRungeTerm_mono hk R _ hM₁ hM₂ hCw hε hS0 hSG K.2)
  have hCweq : cgoShellMass k hX η ζf hadm hL R ((L - 2 * R) / 8) ξ s =
      ∫ x in cutoffShell R ((L - 2 * R) / 8), ‖cgoWaveR (ζf ξ s) (cgoFrame ξ) L
        (cgoRemainderG (ζf ξ s) (cgoFrame ξ) k hX η (hadm ξ s hs) hL) x‖ := by
    simp only [cgoShellMass, hs, ↓reduceDIte]
  rw [hCweq]
  exact hb

/-- **The modulus of `noisyDualRunge` tends to `0` with the noise level.** -/
theorem tendsto_noisyDualRungeModulus {k : ℝ} (hk : 0 < k) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X)
    (ζf : R3 → ℝ → ComplexVec3)
    (hadm : ∀ (ξ : R3) (s : ℝ), 0 < s → FaddeevAdmissible (ζf ξ s) (cgoFrame ξ) s)
    {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (ξ : R3) (s G : ℝ) :
    Tendsto (fun ε => noisyDualRungeModulus k hX hR hXsub η ζf hadm hL hRL ξ s ε G)
      (𝓝 0) (𝓝 0) := by
  have hd := shellGap_pos hRL
  exact tendsto_dualRungeModulus hk R hd
    ((norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0))
    ((norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0))
    (mul_nonneg (sourceMassConst_nonneg k hX hR hXsub _) (abs_nonneg G))
    (cgoShellMass_nonneg k hX η ζf hadm hL R _ ξ s)

end Transposed

end MathlibExt.Analysis.Scattering.NoisyDualRunge3D
