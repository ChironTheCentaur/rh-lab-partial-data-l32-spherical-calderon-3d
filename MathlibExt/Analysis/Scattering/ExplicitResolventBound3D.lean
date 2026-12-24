/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D
public import MathlibExt.Analysis.Scattering.HahnerSourceEstimateND
public import MathlibExt.Analysis.Scattering.CutoffWeakForm3D
public import MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound
public import MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND

/-!
# An explicit resolvent bound `Λ(k, R, M)` for passive media (3D)

Rung E2b-2 + E3 of the explicit resolvent bound (R7 of the noisy plane-wave stability line).
`PassiveResolventBound3D` (R6b) bounds `‖(1 - V_k(η))⁻¹‖_{L^∞(X) → L^∞(X)}` over passive
`‖η‖_∞ ≤ M` by a compactness argument, so its `Λ(M)` is not explicit. Here the three qualitative
steps of uniqueness (energy, Rellich, unique continuation) are run quantitatively and the result is
an explicit lower bound

  `c(k, R, M) ‖u‖_∞ ≤ ‖u - V_k(η) u‖_∞`  for EVERY `u ∈ L^∞(X)`,

hence `‖(1 - V_k(η))⁻¹‖ ≤ Λ(k, R, M) = c(k, R, M)⁻¹`, depending on `X` only through `X ⊆ B_R`.

## Route (for `‖u‖_∞ = 1`, `t = ‖g‖_∞`, `g = u - V_k(η) u`, `W = V_k(η) u` on all of `ℝ³`)

1. **Energy (E1).** `QuantitativeFarFieldEnergy3D`: `|A_∞|² ≤ α t` or `|A_∞|⁵ ≤ β t`; for `t ≤ 1`
   both give `|A_∞|¹⁰ ≤ γ t` (`energyConst`).
2. **Far → near (R2).** The far field of `W` is `(k²/4π)` times the Fourier data of the source
   `1_X η u`, so `HelmholtzSpectralFactorFarField` / `HelmholtzVolumeGradientBound` bound `W` and
   `DW` on the shell `R + 1 ≤ |x| ≤ R + 2` by `A(t) P + e^{-πK/2} Q` (`τ = 2 log(1 + 4πK/k)`).
3. **Unique continuation with a source (E2).** With the cutoff `χ` of `NoisyDualRunge3D` (`χ = 1`
   on `|x| < R + 1`, `χ = 0` on `|x| > R + 2`), `v = χ W` solves
   `Δ v + k² (1 + 1_X η) v = ρ - k² 1_X η g` very weakly (`CutoffWeakForm3D`), so Hähner's source
   estimate (`HahnerSourceEstimateND`) gives `∫ |v|² ≤ K_H² |B_{R+2}| (ρ_max + k² M t)²`.
4. **Back to `L^∞`.** `|W(x)| ≤ k² √(R/2π) M ‖u‖_{L²(X)}` on `X` (Cauchy–Schwarz against the
   Green kernel), and `u = g + W` on `X`, so `1 ≤ a t + Z P A(t) + Z Q e^{-πK/2}`.
5. **Explicit constants.** `K` is chosen with `Z Q e^{-πK/2} ≤ 1/2` (`cutK`), then `t < c` makes
   the other two terms `< 1/4` each, a contradiction.

## Main results

* `lowerConst`, `explicitResolventBound`: the explicit `c(k, R, M) > 0` and `Λ = c⁻¹`.
* `lowerConst_le_norm_sub_of_passive`: `c ‖u‖ ≤ ‖u - V_k(η) u‖` for passive `‖η‖ ≤ M`.
* `norm_lsResolvent_le_explicit`: `‖(1 - V_k(η))⁻¹‖ ≤ explicitResolventBound k R M`.
* `norm_sub_le_rate_of_noisy_farField_explicit`: the rate theorem of R6a with this explicit `Λ`.

## Constants

`Λ` is a closed-form expression in `k`, `R`, `M` and six fixed numbers: the four angular-spectrum
integrals `∫_{ℝ²} B_d`, `∫_{ℝ²} (4π|ξ| + k) B_d` (`d = 1, 1/2`, `helmholtzBoundRadial`) and the two
cutoff norms `sup ‖Dχ‖`, `sup ‖Δχ‖` of the fixed bump of `NoisyDualRunge3D`. No compactness or
contradiction argument over a family of contrasts is used. The bound is not sharp: it is doubly
exponential in `k R` (through `e^{2kR e^{2L}}`). In the rate theorem the constant `rateConst` is
unchanged and only the resolvent hypotheses of R6a are discharged; its threshold `δ₀` is still
the existential of R6a.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set FourierTransform Metric
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace Pointwise Laplacian SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField
open MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND
open MathlibExt.Analysis.Scattering.CutoffTestIdentity3D
open MathlibExt.Analysis.Scattering.CutoffWeakForm3D
open MathlibExt.Analysis.Scattering.HahnerSourceEstimateND
open MathlibExt.Analysis.Scattering.NoisyDualRunge3D
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.PassiveResolventBound3D
open MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND
open MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND

namespace MathlibExt.Analysis.Scattering.ExplicitResolventBound3D

/-! ### Section 1: the explicit constants -/

section Constants

/-- `|B_R| = 4πR³/3`. -/
def ballVol (R : ℝ) : ℝ := 4 * Real.pi / 3 * R ^ 3

/-- Bound for `∫_X |η u|` when `‖η‖_∞ ≤ M`, `‖u‖_∞ ≤ 1`, `X ⊆ B_R`. -/
def massBound (R M : ℝ) : ℝ := M * ballVol R

/-- The energy constant `γ`: `|A_∞|¹⁰ ≤ γ t` for `t = ‖g‖_∞ ≤ 1`. -/
def energyConst (k R M : ℝ) : ℝ :=
  (64 * (k * massBound R M) / Real.pi) ^ 5 +
    (512 * farFieldLip k R (massBound R M) ^ 3 * (k * massBound R M) / Real.pi) ^ 2

/-- `∫_{ℝ²} B_1`. -/
def ibW0 (k : ℝ) : ℝ := ∫ ξ : R2, helmholtzBoundRadial k 1 ‖ξ‖

/-- `∫_{ℝ²} B_{1/2}`. -/
def ibW1 (k : ℝ) : ℝ := ∫ ξ : R2, helmholtzBoundRadial k (1 / 2) ‖ξ‖

/-- `∫_{ℝ²} (4π|ξ| + k) B_1`. -/
def ibD0 (k : ℝ) : ℝ := ∫ ξ : R2, (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k 1 ‖ξ‖

/-- `∫_{ℝ²} (4π|ξ| + k) B_{1/2}`. -/
def ibD1 (k : ℝ) : ℝ := ∫ ξ : R2, (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (1 / 2) ‖ξ‖

/-- The data-dependent shell coefficient `P = k² (6 sup‖Dχ‖ ∫(4π|ξ|+k)B_1 + sup‖Δχ‖ ∫B_1)`. -/
def shellP (k : ℝ) {R : ℝ} (hR : 0 < R) : ℝ :=
  k ^ 2 * (6 * shellM₁ hR one_pos * ibD0 k + shellM₂ hR one_pos * ibW0 k)

/-- The tail shell coefficient `Q = k² m (6 sup‖Dχ‖ ∫(4π|ξ|+k)B_{1/2} + sup‖Δχ‖ ∫B_{1/2})`. -/
def shellQ (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  k ^ 2 * massBound R M * (6 * shellM₁ hR one_pos * ibD1 k + shellM₂ hR one_pos * ibW1 k)

/-- `κ = k² √(R/2π) M`: `|W| ≤ κ ‖u‖_{L²(X)}` on `X`. -/
def kappa (k R M : ℝ) : ℝ := k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M

/-- Hähner's constant on `B_{R+2}` for the potential `k² (1 + 1_X η)`. -/
def hahnerC (k R M : ℝ) : ℝ := hahnerSourceConst (k ^ 2 * (1 + M)) (R + 2)

/-- `Z = κ √2 K_H √|B_{R+2}|`. -/
def couplingZ (k R M : ℝ) : ℝ :=
  kappa k R M * Real.sqrt 2 * hahnerC k R M * Real.sqrt (ballVol (R + 2))

/-- The spectral cut `K = k/π + (2/π) log(1 + 2 Z Q)`: then `Z Q e^{-πK/2} ≤ 1/2`. -/
def cutK (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  k / Real.pi + 2 / Real.pi * Real.log (1 + 2 * (couplingZ k R M * shellQ k hR M))

/-- `L = log(1 + 4πK/k)`; the strip width is `τ = 2L`. -/
def logK (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  Real.log (1 + 4 * Real.pi * cutK k hR M / k)

/-- `H = (m e^{2kR e^{2L}})^{1/2}`. -/
def ampH (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  (massBound R M * Real.exp (2 * k * R * Real.exp (2 * logK k hR M))) ^ (1 / 2 : ℝ)

/-- The coefficient of `t`: `a = 1 + κ √2 √|B_R| + Z k² M`. -/
def linA (k R M : ℝ) : ℝ :=
  1 + kappa k R M * Real.sqrt 2 * Real.sqrt (ballVol R) + couplingZ k R M * (k ^ 2 * M)

/-- `ψ = k² / (4π (4 Z P H + 1)²)`. -/
def psiC (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi * (4 * (couplingZ k R M * shellP k hR * ampH k hR M) + 1) ^ 2)

/-- **The explicit lower constant** `c(k, R, M) = min (1/(4a+1)) (ψ¹⁰/(γ+1))`. -/
def lowerConst (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  min (1 / (4 * linA k R M + 1)) (psiC k hR M ^ 10 / (energyConst k R M + 1))

/-- **The explicit resolvent bound** `Λ(k, R, M) = c(k, R, M)⁻¹`. -/
def explicitResolventBound (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ := (lowerConst k hR M)⁻¹

end Constants

/-! ### Section 2: elementary facts about the constants -/

section ConstantFacts

theorem ballVol_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ ballVol R := by
  unfold ballVol; have := Real.pi_pos; positivity

theorem massBound_nonneg {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) : 0 ≤ massBound R M :=
  mul_nonneg hM (ballVol_nonneg hR)

theorem helmholtzBoundRadial_nonneg (k s r : ℝ) : 0 ≤ helmholtzBoundRadial k s r := by
  unfold helmholtzBoundRadial; positivity

theorem ibW0_nonneg (k : ℝ) : 0 ≤ ibW0 k :=
  integral_nonneg fun _ => helmholtzBoundRadial_nonneg _ _ _

theorem ibW1_nonneg (k : ℝ) : 0 ≤ ibW1 k :=
  integral_nonneg fun _ => helmholtzBoundRadial_nonneg _ _ _

theorem ibD0_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ ibD0 k :=
  integral_nonneg fun _ => mul_nonneg (by have := Real.pi_pos; positivity)
    (helmholtzBoundRadial_nonneg _ _ _)

theorem ibD1_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ ibD1 k :=
  integral_nonneg fun _ => mul_nonneg (by have := Real.pi_pos; positivity)
    (helmholtzBoundRadial_nonneg _ _ _)

theorem shellM₁_nonneg {R : ℝ} (hR : 0 < R) : 0 ≤ shellM₁ hR one_pos :=
  (norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR one_pos 0)

theorem shellM₂_nonneg {R : ℝ} (hR : 0 < R) : 0 ≤ shellM₂ hR one_pos :=
  (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR one_pos 0)

theorem shellP_nonneg {k : ℝ} (hk : 0 ≤ k) {R : ℝ} (hR : 0 < R) : 0 ≤ shellP k hR := by
  unfold shellP
  have := shellM₁_nonneg hR; have := shellM₂_nonneg hR
  have := ibD0_nonneg hk; have := ibW0_nonneg k
  positivity

theorem shellQ_nonneg {k : ℝ} (hk : 0 ≤ k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ shellQ k hR M := by
  unfold shellQ
  have := shellM₁_nonneg hR; have := shellM₂_nonneg hR
  have := ibD1_nonneg hk; have := ibW1_nonneg k; have := massBound_nonneg hR.le hM
  positivity

theorem kappa_nonneg (k R : ℝ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ kappa k R M := by
  unfold kappa; positivity

theorem hahnerC_pos (k R M : ℝ) : 0 < hahnerC k R M := hahnerSourceConst_pos _ _

theorem couplingZ_nonneg (k R : ℝ) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ couplingZ k R M := by
  unfold couplingZ
  have := kappa_nonneg k R hM; have := hahnerC_pos k R M
  positivity

theorem one_le_linA {k R M : ℝ} (hM : 0 ≤ M) : 1 ≤ linA k R M := by
  unfold linA
  have := kappa_nonneg k R hM; have := couplingZ_nonneg k R hM
  have : 0 ≤ kappa k R M * Real.sqrt 2 * Real.sqrt (ballVol R) := by positivity
  have : 0 ≤ couplingZ k R M * (k ^ 2 * M) := by positivity
  linarith

theorem ampH_nonneg (k : ℝ) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ ampH k hR M :=
  Real.rpow_nonneg (mul_nonneg (massBound_nonneg hR.le hM) (Real.exp_pos _).le) _

theorem psiC_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) :
    0 < psiC k hR M := by
  unfold psiC
  have := Real.pi_pos
  have := couplingZ_nonneg k R hM
  have := shellP_nonneg hk.le hR
  have := ampH_nonneg k hR hM
  have : 0 ≤ couplingZ k R M * shellP k hR * ampH k hR M := by positivity
  positivity

theorem energyConst_nonneg {k R M : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) (hM : 0 ≤ M) :
    0 ≤ energyConst k R M := by
  unfold energyConst farFieldLip
  have := massBound_nonneg hR hM; have := Real.pi_pos
  positivity

theorem lowerConst_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) :
    0 < lowerConst k hR M := by
  unfold lowerConst
  have := one_le_linA (k := k) (R := R) hM
  have := psiC_pos hk hR hM
  have := energyConst_nonneg hk.le hR.le hM
  refine lt_min (by positivity) (by positivity)

theorem explicitResolventBound_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ}
    (hM : 0 ≤ M) : 0 < explicitResolventBound k hR M :=
  inv_pos.mpr (lowerConst_pos hk hR hM)

end ConstantFacts

/-! ### Section 3: the energy step in the normalisation `‖u‖_∞ ≤ 1` -/

section EnergyStep

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R)

include hR hXsub in
theorem measureReal_le_ballVol : (volume : Measure R3).real X ≤ ballVol R := by
  have h := ENNReal.toReal_mono (by rw [volume_closedBall_R3 0 hR.le]; exact ENNReal.ofReal_ne_top)
    (measure_mono (μ := (volume : Measure R3)) hXsub)
  rw [volume_closedBall_R3 0 hR.le, ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity)]
    at h
  exact h

include hXsub in
theorem isFiniteMeasure_restrict_X : IsFiniteMeasure ((volume : Measure R3).restrict X) :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono hXsub).trans_lt (measure_closedBall_lt_top (x := (0 : R3)) (r := R))).ne

/-- `∫_X |η u| ≤ M |B_R|` for `‖η‖ ≤ M`, `‖u‖ ≤ 1`. -/
theorem integral_norm_mul_le_massBound {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X) (hηM : ‖η‖ ≤ M)
    (u : LInfR3 X) (hu : ‖u‖ ≤ 1) :
    ∫ y in X, ‖((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y * u y‖ ≤
      massBound R M := by
  have := isFiniteMeasure_restrict_X hXsub
  have hb : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y * u y‖ ≤ M := by
    filter_upwards [ae_lInfToSupportedL2_eq hX hR hXsub η,
      RellichVolumePotential3DND.ae_norm_le_LInfR3_norm η,
      RellichVolumePotential3DND.ae_norm_le_LInfR3_norm u] with y h1 h2 h3
    rw [h1, norm_mul]
    calc ‖η y‖ * ‖u y‖ ≤ M * 1 := mul_le_mul (h2.trans hηM) (h3.trans hu) (norm_nonneg _) hM
      _ = M := mul_one M
  calc ∫ y in X, ‖((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y * u y‖
      ≤ ∫ y in X, M := integral_mono_ae
        (integrableOn_mul_lInfR3 hR hXsub (lInfToSupportedL2 hX hR hXsub η) u).norm
        (integrable_const M) hb
    _ = (volume : Measure R3).real X * M := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ballVol R * M := mul_le_mul_of_nonneg_right (measureReal_le_ballVol hR hXsub) hM
    _ = massBound R M := by unfold massBound; ring

/-- Passivity transfers to the `L²` representative. -/
theorem passive_lInfToSupportedL2 (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X),
      0 ≤ (((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y).im := by
  filter_upwards [ae_lInfToSupportedL2_eq hX hR hXsub η, hp] with y h1 h2
  rw [h1]; exact h2

/-- The real-variable core of the energy step: both alternatives of E1 give `A¹⁰ ≤ γ t`. -/
theorem pow_ten_le_aux {A G S t m k R : ℝ} (hk : 0 < k) (hR : 0 < R) (hA0 : 0 ≤ A)
    (hG0 : 0 ≤ G) (hS0 : 0 ≤ S) (hGt : G ≤ t) (hSm : S ≤ m) (ht1 : t ≤ 1)
    (h : A ^ 2 ≤ 64 * (k * (G * S)) / Real.pi ∨
      A ^ 5 ≤ 512 * farFieldLip k R S ^ 3 * (k * (G * S)) / Real.pi) :
    A ^ 10 ≤ ((64 * (k * m) / Real.pi) ^ 5 +
      (512 * farFieldLip k R m ^ 3 * (k * m) / Real.pi) ^ 2) * t := by
  have ht0 : 0 ≤ t := hG0.trans hGt
  have hm0 : 0 ≤ m := hS0.trans hSm
  have hπ := Real.pi_pos
  have hGS : k * (G * S) ≤ k * m * t := by
    have := mul_le_mul hGt hSm hS0 ht0
    nlinarith
  have hα0 : 0 ≤ 64 * (k * m) / Real.pi := by positivity
  have hβ0 : 0 ≤ 512 * farFieldLip k R m ^ 3 * (k * m) / Real.pi := by
    unfold farFieldLip; positivity
  have hLip : farFieldLip k R S ≤ farFieldLip k R m := by
    unfold farFieldLip; gcongr
  have hLip0 : 0 ≤ farFieldLip k R S := by unfold farFieldLip; positivity
  rcases h with h | h
  · have h1 : A ^ 2 ≤ 64 * (k * m) / Real.pi * t := by
      refine h.trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hπ]
      linarith
    have h2 : A ^ 10 ≤ (64 * (k * m) / Real.pi * t) ^ 5 := by
      rw [show A ^ 10 = (A ^ 2) ^ 5 by ring]
      exact pow_le_pow_left₀ (by positivity) h1 5
    have h3 : t ^ 5 ≤ t := pow_le_of_le_one ht0 ht1 (by norm_num)
    have h4 : (64 * (k * m) / Real.pi) ^ 5 * t ^ 5 ≤ (64 * (k * m) / Real.pi) ^ 5 * t :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith [sq_nonneg (512 * farFieldLip k R m ^ 3 * (k * m) / Real.pi), mul_pow
      (64 * (k * m) / Real.pi) t 5]
  · have h1 : A ^ 5 ≤ 512 * farFieldLip k R m ^ 3 * (k * m) / Real.pi * t := by
      refine h.trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hπ]
      have hL3 : farFieldLip k R S ^ 3 ≤ farFieldLip k R m ^ 3 := pow_le_pow_left₀ hLip0 hLip 3
      have hkGS : 0 ≤ k * (G * S) := by positivity
      have hm3 : 0 ≤ farFieldLip k R m ^ 3 := by unfold farFieldLip; positivity
      calc 512 * farFieldLip k R S ^ 3 * (k * (G * S))
          ≤ 512 * farFieldLip k R m ^ 3 * (k * (G * S)) := by gcongr
        _ ≤ 512 * farFieldLip k R m ^ 3 * (k * m * t) := by gcongr
        _ = 512 * farFieldLip k R m ^ 3 * (k * m) * t := by ring
    have h2 : A ^ 10 ≤ (512 * farFieldLip k R m ^ 3 * (k * m) / Real.pi * t) ^ 2 := by
      rw [show A ^ 10 = (A ^ 5) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have h3 : t ^ 2 ≤ t := pow_le_of_le_one ht0 ht1 (by norm_num)
    have h4 : (512 * farFieldLip k R m ^ 3 * (k * m) / Real.pi) ^ 2 * t ^ 2 ≤
        (512 * farFieldLip k R m ^ 3 * (k * m) / Real.pi) ^ 2 * t :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    nlinarith [pow_nonneg hα0 5, mul_pow (512 * farFieldLip k R m ^ 3 * (k * m) / Real.pi) t 2]

/-- **Energy step, normalised:** passive `‖η‖ ≤ M`, `‖u‖ ≤ 1`, `‖u - V u‖ ≤ t ≤ 1` give
`|A_∞(ω)|¹⁰ ≤ γ t` at every unit `ω`. -/
theorem norm_farField_pow_ten_le {k : ℝ} (hk : 0 < k) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    (u : LInfR3 X) (hu : ‖u‖ ≤ 1) {t : ℝ}
    (ht : ‖u - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖ ≤ t)
    (ht1 : t ≤ 1) {ω : R3} (hω : ‖ω‖ = 1) :
    ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η) u ω‖ ^ 10 ≤
      energyConst k R M * t := by
  unfold energyConst
  exact pow_ten_le_aux hk hR (norm_nonneg _) (norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _) ht
    (integral_norm_mul_le_massBound hX hR hXsub hM η hηM u hu) ht1
    (norm_farFieldAmplitude3D_le_of_passive hX hk hR hXsub _
      (passive_lInfToSupportedL2 hX hR hXsub η hp) u hω)

/-- The far field is at most `(γ t)^{1/10}`. -/
theorem norm_farField_le_rpow {k : ℝ} (hk : 0 < k) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    (u : LInfR3 X) (hu : ‖u‖ ≤ 1) {t : ℝ}
    (ht : ‖u - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖ ≤ t)
    (ht1 : t ≤ 1) {ω : R3} (hω : ‖ω‖ = 1) :
    ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η) u ω‖ ≤
      (energyConst k R M * t) ^ (1 / 10 : ℝ) := by
  have h := norm_farField_pow_ten_le hX hR hXsub hk hM η hp hηM u hu ht ht1 hω
  have hA0 := norm_nonneg (farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η) u ω)
  calc ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η) u ω‖
      = (‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η) u ω‖ ^ 10) ^ (1 / 10 : ℝ) := by
        rw [show (1 / 10 : ℝ) = ((10 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hA0
          (by norm_num)]
    _ ≤ (energyConst k R M * t) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h (by norm_num)

end EnergyStep

/-! ### Section 4: far field to near field for the volume potential of one contrast -/

section NearField

variable {X : Set R3} {hX : MeasurableSet X} {R : ℝ}

/-- The source `1_X η u` of the volume potential. -/
def srcF (η : SupportedL2 X hX) (u : LInfR3 X) : R3 → ℂ :=
  X.indicator fun y => (η : L2R 3) y * u y

theorem integrable_srcF (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u : LInfR3 X) : Integrable (srcF η u) :=
  (integrableOn_mul_lInfR3 hR hXsub η u).integrable_indicator hX

theorem srcF_eq_zero (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    (y : R3) (hy : R < ‖y‖) : srcF η u y = 0 := by
  refine Set.indicator_of_notMem (fun hyX => ?_) _
  have := hXsub hyX
  rw [mem_closedBall, dist_zero_right] at this
  linarith

theorem integral_norm_srcF (η : SupportedL2 X hX) (u : LInfR3 X) :
    ∫ y, ‖srcF η u y‖ = ∫ y in X, ‖(η : L2R 3) y * u y‖ := by
  rw [← integral_indicator hX]
  congr 1
  funext y
  unfold srcF
  by_cases hy : y ∈ X
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero]

/-- The far-field integral of the source is `4π/k²` times the far field. -/
theorem integral_srcF_mul_exp {k : ℝ} (hk : k ≠ 0) (η : SupportedL2 X hX) (u : LInfR3 X) (ω : R3) :
    ∫ y : R3, srcF η u y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ))) =
      ((4 * Real.pi / k ^ 2 : ℝ) : ℂ) * farFieldAmplitude3D k η u ω := by
  have hπ := Real.pi_pos
  unfold srcF farFieldAmplitude3D
  rw [← mul_assoc, ← Complex.ofReal_mul,
    show 4 * Real.pi / k ^ 2 * (k ^ 2 / (4 * Real.pi)) = 1 by field_simp, Complex.ofReal_one,
    one_mul, ← integral_indicator hX]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  by_cases hy : y ∈ X
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]

theorem helmholtzVolumeRaw_eq_srcF (k : ℝ) (η : SupportedL2 X hX) (u : LInfR3 X) :
    helmholtzVolumeRaw k η u =
      fun x => ((k ^ 2 : ℝ) : ℂ) * ∫ y, helmholtzGreen3D k (x - y) * srcF η u y := by
  funext x
  unfold helmholtzVolumeRaw srcF
  congr 1
  rw [← integral_indicator hX]
  congr 1
  funext y
  by_cases hy : y ∈ X
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]

theorem log_cut_pos {k K : ℝ} (hk : 0 < k) (hK : k / Real.pi ≤ K) :
    0 < Real.log (1 + 4 * Real.pi * K / k) := by
  have hπ := Real.pi_pos
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  exact Real.log_pos (by have : 0 < 4 * Real.pi * K / k := by positivity
                         linarith)

/-- **Near field of `W = V_k(η) u` from its far field** (`d = 1`, `τ = 2L`): at every
`|x| ≥ R + 1`, `W` is differentiable and, with `S = ∫_X |η u|`, `L = log(1 + 4πK/k)`,
`E = (4πε/k²)^{1/2} (S e^{2kRe^{2L}})^{1/2}`:
`|W(x)| ≤ k² (E ∫B_1 + e^{-πK/2} S ∫B_{1/2})` and
`‖DW(x)‖ ≤ k² (E ∫(4π|ξ|+k)B_1 + e^{-πK/2} S ∫(4π|ξ|+k)B_{1/2})`. -/
theorem nearField_of_farField {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X) {ε : ℝ}
    (hfar : ∀ ω : R3, ‖ω‖ = 1 → ‖farFieldAmplitude3D k η u ω‖ ≤ ε) {K : ℝ}
    (hK : k / Real.pi ≤ K) {x : R3} (hx : R + 1 ≤ ‖x‖) :
    DifferentiableAt ℝ (helmholtzVolumeRaw k η u) x ∧
    ‖helmholtzVolumeRaw k η u x‖ ≤ k ^ 2 *
      ((4 * Real.pi * ε / k ^ 2) ^ (1 / 2 : ℝ) *
          ((∫ y in X, ‖(η : L2R 3) y * u y‖) *
            Real.exp (2 * k * R * Real.exp (2 * Real.log (1 + 4 * Real.pi * K / k)))) ^
            (1 / 2 : ℝ) * ibW0 k +
        Real.exp (-(Real.pi * 1 * K / 2)) * (∫ y in X, ‖(η : L2R 3) y * u y‖) * ibW1 k) ∧
    ‖fderiv ℝ (helmholtzVolumeRaw k η u) x‖ ≤ k ^ 2 *
      ((4 * Real.pi * ε / k ^ 2) ^ (1 / 2 : ℝ) *
          ((∫ y in X, ‖(η : L2R 3) y * u y‖) *
            Real.exp (2 * k * R * Real.exp (2 * Real.log (1 + 4 * Real.pi * K / k)))) ^
            (1 / 2 : ℝ) * ibD0 k +
        Real.exp (-(Real.pi * 1 * K / 2)) * (∫ y in X, ‖(η : L2R 3) y * u y‖) * ibD1 k) := by
  have hπ := Real.pi_pos
  set L := Real.log (1 + 4 * Real.pi * K / k) with hL
  have hL0 : 0 < L := log_cut_pos hk hK
  have hdata : ∀ ω : R3, ‖ω‖ = 1 →
      ‖∫ y : R3, srcF η u y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤
        4 * Real.pi * ε / k ^ 2 := fun ω hω => by
    rw [integral_srcF_mul_exp hk.ne', norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    calc 4 * Real.pi / k ^ 2 * ‖farFieldAmplitude3D k η u ω‖
        ≤ 4 * Real.pi / k ^ 2 * ε := mul_le_mul_of_nonneg_left (hfar ω hω) (by positivity)
      _ = 4 * Real.pi * ε / k ^ 2 := by ring
  have hτ : 0 < 2 * L := by linarith
  have hKτ : L ≤ 2 * L := by linarith
  have e1 : L / (2 * L) = 1 / 2 := by field_simp
  have e2 : 1 - L / (2 * L) = 1 / 2 := by rw [e1]; norm_num
  have hW := norm_integral_helmholtzGreen3D_mul_le_of_farField_of_norm hk hR
    (integrable_srcF hR hXsub η u) (srcF_eq_zero hXsub η u) hdata one_pos hx hK hτ hKτ
  have hD := norm_fderiv_integral_helmholtzGreen3D_mul_le_of_farField_of_norm hk hR
    (integrable_srcF hR hXsub η u) (srcF_eq_zero hXsub η u) hdata one_pos hx hK hτ hKτ
  rw [e2, e1, integral_norm_srcF] at hW
  rw [e2, e1, integral_norm_srcF] at hD
  obtain ⟨hdiff, hDb⟩ := hD
  have hk2 : ‖((k ^ 2 : ℝ) : ℂ)‖ = k ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  rw [helmholtzVolumeRaw_eq_srcF]
  refine ⟨hdiff.const_mul _, ?_, ?_⟩
  · rw [norm_mul, hk2]
    exact mul_le_mul_of_nonneg_left hW (sq_nonneg k)
  · rw [fderiv_const_mul hdiff, norm_smul, hk2]
    exact mul_le_mul_of_nonneg_left hDb (sq_nonneg k)

end NearField

/-! ### Section 5: Hähner's estimate for the cut-off potential -/

section Hahner

/-- A function bounded a.e. by `B` and vanishing outside `closedBall 0 r` is in `L²`, and
`∫ |F|² ≤ |B_r| B²`. -/
theorem memLp_two_and_integral_sq_le {F : R3 → ℂ} (hF : AEStronglyMeasurable F volume) {r B : ℝ}
    (hr : 0 < r) (hb : ∀ᵐ x, ‖F x‖ ≤ B) (hs : ∀ x : R3, r < ‖x‖ → F x = 0) :
    MemLp F 2 ∧ ∫ x, ‖F x‖ ^ 2 ≤ ballVol r * B ^ 2 := by
  have hsfin : volume (closedBall (0 : R3) r) ≠ ⊤ :=
    (measure_closedBall_lt_top (x := (0 : R3)) (r := r)).ne
  have hout : ∀ x, x ∉ closedBall (0 : R3) r → F x = 0 := fun x hx =>
    hs x (by rwa [mem_closedBall_zero_iff, not_le] at hx)
  have hInd : F = (closedBall (0 : R3) r).indicator F := by
    funext x
    by_cases hx : x ∈ closedBall (0 : R3) r
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]; exact hout x hx
  have hmem : MemLp F 2 := by
    rw [hInd, memLp_indicator_iff_restrict
      measurableSet_closedBall.nullMeasurableSet]
    have : IsFiniteMeasure ((volume : Measure R3).restrict (closedBall (0 : R3) r)) :=
      isFiniteMeasure_restrict.mpr hsfin
    exact MemLp.of_bound hF.restrict B (ae_restrict_of_ae hb)
  refine ⟨hmem, ?_⟩
  have hg : Integrable ((closedBall (0 : R3) r).indicator fun _ : R3 => B ^ 2) :=
    (integrableOn_const (μ := volume) (s := closedBall (0 : R3) r) hsfin).integrable_indicator
      measurableSet_closedBall
  calc ∫ x, ‖F x‖ ^ 2 ≤ ∫ x, (closedBall (0 : R3) r).indicator (fun _ => B ^ 2) x := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hg ?_
        filter_upwards [hb] with x hx
        by_cases hxs : x ∈ closedBall (0 : R3) r
        · rw [Set.indicator_of_mem hxs]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2
        · rw [Set.indicator_of_notMem hxs, hout x hxs, norm_zero]; norm_num
    _ = ballVol r * B ^ 2 := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, measureReal_def,
          volume_closedBall_R3 0 hr.le,
          ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity)]
        rfl

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R)

include hX in
/-- The truncated potential `Q = 1_X η`: a strongly measurable representative of `η` on `X`,
bounded by `M` everywhere and vanishing off `X`. -/
theorem exists_truncatedPotential {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X) (hηM : ‖η‖ ≤ M) :
    ∃ Q : R3 → ℂ, StronglyMeasurable Q ∧ (∀ x, ‖Q x‖ ≤ M) ∧ (∀ x, x ∉ X → Q x = 0) ∧
      ∀ᵐ x ∂((volume : Measure R3).restrict X), Q x = η x := by
  have hηa : AEStronglyMeasurable (η : R3 → ℂ) ((volume : Measure R3).restrict X) :=
    Lp.aestronglyMeasurable η
  have hsm := hηa.stronglyMeasurable_mk
  refine ⟨X.indicator fun y => if ‖hηa.mk _ y‖ ≤ M then hηa.mk _ y else 0,
    (StronglyMeasurable.ite (measurableSet_le hsm.measurable.norm measurable_const) hsm
      stronglyMeasurable_const).indicator hX,
    fun x => ?_, fun x hx => Set.indicator_of_notMem hx _, ?_⟩
  · by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx]
      split_ifs with h
      · exact h
      · rw [norm_zero]; exact hM
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact hM
  · filter_upwards [hηa.ae_eq_mk, RellichVolumePotential3DND.ae_norm_le_LInfR3_norm η,
      ae_restrict_mem hX] with x h2 h3 hx
    have hηx : ‖hηa.mk _ x‖ ≤ M := by rw [← h2]; exact h3.trans hηM
    rw [Set.indicator_of_mem hx]
    simp only [hηx, ↓reduceIte]
    exact h2.symm

/-- The commutator `[Δ, χ] W` of the shell cutoff is bounded by
`6 sup‖Dχ‖ C_D + C_W sup‖Δχ‖`. -/
theorem norm_cutoffCommutator_shell_le {W : R3 → ℂ} {CWs CD : ℝ} (hCWs : 0 ≤ CWs)
    (hCD : 0 ≤ CD) (hWs : ∀ x : R3, R + 1 ≤ ‖x‖ → ‖x‖ ≤ R + 2 → ‖W x‖ ≤ CWs)
    (hDW : ∀ x : R3, R + 1 ≤ ‖x‖ → ‖x‖ ≤ R + 2 → ‖fderiv ℝ W x‖ ≤ CD) (x : R3) :
    ‖cutoffCommutator (shellCutoff hR one_pos) W x‖ ≤
      6 * shellM₁ hR one_pos * CD + CWs * shellM₂ hR one_pos := by
  have hχ2 : ContDiff ℝ 2 (shellCutoff hR one_pos) :=
    (contDiff_shellCutoff hR one_pos).of_le (by simp)
  have hC1 := shellM₁_nonneg hR
  have hC2 := shellM₂_nonneg hR
  by_cases h1 : ‖x‖ < R + 1
  · rw [cutoffCommutator_eq_zero_of_lt hχ2 W
      (fun y hy => shellCutoff_eq_one hR one_pos y hy) h1, norm_zero]; positivity
  by_cases h2 : R + 2 < ‖x‖
  · rw [cutoffCommutator_eq_zero_of_gt hχ2 W
      (fun y hy => shellCutoff_eq_zero hR one_pos y (by linarith)) h2, norm_zero]; positivity
  push Not at h1 h2
  refine (norm_cutoffCommutator_le _ W x).trans ?_
  have a := norm_fderiv_shellCutoff_le hR one_pos x
  have b := hDW x h1 h2
  have c := hWs x h1 h2
  have d := norm_laplacian_shellCutoff_le hR one_pos x
  have e : ‖fderiv ℝ (shellCutoff hR one_pos) x‖ * ‖fderiv ℝ W x‖ ≤ shellM₁ hR one_pos * CD :=
    mul_le_mul a b (norm_nonneg _) hC1
  have f : ‖W x‖ * ‖Δ (shellCutoff hR one_pos) x‖ ≤ CWs * shellM₂ hR one_pos :=
    mul_le_mul c d (norm_nonneg _) hCWs
  nlinarith

/-- On `X` the right-hand side of the very weak equation is `-k² η (u - V u)`, of size
`≤ k² M t`. -/
theorem norm_source_le_on_X {k M t : ℝ} (hM : 0 ≤ M) (η : LInfR3 X) (hηM : ‖η‖ ≤ M)
    (u : LInfR3 X)
    (ht : ‖u - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖ ≤ t)
    {Q : R3 → ℂ} (hQX : ∀ᵐ x ∂((volume : Measure R3).restrict X), Q x = η x) :
    ∀ᵐ x ∂((volume : Measure R3).restrict X),
      ‖(0 : ℂ) - (k : ℂ) ^ 2 * srcF (lInfToSupportedL2 hX hR hXsub η) u x +
        (k : ℂ) ^ 2 * Q x * (1 * helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u x)‖ ≤
        k ^ 2 * M * t := by
  set ηL := lInfToSupportedL2 hX hR hXsub η
  set W := helmholtzVolumeRaw k ηL u
  have hVu : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      (helmholtzVolumeBilin k hX hR hXsub ηL u : R3 → ℂ) x = W x := by
    rw [helmholtzVolumeBilin_apply]; exact helmholtzVolumeOp_coeFn k hX hR hXsub ηL u
  filter_upwards [ae_lInfToSupportedL2_eq hX hR hXsub η, hQX,
      RellichVolumePotential3DND.ae_norm_le_LInfR3_norm η,
      RellichVolumePotential3DND.ae_norm_le_LInfR3_norm
        (u - helmholtzVolumeBilin k hX hR hXsub ηL u),
      Lp.coeFn_sub u (helmholtzVolumeBilin k hX hR hXsub ηL u), hVu, ae_restrict_mem hX]
      with x h1 h2 h3 h4 h5 h6 hx
  have hSx : srcF ηL u x = η x * u x := by rw [srcF, Set.indicator_of_mem hx, h1]
  have hgx : ‖u x - W x‖ ≤ t := by
    have : ((u - helmholtzVolumeBilin k hX hR hXsub ηL u : LInfR3 X) : R3 → ℂ) x =
        u x - W x := by
      rw [h5, Pi.sub_apply, h6]
    rw [← this]; exact h4.trans ht
  have e : (0 : ℂ) - (k : ℂ) ^ 2 * (η x * u x) + (k : ℂ) ^ 2 * η x * (1 * W x) =
      -((k : ℂ) ^ 2 * η x * (u x - W x)) := by ring
  rw [hSx, h2, e, norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  have hη' : ‖η x‖ ≤ M := h3.trans hηM
  gcongr

/-- **Hähner's estimate for `χ W` (rung E2b-2).** With `W = V_k(η) u` on all of `ℝ³`, the cutoff
`χ` of `NoisyDualRunge3D` (`d = 1`), `‖η‖ ≤ M`, `‖u - V u‖ ≤ t`, and bounds `‖W‖ ≤ C_W`,
`‖DW‖ ≤ C_D` on the shell `R + 1 ≤ |x| ≤ R + 2`:
`∫ |χ W|² ≤ K_H² |B_{R+2}| (6 sup‖Dχ‖ C_D + C_W sup‖Δχ‖ + k² M t)²`. -/
theorem cutoff_source_estimate {k : ℝ} {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X) (hηM : ‖η‖ ≤ M)
    (u : LInfR3 X) {t CWs CD : ℝ}
    (ht : ‖u - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖ ≤ t)
    (hCWs : 0 ≤ CWs) (hCD : 0 ≤ CD)
    (hWd : ∀ x : R3, R + 1 ≤ ‖x‖ →
      DifferentiableAt ℝ (helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u) x)
    (hWs : ∀ x : R3, R + 1 ≤ ‖x‖ → ‖x‖ ≤ R + 2 →
      ‖helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u x‖ ≤ CWs)
    (hDW : ∀ x : R3, R + 1 ≤ ‖x‖ → ‖x‖ ≤ R + 2 →
      ‖fderiv ℝ (helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u) x‖ ≤ CD) :
    MemLp (fun x => shellCutoff hR one_pos x *
      helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u x) 2 ∧
    ∫ x, ‖shellCutoff hR one_pos x *
        helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u x‖ ^ 2 ≤
      hahnerC k R M ^ 2 * (ballVol (R + 2) *
        (6 * shellM₁ hR one_pos * CD + CWs * shellM₂ hR one_pos + k ^ 2 * M * t) ^ 2) := by
  set ηL := lInfToSupportedL2 hX hR hXsub η with hηL
  set W := helmholtzVolumeRaw k ηL u with hWdef
  set χ := shellCutoff hR one_pos with hχdef
  have hr₂ : 0 < R + 2 := by linarith
  have hXsub₂ : X ⊆ closedBall (0 : R3) (R + 2) :=
    hXsub.trans (closedBall_subset_closedBall (by linarith))
  have hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ := contDiff_shellCutoff hR one_pos
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hχ1 : ∀ x : R3, ‖x‖ < R + 1 → χ x = 1 := fun x hx => shellCutoff_eq_one hR one_pos x hx
  have hχ0 : ∀ x : R3, R + 2 < ‖x‖ → χ x = 0 := fun x hx =>
    shellCutoff_eq_zero hR one_pos x (by linarith)
  have hχb : ∀ x, ‖χ x‖ ≤ 1 := fun x => by
    rw [hχdef, shellCutoff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ((shellBump hR one_pos).nonneg)]
    exact (shellBump hR one_pos).le_one
  obtain ⟨CW, hCW, hWb⟩ : ∃ CW : ℝ, 0 ≤ CW ∧ ∀ x : R3, ‖x‖ ≤ R + 2 → ‖W x‖ ≤ CW :=
    ⟨k ^ 2 * (Real.sqrt ((R + 2) / (2 * Real.pi)) * ‖ηL‖ * ‖u‖), by positivity,
      fun x hx => helmholtzVolumeRaw_norm_le_of_norm_le k hr₂ hXsub₂ ηL u hx⟩
  have hWm : AEStronglyMeasurable W volume :=
    RungeDensityPropertyC3D.aestronglyMeasurable_helmholtzVolumeRaw_volume k ηL u
  -- the distributional equation with source `1_X η u`
  have hdist : ∀ φ : 𝓢(R3, ℂ), ∫ x, W x * (Δ (φ : R3 → ℂ) x + (k : ℂ) ^ 2 * φ x) =
      -((k : ℂ) ^ 2) * ∫ x, srcF ηL u x * φ x := fun φ => by
    have h := helmholtz_volumeRaw_distributional k hR hXsub ηL u φ
    simp only [SchwartzMap.laplacian_apply] at h
    rw [hWdef, h, ← integral_indicator hX]
    congr 2
    funext y
    rw [srcF]
    by_cases hy : y ∈ X
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  -- the truncated potential `Q = 1_X η` and the very weak equation for `v = χ W`
  obtain ⟨Q, hQsm, hQb, hQ0, hQX⟩ := exists_truncatedPotential hX hM η hηM
  obtain ⟨F, hFdef⟩ : ∃ F : R3 → ℂ, F = fun x =>
      cutoffCommutator χ W x - (k : ℂ) ^ 2 * srcF ηL u x + (k : ℂ) ^ 2 * Q x * (χ x * W x) :=
    ⟨_, rfl⟩
  have hweak : ∀ φ : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, (χ x * W x) * (Δ φ x + (k : ℂ) ^ 2 * (1 + Q x) * φ x) = ∫ x, F x * φ x :=
    fun φ hφ hφc => by
      rw [hFdef]
      exact cutoff_weak_equation (R := R) (r₁ := R + 1) (r₂ := R + 2) (by linarith) hCD
        hdist (srcF_eq_zero hXsub ηL u) (integrable_srcF hR hXsub ηL u) hWm hWb hWd hDW hχ hχ1
        hχ0 hQsm.aestronglyMeasurable (fun x _ => hQb x) hφ hφc
  -- bounds on the right-hand side
  have hρ := norm_cutoffCommutator_shell_le hR hCWs hCD hWs hDW
  have hFX := norm_source_le_on_X hX hR hXsub (k := k) hM η hηM u ht hQX
  have hBF0 : 0 ≤ 6 * shellM₁ hR one_pos * CD + CWs * shellM₂ hR one_pos := by
    have := shellM₁_nonneg hR; have := shellM₂_nonneg hR; positivity
  have hkMt : 0 ≤ k ^ 2 * M * t := by
    have := (norm_nonneg _).trans ht; positivity
  have hFb : ∀ᵐ x, ‖F x‖ ≤
      6 * shellM₁ hR one_pos * CD + CWs * shellM₂ hR one_pos + k ^ 2 * M * t := by
    filter_upwards [(ae_restrict_iff' hX).mp hFX] with x hx
    by_cases hxX : x ∈ X
    · have hxR : ‖x‖ ≤ R := by
        have := hXsub hxX; rwa [mem_closedBall, dist_zero_right] at this
      rw [hFdef]; simp only
      rw [cutoffCommutator_eq_zero_of_lt hχ2 W hχ1 (by linarith), hχ1 x (by linarith)]
      linarith [hx hxX]
    · have hF' : F x = cutoffCommutator χ W x := by
        rw [hFdef]; simp only
        rw [srcF, Set.indicator_of_notMem hxX, hQ0 x hxX]; ring
      rw [hF']; linarith [hρ x]
  have hFs : ∀ x : R3, R + 2 < ‖x‖ → F x = 0 := fun x hx => by
    rw [hFdef]; simp only
    rw [cutoffCommutator_eq_zero_of_gt hχ2 W hχ0 hx, srcF_eq_zero hXsub ηL u x (by linarith),
      hχ0 x hx]
    ring
  have hFm : AEStronglyMeasurable F volume := by
    rw [hFdef]
    exact ((CutoffWeakForm3D.aestronglyMeasurable_cutoffCommutator hχ2 hWm).sub
      (aestronglyMeasurable_const.mul (integrable_srcF hR hXsub ηL u).aestronglyMeasurable)).add
      ((aestronglyMeasurable_const.mul hQsm.aestronglyMeasurable).mul
        (hχ.continuous.aestronglyMeasurable.mul hWm))
  have hvs : ∀ x : R3, R + 2 < ‖x‖ → χ x * W x = 0 := fun x hx => by rw [hχ0 x hx, zero_mul]
  have hvb : ∀ x, ‖χ x * W x‖ ≤ CW := fun x => by
    by_cases hx : ‖x‖ ≤ R + 2
    · rw [norm_mul]
      calc ‖χ x‖ * ‖W x‖ ≤ 1 * CW := mul_le_mul (hχb x) (hWb x hx) (norm_nonneg _) zero_le_one
        _ = CW := one_mul CW
    · rw [hvs x (not_le.mp hx), norm_zero]; exact hCW
  obtain ⟨hvL2, _⟩ := memLp_two_and_integral_sq_le (F := fun x => χ x * W x)
    (hχ.continuous.aestronglyMeasurable.mul hWm) hr₂ (Eventually.of_forall hvb) hvs
  obtain ⟨hFL2, hFint⟩ := memLp_two_and_integral_sq_le hFm hr₂ hFb hFs
  refine ⟨hvL2, ?_⟩
  have hout : ∀ x : R3, x ∉ closedBall (0 : R3) (R + 2) → R + 2 < ‖x‖ := fun x hx => by
    rwa [mem_closedBall_zero_iff, not_le] at hx
  have hH := helmholtz_source_estimate_3D (c := 0) (R := R + 2) (B := M) (k := k) hvL2 hFL2
    (Eventually.of_forall fun x hx => hvs x (hout x hx))
    (Eventually.of_forall fun x hx => hFs x (hout x hx)) hQsm.aestronglyMeasurable
    (Eventually.of_forall hQb) hweak
  exact hH.trans (mul_le_mul_of_nonneg_left hFint (sq_nonneg _))

end Hahner

/-! ### Section 6: back to `L^∞(X)` -/

section Linfty

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R)

/-- An a.e. bound gives a bound on the `L^∞(X)` norm. -/
theorem norm_le_of_ae_bound_top (u : LInfR3 X) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖u x‖ ≤ C) : ‖u‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top]
  · exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound h)
  · exact Lp.aestronglyMeasurable u

include hXsub in
theorem integrable_norm_sq_lInf (u : LInfR3 X) :
    Integrable (fun y => ‖u y‖ ^ 2) ((volume : Measure R3).restrict X) := by
  have := isFiniteMeasure_restrict_X hXsub
  refine Integrable.of_bound ((Lp.aestronglyMeasurable u).norm.pow 2) (‖u‖ ^ 2) ?_
  filter_upwards [RellichVolumePotential3DND.ae_norm_le_LInfR3_norm u] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hy 2

/-- **The potential on the ball from `‖u‖_{L²(X)}`:** for `‖x‖ ≤ R`,
`|V_k(η) u (x)| ≤ k² √(R/2π) M (∫_X |u|²)^{1/2}` (Cauchy–Schwarz against the Green kernel). -/
theorem norm_helmholtzVolumeRaw_le_kappa (k : ℝ) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hηM : ‖η‖ ≤ M) (u : LInfR3 X) {x : R3} (hxR : ‖x‖ ≤ R) :
    ‖helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u x‖ ≤
      kappa k R M * Real.sqrt (∫ y in X, ‖u y‖ ^ 2) := by
  set ηL := lInfToSupportedL2 hX hR hXsub η
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set I := ∫ y in X, ‖u y‖ ^ 2
  have hI0 : 0 ≤ I := integral_nonneg fun _ => by positivity
  have hu2 := integrable_norm_sq_lInf hXsub u
  have hG_mble : Measurable (fun y : R3 => helmholtzGreen3D k (x - y)) :=
    (measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id)
  have hηu_mble : AEStronglyMeasurable (fun y : R3 => (ηL : L2R 3) y * u y) μX :=
    (Lp.aestronglyMeasurable (ηL : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
  have hprod_mble : AEStronglyMeasurable
      (fun y : R3 => helmholtzGreen3D k (x - y) * ((ηL : L2R 3) y * u y)) μX :=
    hG_mble.aestronglyMeasurable.mul hηu_mble
  have hηu_sq : (∫⁻ y, ‖(ηL : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (M * Real.sqrt I) := by
    have hle : ∫⁻ y, ‖(ηL : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μX ≤ ENNReal.ofReal (M ^ 2 * I) := by
      calc ∫⁻ y, ‖(ηL : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μX
          ≤ ∫⁻ y, ENNReal.ofReal (M ^ 2 * ‖u y‖ ^ 2) ∂μX := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_lInfToSupportedL2_eq hX hR hXsub η,
              RellichVolumePotential3DND.ae_norm_le_LInfR3_norm η] with y h1 h2
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
              (by norm_num), Real.rpow_two]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [h1, norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (h2.trans hηM) 2) (by positivity)
        _ = ENNReal.ofReal (∫ y, M ^ 2 * ‖u y‖ ^ 2 ∂μX) :=
            (ofReal_integral_eq_lintegral_ofReal (hu2.const_mul _)
              (Eventually.of_forall fun y => by positivity)).symm
        _ = ENNReal.ofReal (M ^ 2 * I) := by rw [integral_const_mul]
    calc (∫⁻ y, ‖(ηL : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (M ^ 2 * I)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hle (by norm_num)
      _ = ENNReal.ofReal ((M ^ 2 * I) ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
      _ = ENNReal.ofReal (M * Real.sqrt I) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]
  have hHolder : ∫⁻ y, ‖helmholtzGreen3D k (x - y) * ((ηL : L2R 3) y * u y)‖ₑ ∂μX ≤
      ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * (M * Real.sqrt I)) := by
    have hmul_eq : (fun y : R3 => ‖helmholtzGreen3D k (x - y) * ((ηL : L2R 3) y * u y)‖ₑ) =
        (fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ) *
        (fun y : R3 => ‖(ηL : L2R 3) y * u y‖ₑ) := by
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
              (lintegral_eNorm_sq_helmholtzGreen3D_sub_le_of_norm_le k hX hR hXsub hxR)
              (by norm_num)
        _ = ENNReal.ofReal ((R / (2 * Real.pi)) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
            rw [Real.sqrt_eq_rpow]
    calc ∫⁻ y, ((fun y => ‖helmholtzGreen3D k (x - y)‖ₑ) *
          (fun y => ‖(ηL : L2R 3) y * u y‖ₑ)) y ∂μX
        ≤ (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖(ηL : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
      _ ≤ ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) * ENNReal.ofReal (M * Real.sqrt I) :=
          mul_le_mul' hG_sq hηu_sq
      _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * (M * Real.sqrt I)) := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hint_le : ‖∫ y in X, helmholtzGreen3D k (x - y) * ((ηL : L2R 3) y * u y)‖ ≤
      Real.sqrt (R / (2 * Real.pi)) * (M * Real.sqrt I) :=
    calc ‖∫ y in X, helmholtzGreen3D k (x - y) * ((ηL : L2R 3) y * u y)‖
        ≤ ∫ y in X, ‖helmholtzGreen3D k (x - y) * ((ηL : L2R 3) y * u y)‖ :=
          norm_integral_le_integral_norm _
      _ = (∫⁻ y, ‖helmholtzGreen3D k (x - y) * ((ηL : L2R 3) y * u y)‖ₑ ∂μX).toReal :=
          integral_norm_eq_lintegral_eNorm hprod_mble
      _ ≤ (ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * (M * Real.sqrt I))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder
      _ = Real.sqrt (R / (2 * Real.pi)) * (M * Real.sqrt I) :=
          ENNReal.toReal_ofReal (by positivity)
  unfold helmholtzVolumeRaw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  calc k ^ 2 * ‖∫ y in X, helmholtzGreen3D k (x - y) * ((ηL : L2R 3) y * u y)‖
      ≤ k ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * (M * Real.sqrt I)) :=
        mul_le_mul_of_nonneg_left hint_le (sq_nonneg k)
    _ = kappa k R M * Real.sqrt I := by unfold kappa; ring

/-- **The `L^∞` step:** with `t ≥ ‖u - V u‖`, `‖u‖_∞ ≤ t + κ (∫_X |u|²)^{1/2}` and
`∫_X |u|² ≤ 2 t² |B_R| + 2 ∫ |χ W|²`. -/
theorem norm_le_and_integral_sq_le {k : ℝ} {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X) (hηM : ‖η‖ ≤ M)
    (u : LInfR3 X) {t : ℝ}
    (ht : ‖u - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖ ≤ t)
    (hv : MemLp (fun x => shellCutoff hR one_pos x *
      helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u x) 2) :
    ‖u‖ ≤ t + kappa k R M * Real.sqrt (∫ y in X, ‖u y‖ ^ 2) ∧
    ∫ y in X, ‖u y‖ ^ 2 ≤ 2 * t ^ 2 * ballVol R + 2 * ∫ x, ‖shellCutoff hR one_pos x *
        helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u x‖ ^ 2 := by
  set ηL := lInfToSupportedL2 hX hR hXsub η
  set W := helmholtzVolumeRaw k ηL u
  set χ := shellCutoff hR one_pos
  set V := helmholtzVolumeBilin k hX hR hXsub ηL u
  have ht0 : 0 ≤ t := (norm_nonneg _).trans ht
  have := isFiniteMeasure_restrict_X hXsub
  have hVu : ∀ᵐ x ∂((volume : Measure R3).restrict X), (V : R3 → ℂ) x = W x := by
    simp only [V]
    rw [helmholtzVolumeBilin_apply]; exact helmholtzVolumeOp_coeFn k hX hR hXsub ηL u
  have hsplit : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      y ∈ X ∧ ‖u y - W y‖ ≤ t ∧ χ y * W y = W y := by
    filter_upwards [RellichVolumePotential3DND.ae_norm_le_LInfR3_norm (u - V),
      Lp.coeFn_sub u V, hVu, ae_restrict_mem hX] with y h4 h5 h6 hy
    refine ⟨hy, ?_, ?_⟩
    · have : ((u - V : LInfR3 X) : R3 → ℂ) y = u y - W y := by rw [h5, Pi.sub_apply, h6]
      rw [← this]; exact h4.trans ht
    · have hyR : ‖y‖ ≤ R := by
        have := hXsub hy; rwa [mem_closedBall, dist_zero_right] at this
      rw [show χ y = 1 from shellCutoff_eq_one hR one_pos y (by linarith), one_mul]
  refine ⟨?_, ?_⟩
  · refine norm_le_of_ae_bound_top u (by have := kappa_nonneg k R hM; positivity) ?_
    filter_upwards [hsplit] with y hy'
    obtain ⟨hy, hg, _⟩ := hy'
    have hyR : ‖y‖ ≤ R := by
      have := hXsub hy; rwa [mem_closedBall, dist_zero_right] at this
    have hW := norm_helmholtzVolumeRaw_le_kappa hX hR hXsub k hM η hηM u hyR
    calc ‖u y‖ = ‖(u y - W y) + W y‖ := by ring_nf
      _ ≤ ‖u y - W y‖ + ‖W y‖ := norm_add_le _ _
      _ ≤ t + kappa k R M * Real.sqrt (∫ y in X, ‖u y‖ ^ 2) := add_le_add hg hW
  · have hv2 : Integrable (fun x => ‖χ x * W x‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
    calc ∫ y in X, ‖u y‖ ^ 2 ≤ ∫ y in X, (2 * t ^ 2 + 2 * ‖χ y * W y‖ ^ 2) := by
          refine integral_mono_ae (integrable_norm_sq_lInf hXsub u)
            ((integrable_const _).add (hv2.integrableOn.const_mul 2)) ?_
          filter_upwards [hsplit] with y hy'
          obtain ⟨_, hg, hvW⟩ := hy'
          rw [hvW]
          have h1 : ‖u y‖ ≤ ‖u y - W y‖ + ‖W y‖ := by
            calc ‖u y‖ = ‖(u y - W y) + W y‖ := by ring_nf
              _ ≤ _ := norm_add_le _ _
          have h2 : ‖u y - W y‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
          nlinarith [sq_nonneg (‖u y - W y‖ - ‖W y‖), norm_nonneg (u y), norm_nonneg (W y),
            norm_nonneg (u y - W y)]
      _ = (volume : Measure R3).real X * (2 * t ^ 2) + 2 * ∫ y in X, ‖χ y * W y‖ ^ 2 := by
          rw [integral_add (integrable_const _) (hv2.integrableOn.const_mul 2), setIntegral_const,
            smul_eq_mul, integral_const_mul]
      _ ≤ ballVol R * (2 * t ^ 2) + 2 * ∫ x, ‖χ x * W x‖ ^ 2 := by
          exact add_le_add (mul_le_mul_of_nonneg_right (measureReal_le_ballVol hR hXsub)
            (by positivity)) (mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hv2 (Eventually.of_forall fun _ => by positivity))
              (by norm_num))
      _ = 2 * t ^ 2 * ballVol R + 2 * ∫ x, ‖χ x * W x‖ ^ 2 := by ring

end Linfty

/-! ### Section 7: assembly of the explicit lower bound -/

section Assembly

theorem couplingZ_mul_shellQ_mul_exp_le {k : ℝ} (hk : 0 ≤ k) {R : ℝ} (hR : 0 < R) {M : ℝ}
    (hM : 0 ≤ M) :
    couplingZ k R M * shellQ k hR M * Real.exp (-(Real.pi * 1 * cutK k hR M / 2)) ≤ 1 / 2 := by
  have ha : 0 ≤ couplingZ k R M * shellQ k hR M :=
    mul_nonneg (couplingZ_nonneg k R hM) (shellQ_nonneg hk hR hM)
  have hπ := Real.pi_pos
  have h1 : 0 < 1 + 2 * (couplingZ k R M * shellQ k hR M) := by positivity
  have hsplit : -(Real.pi * 1 * cutK k hR M / 2) =
      -(k / 2) + -Real.log (1 + 2 * (couplingZ k R M * shellQ k hR M)) := by
    unfold cutK; field_simp; ring
  rw [hsplit, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log h1]
  have he : Real.exp (-(k / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc couplingZ k R M * shellQ k hR M *
        (Real.exp (-(k / 2)) * (1 + 2 * (couplingZ k R M * shellQ k hR M))⁻¹)
      ≤ couplingZ k R M * shellQ k hR M *
        (1 * (1 + 2 * (couplingZ k R M * shellQ k hR M))⁻¹) := by gcongr
    _ = couplingZ k R M * shellQ k hR M / (1 + 2 * (couplingZ k R M * shellQ k hR M)) := by
        ring
    _ ≤ 1 / 2 := by rw [div_le_div_iff₀ h1 (by norm_num)]; linarith

/-- The square-root step: from `I ≤ 2 t² V + 2 J` and `J ≤ K² (V₂ ρ²)`,
`√I ≤ √2 t √V + √2 K √V₂ ρ`. -/
theorem sqrt_le_of_integral_bound {I J t V V₂ K ρ : ℝ} (ht : 0 ≤ t) (hV : 0 ≤ V)
    (hV₂ : 0 ≤ V₂) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hI : I ≤ 2 * t ^ 2 * V + 2 * J)
    (hJ : J ≤ K ^ 2 * (V₂ * ρ ^ 2)) :
    Real.sqrt I ≤ Real.sqrt 2 * t * Real.sqrt V + Real.sqrt 2 * K * Real.sqrt V₂ * ρ := by
  have hB1 : 0 ≤ Real.sqrt 2 * t * Real.sqrt V := by positivity
  have hB2 : 0 ≤ Real.sqrt 2 * K * Real.sqrt V₂ * ρ := by positivity
  rw [← Real.sqrt_sq (add_nonneg hB1 hB2)]
  refine Real.sqrt_le_sqrt ?_
  have e1 : (Real.sqrt 2 * t * Real.sqrt V) ^ 2 = 2 * t ^ 2 * V := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hV]
  have e2 : (Real.sqrt 2 * K * Real.sqrt V₂ * ρ) ^ 2 = 2 * (K ^ 2 * (V₂ * ρ ^ 2)) := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hV₂]; ring
  nlinarith [mul_nonneg hB1 hB2]

/-- The arithmetic end of the argument: if `t < c(k, R, M)` the three terms of the near-field
chain add up to less than `1`. -/
theorem false_of_lt_lowerConst {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ}
    (hM : 0 ≤ M) {t : ℝ} (ht0 : 0 ≤ t) (hlt : t < lowerConst k hR M)
    (hmain : 1 ≤ linA k R M * t + couplingZ k R M * shellP k hR *
      ((4 * Real.pi * (energyConst k R M * t) ^ (1 / 10 : ℝ) / k ^ 2) ^ (1 / 2 : ℝ) *
        ampH k hR M) +
      couplingZ k R M * shellQ k hR M * Real.exp (-(Real.pi * 1 * cutK k hR M / 2))) :
    False := by
  have hπ := Real.pi_pos
  have ha1 := one_le_linA (k := k) (R := R) hM
  have hγ0 : 0 ≤ energyConst k R M := energyConst_nonneg hk.le hR.le hM
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = (energyConst k R M * t) ^ (1 / 10 : ℝ) := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (4 * Real.pi * ε / k ^ 2) ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  rw [← hεdef, ← hrdef] at hmain
  have hε0 : 0 ≤ ε := hεdef ▸ Real.rpow_nonneg (mul_nonneg hγ0 ht0) _
  have hc1 : lowerConst k hR M ≤ 1 / (4 * linA k R M + 1) := min_le_left _ _
  have hc2 : lowerConst k hR M ≤ psiC k hR M ^ 10 / (energyConst k R M + 1) :=
    min_le_right _ _
  -- (i) the linear term
  have hi : linA k R M * t < 1 / 4 := by
    have hlt1 : t < 1 / (4 * linA k R M + 1) := lt_of_lt_of_le hlt hc1
    have hpos : 0 < linA k R M := by linarith
    calc linA k R M * t < linA k R M * (1 / (4 * linA k R M + 1)) :=
          mul_lt_mul_of_pos_left hlt1 hpos
      _ = linA k R M / (4 * linA k R M + 1) := by ring
      _ < 1 / 4 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- (ii) the tail term
  have hii := couplingZ_mul_shellQ_mul_exp_le hk.le hR hM
  -- (iii) the data term
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = couplingZ k R M * shellP k hR * ampH k hR M := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    have := shellP_nonneg hk.le hR; have := couplingZ_nonneg k R hM
    have := ampH_nonneg k hR hM; rw [hBdef]; positivity
  have hψ := psiC_pos hk hR hM
  have hγt : energyConst k R M * t ≤ psiC k hR M ^ 10 := by
    have hlt2 : t < psiC k hR M ^ 10 / (energyConst k R M + 1) := lt_of_lt_of_le hlt hc2
    rw [lt_div_iff₀ (by positivity)] at hlt2
    nlinarith
  have hεψ : ε ≤ psiC k hR M := by
    rw [hεdef]
    calc (energyConst k R M * t) ^ (1 / 10 : ℝ) ≤ (psiC k hR M ^ 10) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg hγ0 ht0) hγt (by norm_num)
      _ = psiC k hR M := by
          rw [show (1 / 10 : ℝ) = ((10 : ℕ) : ℝ)⁻¹ by norm_num,
            Real.pow_rpow_inv_natCast hψ.le (by norm_num)]
  have hr : r ≤ 1 / (4 * B + 1) := by
    have h4 : 4 * Real.pi * ε / k ^ 2 ≤ (1 / (4 * B + 1)) ^ 2 := by
      have : 4 * Real.pi * psiC k hR M / k ^ 2 = (1 / (4 * B + 1)) ^ 2 := by
        unfold psiC; rw [← hBdef]; field_simp
      rw [← this]; gcongr
    rw [hrdef, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq (show 0 ≤ 1 / (4 * B + 1) by positivity)]
    exact Real.sqrt_le_sqrt h4
  have hiii : couplingZ k R M * shellP k hR * (r * ampH k hR M) < 1 / 4 := by
    have : couplingZ k R M * shellP k hR * (r * ampH k hR M) = B * r := by rw [hBdef]; ring
    rw [this]
    calc B * r ≤ B * (1 / (4 * B + 1)) := mul_le_mul_of_nonneg_left hr hB0
      _ = B / (4 * B + 1) := by ring
      _ < 1 / 4 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R)

/-- Shell bounds on `W = V_k(η) u` from a far-field bound `ε`, with the cut `K = cutK`. -/
theorem shell_bounds_of_farField {k : ℝ} (hk : 0 < k) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hηM : ‖η‖ ≤ M) (u : LInfR3 X) (hu : ‖u‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hfar : ∀ ω : R3, ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η) u ω‖ ≤ ε)
    {x : R3} (hx : R + 1 ≤ ‖x‖) :
    DifferentiableAt ℝ (helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u) x ∧
    ‖helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u x‖ ≤
      k ^ 2 * ((4 * Real.pi * ε / k ^ 2) ^ (1 / 2 : ℝ) * ampH k hR M * ibW0 k +
        Real.exp (-(Real.pi * 1 * cutK k hR M / 2)) * massBound R M * ibW1 k) ∧
    ‖fderiv ℝ (helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u) x‖ ≤
      k ^ 2 * ((4 * Real.pi * ε / k ^ 2) ^ (1 / 2 : ℝ) * ampH k hR M * ibD0 k +
        Real.exp (-(Real.pi * 1 * cutK k hR M / 2)) * massBound R M * ibD1 k) := by
  have hπ := Real.pi_pos
  have hQ0 := shellQ_nonneg hk.le hR hM
  have hZ0 := couplingZ_nonneg k R hM
  have hK : k / Real.pi ≤ cutK k hR M := by
    have : 0 ≤ 2 / Real.pi * Real.log (1 + 2 * (couplingZ k R M * shellQ k hR M)) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))
    unfold cutK; linarith
  have hS : ∫ y in X, ‖(lInfToSupportedL2 hX hR hXsub η : L2R 3) y * u y‖ ≤ massBound R M :=
    integral_norm_mul_le_massBound hX hR hXsub hM η hηM u hu
  have hS0 : 0 ≤ ∫ y in X, ‖(lInfToSupportedL2 hX hR hXsub η : L2R 3) y * u y‖ :=
    integral_nonneg fun _ => norm_nonneg _
  have hamp : ((∫ y in X, ‖(lInfToSupportedL2 hX hR hXsub η : L2R 3) y * u y‖) *
      Real.exp (2 * k * R * Real.exp (2 * Real.log (1 + 4 * Real.pi * cutK k hR M / k)))) ^
        (1 / 2 : ℝ) ≤ ampH k hR M := by
    unfold ampH logK
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le) (by norm_num)
  have hW0 := ibW0_nonneg k
  have hW1 := ibW1_nonneg k
  have hD0 := ibD0_nonneg hk.le
  have hD1 := ibD1_nonneg hk.le
  have hr0 : 0 ≤ (4 * Real.pi * ε / k ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  obtain ⟨hd, h1, h2⟩ := nearField_of_farField hk hR hXsub _ u hfar hK hx
  refine ⟨hd, h1.trans ?_, h2.trans ?_⟩ <;> gcongr

/-- The near-field chain for unit `u`: shell bounds with weights `r`, `e` give
`1 ≤ a t + Z P r H + Z Q e`. -/
theorem one_le_of_shell_bounds {k : ℝ} (hk : 0 < k) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hηM : ‖η‖ ≤ M) (u : LInfR3 X) (hu : ‖u‖ = 1) {t r e : ℝ}
    (ht : ‖u - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖ ≤ t)
    (hr0 : 0 ≤ r) (he0 : 0 ≤ e)
    (hWd : ∀ x : R3, R + 1 ≤ ‖x‖ →
      DifferentiableAt ℝ (helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u) x)
    (hWs : ∀ x : R3, R + 1 ≤ ‖x‖ → ‖x‖ ≤ R + 2 →
      ‖helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u x‖ ≤
        k ^ 2 * (r * ampH k hR M * ibW0 k + e * massBound R M * ibW1 k))
    (hDW : ∀ x : R3, R + 1 ≤ ‖x‖ → ‖x‖ ≤ R + 2 →
      ‖fderiv ℝ (helmholtzVolumeRaw k (lInfToSupportedL2 hX hR hXsub η) u) x‖ ≤
        k ^ 2 * (r * ampH k hR M * ibD0 k + e * massBound R M * ibD1 k)) :
    1 ≤ linA k R M * t + couplingZ k R M * shellP k hR * (r * ampH k hR M) +
      couplingZ k R M * shellQ k hR M * e := by
  have hH0 := ampH_nonneg k hR hM
  have hm0 := massBound_nonneg hR.le hM
  have hW0 := ibW0_nonneg k
  have hW1 := ibW1_nonneg k
  have hD0 := ibD0_nonneg hk.le
  have hD1 := ibD1_nonneg hk.le
  have hC1 := shellM₁_nonneg hR
  have hC2 := shellM₂_nonneg hR
  have ht0 : 0 ≤ t := (norm_nonneg _).trans ht
  obtain ⟨hvL2, hv⟩ := cutoff_source_estimate hX hR hXsub hM η hηM u ht
    (by positivity) (by positivity) hWd hWs hDW
  obtain ⟨hLinf, hI⟩ := norm_le_and_integral_sq_le hX hR hXsub hM η hηM u ht hvL2
  have hsq := sqrt_le_of_integral_bound ht0 (ballVol_nonneg hR.le)
    (ballVol_nonneg (show 0 ≤ R + 2 by linarith)) (hahnerC_pos k R M).le
    (by positivity) hI hv
  have hκ := kappa_nonneg k R hM
  calc (1 : ℝ) = ‖u‖ := hu.symm
    _ ≤ _ := hLinf
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq hκ)
    _ = _ := by unfold linA couplingZ shellP shellQ; ring

/-- **The explicit lower bound for unit `u`.** -/
theorem lowerConst_le_of_norm_eq_one {k : ℝ} (hk : 0 < k) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    (u : LInfR3 X) (hu : ‖u‖ = 1) :
    lowerConst k hR M ≤
      ‖u - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖ := by
  by_contra hlt
  push Not at hlt
  generalize htd : ‖u - helmholtzVolumeBilin k hX hR hXsub
    (lInfToSupportedL2 hX hR hXsub η) u‖ = t at hlt
  have ht := htd.le
  have ht0 : 0 ≤ t := htd ▸ norm_nonneg _
  have ht1 : t ≤ 1 := by
    have ha1 := one_le_linA (k := k) (R := R) hM
    have hc1 : lowerConst k hR M ≤ 1 / (4 * linA k R M + 1) := min_le_left _ _
    have : 1 / (4 * linA k R M + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hfar := fun (ω : R3) (hω : ‖ω‖ = 1) =>
    norm_farField_le_rpow hX hR hXsub hk hM η hp hηM u hu.le ht ht1 hω
  have hε0 : 0 ≤ (energyConst k R M * t) ^ (1 / 10 : ℝ) :=
    Real.rpow_nonneg (mul_nonneg (energyConst_nonneg hk.le hR.le hM) ht0) _
  have hnear := fun (x : R3) (hx : R + 1 ≤ ‖x‖) =>
    shell_bounds_of_farField hX hR hXsub hk hM η hηM u hu.le hε0 hfar hx
  have hr0 : 0 ≤ (4 * Real.pi * (energyConst k R M * t) ^ (1 / 10 : ℝ) / k ^ 2) ^
      (1 / 2 : ℝ) := Real.rpow_nonneg (by have := Real.pi_pos; positivity) _
  have hmain := one_le_of_shell_bounds hX hR hXsub hk hM η hηM u hu ht hr0 (Real.exp_pos _).le
    (fun x hx => (hnear x hx).1) (fun x hx _ => (hnear x hx).2.1)
    (fun x hx _ => (hnear x hx).2.2)
  exact false_of_lt_lowerConst hk hR hM ht0 hlt hmain

/-- **Explicit lower bound (rung E3):** for `k > 0`, `X ⊆ closedBall 0 R`, passive `η` with
`‖η‖_∞ ≤ M` and EVERY `u ∈ L^∞(X)`: `c(k, R, M) ‖u‖ ≤ ‖u - V_k(η) u‖`. -/
theorem lowerConst_le_norm_sub_of_passive {k : ℝ} (hk : 0 < k) {M : ℝ} (hM : 0 ≤ M)
    (η : LInfR3 X) (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im)
    (hηM : ‖η‖ ≤ M) (u : LInfR3 X) :
    lowerConst k hR M * ‖u‖ ≤
      ‖u - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖ := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  set T := helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set u' : LInfR3 X := ((‖u‖⁻¹ : ℝ) : ℂ) • u with hu'def
  have hu' : ‖u'‖ = 1 := by
    rw [hu'def, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have h := lowerConst_le_of_norm_eq_one hX hR hXsub hk hM η hp hηM u' hu'
  have hlin : u' - T u' = ((‖u‖⁻¹ : ℝ) : ℂ) • (u - T u) := by
    rw [hu'def, map_smul, smul_sub]
  rw [hlin, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)] at h
  calc lowerConst k hR M * ‖u‖ ≤ ‖u‖⁻¹ * ‖u - T u‖ * ‖u‖ := mul_le_mul_of_nonneg_right h hn.le
    _ = ‖u - T u‖ := by field_simp

/-- **Explicit resolvent bound:** `‖(1 - V_k(η))⁻¹‖_{L^∞(X) → L^∞(X)} ≤ Λ(k, R, M)` for every
passive `η ∈ L^∞(X)` with `‖η‖_∞ ≤ M`, `X ⊆ closedBall 0 R`; `Λ` does not depend on `X`. -/
theorem norm_lsResolvent_le_explicit {k : ℝ} (hk : 0 < k) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) :
    ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
      explicitResolventBound k hR M := by
  change ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub _)‖ ≤ _
  exact norm_inverse_le_of_lowerBound _ (isUnit_of_passive hk hX hR hXsub η hp)
    (lowerConst_pos hk hR hM) fun u => by
      rw [sub_apply, one_apply_eq_self]
      exact lowerConst_le_norm_sub_of_passive hX hR hXsub hk hM η hp hηM u

end Assembly

/-! ### Section 8: the rate theorem with the explicit `Λ`, and capstone clause 9 -/

/-- **Noisy plane-wave stability with an explicit rate and an explicit resolvent bound** (3D,
passive media). R6a (`norm_sub_le_rate_of_noisy_farField`) with its resolvent hypothesis discharged
by `norm_lsResolvent_le_explicit`, i.e. with `Λ = explicitResolventBound k hR M` in place of the
compactness constant of `exists_resolvent_bound_of_passive`. -/
theorem norm_sub_le_rate_of_noisy_farField_explicit {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {L : ℝ} (hRL : 2 * R < L) {M α S_H γ : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    ∃ δ₀ > 0, ∀ η₁ η₂ : LInfR3 X,
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im) →
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im) →
      ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        rateConst k R L M S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ) := by
  obtain ⟨δ₀, hδ₀, hrate⟩ := norm_sub_le_rate_of_noisy_farField hk hX hR hXsub hRL hM
    (explicitResolventBound_pos hk hR hM).le hα hSH hγ
  exact ⟨δ₀, hδ₀, fun η₁ η₂ hp₁ hp₂ hM₁ hM₂ =>
    hrate η₁ η₂ hp₁ hp₂ hM₁ hM₂ (norm_lsResolvent_le_explicit hX hR hXsub hk hM η₁ hp₁ hM₁)
      (norm_lsResolvent_le_explicit hX hR hXsub hk hM η₂ hp₂ hM₂)⟩

section Capstone

variable {X : Set R3}

/-- **Explicit resolvent bound on the passive class** (clause 9): for every `M ≥ 0`, every passive
`η ∈ L^∞(X)` with `‖η‖_∞ ≤ M` has `‖(1 - V_k(η))⁻¹‖ ≤ Λ(k, R, M)`, the closed-form constant
`explicitResolventBound k hR M` (no dependence on `X` beyond `X ⊆ closedBall 0 R`). -/
def ExplicitResolventBoundPassive (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∀ η : LInfR3 X, IsPassive η → ‖η‖ ≤ M →
    ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ explicitResolventBound k hR M

/-- **Clause 9 holds** for every `k > 0` and `X ⊆ closedBall 0 R`. -/
theorem explicitResolventBoundPassive {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) :
    ExplicitResolventBoundPassive k hX hR hXsub := fun _ hM η hp hηM =>
  norm_lsResolvent_le_explicit hX hR hXsub hk hM η hp hηM

/-- **Physical diffraction tomography in 3D with an explicit resolvent bound.** Clauses 1-8 are
those of `physical_diffraction_tomography_3D_rate_passive`; clause 9 is
`ExplicitResolventBoundPassive`: the resolvent bound behind clause 8 has the closed form
`explicitResolventBound k hR M`. -/
theorem physical_diffraction_tomography_3D_rate_explicit {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L) :
    -- 1. Forward problem: unique total field, which solves the Helmholtz equation
    (∀ η : SupportedL2 X hX, IsPassiveL2 η → ∀ θ : R3, ‖θ‖ = 1 →
      (∃! u : LInfR3 X, u = incidentPlaneWave k θ X + helmholtzVolumeBilin k hX hR hXsub η u) ∧
      totalField k hX hR hXsub η θ = incidentPlaneWave k θ X +
        helmholtzVolumeBilin k hX hR hXsub η (totalField k hX hR hXsub η θ) ∧
      ∀ φ : 𝓢(R3, ℂ),
        ∫ x : R3, totalWavefield3D k θ η (totalField k hX hR hXsub η θ) x *
          (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : L2R 3) x) * φ x) = 0) ∧
    -- 2. Uniqueness: plane-wave far fields at one k determine a passive contrast
    (∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ →
      SamePlaneWaveData k hX hR hXsub η₁ η₂ → η₁ = η₂) ∧
    -- 3. Plane-wave data determine the CGO scattering transform
    (∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ →
      SamePlaneWaveData k hX hR hXsub η₁ η₂ → ∀ (ξ : R3) (s : ℝ),
        cgoScatteringTransform hX hR hXsub k η₁ ξ s hRL =
          cgoScatteringTransform hX hR hXsub k η₂ ξ s hRL) ∧
    -- 4. Fourier limit of the (η-built) CGO transform, with explicit rate
    (∀ (η : LInfR3 X) (ξ : R3),
      Tendsto (fun s : ℝ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL)
        atTop (𝓝 (𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ))) ∧
      ∀ s : ℝ, 0 < s → L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
          L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) ∧
    -- 5. Stable Born branch on a visible model class
    (∀ {ι : Type} [Fintype ι] (θ : ι → R3) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
      {V : Submodule ℂ (L2R 3)} (hV : V ≤ SupportedL2 X hX) [CompleteSpace V] {c ρ : ℝ}
      (hc : 0 < c) (hvis : VisibleOn Y hY V c), 0 < ρ → ρ < 1 →
      ∀ (η : SupportedL2 X hX), IsPassiveL2 η → ∀ (hmem : (η : L2R 3) ∈ V),
        maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) *
            ‖η‖ <
          (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) →
        (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
            η =
          multiAngleMeasBilin (fun _ => k) θ hX Y hY η
            (fun j => totalField k hX hR hXsub η (θ j)) ∧
        (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub hV).invBornSum
            (visibleLeftInverse Y hY V hc hvis)
            ((multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
              η) = ⟨_, hmem⟩ ∧
        ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
          ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ →
            ‖ϕ_δ - (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
              η‖ ≤ δ →
            ‖invBornPartialSum (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub hV)
                (visibleLeftInverse Y hY V hc hvis) ϕ_δ
                (max 1 (optimalTruncOrder ρ δ)) - ⟨_, hmem⟩‖ ≤ C_opt * δ) ∧
    -- 6. Noisy plane-wave stability, uniform on an a priori class
    NoisyPlaneWaveStability k hX hR hXsub hRL ∧
    -- 7. Noisy plane-wave stability with an explicit logarithmic rate in `δ`
    NoisyPlaneWaveStabilityRate k hX hR hXsub hRL ∧
    -- 8. The same rate on the class `‖ηⱼ‖_∞ ≤ M` plus `H^α` (resolvent bound derived from `M`)
    NoisyPlaneWaveStabilityRatePassive k hX hR hXsub hRL ∧
    -- 9. The resolvent bound on the passive class `‖η‖_∞ ≤ M` is explicit
    ExplicitResolventBoundPassive k hX hR hXsub := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    physical_diffraction_tomography_3D_rate_passive hk hX hR hXsub hRL
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, explicitResolventBoundPassive hk hX hR hXsub⟩

end Capstone

end MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
