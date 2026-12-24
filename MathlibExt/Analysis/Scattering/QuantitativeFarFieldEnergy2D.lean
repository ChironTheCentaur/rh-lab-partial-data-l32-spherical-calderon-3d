/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D

/-!
# A quantitative optical theorem in 2D: small residual, small far field

Rung E1 of the explicit 2D resolvent bound (R7 of the AB4 2D noisy plane-wave stability line,
the 2D analogue of `QuantitativeFarFieldEnergy3D`). `PassiveNonResonance2D` proves that
`1 - V_k(η)` is invertible on `L²(X)` for passive bounded `η`, but gives no bound on the inverse;
the 2D noisy stability rate (`NoisyPlaneWaveStabilityAssembly2D`, `NoisyPlaneWaveLogRate2D`)
therefore carries the resolvent bound `Λ` as a hypothesis. The qualitative uniqueness behind
invertibility has three steps: energy (a homogeneous solution in a passive medium has zero far
field, `HomogeneousFarFieldVanishing2D`), Rellich (zero far field ⇒ zero field outside the
scatterer) and unique continuation. This file makes the FIRST step quantitative on `L²(X)`: if
`g = u - V_k(η) u` is small in `L²(X)`, the far field of `u` is small uniformly on `S¹`, with
explicit constants.

## Main results

* `lsFarField2D_energy_identity`: for EVERY `u ∈ L²(X)` (no equation assumed), `k > 0` and bounded
  `η`, with `g = u - V_k(η) u`,
  `k ∫_{S¹} |A|² = k² (Im ∫_X conj(g) η u - ∫_X (Im η) |u|²)`
  (the optical theorem with a residual; `homogeneous_energy_identity2D` is the case `g = 0`).
* `integral_lsFarField2D_sq_le_of_passive`: passive `η`, `|η| ≤ B` ⇒
  `∫_{S¹} |A|² ≤ k B ‖g‖₂ ‖u‖₂`.
* `norm_lsFarField2D_sub_le`: `A` is Lipschitz on directions,
  `|A(ω) - A(ω')| ≤ (8πk)^{-1/2} |k| R |ω - ω'| ∫ |s|`, `s = k² η u` the source.
* `toSphere_arc_ge`: an arc `{ω ∈ S¹ : |ω - ω₀| < r}`, `0 < r ≤ 1`, has measure `≥ π r² / 8`.
* `sq_le_or_pow_four_le_of_lipschitz`: a function on `S¹` with Lipschitz constant `Lip` and
  `∫ |F|² ≤ I` satisfies `|F(ω₀)|² ≤ 32 I / π` or `|F(ω₀)|⁴ ≤ 128 Lip² I / π`.
* **`norm_lsFarField2D_le_of_passive`**: passive `η`, `|η| ≤ B`, `X ⊆ closedBall 0 R`: for every
  `u ∈ L²(X)` and unit `ω`, `|A(ω)|² ≤ 32 I/π` or `|A(ω)|⁴ ≤ 128 Lip² I/π`, with
  `I = k B ‖g‖₂ ‖u‖₂` and `Lip = farFieldLip2D k R (∫ |s|)`.
* `norm_fourierData_eq`: the Fourier data `∫ e^{-ik⟨ω,y⟩} s(y) dy` used by the far-to-near step
  `HelmholtzSpectralFactorFarField2D` is `√(8πk) |A(ω)|` in norm.

## Not in this file

Steps 2 and 3 (far-to-near with `HelmholtzSpectralFactorFarField2D` /
`HelmholtzVolumeGradientBound2D`, Hähner's estimate with a source term `HahnerSourceEstimateND`
at `d = 2` with the 2D cutoff weak form) and the assembly into an explicit `Λ(k, R, M)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric FourierTransform Complex
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.DampedGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace Pointwise

namespace MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D

/-! ## Section 1: Cauchy–Schwarz on `L²(X)` -/

section CauchySchwarz

variable {X : Set R2}

/-- Cauchy–Schwarz on `L²(X)`: `∫_X |a| |b| ≤ ‖a‖₂ ‖b‖₂`. -/
theorem integral_norm_mul_norm_le (a b : Lp ℂ 2 (volX X)) :
    ∫ y, ‖a y‖ * ‖b y‖ ∂volX X ≤ ‖a‖ * ‖b‖ := by
  have hL2 : ∀ r : Lp ℂ 2 (volX X),
      (∫ y, ‖r y‖ ^ (2 : ℝ) ∂volX X) ^ (1 / (2 : ℝ)) = ‖r‖ := by
    intro r
    have h := (Lp.memLp r).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    rw [Lp.norm_def, h, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
    norm_num
  have hm : ∀ r : Lp ℂ 2 (volX X), MemLp (r : R2 → ℂ) (ENNReal.ofReal 2) (volX X) := by
    intro r
    rw [ENNReal.ofReal_ofNat]
    exact Lp.memLp r
  calc ∫ y, ‖a y‖ * ‖b y‖ ∂volX X
      ≤ (∫ y, ‖a y‖ ^ (2 : ℝ) ∂volX X) ^ (1 / (2 : ℝ)) *
          (∫ y, ‖b y‖ ^ (2 : ℝ) ∂volX X) ^ (1 / (2 : ℝ)) :=
        integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hm a) (hm b)
    _ = ‖a‖ * ‖b‖ := by rw [hL2, hL2]

theorem integrable_norm_mul_norm (a b : Lp ℂ 2 (volX X)) :
    Integrable (fun y => ‖a y‖ * ‖b y‖) (volX X) := by
  have h := (Lp.memLp a).integrable_mul (Lp.memLp b) (p := 2) (q := 2)
  exact h.norm.congr (Eventually.of_forall fun y => by simp)

/-- For a bounded contrast, `y ↦ conj(a(y)) η(y) b(y)` is integrable on `X`. -/
theorem integrable_conj_mul_eta_mul₂ (η a b : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) :
    Integrable (fun y => starRingEnd ℂ (a y) * ((η : R2 → ℂ) y * b y)) (volX X) := by
  refine ((integrable_norm_mul_norm a b).const_mul B).mono' ?_ ?_
  · exact (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable a)).mul
      ((Lp.aestronglyMeasurable η).mul (Lp.aestronglyMeasurable b))
  · filter_upwards [hB] with y hy
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc ‖(a : R2 → ℂ) y‖ * (‖(η : R2 → ℂ) y‖ * ‖(b : R2 → ℂ) y‖)
        ≤ ‖(a : R2 → ℂ) y‖ * (B * ‖(b : R2 → ℂ) y‖) := by gcongr
      _ = B * (‖(a : R2 → ℂ) y‖ * ‖(b : R2 → ℂ) y‖) := by ring

/-- `‖∫_X conj(a) η b‖ ≤ B ‖a‖₂ ‖b‖₂` for `|η| ≤ B`. -/
theorem norm_integral_conj_mul_eta_mul_le (η a b : Lp ℂ 2 (volX X)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) :
    ‖∫ y, starRingEnd ℂ (a y) * ((η : R2 → ℂ) y * b y) ∂volX X‖ ≤ B * (‖a‖ * ‖b‖) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ y, ‖starRingEnd ℂ (a y) * ((η : R2 → ℂ) y * b y)‖ ∂volX X
      ≤ ∫ y, B * (‖a y‖ * ‖b y‖) ∂volX X := by
        refine integral_mono_ae (integrable_conj_mul_eta_mul₂ η a b hB).norm
          ((integrable_norm_mul_norm a b).const_mul B) ?_
        filter_upwards [hB] with y hy
        rw [norm_mul, norm_mul, Complex.norm_conj]
        calc ‖(a : R2 → ℂ) y‖ * (‖(η : R2 → ℂ) y‖ * ‖(b : R2 → ℂ) y‖)
            ≤ ‖(a : R2 → ℂ) y‖ * (B * ‖(b : R2 → ℂ) y‖) := by gcongr
          _ = B * (‖(a : R2 → ℂ) y‖ * ‖(b : R2 → ℂ) y‖) := by ring
    _ = B * ∫ y, ‖a y‖ * ‖b y‖ ∂volX X := integral_const_mul _ _
    _ ≤ B * (‖a‖ * ‖b‖) := mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le a b) hB0

end CauchySchwarz

/-! ## Section 2: the optical theorem with a residual -/

section Energy

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ Metric.closedBall (0 : R2) R)

include hk hX hXsub in
/-- For EVERY `u ∈ L²(X)`, the undamped pairing of the scattered field with the source is
`k² (∫_X conj(u) η u - ∫_X conj(g) η u)`, `g = u - V_k(η) u`. -/
theorem pairing_eq_sub (η u : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) :
    ∫ x, starRingEnd ℂ (volumePotential2D k (lsSource2D (X := X) k η u) x) *
        lsSource2D (X := X) k η u x =
      ((k ^ 2 : ℝ) : ℂ) * ((∫ y in X, starRingEnd ℂ (u y) * ((η : R2 → ℂ) y * u y)) -
        ∫ y in X, starRingEnd ℂ ((u - lsOp2D hk hX hXsub η u : Lp ℂ 2 (volX X)) y) *
          ((η : R2 → ℂ) y * u y)) := by
  have hind : (fun x => starRingEnd ℂ (volumePotential2D k (lsSource2D (X := X) k η u) x) *
      lsSource2D (X := X) k η u x) = X.indicator (fun x =>
        starRingEnd ℂ (scatteredField2D k η u x) * (((k ^ 2 : ℝ) : ℂ) * (η : R2 → ℂ) x * u x)) := by
    ext x
    unfold lsSource2D
    by_cases hx : x ∈ X <;> simp [hx, scatteredField2D, lsSource2D]
  rw [hind, integral_indicator hX, ← integral_sub (integrable_conj_mul_eta_mul₂ η u u hB)
    (integrable_conj_mul_eta_mul₂ η (u - lsOp2D hk hX hXsub η u) u hB), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [lsOp2D_ae_eq_scatteredField2D hk hX hXsub η u,
    Lp.coeFn_sub u (lsOp2D hk hX hXsub η u)] with x hx hsub
  rw [hsub, Pi.sub_apply, ← hx, map_sub]
  ring

include hk hX hXsub in
/-- **Optical theorem with a residual (2D):** for every `k > 0`, every bounded contrast `η ∈ L²(X)`
and EVERY `u ∈ L²(X)`, with `g = u - V_k(η) u`,
`k ∫_{S¹} |A|² = k² (Im ∫_X conj(g) η u - ∫_X (Im η) |u|²)`, `A = lsFarField2D k η u`. -/
theorem lsFarField2D_energy_identity (η u : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) :
    k * (∫ ω : Metric.sphere (0 : R2) 1, ‖lsFarField2D k η u (ω : R2)‖ ^ 2
        ∂((volume : Measure R2).toSphere)) =
      k ^ 2 * ((∫ y in X, starRingEnd ℂ ((u - lsOp2D hk hX hXsub η u : Lp ℂ 2 (volX X)) y) *
          ((η : R2 → ℂ) y * u y)).im - ∫ y in X, ((η : R2 → ℂ) y).im * ‖(u : R2 → ℂ) y‖ ^ 2) := by
  set s := lsSource2D (X := X) k η u with hs_def
  have hs1 : Integrable s := integrable_lsSource2D hX k η u
  have hs2 : MemLp s 2 := memLp_lsSource2D_of_bounded hX k η u hB
  have hsupp : ∀ y : R2, R < ‖y‖ → s y = 0 := fun y hy => lsSource2D_eq_zero hXsub k η u hy
  set S : ℝ := ∫ ω : Metric.sphere (0 : R2) 1, ‖𝓕 s ((k / (2 * Real.pi)) • (ω : R2))‖ ^ 2
    ∂((volume : Measure R2).toSphere) with hS
  set Q : ℝ := (∫ y in X, starRingEnd ℂ ((u - lsOp2D hk hX hXsub η u : Lp ℂ 2 (volX X)) y) *
    ((η : R2 → ℂ) y * u y)).im with hQ
  set J : ℝ := ∫ y in X, ((η : R2 → ℂ) y).im * ‖(u : R2 → ℂ) y‖ ^ 2 with hJ
  have hLHS := (Complex.continuous_im.tendsto _).comp (tendsto_damped_pairing2D hk hs1 hs2 hsupp)
  rw [pairing_eq_sub hk hX hXsub η u hB, Complex.im_ofReal_mul, Complex.sub_im,
    im_integral_conj_mul_eta_mul_self η u hB] at hLHS
  have hRHS := (tendsto_lorentzian2D_fourier_sq hk hs1).neg
  have hEq : (fun γ : ℝ => -∫ ξ, lorentzian2D k γ ‖ξ‖ * ‖𝓕 s ξ‖ ^ 2) =ᶠ[𝓝[>] 0]
      (Complex.im ∘ fun γ : ℝ => ∫ x, starRingEnd ℂ
        (∫ y, dampedGreen2D ((γ : ℂ) - I * k) (x - y) * s y) * s x) := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    exact (damped_pairing2D hs1 hs2 hk hγ).2.symm
  have habs : k ^ 2 * (J - Q) = -((8 * Real.pi)⁻¹ * S) :=
    tendsto_nhds_unique hLHS (hRHS.congr' hEq)
  have hpt : ∀ ω : Metric.sphere (0 : R2) 1, ‖lsFarField2D k η u (ω : R2)‖ ^ 2 =
      (8 * Real.pi * k)⁻¹ * ‖𝓕 s ((k / (2 * Real.pi)) • (ω : R2))‖ ^ 2 := fun ω =>
    norm_sq_lsFarField2D hk η u _
  simp_rw [hpt]
  rw [integral_const_mul, ← hS]
  have hS' : S = 8 * Real.pi * (k ^ 2 * (Q - J)) := by
    have hpi : (8 * Real.pi)⁻¹ ≠ 0 := by positivity
    field_simp at habs
    linarith
  rw [hS']
  field_simp

include hk hX hXsub in
/-- **Passive media: small residual, small far field (in `L²(S¹)`).** For `|η| ≤ B`,
`0 ≤ Im η` a.e. on `X` and every `u ∈ L²(X)`, `∫_{S¹} |A|² ≤ k B ‖u - V_k(η) u‖₂ ‖u‖₂`. -/
theorem integral_lsFarField2D_sq_le_of_passive (η u : Lp ℂ 2 (volX X)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B)
    (hpassive : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) :
    (∫ ω : Metric.sphere (0 : R2) 1, ‖lsFarField2D k η u (ω : R2)‖ ^ 2
        ∂((volume : Measure R2).toSphere)) ≤
      k * (B * (‖u - lsOp2D hk hX hXsub η u‖ * ‖u‖)) := by
  have hid := lsFarField2D_energy_identity hk hX hXsub η u hB
  set g := u - lsOp2D hk hX hXsub η u
  have hJ : 0 ≤ ∫ y in X, ((η : R2 → ℂ) y).im * ‖(u : R2 → ℂ) y‖ ^ 2 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hpassive] with y hy
    exact mul_nonneg hy (sq_nonneg _)
  have hQ := (Complex.im_le_norm _).trans (norm_integral_conj_mul_eta_mul_le η g u hB0 hB)
  set I := ∫ ω : Metric.sphere (0 : R2) 1, ‖lsFarField2D k η u (ω : R2)‖ ^ 2
    ∂((volume : Measure R2).toSphere)
  have h1 : k * I ≤ k * (k * (B * (‖g‖ * ‖u‖))) := by
    rw [hid]
    have : k ^ 2 = k * k := by ring
    rw [this, mul_assoc]
    gcongr
    linarith
  exact le_of_mul_le_mul_left h1 hk

end Energy

/-! ## Section 3: the far field is Lipschitz in the direction -/

section Lipschitz

variable {X : Set R2} {R : ℝ}

/-- `|e^{-ika} - e^{-ikb}| ≤ |k| |a - b|`. -/
theorem norm_exp_sub_exp_le (k a b : ℝ) :
    ‖Complex.exp (((-(k * a)) : ℝ) * I) - Complex.exp (((-(k * b)) : ℝ) * I)‖ ≤
      |k| * |a - b| := by
  have hfac : Complex.exp (((-(k * a)) : ℝ) * I) - Complex.exp (((-(k * b)) : ℝ) * I) =
      Complex.exp (((-(k * b)) : ℝ) * I) * (Complex.exp (I * ((-(k * (a - b)) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul]

/-- **Lipschitz bound for the 2D far field in the direction:** for `X ⊆ closedBall 0 R` and all
`ω, ω'`, `|A(ω) - A(ω')| ≤ (8πk)^{-1/2} (|k| R |ω - ω'| ∫ |s|)`, `s = lsSource2D k η u`. -/
theorem norm_lsFarField2D_sub_le (hX : MeasurableSet X) (hXsub : X ⊆ Metric.closedBall (0 : R2) R)
    (k : ℝ) (η u : Lp ℂ 2 (volX X)) (ω ω' : R2) :
    ‖lsFarField2D k η u ω - lsFarField2D k η u ω'‖ ≤
      1 / Real.sqrt (8 * Real.pi * k) *
        (|k| * R * ‖ω - ω'‖ * ∫ y, ‖lsSource2D (X := X) k η u y‖) := by
  set s := lsSource2D (X := X) k η u
  have hs1 : Integrable s := integrable_lsSource2D hX k η u
  set E : R2 → R2 → ℂ := fun w y => Complex.exp (((-(k * ⟪w, y⟫)) : ℝ) * I)
  have hEnorm : ∀ w y, ‖E w y‖ = 1 := fun w y => Complex.norm_exp_ofReal_mul_I _
  have hEcont : ∀ w, Continuous (E w) := fun w => by simp only [E]; fun_prop
  have hint : ∀ w, Integrable (fun y => E w y * s y) := fun w => by
    refine (hs1.norm.const_mul 1).mono' ((hEcont w).aestronglyMeasurable.mul
      hs1.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, hEnorm]
  have hdiff : lsFarField2D k η u ω - lsFarField2D k η u ω' =
      farFieldCoeff2D k * ∫ y, (E ω y - E ω' y) * s y := by
    unfold lsFarField2D farField2D
    rw [← mul_sub, ← integral_sub (hint ω) (hint ω')]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [E]; ring
  rw [hdiff, norm_mul, norm_farFieldCoeff2D]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ ?_ ?_)
  · refine ((hint ω).sub (hint ω')).norm.congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, sub_mul]
  · exact hs1.norm.const_mul _
  · refine Eventually.of_forall fun y => ?_
    dsimp only
    rw [norm_mul]
    by_cases hy : ‖y‖ ≤ R
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (norm_exp_sub_exp_le k _ _).trans ?_
      rw [← inner_sub_left]
      have hin : |⟪ω - ω', y⟫| ≤ R * ‖ω - ω'‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
      calc |k| * |⟪ω - ω', y⟫| ≤ |k| * (R * ‖ω - ω'‖) :=
            mul_le_mul_of_nonneg_left hin (abs_nonneg k)
        _ = |k| * R * ‖ω - ω'‖ := by ring
    · have hs0 : s y = 0 := lsSource2D_eq_zero hXsub k η u (not_le.1 hy)
      rw [hs0, norm_zero, mul_zero, mul_zero]

end Lipschitz

/-! ## Section 4: arcs on the unit circle and sup bounds from `L²` bounds -/

section Arcs

/-- A point `x` with `|x - ω₀/2| < r/4`, `|ω₀| = 1`, `0 < r ≤ 1`, has `0 < |x| < 1` and
`|x/|x| - ω₀| < r`. -/
theorem mem_cone_of_mem_ball {ω₀ x : R2} (hω₀ : ‖ω₀‖ = 1) {r : ℝ} (hr1 : r ≤ 1)
    (hx : ‖x - (1 / 2 : ℝ) • ω₀‖ < r / 4) :
    0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖‖x‖⁻¹ • x - ω₀‖ < r := by
  have hn : |‖x‖ - 1 / 2| < r / 4 := by
    have h1 := abs_norm_sub_norm_le x ((1 / 2 : ℝ) • ω₀)
    rw [norm_smul, hω₀, Real.norm_of_nonneg (by norm_num), mul_one] at h1
    exact h1.trans_lt hx
  rw [abs_lt] at hn
  have hpos : 0 < ‖x‖ := by linarith
  refine ⟨hpos, by linarith, ?_⟩
  have hsplit : ‖x‖⁻¹ • x - ω₀ = (‖x‖⁻¹ - 2) • x + (2 : ℝ) • (x - (1 / 2 : ℝ) • ω₀) := by
    rw [sub_smul, smul_sub, smul_smul]; norm_num
  rw [hsplit]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : |‖x‖⁻¹ - 2| * ‖x‖ = |1 - 2 * ‖x‖| := by
    rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos]
    congr 1; field_simp
  rw [h1]
  have h2 : |1 - 2 * ‖x‖| < r / 2 := by rw [abs_lt]; constructor <;> linarith
  linarith

/-- The arc `{ω ∈ S¹ : |ω - ω₀| < r}`. -/
def arc (ω₀ : R2) (r : ℝ) : Set (Metric.sphere (0 : R2) 1) := {ω | ‖(ω : R2) - ω₀‖ < r}

theorem measurableSet_arc (ω₀ : R2) (r : ℝ) : MeasurableSet (arc ω₀ r) :=
  (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet

/-- **Arcs have measure at least `π r²/8`** (for `0 < r ≤ 1`): the cone over the arc contains
the disc of radius `r/4` around `ω₀/2`. -/
theorem toSphere_arc_ge {ω₀ : R2} (hω₀ : ‖ω₀‖ = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (Real.pi * r ^ 2 / 8) ≤ (volume : Measure R2).toSphere (arc ω₀ r) := by
  rw [Measure.toSphere_apply' _ (measurableSet_arc ω₀ r)]
  have hsub : Metric.ball ((1 / 2 : ℝ) • ω₀) (r / 4) ⊆
      Ioo (0 : ℝ) 1 • ((↑) '' arc ω₀ r : Set R2) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    obtain ⟨h0, h1, harc⟩ := mem_cone_of_mem_ball hω₀ hr1 hx
    refine ⟨‖x‖, ⟨h0, h1⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, ?_⟩, harc, rfl⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · change ‖x‖ • ‖x‖⁻¹ • x = x
      rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  have hvol : volume (Metric.ball ((1 / 2 : ℝ) • ω₀) (r / 4)) =
      ENNReal.ofReal (Real.pi * (r / 4) ^ 2) := by
    rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hdim : ((Module.finrank ℝ R2 : ℕ) : ℝ≥0∞) = 2 := by simp
  rw [hdim]
  calc ENNReal.ofReal (Real.pi * r ^ 2 / 8)
      = 2 * ENNReal.ofReal (Real.pi * (r / 4) ^ 2) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    _ = 2 * volume (Metric.ball ((1 / 2 : ℝ) • ω₀) (r / 4)) := by rw [hvol]
    _ ≤ 2 * volume (Ioo (0 : ℝ) 1 • ((↑) '' arc ω₀ r : Set R2)) := by
        gcongr

/-- **Sup bound from an `L²` bound and a Lipschitz bound on `S¹`:** if `F` is continuous,
`|F ω - F ω'| ≤ Lip |ω - ω'|` (`Lip > 0`) and `∫_{S¹} |F|² ≤ I`, then for every unit `ω₀`,
`|F ω₀|² ≤ 32 I / π` or `|F ω₀|⁴ ≤ 128 Lip² I / π`. -/
theorem sq_le_or_pow_four_le_of_lipschitz {F : R2 → ℂ} (hF : Continuous F) {Lip I : ℝ}
    (hLip : 0 < Lip) (hFL : ∀ ω ω' : R2, ‖F ω - F ω'‖ ≤ Lip * ‖ω - ω'‖)
    (hI : (∫ ω : Metric.sphere (0 : R2) 1, ‖F (ω : R2)‖ ^ 2
        ∂((volume : Measure R2).toSphere)) ≤ I)
    {ω₀ : R2} (hω₀ : ‖ω₀‖ = 1) :
    ‖F ω₀‖ ^ 2 ≤ 32 * I / Real.pi ∨ ‖F ω₀‖ ^ 4 ≤ 128 * Lip ^ 2 * I / Real.pi := by
  set m := ‖F ω₀‖ with hm
  rcases (norm_nonneg (F ω₀)).eq_or_lt with h0 | hmpos
  · left
    have hI0 : 0 ≤ I := (integral_nonneg fun _ => sq_nonneg _).trans hI
    rw [hm, ← h0, zero_pow two_ne_zero]
    exact div_nonneg (by linarith) Real.pi_pos.le
  set r := min 1 (m / (2 * Lip)) with hr
  have hrpos : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrm : Lip * r ≤ m / 2 := by
    have := min_le_right 1 (m / (2 * Lip))
    calc Lip * r ≤ Lip * (m / (2 * Lip)) := mul_le_mul_of_nonneg_left this hLip.le
      _ = m / 2 := by field_simp
  have harc : ∀ ω ∈ arc ω₀ r, (m / 2) ^ 2 ≤ ‖F (ω : R2)‖ ^ 2 := fun ω hω => by
    have h1 := hFL ω₀ ω
    have h2 : ‖F ω₀‖ - ‖F (ω : R2)‖ ≤ ‖F ω₀ - F ω‖ := norm_sub_norm_le _ _
    have h3 : ‖ω₀ - (ω : R2)‖ < r := by rw [norm_sub_rev]; exact hω
    have h4 : Lip * ‖ω₀ - (ω : R2)‖ ≤ Lip * r := mul_le_mul_of_nonneg_left h3.le hLip.le
    have h5 : m / 2 ≤ ‖F (ω : R2)‖ := by linarith
    exact pow_le_pow_left₀ (by positivity) h5 2
  set σ : Measure (Metric.sphere (0 : R2) 1) := (volume : Measure R2).toSphere
  have hcont : Continuous (fun ω : Metric.sphere (0 : R2) 1 => ‖F (ω : R2)‖ ^ 2) :=
    (hF.comp continuous_subtype_val).norm.pow 2
  have hint : Integrable (fun ω : Metric.sphere (0 : R2) 1 => ‖F (ω : R2)‖ ^ 2) σ := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := Metric.sphere (0 : R2) 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    exact (integrable_const C).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun ω => hC ω (mem_univ _))
  have hlow : (m / 2) ^ 2 * (Real.pi * r ^ 2 / 8) ≤
      ∫ ω : Metric.sphere (0 : R2) 1, ‖F (ω : R2)‖ ^ 2 ∂σ := by
    have hset : (m / 2) ^ 2 * σ.real (arc ω₀ r) ≤ ∫ ω in arc ω₀ r, ‖F (ω : R2)‖ ^ 2 ∂σ := by
      have := setIntegral_ge_of_const_le (measurableSet_arc ω₀ r)
        (measure_ne_top σ _) harc hint.integrableOn
      rw [smul_eq_mul] at this
      linarith
    have hmeas : Real.pi * r ^ 2 / 8 ≤ σ.real (arc ω₀ r) := by
      have h := toSphere_arc_ge hω₀ hrpos hr1
      rw [measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top σ _)).mp h
    calc (m / 2) ^ 2 * (Real.pi * r ^ 2 / 8) ≤ (m / 2) ^ 2 * σ.real (arc ω₀ r) :=
          mul_le_mul_of_nonneg_left hmeas (by positivity)
      _ ≤ _ := hset
      _ ≤ _ := setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)
  have hmain : Real.pi * m ^ 2 * r ^ 2 ≤ 32 * I := by nlinarith [hlow, hI]
  rcases le_total 1 (m / (2 * Lip)) with hcase | hcase
  · left
    have hr' : r = 1 := min_eq_left hcase
    rw [hr', one_pow, mul_one] at hmain
    rw [le_div_iff₀ Real.pi_pos]; linarith
  · right
    have hr' : r = m / (2 * Lip) := min_eq_right hcase
    rw [hr'] at hmain
    have hL2 : 0 < Lip ^ 2 := by positivity
    rw [le_div_iff₀ Real.pi_pos]
    have : Real.pi * m ^ 2 * (m / (2 * Lip)) ^ 2 * (4 * Lip ^ 2) = Real.pi * m ^ 4 := by
      field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_right hmain (by positivity : (0 : ℝ) ≤ 4 * Lip ^ 2)]

end Arcs

/-! ## Section 5: the headline — pointwise far-field bound from the residual -/

section Headline

/-- The Lipschitz constant of the 2D far field used below: `(8πk)^{-1/2} k R ∫ |s|`. -/
def farFieldLip2D (k R : ℝ) (S : ℝ) : ℝ := 1 / Real.sqrt (8 * Real.pi * k) * (k * R * S)

/-- The real-variable core of the headline. -/
theorem pointwise_bound_aux {A : R2 → ℂ} {k R S G : ℝ} (hk : 0 < k) (hR : 0 < R) (hS0 : 0 ≤ S)
    (hcont : Continuous A)
    (hLip0 : ∀ ω ω' : R2, ‖A ω - A ω'‖ ≤
      1 / Real.sqrt (8 * Real.pi * k) * (|k| * R * ‖ω - ω'‖ * S))
    (hI : (∫ ω : Metric.sphere (0 : R2) 1, ‖A (ω : R2)‖ ^ 2
        ∂((volume : Measure R2).toSphere)) ≤ G)
    (hzero : S = 0 → ∀ ω, A ω = 0) {ω : R2} (hω : ‖ω‖ = 1) :
    ‖A ω‖ ^ 2 ≤ 32 * G / Real.pi ∨
      ‖A ω‖ ^ 4 ≤ 128 * farFieldLip2D k R S ^ 2 * G / Real.pi := by
  have hLipF : ∀ ω ω' : R2, ‖A ω - A ω'‖ ≤ farFieldLip2D k R S * ‖ω - ω'‖ := fun ω ω' => by
    refine (hLip0 ω ω').trans_eq ?_
    unfold farFieldLip2D; rw [abs_of_pos hk]; ring
  rcases hS0.eq_or_lt with hS00 | hSpos
  · left
    have hG0 : 0 ≤ G := (integral_nonneg fun _ => sq_nonneg _).trans hI
    rw [hzero hS00.symm ω, norm_zero, zero_pow two_ne_zero]
    exact div_nonneg (by positivity) Real.pi_pos.le
  · have hLpos : 0 < farFieldLip2D k R S := by unfold farFieldLip2D; positivity
    exact sq_le_or_pow_four_le_of_lipschitz hcont hLpos hLipF hI hω

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ Metric.closedBall (0 : R2) R)

include hk hX hXsub in
/-- **Quantitative energy step in 2D (rung E1):** for `k > 0`, `X ⊆ closedBall 0 R` (`R > 0`),
passive `η` with `|η| ≤ B` and EVERY `u ∈ L²(X)`, with `g = u - V_k(η) u`,
`I = k B ‖g‖₂ ‖u‖₂` and `S = ∫ |k² η u|`: for every unit `ω`, `|A(ω)|² ≤ 32 I/π` or
`|A(ω)|⁴ ≤ 128 Lip² I/π`, `Lip = farFieldLip2D k R S` (when `S = 0` the far field vanishes). -/
theorem norm_lsFarField2D_le_of_passive (hR : 0 < R) (η u : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B)
    (hpassive : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) {ω : R2} (hω : ‖ω‖ = 1) :
    ‖lsFarField2D k η u ω‖ ^ 2 ≤
        32 * (k * (B * (‖u - lsOp2D hk hX hXsub η u‖ * ‖u‖))) / Real.pi ∨
      ‖lsFarField2D k η u ω‖ ^ 4 ≤
        128 * farFieldLip2D k R (∫ y, ‖lsSource2D (X := X) k η u y‖) ^ 2 *
          (k * (B * (‖u - lsOp2D hk hX hXsub η u‖ * ‖u‖))) / Real.pi := by
  have hs1 := integrable_lsSource2D hX k η u
  refine pointwise_bound_aux hk hR (integral_nonneg fun _ => norm_nonneg _)
    (continuous_lsFarField2D hX k η u)
    (fun ω ω' => norm_lsFarField2D_sub_le hX hXsub k η u ω ω')
    (integral_lsFarField2D_sq_le_of_passive hk hX hXsub η u hB0 hB hpassive)
    (fun hS0 θ => ?_) hω
  have hz : lsSource2D (X := X) k η u =ᵐ[volume] 0 := by
    have h := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hs1.norm).mp hS0
    filter_upwards [h] with y hy
    exact norm_eq_zero.mp hy
  unfold lsFarField2D farField2D
  rw [integral_congr_ae (g := fun _ => (0 : ℂ)) ?_, integral_zero, mul_zero]
  filter_upwards [hz] with y hy
  rw [hy, Pi.zero_apply, mul_zero]

include hk in
/-- **The Fourier data of the source is the far field up to `√(8πk)`:**
`‖∫ e^{-ik⟨ω, y⟩} s(y) dy‖ = √(8πk) |A(ω)|` (the form used by
`HelmholtzSpectralFactorFarField2D`). -/
theorem norm_fourierData_eq (η u : Lp ℂ 2 (volX X)) (ω : R2) :
    ‖∫ y : R2, lsSource2D (X := X) k η u y *
        Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ =
      Real.sqrt (8 * Real.pi * k) * ‖lsFarField2D k η u ω‖ := by
  unfold lsFarField2D farField2D
  rw [norm_mul, norm_farFieldCoeff2D]
  have : 0 < Real.sqrt (8 * Real.pi * k) := Real.sqrt_pos.2 (by positivity)
  field_simp
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [real_inner_comm ω y]
  push_cast
  ring_nf

end Headline

end MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy2D
