/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D

/-!
# Noisy plane-wave far-field data in 2D: the noisy uniqueness chain (rung AB4-R1)

`PlaneWaveFarFieldUniqueness2D` proves that equal plane-wave far fields on `S¹ × S¹` at one
`k > 0` determine a passive bounded contrast. Its proof has three steps: the two-contrast identity
(`RungeDensity2D.twoContrast_identity2D`) turns equal far fields into the orthogonality
`∫_X (η₁ - η₂) u₁(·, θ) u₂(·, d) = 0`; dual Runge density (`RungeDensity2D.dualRunge2D`, used
twice) moves it from plane-wave total fields to all solutions of `(Δ + k²(1 + ηⱼ)) v = 0`; and
Bukhgeim's complex geometric optics solutions finish.

This file is the **noisy version of the first two steps**, the first rung of a 2D log-type
stability estimate (the 2D counterpart of `NoisyPlaneWaveStability3D`). Every zero is replaced by
an error:

1. **Noisy orthogonality (`norm_integral_sub_mul_totalField_le`):** if
   `‖A₁(θ', θ) - A₂(θ', θ)‖ ≤ δ` for all unit `θ, θ'`, then
   `‖∫_X (η₁ - η₂) u₁(·, θ) u₂(·, d)‖ ≤ √(8πk) δ / k²` for all unit `θ, d`
   (`|c_k| = 1/√(8πk)` is the 2D far-field constant).
2. **Noisy dual far field (`norm_farField2D_dualSource_le`):** if `g ∈ L²(X)` satisfies
   `‖∫_X g u(·, d)‖ ≤ ε` for all plane-wave total fields, the transposed Lippmann–Schwinger
   source `s` of `RungeDensity2D.dualRunge2D` has far field `‖A[s](θ)‖ ≤ ε / √(8πk)` on `S¹`,
   and `‖s‖_{L²} ≤ (1 + B ‖(1 - V_k η)⁻¹‖ ‖V_k 1‖) ‖g‖` (`dualSource_norm_le`). These are the
   inputs of the quantitative 2D Rellich step (far field small ⇒ near field small), the next rung.
3. **Noisy transfer to arbitrary test solutions
   (`norm_integral_sub_mul_mul_le_of_noisy_farField`):** given quantitative dual Runge moduli
   `Φⱼ` (`NoisyDualRunge2D`) for families `wⱼ` of test solutions (in the application: Bukhgeim's
   CGO solutions `e^{τ(z - z₀)²}(1 + r_τ)`),
   `‖∫_X (η₁ - η₂) w₁ᵢ w₂ⱼ‖ ≤ Φ₂(j, Φ₁(i, √(8πk)δ/k², B Λ₂), B ‖w₁ᵢ‖_{L²(X)})`.
4. **Passive bounded contrasts (`norm_integral_sub_mul_mul_le_of_noisy_farField_isBddc`):** the
   same for bounded measurable passive contrasts on `D_ρ` (`IsBddc`), with the explicit total-field
   bound `Λ₂ = ‖(1 - V_k η₂)⁻¹‖ |D_ρ|^{1/2}` and no non-resonance hypothesis.

## What is a parameter, and what is still open

`Φⱼ` are **moduli of quantitative dual Runge density** (`NoisyDualRunge2D`). One always exists:
Cauchy–Schwarz gives `Φ(i, ε, G) = G ‖wᵢ‖₂`, which ignores `ε`
(`noisyDualRunge2D_cauchySchwarz`). The estimate is a **stability estimate exactly when
`Φⱼ(i, ε, G) → 0` as `ε → 0`**. That is NOT proved here. Its route (rungs AB4-R2, AB4-R3) is the
2D analogue of the landed 3D line: quantitative far-to-near continuation for 2D volume potentials
(three lines in the angle plus the angular-spectrum form of the damped Green function of
`DampedGreen2D`), then the cut-off argument of `NoisyDualRunge3D` with the near-field bound of step
2. A quantitative Bukhgeim step (rate in `τ` for the stationary phase and the CGO remainder,
`BukhgeimRemainderDecay2D` has `|σ|^{-6/11}` for `C¹_c`) then turns the bound on the CGO pairing
into a log-type bound on `η₁ - η₂` (AB4-R4), and a priori smoothness into `L²` (AB4-R5).

At `δ = 0` (equal data) the noisy orthogonality is the exact one, and the chain specializes to the
uniqueness proof of `PlaneWaveFarFieldUniqueness2D`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace ENNReal NNReal
open MeasureTheory Filter Topology Set
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.RungeDensity2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D

namespace MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D

/-! ### Section 1: Cauchy–Schwarz and the plane-wave total-field bound -/

section Norms

/-- Cauchy–Schwarz for an integral of a product of two `L²` functions on `ℝ²`. -/
theorem norm_integral_mul_le_eLpNorm {μ : Measure R2} {a b : R2 → ℂ} (ha : MemLp a 2 μ)
    (hb : MemLp b 2 μ) :
    ‖∫ x, a x * b x ∂μ‖ ≤ (eLpNorm a 2 μ).toReal * (eLpNorm b 2 μ).toReal := by
  have h1 : ‖∫ x, a x * b x ∂μ‖ₑ ≤ eLpNorm a 2 μ * eLpNorm b 2 μ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    simp_rw [eNorm_mul]
    refine (lintegral_eNorm_mul_le_sqrt a b ha.aestronglyMeasurable
      hb.aestronglyMeasurable).trans (le_of_eq ?_)
    rw [← eLpNorm_two_rpow_eq ha.aestronglyMeasurable, ← eLpNorm_two_rpow_eq
      hb.aestronglyMeasurable, BukhgeimUniqueness2D.rpow_two_half,
      BukhgeimUniqueness2D.rpow_two_half]
  rw [← ENNReal.toReal_mul]
  have hne : eLpNorm a 2 μ * eLpNorm b 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ha.eLpNorm_ne_top hb.eLpNorm_ne_top
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal hne).1 h1

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ Metric.closedBall (0 : R2) R)

/-- The `L²(X)` norm of an incident plane wave is at most `|X|^{1/2}`. -/
theorem norm_incidentPlaneWave2D_le (d : R2) :
    ‖incidentPlaneWave2D hXsub k d‖ ≤ (measureUnivNNReal (volX X) : ℝ) ^ (2⁻¹ : ℝ) := by
  have := isFiniteMeasure_volX hXsub
  have h := Lp.norm_le_of_ae_bound (μ := volX X) (f := incidentPlaneWave2D hXsub k d)
    zero_le_one (by
      filter_upwards [incidentPlaneWave2D_ae_eq hXsub k d] with y hy
      rw [hy, norm_planeWave2D])
  simpa using h

/-- **Plane-wave total fields are bounded by the resolvent norm:**
`‖(1 - V_k η)⁻¹ e^{ik⟨d,·⟩}‖_{L²(X)} ≤ ‖(1 - V_k η)⁻¹‖ |X|^{1/2}`. -/
theorem norm_totalField2D_planeWave_le (η : Lp ℂ 2 (volX X)) (d : R2) :
    ‖totalField2D hk hX hXsub η (incidentPlaneWave2D hXsub k d)‖ ≤
      ‖Ring.inverse (1 - lsOp2D hk hX hXsub η)‖ *
        (measureUnivNNReal (volX X) : ℝ) ^ (2⁻¹ : ℝ) :=
  (norm_totalField2D_le hk hX hXsub η _).trans
    (mul_le_mul_of_nonneg_left (norm_incidentPlaneWave2D_le hXsub d) (norm_nonneg _))

end Norms

/-! ### Section 2: noisy orthogonality from noisy far-field data -/

section NoisyOrthogonality

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ Metric.closedBall (0 : R2) R)

include hk hX hXsub in
/-- **Noisy orthogonality (2D).** If the plane-wave far fields of two bounded non-resonant
contrasts differ by at most `δ` on `S¹ × S¹`, then
`‖∫_X (η₁ - η₂) u₁(·, θ) u₂(·, d)‖ ≤ √(8πk) δ / k²` for all unit `θ, d`
(two-contrast identity; `|c_k| = 1/√(8πk)`). -/
theorem norm_integral_sub_mul_totalField_le {η₁ η₂ : Lp ℂ 2 (volX X)} {B₁ B₂ : ℝ}
    (hB₁ : ∀ᵐ y ∂volX X, ‖(η₁ : R2 → ℂ) y‖ ≤ B₁) (hB₂ : ∀ᵐ y ∂volX X, ‖(η₂ : R2 → ℂ) y‖ ≤ B₂)
    (hU₁ : IsUnit (1 - lsOp2D hk hX hXsub η₁)) (hU₂ : IsUnit (1 - lsOp2D hk hX hXsub η₂))
    {δ : ℝ}
    (hdata : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      ‖lsFarField2D k η₁ (totalField2D hk hX hXsub η₁ (incidentPlaneWave2D hXsub k θ)) θ' -
        lsFarField2D k η₂ (totalField2D hk hX hXsub η₂ (incidentPlaneWave2D hXsub k θ)) θ'‖ ≤ δ)
    {θ d : R2} (hθ : ‖θ‖ = 1) (hd : ‖d‖ = 1) :
    ‖∫ x in X, ((η₁ : R2 → ℂ) x - η₂ x) *
        totalField2D hk hX hXsub η₁ (incidentPlaneWave2D hXsub k θ) x *
        totalField2D hk hX hXsub η₂ (incidentPlaneWave2D hXsub k d) x‖ ≤
      Real.sqrt (8 * Real.pi * k) * δ / k ^ 2 := by
  have h := twoContrast_identity2D hk hX hXsub hB₁ hB₂ hU₁ hU₂ θ (-d)
  rw [neg_neg] at h
  have hdiff := hdata θ (-d) hθ (by rw [norm_neg, hd])
  rw [h, norm_mul, norm_mul, norm_farFieldCoeff2D, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hdiff
  have hs : 0 < Real.sqrt (8 * Real.pi * k) := Real.sqrt_pos.2 (by positivity)
  rw [le_div_iff₀ (by positivity)]
  set N := ‖∫ x in X, ((η₁ : R2 → ℂ) x - η₂ x) *
      totalField2D hk hX hXsub η₁ (incidentPlaneWave2D hXsub k θ) x *
      totalField2D hk hX hXsub η₂ (incidentPlaneWave2D hXsub k d) x‖
  calc N * k ^ 2 = Real.sqrt (8 * Real.pi * k) *
        (1 / Real.sqrt (8 * Real.pi * k) * (k ^ 2 * N)) := by
        field_simp
    _ ≤ Real.sqrt (8 * Real.pi * k) * δ := mul_le_mul_of_nonneg_left hdiff hs.le

end NoisyOrthogonality

/-! ### Section 3: the noisy dual source (input of the quantitative Rellich step) -/

section DualSource

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ Metric.closedBall (0 : R2) R)

include hk hX hXsub in
/-- **Noisy dual far field (2D).** If `g ∈ L²(X)` is `ε`-orthogonal to every plane-wave total
field of the bounded non-resonant contrast `η`, the transposed Lippmann–Schwinger source
`s = dualSource g` of `dualRunge2D` has far field `‖A[s](θ)‖ ≤ ε / √(8πk)` on `S¹`. At `ε = 0`
this is the vanishing far field that Rellich's lemma turns into `w = 0` outside the ball. -/
theorem norm_farField2D_dualSource_le {η : Lp ℂ 2 (volX X)} {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (hU : IsUnit (1 - lsOp2D hk hX hXsub η))
    (g : Lp ℂ 2 (volX X)) {ε : ℝ}
    (horth : ∀ d : R2, ‖d‖ = 1 →
      ‖∫ x in X, g x * totalField2D hk hX hXsub η (incidentPlaneWave2D hXsub k d) x‖ ≤ ε)
    {θ : R2} (hθ : ‖θ‖ = 1) :
    ‖farField2D k (dualSource hk hX hXsub η g) θ‖ ≤ ε / Real.sqrt (8 * Real.pi * k) := by
  rw [farField2D_dualSource hk hX hXsub hB hU, norm_mul, norm_farFieldCoeff2D,
    one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (horth (-θ) (by rw [norm_neg, hθ])) (Real.sqrt_nonneg _)

include hX in
/-- **Size of the dual source:**
`‖s‖_{L²(ℝ²)} ≤ (1 + B ‖(1 - V_k η)⁻¹‖ ‖V_k 1‖) ‖g‖_{L²(X)}` for `‖η‖ ≤ B` a.e. on `X`. -/
theorem dualSource_norm_le {η : Lp ℂ 2 (volX X)} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (g : Lp ℂ 2 (volX X)) :
    (eLpNorm (dualSource hk hX hXsub η g) 2 volume).toReal ≤
      (1 + B * ‖Ring.inverse (1 - lsOp2D hk hX hXsub η)‖ *
        ‖lsOp2D hk hX hXsub (oneLp hXsub)‖) * ‖g‖ := by
  obtain ⟨f, hf⟩ : ∃ f : Lp ℂ 2 (volX X),
      f = totalField2D hk hX hXsub η (lsOp2D hk hX hXsub (oneLp hXsub) g) := ⟨_, rfl⟩
  have hsrc : dualSource hk hX hXsub η g = X.indicator fun y => g y + η y * f y := by
    rw [dualSource, hf]
  have hηf : eLpNorm (fun y => (η : R2 → ℂ) y * f y) 2 (volX X) ≤
      ENNReal.ofReal B * eLpNorm (f : R2 → ℂ) 2 (volX X) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((Lp.aestronglyMeasurable η).mul (Lp.aestronglyMeasurable f)) ?_ 2
    filter_upwards [hB] with y hy
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hadd : eLpNorm (fun y => (g : R2 → ℂ) y + η y * f y) 2 (volX X) ≤
      eLpNorm (g : R2 → ℂ) 2 (volX X) + ENNReal.ofReal B * eLpNorm (f : R2 → ℂ) 2 (volX X) :=
    (eLpNorm_add_le (f := (g : R2 → ℂ)) (g := fun y => (η : R2 → ℂ) y * f y)
      one_le_two).trans
      (add_le_add le_rfl hηf)
  have hfin : eLpNorm (g : R2 → ℂ) 2 (volX X) +
      ENNReal.ofReal B * eLpNorm (f : R2 → ℂ) 2 (volX X) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨Lp.eLpNorm_ne_top g,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)⟩
  have hreal : (eLpNorm (dualSource hk hX hXsub η g) 2 volume).toReal ≤ ‖g‖ + B * ‖f‖ := by
    rw [hsrc, eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet]
    refine (ENNReal.toReal_mono hfin hadd).trans (le_of_eq ?_)
    rw [ENNReal.toReal_add (Lp.eLpNorm_ne_top g)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0, Lp.norm_def, Lp.norm_def]
  have hfle : ‖f‖ ≤ ‖Ring.inverse (1 - lsOp2D hk hX hXsub η)‖ *
      ‖lsOp2D hk hX hXsub (oneLp hXsub)‖ * ‖g‖ := by
    rw [hf, mul_assoc]
    exact (norm_totalField2D_le hk hX hXsub η _).trans (mul_le_mul_of_nonneg_left
      ((lsOp2D hk hX hXsub (oneLp hXsub)).le_opNorm g) (norm_nonneg _))
  calc (eLpNorm (dualSource hk hX hXsub η g) 2 volume).toReal ≤ ‖g‖ + B * ‖f‖ := hreal
    _ ≤ ‖g‖ + B * (‖Ring.inverse (1 - lsOp2D hk hX hXsub η)‖ *
        ‖lsOp2D hk hX hXsub (oneLp hXsub)‖ * ‖g‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hfle hB0)
    _ = (1 + B * ‖Ring.inverse (1 - lsOp2D hk hX hXsub η)‖ *
        ‖lsOp2D hk hX hXsub (oneLp hXsub)‖) * ‖g‖ := by ring

end DualSource

/-! ### Section 4: the quantitative dual Runge modulus and the noisy transfer -/

section Transfer

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ Metric.closedBall (0 : R2) R)

/-- **Quantitative dual Runge density with modulus `Φ`** for a family `w : ι → ℝ² → ℂ` of test
functions (in the application, solutions of `(Δ + k²(1 + η)) w = 0` near `X`, e.g. Bukhgeim CGO
solutions indexed by centre and parameter): for every `i`, every `g ∈ L²(X)` with `‖g‖ ≤ G` and
`‖∫_X g u(·, d)‖ ≤ ε` for all plane-wave total fields `u(·, d)` of `η`,
`‖∫_X g wᵢ‖ ≤ Φ(i, ε, G)`.

A modulus always exists (`noisyDualRunge2D_cauchySchwarz` ignores `ε`). It carries stability
information exactly when `Φ(i, ε, G) → 0` as `ε → 0`. -/
def NoisyDualRunge2D (η : Lp ℂ 2 (volX X)) {ι : Type*} (w : ι → R2 → ℂ)
    (Φ : ι → ℝ → ℝ → ℝ) : Prop :=
  ∀ (i : ι) (g : Lp ℂ 2 (volX X)) (ε G : ℝ), ‖g‖ ≤ G →
    (∀ d : R2, ‖d‖ = 1 →
      ‖∫ x in X, g x * totalField2D hk hX hXsub η (incidentPlaneWave2D hXsub k d) x‖ ≤ ε) →
    ‖∫ x in X, g x * w i x‖ ≤ Φ i ε G

/-- **The Cauchy–Schwarz modulus:** `Φ(i, ε, G) = G ‖wᵢ‖_{L²(X)}` is a (non-informative)
quantitative dual Runge modulus for every family of `L²(X)` test functions. -/
theorem noisyDualRunge2D_cauchySchwarz (η : Lp ℂ 2 (volX X)) {ι : Type*} {w : ι → R2 → ℂ}
    (hw : ∀ i, MemLp (w i) 2 (volX X)) :
    NoisyDualRunge2D hk hX hXsub η w fun i _ G => G * (eLpNorm (w i) 2 (volX X)).toReal :=
  fun i g _ G hG _ => (norm_integral_mul_le_eLpNorm (Lp.memLp g) (hw i)).trans
    (mul_le_mul_of_nonneg_right (by rw [← Lp.norm_def]; exact hG) ENNReal.toReal_nonneg)

/-- One application of the modulus to a product `a F` (`‖a‖ ≤ C` a.e. on `X`, `F ∈ L²(X)`,
`C ‖F‖_{L²(X)} ≤ G`). -/
theorem norm_integral_mul_le_of_noisyDualRunge2D {η : Lp ℂ 2 (volX X)} {ι : Type*}
    {w : ι → R2 → ℂ} {Φ : ι → ℝ → ℝ → ℝ} (hΦ : NoisyDualRunge2D hk hX hXsub η w Φ) (i : ι)
    {F a : R2 → ℂ} (hF : MemLp F 2 (volX X)) (ha : AEStronglyMeasurable a (volX X)) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ᵐ y ∂volX X, ‖a y‖ ≤ C) {G : ℝ}
    (hG : C * (eLpNorm F 2 (volX X)).toReal ≤ G) {ε : ℝ}
    (horth : ∀ d : R2, ‖d‖ = 1 → ‖∫ x in X, a x * F x *
      totalField2D hk hX hXsub η (incidentPlaneWave2D hXsub k d) x‖ ≤ ε) :
    ‖∫ x in X, a x * F x * w i x‖ ≤ Φ i ε G := by
  have hmem : MemLp (fun x => a x * F x) 2 (volX X) :=
    hF.of_le_mul (ha.mul hF.aestronglyMeasurable) (by
      filter_upwards [hC] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have hg : (hmem.toLp _ : R2 → ℂ) =ᵐ[volX X] fun x => a x * F x := hmem.coeFn_toLp
  have hgle : ‖hmem.toLp _‖ ≤ G := by
    refine le_trans ?_ hG
    rw [Lp.norm_toLp]
    have hle : eLpNorm (fun x => a x * F x) 2 (volX X) ≤
        ENNReal.ofReal C * eLpNorm F 2 (volX X) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ha.mul hF.aestronglyMeasurable) ?_ 2
      filter_upwards [hC] with y hy
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    refine (ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.eLpNorm_ne_top) hle).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0]
  have h := hΦ i (hmem.toLp _) ε _ hgle fun d hd => by
    refine le_of_eq_of_le ?_ (horth d hd)
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hg] with y hy
    rw [hy]
  refine le_of_eq_of_le ?_ h
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hg] with y hy
  rw [hy]

include hk hX hXsub in
/-- **Noisy 2D plane-wave far-field data bound the test-solution pairing.** Let `η₁, η₂` be
bounded non-resonant contrasts on `X` with plane-wave far fields within `δ` on `S¹ × S¹`,
`‖η₁ - η₂‖ ≤ B` a.e. on `X`, and `Λ₂` a bound on the plane-wave total fields of `η₂`. Given
quantitative dual Runge moduli `Φ₁` (family `w₁` for `η₁`) and `Φ₂` (family `w₂` for `η₂`),
`‖∫_X (η₁ - η₂) w₁ᵢ w₂ⱼ‖ ≤ Φ₂(j, Φ₁(i, √(8πk) δ/k², B Λ₂), B ‖w₁ᵢ‖_{L²(X)})`.

In the application `w₁ᵢ`, `w₂ⱼ` are Bukhgeim CGO solutions and the left side is the Bukhgeim
pairing whose vanishing gives uniqueness. -/
theorem norm_integral_sub_mul_mul_le_of_noisy_farField {η₁ η₂ : Lp ℂ 2 (volX X)} {B₁ B₂ : ℝ}
    (hB₁ : ∀ᵐ y ∂volX X, ‖(η₁ : R2 → ℂ) y‖ ≤ B₁) (hB₂ : ∀ᵐ y ∂volX X, ‖(η₂ : R2 → ℂ) y‖ ≤ B₂)
    (hU₁ : IsUnit (1 - lsOp2D hk hX hXsub η₁)) (hU₂ : IsUnit (1 - lsOp2D hk hX hXsub η₂))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ᵐ y ∂volX X, ‖(η₁ : R2 → ℂ) y - η₂ y‖ ≤ B)
    {δ : ℝ}
    (hdata : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      ‖lsFarField2D k η₁ (totalField2D hk hX hXsub η₁ (incidentPlaneWave2D hXsub k θ)) θ' -
        lsFarField2D k η₂ (totalField2D hk hX hXsub η₂ (incidentPlaneWave2D hXsub k θ)) θ'‖ ≤ δ)
    {Λ₂ : ℝ}
    (hΛ₂ : ∀ d : R2, ‖d‖ = 1 → ‖totalField2D hk hX hXsub η₂ (incidentPlaneWave2D hXsub k d)‖ ≤ Λ₂)
    {ι₁ ι₂ : Type*} {w₁ : ι₁ → R2 → ℂ} {w₂ : ι₂ → R2 → ℂ} (hw₁ : ∀ i, MemLp (w₁ i) 2 (volX X))
    {Φ₁ : ι₁ → ℝ → ℝ → ℝ} {Φ₂ : ι₂ → ℝ → ℝ → ℝ}
    (hΦ₁ : NoisyDualRunge2D hk hX hXsub η₁ w₁ Φ₁) (hΦ₂ : NoisyDualRunge2D hk hX hXsub η₂ w₂ Φ₂)
    (i : ι₁) (j : ι₂) :
    ‖∫ x in X, ((η₁ : R2 → ℂ) x - η₂ x) * w₁ i x * w₂ j x‖ ≤
      Φ₂ j (Φ₁ i (Real.sqrt (8 * Real.pi * k) * δ / k ^ 2) (B * Λ₂))
        (B * (eLpNorm (w₁ i) 2 (volX X)).toReal) := by
  have hdm : AEStronglyMeasurable (fun x => (η₁ : R2 → ℂ) x - η₂ x) (volX X) :=
    (Lp.aestronglyMeasurable η₁).sub (Lp.aestronglyMeasurable η₂)
  -- Step A: for each `d`, move the noisy orthogonality from `u₁(·, θ)` to `w₁ i`
  have hA : ∀ d : R2, ‖d‖ = 1 →
      ‖∫ x in X, ((η₁ : R2 → ℂ) x - η₂ x) *
        totalField2D hk hX hXsub η₂ (incidentPlaneWave2D hXsub k d) x * w₁ i x‖ ≤
        Φ₁ i (Real.sqrt (8 * Real.pi * k) * δ / k ^ 2) (B * Λ₂) := fun d hd => by
    refine norm_integral_mul_le_of_noisyDualRunge2D hk hX hXsub hΦ₁ i (Lp.memLp _) hdm hB0 hB
      (mul_le_mul_of_nonneg_left (by rw [← Lp.norm_def]; exact hΛ₂ d hd) hB0) fun θ hθ => ?_
    refine le_of_eq_of_le ?_
      (norm_integral_sub_mul_totalField_le hk hX hXsub hB₁ hB₂ hU₁ hU₂ hdata hθ hd)
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  -- Step B: move the noisy orthogonality from `u₂(·, d)` to `w₂ j`
  refine norm_integral_mul_le_of_noisyDualRunge2D hk hX hXsub hΦ₂ j (hw₁ i) hdm hB0 hB le_rfl
    fun d hd => ?_
  refine le_of_eq_of_le ?_ (hA d hd)
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

end Transfer

/-! ### Section 5: passive bounded contrasts on a disc -/

section Passive

variable {k : ℝ} (hk : 0 < k) {ρ : ℝ}

include hk in
/-- **Noisy 2D plane-wave far-field data, passive bounded contrasts.** Let `k > 0`, `ρ > 0`, and
let `η₁, η₂` be bounded measurable passive contrasts vanishing outside `D_ρ` (`IsBddc`,
`Im ηⱼ ≥ 0`, `|ηⱼ| ≤ M`), with plane-wave far fields within `δ` on `S¹ × S¹`. Then for all
quantitative dual Runge moduli `Φⱼ` of test families `wⱼ`,
`‖∫_{D_ρ} (η₁ - η₂) w₁ᵢ w₂ⱼ‖ ≤ Φ₂(j, Φ₁(i, √(8πk) δ/k², 2M Λ₂), 2M ‖w₁ᵢ‖_{L²(D_ρ)})` with the
explicit `Λ₂ = ‖(1 - V_k η₂)⁻¹‖ |D_ρ|^{1/2}`. No non-resonance hypothesis: passivity discharges it
(`PassiveNonResonance2D`). -/
theorem norm_integral_sub_mul_mul_le_of_noisy_farField_isBddc (hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}
    (h₁ : IsBddc ρ η₁) (h₂ : IsBddc ρ η₂) (hp₁ : ∀ z, 0 ≤ (η₁ z).im) (hp₂ : ∀ z, 0 ≤ (η₂ z).im)
    {M : ℝ} (hM₁ : ∀ z, ‖η₁ z‖ ≤ M) (hM₂ : ∀ z, ‖η₂ z‖ ≤ M) {δ : ℝ}
    (hdata : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
          (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
        lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ)
          (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤
        δ)
    {ι₁ ι₂ : Type*} {w₁ : ι₁ → R2 → ℂ} {w₂ : ι₂ → R2 → ℂ}
    (hw₁ : ∀ i, MemLp (w₁ i) 2 (volX (ballX ρ))) {Φ₁ : ι₁ → ℝ → ℝ → ℝ} {Φ₂ : ι₂ → ℝ → ℝ → ℝ}
    (hΦ₁ : NoisyDualRunge2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η₁) w₁ Φ₁)
    (hΦ₂ : NoisyDualRunge2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η₂) w₂ Φ₂)
    (i : ι₁) (j : ι₂) :
    ‖∫ x in ballX ρ, (η₁ (toR2.symm x) - η₂ (toR2.symm x)) * w₁ i x * w₂ j x‖ ≤
      Φ₂ j (Φ₁ i (Real.sqrt (8 * Real.pi * k) * δ / k ^ 2)
          (2 * M * (‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
            (contrastLp ρ η₂))‖ * (measureUnivNNReal (volX (ballX ρ)) : ℝ) ^ (2⁻¹ : ℝ))))
        (2 * M * (eLpNorm (w₁ i) 2 (volX (ballX ρ))).toReal) := by
  have hX := measurableSet_ballX ρ
  have hXsub := ballX_subset ρ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM₁ 0)
  have hU₁ := PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive hk hX hXsub hρ.le _
    (contrastLp_bdd_of_isBddc h₁ hM₁) (contrastLp_passive_of_isBddc h₁ hp₁)
  have hU₂ := PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive hk hX hXsub hρ.le _
    (contrastLp_bdd_of_isBddc h₂ hM₂) (contrastLp_passive_of_isBddc h₂ hp₂)
  have hB : ∀ᵐ y ∂volX (ballX ρ),
      ‖(contrastLp ρ η₁ : R2 → ℂ) y - contrastLp ρ η₂ y‖ ≤ 2 * M := by
    filter_upwards [contrastLp_ae_eq_of_isBddc h₁, contrastLp_ae_eq_of_isBddc h₂] with y e1 e2
    rw [e1, e2]
    simp only [Function.comp_apply]
    exact (norm_sub_le _ _).trans (by linarith [hM₁ (toR2.symm y), hM₂ (toR2.symm y)])
  have h := norm_integral_sub_mul_mul_le_of_noisy_farField hk hX hXsub
    (contrastLp_bdd_of_isBddc h₁ hM₁) (contrastLp_bdd_of_isBddc h₂ hM₂) hU₁ hU₂
    (by positivity) hB hdata
    (fun d _ => norm_totalField2D_planeWave_le hk hX hXsub (contrastLp ρ η₂) d) hw₁ hΦ₁ hΦ₂ i j
  refine le_of_eq_of_le ?_ h
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [contrastLp_ae_eq_of_isBddc h₁, contrastLp_ae_eq_of_isBddc h₂] with y e1 e2
  rw [e1, e2]
  rfl

end Passive

end MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D
