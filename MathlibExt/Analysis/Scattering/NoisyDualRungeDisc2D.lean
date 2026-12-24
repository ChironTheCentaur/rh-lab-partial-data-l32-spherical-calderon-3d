/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D
public import MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D
public import MathlibExt.Analysis.Scattering.CutoffTestIdentity2D
public import MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D

/-!
# Noisy dual Runge density on a disc in 2D (rung AB4-R3)

Rung R1 (`NoisyPlaneWaveStability2D`) reduces 2D noisy plane-wave far-field data to the bound
`‖∫_X (η₁ - η₂) w₁ᵢ w₂ⱼ‖ ≤ Φ₂(j, Φ₁(i, √(8πk)δ/k², B Λ₂), B ‖w₁ᵢ‖)` for any **quantitative dual
Runge moduli** `Φⱼ` (`NoisyDualRunge2D`). One always exists (Cauchy–Schwarz), but it is a
stability estimate only when `Φ(i, ε, G) → 0` as `ε → 0`. This file proves such a modulus, with an
explicit formula, for every family of `L²` weak solutions of `(Δ + k²(1 + η)) v = 0` on the disc
`D_{ρ+1}` (Bukhgeim's CGO solutions are one, `BukhgeimUniqueness2D.isWeakSol_cgoExp`), for every
bounded non-resonant contrast `η` on `D_ρ` (passive ones need no hypothesis).

## Route (the noisy version of `PlaneWaveFarFieldUniqueness2D.integral_mul_weakSol_eq_zero`)

Let `g ∈ L²(X)`, `X = closedBall 0 ρ`, be `ε`-orthogonal to every plane-wave total field, and let
`w = Φ_k * s` be the potential of the transposed Lippmann–Schwinger source `s`
(`RungeDensity2D.dualSource`).

1. `w` solves `(Δ + k²(1 + 1_X η)) w = -1_X g` very weakly (`dualPotential_veryWeak`; this is the
   part of `RungeDensity2D.dualRunge2D` that does not use orthogonality).
2. The raw far field of `s` is `∫_X g u(·, -θ)`, so it is at most `ε` on `S¹`
   (`norm_rawFarField_dualSource_le`); rung R2 (`HelmholtzSpectralFactorFarField2D`) and its
   gradient form (`HelmholtzVolumeGradientBound2D`) then bound `w` and `∇w` on the shell
   `ρ + 1/4 ≤ |x| ≤ ρ + 1/2`.
3. With a smooth cutoff `χ` (`1` inside `ρ + 1/4`, `0` outside `ρ + 1/2`), the cutoff test
   identity (`CutoffTestIdentity2D`) shows that `χ w` solves the same equation with right side
   `-(1_X g - c)`, `c = 2∇χ·∇w + w Δχ` the commutator on the shell. The mollifier pairing of
   `PlaneWaveFarFieldUniqueness2D.integral_mul_eq_zero_of_veryWeak` then gives the **exact error
   identity** (`integral_mul_weakSol_eq_commutator`)

     `∫_X g v = ∫ c v`   for every `L²` weak solution `v` on `D_{ρ+1}`.

4. `|c| ≤ 4 M₁ |∇w| + M₂ |w|` on the shell, so (`norm_integral_mul_weakSol_le_of_noisy`)

     `|∫_X g v| ≤ (4 M₁ D(ε) + M₂ V(ε)) ∫_{D_{ρ+1}} |v|`,

   `V, D` the value and gradient bounds of rung R2 at spectral cut `K` and strip `τ`, with source
   mass `‖s‖₁ ≤ C_S ‖g‖` (`integral_norm_dualSource_le`).

## Main results

* `dualRungeModulus2D`, `tendsto_dualRungeModulus2D`: the explicit modulus (infimum over spectral
  cuts `K ≥ k/π` of the shell bound) and its limit `0` as `ε → 0`.
* **`noisyDualRunge2D_of_isBddc`**: `NoisyDualRunge2D` holds for every family of weak solutions on
  `D_{ρ+1}` with the modulus `Φ(i, ε, G) = dualRungeModulus2D(C_S |G|, ε) · ∫_{D_{ρ+1}} |vᵢ|`;
  **`tendsto_noisyDualRungeModulus2D`**: `Φ(i, ε, G) → 0` as `ε → 0`.
* **`norm_integral_sub_mul_mul_le_of_noisy_farField_weakSol`**: R1 + R3 for passive bounded
  contrasts: noisy far fields within `δ` bound the pairing `∫ (η₁ - η₂) v₁ v₂` of any two weak
  solutions by an explicit quantity, and **`tendsto_noisyPairingBound`**: it tends to `0` as
  `δ → 0`.

## Not in this file

Rates (the explicit `δ`-dependence after choosing `K(δ)`, and the CGO `L¹` growth in `τ`) and the
Bukhgeim step to `η₁ - η₂` itself (rungs AB4-R4, AB4-R5).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped RealInnerProductSpace ENNReal NNReal Laplacian
open MeasureTheory Filter Topology Set Metric
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D
open MathlibExt.Analysis.Scattering.RungeDensity2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyData2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability2D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D
open MathlibExt.Analysis.Scattering.CutoffTestIdentity2D
open MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D

namespace MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D

/-! ### Section 1: the dual potential without orthogonality -/

section DualPotential

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ Metric.closedBall (0 : R2) R)

include hX in
/-- The dual source is square integrable. -/
theorem memLp_dualSource {η : Lp ℂ 2 (volX X)} {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (g : Lp ℂ 2 (volX X)) :
    MemLp (dualSource hk hX hXsub η g) 2 := by
  rw [dualSource, memLp_indicator_iff_restrict hX.nullMeasurableSet]
  exact (Lp.memLp g).add (memLp_mul_of_bdd hB (Lp.memLp _))

include hX hXsub in
/-- The dual source is integrable. -/
theorem integrable_dualSource {η : Lp ℂ 2 (volX X)} {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (g : Lp ℂ 2 (volX X)) :
    Integrable (dualSource hk hX hXsub η g) := by
  have := isFiniteMeasure_volX hXsub
  rw [dualSource, integrable_indicator_iff hX]
  exact ((Lp.memLp g).add (memLp_mul_of_bdd hB (Lp.memLp _))).integrable one_le_two

include hXsub in
/-- The dual source vanishes outside `closedBall 0 R`. -/
theorem dualSource_eq_zero (η g : Lp ℂ 2 (volX X)) {y : R2} (hy : R < ‖y‖) :
    dualSource hk hX hXsub η g y = 0 := by
  have hyX : y ∉ X := fun hyX => by
    have : ‖y‖ ≤ R := by simpa using hXsub hyX
    linarith
  rw [dualSource, Set.indicator_of_notMem hyX]

include hk hX hXsub in
/-- **The dual potential solves the transposed equation very weakly** (no orthogonality needed):
for `w = Φ_k * s`, `s = dualSource g`, and every smooth compactly supported `φ`,
`∫ w (Δφ + k²(1 + 1_X η) φ) = -∫ 1_X g φ`. This is the computation of
`RungeDensity2D.dualRunge2D` without its Rellich step. -/
theorem dualPotential_veryWeak {η : Lp ℂ 2 (volX X)} {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (hU : IsUnit (1 - lsOp2D hk hX hXsub η))
    (g : Lp ℂ 2 (volX X)) (φ : R2 → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ x, volumePotential2D k (dualSource hk hX hXsub η g) x *
        (Δ φ x + ((k : ℂ) ^ 2 * (1 + X.indicator (η : R2 → ℂ) x)) * φ x) =
      -∫ x, X.indicator (g : R2 → ℂ) x * φ x := by
  have hfin := isFiniteMeasure_volX hXsub
  set one := oneLp hXsub
  set f := totalField2D hk hX hXsub η (lsOp2D hk hX hXsub one g)
  set h : R2 → ℂ := fun y => g y + η y * f y with hh_def
  set s := dualSource hk hX hXsub η g with hs_def
  have hsh : s = X.indicator h := rfl
  set w := volumePotential2D k s with hw_def
  have hηf : MemLp (fun y => (η : R2 → ℂ) y * f y) 2 (volX X) := memLp_mul_of_bdd hB (Lp.memLp f)
  have hh2 : MemLp h 2 (volX X) := (Lp.memLp g).add hηf
  have hs1 : Integrable s := by
    rw [hsh, integrable_indicator_iff hX]; exact hh2.integrable one_le_two
  -- `f = k² w` on `X`
  have hfeq : f = lsOp2D hk hX hXsub one g + lsOp2D hk hX hXsub η f :=
    totalField2D_eq hk hX hXsub η hU _
  have hfw : ∀ᵐ x ∂volX X, f x = ((k ^ 2 : ℝ) : ℂ) * w x := by
    have hgone : ∀ x, greenX k X (fun y => (one : R2 → ℂ) y * g y) x = greenX k X g x :=
      fun x => integral_congr_ae (by
        filter_upwards [oneLp_ae_eq hXsub] with y hy
        have hy' : (one : R2 → ℂ) y = 1 := hy
        rw [hy', one_mul])
    filter_upwards [lsOp2D_ae_eq_greenX hk hX hXsub one g, lsOp2D_ae_eq_greenX hk hX hXsub η f,
      Lp.coeFn_add (lsOp2D hk hX hXsub one g) (lsOp2D hk hX hXsub η f), ae_restrict_mem hX]
      with x h1 h2 h3 hxX
    have hxR : ‖x‖ ≤ R := by simpa using hXsub hxX
    have hwx : w x = greenX k X h x := by
      rw [hw_def, volumePotential2D, greenX, ← integral_indicator hX]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ X
      · simp [hsh, Set.indicator_of_mem hy]
      · simp [hsh, Set.indicator_of_notMem hy]
    have hadd : greenX k X h x = greenX k X g x +
        greenX k X (fun y => (η : R2 → ℂ) y * f y) x := by
      rw [greenX, greenX, greenX, ← integral_add (integrable_green_mul hk hXsub (Lp.memLp g) hxR)
        (integrable_green_mul hk hXsub hηf hxR)]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only [hh_def]; ring)
    calc f x = (lsOp2D hk hX hXsub one g + lsOp2D hk hX hXsub η f :
          Lp ℂ 2 (volX X)) x := by rw [← hfeq]
      _ = _ := by rw [h3, Pi.add_apply, h1, h2, hgone, hwx, hadd]; ring
  have hfw' : ∀ᵐ x, x ∈ X → f x = ((k ^ 2 : ℝ) : ℂ) * w x := (ae_restrict_iff' hX).1 hfw
  obtain ⟨hI, hval⟩ := integral_volumePotential2D_helmholtz hk hs1 hφ hφc
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hφm := hφ.continuous.aestronglyMeasurable (μ := volX X)
  have iηf : Integrable (X.indicator fun x => (η : R2 → ℂ) x * f x * φ x) := by
    rw [integrable_indicator_iff hX]
    exact (hηf.integrable one_le_two).mul_bdd hφm (Eventually.of_forall hM)
  have ig : Integrable (fun x => g x * φ x) (volX X) :=
    ((Lp.memLp g).integrable one_le_two).mul_bdd hφm (Eventually.of_forall hM)
  have hJ : (fun x => w x * ((k : ℂ) ^ 2 * X.indicator (η : R2 → ℂ) x * φ x)) =ᵐ[volume]
      X.indicator fun x => (η : R2 → ℂ) x * f x * φ x := by
    filter_upwards [hfw'] with x hx
    by_cases hxX : x ∈ X
    · simp only [Set.indicator_of_mem hxX, hx hxX]
      push_cast; ring
    · simp [Set.indicator_of_notMem hxX]
  have hsplit : (fun x => w x * (Δ φ x + ((k : ℂ) ^ 2 * (1 + X.indicator (η : R2 → ℂ) x)) * φ x)) =
      fun x => w x * (Δ φ x + (k : ℂ) ^ 2 * φ x) +
        w x * ((k : ℂ) ^ 2 * X.indicator (η : R2 → ℂ) x * φ x) := by
    funext x; ring
  have hI' : Integrable fun x => w x * (Δ φ x + (k : ℂ) ^ 2 * φ x) := hI
  have hval' : ∫ x, w x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = -∫ y, s y * φ y := hval
  have hsφ : ∫ y, s y * φ y = (∫ x in X, g x * φ x) + ∫ x in X, (η : R2 → ℂ) x * f x * φ x := by
    have iηfφ : Integrable (fun x => (η : R2 → ℂ) x * f x * φ x) (volX X) :=
      (hηf.integrable one_le_two).mul_bdd hφm (Eventually.of_forall hM)
    refine Eq.trans ?_ (integral_add ig iηfφ)
    rw [← integral_indicator hX]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hxX : x ∈ X
    · simp only [hsh, Set.indicator_of_mem hxX, hh_def]; ring
    · simp [hsh, Set.indicator_of_notMem hxX]
  have hgX : ∫ x, X.indicator (g : R2 → ℂ) x * φ x = ∫ x in X, g x * φ x := by
    rw [← integral_indicator hX]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hxX : x ∈ X
    · simp [Set.indicator_of_mem hxX]
    · simp [Set.indicator_of_notMem hxX]
  rw [hsplit, integral_add hI' (iηf.congr hJ.symm), integral_congr_ae hJ, hval', hsφ,
    integral_indicator hX, hgX]
  ring

include hk hX hXsub in
/-- **The raw far field of the dual source is the noisy orthogonality pairing:**
`∫ s(y) e^{-ik⟨y, θ⟩} dy = ∫_X g u(·, -θ)`, so it is at most `ε` on `S¹` when `g` is
`ε`-orthogonal to every plane-wave total field. -/
theorem norm_rawFarField_dualSource_le {η : Lp ℂ 2 (volX X)} {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (hU : IsUnit (1 - lsOp2D hk hX hXsub η))
    (g : Lp ℂ 2 (volX X)) {ε : ℝ}
    (horth : ∀ d : R2, ‖d‖ = 1 →
      ‖∫ x in X, g x * totalField2D hk hX hXsub η (incidentPlaneWave2D hXsub k d) x‖ ≤ ε)
    (θ : R2) (hθ : ‖θ‖ = 1) :
    ‖∫ y : R2, dualSource hk hX hXsub η g y *
        Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, θ⟫ : ℝ) : ℂ)))‖ ≤ ε := by
  have h := farField2D_dualSource hk hX hXsub hB hU g θ
  rw [farField2D_eq_coeff_mul_raw] at h
  rw [mul_left_cancel₀ (RellichVolumePotential2D.farFieldCoeff2D_ne_zero hk) h]
  exact horth (-θ) (by rw [norm_neg, hθ])

/-- The source-mass constant `C_S = ‖1‖_{L²(X)} (1 + B ‖(1 - V_k η)⁻¹‖ ‖V_k 1‖)`. -/
def sourceMassConst2D (η : Lp ℂ 2 (volX X)) (B : ℝ) : ℝ :=
  ‖oneLp hXsub‖ * (1 + B * ‖Ring.inverse (1 - lsOp2D hk hX hXsub η)‖ *
    ‖lsOp2D hk hX hXsub (oneLp hXsub)‖)

theorem sourceMassConst2D_nonneg (η : Lp ℂ 2 (volX X)) {B : ℝ} (hB0 : 0 ≤ B) :
    0 ≤ sourceMassConst2D hk hX hXsub η B := by
  unfold sourceMassConst2D; positivity

include hX in
/-- **Source mass:** `‖s‖_{L¹(ℝ²)} ≤ C_S ‖g‖_{L²(X)}` (Cauchy–Schwarz on `X` and
`NoisyPlaneWaveStability2D.dualSource_norm_le`). -/
theorem integral_norm_dualSource_le {η : Lp ℂ 2 (volX X)} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (g : Lp ℂ 2 (volX X)) :
    ∫ y : R2, ‖dualSource hk hX hXsub η g y‖ ≤ sourceMassConst2D hk hX hXsub η B * ‖g‖ := by
  set s := dualSource hk hX hXsub η g
  have hs2 := memLp_dualSource hk hX hXsub hB g
  have hsX : MemLp s 2 (volX X) := hs2.restrict X
  have hsupp : ∀ y, y ∉ X → s y = 0 := fun y hy => by
    simp only [s, dualSource, Set.indicator_of_notMem hy]
  have hnrm : MemLp (fun y => ((‖s y‖ : ℝ) : ℂ)) 2 (volX X) :=
    hsX.norm.ofReal
  have hCS := norm_integral_mul_le_eLpNorm (Lp.memLp (oneLp hXsub)) hnrm
  have h1 : ∫ x in X, (oneLp hXsub : R2 → ℂ) x * ((‖s x‖ : ℝ) : ℂ) =
      ((∫ y : R2, ‖s y‖ : ℝ) : ℂ) := by
    calc ∫ x in X, (oneLp hXsub : R2 → ℂ) x * ((‖s x‖ : ℝ) : ℂ)
        = ∫ x in X, ((‖s x‖ : ℝ) : ℂ) := by
          refine integral_congr_ae ?_
          filter_upwards [oneLp_ae_eq hXsub] with x hx
          rw [hx, one_mul]
      _ = ∫ y : R2, ((‖s y‖ : ℝ) : ℂ) :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [hsupp y hy]
      _ = ((∫ y : R2, ‖s y‖ : ℝ) : ℂ) := integral_complex_ofReal
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
    ← Lp.norm_def] at hCS
  have h2 : eLpNorm (fun y => ((‖s y‖ : ℝ) : ℂ)) 2 (volX X) = eLpNorm s 2 volume := by
    have hsi : X.indicator s = s := Set.indicator_eq_self.2 fun y hy => by
      by_contra hX'; exact hy (hsupp y hX')
    calc eLpNorm (fun y => ((‖s y‖ : ℝ) : ℂ)) 2 (volX X) = eLpNorm s 2 (volX X) :=
          eLpNorm_congr_norm_ae hnrm.aestronglyMeasurable hsX.aestronglyMeasurable
            (Eventually.of_forall fun y => by simp)
      _ = eLpNorm (X.indicator s) 2 volume :=
          (eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet).symm
      _ = eLpNorm s 2 volume := by rw [hsi]
  rw [h2] at hCS
  refine hCS.trans ?_
  have h3 := dualSource_norm_le hk hX hXsub hB0 hB g
  rw [sourceMassConst2D, mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

include hk hX hXsub in
/-- The dual potential is bounded on every closed ball containing `X`. -/
theorem exists_bound_dualPotential {η : Lp ℂ 2 (volX X)} {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (g : Lp ℂ 2 (volX X)) {r : ℝ} (hRr : R ≤ r) :
    ∃ C, ∀ x : R2, ‖x‖ ≤ r → ‖volumePotential2D k (dualSource hk hX hXsub η g) x‖ ≤ C := by
  have hs2 := memLp_dualSource hk hX hXsub hB g
  set C : ℝ≥0∞ := greenL2Mass k r ^ (1 / 2 : ℝ) * eLpNorm (dualSource hk hX hXsub η g) 2 volume
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (greenL2Mass_lt_top hk r).ne) hs2.eLpNorm_ne_top
  refine ⟨C.toReal, fun x hx => ?_⟩
  have h := enorm_volumePotential2D_le (k := k) hs2.aestronglyMeasurable
    (fun y hy => dualSource_eq_zero hk hX hXsub η g (lt_of_le_of_lt hRr hy)) hx
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hC).1 h

/-- The volume potential of an integrable source is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_volumePotential2D (k : ℝ) {s : R2 → ℂ}
    (hs : AEStronglyMeasurable s) : AEStronglyMeasurable (volumePotential2D k s) := by
  have hF : AEStronglyMeasurable (fun p : R2 × R2 => green2D k (p.1 - p.2) * s p.2)
      ((volume : Measure R2).prod volume) :=
    (((measurable_green2D k).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
      hs.comp_snd
  exact hF.integral_prod_right'

end DualPotential

/-! ### Section 2: the shell cutoff -/

section Cutoff

variable {ρ : ℝ}

/-- The bump of the cutoff: `1` on `‖x‖ ≤ ρ + 1/4`, supported in `‖x‖ < ρ + 1/2`. -/
def shellBump2D (hρ : 0 < ρ) : ContDiffBump (0 : R2) :=
  ⟨ρ + 1 / 4, ρ + 1 / 2, by linarith, by linarith⟩

/-- The complex cutoff `χ`, built from the explicit `C^∞` radial cutoff `elemShellCutoff2D` so
that `shellM₁2D` and `shellM₂2D` admit elementary closed-form upper bounds. -/
def shellCutoff2D (_hρ : 0 < ρ) : R2 → ℂ := elemShellCutoff2D ρ

theorem contDiff_shellCutoff2D (hρ : 0 < ρ) : ContDiff ℝ (⊤ : ℕ∞) (shellCutoff2D hρ) :=
  contDiff_elemShellCutoff2D ρ

theorem shellCutoff2D_eq_one (hρ : 0 < ρ) (x : R2) (hx : ‖x‖ < ρ + 1 / 4) :
    shellCutoff2D hρ x = 1 :=
  elemShellCutoff2D_eq_one hρ x hx.le

theorem shellCutoff2D_eq_zero (hρ : 0 < ρ) (x : R2) (hx : ρ + 1 / 2 < ‖x‖) :
    shellCutoff2D hρ x = 0 :=
  elemShellCutoff2D_eq_zero hρ x hx.le

theorem norm_shellCutoff2D_le (hρ : 0 < ρ) (x : R2) : ‖shellCutoff2D hρ x‖ ≤ 1 :=
  norm_elemShellCutoff2D_le ρ x

theorem hasCompactSupport_shellCutoff2D (hρ : 0 < ρ) : HasCompactSupport (shellCutoff2D hρ) :=
  hasCompactSupport_elemShellCutoff2D hρ

/-- `M₁ = sup ‖Dχ‖`. -/
def shellM₁2D (hρ : 0 < ρ) : ℝ := ⨆ x, ‖fderiv ℝ (shellCutoff2D hρ) x‖

/-- `M₂ = sup ‖Δχ‖`. -/
def shellM₂2D (hρ : 0 < ρ) : ℝ := ⨆ x, ‖Δ (shellCutoff2D hρ) x‖

theorem norm_fderiv_shellCutoff2D_le (hρ : 0 < ρ) (x : R2) :
    ‖fderiv ℝ (shellCutoff2D hρ) x‖ ≤ shellM₁2D hρ := by
  have hc : Continuous (fderiv ℝ (shellCutoff2D hρ)) :=
    (contDiff_shellCutoff2D hρ).continuous_fderiv (by simp)
  exact le_ciSup (hc.norm.bddAbove_range_of_hasCompactSupport
    ((hasCompactSupport_shellCutoff2D hρ).fderiv (𝕜 := ℝ)).norm) x

theorem norm_laplacian_shellCutoff2D_le (hρ : 0 < ρ) (x : R2) :
    ‖Δ (shellCutoff2D hρ) x‖ ≤ shellM₂2D hρ := by
  have h2 : ContDiff ℝ 2 (shellCutoff2D hρ) := (contDiff_shellCutoff2D hρ).of_le (by simp)
  have hc : Continuous (Δ (shellCutoff2D hρ)) := continuous_laplacian_of_contDiff h2
  have hs : HasCompactSupport (Δ (shellCutoff2D hρ)) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R2) (ρ + 1 / 2)) fun y hy =>
      laplacian_eq_zero_of_isOpen h2 (U := {z : R2 | ρ + 1 / 2 < ‖z‖})
        (isOpen_lt continuous_const continuous_norm) (c := 0)
        (fun z hz => shellCutoff2D_eq_zero hρ z hz)
        (by rw [mem_closedBall_zero_iff, not_le] at hy; exact hy)
  exact le_ciSup (hc.norm.bddAbove_range_of_hasCompactSupport hs.norm) x

theorem shellM₁2D_nonneg (hρ : 0 < ρ) : 0 ≤ shellM₁2D hρ :=
  (norm_nonneg _).trans (norm_fderiv_shellCutoff2D_le hρ 0)

theorem shellM₂2D_nonneg (hρ : 0 < ρ) : 0 ≤ shellM₂2D hρ :=
  (norm_nonneg _).trans (norm_laplacian_shellCutoff2D_le hρ 0)

/-- Elementary closed-form upper bound for `shellM₁2D`. -/
theorem shellM₁2D_le_elem (hρ : 0 < ρ) : shellM₁2D hρ ≤ elemShellM₁2D ρ :=
  ciSup_le (norm_fderiv_elemShellCutoff2D_le hρ)

/-- Elementary closed-form upper bound for `shellM₂2D`. -/
theorem shellM₂2D_le_elem (hρ : 0 < ρ) : shellM₂2D hρ ≤ elemShellM₂2D ρ :=
  ciSup_le (norm_laplacian_elemShellCutoff2D_le hρ)

/-- The commutator is measurable when `W` is. -/
theorem aestronglyMeasurable_cutoffCommutator {χ W : R2 → ℂ} (hχ2 : ContDiff ℝ 2 χ)
    (hWm : AEStronglyMeasurable W volume) :
    AEStronglyMeasurable (cutoffCommutator χ W) volume := by
  have hc : ∀ i, Continuous (fun y => fderiv ℝ χ y (e2 i)) := fun i =>
    (hχ2.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hm : ∀ i, Measurable (fun y => fderiv ℝ W y (e2 i)) := fun i =>
    measurable_fderiv_apply_const ℝ W _
  have h : cutoffCommutator χ W = fun x =>
      2 * (fderiv ℝ χ x (e2 0) * fderiv ℝ W x (e2 0) + fderiv ℝ χ x (e2 1) * fderiv ℝ W x (e2 1)) +
        W x * Δ χ x := by
    funext x
    rw [cutoffCommutator, Fin.sum_univ_two]
  rw [h]
  exact (aestronglyMeasurable_const.mul
    (((hc 0).aestronglyMeasurable.mul (hm 0).aestronglyMeasurable).add
      ((hc 1).aestronglyMeasurable.mul (hm 1).aestronglyMeasurable))).add
    (hWm.mul (continuous_laplacian_of_contDiff hχ2).aestronglyMeasurable)

/-- **Size of the commutator on the shell**, and its vanishing off the shell: if
`‖W‖ ≤ CV` and `‖DW‖ ≤ CD` on `ρ + 1/4 ≤ ‖x‖ ≤ ρ + 1/2`, then
`‖c(x)‖ ≤ 4 M₁ CD + CV M₂` everywhere. -/
theorem norm_cutoffCommutator_shell_le (hρ : 0 < ρ) {W : R2 → ℂ} {CD CV : ℝ} (hCD : 0 ≤ CD)
    (hCV : 0 ≤ CV)
    (hDW : ∀ x : R2, ρ + 1 / 4 ≤ ‖x‖ → ‖x‖ ≤ ρ + 1 / 2 → ‖fderiv ℝ W x‖ ≤ CD)
    (hWv : ∀ x : R2, ρ + 1 / 4 ≤ ‖x‖ → ‖x‖ ≤ ρ + 1 / 2 → ‖W x‖ ≤ CV) (x : R2) :
    ‖cutoffCommutator (shellCutoff2D hρ) W x‖ ≤
      4 * shellM₁2D hρ * CD + CV * shellM₂2D hρ := by
  have hχ2 : ContDiff ℝ 2 (shellCutoff2D hρ) := (contDiff_shellCutoff2D hρ).of_le (by simp)
  have hM₁ := shellM₁2D_nonneg hρ
  have hM₂ := shellM₂2D_nonneg hρ
  by_cases h1 : ‖x‖ < ρ + 1 / 4
  · rw [cutoffCommutator_eq_zero_of_lt hχ2 W (shellCutoff2D_eq_one hρ) h1, norm_zero]
    positivity
  by_cases h2 : ρ + 1 / 2 < ‖x‖
  · rw [cutoffCommutator_eq_zero_of_gt hχ2 W (shellCutoff2D_eq_zero hρ) h2, norm_zero]
    positivity
  push Not at h1 h2
  refine (norm_cutoffCommutator_le _ W x).trans ?_
  have a := norm_fderiv_shellCutoff2D_le hρ x
  have b := hDW x h1 h2
  have c := hWv x h1 h2
  have e := norm_laplacian_shellCutoff2D_le hρ x
  have f1 : ‖fderiv ℝ (shellCutoff2D hρ) x‖ * ‖fderiv ℝ W x‖ ≤ shellM₁2D hρ * CD :=
    mul_le_mul a b (norm_nonneg _) hM₁
  have f2 : ‖W x‖ * ‖Δ (shellCutoff2D hρ) x‖ ≤ CV * shellM₂2D hρ :=
    mul_le_mul c e (norm_nonneg _) hCV
  nlinarith

end Cutoff

/-! ### Section 3: the exact error identity on `D_{ρ+1}` -/

section Core

variable {k ρ : ℝ} (hk : 0 < k)

/-- The dual potential `w = Φ_k * s` of `g` for the contrast `η` on `D_ρ`. -/
def dualPotential2D (ρ : ℝ) (η : ℂ → ℂ) (g : Lp ℂ 2 (volX (ballX ρ))) : R2 → ℂ :=
  volumePotential2D k (dualSource hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η) g)

include hk in
/-- **The exact error identity (noisy dual Runge, 2D).** Let `η` be a bounded contrast on `D_ρ`
with `1 - V_k η` invertible, `g ∈ L²(X)`, `X = closedBall 0 ρ`, and suppose the dual potential `w`
of `g` is differentiable on `‖x‖ ≥ ρ + 1/4` with `‖Dw‖ ≤ CD` on the shell `ρ + 1/4 ≤ ‖x‖ ≤ ρ + 1/2`.
Then for every `L²` weak solution `v` of `(Δ + k²(1 + η)) v = 0` on `D_{ρ+1}`,
`∫_X g v = ∫ c v`, where `c = 2 ∇χ · ∇w + w Δχ` is the cutoff commutator (supported on the shell).
At `g ⊥` all plane-wave total fields, `w = 0` outside `closedBall 0 ρ`, so `c = 0` and this is
`PlaneWaveFarFieldUniqueness2D.integral_mul_weakSol_eq_zero_of_isBddc`. -/
theorem integral_mul_weakSol_eq_commutator (hρ : 0 < ρ) {η : ℂ → ℂ} (hη : IsBddc ρ η)
    (hU : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η)))
    (g : Lp ℂ 2 (volX (ballX ρ))) {CD : ℝ} (hCD : 0 ≤ CD)
    (hWd : ∀ x : R2, ρ + 1 / 4 ≤ ‖x‖ → DifferentiableAt ℝ (dualPotential2D hk ρ η g) x)
    (hDW : ∀ x : R2, ρ + 1 / 4 ≤ ‖x‖ → ‖x‖ ≤ ρ + 1 / 2 →
      ‖fderiv ℝ (dualPotential2D hk ρ η g) x‖ ≤ CD)
    {v : ℂ → ℂ} (hv : IsWeakSol (ρ + 1) (helmholtzPot k η) v) :
    ∫ x in ballX ρ, g x * v (toR2.symm x) =
      ∫ x, cutoffCommutator (shellCutoff2D hρ) (dualPotential2D hk ρ η g) x *
        v (toR2.symm x) := by
  obtain ⟨B, hB⟩ := hη.bdd
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hX := measurableSet_ballX ρ
  have hXsub := ballX_subset ρ
  have hBX := contrastLp_bdd_of_isBddc hη hB
  set W := dualPotential2D hk ρ η g with hWdef
  set χ := shellCutoff2D hρ with hχdef
  set c := cutoffCommutator χ W with hcdef
  set S : R2 → ℂ := (ballX ρ).indicator (g : R2 → ℂ) with hSdef
  set Q : R2 → ℂ := fun x => (k : ℂ) ^ 2 * (1 + (ballX ρ).indicator (contrastLp ρ η : R2 → ℂ) x)
    with hQdef
  have hχ2 : ContDiff ℝ 2 χ := (contDiff_shellCutoff2D hρ).of_le (by simp)
  have hs2 := memLp_dualSource hk hX hXsub hBX g
  have hWm : AEStronglyMeasurable W volume :=
    aestronglyMeasurable_volumePotential2D k hs2.aestronglyMeasurable
  obtain ⟨CW, hCW⟩ := exists_bound_dualPotential hk hX hXsub hBX g (r := ρ + 1 / 2)
    (by linarith)
  have hCW0 : 0 ≤ CW := (norm_nonneg _).trans (hCW 0 (by simp; linarith))
  -- the potential `Q` is essentially bounded
  have hQm : AEStronglyMeasurable Q volume :=
    aestronglyMeasurable_const.mul (aestronglyMeasurable_const.add
      ((aestronglyMeasurable_indicator_iff hX).2 (Lp.aestronglyMeasurable _)))
  have hQb : ∀ᵐ x, ‖Q x‖ ≤ ‖(k : ℂ) ^ 2‖ * (1 + B) := by
    filter_upwards [(ae_restrict_iff' hX).1 hBX] with x hx
    rw [hQdef, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_one]
    by_cases hxX : x ∈ ballX ρ
    · rw [Set.indicator_of_mem hxX]; linarith [hx hxX]
    · rw [Set.indicator_of_notMem hxX, norm_zero]; linarith
  -- the cutoff test identity on `ℝ²`
  have hid : ∀ E : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) E →
      ∫ x, χ x * W x * (Δ E x + Q x * E x) = -(∫ x, S x * E x) + ∫ x, c x * E x :=
    fun E hE => cutoff_test_identity (R := ρ) (r₁ := ρ + 1 / 4) (r₂ := ρ + 1 / 2)
      (by linarith) hCD
      (fun φ hφ hφc => dualPotential_veryWeak hk hX hXsub hBX hU g φ hφ hφc)
      (fun x hx => by
        rw [hSdef, Set.indicator_of_notMem (by simpa [ballX] using hx)])
      hWm hCW hQm hQb hWd hDW (contDiff_shellCutoff2D hρ) (shellCutoff2D_eq_one hρ)
      (shellCutoff2D_eq_zero hρ) hE
  -- bounds on the commutator
  have hCc := norm_cutoffCommutator_shell_le hρ hCD hCW0 hDW
    (fun x _ hx2 => hCW x hx2)
  set Cc := 4 * shellM₁2D hρ * CD + CW * shellM₂2D hρ
  have hcm : AEStronglyMeasurable c volume := aestronglyMeasurable_cutoffCommutator hχ2 hWm
  have hc0 : ∀ x : R2, ρ + 1 / 2 < ‖x‖ → c x = 0 := fun x hx =>
    cutoffCommutator_eq_zero_of_gt hχ2 W (shellCutoff2D_eq_zero hρ) hx
  -- transfer to `ℂ`
  set wt : ℂ → ℂ := fun z => χ (toR2 z) * W (toR2 z) with hwtdef
  set gC : ℂ → ℂ := fun z => S (toR2 z) - c (toR2 z) with hgCdef
  set K : Set ℂ := Metric.closedBall 0 (ρ + 1 / 2)
  have hK : IsCompact K := isCompact_closedBall 0 _
  have hKs : K ⊆ disc (ρ + 1) := Metric.closedBall_subset_ball (by linarith)
  have : IsFiniteMeasure (μD (ρ + 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hS0 : ∀ x : R2, ρ < ‖x‖ → S x = 0 := fun x hx => by
    rw [hSdef, Set.indicator_of_notMem (by simpa [ballX] using hx)]
  have hwt0 : ∀ z, z ∉ K → wt z = 0 := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    simp only [hwtdef, hχdef, shellCutoff2D_eq_zero hρ _ (by rw [norm_toR2]; exact hz), zero_mul]
  have hgC0 : ∀ z, z ∉ K → gC z = 0 := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    simp only [hgCdef, hS0 _ (by rw [norm_toR2]; linarith), hc0 _ (by rw [norm_toR2]; exact hz),
      sub_zero]
  have hwtm : AEStronglyMeasurable wt volume :=
    ((contDiff_shellCutoff2D hρ).continuous.comp toR2.continuous).aestronglyMeasurable.mul
      (hWm.comp_measurePreserving measurePreserving_toR2)
  have hwtb : ∀ z, ‖wt z‖ ≤ CW := fun z => by
    by_cases hz : z ∈ K
    · rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [hwtdef, norm_mul]
      have h1 := norm_shellCutoff2D_le hρ (toR2 z)
      have h2 : ‖W (toR2 z)‖ ≤ CW := hCW (toR2 z) (by rw [norm_toR2]; exact hz)
      nlinarith [norm_nonneg (χ (toR2 z)), norm_nonneg (W (toR2 z))]
    · rw [hwt0 z hz, norm_zero]; exact hCW0
  have hwtC : MemLp wt 2 (μD (ρ + 1)) :=
    MemLp.of_bound hwtm.restrict CW (Eventually.of_forall hwtb)
  have hgR : MemLp S 2 :=
    (memLp_indicator_iff_restrict hX.nullMeasurableSet).2 (Lp.memLp g)
  have hSC : MemLp (fun z => S (toR2 z)) 2 (μD (ρ + 1)) :=
    (hgR.comp_measurePreserving measurePreserving_toR2).restrict _
  have hcC : MemLp (fun z => c (toR2 z)) 2 (μD (ρ + 1)) :=
    MemLp.of_bound (hcm.comp_measurePreserving measurePreserving_toR2).restrict Cc
      (Eventually.of_forall fun z => hCc _)
  have hgC : MemLp gC 2 (μD (ρ + 1)) := hSC.sub hcC
  have hηae : (fun z => (ballX ρ).indicator (contrastLp ρ η : R2 → ℂ) (toR2 z)) =ᵐ[volume] η := by
    have h := measurePreserving_toR2.quasiMeasurePreserving.ae_eq_comp
      (indicator_contrastLp_ae_eq_of_isBddc hη)
    filter_upwards [h] with z hz
    simpa using hz
  have hW : ∀ ψ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ disc (ρ + 1) →
      ∫ z, wt z * (Δ ψ z + helmholtzPot k η z * ψ z) ∂μD (ρ + 1) =
        -∫ z, gC z * ψ z ∂μD (ρ + 1) := by
    intro ψ hψ hψc _
    set φ : R2 → ℂ := ψ ∘ toR2.symm
    have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := hψ.comp toR2.symm.contDiff
    have hφc : HasCompactSupport φ := hψc.comp_homeomorph toR2.symm.toHomeomorph
    have h := hid φ hφ
    have hΔ : ∀ z, Δ φ (toR2 z) = Δ ψ z := fun z => by
      rw [laplacian_comp_linearIsometryEquiv toR2.symm ψ (toR2 z)]
      simp
    have hφz : ∀ z, φ (toR2 z) = ψ z := fun z => by simp [φ]
    obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    have iS : Integrable (fun x => S x * φ x) := by
      have hSi : Integrable S := by
        have := isFiniteMeasure_volX hXsub
        rw [hSdef, integrable_indicator_iff hX]
        exact (Lp.memLp g).integrable one_le_two
      exact hSi.mul_bdd hφ.continuous.aestronglyMeasurable (Eventually.of_forall hCφ)
    have ic : Integrable (fun x => c x * φ x) := by
      refine integrable_of_bound_closedBall (hcm.mul hφ.continuous.aestronglyMeasurable)
        (r := ρ + 1 / 2) (C := Cc * Cφ) (fun x hx => by rw [hc0 x hx, zero_mul])
        (fun x _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hCc x) (hCφ x) (norm_nonneg _)
        ((norm_nonneg _).trans (hCc x))
    rw [← integral_comp_toR2, ← integral_comp_toR2 (fun x => S x * φ x),
      ← integral_comp_toR2 (fun x => c x * φ x)] at h
    rw [integral_μD_eq_integral fun z hz => by
          rw [hwt0 z fun h => hz (hKs h), zero_mul],
      integral_μD_eq_integral fun z hz => by
          rw [hgC0 z fun h => hz (hKs h), zero_mul]]
    have iS' : Integrable (fun z => S (toR2 z) * φ (toR2 z)) :=
      (measurePreserving_toR2.integrable_comp_emb toR2.toHomeomorph.measurableEmbedding).2 iS
    have ic' : Integrable (fun z => c (toR2 z) * φ (toR2 z)) :=
      (measurePreserving_toR2.integrable_comp_emb toR2.toHomeomorph.measurableEmbedding).2 ic
    have hR : -∫ z, gC z * ψ z =
        -(∫ z, S (toR2 z) * φ (toR2 z)) + ∫ z, c (toR2 z) * φ (toR2 z) := by
      rw [← sub_eq_neg_add, ← neg_sub, ← integral_sub iS' ic']
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hgCdef, hφz]
      ring
    rw [hR, ← h]
    refine integral_congr_ae ?_
    filter_upwards [hηae] with z hz
    simp only [hwtdef, hQdef, hΔ, hφz, hz, helmholtzPot]
  have h0 := integral_mul_eq_zero_of_veryWeak (isBddPot_helmholtzPot_of_isBddc hη) hv hwtC hgC
    hK hKs hwt0 hgC0 hW
  have i1 : Integrable (fun z => v z * S (toR2 z)) (μD (ρ + 1)) := hv.1.integrable_mul hSC
  have i2 : Integrable (fun z => v z * c (toR2 z)) (μD (ρ + 1)) := hv.1.integrable_mul hcC
  have hsplit : ∫ z, v z * gC z ∂μD (ρ + 1) =
      (∫ z, v z * S (toR2 z) ∂μD (ρ + 1)) - ∫ z, v z * c (toR2 z) ∂μD (ρ + 1) := by
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only [hgCdef]; ring)
  rw [hsplit, sub_eq_zero] at h0
  have hS0C : ∀ z, z ∉ disc (ρ + 1) → S (toR2 z) = 0 := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
    exact hS0 _ (by rw [norm_toR2]; linarith)
  have hc0C : ∀ z, z ∉ disc (ρ + 1) → c (toR2 z) = 0 := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
    exact hc0 _ (by rw [norm_toR2]; linarith)
  have hSv : ∫ z, v z * S (toR2 z) ∂μD (ρ + 1) = ∫ x in ballX ρ, g x * v (toR2.symm x) := by
    rw [integral_μD_eq_integral fun z hz => by rw [hS0C z hz, mul_zero], ← integral_indicator hX,
      ← integral_comp_toR2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : toR2 z ∈ ballX ρ
    · simp [hSdef, Set.indicator_of_mem hz, mul_comm]
    · simp [hSdef, Set.indicator_of_notMem hz]
  have hcv : ∫ z, v z * c (toR2 z) ∂μD (ρ + 1) = ∫ x, c x * v (toR2.symm x) := by
    rw [integral_μD_eq_integral fun z hz => by rw [hc0C z hz, mul_zero],
      ← integral_comp_toR2 (fun x => c x * v (toR2.symm x))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [mul_comm]
  rw [← hSv, h0, hcv]

end Core

/-! ### Section 4: the explicit modulus -/

section Modulus

/-- The shape of the near-field bounds of rung R2 on `‖x‖ ≥ R + d`: data `ε`, source mass `S`,
spectral cut `K`, strip width `τ`, frequency integrals `I₁, I₂`:
`ε^{1-L/τ} (S e^{2kRe^τ})^{L/τ} I₁ + e^{-πdK/2} S I₂`, `L = log(1 + 4πK/k)`. -/
def shellBound2D (k R d ε S K τ I₁ I₂ : ℝ) : ℝ :=
  ε ^ (1 - Real.log (1 + 4 * Real.pi * K / k) / τ) *
      (S * Real.exp (2 * k * R * Real.exp τ)) ^ (Real.log (1 + 4 * Real.pi * K / k) / τ) * I₁ +
    Real.exp (-(Real.pi * d * K / 2)) * S * I₂

/-- The strip width paired with the spectral cut `K`: `τ(K) = log (1 + 4πK/k) + 1`. -/
def stripWidth2D (k K : ℝ) : ℝ := Real.log (1 + 4 * Real.pi * K / k) + 1

theorem stripWidth2D_spec {k K : ℝ} (hk : 0 < k) (hK : k / Real.pi ≤ K) :
    0 < stripWidth2D k K ∧ Real.log (1 + 4 * Real.pi * K / k) ≤ stripWidth2D k K ∧
      0 ≤ Real.log (1 + 4 * Real.pi * K / k) := by
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have h0 : 0 ≤ Real.log (1 + 4 * Real.pi * K / k) :=
    Real.log_nonneg (by have : 0 ≤ 4 * Real.pi * K / k := by positivity
                        linarith)
  exact ⟨by unfold stripWidth2D; linarith, by unfold stripWidth2D; linarith, h0⟩

/-- The commutator bound at spectral cut `K`, strip `τ(K)`, noise `ε`, source mass `S`, times the
`L¹` mass `Cw` of the test solution: `(4 M₁ D + V M₂) Cw`. -/
def dualRungeTerm2D (k R d M₁ M₂ S Cw ε K : ℝ) : ℝ :=
  (4 * M₁ * shellBound2D k R d ε S K (stripWidth2D k K)
      (gradientIntegral2D k d) (gradientIntegral2D k (d / 2)) +
    shellBound2D k R d ε S K (stripWidth2D k K)
      (valueIntegral2D k d) (valueIntegral2D k (d / 2)) * M₂) * Cw

/-- **The 2D noisy dual Runge modulus:** the best commutator bound over all spectral cuts. -/
def dualRungeModulus2D (k R d M₁ M₂ S Cw ε : ℝ) : ℝ :=
  ⨅ K : {K : ℝ // k / Real.pi ≤ K}, dualRungeTerm2D k R d M₁ M₂ S Cw |ε| (K : ℝ)

variable {k : ℝ} (hk : 0 < k)

theorem shellBound2D_nonneg (R d : ℝ) {ε S : ℝ} (hε : 0 ≤ ε) (hS : 0 ≤ S) (K τ : ℝ)
    {I₁ I₂ : ℝ} (hI₁ : 0 ≤ I₁) (hI₂ : 0 ≤ I₂) : 0 ≤ shellBound2D k R d ε S K τ I₁ I₂ := by
  unfold shellBound2D; positivity

include hk in
theorem shellBound2D_mono (R d : ℝ) {ε S S' : ℝ} (hε : 0 ≤ ε) (hS : 0 ≤ S) (hSS : S ≤ S')
    {K : ℝ} (hK : k / Real.pi ≤ K) {I₁ I₂ : ℝ} (hI₁ : 0 ≤ I₁) (hI₂ : 0 ≤ I₂) :
    shellBound2D k R d ε S K (stripWidth2D k K) I₁ I₂ ≤
      shellBound2D k R d ε S' K (stripWidth2D k K) I₁ I₂ := by
  obtain ⟨hτ, -, hl⟩ := stripWidth2D_spec hk hK
  have hq : 0 ≤ Real.log (1 + 4 * Real.pi * K / k) / stripWidth2D k K := div_nonneg hl hτ.le
  unfold shellBound2D
  have h1 : (S * Real.exp (2 * k * R * Real.exp (stripWidth2D k K))) ^
      (Real.log (1 + 4 * Real.pi * K / k) / stripWidth2D k K) ≤
      (S' * Real.exp (2 * k * R * Real.exp (stripWidth2D k K))) ^
      (Real.log (1 + 4 * Real.pi * K / k) / stripWidth2D k K) :=
    Real.rpow_le_rpow (by positivity) (by gcongr) hq
  gcongr

include hk in
theorem dualRungeTerm2D_nonneg (R d : ℝ) {M₁ M₂ S Cw ε : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hS : 0 ≤ S) (hCw : 0 ≤ Cw) (hε : 0 ≤ ε) (K : ℝ) :
    0 ≤ dualRungeTerm2D k R d M₁ M₂ S Cw ε K := by
  have := shellBound2D_nonneg (k := k) R d hε hS K (stripWidth2D k K)
    (gradientIntegral2D_nonneg hk.le d) (gradientIntegral2D_nonneg hk.le (d / 2))
  have := shellBound2D_nonneg (k := k) R d hε hS K (stripWidth2D k K)
    (valueIntegral2D_nonneg k d) (valueIntegral2D_nonneg k (d / 2))
  unfold dualRungeTerm2D; positivity

include hk in
theorem dualRungeTerm2D_mono (R d : ℝ) {M₁ M₂ S S' Cw ε : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hCw : 0 ≤ Cw) (hε : 0 ≤ ε) (hS : 0 ≤ S) (hSS : S ≤ S') {K : ℝ} (hK : k / Real.pi ≤ K) :
    dualRungeTerm2D k R d M₁ M₂ S Cw ε K ≤ dualRungeTerm2D k R d M₁ M₂ S' Cw ε K := by
  have h1 := shellBound2D_mono hk R d hε hS hSS hK
    (gradientIntegral2D_nonneg hk.le d) (gradientIntegral2D_nonneg hk.le (d / 2))
  have h2 := shellBound2D_mono hk R d hε hS hSS hK
    (valueIntegral2D_nonneg k d) (valueIntegral2D_nonneg k (d / 2))
  unfold dualRungeTerm2D
  gcongr

include hk in
theorem dualRungeModulus2D_nonneg (R d : ℝ) {M₁ M₂ S Cw : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hS : 0 ≤ S) (hCw : 0 ≤ Cw) (ε : ℝ) : 0 ≤ dualRungeModulus2D k R d M₁ M₂ S Cw ε := by
  have : Nonempty {K : ℝ // k / Real.pi ≤ K} := ⟨⟨k / Real.pi, le_rfl⟩⟩
  exact le_ciInf fun K => dualRungeTerm2D_nonneg hk R d hM₁ hM₂ hS hCw (abs_nonneg ε) K

include hk in
theorem dualRungeModulus2D_le (R d : ℝ) {M₁ M₂ S Cw : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hS : 0 ≤ S) (hCw : 0 ≤ Cw) (ε : ℝ) {K : ℝ} (hK : k / Real.pi ≤ K) :
    dualRungeModulus2D k R d M₁ M₂ S Cw ε ≤ dualRungeTerm2D k R d M₁ M₂ S Cw |ε| K := by
  have hbdd : BddBelow (Set.range fun K' : {K : ℝ // k / Real.pi ≤ K} =>
      dualRungeTerm2D k R d M₁ M₂ S Cw |ε| (K' : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨K', rfl⟩
    exact dualRungeTerm2D_nonneg hk R d hM₁ hM₂ hS hCw (abs_nonneg ε) _
  exact ciInf_le hbdd (⟨K, hK⟩ : {K : ℝ // k / Real.pi ≤ K})

include hk in
/-- **The modulus tends to `0` with the noise level**: for every `η > 0` choose the spectral cut
`K` with tail `e^{-πdK/2}(…) < η`, then `ε` small makes the low-frequency term `ε^{1-q} P` small. -/
theorem tendsto_dualRungeModulus2D (R : ℝ) {d : ℝ} (hd : 0 < d) {M₁ M₂ S Cw : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hS : 0 ≤ S) (hCw : 0 ≤ Cw) :
    Tendsto (fun ε => dualRungeModulus2D k R d M₁ M₂ S Cw ε) (𝓝 0) (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun ε =>
    ha.trans_le (dualRungeModulus2D_nonneg hk R d hM₁ hM₂ hS hCw ε), fun b hb => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (4 * M₁ * S * gradientIntegral2D k (d / 2) +
      S * valueIntegral2D k (d / 2) * M₂) * Cw := ⟨_, rfl⟩
  have hlin : Tendsto (fun K : ℝ => -(Real.pi * d * K / 2)) atTop atBot := by
    have h : Tendsto (fun K : ℝ => Real.pi * d / 2 * K) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    exact (tendsto_neg_atTop_atBot.comp h).congr fun K => by simp only [Function.comp]; ring
  have htail : Tendsto (fun K : ℝ => Real.exp (-(Real.pi * d * K / 2)) * B) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const B
  obtain ⟨K, hKb, hK⟩ := ((htail.eventually (gt_mem_nhds hb)).and
    (eventually_ge_atTop (k / Real.pi))).exists
  obtain ⟨hτ, -, hl⟩ := stripWidth2D_spec hk hK
  obtain ⟨q, hq⟩ : ∃ q, q = Real.log (1 + 4 * Real.pi * K / k) / stripWidth2D k K := ⟨_, rfl⟩
  have hq1 : 0 < 1 - q := by
    rw [hq, sub_pos, div_lt_one hτ]; unfold stripWidth2D; linarith
  obtain ⟨P, hP⟩ : ∃ P, P = (4 * M₁ * ((S * Real.exp (2 * k * R *
      Real.exp (stripWidth2D k K))) ^ q * gradientIntegral2D k d) +
      ((S * Real.exp (2 * k * R * Real.exp (stripWidth2D k K))) ^ q *
        valueIntegral2D k d) * M₂) * Cw := ⟨_, rfl⟩
  have hsplit : ∀ ε, dualRungeTerm2D k R d M₁ M₂ S Cw ε K =
      ε ^ (1 - q) * P + Real.exp (-(Real.pi * d * K / 2)) * B := by
    intro ε
    rw [hP, hB, dualRungeTerm2D, shellBound2D, shellBound2D, ← hq]
    ring
  have hc : Tendsto (fun ε : ℝ => |ε| ^ (1 - q) * P + Real.exp (-(Real.pi * d * K / 2)) * B)
      (𝓝 0) (𝓝 (Real.exp (-(Real.pi * d * K / 2)) * B)) := by
    have h := (((continuous_abs.rpow_const fun _ => Or.inr hq1.le).tendsto 0).mul_const
      P).add_const (Real.exp (-(Real.pi * d * K / 2)) * B)
    simpa [abs_zero, Real.zero_rpow hq1.ne'] using h
  filter_upwards [hc.eventually (gt_mem_nhds hKb)] with ε hε
  refine (dualRungeModulus2D_le hk R d hM₁ hM₂ hS hCw ε hK).trans_lt ?_
  rw [hsplit]; exact hε

end Modulus

/-! ### Section 5: the noisy dual Runge modulus on a disc -/

section Noisy

variable {k ρ : ℝ} (hk : 0 < k)

include hk in
/-- **Commutator bound for the pairing.** Under the hypotheses of
`integral_mul_weakSol_eq_commutator`, with `‖w‖ ≤ CV` on the shell,
`‖∫_X g v‖ ≤ (4 M₁ CD + CV M₂) ∫_{D_{ρ+1}} |v|`. -/
theorem norm_integral_mul_weakSol_le (hρ : 0 < ρ) {η : ℂ → ℂ} (hη : IsBddc ρ η)
    (hU : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η)))
    (g : Lp ℂ 2 (volX (ballX ρ))) {CD CV : ℝ} (hCD : 0 ≤ CD) (hCV : 0 ≤ CV)
    (hWd : ∀ x : R2, ρ + 1 / 4 ≤ ‖x‖ → DifferentiableAt ℝ (dualPotential2D hk ρ η g) x)
    (hDW : ∀ x : R2, ρ + 1 / 4 ≤ ‖x‖ → ‖x‖ ≤ ρ + 1 / 2 →
      ‖fderiv ℝ (dualPotential2D hk ρ η g) x‖ ≤ CD)
    (hWv : ∀ x : R2, ρ + 1 / 4 ≤ ‖x‖ → ‖x‖ ≤ ρ + 1 / 2 → ‖dualPotential2D hk ρ η g x‖ ≤ CV)
    {v : ℂ → ℂ} (hv : IsWeakSol (ρ + 1) (helmholtzPot k η) v) :
    ‖∫ x in ballX ρ, g x * v (toR2.symm x)‖ ≤
      (4 * shellM₁2D hρ * CD + CV * shellM₂2D hρ) * ∫ z, ‖v z‖ ∂μD (ρ + 1) := by
  have : IsFiniteMeasure (μD (ρ + 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hχ2 : ContDiff ℝ 2 (shellCutoff2D hρ) := (contDiff_shellCutoff2D hρ).of_le (by simp)
  rw [integral_mul_weakSol_eq_commutator hk hρ hη hU g hCD hWd hDW hv]
  set c := cutoffCommutator (shellCutoff2D hρ) (dualPotential2D hk ρ η g)
  have hCc := norm_cutoffCommutator_shell_le hρ hCD hCV hDW hWv
  have hc0 : ∀ z, z ∉ disc (ρ + 1) → c (toR2 z) * v z = 0 := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
    rw [show c (toR2 z) = 0 from cutoffCommutator_eq_zero_of_gt hχ2 _ (shellCutoff2D_eq_zero hρ)
      (by rw [norm_toR2]; linarith), zero_mul]
  have e : ∫ x, c x * v (toR2.symm x) = ∫ z, c (toR2 z) * v z ∂μD (ρ + 1) := by
    rw [integral_μD_eq_integral hc0, ← integral_comp_toR2 (fun x => c x * v (toR2.symm x))]
    simp
  rw [e, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((hv.1.integrable one_le_two).norm.const_mul _)
    (Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hCc _) (norm_nonneg _))

/-- **The explicit 2D noisy dual Runge modulus** for a family `v` of test solutions on `D_{ρ+1}`:
`Φ(i, ε, G) = dualRungeModulus2D(C_S |G|, ∫_{D_{ρ+1}} |vᵢ|, ε)`, with the shell `ρ + 1/4 ≤ |x| ≤
ρ + 1/2`, the bump cutoff of that shell, the a priori bound `B ≥ |η|` and the source-mass constant
`C_S`. -/
def noisyDualRungeModulus2D (ρ : ℝ) (hρ : 0 < ρ) (η : ℂ → ℂ) (B : ℝ) {ι : Type*}
    (v : ι → ℂ → ℂ) : ι → ℝ → ℝ → ℝ :=
  fun i ε G => dualRungeModulus2D k ρ (1 / 4) (shellM₁2D hρ) (shellM₂2D hρ)
    (sourceMassConst2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η) B * |G|)
    (∫ z, ‖v i z‖ ∂μD (ρ + 1)) ε

include hk in
/-- **Rung AB4-R3: the 2D noisy dual Runge property on a disc.** For a bounded contrast `η` on
`D_ρ` (`|η| ≤ B`) with `1 - V_k η` invertible, and every family `v` of `L²` weak solutions of
`(Δ + k²(1 + η)) v = 0` on `D_{ρ+1}` (Bukhgeim CGO solutions among them),
`NoisyDualRunge2D` holds with the explicit modulus `noisyDualRungeModulus2D`. -/
theorem noisyDualRunge2D_of_isBddc (hρ : 0 < ρ) {η : ℂ → ℂ} (hη : IsBddc ρ η) {B : ℝ}
    (hB : ∀ z, ‖η z‖ ≤ B)
    (hU : IsUnit (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η)))
    {ι : Type*} (v : ι → ℂ → ℂ) (hv : ∀ i, IsWeakSol (ρ + 1) (helmholtzPot k η) (v i)) :
    NoisyDualRunge2D hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η)
      (fun i x => v i (toR2.symm x)) (noisyDualRungeModulus2D hk ρ hρ η B v) := by
  intro i g ε G hG horth
  have hX := measurableSet_ballX ρ
  have hXsub := ballX_subset ρ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hBX := contrastLp_bdd_of_isBddc hη hB
  set s := dualSource hk hX hXsub (contrastLp ρ η) g with hsdef
  have hs1 : Integrable s := integrable_dualSource hk hX hXsub hBX g
  have hsupp : ∀ y : R2, ρ < ‖y‖ → s y = 0 := fun y hy =>
    dualSource_eq_zero hk hX hXsub (contrastLp ρ η) g hy
  have hraw := norm_rawFarField_dualSource_le hk hX hXsub hBX hU g horth
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ : R2, ‖θ‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hraw θ₀ hθ₀)
  have hM₁ := shellM₁2D_nonneg hρ
  have hM₂ := shellM₂2D_nonneg hρ
  have hCw : 0 ≤ ∫ z, ‖v i z‖ ∂μD (ρ + 1) := integral_nonneg fun _ => norm_nonneg _
  have hS0 : 0 ≤ ∫ y : R2, ‖s y‖ := integral_nonneg fun _ => norm_nonneg _
  have hSG : ∫ y : R2, ‖s y‖ ≤
      sourceMassConst2D hk hX hXsub (contrastLp ρ η) B * |G| :=
    (integral_norm_dualSource_le hk hX hXsub hB0 hBX g).trans
      (mul_le_mul_of_nonneg_left (hG.trans (le_abs_self G))
        (sourceMassConst2D_nonneg hk hX hXsub _ hB0))
  have : Nonempty {K : ℝ // k / Real.pi ≤ K} := ⟨⟨k / Real.pi, le_rfl⟩⟩
  change _ ≤ dualRungeModulus2D k ρ (1 / 4) (shellM₁2D hρ) (shellM₂2D hρ) _ _ ε
  refine le_ciInf fun K => ?_
  obtain ⟨hτ, hKτ, -⟩ := stripWidth2D_spec hk K.2
  have hd : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨CD, hCDdef⟩ : ∃ CD, CD = shellBound2D k ρ (1 / 4) ε (∫ y : R2, ‖s y‖) K
      (stripWidth2D k K) (gradientIntegral2D k (1 / 4)) (gradientIntegral2D k (1 / 4 / 2)) :=
    ⟨_, rfl⟩
  obtain ⟨CV, hCVdef⟩ : ∃ CV, CV = shellBound2D k ρ (1 / 4) ε (∫ y : R2, ‖s y‖) K
      (stripWidth2D k K) (valueIntegral2D k (1 / 4)) (valueIntegral2D k (1 / 4 / 2)) :=
    ⟨_, rfl⟩
  have hCD : 0 ≤ CD := by
    rw [hCDdef]
    exact shellBound2D_nonneg (k := k) _ _ hε hS0 _ _ (gradientIntegral2D_nonneg hk.le _)
      (gradientIntegral2D_nonneg hk.le _)
  have hCV : 0 ≤ CV := by
    rw [hCVdef]
    exact shellBound2D_nonneg (k := k) _ _ hε hS0 _ _ (valueIntegral2D_nonneg k _)
      (valueIntegral2D_nonneg k _)
  have hgrad := fun (x : R2) (hx : ρ + 1 / 4 ≤ ‖x‖) =>
    norm_fderiv_volumePotential2D_le_of_farField_of_norm hk hρ hs1 hsupp hraw hd hx K.2 hτ hKτ
  have hval := fun (x : R2) (hx : ρ + 1 / 4 ≤ ‖x‖) =>
    HelmholtzSpectralFactorFarField2D.norm_volumePotential2D_le_of_farField_of_norm hk hρ hs1
      hsupp hraw hd hx K.2 hτ hKτ
  have hb := norm_integral_mul_weakSol_le hk hρ hη hU g hCD hCV (fun x hx => (hgrad x hx).1)
    (fun x hx _ => by rw [hCDdef, shellBound2D]; exact (hgrad x hx).2)
    (fun x hx _ => by
      rw [hCVdef, shellBound2D]
      exact hval x hx)
    (hv i)
  rw [abs_of_nonneg hε]
  refine le_trans ?_ (dualRungeTerm2D_mono hk ρ (1 / 4) hM₁ hM₂ hCw hε hS0 hSG K.2)
  refine hb.trans (le_of_eq ?_)
  rw [dualRungeTerm2D, ← hCDdef, ← hCVdef]

include hk in
/-- **The modulus of `noisyDualRunge2D_of_isBddc` tends to `0` with the noise level**, for every
test solution `vᵢ` and every bound `G` on `‖g‖`. -/
theorem tendsto_noisyDualRungeModulus2D (hρ : 0 < ρ) (η : ℂ → ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    {ι : Type*} (v : ι → ℂ → ℂ) (i : ι) (G : ℝ) :
    Tendsto (fun ε => noisyDualRungeModulus2D hk ρ hρ η B v i ε G) (𝓝 0) (𝓝 0) :=
  tendsto_dualRungeModulus2D hk ρ (by norm_num) (shellM₁2D_nonneg hρ) (shellM₂2D_nonneg hρ)
    (mul_nonneg (sourceMassConst2D_nonneg hk _ _ _ hB0) (abs_nonneg G))
    (integral_nonneg fun _ => norm_nonneg _)

/-! ### Section 6: noisy far fields bound the pairing of any two weak solutions -/

/-- The bound of R1 with the R3 moduli:
`Φ₂(j, Φ₁(i, √(8πk)δ/k², 2M Λ₂), 2M ‖v₁ᵢ‖_{L²(D_ρ)})`,
`Λ₂ = ‖(1 - V_k η₂)⁻¹‖ |D_ρ|^{1/2}`. -/
def noisyPairingBound (ρ : ℝ) (hρ : 0 < ρ) (η₁ η₂ : ℂ → ℂ) (M : ℝ) {ι₁ ι₂ : Type*}
    (v₁ : ι₁ → ℂ → ℂ) (v₂ : ι₂ → ℂ → ℂ) (i : ι₁) (j : ι₂) (δ : ℝ) : ℝ :=
  noisyDualRungeModulus2D hk ρ hρ η₂ M v₂ j
    (noisyDualRungeModulus2D hk ρ hρ η₁ M v₁ i (Real.sqrt (8 * Real.pi * k) * δ / k ^ 2)
      (2 * M * (‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂))‖ * (measureUnivNNReal (volX (ballX ρ)) : ℝ) ^ (2⁻¹ : ℝ))))
    (2 * M * (eLpNorm (fun x => v₁ i (toR2.symm x)) 2 (volX (ballX ρ))).toReal)

include hk in
/-- **Noisy 2D plane-wave far fields bound the pairing of any two weak solutions (R1 + R3).** Let
`k > 0`, `ρ > 0`, `η₁, η₂` bounded measurable passive contrasts vanishing outside `D_ρ`
(`|ηⱼ| ≤ M`), with plane-wave far fields within `δ` on `S¹ × S¹`. Then for all families `v₁, v₂`
of `L²` weak solutions of `(Δ + k²(1 + ηⱼ)) v = 0` on `D_{ρ+1}` (in the application Bukhgeim CGO
solutions) `‖∫_{D_ρ} (η₁ - η₂) v₁ᵢ v₂ⱼ‖ ≤ noisyPairingBound … δ`, an explicit quantity that tends
to `0` as `δ → 0` (`tendsto_noisyPairingBound`). No non-resonance hypothesis. -/
theorem norm_integral_sub_mul_mul_le_of_noisy_farField_weakSol (hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}
    (h₁ : IsBddc ρ η₁) (h₂ : IsBddc ρ η₂) (hp₁ : ∀ z, 0 ≤ (η₁ z).im) (hp₂ : ∀ z, 0 ≤ (η₂ z).im)
    {M : ℝ} (hM₁ : ∀ z, ‖η₁ z‖ ≤ M) (hM₂ : ∀ z, ‖η₂ z‖ ≤ M) {δ : ℝ}
    (hdata : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
          (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
        lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ)
          (ballX_subset ρ) (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤
        δ)
    {ι₁ ι₂ : Type*} (v₁ : ι₁ → ℂ → ℂ) (v₂ : ι₂ → ℂ → ℂ)
    (hv₁ : ∀ i, IsWeakSol (ρ + 1) (helmholtzPot k η₁) (v₁ i))
    (hv₂ : ∀ j, IsWeakSol (ρ + 1) (helmholtzPot k η₂) (v₂ j)) (i : ι₁) (j : ι₂) :
    ‖∫ x in ballX ρ, (η₁ (toR2.symm x) - η₂ (toR2.symm x)) * v₁ i (toR2.symm x) *
        v₂ j (toR2.symm x)‖ ≤ noisyPairingBound hk ρ hρ η₁ η₂ M v₁ v₂ i j δ := by
  have hX := measurableSet_ballX ρ
  have hXsub := ballX_subset ρ
  have hU₁ := PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive hk hX hXsub hρ.le _
    (contrastLp_bdd_of_isBddc h₁ hM₁) (contrastLp_passive_of_isBddc h₁ hp₁)
  have hU₂ := PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive hk hX hXsub hρ.le _
    (contrastLp_bdd_of_isBddc h₂ hM₂) (contrastLp_passive_of_isBddc h₂ hp₂)
  exact norm_integral_sub_mul_mul_le_of_noisy_farField_isBddc hk hρ h₁ h₂ hp₁ hp₂ hM₁ hM₂ hdata
    (w₁ := fun i x => v₁ i (toR2.symm x)) (fun i => memLp_weakSol_comp (hv₁ i))
    (noisyDualRunge2D_of_isBddc hk hρ h₁ hM₁ hU₁ v₁ hv₁)
    (noisyDualRunge2D_of_isBddc hk hρ h₂ hM₂ hU₂ v₂ hv₂) i j

include hk in
/-- **The pairing bound tends to `0` with the noise level `δ`**: the noisy far-field data
determine the CGO pairing `∫ (η₁ - η₂) v₁ v₂` continuously at exact data. -/
theorem tendsto_noisyPairingBound (hρ : 0 < ρ) (η₁ η₂ : ℂ → ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    {ι₁ ι₂ : Type*} (v₁ : ι₁ → ℂ → ℂ) (v₂ : ι₂ → ℂ → ℂ) (i : ι₁) (j : ι₂) :
    Tendsto (fun δ => noisyPairingBound hk ρ hρ η₁ η₂ M v₁ v₂ i j δ) (𝓝 0) (𝓝 0) := by
  have hc : Tendsto (fun δ : ℝ => Real.sqrt (8 * Real.pi * k) * δ / k ^ 2) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun δ : ℝ => Real.sqrt (8 * Real.pi * k) * δ / k ^ 2) := by fun_prop
    simpa using h.tendsto 0
  have h1 := (tendsto_noisyDualRungeModulus2D hk hρ η₁ hM0 v₁ i
    (2 * M * (‖Ring.inverse (1 - lsOp2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
      (contrastLp ρ η₂))‖ * (measureUnivNNReal (volX (ballX ρ)) : ℝ) ^ (2⁻¹ : ℝ)))).comp hc
  exact (tendsto_noisyDualRungeModulus2D hk hρ η₂ hM0 v₂ j _).comp h1

end Noisy

end MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D
