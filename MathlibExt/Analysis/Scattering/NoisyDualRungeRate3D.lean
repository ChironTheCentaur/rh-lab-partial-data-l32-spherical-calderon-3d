/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyDualRunge3D
public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D

/-!
# Noisy dual Runge with fixed spectral cuts: the `A e^{c s} ω` shape (3D)

Rung R4b of the noisy plane-wave stability line. `NoisyDualRunge3D` (R3) gives the noisy dual
Runge modulus as an infimum over spectral cuts `K`; `NoisyPlaneWaveLogRate3D` (R4a) turns a
composed dual Runge term of shape `A e^{c s} ω` into a logarithmic `L²` rate, with that shape as a
hypothesis. This file discharges it.

1. **Fixed cut (`dualRungeTerm_le_explicit`):** at a fixed `K ≥ k/π` the R3 term is at most
   `Cw (ε^{p(K)} (1 + S E(K)) P + e^{-πdK/2} S Q)`, `p(K) = 1/(log(1 + 4πK/k) + 1)`,
   `E(K) = exp(2kR e^{τ(K)})` (exponential in `K`), using `x^q ≤ 1 + x`.
2. **CGO growth (`eLpNorm_cgoWaveR_le`, `integral_norm_cgoWaveR_le`, `cgoShellMass_le`,
   `eLpNorm_cgoWaveR_X_le`):** `‖w‖_{L²(Y)} ≤ e^{‖Im ζ‖R'} (|Y|^{1/2} + L^{3/2}‖r‖)`; for the two
   Sylvester–Uhlmann families `‖Im ζ‖ = √(s² + ‖ξ‖²/4) ≤ s + ‖ξ‖/2` and `‖r‖ ≤ 1` once
   `s ≥ L k² M / π`, so shell masses and `‖w₁‖_{L²(X)}` are `≤ e^{R'(s + ‖ξ‖/2)} · const`.
3. **Composition (`dualRungeModulus_comp_le`, `composed_noisyDualRungeModulus_le`):** with two
   independent cuts `K₁` (inner step) and `K₂` (outer step), the composed term of R1 is at most
   `e^{3R's} · e^{3R'‖ξ‖/2} Ω(ε, K₁, K₂)`, `Ω = composedModulus` free of `s`. Two cuts are needed:
   with one cut the outer growth `E(K)` beats the inner tail `e^{-πdK/2}` raised to `p(K)`.
4. **`L²` rate, hypothesis-free (`norm_sub_le_log_of_noisy_farField_fixedCuts`):** R4a with
   `A = 1`, `c = 3R'`, whenever `e^{3R'πρ} Ω ≤ ω`; the contrasts enter only through a priori
   bounds (`‖ηⱼ‖ ≤ M`, source-mass constants `≤ Cs`, resolvent `≤ Λ`, `‖η₁ - η₂‖₂ ≤ F₂`).
5. **Uniform qualitative stability (`exists_cuts_composedModulus_lt`, `exists_noisy_parameters`,
   `exists_noisy_farField_stability`):** for every accuracy `t > 0` there is `δ₀ > 0`, depending
   only on the a priori constants, with `‖1_X(η₁ - η₂)‖_{L²} ≤ t` whenever the far fields agree
   within `δ < δ₀`.

## Not in this file

An explicit rate in `δ` for the cut choice (classically `K ~ log(1/δ)/loglog(1/δ)`): the cuts here
are chosen by a limit argument. Bounds on `Cs` and `Λ` uniform over a class of contrasts are
hypotheses. The capstone clause (R5).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal RealInnerProductSpace FourierTransform

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D
open MathlibExt.Analysis.Scattering.NoisyDualRunge3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D

/-! ### Section 1: the dual Runge term at a fixed spectral cut -/

/-- The Hölder exponent of the noise at the spectral cut `K`: `p(K) = 1 / τ(K)`,
`τ(K) = log (1 + 4πK/k) + 1`. -/
def cutExponent (k K : ℝ) : ℝ := 1 / stripWidth k K

/-- The growth factor of the spectral cut `K`: `E(K) = exp (2 k R e^{τ(K)})`
(`e^{τ(K)} = e (1 + 4πK/k)`, so `E(K)` is exponential in `K`). -/
def cutGrowth (k R K : ℝ) : ℝ := Real.exp (2 * k * R * Real.exp (stripWidth k K))

/-- The near-field constant of the cutoff `χ`: `6 M₁ I_∇(d) + I(d) M₂`. -/
def shellP (k d M₁ M₂ : ℝ) : ℝ := 6 * M₁ * gradientIntegral k d + valueIntegral k d * M₂

/-- The tail constant of the cutoff `χ`: `6 M₁ I_∇(d/2) + I(d/2) M₂`. -/
def shellQ (k d M₁ M₂ : ℝ) : ℝ :=
  6 * M₁ * gradientIntegral k (d / 2) + valueIntegral k (d / 2) * M₂

theorem shellP_nonneg {k : ℝ} (hk : 0 < k) (d : ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    0 ≤ shellP k d M₁ M₂ := by
  have := gradientIntegral_nonneg hk.le d
  have := valueIntegral_nonneg k d
  unfold shellP; positivity

theorem shellQ_nonneg {k : ℝ} (hk : 0 < k) (d : ℝ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    0 ≤ shellQ k d M₁ M₂ := by
  have := gradientIntegral_nonneg hk.le (d / 2)
  have := valueIntegral_nonneg k (d / 2)
  unfold shellQ; positivity

theorem cutExponent_spec {k K : ℝ} (hk : 0 < k) (hK : k / Real.pi ≤ K) :
    0 < cutExponent k K ∧ cutExponent k K ≤ 1 := by
  obtain ⟨hτ, -, hl⟩ := stripWidth_spec hk hK
  refine ⟨by unfold cutExponent; positivity, ?_⟩
  unfold cutExponent
  rw [div_le_one hτ]; unfold stripWidth; linarith

theorem one_le_cutGrowth {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) (K : ℝ) :
    1 ≤ cutGrowth k R K := by
  unfold cutGrowth; exact Real.one_le_exp (by positivity)

/-- `x^q ≤ 1 + x` for `x ≥ 0`, `0 ≤ q ≤ 1`. -/
theorem rpow_le_one_add {x q : ℝ} (hx : 0 ≤ x) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : x ^ q ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h hq0; linarith
  · have := Real.rpow_le_rpow_of_exponent_le h hq1
    rw [Real.rpow_one] at this; linarith

/-- **The dual Runge term at a fixed cut, in closed form.** For `K ≥ k/π`,
`dualRungeTerm(ε, K) ≤ Cw (ε^{p(K)} (1 + S E(K)) P + e^{-πdK/2} S Q)`. -/
theorem dualRungeTerm_le_explicit {k : ℝ} (hk : 0 < k) (R d : ℝ) {M₁ M₂ S Cw ε K : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hS : 0 ≤ S) (hCw : 0 ≤ Cw) (hε : 0 ≤ ε)
    (hK : k / Real.pi ≤ K) :
    dualRungeTerm k R d M₁ M₂ S Cw ε K ≤
      Cw * (ε ^ cutExponent k K * (1 + S * cutGrowth k R K) * shellP k d M₁ M₂ +
        Real.exp (-(Real.pi * d * K / 2)) * S * shellQ k d M₁ M₂) := by
  obtain ⟨hτ, -, hl⟩ := stripWidth_spec hk hK
  obtain ⟨q, hq⟩ : ∃ q, q = Real.log (1 + 4 * Real.pi * K / k) / stripWidth k K := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ div_nonneg hl hτ.le
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hτ]; unfold stripWidth; linarith
  have h1q : 1 - q = cutExponent k K := by
    rw [hq, cutExponent, eq_div_iff hτ.ne', sub_mul, div_mul_cancel₀ _ hτ.ne']
    unfold stripWidth; ring
  have hE : 0 ≤ cutGrowth k R K := by unfold cutGrowth; positivity
  have hSE : (S * cutGrowth k R K) ^ q ≤ 1 + S * cutGrowth k R K :=
    rpow_le_one_add (by positivity) hq0 hq1
  have hk2 : k ^ 2 ≠ 0 := by positivity
  have heq : dualRungeTerm k R d M₁ M₂ S Cw ε K = Cw * (ε ^ (1 - q) *
      (S * cutGrowth k R K) ^ q * shellP k d M₁ M₂ +
        Real.exp (-(Real.pi * d * K / 2)) * S * shellQ k d M₁ M₂) := by
    rw [dualRungeTerm, farFieldShellBound, farFieldShellBound, ← hq, shellP, shellQ, cutGrowth]
    field_simp
    ring
  rw [heq, h1q]
  have hP := shellP_nonneg hk d hM₁ hM₂
  gcongr

/-! ### Section 2: growth of the CGO waves -/

/-- `a^{1/2} = ofReal (a.toReal^{1/2})` for finite `a`. -/
theorem rpow_half_eq_ofReal {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    a ^ (1 / 2 : ℝ) = ENNReal.ofReal (a.toReal ^ (1 / 2 : ℝ)) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal ha]

/-- `‖r ∘ Q_L⁻¹‖_{L²(Y)} ≤ L^{3/2} ‖r‖` for `Y` inside the box. -/
theorem eLpNorm_comp_boxToTorus_le {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ} (hL : 0 < L)
    {Y : Set R3} (hY : Y ⊆ boxSet b L) (r : L2Torus3) :
    eLpNorm (fun x => r (boxToTorus b L x)) 2 ((volume : Measure R3).restrict Y) ≤
      ENNReal.ofReal (Real.sqrt (L ^ 3) * ‖r‖) := by
  have hg : AEStronglyMeasurable (r : UnitAddTorus (Fin 3) → ℂ)
      (Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L))) := by
    rw [map_boxToTorus_eq hL]; exact (Lp.aestronglyMeasurable r).smul_measure _
  calc eLpNorm (fun x => r (boxToTorus b L x)) 2 ((volume : Measure R3).restrict Y)
      ≤ eLpNorm (r ∘ boxToTorus b L) 2 ((volume : Measure R3).restrict (boxSet b L)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hY le_rfl)
    _ = eLpNorm r 2
          (Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L))) :=
        (eLpNorm_map_measure hg (measurable_boxToTorus b L).aemeasurable).symm
    _ = ENNReal.ofReal (L ^ 3) ^ (1 / (2 : ℝ≥0∞)).toReal • eLpNorm r 2 torusMeasure3 := by
        rw [map_boxToTorus_eq hL, eLpNorm_smul_measure_of_ne_top (by norm_num) _ _
          (Lp.aestronglyMeasurable r)]
    _ = ENNReal.ofReal (Real.sqrt (L ^ 3) * ‖r‖) := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), Lp.norm_def,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top r), Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), smul_eq_mul]
        norm_num

/-- **`L²` growth of a CGO wave.** On a measurable `Y ⊆ closedBall 0 R'` with `2R' < L`,
`‖w‖_{L²(Y)} ≤ e^{‖Im ζ‖ R'} (|Y|^{1/2} + L^{3/2} ‖r‖)`. -/
theorem eLpNorm_cgoWaveR_le {Y : Set R3} (hY : MeasurableSet Y) {R' : ℝ}
    (hYsub : Y ⊆ Metric.closedBall (0 : R3) R') (ζ : ComplexVec3)
    {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ} (hL : 0 < L) (hRL : 2 * R' < L)
    (r : L2Torus3) :
    eLpNorm (cgoWaveR ζ b L r) 2 ((volume : Measure R3).restrict Y) ≤
      ENNReal.ofReal (Real.exp (‖ζ.im‖ * R') *
        ((volume Y).toReal ^ (1 / 2 : ℝ) + Real.sqrt (L ^ 3) * ‖r‖)) := by
  have hYbox : Y ⊆ boxSet b L := hYsub.trans (closedBall_subset_boxSet hRL b)
  have hYfin : volume Y ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hYsub) measure_closedBall_lt_top).ne
  have hw := (memLp_cgoWaveR (b := b) hY hYsub ζ hL hRL r).aestronglyMeasurable
  have hr := (memLp_comp_boxToTorus_restrict hL hYbox r).aestronglyMeasurable
  have hh : AEStronglyMeasurable (fun x => halfPhase b L x * r (boxToTorus b L x))
      ((volume : Measure R3).restrict Y) :=
    (measurable_halfPhase b L).aestronglyMeasurable.mul hr
  have h1 : eLpNorm (cgoWaveR ζ b L r) 2 ((volume : Measure R3).restrict Y) ≤
      ENNReal.ofReal (Real.exp (‖ζ.im‖ * R')) *
        eLpNorm (fun x => 1 + halfPhase b L x * r (boxToTorus b L x)) 2
          ((volume : Measure R3).restrict Y) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hw ?_ 2
    filter_upwards [ae_restrict_mem hY] with x hx
    rw [cgoWaveR, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_cgoPlaneWave_le_of_mem hYsub ζ hx) (norm_nonneg _)
  have h2 : eLpNorm (fun x => 1 + halfPhase b L x * r (boxToTorus b L x)) 2
      ((volume : Measure R3).restrict Y) ≤
      ENNReal.ofReal ((volume Y).toReal ^ (1 / 2 : ℝ)) +
        ENNReal.ofReal (Real.sqrt (L ^ 3) * ‖r‖) := by
    have hsum := eLpNorm_add_le (μ := (volume : Measure R3).restrict Y) (p := 2)
      (f := fun _ : R3 => (1 : ℂ)) (g := fun x => halfPhase b L x * r (boxToTorus b L x))
      one_le_two
    refine (show eLpNorm (fun x => 1 + halfPhase b L x * r (boxToTorus b L x)) 2
      ((volume : Measure R3).restrict Y) ≤ _ from hsum).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_const' _ (by norm_num) (by norm_num), Measure.restrict_apply_univ, eNorm_one,
        one_mul, show (1 / ENNReal.toReal 2 : ℝ) = 1 / 2 by norm_num, rpow_half_eq_ofReal hYfin]
    · rw [eLpNorm_congr_norm_ae hh hr (Eventually.of_forall fun x => by
        rw [norm_mul, norm_halfPhase, one_mul])]
      exact eLpNorm_comp_boxToTorus_le hL hYbox r
  refine h1.trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact mul_le_mul_right h2 _

/-- **`L¹` growth of a CGO wave.** `∫_Y ‖w‖ ≤ |Y|^{1/2} e^{‖Im ζ‖ R'} (|Y|^{1/2} + L^{3/2} ‖r‖)`. -/
theorem integral_norm_cgoWaveR_le {Y : Set R3} (hY : MeasurableSet Y) {R' : ℝ}
    (hYsub : Y ⊆ Metric.closedBall (0 : R3) R') (ζ : ComplexVec3)
    {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ} (hL : 0 < L) (hRL : 2 * R' < L)
    (r : L2Torus3) :
    ∫ x in Y, ‖cgoWaveR ζ b L r x‖ ≤
      (volume Y).toReal ^ (1 / 2 : ℝ) * (Real.exp (‖ζ.im‖ * R') *
        ((volume Y).toReal ^ (1 / 2 : ℝ) + Real.sqrt (L ^ 3) * ‖r‖)) := by
  have hYfin : volume Y ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hYsub) measure_closedBall_lt_top).ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict Y) :=
    isFiniteMeasure_restrict.mpr hYfin
  have hm := memLp_cgoWaveR (b := b) hY hYsub ζ hL hRL r
  have h12 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (μ := (volume : Measure R3).restrict Y) one_le_two hm.aestronglyMeasurable
  rw [Measure.restrict_apply_univ] at h12
  have he1 : (eLpNorm (cgoWaveR ζ b L r) 1 ((volume : Measure R3).restrict Y)).toReal =
      ∫ x in Y, ‖cgoWaveR ζ b L r x‖ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hm.integrable one_le_two),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  have h2 := eLpNorm_cgoWaveR_le (b := b) hY hYsub ζ hL hRL r
  have hB : 0 ≤ Real.exp (‖ζ.im‖ * R') *
      ((volume Y).toReal ^ (1 / 2 : ℝ) + Real.sqrt (L ^ 3) * ‖r‖) := by positivity
  have hfin : volume Y ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
      ENNReal.ofReal ((volume Y).toReal ^ (1 / 2 : ℝ)) := by
    rw [show (1 / ENNReal.toReal 1 - 1 / ENNReal.toReal 2 : ℝ) = 1 / 2 by norm_num,
      rpow_half_eq_ofReal hYfin]
  rw [← he1, mul_comm ((volume Y).toReal ^ (1 / 2 : ℝ))]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h12.trans ?_)
  rw [hfin, ENNReal.ofReal_mul hB]
  exact mul_le_mul_left h2 _

/-! ### Section 3: the two CGO families -/

theorem norm_im_cgoVec2 (ξ : R3) (k s : ℝ) : ‖(cgoVec2 ξ k s).im‖ = cgoBeta ξ s := by
  change ‖cgoBeta ξ s • cgoFrame ξ 2‖ = _
  rw [norm_smul, (cgoFrame ξ).orthonormal.1 2, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by unfold cgoBeta; positivity)]

theorem norm_im_cgoVec1Neg (ξ : R3) (k s : ℝ) : ‖(cgoVec1Neg ξ k s).im‖ = cgoBeta ξ s := by
  change ‖-(cgoBeta ξ s • cgoFrame ξ 2)‖ = _
  rw [norm_neg, norm_smul, (cgoFrame ξ).orthonormal.1 2, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by unfold cgoBeta; positivity)]

/-- `β(ξ, s) = √(s² + ‖ξ‖²/4) ≤ s + ‖ξ‖/2`. -/
theorem cgoBeta_le_add (ξ : R3) {s : ℝ} (hs : 0 ≤ s) : cgoBeta ξ s ≤ s + ‖ξ‖ / 2 := by
  unfold cgoBeta
  calc Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4) ≤ Real.sqrt ((s + ‖ξ‖ / 2) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg ξ])
    _ = s + ‖ξ‖ / 2 := Real.sqrt_sq (by positivity)

/-- For `s ≥ L k² M / π` and `‖η‖ ≤ M` the CGO remainder has `‖r‖ ≤ 1`. -/
theorem norm_cgoRemainderG_le_one (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X) {s : ℝ}
    (h : FaddeevAdmissible ζ b s) {L : ℝ} (hL : 0 < L) {M : ℝ} (hη : ‖η‖ ≤ M)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) :
    ‖cgoRemainderG ζ b k hX η h hL‖ ≤ 1 := by
  have hs := h.pos
  have hπ := Real.pi_pos
  have hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s := by
    have h1 : L * k ^ 2 * ‖η‖ / (2 * Real.pi) ≤ L * k ^ 2 * M / (2 * Real.pi) := by
      have : L * k ^ 2 * ‖η‖ ≤ L * k ^ 2 * M := mul_le_mul_of_nonneg_left hη (by positivity)
      exact div_le_div_of_nonneg_right this (by positivity)
    have h2 : L * k ^ 2 * M / (2 * Real.pi) = (L * k ^ 2 * M / Real.pi) / 2 := by
      field_simp
    linarith
  refine (norm_cgoRemainderG_le ζ b k hX η h hL hc_big).trans ?_
  refine (cgoRatio_le hL (norm_nonneg η) hη hs hsM).trans ?_
  rw [div_le_one hs]; exact hsM

/-- The `L²` / `L¹` constant of the cutoff shell `R + d ≤ ‖x‖ ≤ R + 2d`, `d = (L - 2R)/8`:
`V^{1/2} (V^{1/2} + L^{3/2})`, `V` its volume. -/
def shellWaveConst (R L : ℝ) : ℝ :=
  (volume (cutoffShell R ((L - 2 * R) / 8))).toReal ^ (1 / 2 : ℝ) *
    ((volume (cutoffShell R ((L - 2 * R) / 8))).toReal ^ (1 / 2 : ℝ) + Real.sqrt (L ^ 3))

theorem shellWaveConst_nonneg (R L : ℝ) : 0 ≤ shellWaveConst R L := by
  unfold shellWaveConst; positivity

/-- The `L²(X)` constant: `|X|^{1/2} + L^{3/2}`. -/
def boxWaveConst (X : Set R3) (L : ℝ) : ℝ :=
  (volume X).toReal ^ (1 / 2 : ℝ) + Real.sqrt (L ^ 3)

theorem boxWaveConst_nonneg (X : Set R3) (L : ℝ) : 0 ≤ boxWaveConst X L := by
  unfold boxWaveConst; positivity

/-- The outer radius of the cutoff shell, `R' = R + 2d`, satisfies `2 R' < L`. -/
theorem two_mul_shellRadius_lt {R L : ℝ} (hRL : 2 * R < L) :
    2 * (R + 2 * ((L - 2 * R) / 8)) < L := by linarith

theorem cutoffShell_subset (R d : ℝ) :
    cutoffShell R d ⊆ Metric.closedBall (0 : R3) (R + 2 * d) := fun x hx => by
  rw [mem_closedBall_zero_iff]; exact hx.2

/-- **Shell mass growth.** For a CGO direction with `‖Im ζ‖ ≤ s + ‖ξ‖/2` and remainder `‖r‖ ≤ 1`,
`∫_shell ‖w‖ ≤ e^{R'(s + ‖ξ‖/2)} V_w`, `R' = R + 2d`. -/
theorem cgoShellMass_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    (ζf : R3 → ℝ → ComplexVec3)
    (hadm : ∀ (ξ : R3) (s : ℝ), 0 < s → FaddeevAdmissible (ζf ξ s) (cgoFrame ξ) s)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hRL : 2 * R < L) (ξ : R3) {s M : ℝ} (hs : 0 < s)
    (hη : ‖η‖ ≤ M) (hsM : L * k ^ 2 * M / Real.pi ≤ s) (hβ : ‖(ζf ξ s).im‖ ≤ s + ‖ξ‖ / 2) :
    cgoShellMass k hX η ζf hadm hL R ((L - 2 * R) / 8) ξ s ≤
      Real.exp ((R + 2 * ((L - 2 * R) / 8)) * (s + ‖ξ‖ / 2)) * shellWaveConst R L := by
  have hd := shellGap_pos hRL
  have hr := norm_cgoRemainderG_le_one (ζf ξ s) (cgoFrame ξ) k hX η (hadm ξ s hs) hL hη hsM
  simp only [cgoShellMass, hs, ↓reduceDIte]
  refine (integral_norm_cgoWaveR_le (measurableSet_cutoffShell R _) (cutoffShell_subset R _)
    (ζf ξ s) hL (two_mul_shellRadius_lt hRL) _).trans ?_
  have hexp : Real.exp (‖(ζf ξ s).im‖ * (R + 2 * ((L - 2 * R) / 8))) ≤
      Real.exp ((R + 2 * ((L - 2 * R) / 8)) * (s + ‖ξ‖ / 2)) := by
    rw [mul_comm]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hβ (by positivity))
  unfold shellWaveConst
  calc _ ≤ (volume (cutoffShell R ((L - 2 * R) / 8))).toReal ^ (1 / 2 : ℝ) *
        (Real.exp ((R + 2 * ((L - 2 * R) / 8)) * (s + ‖ξ‖ / 2)) *
        ((volume (cutoffShell R ((L - 2 * R) / 8))).toReal ^ (1 / 2 : ℝ) +
          Real.sqrt (L ^ 3) * 1)) := by gcongr
    _ = _ := by ring

/-- **`L²(X)` growth** of a CGO wave with `‖Im ζ‖ ≤ s + ‖ξ‖/2`, `‖r‖ ≤ 1`:
`‖w‖_{L²(X)} ≤ e^{R'(s + ‖ξ‖/2)} (|X|^{1/2} + L^{3/2})`. -/
theorem eLpNorm_cgoWaveR_X_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ζ : ComplexVec3) (ξ : R3)
    {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (r : L2Torus3) (hr : ‖r‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    (hβ : ‖ζ.im‖ ≤ s + ‖ξ‖ / 2) :
    (eLpNorm (cgoWaveR ζ (cgoFrame ξ) L r) 2 ((volume : Measure R3).restrict X)).toReal ≤
      Real.exp ((R + 2 * ((L - 2 * R) / 8)) * (s + ‖ξ‖ / 2)) * boxWaveConst X L := by
  have hd : 0 ≤ (L - 2 * R) / 8 := by linarith
  have hB := boxWaveConst_nonneg X L
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((eLpNorm_cgoWaveR_le hX hXsub ζ hL hRL r).trans (ENNReal.ofReal_le_ofReal ?_))
  have hexp : Real.exp (‖ζ.im‖ * R) ≤
      Real.exp ((R + 2 * ((L - 2 * R) / 8)) * (s + ‖ξ‖ / 2)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : ‖ζ.im‖ * R ≤ (s + ‖ξ‖ / 2) * R := mul_le_mul_of_nonneg_right hβ hR
    have h2 : (s + ‖ξ‖ / 2) * R ≤ (s + ‖ξ‖ / 2) * (R + 2 * ((L - 2 * R) / 8)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hsq : Real.sqrt (L ^ 3) * ‖r‖ ≤ Real.sqrt (L ^ 3) :=
    mul_le_of_le_one_right (Real.sqrt_nonneg _) hr
  unfold boxWaveConst
  gcongr

/-! ### Section 4: the composed dual Runge term has the shape `e^{c s} ω` -/

/-- One dual Runge step at the cut `K` with data level `ε` and source mass `c`:
`V_w (ε^{p(K)} (1 + c E(K)) P + e^{-πdK/2} c Q)`. -/
def cutTerm (k R d M₁ M₂ Vw c ε K : ℝ) : ℝ :=
  Vw * (ε ^ cutExponent k K * (1 + c * cutGrowth k R K) * shellP k d M₁ M₂ +
    Real.exp (-(Real.pi * d * K / 2)) * c * shellQ k d M₁ M₂)

/-- **The noisy modulus at fixed spectral cuts** `K₁` (inner step, data `ε`, mass `c₁`) and `K₂`
(outer step, mass `c₂`): `Ω = cutTerm(c₂, cutTerm(c₁, ε, K₁), K₂)`. No CGO parameter enters. -/
def composedModulus (k R d M₁ M₂ Vw c₁ c₂ ε K₁ K₂ : ℝ) : ℝ :=
  cutTerm k R d M₁ M₂ Vw c₂ (cutTerm k R d M₁ M₂ Vw c₁ ε K₁) K₂

theorem cutTerm_nonneg {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) (d : ℝ)
    {M₁ M₂ Vw c ε : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hVw : 0 ≤ Vw) (hc : 0 ≤ c)
    (hε : 0 ≤ ε) (K : ℝ) : 0 ≤ cutTerm k R d M₁ M₂ Vw c ε K := by
  have := shellP_nonneg hk d hM₁ hM₂
  have := shellQ_nonneg hk d hM₁ hM₂
  have := one_le_cutGrowth hk hR K
  have := Real.rpow_nonneg hε (cutExponent k K)
  unfold cutTerm; positivity

theorem cutTerm_mono {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) (d : ℝ)
    {M₁ M₂ Vw c c' ε ε' : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hVw : 0 ≤ Vw) (hc : 0 ≤ c)
    (hcc : c ≤ c') (hε : 0 ≤ ε) (hεε : ε ≤ ε') {K : ℝ} (hK : k / Real.pi ≤ K) :
    cutTerm k R d M₁ M₂ Vw c ε K ≤ cutTerm k R d M₁ M₂ Vw c' ε' K := by
  have := shellP_nonneg hk d hM₁ hM₂
  have := shellQ_nonneg hk d hM₁ hM₂
  have := one_le_cutGrowth hk hR K
  obtain ⟨hp, -⟩ := cutExponent_spec hk hK
  have := Real.rpow_nonneg (hε.trans hεε) (cutExponent k K)
  unfold cutTerm
  gcongr

/-- **The two dual Runge steps, abstractly.** If the shell masses are `≤ Γ V_w` (`Γ ≥ 1`) and the
outer source mass is `≤ Γ c₂`, the composed modulus is `≤ Γ³ Ω(ε, K₁, K₂)`. -/
theorem dualRungeModulus_comp_le {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) (d : ℝ)
    {M₁ M₂ Vw Γ Cw₁ Cw₂ c₁ c₂ S₂ ε K₁ K₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hVw : 0 ≤ Vw)
    (hΓ1 : 1 ≤ Γ) (hCw₁0 : 0 ≤ Cw₁) (hCw₁ : Cw₁ ≤ Γ * Vw) (hCw₂0 : 0 ≤ Cw₂)
    (hCw₂ : Cw₂ ≤ Γ * Vw) (hc₁ : 0 ≤ c₁) (hS₂0 : 0 ≤ S₂) (hS₂ : S₂ ≤ Γ * c₂)
    (hK₁ : k / Real.pi ≤ K₁) (hK₂ : k / Real.pi ≤ K₂) :
    dualRungeModulus k R d M₁ M₂ S₂ Cw₂ (dualRungeModulus k R d M₁ M₂ c₁ Cw₁ ε) ≤
      Γ ^ 3 * composedModulus k R d M₁ M₂ Vw c₁ c₂ |ε| K₁ K₂ := by
  have hΓ0 : 0 ≤ Γ := by linarith
  have hc₂ : 0 ≤ c₂ := by
    by_contra h
    have : Γ * c₂ < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  have hP0 := shellP_nonneg hk d hM₁ hM₂
  have hQ0 := shellQ_nonneg hk d hM₁ hM₂
  obtain ⟨hp₂0, hp₂1⟩ := cutExponent_spec hk hK₂
  have hE₂ := one_le_cutGrowth hk hR K₂
  obtain ⟨Φ₁, hΦ₁d⟩ : ∃ Φ : ℝ, Φ = dualRungeModulus k R d M₁ M₂ c₁ Cw₁ ε := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = cutTerm k R d M₁ M₂ Vw c₁ |ε| K₁ := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := hY ▸ cutTerm_nonneg hk hR d hM₁ hM₂ hVw hc₁ (abs_nonneg ε) K₁
  have hΦ₁0 : 0 ≤ Φ₁ := by
    rw [hΦ₁d]; exact dualRungeModulus_nonneg hk R d hM₁ hM₂ hc₁ hCw₁0 ε
  have hΦ₁ : Φ₁ ≤ Γ * Y := by
    have h1 := dualRungeTerm_le_explicit hk R d hM₁ hM₂ hc₁ hCw₁0 (abs_nonneg ε) hK₁
    have hB : 0 ≤ |ε| ^ cutExponent k K₁ * (1 + c₁ * cutGrowth k R K₁) * shellP k d M₁ M₂ +
        Real.exp (-(Real.pi * d * K₁ / 2)) * c₁ * shellQ k d M₁ M₂ := by
      have := Real.rpow_nonneg (abs_nonneg ε) (cutExponent k K₁)
      have := one_le_cutGrowth hk hR K₁
      positivity
    calc Φ₁ ≤ dualRungeTerm k R d M₁ M₂ c₁ Cw₁ |ε| K₁ := by
          rw [hΦ₁d]; exact dualRungeModulus_le hk R d hM₁ hM₂ hc₁ hCw₁0 ε hK₁
      _ ≤ _ := h1
      _ ≤ Γ * Vw * (|ε| ^ cutExponent k K₁ * (1 + c₁ * cutGrowth k R K₁) * shellP k d M₁ M₂ +
          Real.exp (-(Real.pi * d * K₁ / 2)) * c₁ * shellQ k d M₁ M₂) :=
          mul_le_mul_of_nonneg_right hCw₁ hB
      _ = Γ * Y := by rw [hY, cutTerm]; ring
  have hpow : Φ₁ ^ cutExponent k K₂ ≤ Γ * Y ^ cutExponent k K₂ := by
    calc Φ₁ ^ cutExponent k K₂ ≤ (Γ * Y) ^ cutExponent k K₂ :=
          Real.rpow_le_rpow hΦ₁0 hΦ₁ hp₂0.le
      _ = Γ ^ cutExponent k K₂ * Y ^ cutExponent k K₂ := Real.mul_rpow hΓ0 hY0
      _ ≤ Γ * Y ^ cutExponent k K₂ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hY0 _)
          calc Γ ^ cutExponent k K₂ ≤ Γ ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hΓ1 hp₂1
            _ = Γ := Real.rpow_one Γ
  obtain ⟨t₂, ht₂⟩ : ∃ t : ℝ, t = Real.exp (-(Real.pi * d * K₂ / 2)) := ⟨_, rfl⟩
  have ht₂0 : 0 ≤ t₂ := ht₂ ▸ (Real.exp_pos _).le
  obtain ⟨E₂, hE₂d⟩ : ∃ E : ℝ, E = cutGrowth k R K₂ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = shellP k d M₁ M₂ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = shellQ k d M₁ M₂ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Y ^ cutExponent k K₂ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ Real.rpow_nonneg hY0 _
  rw [← ha] at hpow
  rw [← hP] at hP0
  rw [← hQ] at hQ0
  rw [← hE₂d] at hE₂
  have hE₂0 : 0 ≤ E₂ := by linarith
  have hfin : composedModulus k R d M₁ M₂ Vw c₁ c₂ |ε| K₁ K₂ =
      Vw * (a * (1 + c₂ * E₂) * P + t₂ * c₂ * Q) := by
    rw [composedModulus, cutTerm, ← hY, ← ha, ← hE₂d, ← hP, ← hQ, ← ht₂]
  have h2 := dualRungeTerm_le_explicit hk R d hM₁ hM₂ hS₂0 hCw₂0 (abs_nonneg Φ₁) hK₂
  rw [abs_of_nonneg hΦ₁0, ← hP, ← hQ, ← ht₂, ← hE₂d] at h2
  rw [hfin, ← hΦ₁d]
  have hΓ23 : Γ ^ 2 ≤ Γ ^ 3 := pow_le_pow_right₀ hΓ1 (by norm_num)
  calc dualRungeModulus k R d M₁ M₂ S₂ Cw₂ Φ₁ ≤ dualRungeTerm k R d M₁ M₂ S₂ Cw₂ |Φ₁| K₂ :=
        dualRungeModulus_le hk R d hM₁ hM₂ hS₂0 hCw₂0 Φ₁ hK₂
    _ = dualRungeTerm k R d M₁ M₂ S₂ Cw₂ Φ₁ K₂ := by rw [abs_of_nonneg hΦ₁0]
    _ ≤ Cw₂ * (Φ₁ ^ cutExponent k K₂ * (1 + S₂ * E₂) * P + t₂ * S₂ * Q) := h2
    _ ≤ (Γ * Vw) * ((Γ * a) * (1 + (Γ * c₂) * E₂) * P + t₂ * (Γ * c₂) * Q) := by gcongr
    _ ≤ Γ ^ 3 * (Vw * (a * (1 + c₂ * E₂) * P + t₂ * c₂ * Q)) := by
        have key : Γ ^ 3 * (Vw * (a * (1 + c₂ * E₂) * P + t₂ * c₂ * Q)) -
            (Γ * Vw) * ((Γ * a) * (1 + (Γ * c₂) * E₂) * P + t₂ * (Γ * c₂) * Q) =
            Vw * (Γ ^ 3 - Γ ^ 2) * (a * P + t₂ * c₂ * Q) := by ring
        have : 0 ≤ Vw * (Γ ^ 3 - Γ ^ 2) * (a * P + t₂ * c₂ * Q) := by
          have : 0 ≤ Γ ^ 3 - Γ ^ 2 := by linarith
          positivity
        linarith

/-- **Rung R4b: the composed noisy dual Runge term has the shape `e^{c s} ω`.** For bounded
contrasts `‖ηⱼ‖ ≤ M`, `s ≥ L k² M / π`, and any spectral cuts `K₁, K₂ ≥ k/π`, the composed modulus
of `NoisyPlaneWaveStability3D` (inner step: `η₁`, `ζ₂`, data `ε`, mass `G₁`; outer step: `η₂`,
`-ζ₁`, mass `‖η₁ - η₂‖ ‖w₁‖_{L²(X)}`) satisfies
`Φ₂(Φ₁(ε, G₁), ‖f‖ ‖w₁‖) ≤ e^{3R's} · (e^{3R'‖ξ‖/2} Ω(ε, K₁, K₂))`, `R' = R + 2d`. -/
theorem composed_noisyDualRungeModulus_le {k : ℝ} (hk : 0 < k) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : LInfR3 X) {M : ℝ} (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) {L : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (ε G₁ : ℝ) (ξ : R3) {s : ℝ} (hs : 0 < s)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {K₁ K₂ : ℝ} (hK₁ : k / Real.pi ≤ K₁)
    (hK₂ : k / Real.pi ≤ K₂) :
    noisyDualRungeModulus k hX hR hXsub η₂ (fun ξ s => cgoVec1Neg ξ k s)
        (fun ξ _ hs => admissible_cgoVec1Neg ξ k hs) hL hRL ξ s
        (noisyDualRungeModulus k hX hR hXsub η₁ (fun ξ s => cgoVec2 ξ k s)
          (fun ξ _ hs => admissible_cgoVec2 ξ k hs) hL hRL ξ s ε G₁)
        (‖η₁ - η₂‖ * (eLpNorm (cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L
          (cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η₁ (admissible_cgoVec2 ξ k hs) hL))
            2 ((volume : Measure R3).restrict X)).toReal) ≤
      Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * s) *
        (Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * (‖ξ‖ / 2)) *
          composedModulus k R ((L - 2 * R) / 8) (shellM₁ hR (shellGap_pos hRL))
            (shellM₂ hR (shellGap_pos hRL)) (shellWaveConst R L)
            (sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) * |G₁|)
            (sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) *
              (‖η₁ - η₂‖ * boxWaveConst X L)) |ε| K₁ K₂) := by
  have hd := shellGap_pos hRL
  have hm₁ : 0 ≤ shellM₁ hR hd := (norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0)
  have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  have hΓ1 : 1 ≤ Real.exp ((R + 2 * ((L - 2 * R) / 8)) * (s + ‖ξ‖ / 2)) :=
    Real.one_le_exp (by positivity)
  have hb₂ : ‖(cgoVec2 ξ k s).im‖ ≤ s + ‖ξ‖ / 2 := by
    rw [norm_im_cgoVec2]; exact cgoBeta_le_add ξ hs.le
  have hb₁ : ‖(cgoVec1Neg ξ k s).im‖ ≤ s + ‖ξ‖ / 2 := by
    rw [norm_im_cgoVec1Neg]; exact cgoBeta_le_add ξ hs.le
  have hN := eLpNorm_cgoWaveR_X_le hX hR.le hXsub _ ξ hL hRL _
      (norm_cgoRemainderG_le_one _ _ k hX η₁ (admissible_cgoVec2 ξ k hs) hL hM₁ hsM) hs.le hb₂
  have hCS₂0 := sourceMassConst_nonneg k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)
  have hS₂ : sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) *
      |‖η₁ - η₂‖ * (eLpNorm (cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L
          (cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η₁ (admissible_cgoVec2 ξ k hs) hL))
            2 ((volume : Measure R3).restrict X)).toReal| ≤
      Real.exp ((R + 2 * ((L - 2 * R) / 8)) * (s + ‖ξ‖ / 2)) *
        (sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) *
          (‖η₁ - η₂‖ * boxWaveConst X L)) := by
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)]
    have := mul_le_mul_of_nonneg_left hN (norm_nonneg (η₁ - η₂))
    have := mul_le_mul_of_nonneg_left this hCS₂0
    linarith
  have hC₁ := cgoShellMass_le k hX η₁ (fun ξ s => cgoVec2 ξ k s)
    (fun ξ _ hs => admissible_cgoVec2 ξ k hs) hL hR hRL ξ hs hM₁ hsM hb₂
  have hC₂ := cgoShellMass_le k hX η₂ (fun ξ s => cgoVec1Neg ξ k s)
    (fun ξ _ hs => admissible_cgoVec1Neg ξ k hs) hL hR hRL ξ hs hM₂ hsM hb₁
  have hC₁0 := cgoShellMass_nonneg k hX η₁ (fun ξ s => cgoVec2 ξ k s)
    (fun ξ _ hs => admissible_cgoVec2 ξ k hs) hL R ((L - 2 * R) / 8) ξ s
  have hC₂0 := cgoShellMass_nonneg k hX η₂ (fun ξ s => cgoVec1Neg ξ k s)
    (fun ξ _ hs => admissible_cgoVec1Neg ξ k hs) hL R ((L - 2 * R) / 8) ξ s
  have hc₁ := mul_nonneg (sourceMassConst_nonneg k hX hR hXsub
    (lInfToSupportedL2 hX hR hXsub η₁)) (abs_nonneg G₁)
  have hS₂0 := mul_nonneg hCS₂0 (abs_nonneg (‖η₁ - η₂‖ * (eLpNorm (cgoWaveR (cgoVec2 ξ k s)
    (cgoFrame ξ) L (cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η₁ (admissible_cgoVec2 ξ k hs)
      hL)) 2 ((volume : Measure R3).restrict X)).toReal))
  have h := dualRungeModulus_comp_le hk hR.le ((L - 2 * R) / 8) hm₁ hm₂
    (shellWaveConst_nonneg R L) hΓ1 hC₁0 hC₁ hC₂0 hC₂ hc₁ hS₂0 hS₂ (ε := ε) hK₁ hK₂
  have hΓ3 : Real.exp ((R + 2 * ((L - 2 * R) / 8)) * (s + ‖ξ‖ / 2)) ^ 3 =
      Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * s) *
        Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * (‖ξ‖ / 2)) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hΓ3, mul_assoc] at h
  exact h

/-! ### Section 5: the modulus tends to `0` along suitable cuts -/

theorem composedModulus_nonneg {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) (d : ℝ)
    {M₁ M₂ Vw c₁ c₂ ε : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hVw : 0 ≤ Vw) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hε : 0 ≤ ε) (K₁ K₂ : ℝ) :
    0 ≤ composedModulus k R d M₁ M₂ Vw c₁ c₂ ε K₁ K₂ :=
  cutTerm_nonneg hk hR d hM₁ hM₂ hVw hc₂ (cutTerm_nonneg hk hR d hM₁ hM₂ hVw hc₁ hε K₁) K₂

/-- The modulus is monotone in the data level and in both source masses. -/
theorem composedModulus_mono {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) (d : ℝ)
    {M₁ M₂ Vw c₁ c₁' c₂ c₂' ε ε' : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hVw : 0 ≤ Vw)
    (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ c₁') (hc₂ : 0 ≤ c₂) (hc₂' : c₂ ≤ c₂') (hε : 0 ≤ ε)
    (hεε' : ε ≤ ε') {K₁ K₂ : ℝ} (hK₁ : k / Real.pi ≤ K₁) (hK₂ : k / Real.pi ≤ K₂) :
    composedModulus k R d M₁ M₂ Vw c₁ c₂ ε K₁ K₂ ≤
      composedModulus k R d M₁ M₂ Vw c₁' c₂' ε' K₁ K₂ :=
  cutTerm_mono hk hR d hM₁ hM₂ hVw hc₂ hc₂' (cutTerm_nonneg hk hR d hM₁ hM₂ hVw hc₁ hε K₁)
    (cutTerm_mono hk hR d hM₁ hM₂ hVw hc₁ hc₁' hε hεε' hK₁) hK₂

/-- The tail `e^{-πdK/2} C` is below any `b > 0` for some cut `K ≥ k/π`. -/
theorem exists_cut_tail_lt {k d C b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    ∃ K, k / Real.pi ≤ K ∧ Real.exp (-(Real.pi * d * K / 2)) * C < b := by
  have hlin : Tendsto (fun K : ℝ => -(Real.pi * d * K / 2)) atTop atBot := by
    have h : Tendsto (fun K : ℝ => Real.pi * d / 2 * K) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    exact (tendsto_neg_atTop_atBot.comp h).congr fun K => by simp only [Function.comp]; ring
  have htail : Tendsto (fun K : ℝ => Real.exp (-(Real.pi * d * K / 2)) * C) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hlin).mul_const C
  obtain ⟨K, hKb, hK⟩ := ((htail.eventually (gt_mem_nhds hb)).and
    (eventually_ge_atTop (k / Real.pi))).exists
  exact ⟨K, hK, hKb⟩

/-- `C y^p < b` for all small `y ≥ 0` (`p > 0`). -/
theorem exists_rpow_lt {C p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    ∃ y₀ > 0, ∀ y, 0 ≤ y → y < y₀ → C * y ^ p < b := by
  have hc : ContinuousAt (fun y : ℝ => C * y ^ p) 0 :=
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).const_mul C
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc b hb
  refine ⟨δ, hδ, fun y hy hyδ => ?_⟩
  have := h (x := y) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hy]; exact hyδ)
  rw [Real.dist_eq, Real.zero_rpow hp.ne', mul_zero, sub_zero] at this
  exact (le_abs_self _).trans_lt this

/-- **The modulus can be made small.** For every `b > 0` there are cuts `K₁, K₂ ≥ k/π` and a
data level `δ₀ > 0` with `Ω(ε, K₁, K₂) < b` for `0 ≤ ε < δ₀`. (Choose `K₂` for the outer tail,
then the inner level `y₀`, then `K₁` for the inner tail, then `δ₀`.) -/
theorem exists_cuts_composedModulus_lt {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) {d : ℝ}
    (hd : 0 < d) {M₁ M₂ Vw c₁ c₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hVw : 0 ≤ Vw)
    (hc₁ : 0 ≤ c₁) {b : ℝ} (hb : 0 < b) :
    ∃ K₁ K₂, k / Real.pi ≤ K₁ ∧ k / Real.pi ≤ K₂ ∧ ∃ δ₀ > 0, ∀ ε, 0 ≤ ε → ε < δ₀ →
      composedModulus k R d M₁ M₂ Vw c₁ c₂ ε K₁ K₂ < b := by
  have hP := shellP_nonneg hk d hM₁ hM₂
  have hQ := shellQ_nonneg hk d hM₁ hM₂
  obtain ⟨K₂, hK₂, ht₂⟩ := exists_cut_tail_lt (k := k) (C := Vw * c₂ * shellQ k d M₁ M₂) hd
    (half_pos hb)
  obtain ⟨hp₂, -⟩ := cutExponent_spec hk hK₂
  obtain ⟨y₀, hy₀, hy⟩ := exists_rpow_lt (C := Vw * ((1 + c₂ * cutGrowth k R K₂) *
    shellP k d M₁ M₂)) hp₂ (half_pos hb)
  obtain ⟨K₁, hK₁, ht₁⟩ := exists_cut_tail_lt (k := k) (C := Vw * c₁ * shellQ k d M₁ M₂) hd
    (half_pos hy₀)
  obtain ⟨hp₁, -⟩ := cutExponent_spec hk hK₁
  obtain ⟨δ₀, hδ₀, hδ⟩ := exists_rpow_lt (C := Vw * ((1 + c₁ * cutGrowth k R K₁) *
    shellP k d M₁ M₂)) hp₁ (half_pos hy₀)
  refine ⟨K₁, K₂, hK₁, hK₂, δ₀, hδ₀, fun ε hε hεδ => ?_⟩
  have := one_le_cutGrowth hk hR K₁
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Vw * (ε ^ cutExponent k K₁ * (1 + c₁ * cutGrowth k R K₁) *
      shellP k d M₁ M₂ + Real.exp (-(Real.pi * d * K₁ / 2)) * c₁ * shellQ k d M₁ M₂) :=
    ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hYlt : Y < y₀ := by
    have h1 := hδ ε hε hεδ
    have heq : Y = Vw * ((1 + c₁ * cutGrowth k R K₁) * shellP k d M₁ M₂) *
        ε ^ cutExponent k K₁ +
        Real.exp (-(Real.pi * d * K₁ / 2)) * (Vw * c₁ * shellQ k d M₁ M₂) := by
      rw [hY]; ring
    linarith
  have h2 := hy Y hY0 hYlt
  have heq : composedModulus k R d M₁ M₂ Vw c₁ c₂ ε K₁ K₂ =
      Vw * ((1 + c₂ * cutGrowth k R K₂) * shellP k d M₁ M₂) * Y ^ cutExponent k K₂ +
        Real.exp (-(Real.pi * d * K₂ / 2)) * (Vw * c₂ * shellQ k d M₁ M₂) := by
    rw [composedModulus, cutTerm, cutTerm, ← hY]; ring
  linarith

/-! ### Section 6: logarithmic `L²` stability with the dual Runge term discharged -/

/-- **Rung R4b: logarithmic `L²` stability from noisy plane-wave far fields, no modulus
hypothesis (3D, passive media).** The hypothesis `hmod` of
`NoisyPlaneWaveLogRate3D.norm_sub_le_log_of_noisy_farField_passive` is discharged by the explicit
moduli of `NoisyDualRunge3D` at fixed cuts `K₁, K₂ ≥ k/π`, with `A = 1`, `c = 3R'`
(`R' = R + 2d`, `d = (L - 2R)/8`). The contrasts enter only through upper bounds: source-mass
constants `≤ Cs`, `‖(1 - G η₂)⁻¹‖ ≤ Λ`, `‖η₁ - η₂‖_{L²(X)} ≤ F₂`, `‖ηⱼ‖ ≤ M`. Whenever
`e^{3R'πρ} Ω̄(4πδ/k², K₁, K₂) ≤ ω` (`ρ = log(1/ω)^{2/(2α+3)}`, `ω` small as in R4a),
`‖1_X (η₁ - η₂)‖_{L²} ≤ (√(4π/3)(1 + 2c · 6L³M(Lk²M/π)) + S_H) (log(1/ω))^{-2α/(2α+3)}`. -/
theorem norm_sub_le_log_of_noisy_farField_fixedCuts {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : LInfR3 X)
    (hp₁ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im)
    (hp₂ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im) {M : ℝ}
    (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) {δ : ℝ}
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ)
    {L : ℝ} (hRL : 2 * R < L) {Cs Λ F₂ : ℝ}
    (hCS₁ : sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) ≤ Cs)
    (hCS₂ : sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ≤ Cs)
    (hΛ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ)
    (hF₂ : (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
      ((volume : Measure R3).restrict X)).toReal ≤ F₂)
    {K₁ K₂ : ℝ} (hK₁ : k / Real.pi ≤ K₁) (hK₂ : k / Real.pi ≤ K₂)
    {ω α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hωs : ω ≤ Real.exp (-(2 * (3 * (R + 2 * ((L - 2 * R) / 8))) *
      (L * k ^ 2 * M / Real.pi))))
    (hΩ : Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) *
        (Real.pi * ((Real.log (1 / ω))⁻¹) ^ (-(2 / (2 * α + 3))))) *
      composedModulus k R ((L - 2 * R) / 8) (shellM₁ hR (shellGap_pos hRL))
        (shellM₂ hR (shellGap_pos hRL)) (shellWaveConst R L) (Cs * (Λ * F₂))
        (Cs * (2 * M * boxWaveConst X L)) |4 * Real.pi * δ / k ^ 2| K₁ K₂ ≤ ω)
    (hsob_int : Integrable
      (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      (Real.sqrt (4 * Real.pi / 3) *
          (1 + 2 * (3 * (R + 2 * ((L - 2 * R) / 8))) *
            (6 * L ^ 3 * M * (L * k ^ 2 * M / Real.pi))) + S_H) *
        ((Real.log (1 / ω))⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hL : 0 < L := by linarith
  have hd := shellGap_pos hRL
  have hc : 0 < 3 * (R + 2 * ((L - 2 * R) / 8)) := by positivity
  have hΦ₁ := noisyDualRunge hk hR hXsub η₁
    (PlaneWaveUniquenessPassive3D.isUnit_of_passive hk hX hR hXsub η₁ hp₁)
    (fun ξ s => cgoVec2 ξ k s) (fun ξ s => cdot_cgoVec2_self ξ k s)
    (fun ξ _ hs => admissible_cgoVec2 ξ k hs) hL hRL
  have hΦ₂ := noisyDualRunge hk hR hXsub η₂
    (PlaneWaveUniquenessPassive3D.isUnit_of_passive hk hX hR hXsub η₂ hp₂)
    (fun ξ s => cgoVec1Neg ξ k s) (fun ξ s => cdot_cgoVec1Neg_self ξ k s)
    (fun ξ _ hs => admissible_cgoVec1Neg ξ k hs) hL hRL
  have hm₁ : 0 ≤ shellM₁ hR hd := (norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0)
  have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  have hCS₁0 := sourceMassConst_nonneg k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)
  have hCS₂0 := sourceMassConst_nonneg k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)
  have hF0 : 0 ≤ (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
      ((volume : Measure R3).restrict X)).toReal := ENNReal.toReal_nonneg
  have hVX := boxWaveConst_nonneg X L
  have hfM : ‖η₁ - η₂‖ ≤ 2 * M := (norm_sub_le η₁ η₂).trans (by linarith)
  have hc₁ : sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) *
      |‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ *
        (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
          ((volume : Measure R3).restrict X)).toReal| ≤ Cs * (Λ * F₂) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul hCS₁ (mul_le_mul hΛ hF₂ hF0 ((norm_nonneg _).trans hΛ)) (by positivity)
      (hCS₁0.trans hCS₁)
  have hc₂ : sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) *
      (‖η₁ - η₂‖ * boxWaveConst X L) ≤ Cs * (2 * M * boxWaveConst X L) :=
    mul_le_mul hCS₂ (mul_le_mul_of_nonneg_right hfM hVX) (by positivity) (hCS₂0.trans hCS₂)
  refine norm_sub_le_log_of_noisy_farField_passive hk hX hR hXsub η₁ η₂ hp₁ hp₂ hM₁ hM₂ hdata
    hRL hΦ₁ hΦ₂ zero_le_one hc hα hSH hω0 hω1 hωs ?_ hsob_int hsob_le
  intro ξ s hs hsM hξ
  refine (composed_noisyDualRungeModulus_le hk hR hXsub η₁ η₂ hM₁ hM₂ hL hRL _ _ ξ hs hsM
    hK₁ hK₂).trans ?_
  have hmono := composedModulus_mono hk hR.le ((L - 2 * R) / 8) hm₁ hm₂
    (shellWaveConst_nonneg R L) (c₁ := sourceMassConst k hX hR hXsub
      (lInfToSupportedL2 hX hR hXsub η₁) *
      |‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ *
        (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2 ((volume : Measure R3).restrict X)).toReal|)
    (c₂ := sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) *
      (‖η₁ - η₂‖ * boxWaveConst X L)) (by positivity) hc₁ (by positivity) hc₂ (abs_nonneg _)
    (le_refl |4 * Real.pi * δ / k ^ 2|) hK₁ hK₂
  have hΩ0 := composedModulus_nonneg hk hR.le ((L - 2 * R) / 8) hm₁ hm₂
    (shellWaveConst_nonneg R L) (c₁ := sourceMassConst k hX hR hXsub
      (lInfToSupportedL2 hX hR hXsub η₁) *
      |‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ *
        (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2 ((volume : Measure R3).restrict X)).toReal|)
    (c₂ := sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) *
      (‖η₁ - η₂‖ * boxWaveConst X L)) (by positivity) (by positivity)
    (abs_nonneg (4 * Real.pi * δ / k ^ 2)) K₁ K₂
  have hξ' : 3 * (R + 2 * ((L - 2 * R) / 8)) * (‖ξ‖ / 2) ≤ 3 * (R + 2 * ((L - 2 * R) / 8)) *
      (Real.pi * ((Real.log (1 / ω))⁻¹) ^ (-(2 / (2 * α + 3)))) :=
    mul_le_mul_of_nonneg_left (by linarith) hc.le
  rw [one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc _ ≤ Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) *
        (Real.pi * ((Real.log (1 / ω))⁻¹) ^ (-(2 / (2 * α + 3))))) *
      composedModulus k R ((L - 2 * R) / 8) (shellM₁ hR (shellGap_pos hRL))
        (shellM₂ hR (shellGap_pos hRL)) (shellWaveConst R L) (Cs * (Λ * F₂))
        (Cs * (2 * M * boxWaveConst X L)) |4 * Real.pi * δ / k ^ 2| K₁ K₂ :=
        mul_le_mul (Real.exp_le_exp.2 hξ') hmono hΩ0 (Real.exp_pos _).le
    _ ≤ ω := hΩ

/-- **Choice of the parameters for a target accuracy `t`** (no contrast enters): cuts `K₁, K₂`,
a level `ω` meeting the side conditions of `norm_sub_le_log_of_noisy_farField_fixedCuts` with
`C (log 1/ω)^{-2α/(2α+3)} ≤ t`, and a data level `δ₀ > 0` below which the modulus condition
holds. -/
theorem exists_noisy_parameters {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {L : ℝ}
    (hRL : 2 * R < L) {M Vw c₁ c₂ α C : ℝ} (hVw : 0 ≤ Vw) (hc₁ : 0 ≤ c₁) (hα : 0 < α) {t : ℝ}
    (ht : 0 < t) :
    ∃ K₁ K₂ ω δ₀ : ℝ, k / Real.pi ≤ K₁ ∧ k / Real.pi ≤ K₂ ∧ 0 < ω ∧ ω < 1 ∧
      ω ≤ Real.exp (-(2 * (3 * (R + 2 * ((L - 2 * R) / 8))) * (L * k ^ 2 * M / Real.pi))) ∧
      C * ((Real.log (1 / ω))⁻¹) ^ (2 * α / (2 * α + 3)) ≤ t ∧ 0 < δ₀ ∧
      ∀ δ : ℝ, 0 ≤ δ → δ < δ₀ →
        Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) *
            (Real.pi * ((Real.log (1 / ω))⁻¹) ^ (-(2 / (2 * α + 3))))) *
          composedModulus k R ((L - 2 * R) / 8) (shellM₁ hR (shellGap_pos hRL))
            (shellM₂ hR (shellGap_pos hRL)) Vw c₁ c₂ |4 * Real.pi * δ / k ^ 2| K₁ K₂ ≤ ω := by
  have hd := shellGap_pos hRL
  obtain ⟨c, hcd⟩ : ∃ c, c = 3 * (R + 2 * ((L - 2 * R) / 8)) := ⟨_, rfl⟩
  have hθ : 0 < 2 * α / (2 * α + 3) := by positivity
  have hpow : Tendsto (fun T : ℝ => C * T ^ (-(2 * α / (2 * α + 3)))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hθ).const_mul C
  obtain ⟨T, ⟨hTt, hTs⟩, hT1⟩ := (((hpow.eventually (gt_mem_nhds ht)).and
    (eventually_ge_atTop (2 * c * (L * k ^ 2 * M / Real.pi)))).and
    (eventually_ge_atTop 1)).exists
  have hT0 : 0 < T := by linarith
  have hlogT : Real.log (1 / Real.exp (-T)) = T := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  obtain ⟨b, hbd⟩ : ∃ b, b = Real.exp (-T) *
      Real.exp (-(c * (Real.pi * (T⁻¹) ^ (-(2 / (2 * α + 3)))))) := ⟨_, rfl⟩
  have hb : 0 < b := by rw [hbd]; positivity
  have hm₁ : 0 ≤ shellM₁ hR hd := (norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0)
  have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  obtain ⟨K₁, K₂, hK₁, hK₂, ε₀, hε₀, hsmall⟩ := exists_cuts_composedModulus_lt hk hR.le hd
    hm₁ hm₂ hVw (c₂ := c₂) hc₁ hb
  refine ⟨K₁, K₂, Real.exp (-T), ε₀ * k ^ 2 / (4 * Real.pi), hK₁, hK₂, Real.exp_pos _,
    Real.exp_lt_one_iff.2 (by linarith), by rw [← hcd]; exact Real.exp_le_exp.2 (by linarith),
    ?_, by positivity, ?_⟩
  · rw [hlogT, Real.inv_rpow hT0.le, ← Real.rpow_neg hT0.le]; exact hTt.le
  · intro δ hδ hδ₀
    have hε : |4 * Real.pi * δ / k ^ 2| < ε₀ := by
      rw [abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at hδ₀
      linarith
    have hΩ := hsmall _ (abs_nonneg _) hε
    rw [hlogT, ← hcd]
    refine le_of_lt ?_
    calc _ < Real.exp (c * (Real.pi * (T⁻¹) ^ (-(2 / (2 * α + 3))))) * b :=
          mul_lt_mul_of_pos_left hΩ (Real.exp_pos _)
      _ = Real.exp (-T) := by
          rw [hbd, ← mul_assoc, mul_comm (Real.exp _) (Real.exp (-T)), mul_assoc,
            ← Real.exp_add]
          simp

/-- **Uniform noisy stability (qualitative form).** On the a priori class of passive contrasts
with `‖ηⱼ‖ ≤ M`, source-mass constants `≤ Cs`, `‖(1 - G η₂)⁻¹‖ ≤ Λ`, `‖η₁ - η₂‖_{L²(X)} ≤ F₂`
and Sobolev bound `S_H`, for every `t > 0` there is a data level `δ₀ > 0`, depending only on
`k, R, L, |X|, M, Cs, Λ, F₂, α, S_H` and `t`, such that far fields within `δ < δ₀` give
`‖1_X (η₁ - η₂)‖_{L²} ≤ t`. -/
theorem exists_noisy_farField_stability {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {L : ℝ} (hRL : 2 * R < L) {M Cs Λ F₂ α S_H : ℝ} (hCs : 0 ≤ Cs) (hΛ : 0 ≤ Λ)
    (hF₂ : 0 ≤ F₂) (hα : 0 < α) (hSH : 0 ≤ S_H) {t : ℝ} (ht : 0 < t) :
    ∃ δ₀ > 0, ∀ η₁ η₂ : LInfR3 X,
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im) →
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im) →
      ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) ≤ Cs →
      sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ≤ Cs →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
        ((volume : Measure R3).restrict X)).toReal ≤ F₂ →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 ≤ δ → δ < δ₀ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤ t := by
  obtain ⟨K₁, K₂, ω, δ₀, hK₁, hK₂, hω0, hω1, hωs, hωt, hδ₀, hmod⟩ :=
    exists_noisy_parameters hk hR hRL (M := M) (shellWaveConst_nonneg R L)
      (c₁ := Cs * (Λ * F₂)) (c₂ := Cs * (2 * M * boxWaveConst X L))
      (C := Real.sqrt (4 * Real.pi / 3) * (1 + 2 * (3 * (R + 2 * ((L - 2 * R) / 8))) *
        (6 * L ^ 3 * M * (L * k ^ 2 * M / Real.pi))) + S_H)
      (by positivity) hα ht
  refine ⟨δ₀, hδ₀, ?_⟩
  intro η₁ η₂ hp₁ hp₂ hM₁ hM₂ hCS₁ hCS₂ hΛ₂ hF hsob_int hsob_le δ hδ hδδ hdata
  exact (norm_sub_le_log_of_noisy_farField_fixedCuts hk hX hR hXsub η₁ η₂ hp₁ hp₂ hM₁ hM₂ hdata
    hRL hCS₁ hCS₂ hΛ₂ hF hK₁ hK₂ hα hSH hω0 hω1 hωs (hmod δ hδ hδδ) hsob_int hsob_le).trans hωt

end MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D
