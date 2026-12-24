/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField

/-!
# Gradient of a Helmholtz volume potential from noisy far-field data

Second half of rung R2c-2c of the far-to-near-field estimate in the noisy diffraction tomography
line. Rung R2c-2b + the rotation half of R2c-2c (`HelmholtzSpectralFactorFarField`) bound the
volume potential `W(x) = ∫ G_k(x - y) f(y) dy` at every `|x| ≥ R + d` from far-field data. The
cutoff commutator of rung R3 also needs `∇W`; this file bounds it at the same points.

Above the support of `f` (`x₃ ≥ a + d`) the potential is the Weyl integral (rung R2c-1)

  `W(x) = ∫_{ℝ²} f̂(ξ)/(2t(ξ)) · e^{ℓ_ξ(x)} dξ`,   `ℓ_ξ(v) = 2πi⟨ξ, v'⟩ - v₃ t(ξ)`,

with `ℓ_ξ` real-linear in `v`, so differentiating under the integral sign gives
`DW(x) = ∫ f̂(ξ)/(2t(ξ)) e^{ℓ_ξ(x)} ℓ_ξ dξ`. Since `‖ℓ_ξ‖ ≤ 2π|ξ| + |t(ξ)| ≤ 4π|ξ| + k`, the
dominating function of R2c-1 is multiplied by the weight `4π|ξ| + k`. This weight is absorbed by
halving the height (`weight_mul_helmholtzBoundRadial_le`):

  `(4πr + k) B_s(r) ≤ (5k + 8/s) B_{s/2}(r)`,

so the weighted dominating function is integrable (`integrable_weight_mul_helmholtzBound`) without
a new radial computation. The split at `|ξ| = K` of rung R2c-2a then goes through unchanged.

## Main results

* `hasFDerivAt_integral_helmholtzGreen3D_mul`: `W` is differentiable at every `x₃ > a` with the
  derivative given by the Weyl integral of `ℓ_ξ`.
* `norm_fderiv_integral_helmholtzGreen3D_mul_le`: the split bound
  `‖DW(x)‖ ≤ E ∫ (4π|ξ|+k) B_d + e^{-π d K/2} ‖f‖₁ ∫ (4π|ξ|+k) B_{d/2}`.
* `norm_fderiv_integral_helmholtzGreen3D_mul_le_of_farField_of_norm`: with `E` from the far-field
  data, at every `|x| ≥ R + d` (by the reflection `toAxis`).
* `norm_fderiv_integral_helmholtzGreen3D_farFieldSource_le`: the physical form for two contrasts,
  `ε ↦ 4πε/k²`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound
open MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D

/-! ### The weighted dominating function -/

/-- `|t(ξ)| ≤ 2π|ξ| + k`. -/
theorem norm_rate0_le {k : ℝ} (hk : 0 ≤ k) (ξ : R2) : ‖rate0 k ξ‖ ≤ 2 * Real.pi * ‖ξ‖ + k := by
  have hπ := Real.pi_pos
  have hr := norm_nonneg ξ
  rw [norm_rate0, Real.sqrt_le_iff]
  have h1 := mul_nonneg (mul_nonneg hπ.le hr) hk
  have h2 := sq_nonneg (Real.pi * ‖ξ‖)
  have h3 := sq_nonneg k
  exact ⟨by positivity, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- The height can be halved to absorb the gradient weight:
`(4πr + k) B_s(r) ≤ (5k + 8/s) B_{s/2}(r)` for `k, s > 0`, `r ≥ 0`. -/
theorem weight_mul_helmholtzBoundRadial_le {k s r : ℝ} (hk : 0 < k) (hs : 0 < s) (hr : 0 ≤ r) :
    (4 * Real.pi * r + k) * helmholtzBoundRadial k s r ≤
      (5 * k + 8 / s) * helmholtzBoundRadial k (s / 2) r := by
  have hπ := Real.pi_pos
  have hB : 0 ≤ helmholtzBoundRadial k (s / 2) r := by unfold helmholtzBoundRadial; positivity
  have hB0 : 0 ≤ helmholtzBoundRadial k s r := by unfold helmholtzBoundRadial; positivity
  have hmono : helmholtzBoundRadial k s r ≤ helmholtzBoundRadial k (s / 2) r :=
    helmholtzBoundRadial_le_of_le (by positivity) (by rw [abs_of_pos hs]; linarith) r
  have h8 : 0 < 8 / s := by positivity
  rcases le_or_gt r (k / Real.pi) with h | h
  · have h4 : 4 * Real.pi * r ≤ 4 * k := by
      rw [le_div_iff₀ hπ] at h; linarith
    calc (4 * Real.pi * r + k) * helmholtzBoundRadial k s r
        ≤ (5 * k) * helmholtzBoundRadial k (s / 2) r :=
          mul_le_mul (by linarith) hmono hB0 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hB
  · have hkr : k < Real.pi * r := by rwa [div_lt_iff₀ hπ, mul_comm] at h
    obtain ⟨S, hS⟩ : ∃ S, S = Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) := ⟨_, rfl⟩
    have hsq : Real.pi * r ≤ S := by
      rw [hS, ← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * r)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hsplit : helmholtzBoundRadial k s r =
        Real.exp (-(s / 2 * S)) * helmholtzBoundRadial k (s / 2) r := by
      unfold helmholtzBoundRadial
      rw [← hS, abs_of_pos hs, abs_of_pos (by positivity : 0 < s / 2), mul_div_assoc',
        ← Real.exp_add]
      congr 2; ring
    have hu : s * Real.pi * r / 2 * Real.exp (-(s / 2 * S)) ≤ 1 := by
      have h1 : Real.exp (-(s / 2 * S)) ≤ Real.exp (-(s * Real.pi * r / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2 := Real.add_one_le_exp (s * Real.pi * r / 2)
      have h3 : s * Real.pi * r / 2 * Real.exp (-(s * Real.pi * r / 2)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
      calc _ ≤ s * Real.pi * r / 2 * Real.exp (-(s * Real.pi * r / 2)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 1 := h3
    have hr4 : 4 * Real.pi * r * Real.exp (-(s / 2 * S)) ≤ 8 / s := by
      rw [le_div_iff₀ hs]; nlinarith [hu]
    have he1 : Real.exp (-(s / 2 * S)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hke : k * Real.exp (-(s / 2 * S)) ≤ k := by nlinarith
    rw [hsplit]
    calc (4 * Real.pi * r + k) * (Real.exp (-(s / 2 * S)) * helmholtzBoundRadial k (s / 2) r)
        = (4 * Real.pi * r * Real.exp (-(s / 2 * S)) + k * Real.exp (-(s / 2 * S))) *
            helmholtzBoundRadial k (s / 2) r := by ring
      _ ≤ (8 / s + k) * helmholtzBoundRadial k (s / 2) r :=
          mul_le_mul_of_nonneg_right (by linarith) hB
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hB

/-- The weighted dominating function `(4π|ξ| + k) B_s(|ξ|)` is integrable on `ℝ²` for `s > 0`. -/
theorem integrable_weight_mul_helmholtzBound {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    Integrable (fun ξ : R2 => (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k s ‖ξ‖) := by
  have hπ := Real.pi_pos
  refine ((integrable_helmholtzBound hk (by positivity : s / 2 ≠ 0)).const_mul
    (5 * k + 8 / s)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact ((by fun_prop : Measurable fun ξ : R2 => 4 * Real.pi * ‖ξ‖ + k).mul
      ((measurable_helmholtzBoundRadial k s).comp measurable_norm)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (by unfold helmholtzBoundRadial; positivity))]
    exact weight_mul_helmholtzBoundRadial_le hk hs (norm_nonneg ξ)

/-- Moving the source height into the dominating function: for `0 ≤ a`, `0 ≤ s`, `x₃ ≥ a + s`,
`B_{x₃}(r) e^{a √((4π²r²-k²)₊)} ≤ B_s(r)`. -/
theorem helmholtzBoundRadial_mul_exp_le {k a s x₃ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hx : a + s ≤ x₃) (r : ℝ) :
    helmholtzBoundRadial k x₃ r * Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) ≤
      helmholtzBoundRadial k s r := by
  unfold helmholtzBoundRadial
  rw [abs_of_nonneg (by linarith : 0 ≤ x₃), abs_of_nonneg hs, div_mul_eq_mul_div,
    ← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have := Real.sqrt_nonneg (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)
  nlinarith

/-! ### The phase and the Weyl integrand -/

/-- The phase `ℓ_ξ(v) = 2πi⟨ξ, v'⟩ - v₃ t(ξ)`, a real-linear map `ℝ³ → ℂ`. -/
def phase (k : ℝ) (ξ : R2) : R3 →L[ℝ] ℂ :=
  ((2 * Real.pi : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ (lift3 ξ 0))) -
    rate0 k ξ • (Complex.ofRealCLM.comp (innerSL ℝ e3))

theorem phase_apply (k : ℝ) (ξ : R2) (v : R3) :
    phase k ξ v =
      ((2 * Real.pi * ⟪ξ, horiz v⟫ : ℝ) : ℂ) * Complex.I - ((v 2 : ℝ) : ℂ) * rate0 k ξ := by
  have h1 : ⟪lift3 ξ 0, v⟫ = ⟪ξ, horiz v⟫ := by rw [real_inner_comm, inner_lift3]; ring
  have h2 : ⟪e3, v⟫ = v 2 := by rw [e3, EuclideanSpace.inner_single_left]; simp
  simp only [phase]
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, h1, h2, smul_eq_mul]
  push_cast; ring

/-- `‖ℓ_ξ‖ ≤ 4π|ξ| + k`. -/
theorem norm_phase_le {k : ℝ} (hk : 0 ≤ k) (ξ : R2) : ‖phase k ξ‖ ≤ 4 * Real.pi * ‖ξ‖ + k := by
  have hπ := Real.pi_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [phase_apply]
  have h1 : |⟪ξ, horiz v⟫| ≤ ‖ξ‖ * ‖v‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_horiz_le v) (norm_nonneg _))
  have h2 := abs_two_le v
  have h3 := norm_rate0_le hk ξ
  calc ‖((2 * Real.pi * ⟪ξ, horiz v⟫ : ℝ) : ℂ) * Complex.I - ((v 2 : ℝ) : ℂ) * rate0 k ξ‖
      ≤ 2 * Real.pi * |⟪ξ, horiz v⟫| + |v 2| * ‖rate0 k ξ‖ := by
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    _ ≤ 2 * Real.pi * (‖ξ‖ * ‖v‖) + ‖v‖ * (2 * Real.pi * ‖ξ‖ + k) := by gcongr
    _ = (4 * Real.pi * ‖ξ‖ + k) * ‖v‖ := by ring

theorem continuous_phase (k : ℝ) : Continuous (phase k) := by
  have hl : Continuous fun ξ : R2 => lift3 ξ 0 := by
    have : (fun ξ : R2 => lift3 ξ 0) = fun ξ => (WithLp.toLp 2 ![ξ 0, ξ 1, 0] : R3) := rfl
    rw [this]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop)
  have hr : Continuous (rate0 k) := by unfold rate0; fun_prop
  unfold phase
  have hA : Continuous fun ξ : R2 =>
      (Complex.ofRealCLM.comp (innerSL ℝ (lift3 ξ 0)) : R3 →L[ℝ] ℂ) :=
    continuous_const.clm_comp ((innerSL ℝ).continuous.comp hl)
  exact (hA.const_smul ((2 * Real.pi : ℂ) * Complex.I)).sub
    (hr.smul (continuous_const :
      Continuous fun _ : R2 => (Complex.ofRealCLM.comp (innerSL ℝ e3) : R3 →L[ℝ] ℂ)))

/-- The Weyl integrand `f̂(ξ)/(2t(ξ)) · e^{ℓ_ξ(x)}` of the volume potential. -/
def weylIntegrand (k : ℝ) (f : R3 → ℂ) (x : R3) (ξ : R2) : ℂ :=
  spectralFactor k f ξ / (2 * rate0 k ξ) * Complex.exp (phase k ξ x)

/-- Its derivative in `x`: `f̂(ξ)/(2t(ξ)) e^{ℓ_ξ(x)} ℓ_ξ`. -/
def weylIntegrandDeriv (k : ℝ) (f : R3 → ℂ) (x : R3) (ξ : R2) : R3 →L[ℝ] ℂ :=
  weylIntegrand k f x ξ • phase k ξ

theorem weylIntegrand_eq (k : ℝ) (f : R3 → ℂ) (x : R3) (ξ : R2) :
    Complex.exp (((2 * Real.pi * ⟪ξ, horiz x⟫ : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (-((x 2 : ℝ) : ℂ) * rate0 k ξ) / (2 * rate0 k ξ)) * spectralFactor k f ξ =
      weylIntegrand k f x ξ := by
  rw [weylIntegrand, phase_apply, sub_eq_add_neg, Complex.exp_add, neg_mul]
  ring

theorem norm_weylIntegrand {k : ℝ} (f : R3 → ℂ) {x : R3} (hx : 0 ≤ x 2) (ξ : R2) :
    ‖weylIntegrand k f x ξ‖ = helmholtzBoundRadial k (x 2) ‖ξ‖ * ‖spectralFactor k f ξ‖ := by
  rw [← weylIntegrand_eq, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    ← norm_angularSpectrum0 k (x 2) ξ, angularSpectrum0, abs_of_nonneg hx]

theorem hasFDerivAt_weylIntegrand (k : ℝ) (f : R3 → ℂ) (ξ : R2) (x : R3) :
    HasFDerivAt (fun x => weylIntegrand k f x ξ) (weylIntegrandDeriv k f x ξ) x := by
  have h := ((phase k ξ).hasFDerivAt (x := x)).cexp.const_mul
    (spectralFactor k f ξ / (2 * rate0 k ξ))
  have he : weylIntegrandDeriv k f x ξ =
      (spectralFactor k f ξ / (2 * rate0 k ξ)) • Complex.exp (phase k ξ x) • phase k ξ := by
    change weylIntegrand k f x ξ • phase k ξ = _
    rw [smul_smul]
    rfl
  rw [he]
  exact h

theorem norm_weylIntegrandDeriv_le {k : ℝ} (hk : 0 ≤ k) (f : R3 → ℂ) {x : R3} (hx : 0 ≤ x 2)
    (ξ : R2) :
    ‖weylIntegrandDeriv k f x ξ‖ ≤
      (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (x 2) ‖ξ‖ * ‖spectralFactor k f ξ‖ := by
  simp only [weylIntegrandDeriv]
  rw [norm_smul, norm_weylIntegrand f hx]
  have : 0 ≤ helmholtzBoundRadial k (x 2) ‖ξ‖ * ‖spectralFactor k f ξ‖ := by
    unfold helmholtzBoundRadial; positivity
  calc _ ≤ helmholtzBoundRadial k (x 2) ‖ξ‖ * ‖spectralFactor k f ξ‖ *
        (4 * Real.pi * ‖ξ‖ + k) := mul_le_mul_of_nonneg_left (norm_phase_le hk ξ) this
    _ = _ := by ring

/-- The spectral factor is a.e.-strongly measurable in `ξ` for `f ∈ L¹`. -/
theorem aestronglyMeasurable_spectralFactor (k : ℝ) {f : R3 → ℂ} (hf : Integrable f) :
    AEStronglyMeasurable (spectralFactor k f) := by
  have hm : Measurable (fun p : R2 × R3 =>
      Complex.exp (-(((2 * Real.pi * ⟪p.1, horiz p.2⟫ : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((p.2 2 : ℝ) : ℂ) * rate0 k p.1)) := by
    unfold rate0 horiz; fun_prop
  have h : AEStronglyMeasurable (fun p : R2 × R3 => f p.2 *
      (Complex.exp (-(((2 * Real.pi * ⟪p.1, horiz p.2⟫ : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((p.2 2 : ℝ) : ℂ) * rate0 k p.1)))
      ((volume : Measure R2).prod (volume : Measure R3)) :=
    hf.aestronglyMeasurable.comp_snd.mul hm.aestronglyMeasurable
  refine h.integral_prod_right'.congr (Eventually.of_forall fun ξ => ?_)
  simp only [spectralFactor, mul_assoc]

theorem aestronglyMeasurable_weylIntegrand (k : ℝ) {f : R3 → ℂ} (hf : Integrable f) (x : R3) :
    AEStronglyMeasurable (weylIntegrand k f x) := by
  have hm : Measurable (fun ξ : R2 => Complex.exp (phase k ξ x) / (2 * rate0 k ξ)) := by
    simp only [phase_apply]; unfold rate0 horiz; fun_prop
  refine ((aestronglyMeasurable_spectralFactor k hf).mul hm.aestronglyMeasurable).congr
    (Eventually.of_forall fun ξ => ?_)
  simp only [weylIntegrand, Pi.mul_apply]
  ring

/-! ### Differentiability above the support -/

/-- The volume potential is the Weyl integral at every height `x₃ ≥ a + d`. -/
theorem integral_helmholtzGreen3D_mul_eq_weyl {k : ℝ} (hk : 0 < k) {f : R3 → ℂ}
    (hf : Integrable f) {a d : ℝ} (hd : 0 < d) (hsupp : ∀ y : R3, a < y 2 → f y = 0) {x : R3}
    (hx : a + d ≤ x 2) :
    ∫ y : R3, helmholtzGreen3D k (x - y) * f y = ∫ ξ : R2, weylIntegrand k f x ξ := by
  rw [integral_helmholtzGreen3D_mul_eq hk hf hd hsupp hx]
  simp only [weylIntegrand_eq]

/-- **Differentiability of the volume potential above the support:** for `k > 0`, `f ∈ L¹`
vanishing on `{y₃ > a}`, `0 ≤ a`, and `x₃ ≥ a + d`, `d > 0`, the potential `W = G_k * f` has
derivative `∫ f̂(ξ)/(2t(ξ)) e^{ℓ_ξ(x)} ℓ_ξ dξ` at `x`. -/
theorem hasFDerivAt_integral_helmholtzGreen3D_mul {k : ℝ} (hk : 0 < k) {f : R3 → ℂ}
    (hf : Integrable f) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hsupp : ∀ y : R3, a < y 2 → f y = 0) {x : R3} (hx : a + d ≤ x 2) :
    HasFDerivAt (fun x => ∫ y : R3, helmholtzGreen3D k (x - y) * f y)
      (∫ ξ : R2, weylIntegrandDeriv k f x ξ) x := by
  have hd2 : 0 < d / 2 := by positivity
  have hball : ∀ z ∈ ball x (d / 2), a + d / 2 ≤ z 2 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have := abs_two_le (z - x)
    simp only [PiLp.sub_apply] at this
    linarith [(abs_le.mp this).1]
  have hL : 0 ≤ ∫ y : R3, ‖f y‖ := integral_nonneg fun _ => norm_nonneg _
  have hbound : ∀ z ∈ ball x (d / 2), ∀ ξ : R2, ‖weylIntegrandDeriv k f z ξ‖ ≤
      (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (d / 2) ‖ξ‖ * ∫ y : R3, ‖f y‖ := by
    intro z hz ξ
    have hz2 := hball z hz
    have hz0 : 0 ≤ z 2 := by linarith
    refine (norm_weylIntegrandDeriv_le hk.le f hz0 ξ).trans ?_
    have hPW := norm_spectralFactor_le k hf hsupp ξ
    have hm := helmholtzBoundRadial_mul_exp_le (k := k) ha hd2.le hz2 ‖ξ‖
    have hw : 0 ≤ 4 * Real.pi * ‖ξ‖ + k := by have := Real.pi_pos; positivity
    have hB : 0 ≤ helmholtzBoundRadial k (z 2) ‖ξ‖ := by unfold helmholtzBoundRadial; positivity
    calc (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (z 2) ‖ξ‖ * ‖spectralFactor k f ξ‖
        ≤ (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (z 2) ‖ξ‖ *
            (Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) *
              ∫ y : R3, ‖f y‖) := mul_le_mul_of_nonneg_left hPW (by positivity)
      _ = (4 * Real.pi * ‖ξ‖ + k) * (helmholtzBoundRadial k (z 2) ‖ξ‖ *
            Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
              ∫ y : R3, ‖f y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hw) hL
  have hint0 : Integrable (weylIntegrand k f x) := by
    refine ((integrable_helmholtzBound hk hd.ne').mul_const (∫ y : R3, ‖f y‖)).mono'
      (aestronglyMeasurable_weylIntegrand k hf x) (Eventually.of_forall fun ξ => ?_)
    rw [norm_weylIntegrand f (by linarith) ξ]
    have hPW := norm_spectralFactor_le k hf hsupp ξ
    have hm := helmholtzBoundRadial_mul_exp_le (k := k) ha hd.le hx ‖ξ‖
    have hB : 0 ≤ helmholtzBoundRadial k (x 2) ‖ξ‖ := by unfold helmholtzBoundRadial; positivity
    calc helmholtzBoundRadial k (x 2) ‖ξ‖ * ‖spectralFactor k f ξ‖
        ≤ helmholtzBoundRadial k (x 2) ‖ξ‖ *
            (Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) *
              ∫ y : R3, ‖f y‖) := mul_le_mul_of_nonneg_left hPW hB
      _ = helmholtzBoundRadial k (x 2) ‖ξ‖ *
            Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) *
              ∫ y : R3, ‖f y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm hL
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure R2))
    (F := fun z ξ => weylIntegrand k f z ξ) (F' := fun z ξ => weylIntegrandDeriv k f z ξ)
    (x₀ := x) (bound := fun ξ : R2 =>
      (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (d / 2) ‖ξ‖ * ∫ y : R3, ‖f y‖)
    (ball_mem_nhds x hd2)
    (Eventually.of_forall fun z => aestronglyMeasurable_weylIntegrand k hf z) hint0
    ((aestronglyMeasurable_weylIntegrand k hf x).smul
      (continuous_phase k).aestronglyMeasurable)
    (Eventually.of_forall fun ξ z hz => hbound z hz ξ)
    ((integrable_weight_mul_helmholtzBound hk hd2).mul_const _)
    (Eventually.of_forall fun ξ z _ => hasFDerivAt_weylIntegrand k f ξ z)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x hd2] with z hz
  exact integral_helmholtzGreen3D_mul_eq_weyl hk hf hd2 hsupp (hball z hz)

/-- **Split gradient bound above the support:** with `f` as in
`hasFDerivAt_integral_helmholtzGreen3D_mul`, `K ≥ k/π` and `|f̂(ξ)| ≤ E` on `|ξ| ≤ K`,
`‖DW(x)‖ ≤ E ∫ (4π|ξ|+k) B_d + e^{-π d K/2} ‖f‖₁ ∫ (4π|ξ|+k) B_{d/2}`. -/
theorem norm_fderiv_integral_helmholtzGreen3D_mul_le {k : ℝ} (hk : 0 < k) {f : R3 → ℂ}
    (hf : Integrable f) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hsupp : ∀ y : R3, a < y 2 → f y = 0) {x : R3} (hx : a + d ≤ x 2) {K E : ℝ}
    (hK : k / Real.pi ≤ K) (hE : ∀ ξ : R2, ‖ξ‖ ≤ K → ‖spectralFactor k f ξ‖ ≤ E) :
    ‖fderiv ℝ (fun x => ∫ y : R3, helmholtzGreen3D k (x - y) * f y) x‖ ≤
      E * (∫ ξ : R2, (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k d ‖ξ‖) +
        Real.exp (-(Real.pi * d * K / 2)) * (∫ y : R3, ‖f y‖) *
          ∫ ξ : R2, (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (d / 2) ‖ξ‖ := by
  have hπ := Real.pi_pos
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0 (by simpa using hK0))
  have hx0 : 0 ≤ x 2 := by linarith
  have hL : 0 ≤ ∫ y : R3, ‖f y‖ := integral_nonneg fun _ => norm_nonneg _
  have hB : ∀ s r, 0 ≤ helmholtzBoundRadial k s r := fun s r => by
    unfold helmholtzBoundRadial; positivity
  rw [(hasFDerivAt_integral_helmholtzGreen3D_mul hk hf ha hd hsupp hx).fderiv]
  obtain ⟨C, hC⟩ : ∃ C, C = Real.exp (-(Real.pi * d * K / 2)) * ∫ y : R3, ‖f y‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hI1 := integrable_weight_mul_helmholtzBound hk hd
  have hI2 := integrable_weight_mul_helmholtzBound hk (by positivity : 0 < d / 2)
  have hint : Integrable (fun ξ : R2 =>
      E * ((4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k d ‖ξ‖) +
        C * ((4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (d / 2) ‖ξ‖)) :=
    (hI1.const_mul E).add (hI2.const_mul C)
  rw [← hC]
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun ξ => ?_)).trans
    (le_of_eq ?_)
  · have hw : 0 ≤ 4 * Real.pi * ‖ξ‖ + k := by positivity
    refine (norm_weylIntegrandDeriv_le hk.le f hx0 ξ).trans ?_
    rcases le_or_gt ‖ξ‖ K with hξ | hξ
    · have h1 := helmholtzBoundRadial_le_of_le (k := k) hd.le
        (by rw [abs_of_nonneg hx0]; linarith) ‖ξ‖
      have h2 := hE ξ hξ
      have := mul_nonneg hC0 (mul_nonneg hw (hB (d / 2) ‖ξ‖))
      calc (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (x 2) ‖ξ‖ * ‖spectralFactor k f ξ‖
          ≤ (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k d ‖ξ‖ * E :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hw) h2 (norm_nonneg _)
              (mul_nonneg hw (hB _ _))
        _ ≤ _ := by linarith [mul_comm E ((4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k d ‖ξ‖)]
    · have hPW := norm_spectralFactor_le k hf hsupp ξ
      have hm := helmholtzBoundRadial_mul_exp_le (k := k) ha hd.le hx ‖ξ‖
      have htail := helmholtzBoundRadial_le_tail hk hd hK hξ
      have := mul_nonneg hE0 (mul_nonneg hw (hB d ‖ξ‖))
      calc (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (x 2) ‖ξ‖ * ‖spectralFactor k f ξ‖
          ≤ (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (x 2) ‖ξ‖ *
              (Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) *
                ∫ y : R3, ‖f y‖) :=
            mul_le_mul_of_nonneg_left hPW (mul_nonneg hw (hB _ _))
        _ = (4 * Real.pi * ‖ξ‖ + k) * (helmholtzBoundRadial k (x 2) ‖ξ‖ *
              Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
                ∫ y : R3, ‖f y‖ := by ring
        _ ≤ (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k d ‖ξ‖ * ∫ y : R3, ‖f y‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hw) hL
        _ ≤ (4 * Real.pi * ‖ξ‖ + k) * (Real.exp (-(Real.pi * d * K / 2)) *
              helmholtzBoundRadial k (d / 2) ‖ξ‖) * ∫ y : R3, ‖f y‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail hw) hL
        _ = C * ((4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (d / 2) ‖ξ‖) := by
            rw [hC]; ring
        _ ≤ _ := by linarith
  · rw [integral_add (hI1.const_mul E) (hI2.const_mul C), integral_const_mul,
      integral_const_mul, hC]

/-! ### From the far-field data, at every point outside `B_{R+d}` -/

/-- The volume potential at `x` equals the potential of the reflected source at `Q x`, for the
reflection `Q = toAxis x₀` of any point `x₀`. -/
theorem integral_helmholtzGreen3D_mul_comp_toAxis (k : ℝ) (f : R3 → ℂ) (x₀ x : R3) :
    ∫ y : R3, helmholtzGreen3D k (x - y) * f y =
      ∫ z : R3, helmholtzGreen3D k (toAxis x₀ x - z) * f (toAxis x₀ z) := by
  rw [← integral_comp_toAxis x₀ (fun y => helmholtzGreen3D k (x - y) * f y)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  have h : ‖x - toAxis x₀ z‖ = ‖toAxis x₀ x - z‖ := by
    rw [← norm_toAxis x₀ (x - toAxis x₀ z), map_sub, toAxis_toAxis]
  unfold helmholtzGreen3D
  rw [h]

/-- **Gradient of the near field from noisy far-field data.** Let `k > 0`, `f ∈ L¹(ℝ³)` vanish
outside `B_R`, `|∫ f(y) e^{-ik⟨y, ω⟩} dy| ≤ ε` for all unit `ω`. Then `W = G_k * f` is
differentiable at every `|x| ≥ R + d`, `d > 0`, and for `K ≥ k/π`, `0 < τ`,
`L = log(1 + 4πK/k) ≤ τ`:
`‖DW(x)‖ ≤ ε ^ (1 - L/τ) (‖f‖₁ e^{2kRe^τ}) ^ (L/τ) ∫ (4π|ξ|+k) B_d
  + e^{-π d K/2} ‖f‖₁ ∫ (4π|ξ|+k) B_{d/2}`. -/
theorem norm_fderiv_integral_helmholtzGreen3D_mul_le_of_farField_of_norm {k : ℝ} (hk : 0 < k)
    {R : ℝ} (hR : 0 < R) {f : R3 → ℂ} (hf : Integrable f)
    (hsupp : ∀ y : R3, R < ‖y‖ → f y = 0) {ε : ℝ}
    (hdata : ∀ ω : R3, ‖ω‖ = 1 →
      ‖∫ y : R3, f y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤ ε)
    {d : ℝ} (hd : 0 < d) {x : R3} (hx : R + d ≤ ‖x‖) {K τ : ℝ} (hK : k / Real.pi ≤ K)
    (hτ : 0 < τ) (hKτ : Real.log (1 + 4 * Real.pi * K / k) ≤ τ) :
    DifferentiableAt ℝ (fun x => ∫ y : R3, helmholtzGreen3D k (x - y) * f y) x ∧
    ‖fderiv ℝ (fun x => ∫ y : R3, helmholtzGreen3D k (x - y) * f y) x‖ ≤
      ε ^ (1 - Real.log (1 + 4 * Real.pi * K / k) / τ) *
          ((∫ y : R3, ‖f y‖) * Real.exp (2 * k * R * Real.exp τ)) ^
            (Real.log (1 + 4 * Real.pi * K / k) / τ) *
          (∫ ξ : R2, (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k d ‖ξ‖) +
        Real.exp (-(Real.pi * d * K / 2)) * (∫ y : R3, ‖f y‖) *
          ∫ ξ : R2, (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (d / 2) ‖ξ‖ := by
  set Q := toAxis x with hQ
  have hfQ : Integrable (fun z => f (Q z)) :=
    ((measurePreserving_toAxis x).integrable_comp_emb (measurableEmbedding_toAxis x)).mpr hf
  have hsuppQ : ∀ z : R3, R < ‖z‖ → f (Q z) = 0 := fun z hz =>
    hsupp _ (by rw [norm_toAxis]; exact hz)
  have hdataQ : ∀ ω : R3, ‖ω‖ = 1 →
      ‖∫ z : R3, f (Q z) *
        Complex.exp (-(Complex.I * (k : ℂ) * ((⟪z, ω⟫ : ℝ) : ℂ)))‖ ≤ ε := by
    intro ω hω
    have h := hdata (Q ω) (by rw [norm_toAxis]; exact hω)
    rw [← integral_comp_toAxis x]
    refine le_of_eq_of_le ?_ h
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [toAxis_toAxis, inner_toAxis]
  have hL1 : (∫ z : R3, ‖f (Q z)‖) = ∫ y : R3, ‖f y‖ :=
    integral_comp_toAxis x (fun y => ‖f y‖)
  have hsupp3 : ∀ z : R3, R < z 2 → f (Q z) = 0 := fun z hz =>
    hsuppQ z (lt_of_lt_of_le hz ((le_abs_self _).trans (abs_two_le z)))
  have hQx : R + d ≤ Q x 2 := by rw [hQ, toAxis_apply_self_two]; exact hx
  have hW := hasFDerivAt_integral_helmholtzGreen3D_mul hk hfQ hR.le hd hsupp3 hQx
  have hfun : (fun x => ∫ y : R3, helmholtzGreen3D k (x - y) * f y) =
      (fun z => ∫ w : R3, helmholtzGreen3D k (z - w) * f (Q w)) ∘ Q := by
    funext z
    exact integral_helmholtzGreen3D_mul_comp_toAxis k f x z
  have hcomp := hW.comp x (Q.toContinuousLinearEquiv.hasFDerivAt)
  rw [hfun]
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [hcomp.fderiv]
  have hbound := norm_fderiv_integral_helmholtzGreen3D_mul_le hk hfQ hR.le hd hsupp3 hQx hK
    (fun ξ hξ => norm_spectralFactor_le_of_farField hk hR hfQ hsuppQ hdataQ hτ hKτ hξ)
  rw [hW.fderiv, hL1] at hbound
  refine le_trans ?_ hbound
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  congr 1
  exact norm_toAxis x v

/-- **Gradient of the near field of two contrasts from their noisy far fields.** `X ⊆ B_R`, far
fields of `(η₁, u₁)` and `(η₂, u₂)` within `ε` on `S²`, `k > 0`, `f = 1_X (η₁ u₁ - η₂ u₂)`. At
every `|x| ≥ R + d`, `d > 0`, with `K ≥ k/π`, `0 < τ`, `L = log(1 + 4πK/k) ≤ τ`, the potential
`W = G_k * f` is differentiable and
`‖DW(x)‖ ≤ (4πε/k²) ^ (1 - L/τ) (‖f‖₁ e^{2kRe^τ}) ^ (L/τ) ∫ (4π|ξ|+k) B_d
  + e^{-π d K/2} ‖f‖₁ ∫ (4π|ξ|+k) B_{d/2}`. -/
theorem norm_fderiv_integral_helmholtzGreen3D_farFieldSource_le {k : ℝ} (hk : 0 < k)
    {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₁ η₂ : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) {ε : ℝ}
    (hfar : ∀ ω : R3, ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω‖ ≤ ε)
    {d : ℝ} (hd : 0 < d) {x : R3} (hx : R + d ≤ ‖x‖) {K τ : ℝ} (hK : k / Real.pi ≤ K)
    (hτ : 0 < τ) (hKτ : Real.log (1 + 4 * Real.pi * K / k) ≤ τ) :
    DifferentiableAt ℝ
      (fun x => ∫ y : R3, helmholtzGreen3D k (x - y) * farFieldSource η₁ η₂ u₁ u₂ y) x ∧
    ‖fderiv ℝ (fun x => ∫ y : R3, helmholtzGreen3D k (x - y) * farFieldSource η₁ η₂ u₁ u₂ y) x‖ ≤
      (4 * Real.pi * ε / k ^ 2) ^ (1 - Real.log (1 + 4 * Real.pi * K / k) / τ) *
          ((∫ y : R3, ‖farFieldSource η₁ η₂ u₁ u₂ y‖) * Real.exp (2 * k * R * Real.exp τ)) ^
            (Real.log (1 + 4 * Real.pi * K / k) / τ) *
          (∫ ξ : R2, (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k d ‖ξ‖) +
        Real.exp (-(Real.pi * d * K / 2)) * (∫ y : R3, ‖farFieldSource η₁ η₂ u₁ u₂ y‖) *
          ∫ ξ : R2, (4 * Real.pi * ‖ξ‖ + k) * helmholtzBoundRadial k (d / 2) ‖ξ‖ := by
  have hπ := Real.pi_pos
  refine norm_fderiv_integral_helmholtzGreen3D_mul_le_of_farField_of_norm hk hR
    (integrable_farFieldSource hR hXsub η₁ η₂ u₁ u₂)
    (farFieldSource_eq_zero hXsub η₁ η₂ u₁ u₂) (fun ω hω => ?_) hd hx hK hτ hKτ
  rw [integral_farFieldSource_mul_exp hk.ne' hR hXsub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc 4 * Real.pi / k ^ 2 * ‖farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω‖
      ≤ 4 * Real.pi / k ^ 2 * ε := mul_le_mul_of_nonneg_left (hfar ω hω) (by positivity)
    _ = 4 * Real.pi * ε / k ^ 2 := by ring

end MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound
