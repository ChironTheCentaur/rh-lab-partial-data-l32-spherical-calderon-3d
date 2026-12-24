/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D
public import MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound

/-!
# Gradient of a 2D Helmholtz volume potential from noisy far-field data on `S¹`

Leftover of rung AB4-R2 (board packet AB4), the 2D counterpart of
`HelmholtzVolumeGradientBound`. Rung R2e (`HelmholtzSpectralFactorFarField2D`) bounds the 2D
volume potential `u = Φ_k * s` at every `|x| ≥ R + d` from far-field data on `S¹`. The cutoff
commutator of the noisy dual Runge step (rung AB4-R3) also needs `∇u`; this file bounds it at the
same points.

Above the support of `s` (`x₁ ≥ a + d`) the potential is the Weyl integral (rung R2d)

  `u(x) = ∫_ℝ ŝ(ξ)/(2t(ξ)) · e^{ℓ_ξ(x)} dξ`,   `ℓ_ξ(v) = 2πi ξ v₀ - v₁ t(ξ)`,

with `ℓ_ξ` real-linear in `v`, so differentiating under the integral sign gives
`Du(x) = ∫ ŝ(ξ)/(2t(ξ)) e^{ℓ_ξ(x)} ℓ_ξ dξ`. Since `‖ℓ_ξ‖ ≤ 2π|ξ| + |t(ξ)| ≤ 4π|ξ| + k`, the
dominating function of R2d is multiplied by the weight `4π|ξ| + k`, which is absorbed by halving
the height (`HelmholtzVolumeGradientBound.weight_mul_helmholtzBoundRadial_le`, the 3D lemma is
radial and applies verbatim). The split at `|ξ| = K` of R2d then goes through unchanged.

## Main results

* `hasFDerivAt_volumePotential2D`: `u` is differentiable at every `x₁ ≥ a + d` with the
  derivative given by the Weyl integral of `ℓ_ξ`.
* `norm_fderiv_volumePotential2D_le`: the split bound
  `‖Du(x)‖ ≤ E ∫ (4π|ξ|+k) B_d + e^{-π d K/2} ‖s‖₁ ∫ (4π|ξ|+k) B_{d/2}`.
* `norm_fderiv_volumePotential2D_le_of_farField_of_norm`: with `E` from the far-field data, at
  every `|x| ≥ R + d` (by a reflection of `ℝ²`).
* `farField2D_eq_coeff_mul_raw`, `norm_rawFarField2D_le_of_farField2D`: the physical form, the
  far field `A[s] = c_k · (raw integral)` with `|c_k| = 1/√(8πk)`, so `|A[s]| ≤ ε` on `S¹` gives
  the raw bound `√(8πk) ε` used above.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D
open MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D

/-! ### The weighted dominating function -/

/-- `|t(ξ)| ≤ 2π|ξ| + k`. -/
theorem norm_rate02_le {k : ℝ} (hk : 0 ≤ k) (ξ : ℝ) : ‖rate02 k ξ‖ ≤ 2 * Real.pi * |ξ| + k := by
  have hπ := Real.pi_pos
  have hr := abs_nonneg ξ
  rw [norm_rate02, Real.sqrt_le_iff, ← sq_abs ξ]
  have h1 := mul_nonneg (mul_nonneg hπ.le hr) hk
  have h2 := sq_nonneg (Real.pi * |ξ|)
  have h3 := sq_nonneg k
  exact ⟨by positivity, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- The weighted dominating function `(4π|ξ| + k) B_s(ξ)` is integrable on `ℝ` for `s > 0`. -/
theorem integrable_weight_mul_helmholtzBound2D {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    Integrable (fun ξ : ℝ => (4 * Real.pi * |ξ| + k) * helmholtzBound2D k s ξ) := by
  have hπ := Real.pi_pos
  refine ((integrable_helmholtzBound2D hk (by positivity : s / 2 ≠ 0)).const_mul
    (5 * k + 8 / s)).mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · have hm : Measurable (helmholtzBound2D k s) := by unfold helmholtzBound2D; fun_prop
    exact ((by fun_prop : Measurable fun ξ : ℝ => 4 * Real.pi * |ξ| + k).mul
      hm).aestronglyMeasurable
  · have hB : 0 ≤ helmholtzBound2D k s ξ := by unfold helmholtzBound2D; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hB), helmholtzBound2D_eq_radial,
      helmholtzBound2D_eq_radial]
    have h := HelmholtzVolumeGradientBound.weight_mul_helmholtzBoundRadial_le hk hs
      (norm_nonneg ξ)
    rw [Real.norm_eq_abs] at h ⊢
    exact h

/-- Moving the source height into the dominating function: for `0 ≤ a`, `0 ≤ s`,
`x₁ ≥ a + s`, `B_{x₁}(ξ) e^{a √((4π²ξ²-k²)₊)} ≤ B_s(ξ)`. -/
theorem helmholtzBound2D_mul_exp_le {k a s x₁ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hx : a + s ≤ x₁)
    (ξ : ℝ) :
    helmholtzBound2D k x₁ ξ * Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2)) ≤
      helmholtzBound2D k s ξ := by
  have h := HelmholtzVolumeGradientBound.helmholtzBoundRadial_mul_exp_le (k := k) ha hs hx ‖ξ‖
  rw [Real.norm_eq_abs, sq_abs] at h
  rw [helmholtzBound2D_eq_radial, helmholtzBound2D_eq_radial, Real.norm_eq_abs]
  exact h

/-! ### The phase and the Weyl integrand -/

/-- The phase `ℓ_ξ(v) = 2πi ξ v₀ - v₁ t(ξ)`, a real-linear map `ℝ² → ℂ`. -/
def phase2D (k ξ : ℝ) : R2 →L[ℝ] ℂ :=
  ((((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) •
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2)))) -
    rate02 k ξ • (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2)))

theorem phase2D_apply (k ξ : ℝ) (v : R2) :
    phase2D k ξ v =
      ((2 * Real.pi * (ξ * v 0) : ℝ) : ℂ) * Complex.I - ((v 1 : ℝ) : ℂ) * rate02 k ξ := by
  simp only [phase2D, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  simp only [EuclideanSpace.proj, PiLp.proj_apply]
  push_cast; ring

/-- `‖ℓ_ξ‖ ≤ 4π|ξ| + k`. -/
theorem norm_phase2D_le {k : ℝ} (hk : 0 ≤ k) (ξ : ℝ) :
    ‖phase2D k ξ‖ ≤ 4 * Real.pi * |ξ| + k := by
  have hπ := Real.pi_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [phase2D_apply]
  have h1 := abs_le_norm_zero v
  have h2 := abs_le_norm_one v
  have h3 := norm_rate02_le hk ξ
  calc ‖((2 * Real.pi * (ξ * v 0) : ℝ) : ℂ) * Complex.I - ((v 1 : ℝ) : ℂ) * rate02 k ξ‖
      ≤ 2 * Real.pi * (|ξ| * |v 0|) + |v 1| * ‖rate02 k ξ‖ := by
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by positivity : (0:ℝ) < 2), abs_of_pos hπ]
    _ ≤ 2 * Real.pi * (|ξ| * ‖v‖) + ‖v‖ * (2 * Real.pi * |ξ| + k) := by gcongr
    _ = (4 * Real.pi * |ξ| + k) * ‖v‖ := by ring

theorem continuous_phase2D (k : ℝ) : Continuous (phase2D k) := by
  have hr : Continuous (rate02 k) := by unfold rate02; fun_prop
  unfold phase2D
  have hA : Continuous fun ξ : ℝ => (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by fun_prop
  exact (hA.smul continuous_const).sub (hr.smul continuous_const)

/-- The Weyl integrand `ŝ(ξ)/(2t(ξ)) · e^{ℓ_ξ(x)}` of the volume potential. -/
def weylIntegrand2D (k : ℝ) (s : R2 → ℂ) (x : R2) (ξ : ℝ) : ℂ :=
  spectralFactor2D k s ξ / (2 * rate02 k ξ) * Complex.exp (phase2D k ξ x)

/-- Its derivative in `x`: `ŝ(ξ)/(2t(ξ)) e^{ℓ_ξ(x)} ℓ_ξ`. -/
def weylIntegrandDeriv2D (k : ℝ) (s : R2 → ℂ) (x : R2) (ξ : ℝ) : R2 →L[ℝ] ℂ :=
  weylIntegrand2D k s x ξ • phase2D k ξ

theorem weylIntegrand2D_eq (k : ℝ) (s : R2 → ℂ) (x : R2) (ξ : ℝ) :
    Complex.exp (((2 * Real.pi * (ξ * x 0) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (-((x 1 : ℝ) : ℂ) * rate02 k ξ) / (2 * rate02 k ξ)) *
          spectralFactor2D k s ξ =
      weylIntegrand2D k s x ξ := by
  rw [weylIntegrand2D, phase2D_apply, sub_eq_add_neg, Complex.exp_add, neg_mul]
  ring

theorem norm_weylIntegrand2D {k : ℝ} (s : R2 → ℂ) {x : R2} (hx : 0 ≤ x 1) (ξ : ℝ) :
    ‖weylIntegrand2D k s x ξ‖ = helmholtzBound2D k (x 1) ξ * ‖spectralFactor2D k s ξ‖ := by
  have hA : Complex.exp (-((x 1 : ℝ) : ℂ) * rate02 k ξ) / (2 * rate02 k ξ) =
      angularSpectrum02 k (x 1) ξ := by
    rw [angularSpectrum02, abs_of_nonneg hx]
  rw [← weylIntegrand2D_eq, hA, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_angularSpectrum02]

theorem hasFDerivAt_weylIntegrand2D (k : ℝ) (s : R2 → ℂ) (ξ : ℝ) (x : R2) :
    HasFDerivAt (fun x => weylIntegrand2D k s x ξ) (weylIntegrandDeriv2D k s x ξ) x := by
  have h := ((phase2D k ξ).hasFDerivAt (x := x)).cexp.const_mul
    (spectralFactor2D k s ξ / (2 * rate02 k ξ))
  have he : weylIntegrandDeriv2D k s x ξ =
      (spectralFactor2D k s ξ / (2 * rate02 k ξ)) • Complex.exp (phase2D k ξ x) • phase2D k ξ := by
    change weylIntegrand2D k s x ξ • phase2D k ξ = _
    rw [smul_smul]
    rfl
  rw [he]
  exact h

theorem norm_weylIntegrandDeriv2D_le {k : ℝ} (hk : 0 ≤ k) (s : R2 → ℂ) {x : R2} (hx : 0 ≤ x 1)
    (ξ : ℝ) :
    ‖weylIntegrandDeriv2D k s x ξ‖ ≤
      (4 * Real.pi * |ξ| + k) * helmholtzBound2D k (x 1) ξ * ‖spectralFactor2D k s ξ‖ := by
  simp only [weylIntegrandDeriv2D]
  rw [norm_smul, norm_weylIntegrand2D s hx]
  have : 0 ≤ helmholtzBound2D k (x 1) ξ * ‖spectralFactor2D k s ξ‖ := by
    unfold helmholtzBound2D; positivity
  calc _ ≤ helmholtzBound2D k (x 1) ξ * ‖spectralFactor2D k s ξ‖ *
        (4 * Real.pi * |ξ| + k) := mul_le_mul_of_nonneg_left (norm_phase2D_le hk ξ) this
    _ = _ := by ring

/-- The spectral factor is a.e.-strongly measurable in `ξ` for `s ∈ L¹`. -/
theorem aestronglyMeasurable_spectralFactor2D (k : ℝ) {s : R2 → ℂ} (hs : Integrable s) :
    AEStronglyMeasurable (spectralFactor2D k s) := by
  have hm : Measurable (fun p : ℝ × R2 =>
      Complex.exp (-(((2 * Real.pi * (p.1 * p.2 0) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((p.2 1 : ℝ) : ℂ) * rate02 k p.1)) := by
    unfold rate02; fun_prop
  have h : AEStronglyMeasurable (fun p : ℝ × R2 => s p.2 *
      (Complex.exp (-(((2 * Real.pi * (p.1 * p.2 0) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((p.2 1 : ℝ) : ℂ) * rate02 k p.1)))
      ((volume : Measure ℝ).prod (volume : Measure R2)) :=
    hs.aestronglyMeasurable.comp_snd.mul hm.aestronglyMeasurable
  refine h.integral_prod_right'.congr (Eventually.of_forall fun ξ => ?_)
  simp only [spectralFactor2D, mul_assoc]

theorem aestronglyMeasurable_weylIntegrand2D (k : ℝ) {s : R2 → ℂ} (hs : Integrable s) (x : R2) :
    AEStronglyMeasurable (weylIntegrand2D k s x) := by
  have hm : Measurable (fun ξ : ℝ => Complex.exp (phase2D k ξ x) / (2 * rate02 k ξ)) := by
    simp only [phase2D_apply]; unfold rate02; fun_prop
  refine ((aestronglyMeasurable_spectralFactor2D k hs).mul hm.aestronglyMeasurable).congr
    (Eventually.of_forall fun ξ => ?_)
  simp only [weylIntegrand2D, Pi.mul_apply]
  ring

/-! ### Differentiability above the support -/

/-- The volume potential is the Weyl integral at every height `x₁ ≥ a + d`. -/
theorem volumePotential2D_eq_weyl {k : ℝ} (hk : 0 < k) {s : R2 → ℂ} (hs : Integrable s)
    {a d : ℝ} (hd : 0 < d) (hsupp : ∀ y : R2, a < y 1 → s y = 0) {x : R2} (hx : a + d ≤ x 1) :
    volumePotential2D k s x = ∫ ξ : ℝ, weylIntegrand2D k s x ξ := by
  rw [volumePotential2D_eq_integral_spectralFactor2D hk hs hd hsupp hx]
  simp only [weylIntegrand2D_eq]

/-- **Differentiability of the 2D volume potential above the support:** for `k > 0`, `s ∈ L¹`
vanishing on `{y₁ > a}`, `0 ≤ a`, and `x₁ ≥ a + d`, `d > 0`, the potential `u = Φ_k * s` has
derivative `∫ ŝ(ξ)/(2t(ξ)) e^{ℓ_ξ(x)} ℓ_ξ dξ` at `x`. -/
theorem hasFDerivAt_volumePotential2D {k : ℝ} (hk : 0 < k) {s : R2 → ℂ} (hs : Integrable s)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hsupp : ∀ y : R2, a < y 1 → s y = 0) {x : R2}
    (hx : a + d ≤ x 1) :
    HasFDerivAt (volumePotential2D k s) (∫ ξ : ℝ, weylIntegrandDeriv2D k s x ξ) x := by
  have hd2 : 0 < d / 2 := by positivity
  have hball : ∀ z ∈ ball x (d / 2), a + d / 2 ≤ z 1 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have := abs_le_norm_one (z - x)
    simp only [PiLp.sub_apply] at this
    linarith [(abs_le.mp this).1]
  have hL : 0 ≤ ∫ y : R2, ‖s y‖ := integral_nonneg fun _ => norm_nonneg _
  have hbound : ∀ z ∈ ball x (d / 2), ∀ ξ : ℝ, ‖weylIntegrandDeriv2D k s z ξ‖ ≤
      (4 * Real.pi * |ξ| + k) * helmholtzBound2D k (d / 2) ξ * ∫ y : R2, ‖s y‖ := by
    intro z hz ξ
    have hz2 := hball z hz
    have hz0 : 0 ≤ z 1 := by linarith
    refine (norm_weylIntegrandDeriv2D_le hk.le s hz0 ξ).trans ?_
    have hPW := norm_spectralFactor2D_le k hs hsupp ξ
    have hm := helmholtzBound2D_mul_exp_le (k := k) ha hd2.le hz2 ξ
    have hw : 0 ≤ 4 * Real.pi * |ξ| + k := by have := Real.pi_pos; positivity
    have hB : 0 ≤ helmholtzBound2D k (z 1) ξ := by unfold helmholtzBound2D; positivity
    calc (4 * Real.pi * |ξ| + k) * helmholtzBound2D k (z 1) ξ * ‖spectralFactor2D k s ξ‖
        ≤ (4 * Real.pi * |ξ| + k) * helmholtzBound2D k (z 1) ξ *
            (Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2)) *
              ∫ y : R2, ‖s y‖) := mul_le_mul_of_nonneg_left hPW (by positivity)
      _ = (4 * Real.pi * |ξ| + k) * (helmholtzBound2D k (z 1) ξ *
            Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2))) *
              ∫ y : R2, ‖s y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hw) hL
  have hint0 : Integrable (weylIntegrand2D k s x) := by
    refine ((integrable_helmholtzBound2D hk hd.ne').mul_const (∫ y : R2, ‖s y‖)).mono'
      (aestronglyMeasurable_weylIntegrand2D k hs x) (Eventually.of_forall fun ξ => ?_)
    rw [norm_weylIntegrand2D s (by linarith) ξ]
    have hPW := norm_spectralFactor2D_le k hs hsupp ξ
    have hm := helmholtzBound2D_mul_exp_le (k := k) ha hd.le hx ξ
    have hB : 0 ≤ helmholtzBound2D k (x 1) ξ := by unfold helmholtzBound2D; positivity
    calc helmholtzBound2D k (x 1) ξ * ‖spectralFactor2D k s ξ‖
        ≤ helmholtzBound2D k (x 1) ξ *
            (Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2)) *
              ∫ y : R2, ‖s y‖) := mul_le_mul_of_nonneg_left hPW hB
      _ = helmholtzBound2D k (x 1) ξ *
            Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2)) *
              ∫ y : R2, ‖s y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm hL
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure ℝ))
    (F := fun z ξ => weylIntegrand2D k s z ξ) (F' := fun z ξ => weylIntegrandDeriv2D k s z ξ)
    (x₀ := x) (bound := fun ξ : ℝ =>
      (4 * Real.pi * |ξ| + k) * helmholtzBound2D k (d / 2) ξ * ∫ y : R2, ‖s y‖)
    (ball_mem_nhds x hd2)
    (Eventually.of_forall fun z => aestronglyMeasurable_weylIntegrand2D k hs z) hint0
    ((aestronglyMeasurable_weylIntegrand2D k hs x).smul
      (continuous_phase2D k).aestronglyMeasurable)
    (Eventually.of_forall fun ξ z hz => hbound z hz ξ)
    ((integrable_weight_mul_helmholtzBound2D hk hd2).mul_const _)
    (Eventually.of_forall fun ξ z _ => hasFDerivAt_weylIntegrand2D k s ξ z)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x hd2] with z hz
  exact volumePotential2D_eq_weyl hk hs hd2 hsupp (hball z hz)

/-- **Split gradient bound above the support:** with `s` as in `hasFDerivAt_volumePotential2D`,
`K ≥ k/π` and `|ŝ(ξ)| ≤ E` on `|ξ| ≤ K`,
`‖Du(x)‖ ≤ E ∫ (4π|ξ|+k) B_d + e^{-π d K/2} ‖s‖₁ ∫ (4π|ξ|+k) B_{d/2}`. -/
theorem norm_fderiv_volumePotential2D_le {k : ℝ} (hk : 0 < k) {s : R2 → ℂ} (hs : Integrable s)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hsupp : ∀ y : R2, a < y 1 → s y = 0) {x : R2}
    (hx : a + d ≤ x 1) {K E : ℝ} (hK : k / Real.pi ≤ K)
    (hE : ∀ ξ : ℝ, |ξ| ≤ K → ‖spectralFactor2D k s ξ‖ ≤ E) :
    ‖fderiv ℝ (volumePotential2D k s) x‖ ≤
      E * (∫ ξ : ℝ, (4 * Real.pi * |ξ| + k) * helmholtzBound2D k d ξ) +
        Real.exp (-(Real.pi * d * K / 2)) * (∫ y : R2, ‖s y‖) *
          ∫ ξ : ℝ, (4 * Real.pi * |ξ| + k) * helmholtzBound2D k (d / 2) ξ := by
  have hπ := Real.pi_pos
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0 (by simpa using hK0))
  have hx0 : 0 ≤ x 1 := by linarith
  have hL : 0 ≤ ∫ y : R2, ‖s y‖ := integral_nonneg fun _ => norm_nonneg _
  have hB : ∀ c ξ, 0 ≤ helmholtzBound2D k c ξ := fun c ξ => by
    unfold helmholtzBound2D; positivity
  rw [(hasFDerivAt_volumePotential2D hk hs ha hd hsupp hx).fderiv]
  obtain ⟨C, hC⟩ : ∃ C, C = Real.exp (-(Real.pi * d * K / 2)) * ∫ y : R2, ‖s y‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hI1 := integrable_weight_mul_helmholtzBound2D hk hd
  have hI2 := integrable_weight_mul_helmholtzBound2D hk (by positivity : 0 < d / 2)
  have hint : Integrable (fun ξ : ℝ =>
      E * ((4 * Real.pi * |ξ| + k) * helmholtzBound2D k d ξ) +
        C * ((4 * Real.pi * |ξ| + k) * helmholtzBound2D k (d / 2) ξ)) :=
    (hI1.const_mul E).add (hI2.const_mul C)
  rw [← hC]
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun ξ => ?_)).trans
    (le_of_eq ?_)
  · have hw : 0 ≤ 4 * Real.pi * |ξ| + k := by positivity
    refine (norm_weylIntegrandDeriv2D_le hk.le s hx0 ξ).trans ?_
    rcases le_or_gt |ξ| K with hξ | hξ
    · have h1 := helmholtzBound2D_le_of_le (k := k) hd.le
        (by rw [abs_of_nonneg hx0]; linarith) ξ
      have h2 := hE ξ hξ
      have := mul_nonneg hC0 (mul_nonneg hw (hB (d / 2) ξ))
      calc (4 * Real.pi * |ξ| + k) * helmholtzBound2D k (x 1) ξ * ‖spectralFactor2D k s ξ‖
          ≤ (4 * Real.pi * |ξ| + k) * helmholtzBound2D k d ξ * E :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hw) h2 (norm_nonneg _)
              (mul_nonneg hw (hB _ _))
        _ ≤ _ := by linarith [mul_comm E ((4 * Real.pi * |ξ| + k) * helmholtzBound2D k d ξ)]
    · have hPW := norm_spectralFactor2D_le k hs hsupp ξ
      have hm := helmholtzBound2D_mul_exp_le (k := k) ha hd.le hx ξ
      have htail := helmholtzBound2D_le_tail hk hd hK hξ
      have := mul_nonneg hE0 (mul_nonneg hw (hB d ξ))
      calc (4 * Real.pi * |ξ| + k) * helmholtzBound2D k (x 1) ξ * ‖spectralFactor2D k s ξ‖
          ≤ (4 * Real.pi * |ξ| + k) * helmholtzBound2D k (x 1) ξ *
              (Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2)) *
                ∫ y : R2, ‖s y‖) :=
            mul_le_mul_of_nonneg_left hPW (mul_nonneg hw (hB _ _))
        _ = (4 * Real.pi * |ξ| + k) * (helmholtzBound2D k (x 1) ξ *
              Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2))) *
                ∫ y : R2, ‖s y‖ := by ring
        _ ≤ (4 * Real.pi * |ξ| + k) * helmholtzBound2D k d ξ * ∫ y : R2, ‖s y‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hw) hL
        _ ≤ (4 * Real.pi * |ξ| + k) * (Real.exp (-(Real.pi * d * K / 2)) *
              helmholtzBound2D k (d / 2) ξ) * ∫ y : R2, ‖s y‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail hw) hL
        _ = C * ((4 * Real.pi * |ξ| + k) * helmholtzBound2D k (d / 2) ξ) := by
            rw [hC]; ring
        _ ≤ _ := by linarith
  · rw [integral_add (hI1.const_mul E) (hI2.const_mul C), integral_const_mul,
      integral_const_mul, hC]

/-! ### From the far-field data, at every point outside `B_{R+d}` -/

/-- The volume potential is invariant under a reflection `Q = toAxis2D x₀` applied to both the
point and the source: `u[s](x) = u[s ∘ Q](Q x)`. -/
theorem volumePotential2D_comp_toAxis2D (k : ℝ) (s : R2 → ℂ) (x₀ x : R2) :
    volumePotential2D k s x =
      volumePotential2D k (fun z => s (toAxis2D x₀ z)) (toAxis2D x₀ x) := by
  unfold volumePotential2D
  rw [← integral_comp_toAxis2D x₀ (fun y => green2D k (x - y) * s y)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  have h : ‖x - toAxis2D x₀ z‖ = ‖toAxis2D x₀ x - z‖ := by
    rw [← norm_toAxis2D x₀ (x - toAxis2D x₀ z), map_sub, toAxis2D_toAxis2D]
  unfold green2D
  rw [h]

/-- The constant `∫ (4π|ξ|+k) B_d` of the gradient bound. -/
def gradientIntegral2D (k d : ℝ) : ℝ :=
  ∫ ξ : ℝ, (4 * Real.pi * |ξ| + k) * helmholtzBound2D k d ξ

/-- The constant `∫ B_d` of the value bound. -/
def valueIntegral2D (k d : ℝ) : ℝ := ∫ ξ : ℝ, helmholtzBound2D k d ξ

theorem valueIntegral2D_nonneg (k d : ℝ) : 0 ≤ valueIntegral2D k d :=
  integral_nonneg fun ξ => by unfold helmholtzBound2D; positivity

theorem gradientIntegral2D_nonneg {k : ℝ} (hk : 0 ≤ k) (d : ℝ) : 0 ≤ gradientIntegral2D k d :=
  integral_nonneg fun ξ => by
    have := Real.pi_pos
    unfold helmholtzBound2D; positivity

/-- **Gradient of the near field from noisy far-field data on `S¹`.** Let `k > 0`,
`s ∈ L¹(ℝ²)` vanish outside `B_R`, `|∫ s(y) e^{-ik⟨y, ω⟩} dy| ≤ ε` for all unit `ω`. Then
`u = Φ_k * s` is differentiable at every `|x| ≥ R + d`, `d > 0`, and for `K ≥ k/π`, `0 < τ`,
`L = log(1 + 4πK/k) ≤ τ`:
`‖Du(x)‖ ≤ ε ^ (1 - L/τ) (‖s‖₁ e^{2kRe^τ}) ^ (L/τ) ∫ (4π|ξ|+k) B_d
  + e^{-π d K/2} ‖s‖₁ ∫ (4π|ξ|+k) B_{d/2}`. -/
theorem norm_fderiv_volumePotential2D_le_of_farField_of_norm {k : ℝ} (hk : 0 < k) {R : ℝ}
    (hR : 0 < R) {s : R2 → ℂ} (hs : Integrable s) (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0)
    {ε : ℝ}
    (hdata : ∀ ω : R2, ‖ω‖ = 1 →
      ‖∫ y : R2, s y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤ ε)
    {d : ℝ} (hd : 0 < d) {x : R2} (hx : R + d ≤ ‖x‖) {K τ : ℝ} (hK : k / Real.pi ≤ K)
    (hτ : 0 < τ) (hKτ : Real.log (1 + 4 * Real.pi * K / k) ≤ τ) :
    DifferentiableAt ℝ (volumePotential2D k s) x ∧
    ‖fderiv ℝ (volumePotential2D k s) x‖ ≤
      ε ^ (1 - Real.log (1 + 4 * Real.pi * K / k) / τ) *
          ((∫ y : R2, ‖s y‖) * Real.exp (2 * k * R * Real.exp τ)) ^
            (Real.log (1 + 4 * Real.pi * K / k) / τ) * gradientIntegral2D k d +
        Real.exp (-(Real.pi * d * K / 2)) * (∫ y : R2, ‖s y‖) * gradientIntegral2D k (d / 2) := by
  set Q := toAxis2D x with hQ
  have hsQ : Integrable (fun z => s (Q z)) :=
    ((measurePreserving_toAxis2D x).integrable_comp_emb (measurableEmbedding_toAxis2D x)).mpr hs
  have hsuppQ : ∀ z : R2, R < ‖z‖ → s (Q z) = 0 := fun z hz =>
    hsupp _ (by rw [norm_toAxis2D]; exact hz)
  have hdataQ : ∀ ω : R2, ‖ω‖ = 1 →
      ‖∫ z : R2, s (Q z) *
        Complex.exp (-(Complex.I * (k : ℂ) * ((⟪z, ω⟫ : ℝ) : ℂ)))‖ ≤ ε := by
    intro ω hω
    have h := hdata (Q ω) (by rw [norm_toAxis2D]; exact hω)
    rw [← integral_comp_toAxis2D x]
    refine le_of_eq_of_le ?_ h
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [toAxis2D_toAxis2D, inner_toAxis2D]
  have hL1 : (∫ z : R2, ‖s (Q z)‖) = ∫ y : R2, ‖s y‖ :=
    integral_comp_toAxis2D x (fun y => ‖s y‖)
  have hsupp1 : ∀ z : R2, R < z 1 → s (Q z) = 0 := fun z hz =>
    hsuppQ z (lt_of_lt_of_le hz ((le_abs_self _).trans (abs_le_norm_one z)))
  have hQx : R + d ≤ Q x 1 := by rw [hQ, toAxis2D_apply_self_one]; exact hx
  have hW := hasFDerivAt_volumePotential2D hk hsQ hR.le hd hsupp1 hQx
  have hfun : volumePotential2D k s = (volumePotential2D k fun z => s (Q z)) ∘ Q := by
    funext z
    exact volumePotential2D_comp_toAxis2D k s x z
  have hcomp := hW.comp x (Q.toContinuousLinearEquiv.hasFDerivAt)
  rw [hfun]
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [hcomp.fderiv]
  have hbound := norm_fderiv_volumePotential2D_le hk hsQ hR.le hd hsupp1 hQx hK
    (fun ξ hξ => norm_spectralFactor2D_le_of_farField hk hsQ hsuppQ hdataQ hτ hKτ hξ)
  rw [hW.fderiv, hL1] at hbound
  refine le_trans ?_ hbound
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  congr 1
  exact norm_toAxis2D x v

/-! ### The physical far field -/

/-- **The physical far field is the coefficient times the raw integral:**
`A[s](θ) = c_k ∫ s(y) e^{-ik⟨y, θ⟩} dy`, `c_k = e^{iπ/4}/√(8πk)`. -/
theorem farField2D_eq_coeff_mul_raw (k : ℝ) (s : R2 → ℂ) (θ : R2) :
    farField2D k s θ = farFieldCoeff2D k *
      ∫ y : R2, s y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, θ⟫ : ℝ) : ℂ))) := by
  rw [farField2D]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [mul_comm (s y), real_inner_comm]
  congr 2
  push_cast
  ring

/-- **Raw far-field bound from physical far-field data:** if `|A[s](θ)| ≤ ε` on `S¹` then
`|∫ s(y) e^{-ik⟨y, θ⟩} dy| ≤ √(8πk) ε` there (`|c_k| = 1/√(8πk)`). -/
theorem norm_rawFarField2D_le_of_farField2D {k : ℝ} (hk : 0 < k) {s : R2 → ℂ} {ε : ℝ}
    (hA : ∀ θ : R2, ‖θ‖ = 1 → ‖farField2D k s θ‖ ≤ ε) (θ : R2) (hθ : ‖θ‖ = 1) :
    ‖∫ y : R2, s y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, θ⟫ : ℝ) : ℂ)))‖ ≤
      Real.sqrt (8 * Real.pi * k) * ε := by
  have h := hA θ hθ
  rw [farField2D_eq_coeff_mul_raw, norm_mul, norm_farFieldCoeff2D] at h
  have hs : 0 < Real.sqrt (8 * Real.pi * k) := Real.sqrt_pos.2 (by positivity)
  rw [one_div, inv_mul_le_iff₀ hs] at h
  exact h

end MathlibExt.Analysis.Scattering.HelmholtzVolumeGradientBound2D
