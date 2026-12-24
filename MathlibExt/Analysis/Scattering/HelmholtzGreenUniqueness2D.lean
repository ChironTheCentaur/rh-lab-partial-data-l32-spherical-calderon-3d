/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
public import MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND

/-!
# `(Δ + k²) Φ_k = -δ` in `ℝ²`, the very-weak equation for the scattered field, and uniqueness

Rung R5e-3 of the 2D forward theory (diffraction-tomography link 5). The 2D outgoing Green's
function `Φ_k = (i/4) H₀⁽¹⁾(k|·|)` (`green2D`, R5a) is a fundamental solution of the Helmholtz
operator, so a 2D volume potential solves `(Δ + k²) u = -s` very weakly; for a homogeneous
Lippmann–Schwinger solution this is `Δ u^s + k²(1 + 1_X η) u^s = 0`, and the unique continuation
result of `BoundedContrastUniqueContinuationND` (any dimension) then forces `u = 0` once the far
field vanishes.

## Main results

* `integral_dampedGreen2D_mul_schwartz`: for `Re α > 0` and a Schwartz `f`,
  `∫ G_α (-Δf + α² f) = f(0)`, i.e. `(-Δ + α²) G_α = δ`, from `𝓕 G_α = 1/(4π²|ξ|² + α²)`.
* `integral_green2D_helmholtz`: **`∫ Φ_k (Δφ + k²φ) = -φ(0)`** for every smooth compactly supported
  `φ` and `k > 0` (limiting absorption `α = γ - ik`, `γ → 0⁺`, dominated by `C |x|^{-1/2}`).
* `integral_volumePotential2D_helmholtz`: for every `s ∈ L¹(ℝ²)`,
  `∫ (Φ_k * s)(Δφ + k²φ) = -∫ s φ` (Fubini with the uniform majorant `greenMajorant`).
* `memLp_volumePotential2D_of_eq_zero`: an `L²` source vanishing outside `closedBall 0 R` whose
  potential vanishes outside the same ball has potential in `L²(ℝ²)` (Cauchy–Schwarz inside).
* `scatteredField2D_isVeryWeakSol`: `V_k η u = u` ⇒
  `∫ u^s (Δφ + k²(1 + 1_X η) φ) = 0` for every test function `φ`.
* `eq_zero_of_lsOp2D_eq_self_of_lsFarField2D_eq_zero`: bounded `η`, `V_k η u = u` and zero far
  field on `S¹` ⇒ `u = 0`.
* `isUnit_one_sub_lsOp2D_of_lsFarField2D_eq_zero`: if every homogeneous solution has zero far
  field (the R5e-2 energy identity, for passive `η`), `1 - V_k η` is invertible on `L²(X)`.

## Route

Fourier, not polar coordinates: `𝓕 (Δf) = -4π²|ξ|² 𝓕 f` (Mathlib's
`laplacian_eq_fourierMultiplierCLM`) and the self-adjointness `∫ 𝓕 G · g = ∫ G · 𝓕 g` turn
`∫ G_α (-Δf + α² f)` into `∫ 𝓕⁻ f = f(0)`; then `G_{γ - ik} → Φ_k` pointwise
(`tendsto_dampedGreen2D`) with `‖G_{γ-ik}(x)‖ ≤ (2k|x|)^{-1/2} √π/(2π)` (R5d-1). No small-`r`
asymptotics of `H₀` are needed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace FourierTransform
open MeasureTheory Complex Filter Topology Set Metric Laplacian SchwartzMap
open MathlibExt.Analysis.Scattering.HankelGreen2D MathlibExt.Analysis.Scattering.DampedGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D

theorem fourier_laplacian_schwartz (f : 𝓢(R2, ℂ)) (ξ : R2) :
    𝓕 (Δ f) ξ = -(((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 f ξ := by
  rw [laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul, fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq]
  rw [smul_apply, smulLeftCLM_apply_apply (by fun_prop)]
  simp [Complex.real_smul]
  ring

theorem fourierInv_laplacian_schwartz (f : 𝓢(R2, ℂ)) (ξ : R2) :
    𝓕⁻ (Δ f) ξ = -(((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕⁻ f ξ := by
  rw [fourierInv_coe, fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_neg, ← fourier_coe, ← fourier_coe, fourier_laplacian_schwartz,
    norm_neg]

theorem integral_fourierInv_schwartz (f : 𝓢(R2, ℂ)) : ∫ ξ, 𝓕⁻ f ξ = f 0 := by
  have h := congrArg (fun g : 𝓢(R2, ℂ) => g 0)
    (FourierTransform.fourier_fourierInv_eq (E := 𝓢(R2, ℂ)) (F := 𝓢(R2, ℂ)) f)
  change (𝓕 (𝓕⁻ f) : 𝓢(R2, ℂ)) 0 = f 0 at h
  rw [← h, fourier_coe, Real.fourier_eq]
  simp

/-- **`(-Δ + α²) G_α = δ` for `Re α > 0`:** `∫ G_α (-Δf + α² f) = f(0)` for every Schwartz `f`. -/
theorem integral_dampedGreen2D_mul_schwartz {α : ℂ} (hα : 0 < α.re) (f : 𝓢(R2, ℂ)) :
    ∫ x, dampedGreen2D α x * (-(Δ f x) + α ^ 2 * f x) = f 0 := by
  set ψ : 𝓢(R2, ℂ) := -(Δ f) + α ^ 2 • f with hψ_def
  have hψ : ∀ x, ψ x = -(Δ f x) + α ^ 2 * f x := fun x => by simp [hψ_def]
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ R2)
    (μ := volume) (ν := volume) (f := dampedGreen2D α) (g := ((𝓕⁻ ψ : 𝓢(R2, ℂ)) : R2 → ℂ))
    Real.continuous_fourierChar continuous_inner (integrable_dampedGreen2D hα) (𝓕⁻ ψ).integrable
  have key' : ∫ ξ, 𝓕 (dampedGreen2D α) ξ * 𝓕⁻ ψ ξ =
      ∫ x, dampedGreen2D α x * 𝓕 ((𝓕⁻ ψ : 𝓢(R2, ℂ)) : R2 → ℂ) x := by
    simp only [smul_eq_mul, flip_innerₗ] at key
    exact key
  rw [← fourier_coe, FourierTransform.fourier_fourierInv_eq] at key'
  simp_rw [← hψ]
  rw [← key', ← integral_fourierInv_schwartz f]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hinv : 𝓕⁻ ψ ξ = ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) + α ^ 2) * 𝓕⁻ f ξ := by
    rw [hψ_def, FourierTransform.fourierInv_add, FourierTransform.fourierInv_neg,
      FourierTransform.fourierInv_smul]
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
    rw [fourierInv_laplacian_schwartz]
    push_cast; ring
  simp only
  rw [fourier_dampedGreen2D hα, hinv, ← mul_assoc, inv_mul_cancel₀ (quadric_ne_zero hα ξ), one_mul]

theorem laplacian_eq_zero_of_iteratedFDeriv_eq_zero {φ : R2 → ℂ} {x : R2}
    (h : iteratedFDeriv ℝ 2 φ x = 0) : Δ φ x = 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [h]

theorem hasCompactSupport_laplacian {φ : R2 → ℂ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (Δ φ) :=
  (hφc.iteratedFDeriv 2).mono fun _ hx h0 => hx (laplacian_eq_zero_of_iteratedFDeriv_eq_zero h0)

theorem laplacian_comp_add_right (φ : R2 → ℂ) (y x : R2) :
    Δ (fun z => φ (z + y)) x = Δ φ (x + y) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only
  rw [iteratedFDeriv_comp_add_right']

/-- Pointwise bound `‖G_α(x)‖ ≤ C_k |x|^{-1/2}` for `Re α ≥ 0`, `k ≤ ‖α‖` (also at `x = 0`). -/
theorem norm_dampedGreen2D_le_rpow {α : ℂ} (hα : 0 ≤ α.re) {k : ℝ} (hk : 0 < k) (hkα : k ≤ ‖α‖)
    (x : R2) :
    ‖dampedGreen2D α x‖ ≤
      (2 * k) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi / (2 * Real.pi) * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [dampedGreen2D]
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := norm_dampedGreen2D_le_of_le hα hk hkα hx' (le_refl ‖x‖)
  rw [Real.mul_rpow (by positivity) hx'.le] at h
  calc _ ≤ _ := h
    _ = _ := by ring

theorem ae_ne_zero_R2 : ∀ᵐ x : R2, x ≠ 0 := by
  rw [ae_iff]
  simp

/-- **`(Δ + k²) Φ_k = -δ` in distributions on `ℝ²`:** for `k > 0` and every smooth compactly
supported `φ`, `∫ Φ_k (Δφ + k²φ) = -φ(0)`, where `Φ_k = (i/4) H₀⁽¹⁾(k|·|)` is `green2D k`. -/
theorem integral_green2D_helmholtz {k : ℝ} (hk : 0 < k) {φ : R2 → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ x, green2D k x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = -φ 0 := by
  set f : 𝓢(R2, ℂ) := hφc.toSchwartzMap hφ with hf_def
  have hfφ : ∀ x, f x = φ x := fun x => rfl
  have hΔ : ∀ x, Δ f x = Δ φ x := fun x => by rw [laplacian_apply]; rfl
  set a : ℝ → ℂ := fun γ => (γ : ℂ) - I * k with ha_def
  have hlim : Tendsto (fun γ : ℝ => ∫ x, dampedGreen2D (a γ) x * (-(Δ φ x) + a γ ^ 2 * φ x))
      (𝓝[>] 0) (𝓝 (∫ x, green2D k x * (-(Δ φ x) + (-(I * k)) ^ 2 * φ x))) := by
    set C : ℝ := (2 * k) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi / (2 * Real.pi)
    set g : R2 → ℝ := fun x => ‖Δ φ x‖ + (1 + k ^ 2) * ‖φ x‖ with hg_def
    have hΔc : Continuous (Δ φ) := by
      have : Continuous (fun x => Δ f x) := (Δ f).continuous
      simpa [hΔ] using this
    have hgc : Continuous g := by
      simp only [hg_def]; have := hφ.continuous; fun_prop
    have hgs : HasCompactSupport g := by
      have h1 : HasCompactSupport fun x => ‖Δ φ x‖ := (hasCompactSupport_laplacian hφc).norm
      have h2 : HasCompactSupport fun x => (1 + k ^ 2) * ‖φ x‖ :=
        HasCompactSupport.mul_left (f' := fun x => ‖φ x‖) hφc.norm
      exact h1.add h2
    have hbound : Integrable (fun x : R2 => C * ‖x‖ ^ (-(1 / 2 : ℝ)) * g x) := by
      have hloc : LocallyIntegrable (fun x : R2 => C * ‖x‖ ^ (-(1 / 2 : ℝ))) volume := by
        refine locallyIntegrable_of_norm_le_rpow (by simp) (α := 1 / 2) (C := C)
          (by simp; norm_num) (Eventually.of_forall fun x => ?_)
          ((measurable_norm.pow_const _).const_mul C).aestronglyMeasurable
        rw [Real.norm_of_nonneg (by positivity)]
      have hK := hgs.isCompact
      refine IntegrableOn.integrable_of_forall_notMem_eq_zero
        ((hloc.integrableOn_isCompact hK).mul_continuousOn hgc.continuousOn hK) fun x hx => ?_
      simp [image_eq_zero_of_notMem_tsupport hx]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbound ?_
    · exact Eventually.of_forall fun γ => ((measurable_dampedGreen2D _).aestronglyMeasurable).mul
        ((hΔc.neg.add (continuous_const.mul hφ.continuous)).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
        with γ (hγ : 0 < γ) hγ1
      refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      have hG := norm_dampedGreen2D_le_rpow (α := a γ) (by simpa [ha_def] using hγ.le) hk
        (norm_sub_I_mul_ge hk γ) x
      have ha2 : ‖a γ ^ 2‖ ≤ 1 + k ^ 2 := by
        rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [ha_def, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
        nlinarith [hγ1.2, hγ1.1]
      have hrest : ‖-(Δ φ x) + a γ ^ 2 * φ x‖ ≤ g x := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_mul]
        simp only [hg_def]
        gcongr
      calc ‖dampedGreen2D (a γ) x‖ * ‖-(Δ φ x) + a γ ^ 2 * φ x‖
          ≤ (C * ‖x‖ ^ (-(1 / 2 : ℝ))) * g x :=
            mul_le_mul hG hrest (norm_nonneg _) (by positivity)
        _ = C * ‖x‖ ^ (-(1 / 2 : ℝ)) * g x := rfl
    · filter_upwards [ae_ne_zero_R2] with x hx
      refine (tendsto_dampedGreen2D hk hx).mul (tendsto_const_nhds.add (Tendsto.mul ?_
        tendsto_const_nhds))
      have hc : Continuous fun γ : ℝ => a γ ^ 2 := by simp only [ha_def]; fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [ha_def] using this
  have hval : ∀ γ ∈ Ioi (0 : ℝ),
      ∫ x, dampedGreen2D (a γ) x * (-(Δ φ x) + a γ ^ 2 * φ x) = φ 0 := by
    intro γ hγ
    have hre : 0 < (a γ).re := by simpa [ha_def] using hγ
    have := integral_dampedGreen2D_mul_schwartz hre f
    simpa [hΔ, hfφ] using this
  have hlim' : Tendsto (fun γ : ℝ => ∫ x, dampedGreen2D (a γ) x * (-(Δ φ x) + a γ ^ 2 * φ x))
      (𝓝[>] 0) (𝓝 (φ 0)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun γ hγ => (hval γ hγ).symm)
  have heq := tendsto_nhds_unique hlim hlim'
  have hneg : (fun x => green2D k x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) =
      fun x => -(green2D k x * (-(Δ φ x) + (-(I * k)) ^ 2 * φ x)) := by
    funext x
    have : (-(I * (k : ℂ))) ^ 2 = -(k : ℂ) ^ 2 := by rw [neg_sq, mul_pow, I_sq]; ring
    rw [this]; ring
  rw [hneg, integral_neg, heq]

/-- The translated form: `∫ Φ_k(x - y) (Δφ + k²φ)(x) dx = -φ(y)`. -/
theorem integral_green2D_sub_helmholtz {k : ℝ} (hk : 0 < k) {φ : R2 → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (y : R2) :
    ∫ x, green2D k (x - y) * (Δ φ x + (k : ℂ) ^ 2 * φ x) = -φ y := by
  have hφy : ContDiff ℝ (⊤ : ℕ∞) (fun z => φ (z + y)) := hφ.comp (contDiff_id.add contDiff_const)
  have hφyc : HasCompactSupport (fun z => φ (z + y)) :=
    hφc.comp_homeomorph (Homeomorph.addRight y)
  have h := integral_green2D_helmholtz hk hφy hφyc
  simp only [laplacian_comp_add_right, zero_add] at h
  have ht := integral_sub_right_eq_self (μ := volume)
    (fun x => green2D k x * (Δ φ (x + y) + (k : ℂ) ^ 2 * φ (x + y))) y
  simp only [sub_add_cancel] at ht
  rw [← h, ← ht]

/-- The global kernel majorant: `‖Φ_k(z)‖ ≤ C (1 + 1_{B(0,1)}(z) |z|^{-1/4})`. -/
def greenMajorant (k : ℝ) (z : R2) : ℝ :=
  1 / 4 * hankelSmallConst (1 / 4) * k ^ (-(1 / 4 : ℝ)) *
    (1 + (ball (0 : R2) 1).indicator (fun z => ‖z‖ ^ (-(1 / 4 : ℝ))) z)

theorem integrable_indicator_rpow_ball :
    Integrable ((ball (0 : R2) 1).indicator (fun z => ‖z‖ ^ (-(1 / 4 : ℝ)))) := by
  rw [integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (by simp) (α := 1 / 4) (C := 1) (by simp; norm_num)
    (Eventually.of_forall fun x => ?_) (measurable_norm.pow_const _).aestronglyMeasurable
  rw [Real.norm_of_nonneg (by positivity), one_mul]

theorem norm_green2D_le_greenMajorant {k : ℝ} (hk : 0 < k) (z : R2) :
    ‖green2D k z‖ ≤ greenMajorant k z := by
  have h := norm_green2D_le_rpow hk z
  have hC : 0 ≤ 1 / 4 * hankelSmallConst (1 / 4) * k ^ (-(1 / 4 : ℝ)) := by
    have := hankelSmallConst_nonneg (θ := 1 / 4) (by norm_num)
    have := Real.rpow_nonneg hk.le (-(1 / 4 : ℝ))
    positivity
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
  by_cases hz : z ∈ ball (0 : R2) 1
  · rw [Set.indicator_of_mem hz]; linarith
  · rw [Set.indicator_of_notMem hz, add_zero]
    have : 1 ≤ ‖z‖ := by simpa using hz
    exact Real.rpow_le_one_of_one_le_of_nonpos this (by norm_num)

theorem greenMajorant_eq (k : ℝ) (z : R2) :
    greenMajorant k z = 1 / 4 * hankelSmallConst (1 / 4) * k ^ (-(1 / 4 : ℝ)) +
      1 / 4 * hankelSmallConst (1 / 4) * k ^ (-(1 / 4 : ℝ)) *
        (ball (0 : R2) 1).indicator (fun z => ‖z‖ ^ (-(1 / 4 : ℝ))) z := by
  rw [greenMajorant]; ring

theorem measurable_greenMajorant (k : ℝ) : Measurable (greenMajorant k) := by
  unfold greenMajorant
  exact measurable_const.mul (measurable_const.add
    ((measurable_norm.pow_const _).indicator measurableSet_ball))

/-- **Uniform pairing bound**: for `ψ` continuous with compact support, the translates of the
kernel majorant pair with `‖ψ‖` integrably, uniformly in the translation. -/
theorem exists_integral_greenMajorant_mul_le {k : ℝ} (hk : 0 < k) {ψ : R2 → ℂ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) :
    ∃ K : ℝ, ∀ y : R2, Integrable (fun x => greenMajorant k (x - y) * ‖ψ x‖) ∧
      ∫ x, greenMajorant k (x - y) * ‖ψ x‖ ≤ K := by
  obtain ⟨M, hM⟩ := hψ.bounded_above_of_compact_support hψc
  set C : ℝ := 1 / 4 * hankelSmallConst (1 / 4) * k ^ (-(1 / 4 : ℝ))
  set ind : R2 → ℝ := (ball (0 : R2) 1).indicator (fun z => ‖z‖ ^ (-(1 / 4 : ℝ)))
  have hψi : Integrable fun x => ‖ψ x‖ := (hψ.integrable_of_hasCompactSupport hψc).norm
  refine ⟨(C * ∫ x, ‖ψ x‖) + C * (M * ∫ z, ind z), fun y => ?_⟩
  have h2 : Integrable fun x => ind (x - y) * ‖ψ x‖ :=
    (integrable_indicator_rpow_ball.comp_sub_right y).mul_bdd hψ.norm.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using hM x)
  have hsplit : (fun x => greenMajorant k (x - y) * ‖ψ x‖) =
      fun x => C * ‖ψ x‖ + C * (ind (x - y) * ‖ψ x‖) := by
    funext x; rw [greenMajorant_eq]; ring
  have hint : Integrable fun x => greenMajorant k (x - y) * ‖ψ x‖ := by
    rw [hsplit]; exact (hψi.const_mul C).add (h2.const_mul C)
  refine ⟨hint, ?_⟩
  have hC : 0 ≤ C := by
    have := hankelSmallConst_nonneg (θ := 1 / 4) (by norm_num)
    have := Real.rpow_nonneg hk.le (-(1 / 4 : ℝ))
    positivity
  have hind0 : ∀ z, 0 ≤ ind z := fun z => by
    simp only [ind]; exact Set.indicator_nonneg (fun z _ => by positivity) z
  have hkey : ∫ x, ind (x - y) * ‖ψ x‖ ≤ M * ∫ z, ind z := by
    calc ∫ x, ind (x - y) * ‖ψ x‖ ≤ ∫ x, ind (x - y) * M :=
          integral_mono h2 ((integrable_indicator_rpow_ball.comp_sub_right y).mul_const M)
            fun x => mul_le_mul_of_nonneg_left (by simpa using hM x) (hind0 _)
      _ = M * ∫ z, ind z := by
          rw [integral_mul_const, integral_sub_right_eq_self (fun z => ind z) y, mul_comm]
  calc ∫ x, greenMajorant k (x - y) * ‖ψ x‖
      = ∫ x, (C * ‖ψ x‖ + C * (ind (x - y) * ‖ψ x‖)) := by rw [hsplit]
    _ = (C * ∫ x, ‖ψ x‖) + C * ∫ x, ind (x - y) * ‖ψ x‖ := by
        rw [integral_add (hψi.const_mul C) (h2.const_mul C), integral_const_mul,
          integral_const_mul]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hkey hC]

theorem continuous_laplacian {φ : R2 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) : Continuous (Δ φ) := by
  have : Continuous fun x => Δ (hφc.toSchwartzMap hφ) x := (Δ (hφc.toSchwartzMap hφ)).continuous
  simp only [laplacian_apply] at this
  exact this

/-- Fubini integrability for the pairing of a 2D volume potential with a test function. -/
theorem integrable_prod_green2D_source {k : ℝ} (hk : 0 < k) {s : R2 → ℂ} (hs : Integrable s)
    {ψ : R2 → ℂ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun p : R2 × R2 => green2D k (p.1 - p.2) * s p.2 * ψ p.1)
      ((volume : Measure R2).prod volume) := by
  obtain ⟨K, hK⟩ := exists_integral_greenMajorant_mul_le hk hψ hψc
  have hm : AEStronglyMeasurable (fun p : R2 × R2 => green2D k (p.1 - p.2) * s p.2 * ψ p.1)
      ((volume : Measure R2).prod volume) :=
    ((((measurable_green2D k).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
      hs.aestronglyMeasurable.comp_snd).mul hψ.aestronglyMeasurable.comp_fst
  have hpt : ∀ x y : R2, ‖green2D k (x - y) * s y * ψ x‖ ≤
      ‖s y‖ * (greenMajorant k (x - y) * ‖ψ x‖) := fun x y => by
    rw [norm_mul, norm_mul]
    have := norm_green2D_le_greenMajorant hk (x - y)
    have h0 := norm_nonneg (s y)
    have h1 := norm_nonneg (ψ x)
    calc ‖green2D k (x - y)‖ * ‖s y‖ * ‖ψ x‖ ≤ greenMajorant k (x - y) * ‖s y‖ * ‖ψ x‖ := by
          gcongr
      _ = _ := by ring
  rw [integrable_prod_iff' hm]
  refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
  · refine ((hK y).1.const_mul ‖s y‖).mono' ?_ (Eventually.of_forall fun x => hpt x y)
    have hmy : AEStronglyMeasurable (fun x : R2 => green2D k (x - y) * s y * ψ x) volume :=
      (((measurable_green2D k).comp (measurable_id.sub_const y)).aestronglyMeasurable.mul
        aestronglyMeasurable_const).mul hψ.aestronglyMeasurable
    exact hmy
  · refine (hs.norm.mul_const K).mono' hm.norm.prod_swap.integral_prod_right'
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    calc ∫ x, ‖green2D k (x - y) * s y * ψ x‖
        ≤ ∫ x, ‖s y‖ * (greenMajorant k (x - y) * ‖ψ x‖) :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
            ((hK y).1.const_mul _) (Eventually.of_forall fun x => hpt x y)
      _ = ‖s y‖ * ∫ x, greenMajorant k (x - y) * ‖ψ x‖ := integral_const_mul _ _
      _ ≤ ‖s y‖ * K := mul_le_mul_of_nonneg_left (hK y).2 (norm_nonneg _)

/-- **`(Δ + k²) (Φ_k * s) = -s` in distributions**, for every `s ∈ L¹(ℝ²)`: the 2D volume potential
`u = Φ_k * s` satisfies `∫ u (Δφ + k²φ) = -∫ s φ` for every smooth compactly supported `φ`, and the
pairing is absolutely integrable. -/
theorem integral_volumePotential2D_helmholtz {k : ℝ} (hk : 0 < k) {s : R2 → ℂ} (hs : Integrable s)
    {φ : R2 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x => volumePotential2D k s x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) ∧
      ∫ x, volumePotential2D k s x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = -∫ y, s y * φ y := by
  set ψ : R2 → ℂ := fun x => Δ φ x + (k : ℂ) ^ 2 * φ x with hψ_def
  have hψ : Continuous ψ := (continuous_laplacian hφ hφc).add (continuous_const.mul hφ.continuous)
  have hψc : HasCompactSupport ψ := (hasCompactSupport_laplacian hφc).add hφc.mul_left
  have hint := integrable_prod_green2D_source hk hs hψ hψc
  have h1 : (fun x => volumePotential2D k s x * ψ x) =
      fun x => ∫ y, green2D k (x - y) * s y * ψ x := by
    funext x; rw [volumePotential2D, ← integral_mul_const]
  refine ⟨?_, ?_⟩
  · rw [h1]; exact hint.integral_prod_left
  · change ∫ x, volumePotential2D k s x * ψ x = _
    rw [h1, integral_integral_swap (f := fun x y => green2D k (x - y) * s y * ψ x) hint,
      ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h2 : (fun x => green2D k (x - y) * s y * ψ x) =
        fun x => s y * (green2D k (x - y) * ψ x) := by funext x; ring
    simp only [h2]
    rw [integral_const_mul, integral_green2D_sub_helmholtz hk hφ hφc y]
    ring

theorem green2D_sub_comm (k : ℝ) (x y : R2) : green2D k (x - y) = green2D k (y - x) := by
  simp only [green2D, norm_sub_rev]

/-- **Pointwise bound inside the ball** (Cauchy–Schwarz): for `s ∈ L²` vanishing outside
`closedBall 0 R` and `‖x‖ ≤ R`, `‖(Φ_k * s)(x)‖ₑ ≤ (∫_{B(0,2R+1)} |Φ_k|²)^{1/2} ‖s‖₂`. -/
theorem enorm_volumePotential2D_le {k : ℝ} {s : R2 → ℂ} (hs : AEStronglyMeasurable s) {R : ℝ}
    (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {x : R2} (hx : ‖x‖ ≤ R) :
    ‖volumePotential2D k s x‖ₑ ≤ greenL2Mass k R ^ (1 / 2 : ℝ) * eLpNorm s 2 volume := by
  set B := closedBall (0 : R2) R
  set f : R2 → ℝ≥0∞ := B.indicator fun y => ‖green2D k (x - y)‖ₑ
  have hfm : AEMeasurable f := (((measurable_green2D k).comp
    (measurable_const.sub measurable_id)).eNorm.indicator measurableSet_closedBall).aemeasurable
  have hgm : AEMeasurable fun y => ‖s y‖ₑ := hs.eNorm
  have hpt : ∀ y, ‖green2D k (x - y) * s y‖ₑ = (f * fun y => ‖s y‖ₑ) y := fun y => by
    simp only [Pi.mul_apply, f, eNorm_mul]
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hsupp y (by simpa [B] using hy)]; simp
  have hf2 : ∫⁻ y, f y ^ (2 : ℝ) ≤ greenL2Mass k R := by
    have : ∀ y, f y ^ (2 : ℝ) = B.indicator (fun y => ‖green2D k (y - x)‖ₑ ^ (2 : ℝ)) y := by
      intro y
      by_cases hy : y ∈ B
      · simp [f, Set.indicator_of_mem hy, green2D_sub_comm k x y]
      · simp [f, Set.indicator_of_notMem hy]
    simp_rw [this]
    rw [lintegral_indicator measurableSet_closedBall]
    exact lintegral_green2D_sub_sq_le (fun _ h => h) hx
  have hs2 : (∫⁻ y, ‖s y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = eLpNorm s 2 volume := by
    rw [← eLpNorm_two_rpow_eq hs, ← ENNReal.rpow_mul]; norm_num
  calc ‖volumePotential2D k s x‖ₑ ≤ ∫⁻ y, ‖green2D k (x - y) * s y‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ y, (f * fun y => ‖s y‖ₑ) y := by simp_rw [hpt]
    _ ≤ (∫⁻ y, f y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ y, ‖s y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hfm hgm
    _ ≤ greenL2Mass k R ^ (1 / 2 : ℝ) * eLpNorm s 2 volume := by
        rw [hs2]; gcongr

/-- **The 2D volume potential of an `L²` source is in `L²(ℝ²)` once it vanishes outside the
ball** (Rellich gives that). -/
theorem memLp_volumePotential2D_of_eq_zero {k : ℝ} (hk : 0 < k) {s : R2 → ℂ}
    (hs2 : MemLp s 2) {R : ℝ} (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0)
    (hw : ∀ x : R2, R < ‖x‖ → volumePotential2D k s x = 0) :
    MemLp (volumePotential2D k s) 2 := by
  set C : ℝ≥0∞ := greenL2Mass k R ^ (1 / 2 : ℝ) * eLpNorm s 2 volume
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (greenL2Mass_lt_top hk R).ne) hs2.eLpNorm_ne_top
  have hm : AEStronglyMeasurable (volumePotential2D k s) := by
    have hF : AEStronglyMeasurable (fun p : R2 × R2 => green2D k (p.1 - p.2) * s p.2)
        ((volume : Measure R2).prod volume) :=
      (((measurable_green2D k).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
        hs2.aestronglyMeasurable.comp_snd
    exact hF.integral_prod_right'
  have hg : MemLp ((closedBall (0 : R2) R).indicator fun _ => C.toReal) 2 :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet _
      (Or.inr measure_closedBall_lt_top.ne)
  refine hg.mono' hm (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ closedBall (0 : R2) R
  · rw [Set.indicator_of_mem hx]
    have hx' : ‖x‖ ≤ R := by simpa using hx
    have h := enorm_volumePotential2D_le hs2.aestronglyMeasurable hsupp hx' (k := k)
    rw [← ofReal_norm] at h
    exact (ENNReal.ofReal_le_iff_le_toReal hC).1 h
  · rw [Set.indicator_of_notMem hx, hw x (by simpa using hx), norm_zero]

/-- **The very-weak Helmholtz equation for the 2D scattered field of a homogeneous solution:** if
`V_k η u = u`, then `w = u^s` satisfies `∫ w (Δφ + k²(1 + 1_X η) φ) = 0` for every smooth compactly
supported `φ` (the form `helmholtz_unique_continuation` accepts). -/
theorem scatteredField2D_isVeryWeakSol {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X)
    {R : ℝ} (hXsub : X ⊆ closedBall (0 : R2) R) {η u : Lp ℂ 2 (volX X)}
    (hV : lsOp2D hk hX hXsub η u = u) {φ : R2 → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, scatteredField2D k η u x *
      (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : R2 → ℂ) x) * φ x) = 0 := by
  set s := lsSource2D (X := X) k η u with hs_def
  set w := scatteredField2D k η u with hw_def
  have hs1 : Integrable s := integrable_lsSource2D hX k η u
  have huw : ∀ᵐ x ∂volX X, (u : R2 → ℂ) x = w x := by
    filter_upwards [lsOp2D_ae_eq_scatteredField2D hk hX hXsub η u] with x hx
    rw [hV] at hx; exact hx
  have huw' : ∀ᵐ x, x ∈ X → (u : R2 → ℂ) x = w x := (ae_restrict_iff' hX).1 huw
  obtain ⟨hI, hval⟩ := integral_volumePotential2D_helmholtz hk hs1 hφ hφc
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hsφ : Integrable fun x => s x * φ x :=
    hs1.mul_bdd hφ.continuous.aestronglyMeasurable (Eventually.of_forall hM)
  have hJ : (fun x => w x * ((k : ℂ) ^ 2 * X.indicator (η : R2 → ℂ) x * φ x)) =ᵐ[volume]
      fun x => s x * φ x := by
    filter_upwards [huw'] with x hx
    by_cases hxX : x ∈ X
    · simp only [hs_def, lsSource2D, Set.indicator_of_mem hxX, hx hxX]
      push_cast; ring
    · simp [hs_def, lsSource2D, Set.indicator_of_notMem hxX]
  have hsplit : (fun x => w x * (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : R2 → ℂ) x) * φ x)) =
      fun x => w x * (Δ φ x + (k : ℂ) ^ 2 * φ x) +
        w x * ((k : ℂ) ^ 2 * X.indicator (η : R2 → ℂ) x * φ x) := by
    funext x; ring
  have hI' : Integrable fun x => w x * (Δ φ x + (k : ℂ) ^ 2 * φ x) := hI
  rw [hsplit, integral_add hI' (hsφ.congr hJ.symm), integral_congr_ae hJ]
  have hval' : ∫ x, w x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = -∫ y, s y * φ y := hval
  rw [hval']; ring

/-- **2D uniqueness glue (R5e-3):** for `k > 0` and a bounded contrast `η` on `X ⊆ closedBall 0 R`,
a homogeneous Lippmann–Schwinger solution `u = V_k η u` whose far field vanishes on `S¹` is zero.
(The vanishing far field is what the energy identity, rung R5e-2, gives for passive `η`.) -/
theorem eq_zero_of_lsOp2D_eq_self_of_lsFarField2D_eq_zero {k : ℝ} (hk : 0 < k) {X : Set R2}
    (hX : MeasurableSet X) {R : ℝ} (hXsub : X ⊆ closedBall (0 : R2) R) (hR : 0 ≤ R)
    {η u : Lp ℂ 2 (volX X)} {B : ℝ} (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B)
    (hV : lsOp2D hk hX hXsub η u = u)
    (hff : ∀ θ : R2, ‖θ‖ = 1 → lsFarField2D k η u θ = 0) : u = 0 := by
  set s := lsSource2D (X := X) k η u with hs_def
  set w := scatteredField2D k η u with hw_def
  have hs2 : MemLp s 2 := memLp_lsSource2D_of_bounded hX k η u hB
  have hw0 : ∀ x : R2, R < ‖x‖ → w x = 0 := fun x hx =>
    scatteredField2D_eq_zero_of_lsFarField2D_eq_zero hk hX hXsub hR η u hB hff hx
  have hwL2 : MemLp w 2 :=
    memLp_volumePotential2D_of_eq_zero hk hs2 (fun y hy => lsSource2D_eq_zero hXsub k η u hy) hw0
  have huw : ∀ᵐ x ∂volX X, (u : R2 → ℂ) x = w x := by
    filter_upwards [lsOp2D_ae_eq_scatteredField2D hk hX hXsub η u] with x hx
    rw [hV] at hx; exact hx
  have hηm : AEStronglyMeasurable (X.indicator (η : R2 → ℂ)) :=
    (aestronglyMeasurable_indicator_iff hX).2 (Lp.aestronglyMeasurable η)
  have hηb : ∀ᵐ x, ‖X.indicator (η : R2 → ℂ) x‖ ≤ max B 0 := by
    filter_upwards [(ae_restrict_iff' hX).1 hB] with x hx
    by_cases hxX : x ∈ X
    · rw [Set.indicator_of_mem hxX]; exact (hx hxX).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hxX, norm_zero]; exact le_max_right _ _
  have hwz : w =ᵐ[volume] 0 :=
    helmholtz_unique_continuation (c := 0) (R := R) hwL2
      (Eventually.of_forall fun x hx => hw0 x (by simpa using hx)) hηm hηb
      fun φ hφ hφc => scatteredField2D_isVeryWeakSol hk hX hXsub hV hφ hφc
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [huw, ae_restrict_of_ae hwz] with x h1 h2
  rw [h1, h2]

/-- **Invertibility from far-field vanishing (R5e-4 interface):** if every homogeneous solution of
the 2D Lippmann–Schwinger equation has zero far field (R5e-2, energy identity, for passive `η`),
then `1 - V_k η` is invertible on `L²(X)` for bounded `η`. -/
theorem isUnit_one_sub_lsOp2D_of_lsFarField2D_eq_zero {k : ℝ} (hk : 0 < k) {X : Set R2}
    (hX : MeasurableSet X) {R : ℝ} (hXsub : X ⊆ closedBall (0 : R2) R) (hR : 0 ≤ R)
    {η : Lp ℂ 2 (volX X)} {B : ℝ} (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B)
    (hff : ∀ u : Lp ℂ 2 (volX X), lsOp2D hk hX hXsub η u = u →
      ∀ θ : R2, ‖θ‖ = 1 → lsFarField2D k η u θ = 0) :
    IsUnit (1 - lsOp2D hk hX hXsub η) :=
  (isUnit_one_sub_lsOp2D_iff hk hX hXsub η).2 fun u hu =>
    eq_zero_of_lsOp2D_eq_self_of_lsFarField2D_eq_zero hk hX hXsub hR hB hu (hff u hu)

end MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D
