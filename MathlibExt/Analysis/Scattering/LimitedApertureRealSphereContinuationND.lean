/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
public import MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND

/-!
# Quantitative Limited-Aperture Real-Patch `S^{d-1}` → `L²(ℝᵈ)` Logarithmic Stability (`∀ d ≥ 3`)

Track A Central Spine **Step 14**: upgrades Step 12's full-sphere real-`S^{d-1}` quantitative
continuation to **ARBITRARY LIMITED-APERTURE DETECTOR PATCHES** `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}`
(`φ₁ < φ₂`, `θ₁ < θ₂` arbitrarily small!), proving end-to-end quantitative logarithmic stability
`‖η₁_L2 - η₂_L2‖_{L²(ℝᵈ)} ≤ C_patch * (log (1 / δ))^{-(α / (2α + d))}` for arbitrarily strong
`H^α` contrasts in every spatial dimension `d ≥ 3` — with ZERO Born smallness, ZERO full-sphere
coverage, and ZERO complex-angle data!

## Main Results

1. **Elementary Hadamard Cosine-Pullback Interval Expansion & Periodic Patch-to-Real-Line
   Continuation (`Section 1`):**
   - `hadamard_interval_expand_step`: applying `hadamard_horizontal_strip_abs` to the entire
     cosine-pullback `w ↦ f((b - r) + r cos w)` on `|Im w| ≤ log 4` (where `cosh(log 2) = 5 / 4`)
     propagates `‖f‖ ≤ δ` on `[a, b]` to `‖f‖ ≤ δ^(1/2) M^(1/2)` on `[a - r / 4, b + r / 4]`.
   - `hadamard_interval_expand_iter` & `hadamard_periodic_patch_to_real_line`: iterating
     `N = patchStepCount a b H = ⌈4 π / min((b - a) / 2, H / 4)⌉` times covers a full `2π` period,
     yielding `‖f t‖ ≤ δ^((1/2)^N) M^(1 - (1/2)^N)` for EVERY `t ∈ ℝ`.
   - `hadamard_twoVar_periodic_patch_to_complex_strip`: two-variable separately-entire, doubly
     `2π`-periodic continuation from ANY rectangle `[φ₁, φ₂] × [θ₁, θ₂]` to the full complex double
     strip `|Im φ₀| ≤ H₁, |Im θ₀| ≤ H₂` with explicit `s`-independent patch exponent
     `τ = (1/2)^(N₁ + N₂) * α₁ * α₂`.
2. **`2π`-Periodicity of `Ψ_b` & Limited-Aperture Real-Patch → CGO / Fourier Stability
   (`Section 2`, `∀ d ≥ 3`):**
   - `sphereComplexMapND_add_two_pi_phi`, `sphereComplexMapND_add_two_pi_theta`.
   - `scatteringAmp_limited_aperture_patch_to_complex_stability_ND`,
     `limited_aperture_patch_to_cgoTransform_stability_ND`, and
     `limited_aperture_patch_to_fourier_stability_ND`.
3. **End-to-End Limited-Aperture Real-Patch → `L²(ℝᵈ)` Logarithmic Stability & Capstone
   (`Section 3`, `∀ d ≥ 3`):**
   - `limited_aperture_patch_to_L2_log_rate_ND` & `limited_aperture_patch_to_L2_tendsto_zero_ND`:
     explicit closed-form logarithmic stability law
     `‖η₁_L2 - η₂_L2‖ ≤ C_patch * (log (1 / δ))^{-(α / (2α + d))} → 0` as `δ → 0⁺` from ANY
     non-empty real spherical patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}`!
   - `limited_aperture_global_nonlinear_tomography_capstone_ND`: flagship all-`d ≥ 3` synthesis
     uniting arbitrary-patch real-`S^{d-1}` logarithmic stability, Mandache no-Hölder optimality,
     and sub-Born doubly-exponential Gauss–Newton super-resolution under standard Lean axioms only.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND

open Filter Topology Metric Set MeasureTheory FourierTransform
open scoped ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND

/-! ### Section 1: Hadamard Cosine-Pullback Interval Expansion & Periodic Patch Continuation -/

section HadamardPeriodicPatchContinuation

/-- `Complex.cos (I * t) = Real.cosh t` for every `t : ℝ`. -/
theorem complex_cos_I_mul_real (t : ℝ) :
    Complex.cos (Complex.I * (t : ℂ)) = ((Real.cosh t : ℝ) : ℂ) := by
  rw [Complex.cos, Real.cosh_eq]
  have h1 : Complex.I * (t : ℂ) * Complex.I = (-(t : ℂ)) := by
    calc Complex.I * (t : ℂ) * Complex.I = (Complex.I * Complex.I) * (t : ℂ) := by ring
      _ = (-1) * (t : ℂ) := by rw [Complex.I_mul_I]
      _ = -(t : ℂ) := by ring
  have h2 : -(Complex.I * (t : ℂ)) * Complex.I = (t : ℂ) := by
    calc -(Complex.I * (t : ℂ)) * Complex.I = -(Complex.I * Complex.I) * (t : ℂ) := by ring
      _ = -(-1) * (t : ℂ) := by rw [Complex.I_mul_I]
      _ = (t : ℂ) := by ring
  rw [h1, h2, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  push_cast
  ring

/-- `Complex.cos (π + I * t) = -Real.cosh t` for every `t : ℝ`. -/
theorem complex_cos_pi_add_I_mul_real (t : ℝ) :
    Complex.cos ((Real.pi : ℂ) + Complex.I * (t : ℂ)) = ((-Real.cosh t : ℝ) : ℂ) := by
  rw [add_comm, Complex.cos_add_pi, complex_cos_I_mul_real, Complex.ofReal_neg]

/-- Exact rational hyperbolic cosine value `Real.cosh (Real.log 2) = 5 / 4`. -/
theorem real_cosh_log_two : Real.cosh (Real.log 2) = 5 / 4 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Every `y ∈ [1, 5 / 4]` equals `Real.cosh t` for some `t ∈ [0, Real.log 2]`. -/
theorem exists_cosh_eq_of_mem_Icc {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y ≤ 5 / 4) :
    ∃ t ∈ Set.Icc (0 : ℝ) (Real.log 2), Real.cosh t = y := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hivt := intermediate_value_Icc hlog2 Real.continuous_cosh.continuousOn
  have hy_mem : y ∈ Set.Icc (Real.cosh 0) (Real.cosh (Real.log 2)) := by
    rw [Real.cosh_zero, real_cosh_log_two]
    exact ⟨hy1, hy2⟩
  rcases hivt hy_mem with ⟨t, ht, hEq⟩
  exact ⟨t, ht, hEq⟩

/-- Monotonicity of log-convex interpolation `θ ↦ δ^(1 - θ) * M^θ` when `0 ≤ δ ≤ M`. -/
theorem rpow_interp_mono_exponent {δ M θ₁ θ₂ : ℝ} (hδ : 0 ≤ δ) (hδM : δ ≤ M)
    (_hθ1 : 0 ≤ θ₁) (hθ12 : θ₁ ≤ θ₂) (hθ2 : θ₂ ≤ 1) :
    δ ^ (1 - θ₁) * M ^ θ₁ ≤ δ ^ (1 - θ₂) * M ^ θ₂ := by
  have hM : 0 ≤ M := hδ.trans hδM
  by_cases hδ0 : δ = 0
  · by_cases hθ1_eq : θ₁ = 1
    · have hθ2_eq : θ₂ = 1 := le_antisymm hθ2 (hθ1_eq ▸ hθ12)
      rw [hθ1_eq, hθ2_eq]
    · have h1m_pos : 0 < 1 - θ₁ := sub_pos.mpr (lt_of_le_of_ne (hθ12.trans hθ2) hθ1_eq)
      rw [hδ0, Real.zero_rpow h1m_pos.ne', zero_mul]
      exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hM _)
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    have hM_pos : 0 < M := lt_of_lt_of_le hδ_pos hδM
    have hratio : 1 ≤ M / δ := (one_le_div hδ_pos).mpr hδM
    have hrew : ∀ θ : ℝ, δ ^ (1 - θ) * M ^ θ = δ * (M / δ) ^ θ := fun θ => by
      rw [Real.div_rpow hM_pos.le hδ_pos.le, Real.rpow_sub hδ_pos, Real.rpow_one]
      ring
    rw [hrew θ₁, hrew θ₂]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hratio hθ12) hδ_pos.le

/-- Algebraic squaring-root step for iterated interpolation bounds:
`(δ^p * M^(1 - p))^(1/2) * M^(1/2) = δ^(p / 2) * M^(1 - p / 2)` for `0 ≤ δ, 0 ≤ M, 0 < p ≤ 1`. -/
theorem rpow_interp_sqrt_step {δ M p : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hp : 0 < p) (hp1 : p ≤ 1) :
    (δ ^ p * M ^ (1 - p)) ^ (1 / (2 : ℝ)) * M ^ (1 / (2 : ℝ)) =
      δ ^ (p / 2) * M ^ (1 - p / 2) := by
  by_cases hδ0 : δ = 0
  · rw [hδ0, Real.zero_rpow hp.ne', zero_mul, Real.zero_rpow (by norm_num), zero_mul,
      Real.zero_rpow (by positivity), zero_mul]
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    by_cases hM0 : M = 0
    · by_cases hp_eq : p = 1
      · rw [hp_eq, sub_self, Real.rpow_zero, mul_one, hM0, Real.zero_rpow (by norm_num), mul_zero,
          Real.zero_rpow (by norm_num), mul_zero]
      · have h1p : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp_eq)
        rw [hM0, Real.zero_rpow h1p.ne', mul_zero, Real.zero_rpow (by norm_num), zero_mul,
          Real.zero_rpow (by linarith), mul_zero]
    · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      rw [Real.mul_rpow (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM _),
        ← Real.rpow_mul hδ, ← Real.rpow_mul hM, mul_assoc, ← Real.rpow_add hM_pos]
      congr 2
      · ring
      · ring

/-- **One-Step Hadamard Cosine-Pullback Interval Expansion:**
if `f : ℂ → ℂ` is entire with `‖f t‖ ≤ δ` on `[a, b]` (`2 r ≤ b - a`, `0 < r`, `4 r ≤ H`) and
`‖f z‖ ≤ M` on `|Im z| ≤ H` (`0 ≤ δ ≤ M`), then for EVERY `x ∈ [a - r / 4, b + r / 4]`:
`‖f x‖ ≤ δ ^ (1 / 2) * M ^ (1 / 2)`. -/
theorem hadamard_interval_expand_step {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {H δ M a b r : ℝ} (_hH : 0 < H) (hδ : 0 ≤ δ) (hδM : δ ≤ M)
    (hr : 0 < r) (h4r : 4 * r ≤ H) (hba : 2 * r ≤ b - a)
    (hpatch : ∀ t ∈ Set.Icc a b, ‖f (t : ℂ)‖ ≤ δ)
    (hstrip : ∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (a - r / 4) (b + r / 4)) :
    ‖f (x : ℂ)‖ ≤ δ ^ (1 / (2 : ℝ)) * M ^ (1 / (2 : ℝ)) := by
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; ring
  have h4_eq : Real.exp (Real.log 4) = 4 := Real.exp_log (by norm_num)
  by_cases hx_in : x ∈ Set.Icc a b
  · have h1 : ‖f (x : ℂ)‖ ≤ δ := hpatch x hx_in
    have h2 : δ ≤ δ ^ (1 / (2 : ℝ)) * M ^ (1 / (2 : ℝ)) := by
      have := rpow_interp_mono_exponent hδ hδM le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      simpa only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using this
    exact h1.trans h2
  · by_cases hxb : b < x
    · -- Right overhang `x ∈ (b, b + r / 4]`: cosine pullback centered at `b - r`.
      let g : ℂ → ℂ := fun w => f (((b - r : ℝ) : ℂ) + (r : ℂ) * Complex.cos w)
      have hg_diff : Differentiable ℂ g :=
        hf.comp ((differentiable_const _).add
          ((differentiable_const _).mul Complex.differentiable_cos))
      have hg_real : ∀ w : ℝ, ‖g (w : ℂ)‖ ≤ δ := fun w => by
        dsimp only [g]
        have heq : ((b - r : ℝ) : ℂ) + (r : ℂ) * Complex.cos (w : ℂ) =
            (((b - r) + r * Real.cos w : ℝ) : ℂ) := by
          rw [← Complex.ofReal_cos]; push_cast; ring
        rw [heq]
        apply hpatch
        have hlo : -1 ≤ Real.cos w := Real.neg_one_le_cos w
        have hhi : Real.cos w ≤ 1 := Real.cos_le_one w
        constructor <;> nlinarith
      have hg_strip : ∀ w : ℂ, |w.im| ≤ Real.log 4 → ‖g w‖ ≤ M := fun w hw => by
        dsimp only [g]
        apply hstrip
        have him : (((b - r : ℝ) : ℂ) + (r : ℂ) * Complex.cos w).im =
            r * (Complex.cos w).im := by simp
        rw [him, abs_mul, abs_of_pos hr]
        calc r * |(Complex.cos w).im|
            ≤ r * ‖Complex.cos w‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hr.le
          _ ≤ r * Real.exp |w.im| := mul_le_mul_of_nonneg_left (norm_cos_le_exp_abs_im w) hr.le
          _ ≤ r * Real.exp (Real.log 4) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) hr.le
          _ = 4 * r := by rw [h4_eq]; ring
          _ ≤ H := h4r
      set y : ℝ := (x - (b - r)) / r
      have hy1 : 1 ≤ y := by
        dsimp only [y]; rw [one_le_div hr]; linarith
      have hy2 : y ≤ 5 / 4 := by
        dsimp only [y]; rw [div_le_iff₀ hr]; linarith [hx.2]
      obtain ⟨t, ht, hcosh⟩ := exists_cosh_eq_of_mem_Icc hy1 hy2
      have hgt : g (Complex.I * (t : ℂ)) = f (x : ℂ) := by
        dsimp only [g]
        rw [complex_cos_I_mul_real t, hcosh]
        have hrx : (b - r) + r * y = x := by dsimp only [y]; field_simp [hr.ne']; ring
        have hrxC : ((b - r : ℝ) : ℂ) + (r : ℂ) * (y : ℂ) = (x : ℂ) := by
          exact_mod_cast hrx
        rw [hrxC]
      have hw_im : |(Complex.I * (t : ℂ)).im| ≤ Real.log 4 := by
        have him : (Complex.I * (t : ℂ)).im = t := by simp
        rw [him, abs_of_nonneg ht.1]
        linarith [ht.2, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hmain := hadamard_horizontal_strip_abs hg_diff hlog4_pos hg_real hg_strip hw_im
      rw [hgt] at hmain
      have hθ_le : |(Complex.I * (t : ℂ)).im| / Real.log 4 ≤ 1 / 2 := by
        have him : (Complex.I * (t : ℂ)).im = t := by simp
        rw [him, abs_of_nonneg ht.1, hlog4_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [ht.2]
      have hmono := rpow_interp_mono_exponent hδ hδM (div_nonneg (abs_nonneg _) hlog4_pos.le)
        hθ_le (by norm_num)
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf] at hmono
      exact hmain.trans hmono
    · -- Left overhang `x ∈ [a - r / 4, a)`: cosine pullback centered at `a + r`.
      have hxa : x < a := by
        by_contra hge
        push Not at hge hxb
        exact hx_in ⟨hge, hxb⟩
      let g : ℂ → ℂ := fun w => f (((a + r : ℝ) : ℂ) + (r : ℂ) * Complex.cos w)
      have hg_diff : Differentiable ℂ g :=
        hf.comp ((differentiable_const _).add
          ((differentiable_const _).mul Complex.differentiable_cos))
      have hg_real : ∀ w : ℝ, ‖g (w : ℂ)‖ ≤ δ := fun w => by
        dsimp only [g]
        have heq : ((a + r : ℝ) : ℂ) + (r : ℂ) * Complex.cos (w : ℂ) =
            (((a + r) + r * Real.cos w : ℝ) : ℂ) := by
          rw [← Complex.ofReal_cos]; push_cast; ring
        rw [heq]
        apply hpatch
        have hlo : -1 ≤ Real.cos w := Real.neg_one_le_cos w
        have hhi : Real.cos w ≤ 1 := Real.cos_le_one w
        constructor <;> nlinarith
      have hg_strip : ∀ w : ℂ, |w.im| ≤ Real.log 4 → ‖g w‖ ≤ M := fun w hw => by
        dsimp only [g]
        apply hstrip
        have him : (((a + r : ℝ) : ℂ) + (r : ℂ) * Complex.cos w).im =
            r * (Complex.cos w).im := by simp
        rw [him, abs_mul, abs_of_pos hr]
        calc r * |(Complex.cos w).im|
            ≤ r * ‖Complex.cos w‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hr.le
          _ ≤ r * Real.exp |w.im| := mul_le_mul_of_nonneg_left (norm_cos_le_exp_abs_im w) hr.le
          _ ≤ r * Real.exp (Real.log 4) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) hr.le
          _ = 4 * r := by rw [h4_eq]; ring
          _ ≤ H := h4r
      set y : ℝ := ((a + r) - x) / r
      have hy1 : 1 ≤ y := by
        dsimp only [y]; rw [one_le_div hr]; linarith
      have hy2 : y ≤ 5 / 4 := by
        dsimp only [y]; rw [div_le_iff₀ hr]; linarith [hx.1]
      obtain ⟨t, ht, hcosh⟩ := exists_cosh_eq_of_mem_Icc hy1 hy2
      have hgt : g ((Real.pi : ℂ) + Complex.I * (t : ℂ)) = f (x : ℂ) := by
        dsimp only [g]
        rw [complex_cos_pi_add_I_mul_real t, hcosh]
        have hrx : (a + r) + r * (-y) = x := by dsimp only [y]; field_simp [hr.ne']; ring
        have hrxC : ((a + r : ℝ) : ℂ) + (r : ℂ) * ((-y : ℝ) : ℂ) = (x : ℂ) := by
          exact_mod_cast hrx
        rw [hrxC]
      have hw_im : |((Real.pi : ℂ) + Complex.I * (t : ℂ)).im| ≤ Real.log 4 := by
        have him : ((Real.pi : ℂ) + Complex.I * (t : ℂ)).im = t := by simp
        rw [him, abs_of_nonneg ht.1]
        linarith [ht.2, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hmain := hadamard_horizontal_strip_abs hg_diff hlog4_pos hg_real hg_strip hw_im
      rw [hgt] at hmain
      have hθ_le : |((Real.pi : ℂ) + Complex.I * (t : ℂ)).im| / Real.log 4 ≤ 1 / 2 := by
        have him : ((Real.pi : ℂ) + Complex.I * (t : ℂ)).im = t := by simp
        rw [him, abs_of_nonneg ht.1, hlog4_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [ht.2]
      have hmono := rpow_interp_mono_exponent hδ hδM (div_nonneg (abs_nonneg _) hlog4_pos.le)
        hθ_le (by norm_num)
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf] at hmono
      exact hmain.trans hmono

/-- **Iterated `n`-Step Hadamard Interval Expansion:**
propagates `‖f‖ ≤ δ` on `[a, b]` to `‖f‖ ≤ δ^((1/2)^n) * M^(1 - (1/2)^n)` on
`[a - n * (r / 4), b + n * (r / 4)]`! -/
theorem hadamard_interval_expand_iter {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {H δ M a b r : ℝ} (hH : 0 < H) (hδ : 0 ≤ δ) (hδM : δ ≤ M)
    (hr : 0 < r) (h4r : 4 * r ≤ H) (hba : 2 * r ≤ b - a)
    (hpatch : ∀ t ∈ Set.Icc a b, ‖f (t : ℂ)‖ ≤ δ)
    (hstrip : ∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ M) (n : ℕ) :
    ∀ x ∈ Set.Icc (a - (n : ℝ) * (r / 4)) (b + (n : ℝ) * (r / 4)),
      ‖f (x : ℂ)‖ ≤ δ ^ ((1 / (2 : ℝ)) ^ n) * M ^ (1 - (1 / (2 : ℝ)) ^ n) := by
  have hM : 0 ≤ M := hδ.trans hδM
  induction n with
  | zero =>
    intro x hx
    simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero, pow_zero, Real.rpow_one, sub_self,
      Real.rpow_zero, mul_one] at hx ⊢
    exact hpatch x hx
  | succ k ih =>
    intro x hx
    set p : ℝ := (1 / (2 : ℝ)) ^ k
    have hp_pos : 0 < p := by dsimp only [p]; positivity
    have hp_le1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    set δ_k : ℝ := δ ^ p * M ^ (1 - p)
    have hδk_nn : 0 ≤ δ_k := mul_nonneg (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM _)
    have hδk_leM : δ_k ≤ M := by
      have h1 := rpow_interp_mono_exponent hδ hδM (sub_nonneg.mpr hp_le1) (by linarith) le_rfl
      simpa only [sub_sub_cancel, sub_self, Real.rpow_zero, one_mul, Real.rpow_one] using h1
    have hba_k : 2 * r ≤ (b + (k : ℝ) * (r / 4)) - (a - (k : ℝ) * (r / 4)) := by
      have hk_nn : 0 ≤ (k : ℝ) * (r / 4) := by positivity
      linarith
    have hx_step : x ∈ Set.Icc ((a - (k : ℝ) * (r / 4)) - r / 4)
        ((b + (k : ℝ) * (r / 4)) + r / 4) := by
      rcases hx with ⟨hx1, hx2⟩
      push_cast at hx1 hx2
      constructor <;> linarith
    have hstep := hadamard_interval_expand_step hf hH hδk_nn hδk_leM hr h4r hba_k ih hstrip hx_step
    have hpow_succ : (1 / (2 : ℝ)) ^ (k + 1) = p / 2 := by
      dsimp only [p]; rw [pow_succ]; ring
    rw [hpow_succ, ← rpow_interp_sqrt_step hδ hM hp_pos hp_le1]
    exact hstep

/-- Integer shift invariance of any `2π`-periodic function `f : ℂ → ℂ`. -/
theorem periodic_two_pi_add_int {f : ℂ → ℂ}
    (hper : ∀ z : ℂ, f (z + ((2 * Real.pi : ℝ) : ℂ)) = f z) (z : ℂ) (m : ℤ) :
    f (z + (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = f z := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have heq : z + (((k : ℤ) + 1 : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (z + ((k : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) + ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, hper, ih]
  | pred k ih =>
    have hsub : ∀ w : ℂ, f (w - ((2 * Real.pi : ℝ) : ℂ)) = f w := fun w => by
      have := hper (w - ((2 * Real.pi : ℝ) : ℂ))
      simpa only [sub_add_cancel] using this.symm
    have heq : z + (((-(k : ℤ) - 1 : ℤ) : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) =
        (z + ((-(k : ℤ) : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) - ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, hsub, ih]

/-- Explicit finite number of Hadamard interval-expansion steps required to propagate an arbitrary
real patch `[a, b]` (`a < b`) to a full `2π` period inside horizontal strip height `H > 0`. -/
def patchStepCount (a b H : ℝ) : ℕ :=
  Nat.ceil (4 * Real.pi / min ((b - a) / 2) (H / 4))

/-- **Quantitative Periodic Patch-to-Real-Line Analytic Continuation:**
for ANY `2π`-periodic entire function `f : ℂ → ℂ` with `‖f t‖ ≤ δ` on ANY tiny real interval
`[a, b]` (`a < b`) and `‖f z‖ ≤ M` on `|Im z| ≤ H` (`0 < H`, `0 ≤ δ ≤ M`):
`∀ t : ℝ, ‖f t‖ ≤ δ ^ ((1 / 2) ^ N) * M ^ (1 - (1 / 2) ^ N)` (`N = patchStepCount a b H`). -/
theorem hadamard_periodic_patch_to_real_line {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ z : ℂ, f (z + ((2 * Real.pi : ℝ) : ℂ)) = f z)
    {H δ M a b : ℝ} (hH : 0 < H) (hδ : 0 ≤ δ) (hδM : δ ≤ M) (hab : a < b)
    (hpatch : ∀ t ∈ Set.Icc a b, ‖f (t : ℂ)‖ ≤ δ)
    (hstrip : ∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ M) (t : ℝ) :
    let N := patchStepCount a b H
    ‖f (t : ℂ)‖ ≤ δ ^ ((1 / (2 : ℝ)) ^ N) * M ^ (1 - (1 / (2 : ℝ)) ^ N) := by
  intro N
  set r : ℝ := min ((b - a) / 2) (H / 4)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have h4r : 4 * r ≤ H := by
    have : r ≤ H / 4 := min_le_right _ _
    linarith
  have hba : 2 * r ≤ b - a := by
    have : r ≤ (b - a) / 2 := min_le_left _ _
    linarith
  have hN_ge : 4 * Real.pi / r ≤ (N : ℝ) := Nat.le_ceil _
  have hwidth : 2 * Real.pi ≤ (b + (N : ℝ) * (r / 4)) - (a - (N : ℝ) * (r / 4)) := by
    have hNr : 4 * Real.pi ≤ (N : ℝ) * r := (div_le_iff₀ hr).mp hN_ge
    linarith
  set L₀ : ℝ := a - (N : ℝ) * (r / 4)
  set m : ℤ := ⌊(t - L₀) / (2 * Real.pi)⌋
  set t' : ℝ := t - (m : ℝ) * (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have ht'_lo : L₀ ≤ t' := by
    have hfl : (m : ℝ) ≤ (t - L₀) / (2 * Real.pi) := Int.floor_le _
    have hmul : (m : ℝ) * (2 * Real.pi) ≤ t - L₀ := (le_div_iff₀ h2pi_pos).mp hfl
    dsimp only [t']; linarith
  have ht'_hi : t' ≤ b + (N : ℝ) * (r / 4) := by
    have hfl : (t - L₀) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : t - L₀ < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hfl
    have hwidth' : 2 * Real.pi ≤ (b + (N : ℝ) * (r / 4)) - (a - (N : ℝ) * (r / 4)) := hwidth
    dsimp only [t', L₀] at hmul ⊢
    linarith
  have hf_eq : f (t : ℂ) = f (t' : ℂ) := by
    have ht_eq : (t : ℂ) = (t' : ℂ) + (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) := by
      dsimp only [t']; push_cast; ring
    rw [ht_eq]
    exact periodic_two_pi_add_int hper (t' : ℂ) m
  rw [hf_eq]
  exact hadamard_interval_expand_iter hf hH hδ hδM hr h4r hba hpatch hstrip N t' ⟨ht'_lo, ht'_hi⟩

/-- **Two-Variable Doubly `2π`-Periodic Patch-to-Complex-Strip Hadamard Continuation:**
for a separately-entire, doubly `2π`-periodic function `F : ℂ → ℂ → ℂ` with `‖F φ θ‖ ≤ δ` on ANY
tiny real patch `[φ₁, φ₂] × [θ₁, θ₂]` (`φ₁ < φ₂`, `θ₁ < θ₂`) and `‖F φ θ‖ ≤ M` on
`|Im φ| ≤ H₁, |Im θ| ≤ H₂` (where `0 < H_ref ≤ min H₁ H₂`, `0 ≤ δ ≤ M`), EVERY `(φ₀, θ₀)` in the
complex double strip satisfies:
`‖F φ₀ θ₀‖ ≤ δ ^ ((1/2)^(N₁ + N₂) * α₁ * α₂) * M ^ (1 - (1/2)^(N₁ + N₂) * α₁ * α₂)`
where `N₁ = patchStepCount φ₁ φ₂ H_ref`, `N₂ = patchStepCount θ₁ θ₂ H_ref` depend ONLY on the
patch widths and fixed `H_ref`! -/
theorem hadamard_twoVar_periodic_patch_to_complex_strip {F : ℂ → ℂ → ℂ}
    (hF₁ : ∀ θ : ℂ, Differentiable ℂ (fun φ => F φ θ))
    (hF₂ : ∀ φ : ℂ, Differentiable ℂ (fun θ => F φ θ))
    (hper₁ : ∀ φ θ : ℂ, F (φ + ((2 * Real.pi : ℝ) : ℂ)) θ = F φ θ)
    (hper₂ : ∀ φ θ : ℂ, F φ (θ + ((2 * Real.pi : ℝ) : ℂ)) = F φ θ)
    {H_ref H₁ H₂ δ M φ₁ φ₂ θ₁ θ₂ : ℝ}
    (hHref : 0 < H_ref) (hH₁ : H_ref ≤ H₁) (hH₂ : H_ref ≤ H₂)
    (hδ : 0 ≤ δ) (hδM : δ ≤ M) (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hpatch : ∀ φ ∈ Set.Icc φ₁ φ₂, ∀ θ ∈ Set.Icc θ₁ θ₂, ‖F (φ : ℂ) (θ : ℂ)‖ ≤ δ)
    (hstrip : ∀ φ θ : ℂ, |φ.im| ≤ H₁ → |θ.im| ≤ H₂ → ‖F φ θ‖ ≤ M)
    {φ₀ θ₀ : ℂ} (hφ₀ : |φ₀.im| ≤ H₁) (hθ₀ : |θ₀.im| ≤ H₂) :
    let N₁ := patchStepCount φ₁ φ₂ H_ref
    let N₂ := patchStepCount θ₁ θ₂ H_ref
    let α₁ := 1 - |φ₀.im| / H₁
    let α₂ := 1 - |θ₀.im| / H₂
    let τ := (1 / (2 : ℝ)) ^ (N₁ + N₂) * (α₁ * α₂)
    ‖F φ₀ θ₀‖ ≤ δ ^ τ * M ^ (1 - τ) := by
  intro N₁ N₂ α₁ α₂ τ
  have hM : 0 ≤ M := hδ.trans hδM
  have hH₁_pos : 0 < H₁ := lt_of_lt_of_le hHref hH₁
  have hH₂_pos : 0 < H₂ := lt_of_lt_of_le hHref hH₂
  -- Step 1: extend `φ` from `[φ₁, φ₂]` to all `φ ∈ ℝ` for each fixed `θ ∈ [θ₁, θ₂]`.
  set p₁ : ℝ := (1 / (2 : ℝ)) ^ N₁
  have hp₁_pos : 0 < p₁ := by dsimp only [p₁]; positivity
  have hp₁_le1 : p₁ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set δ₁ : ℝ := δ ^ p₁ * M ^ (1 - p₁)
  have hδ₁_nn : 0 ≤ δ₁ := mul_nonneg (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM _)
  have hδ₁_leM : δ₁ ≤ M := by
    have h1 := rpow_interp_mono_exponent hδ hδM (sub_nonneg.mpr hp₁_le1) (by linarith) le_rfl
    simpa only [sub_sub_cancel, sub_self, Real.rpow_zero, one_mul, Real.rpow_one] using h1
  have hstep1 : ∀ (φ : ℝ), ∀ θ ∈ Set.Icc θ₁ θ₂, ‖F (φ : ℂ) (θ : ℂ)‖ ≤ δ₁ := fun φ θ hθm =>
    hadamard_periodic_patch_to_real_line (hF₁ (θ : ℂ)) (fun z => hper₁ z (θ : ℂ))
      hHref hδ hδM hφ (fun φ' hφ' => hpatch φ' hφ' θ hθm)
      (fun z hz => hstrip z (θ : ℂ) (hz.trans hH₁) (by simp [hH₂_pos.le])) φ
  -- Step 2: extend `θ` from `[θ₁, θ₂]` to all `θ ∈ ℝ` for each fixed `φ ∈ ℝ`.
  set p₂ : ℝ := (1 / (2 : ℝ)) ^ N₂
  have hp₂_pos : 0 < p₂ := by dsimp only [p₂]; positivity
  have hp₂_le1 : p₂ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set δ₂ : ℝ := δ₁ ^ p₂ * M ^ (1 - p₂)
  have hδ₂_nn : 0 ≤ δ₂ := mul_nonneg (Real.rpow_nonneg hδ₁_nn _) (Real.rpow_nonneg hM _)
  have hstep2 : ∀ φ θ : ℝ, ‖F (φ : ℂ) (θ : ℂ)‖ ≤ δ₂ := fun φ θ =>
    hadamard_periodic_patch_to_real_line (hF₂ (φ : ℂ)) (fun z => hper₂ (φ : ℂ) z)
      hHref hδ₁_nn hδ₁_leM hθ (fun θ' hθ' => hstep1 φ θ' hθ')
      (fun z hz => hstrip (φ : ℂ) z (by simp [hH₁_pos.le]) (hz.trans hH₂)) θ
  -- Step 3: apply 2-variable horizontal-strip Hadamard from `ℝ × ℝ` to `(φ₀, θ₀)`.
  have hstep3 := hadamard_twoVar_horizontal_strip hF₁ hF₂ hH₁_pos hH₂_pos hδ₂_nn hM
    hstep2 hstrip hφ₀ hθ₀
  dsimp only at hstep3
  -- Step 4: collapse iterated interpolation powers `δ₂^(α₁ α₂) M^(1 - α₁ α₂) = δ^τ M^(1 - τ)`.
  have hα₁_nn : 0 ≤ α₁ := by
    dsimp only [α₁]; linarith [(div_le_one hH₁_pos).mpr hφ₀]
  have hα₂_nn : 0 ≤ α₂ := by
    dsimp only [α₂]; linarith [(div_le_one hH₂_pos).mpr hθ₀]
  have hα_nn : 0 ≤ α₁ * α₂ := mul_nonneg hα₁_nn hα₂_nn
  have hα₁_le1 : α₁ ≤ 1 := by
    dsimp only [α₁]; linarith [div_nonneg (abs_nonneg φ₀.im) hH₁_pos.le]
  have hα₂_le1 : α₂ ≤ 1 := by
    dsimp only [α₂]; linarith [div_nonneg (abs_nonneg θ₀.im) hH₂_pos.le]
  have hα_le1 : α₁ * α₂ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hα₂_le1 hα₁_nn).trans (by linarith)
  by_cases hM0 : M = 0
  · have hF0 : ‖F φ₀ θ₀‖ ≤ 0 := by simpa [hM0] using hstrip φ₀ θ₀ hφ₀ hθ₀
    exact hF0.trans (mul_nonneg (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM _))
  · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    by_cases hδ0 : δ = 0
    · by_cases hα0 : α₁ * α₂ = 0
      · have hτ0 : τ = 0 := by dsimp only [τ]; rw [hα0, mul_zero]
        rw [hτ0, Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
        exact hstrip φ₀ θ₀ hφ₀ hθ₀
      · have hα_pos : 0 < α₁ * α₂ := lt_of_le_of_ne hα_nn (Ne.symm hα0)
        have hδ₁_eq0 : δ₁ = 0 := by dsimp only [δ₁]; rw [hδ0, Real.zero_rpow hp₁_pos.ne', zero_mul]
        have hδ₂_eq0 : δ₂ = 0 := by
          dsimp only [δ₂]; rw [hδ₁_eq0, Real.zero_rpow hp₂_pos.ne', zero_mul]
        have hzero : δ₂ ^ (α₁ * α₂) * M ^ (1 - α₁ * α₂) = 0 := by
          rw [hδ₂_eq0, Real.zero_rpow hα_pos.ne', zero_mul]
        rw [hzero] at hstep3
        exact hstep3.trans (mul_nonneg (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM _))
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
      have hδ₂_eq : δ₂ = δ ^ (p₁ * p₂) * M ^ (1 - p₁ * p₂) := by
        dsimp only [δ₂, δ₁]
        rw [Real.mul_rpow (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM _),
          ← Real.rpow_mul hδ, ← Real.rpow_mul hM, mul_assoc, ← Real.rpow_add hM_pos]
        congr 2; ring
      have hfinal : δ₂ ^ (α₁ * α₂) * M ^ (1 - α₁ * α₂) = δ ^ τ * M ^ (1 - τ) := by
        rw [hδ₂_eq, Real.mul_rpow (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM _),
          ← Real.rpow_mul hδ, ← Real.rpow_mul hM, mul_assoc, ← Real.rpow_add hM_pos]
        have hp_eq : p₁ * p₂ * (α₁ * α₂) = τ := by
          dsimp only [p₁, p₂, τ]; rw [← pow_add]
        rw [hp_eq]
        congr 2
        dsimp only [τ, p₁, p₂]; rw [pow_add]; ring
      rwa [hfinal] at hstep3

end HadamardPeriodicPatchContinuation

/-! ### Section 2: `2π`-Periodicity of `Ψ_b` & Limited-Aperture Patch → CGO / Fourier Stability -/

section LimitedApertureFourierStabilityND

/-- Exact `2π`-periodicity of `sphereComplexMapND` in the complex azimuth angle `φ`. -/
theorem sphereComplexMapND_add_two_pi_phi {d : ℕ} (hd : 3 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (φ θ : ℂ) :
    sphereComplexMapND hd b (φ + ((2 * Real.pi : ℝ) : ℂ)) θ = sphereComplexMapND hd b φ θ := by
  unfold sphereComplexMapND
  congr 1
  funext j
  unfold sphereComplexCoordsND
  have hcos : Complex.cos (φ + ((2 * Real.pi : ℝ) : ℂ)) = Complex.cos φ := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.cos_add_two_pi φ
  have hsin : Complex.sin (φ + ((2 * Real.pi : ℝ) : ℂ)) = Complex.sin φ := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.sin_add_two_pi φ
  split_ifs <;> simp only [hcos, hsin]

/-- Exact `2π`-periodicity of `sphereComplexMapND` in the complex polar angle `θ`. -/
theorem sphereComplexMapND_add_two_pi_theta {d : ℕ} (hd : 3 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (φ θ : ℂ) :
    sphereComplexMapND hd b φ (θ + ((2 * Real.pi : ℝ) : ℂ)) = sphereComplexMapND hd b φ θ := by
  unfold sphereComplexMapND
  congr 1
  funext j
  unfold sphereComplexCoordsND
  have hcos : Complex.cos (θ + ((2 * Real.pi : ℝ) : ℂ)) = Complex.cos θ := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.cos_add_two_pi θ
  have hsin : Complex.sin (θ + ((2 * Real.pi : ℝ) : ℂ)) = Complex.sin θ := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.sin_add_two_pi θ
  split_ifs <;> simp only [hcos, hsin]

/-- **Quantitative Limited-Aperture Real-Patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}` → Complex
Null-Quadric `S^{d-1}_ℂ` Continuation Stability (`∀ d ≥ 3`):**
from real-sphere discrepancy `≤ δ` ONLY on the detector patch `[φ₁, φ₂] × [θ₁, θ₂]`, bounds
the complex continuation at every `(φ₀, θ₀)` in `|Im φ₀| ≤ H₁, |Im θ₀| ≤ H₂`! -/
theorem scatteringAmp_limited_aperture_patch_to_complex_stability_ND {d : ℕ} (hd : 3 ≤ d) (k : ℝ)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (η₁ η₂ : LInfRd d X)
    (u₁ u₂ : Lp ℂ 2 ((volume : Measure (Rd d)).restrict X))
    {H_ref H₁ H₂ δ M_bound φ₁ φ₂ θ₁ θ₂ : ℝ}
    (hHref : 0 < H_ref) (hH₁ : H_ref ≤ H₁) (hH₂ : H_ref ≤ H₂)
    (hδ : 0 ≤ δ) (hM_ge :
      k ^ 2 * Real.sqrt (volume X).toReal * (‖η₁‖ * ‖u₁‖ + ‖η₂‖ * ‖u₂‖) *
        Real.exp (2 * |k| * R * Real.exp (H₁ + H₂)) ≤ M_bound)
    (hδM : δ ≤ M_bound) (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hpatch : ∀ φ ∈ Set.Icc φ₁ φ₂, ∀ θ ∈ Set.Icc θ₁ θ₂,
      ‖scatteringAmpRealND k η₁ u₁ (sphereRealPointND hd b φ θ) -
        scatteringAmpRealND k η₂ u₂ (sphereRealPointND hd b φ θ)‖ ≤ δ)
    {φ₀ θ₀ : ℂ} (hφ₀ : |φ₀.im| ≤ H₁) (hθ₀ : |θ₀.im| ≤ H₂) :
    let N₁ := patchStepCount φ₁ φ₂ H_ref
    let N₂ := patchStepCount θ₁ θ₂ H_ref
    let α₁ := 1 - |φ₀.im| / H₁
    let α₂ := 1 - |θ₀.im| / H₂
    let τ := (1 / (2 : ℝ)) ^ (N₁ + N₂) * (α₁ * α₂)
    ‖scatteringAmpComplexND k η₁ u₁ (sphereComplexMapND hd b φ₀ θ₀) -
      scatteringAmpComplexND k η₂ u₂ (sphereComplexMapND hd b φ₀ θ₀)‖ ≤
      δ ^ τ * M_bound ^ (1 - τ) := by
  let F : ℂ → ℂ → ℂ := fun φ θ =>
    scatteringAmpComplexND k η₁ u₁ (sphereComplexMapND hd b φ θ) -
      scatteringAmpComplexND k η₂ u₂ (sphereComplexMapND hd b φ θ)
  have hF₁ : ∀ θ : ℂ, Differentiable ℂ (fun φ => F φ θ) := fun θ =>
    (differentiable_scatteringAmpComplexND_phi hd k hX hR hXsub η₁ u₁ b θ).sub
      (differentiable_scatteringAmpComplexND_phi hd k hX hR hXsub η₂ u₂ b θ)
  have hF₂ : ∀ φ : ℂ, Differentiable ℂ (fun θ => F φ θ) := fun φ =>
    (differentiable_scatteringAmpComplexND_theta hd k hX hR hXsub η₁ u₁ b φ).sub
      (differentiable_scatteringAmpComplexND_theta hd k hX hR hXsub η₂ u₂ b φ)
  have hper₁ : ∀ φ θ : ℂ, F (φ + ((2 * Real.pi : ℝ) : ℂ)) θ = F φ θ := fun φ θ => by
    dsimp only [F]; rw [sphereComplexMapND_add_two_pi_phi]
  have hper₂ : ∀ φ θ : ℂ, F φ (θ + ((2 * Real.pi : ℝ) : ℂ)) = F φ θ := fun φ θ => by
    dsimp only [F]; rw [sphereComplexMapND_add_two_pi_theta]
  have hpatch_F : ∀ φ ∈ Set.Icc φ₁ φ₂, ∀ θ ∈ Set.Icc θ₁ θ₂, ‖F (φ : ℂ) (θ : ℂ)‖ ≤ δ :=
    fun φ hφm θ hθm => by
      dsimp only [F]
      rw [sphereComplexMapND_ofReal hd b φ θ, scatteringAmpComplexND_real k hX,
        scatteringAmpComplexND_real k hX]
      exact hpatch φ hφm θ hθm
  have hstrip_F : ∀ φ θ : ℂ, |φ.im| ≤ H₁ → |θ.im| ≤ H₂ → ‖F φ θ‖ ≤ M_bound := fun φ θ hφm hθm => by
    dsimp only [F]
    have him : ‖(sphereComplexMapND hd b φ θ).im‖ ≤ 2 * Real.exp (H₁ + H₂) :=
      (norm_sphereComplexMapND_im_le hd b φ θ).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add hφm hθm)) (by norm_num))
    have hexp_le : Real.exp (|k| * R * ‖(sphereComplexMapND hd b φ θ).im‖) ≤
        Real.exp (2 * |k| * R * Real.exp (H₁ + H₂)) := by
      apply Real.exp_le_exp.mpr
      have hkR : 0 ≤ |k| * R := by positivity
      calc |k| * R * ‖(sphereComplexMapND hd b φ θ).im‖
          ≤ |k| * R * (2 * Real.exp (H₁ + H₂)) := mul_le_mul_of_nonneg_left him hkR
        _ = 2 * |k| * R * Real.exp (H₁ + H₂) := by ring
    have h1 := norm_scatteringAmpComplexND_le k hX hR hXsub η₁ u₁ (sphereComplexMapND hd b φ θ)
    have h2 := norm_scatteringAmpComplexND_le k hX hR hXsub η₂ u₂ (sphereComplexMapND hd b φ θ)
    have hsum : ‖scatteringAmpComplexND k η₁ u₁ (sphereComplexMapND hd b φ θ) -
        scatteringAmpComplexND k η₂ u₂ (sphereComplexMapND hd b φ θ)‖ ≤
        k ^ 2 * Real.sqrt (volume X).toReal * (‖η₁‖ * ‖u₁‖ + ‖η₂‖ * ‖u₂‖) *
          Real.exp (|k| * R * ‖(sphereComplexMapND hd b φ θ).im‖) := by
      calc ‖scatteringAmpComplexND k η₁ u₁ (sphereComplexMapND hd b φ θ) -
              scatteringAmpComplexND k η₂ u₂ (sphereComplexMapND hd b φ θ)‖
          ≤ ‖scatteringAmpComplexND k η₁ u₁ (sphereComplexMapND hd b φ θ)‖ +
              ‖scatteringAmpComplexND k η₂ u₂ (sphereComplexMapND hd b φ θ)‖ := norm_sub_le _ _
        _ ≤ k ^ 2 * Real.sqrt (volume X).toReal * ‖η₁‖ * ‖u₁‖ *
                Real.exp (|k| * R * ‖(sphereComplexMapND hd b φ θ).im‖) +
              k ^ 2 * Real.sqrt (volume X).toReal * ‖η₂‖ * ‖u₂‖ *
                Real.exp (|k| * R * ‖(sphereComplexMapND hd b φ θ).im‖) := add_le_add h1 h2
        _ = k ^ 2 * Real.sqrt (volume X).toReal * (‖η₁‖ * ‖u₁‖ + ‖η₂‖ * ‖u₂‖) *
              Real.exp (|k| * R * ‖(sphereComplexMapND hd b φ θ).im‖) := by ring
    exact (hsum.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans hM_ge
  exact hadamard_twoVar_periodic_patch_to_complex_strip hF₁ hF₂ hper₁ hper₂
    hHref hH₁ hH₂ hδ hδM hφ hθ hpatch_F hstrip_F hφ₀ hθ₀

/-- Explicit total patch-continuation dyadic exponent order
`patchTotalOrder φ₁ φ₂ θ₁ θ₂`
(`:= patchStepCount φ₁ φ₂ (2 log 3) + patchStepCount θ₁ θ₂ (2 log 3) + 2`)
depending ONLY on `[φ₁, φ₂] × [θ₁, θ₂]` (completely independent of `s, ξ, k, δ`)! -/
def patchTotalOrder (φ₁ φ₂ θ₁ θ₂ : ℝ) : ℕ :=
  patchStepCount φ₁ φ₂ (2 * Real.log 3) + patchStepCount θ₁ θ₂ (2 * Real.log 3) + 2

/-- **Limited-Aperture Real-Patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}` → CGO Scattering Transform
Stability (`∀ d ≥ 3`):**
from real physical `S^{d-1}` discrepancy `≤ δ ∈ [0, 1]` ONLY on the patch `[φ₁, φ₂] × [θ₁, θ₂]`,
bounds the CGO scattering transform discrepancy with fixed patch exponent `(1 / 2)^N` and
Paley–Wiener factor `exp((164 R / |k|) s²)`! -/
theorem limited_aperture_patch_to_cgoTransform_stability_ND {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η₁ η₂ : LInfRd d X) {M_η : ℝ} (hM_η : 0 ≤ M_η) (hη₁ : ‖η₁‖ ≤ M_η) (hη₂ : ‖η₂‖ ≤ M_η)
    (ξ : Rd d) {s : ℝ} (hks : |k| ≤ s) (hs_double : L * k ^ 2 * M_η / Real.pi ≤ s)
    (hξ : ‖ξ‖ ≤ 2 * s) {φ₁ φ₂ θ₁ θ₂ δ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hpatch : ∀ φ ∈ Set.Icc φ₁ φ₂, ∀ θ ∈ Set.Icc θ₁ θ₂,
      ‖scatteringAmpRealND k η₁ (cgoWavefieldL2ND hd hX hR hXsub ξ k η₁
            (lt_of_lt_of_le (abs_pos.mpr hk) hks) hRL)
            (sphereRealPointND hd (cgoFrameND hd ξ) φ θ) -
        scatteringAmpRealND k η₂ (cgoWavefieldL2ND hd hX hR hXsub ξ k η₂
            (lt_of_lt_of_le (abs_pos.mpr hk) hks) hRL)
            (sphereRealPointND hd (cgoFrameND hd ξ) φ θ)‖ ≤ δ) :
    let C_amp := max
      (2 * k ^ 2 * Real.sqrt (volume X).toReal * M_η *
        (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))) 1
    ‖cgoScatteringTransformND hd hX hR hXsub k η₁ ξ s hRL -
      cgoScatteringTransformND hd hX hR hXsub k η₂ ξ s hRL‖ ≤
      C_amp * δ ^ ((1 / (2 : ℝ)) ^ patchTotalOrder φ₁ φ₂ θ₁ θ₂) *
        Real.exp ((164 * R / |k|) * s ^ 2) := by
  intro C_amp
  have hs : 0 < s := lt_of_lt_of_le (abs_pos.mpr hk) hks
  have hL : 0 < L := by linarith
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hHref : 0 < 2 * Real.log 3 := by linarith
  have h3s_ge3 : 3 ≤ 3 * s / |k| := by
    rw [le_div_iff₀ hk_pos]; linarith
  have h3s_gt1 : 1 < 3 * s / |k| := by linarith
  have hH₂_ge : 2 * Real.log 3 ≤ 2 * Real.log (3 * s / |k|) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) h3s_ge3) (by norm_num)
  have hH₂_pos : 0 < 2 * Real.log (3 * s / |k|) := lt_of_lt_of_le hHref hH₂_ge
  have hφ₀_nn : 0 ≤ (cgoPhiND ξ s).im := cgoPhiND_im_nonneg ξ hs
  have hφ₀_le : |(cgoPhiND ξ s).im| ≤ 2 * Real.log 3 := by
    rw [abs_of_nonneg hφ₀_nn]
    linarith [cgoPhiND_im_le_log_three hs hξ]
  have hθ₀_nn : 0 ≤ (cgoTheta k s).im := cgoTheta_im_nonneg hk hs
  have hθ₀_le : |(cgoTheta k s).im| ≤ 2 * Real.log (3 * s / |k|) := by
    rw [abs_of_nonneg hθ₀_nn]
    linarith [cgoTheta_im_le_log_three_mul hk hks, Real.log_pos h3s_gt1]
  set u₁ := cgoWavefieldL2ND hd hX hR hXsub ξ k η₁ hs hRL
  set u₂ := cgoWavefieldL2ND hd hX hR hXsub ξ k η₂ hs hRL
  -- Bound the Paley-Wiener majorant by `M_big = C_amp * exp((164 R / |k|) s²) ≥ 1 ≥ δ`.
  have hβ_le : cgoBetaND ξ s ≤ 2 * s := by
    unfold cgoBetaND
    rw [Real.sqrt_le_left (by positivity)]
    have hξ2 : ‖ξ‖ ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ 2
    nlinarith
  have hβR_le : cgoBetaND ξ s * R ≤ 2 * R * s := by
    have := mul_le_mul_of_nonneg_right hβ_le hR.le; linarith
  have hu₁_le : ‖u₁‖ ≤
      Real.exp (2 * R * s) * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) := by
    have hs1 : L * k ^ 2 * ‖η₁‖ / Real.pi ≤ s :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη₁ (by positivity))
        Real.pi_pos.le).trans hs_double
    calc ‖u₁‖ ≤ Real.exp (cgoBetaND ξ s * R) * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) :=
            norm_cgoWavefieldL2ND_le hd hX hR hXsub ξ k η₁ hs hRL hs1
      _ ≤ Real.exp (2 * R * s) * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hβR_le) (by positivity)
  have hu₂_le : ‖u₂‖ ≤
      Real.exp (2 * R * s) * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) := by
    have hs2 : L * k ^ 2 * ‖η₂‖ / Real.pi ≤ s :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη₂ (by positivity))
        Real.pi_pos.le).trans hs_double
    calc ‖u₂‖ ≤ Real.exp (cgoBetaND ξ s * R) * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) :=
            norm_cgoWavefieldL2ND_le hd hX hR hXsub ξ k η₂ hs hRL hs2
      _ ≤ Real.exp (2 * R * s) * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hβR_le) (by positivity)
  have hexp_H : Real.exp (2 * Real.log 3 + 2 * Real.log (3 * s / |k|)) =
      81 * s ^ 2 / k ^ 2 := by
    rw [Real.exp_add]
    have h1 : Real.exp (2 * Real.log 3) = 9 := by
      have : 2 * Real.log 3 = Real.log (3 ^ 2) := by rw [Real.log_pow]; ring
      rw [this, Real.exp_log (by norm_num)]; norm_num
    have h2 : Real.exp (2 * Real.log (3 * s / |k|)) = (3 * s / |k|) ^ 2 := by
      have : 2 * Real.log (3 * s / |k|) = Real.log ((3 * s / |k|) ^ 2) := by
        rw [Real.log_pow]; ring
      rw [this, Real.exp_log (by positivity)]
    rw [h1, h2, div_pow, sq_abs]; ring
  have hexp_comb :
      Real.exp (2 * R * s) *
        Real.exp (2 * |k| * R * Real.exp (2 * Real.log 3 + 2 * Real.log (3 * s / |k|))) ≤
      Real.exp ((164 * R / |k|) * s ^ 2) := by
    rw [hexp_H, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : 2 * |k| * R * (81 * s ^ 2 / k ^ 2) = (162 * R / |k|) * s ^ 2 := by
      have hk2 : k ^ 2 = |k| * |k| := by rw [← sq_abs, sq]
      rw [hk2]; field_simp [hk_pos.ne']; ring
    have h2 : 2 * R * s ≤ (2 * R / |k|) * s ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
      have hmul : 2 * R * s * |k| ≤ 2 * R * s * s :=
        mul_le_mul_of_nonneg_left hks (by positivity)
      linarith
    calc 2 * R * s + 2 * |k| * R * (81 * s ^ 2 / k ^ 2)
        = 2 * R * s + (162 * R / |k|) * s ^ 2 := by rw [h1]
      _ ≤ (2 * R / |k|) * s ^ 2 + (162 * R / |k|) * s ^ 2 := add_le_add h2 le_rfl
      _ = (164 * R / |k|) * s ^ 2 := by ring
  set M_big : ℝ := C_amp * Real.exp ((164 * R / |k|) * s ^ 2)
  have hM_big_ge1 : 1 ≤ M_big :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_exp (by positivity))
  have hM_ge :
      k ^ 2 * Real.sqrt (volume X).toReal * (‖η₁‖ * ‖u₁‖ + ‖η₂‖ * ‖u₂‖) *
        Real.exp (2 * |k| * R * Real.exp (2 * Real.log 3 + 2 * Real.log (3 * s / |k|))) ≤
      M_big := by
    have hC0 : 2 * k ^ 2 * Real.sqrt (volume X).toReal * M_η *
        (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) ≤ C_amp := le_max_left _ _
    have hsum_u : ‖η₁‖ * ‖u₁‖ + ‖η₂‖ * ‖u₂‖ ≤
        2 * M_η * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) * Real.exp (2 * R * s) := by
      have h1 := mul_le_mul hη₁ hu₁_le (norm_nonneg _) hM_η
      have h2 := mul_le_mul hη₂ hu₂_le (norm_nonneg _) hM_η
      linarith
    dsimp only [M_big]
    calc k ^ 2 * Real.sqrt (volume X).toReal * (‖η₁‖ * ‖u₁‖ + ‖η₂‖ * ‖u₂‖) *
            Real.exp (2 * |k| * R * Real.exp (2 * Real.log 3 + 2 * Real.log (3 * s / |k|)))
        ≤ k ^ 2 * Real.sqrt (volume X).toReal *
            (2 * M_η * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) * Real.exp (2 * R * s)) *
            Real.exp (2 * |k| * R * Real.exp (2 * Real.log 3 + 2 * Real.log (3 * s / |k|))) := by
          gcongr
      _ = (2 * k ^ 2 * Real.sqrt (volume X).toReal * M_η *
            (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))) *
            (Real.exp (2 * R * s) *
              Real.exp (2 * |k| * R *
                Real.exp (2 * Real.log 3 + 2 * Real.log (3 * s / |k|)))) := by ring
      _ ≤ C_amp * Real.exp ((164 * R / |k|) * s ^ 2) :=
          mul_le_mul hC0 hexp_comb (by positivity) (le_trans zero_le_one (le_max_right _ _))
  have hstab := scatteringAmp_limited_aperture_patch_to_complex_stability_ND hd k hX hR hXsub
    (cgoFrameND hd ξ) η₁ η₂ u₁ u₂ hHref le_rfl hH₂_ge hδ0 hM_ge (hδ1.trans hM_big_ge1) hφ hθ
    hpatch hφ₀_le hθ₀_le
  rw [scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND hd hX hR hXsub hk η₁ ξ hs hRL,
    scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND hd hX hR hXsub hk η₂ ξ hs hRL]
    at hstab
  -- Lower bound `τ ≥ (1 / 2) ^ patchTotalOrder φ₁ φ₂ θ₁ θ₂` and simplify `M_big ^ (1 - τ) ≤ M_big`.
  set N₁ := patchStepCount φ₁ φ₂ (2 * Real.log 3)
  set N₂ := patchStepCount θ₁ θ₂ (2 * Real.log 3)
  set α₁ := 1 - |(cgoPhiND ξ s).im| / (2 * Real.log 3)
  set α₂ := 1 - |(cgoTheta k s).im| / (2 * Real.log (3 * s / |k|))
  set τ := (1 / (2 : ℝ)) ^ (N₁ + N₂) * (α₁ * α₂)
  have hα₁_ge : 1 / (2 : ℝ) ≤ α₁ := by
    dsimp only [α₁]; rw [abs_of_nonneg hφ₀_nn]
    have hdiv : (cgoPhiND ξ s).im / (2 * Real.log 3) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [cgoPhiND_im_le_log_three hs hξ]
    linarith
  have hα₂_ge : 1 / (2 : ℝ) ≤ α₂ := by
    dsimp only [α₂]; rw [abs_of_nonneg hθ₀_nn]
    have hlog3s : 0 < Real.log (3 * s / |k|) := Real.log_pos h3s_gt1
    have hdiv : (cgoTheta k s).im / (2 * Real.log (3 * s / |k|)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [cgoTheta_im_le_log_three_mul hk hks]
    linarith
  have hα_ge : (1 / (2 : ℝ)) ^ 2 ≤ α₁ * α₂ := by
    have : (1 / (2 : ℝ)) * (1 / 2) ≤ α₁ * α₂ :=
      mul_le_mul hα₁_ge hα₂_ge (by norm_num) (by linarith)
    linarith
  have hτ_ge : (1 / (2 : ℝ)) ^ patchTotalOrder φ₁ φ₂ θ₁ θ₂ ≤ τ := by
    unfold patchTotalOrder
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hα_ge (by positivity)
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by positivity) hτ_ge
  have hδ_pow : δ ^ τ ≤ δ ^ ((1 / (2 : ℝ)) ^ patchTotalOrder φ₁ φ₂ θ₁ θ₂) := by
    by_cases hδz : δ = 0
    · rw [hδz, Real.zero_rpow hτ_pos.ne', Real.zero_rpow (by positivity)]
    · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hδ0 (Ne.symm hδz)) hδ1 hτ_ge
  have hM_pow : M_big ^ (1 - τ) ≤ M_big := by
    calc M_big ^ (1 - τ) ≤ M_big ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM_big_ge1 (by linarith)
      _ = M_big := Real.rpow_one M_big
  calc ‖cgoScatteringTransformND hd hX hR hXsub k η₁ ξ s hRL -
          cgoScatteringTransformND hd hX hR hXsub k η₂ ξ s hRL‖
      ≤ δ ^ τ * M_big ^ (1 - τ) := hstab
    _ ≤ δ ^ ((1 / (2 : ℝ)) ^ patchTotalOrder φ₁ φ₂ θ₁ θ₂) * M_big :=
        mul_le_mul hδ_pow hM_pow (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hδ0 _)
    _ = C_amp * δ ^ ((1 / (2 : ℝ)) ^ patchTotalOrder φ₁ φ₂ θ₁ θ₂) *
          Real.exp ((164 * R / |k|) * s ^ 2) := by
        dsimp only [M_big]; ring

/-- **Limited-Aperture Real-Patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}` → Pointwise Fourier Stability
(`∀ d ≥ 3`):**
for arbitrary-contrast `η₁, η₂ ∈ L^∞(X)` (**zero Born smallness!**), purely real patch discrepancy
`≤ δ ∈ [0, 1]` directly controls `‖𝓕(1_X η₁)(ζ) - 𝓕(1_X η₂)(ζ)‖` for every `π ‖ζ‖ ≤ s`! -/
theorem limited_aperture_patch_to_fourier_stability_ND {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η₁ η₂ : LInfRd d X) {M_η : ℝ} (hM_η : 0 ≤ M_η) (hη₁ : ‖η₁‖ ≤ M_η) (hη₂ : ‖η₂‖ ≤ M_η)
    (ζ : Rd d) {s : ℝ} (hks : |k| ≤ s) (hs_double : L * k ^ 2 * M_η / Real.pi ≤ s)
    (hζ : Real.pi * ‖ζ‖ ≤ s) {φ₁ φ₂ θ₁ θ₂ δ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hpatch : ∀ φ ∈ Set.Icc φ₁ φ₂, ∀ θ ∈ Set.Icc θ₁ θ₂,
      ‖scatteringAmpRealND k η₁ (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₁
            (lt_of_lt_of_le (abs_pos.mpr hk) hks) hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ) -
        scatteringAmpRealND k η₂ (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₂
            (lt_of_lt_of_le (abs_pos.mpr hk) hks) hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ) :
    let C_amp := max
      (2 * k ^ 2 * Real.sqrt (volume X).toReal * M_η *
        (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))) 1
    let C_rem := 2 * L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi
    ‖𝓕 (contrastExtND X η₁) ζ - 𝓕 (contrastExtND X η₂) ζ‖ ≤
      (C_amp / k ^ 2) * δ ^ ((1 / (2 : ℝ)) ^ patchTotalOrder φ₁ φ₂ θ₁ θ₂) *
        Real.exp ((164 * R / |k|) * s ^ 2) + C_rem / s := by
  intro C_amp C_rem
  have hs : 0 < s := lt_of_lt_of_le (abs_pos.mpr hk) hks
  have hL : 0 < L := by linarith
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  set ξ : Rd d := (2 * Real.pi) • ζ
  have hξ_norm : ‖ξ‖ ≤ 2 * s := by
    dsimp only [ξ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    linarith
  have hξ_inv : (2 * Real.pi)⁻¹ • ξ = ζ := by
    dsimp only [ξ]
    rw [smul_smul, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_smul]
  have hs_big₁ : L * k ^ 2 * ‖η₁‖ / (2 * Real.pi) < s := by
    have h1 : L * k ^ 2 * ‖η₁‖ / (2 * Real.pi) ≤ (L * k ^ 2 * M_η / Real.pi) / 2 := by
      have : L * k ^ 2 * ‖η₁‖ / (2 * Real.pi) = (L * k ^ 2 * ‖η₁‖ / Real.pi) / 2 := by ring
      rw [this]; gcongr
    linarith
  have hs_big₂ : L * k ^ 2 * ‖η₂‖ / (2 * Real.pi) < s := by
    have h2 : L * k ^ 2 * ‖η₂‖ / (2 * Real.pi) ≤ (L * k ^ 2 * M_η / Real.pi) / 2 := by
      have : L * k ^ 2 * ‖η₂‖ / (2 * Real.pi) = (L * k ^ 2 * ‖η₂‖ / Real.pi) / 2 := by ring
      rw [this]; gcongr
    linarith
  have hrem₁ := norm_cgoScatteringTransformND_sub_fourier_le hd hX hR hXsub hk η₁ ξ hs hRL hs_big₁
  have hrem₂ := norm_cgoScatteringTransformND_sub_fourier_le hd hX hR hXsub hk η₂ ξ hs hRL hs_big₂
  rw [hξ_inv] at hrem₁ hrem₂
  have hLk_le : L * k ^ 2 * M_η ≤ Real.pi * s := by
    have := (div_le_iff₀ Real.pi_pos).mp hs_double; linarith
  have hpis_pos : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  have hrem₁_le : L ^ (d + 1) * k ^ 2 * ‖η₁‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η₁‖) ≤
      L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := by
    have hden₁ : Real.pi * s ≤ 2 * Real.pi * s - L * k ^ 2 * ‖η₁‖ := by
      have : L * k ^ 2 * ‖η₁‖ ≤ L * k ^ 2 * M_η := by gcongr
      linarith
    have hden₁_nn : 0 ≤ 2 * Real.pi * s - L * k ^ 2 * ‖η₁‖ := by linarith
    calc L ^ (d + 1) * k ^ 2 * ‖η₁‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η₁‖)
        ≤ L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η₁‖) :=
          div_le_div_of_nonneg_right (by gcongr) hden₁_nn
      _ ≤ L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) :=
          div_le_div_of_nonneg_left (by positivity) hpis_pos hden₁
  have hrem₂_le : L ^ (d + 1) * k ^ 2 * ‖η₂‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η₂‖) ≤
      L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := by
    have hden₂ : Real.pi * s ≤ 2 * Real.pi * s - L * k ^ 2 * ‖η₂‖ := by
      have : L * k ^ 2 * ‖η₂‖ ≤ L * k ^ 2 * M_η := by gcongr
      linarith
    have hden₂_nn : 0 ≤ 2 * Real.pi * s - L * k ^ 2 * ‖η₂‖ := by linarith
    calc L ^ (d + 1) * k ^ 2 * ‖η₂‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η₂‖)
        ≤ L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η₂‖) :=
          div_le_div_of_nonneg_right (by gcongr) hden₂_nn
      _ ≤ L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) :=
          div_le_div_of_nonneg_left (by positivity) hpis_pos hden₂
  have hcgo := limited_aperture_patch_to_cgoTransform_stability_ND hd hX hR hXsub hk hRL η₁ η₂
    hM_η hη₁ hη₂ ξ hks hs_double hξ_norm hφ hθ hδ0 hδ1 hpatch
  set t₁ := cgoScatteringTransformND hd hX hR hXsub k η₁ ξ s hRL
  set t₂ := cgoScatteringTransformND hd hX hR hXsub k η₂ ξ s hRL
  set f₁ := 𝓕 (contrastExtND X η₁) ζ
  set f₂ := 𝓕 (contrastExtND X η₂) ζ
  have hsplit : f₁ - f₂ =
      (((k ^ 2 : ℝ) : ℂ)⁻¹ * (t₁ - t₂)) -
        (((k ^ 2 : ℝ) : ℂ)⁻¹ * t₁ - f₁) +
        (((k ^ 2 : ℝ) : ℂ)⁻¹ * t₂ - f₂) := by ring
  have hnorm_cgo : ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * (t₁ - t₂)‖ ≤
      (C_amp / k ^ 2) * δ ^ ((1 / (2 : ℝ)) ^ patchTotalOrder φ₁ φ₂ θ₁ θ₂) *
        Real.exp ((164 * R / |k|) * s ^ 2) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk2_pos]
    calc (k ^ 2)⁻¹ * ‖t₁ - t₂‖
        ≤ (k ^ 2)⁻¹ * (C_amp * δ ^ ((1 / (2 : ℝ)) ^ patchTotalOrder φ₁ φ₂ θ₁ θ₂) *
            Real.exp ((164 * R / |k|) * s ^ 2)) := by gcongr
      _ = (C_amp / k ^ 2) * δ ^ ((1 / (2 : ℝ)) ^ patchTotalOrder φ₁ φ₂ θ₁ θ₂) *
            Real.exp ((164 * R / |k|) * s ^ 2) := by ring
  calc ‖f₁ - f₂‖
      = ‖(((k ^ 2 : ℝ) : ℂ)⁻¹ * (t₁ - t₂)) - (((k ^ 2 : ℝ) : ℂ)⁻¹ * t₁ - f₁) +
          (((k ^ 2 : ℝ) : ℂ)⁻¹ * t₂ - f₂)‖ := by rw [hsplit]
    _ ≤ ‖(((k ^ 2 : ℝ) : ℂ)⁻¹ * (t₁ - t₂)) - (((k ^ 2 : ℝ) : ℂ)⁻¹ * t₁ - f₁)‖ +
          ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * t₂ - f₂‖ := norm_add_le _ _
    _ ≤ (‖((k ^ 2 : ℝ) : ℂ)⁻¹ * (t₁ - t₂)‖ + ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * t₁ - f₁‖) +
          ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * t₂ - f₂‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ((C_amp / k ^ 2) * δ ^ ((1 / (2 : ℝ)) ^ patchTotalOrder φ₁ φ₂ θ₁ θ₂) *
          Real.exp ((164 * R / |k|) * s ^ 2) +
          L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s)) +
          L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) :=
        add_le_add (add_le_add hnorm_cgo (hrem₁.trans hrem₁_le)) (hrem₂.trans hrem₂_le)
    _ = (C_amp / k ^ 2) * δ ^ ((1 / (2 : ℝ)) ^ patchTotalOrder φ₁ φ₂ θ₁ θ₂) *
          Real.exp ((164 * R / |k|) * s ^ 2) + C_rem / s := by
        dsimp only [C_rem]
        field_simp [Real.pi_pos.ne', hs.ne']
        ring

end LimitedApertureFourierStabilityND

/-! ### Section 3: Limited-Aperture Real-Patch → `L²(ℝᵈ)` Logarithmic Stability & Capstone -/

section LimitedApertureL2CapstoneND

/-- Explicit logarithmic stability prefactor `C_patch` for limited-aperture real-patch
`[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}` continuation in dimension `d ≥ 3`. -/
def limitedApertureLogStabilityConstND (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ : ℝ) : ℝ :=
  let c_pw := 164 * R / |k|
  let s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  let C_amp := max
    (2 * k ^ 2 * Real.sqrt (volume X).toReal * M_η *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))) 1
  let C_rem := 2 * L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi
  let C_F := C_amp / (k ^ 2 * c_pw * s_min) + C_rem
  let N := patchTotalOrder φ₁ φ₂ θ₁ θ₂
  (Real.sqrt (unitBallVol d) * C_F / Real.pi + 2 * S_H) *
    ((2 : ℝ) ^ (N + 1) * c_pw * Real.pi ^ 2) ^ (α / (2 * α + (d : ℝ)))

/-- Explicit small-noise threshold `δ_patch` for limited-aperture real-patch continuation. -/
def limitedApertureLogThresholdND (R k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ) : ℝ :=
  let c_pw := 164 * R / |k|
  let s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  let N := patchTotalOrder φ₁ φ₂ θ₁ θ₂
  Real.exp (-((2 : ℝ) ^ (N + 1) * c_pw * s_min ^ 2))

theorem limitedApertureLogThresholdND_pos {R k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} :
    0 < limitedApertureLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂ :=
  Real.exp_pos _

/-- **EXPLICIT CLOSED-FORM LIMITED-APERTURE REAL-PATCH `S^{d-1}` → `L²(ℝᵈ)` LOGARITHMIC
STABILITY LAW (`∀ d ≥ 3`):**
for EVERY dimension `d ≥ 3`, EVERY nonzero wavenumber `k ≠ 0`, EVERY bounded measurable scatterer
`X ⊆ closedBall 0 R` (`L > 2 R`), EVERY non-empty real detector patch
`[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}` (`φ₁ < φ₂`, `θ₁ < θ₂` — arbitrarily small aperture!), and ANY two
arbitrarily strong `H^α` contrasts `η₁, η₂ ∈ L^∞(X)` (**zero Born smallness, zero full-sphere data,
zero complex-angle data!**):
$$\|\eta_{1, L^2} - \eta_{2, L^2}\|_{L^2(\mathbb{R}^d)}
  \le C_{\mathrm{patch}} \cdot \bigl(\log(1 / \delta)\bigr)^{-\frac{\alpha}{2\alpha + d}}.$$ -/
theorem limited_aperture_patch_to_L2_log_rate_ND {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η₁ η₂ : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hη₁ : ‖η₁‖ ≤ M_η) (hη₂ : ‖η₂‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob₁_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2) volume)
    (hsob₁_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hsob₂_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2) volume)
    (hsob₂_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2 ≤ S_H ^ 2)
    {φ₁ φ₂ θ₁ θ₂ δ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ limitedApertureLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂)
    (hpatch :
      let c_pw := 164 * R / |k|
      let N := patchTotalOrder φ₁ φ₂ θ₁ θ₂
      let s := Real.sqrt (Real.log (1 / δ) / ((2 : ℝ) ^ (N + 1) * c_pw))
      let ρ := (s / Real.pi) ^ (2 / (2 * α + (d : ℝ)))
      ∀ (hs : 0 < s), ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ,
        ∀ φ ∈ Set.Icc φ₁ φ₂, ∀ θ ∈ Set.Icc θ₁ θ₂,
          ‖scatteringAmpRealND k η₁
                (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₁ hs hRL)
                (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ) -
            scatteringAmpRealND k η₂
                (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₂ hs hRL)
                (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ) :
    let η₁_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η₁).toLp (contrastExtND X η₁)
    let η₂_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η₂).toLp (contrastExtND X η₂)
    ‖η₁_L2 - η₂_L2‖ ≤
      limitedApertureLogStabilityConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
        (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
  intro η₁_L2 η₂_L2
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hL : 0 < L := by linarith
  set c_pw : ℝ := 164 * R / |k|
  have hcpw_pos : 0 < c_pw := by dsimp only [c_pw]; positivity
  set s_min : ℝ := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  have hs_min_pos : 0 < s_min := lt_of_lt_of_le Real.pi_pos (le_max_right _ _)
  set N : ℕ := patchTotalOrder φ₁ φ₂ θ₁ θ₂
  have h2N1_pos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
  have hlog_ge : (2 : ℝ) ^ (N + 1) * c_pw * s_min ^ 2 ≤ Real.log (1 / δ) := by
    have hlog_le : Real.log δ ≤ -((2 : ℝ) ^ (N + 1) * c_pw * s_min ^ 2) := by
      have h1 := Real.log_le_log hδ_pos hδ_le
      dsimp only [limitedApertureLogThresholdND] at h1
      rwa [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (by positivity) hlog_ge
  have hδ_le1 : δ ≤ 1 := by
    have h1 : limitedApertureLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂ ≤ 1 := by
      have hnn : 0 ≤ (2 : ℝ) ^ (N + 1) * c_pw * s_min ^ 2 := by positivity
      dsimp only [limitedApertureLogThresholdND]
      exact Real.exp_le_one_iff.mpr (by dsimp only [N, c_pw, s_min] at hnn; linarith)
    exact hδ_le.trans h1
  set s : ℝ := Real.sqrt (Real.log (1 / δ) / ((2 : ℝ) ^ (N + 1) * c_pw))
  have hs_ge_smin : s_min ≤ s := by
    dsimp only [s]
    rw [Real.le_sqrt hs_min_pos.le (by positivity), le_div_iff₀ (by positivity)]
    linarith
  have hks : |k| ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs_ge_smin)
  have hs_double : L * k ^ 2 * M_η / Real.pi ≤ s :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hs_ge_smin)
  have hpi_le_s : Real.pi ≤ s := (le_max_right _ _).trans hs_ge_smin
  have hs_pos : 0 < s := lt_of_lt_of_le Real.pi_pos hpi_le_s
  have hs_sq : s ^ 2 = Real.log (1 / δ) / ((2 : ℝ) ^ (N + 1) * c_pw) := Real.sq_sqrt (by positivity)
  set ρ : ℝ := (s / Real.pi) ^ (2 / (2 * α + (d : ℝ)))
  have hs_div_pi_ge : 1 ≤ s / Real.pi := (one_le_div Real.pi_pos).mpr hpi_le_s
  have hs_div_pi_pos : 0 < s / Real.pi := lt_of_lt_of_le zero_lt_one hs_div_pi_ge
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hs_div_pi_pos _
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_pos : 0 < 2 * α + (d : ℝ) := by linarith
  have hexp_le1 : 2 / (2 * α + (d : ℝ)) ≤ 1 := by rw [div_le_one hden_pos]; linarith
  have hρs : Real.pi * ρ ≤ s := by
    have hρ_le : ρ ≤ s / Real.pi :=
      (Real.rpow_le_rpow_of_exponent_le hs_div_pi_ge hexp_le1).trans_eq (Real.rpow_one _)
    have := mul_le_mul_of_nonneg_left hρ_le Real.pi_pos.le
    rwa [mul_div_cancel₀ _ Real.pi_pos.ne'] at this
  -- Step 1: exact cancellation
  -- `δ^((1/2)^N) * exp(c_pw * s²) = (exp(c_pw * s²))⁻¹ ≤ (c_pw * s_min * s)⁻¹`.
  have hexp_eq : Real.exp (c_pw * s ^ 2) = δ ^ (-((1 / (2 : ℝ)) ^ (N + 1))) := by
    have hc : c_pw * s ^ 2 = Real.log (1 / δ) * (1 / (2 : ℝ)) ^ (N + 1) := by
      rw [hs_sq, div_pow, one_pow]
      field_simp [hcpw_pos.ne', h2N1_pos.ne']
    rw [hc, one_div, Real.log_inv, Real.rpow_def_of_pos hδ_pos]
    congr 1
    ring
  have hδ_exp : δ ^ ((1 / (2 : ℝ)) ^ N) * Real.exp (c_pw * s ^ 2) ≤ 1 / (c_pw * s_min * s) := by
    have hcancel : δ ^ ((1 / (2 : ℝ)) ^ N) * Real.exp (c_pw * s ^ 2) =
        (Real.exp (c_pw * s ^ 2))⁻¹ := by
      rw [hexp_eq, ← Real.rpow_add hδ_pos, ← Real.rpow_neg hδ_pos.le]
      congr 1
      rw [pow_succ]
      ring
    rw [hcancel, one_div]
    apply inv_anti₀ (by positivity)
    calc c_pw * s_min * s ≤ c_pw * s * s := by gcongr
      _ = c_pw * s ^ 2 := by ring
      _ ≤ c_pw * s ^ 2 + 1 := by linarith
      _ ≤ Real.exp (c_pw * s ^ 2) := Real.add_one_le_exp _
  -- Step 2: uniform Fourier bound `C_F / s` on `closedBall 0 ρ`.
  set C_amp := max
    (2 * k ^ 2 * Real.sqrt (volume X).toReal * M_η *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))) 1
  set C_rem := 2 * L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi
  set C_F := C_amp / (k ^ 2 * c_pw * s_min) + C_rem
  have hC_amp_nn : 0 ≤ C_amp := le_trans zero_le_one (le_max_right _ _)
  have hC_F_nn : 0 ≤ C_F := by dsimp only [C_F, C_rem]; positivity
  have hF_err : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ,
      ‖𝓕 (contrastExtND X η₁) ζ - 𝓕 (contrastExtND X η₂) ζ‖ ≤ C_F / s := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    have hζs : Real.pi * ‖ζ‖ ≤ s :=
      (mul_le_mul_of_nonneg_left hζ_norm Real.pi_pos.le).trans hρs
    have hpt := limited_aperture_patch_to_fourier_stability_ND hd hX hR hXsub hk hRL η₁ η₂
      hM_η hη₁ hη₂ ζ hks hs_double hζs hφ hθ hδ_pos.le hδ_le1 (hpatch hs_pos ζ hζ)
    have hterm1 : (C_amp / k ^ 2) * (δ ^ ((1 / (2 : ℝ)) ^ N) * Real.exp (c_pw * s ^ 2)) ≤
        (C_amp / k ^ 2) * (1 / (c_pw * s_min * s)) :=
      mul_le_mul_of_nonneg_left hδ_exp (div_nonneg hC_amp_nn hk2_pos.le)
    have hrew : (C_amp / k ^ 2) * (1 / (c_pw * s_min * s)) + C_rem / s = C_F / s := by
      dsimp only [C_F]
      field_simp [hk2_pos.ne', hcpw_pos.ne', hs_min_pos.ne', hs_pos.ne']
    have hpt' : ‖𝓕 (contrastExtND X η₁) ζ - 𝓕 (contrastExtND X η₂) ζ‖ ≤
        (C_amp / k ^ 2) * δ ^ ((1 / (2 : ℝ)) ^ N) * Real.exp (c_pw * s ^ 2) + C_rem / s := hpt
    linarith [mul_assoc (C_amp / k ^ 2) (δ ^ ((1 / (2 : ℝ)) ^ N)) (Real.exp (c_pw * s ^ 2))]
  -- Step 3: Plancherel low-frequency bound + Sobolev high-frequency tail + exact log-rate algebra.
  let B := Metric.closedBall (0 : Rd d) ρ
  have hball : MeasurableSet B := isClosed_closedBall.measurableSet
  have hlow := norm_spectralProj_closedBall_sub_le_ND hX hR hXsub η₁ η₂ hρ_pos
    (div_nonneg hC_F_nn hs_pos.le) hF_err
  have htail₁ := norm_sub_spectralProj_closedBall_le_of_sobolev_ND hX hR hXsub η₁ hα hSH hρ_pos
    hsob₁_int hsob₁_le
  have htail₂ := norm_sub_spectralProj_closedBall_le_of_sobolev_ND hX hR hXsub η₂ hα hSH hρ_pos
    hsob₂_int hsob₂_le
  have htail_sub : (η₁_L2 - η₂_L2) - spectralProj B hball (η₁_L2 - η₂_L2) =
      (η₁_L2 - spectralProj B hball η₁_L2) - (η₂_L2 - spectralProj B hball η₂_L2) := by
    rw [map_sub]; abel
  have htail_le : ‖(η₁_L2 - η₂_L2) - spectralProj B hball (η₁_L2 - η₂_L2)‖ ≤ 2 * S_H / ρ ^ α := by
    rw [htail_sub]
    calc ‖(η₁_L2 - spectralProj B hball η₁_L2) - (η₂_L2 - spectralProj B hball η₂_L2)‖
        ≤ ‖η₁_L2 - spectralProj B hball η₁_L2‖ + ‖η₂_L2 - spectralProj B hball η₂_L2‖ :=
          norm_sub_le _ _
      _ ≤ S_H / ρ ^ α + S_H / ρ ^ α := add_le_add htail₁ htail₂
      _ = 2 * S_H / ρ ^ α := by ring
  have hdecomp : η₁_L2 - η₂_L2 =
      spectralProj B hball (η₁_L2 - η₂_L2) +
        ((η₁_L2 - η₂_L2) - spectralProj B hball (η₁_L2 - η₂_L2)) := by abel
  have hterm_low : (C_F / s) * ρ ^ ((d : ℝ) / 2) =
      (C_F / Real.pi) * (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    dsimp only [ρ]
    rw [← Real.rpow_mul hs_div_pi_pos.le]
    have hsp : C_F / s = (C_F / Real.pi) * (s / Real.pi) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, inv_div]
      field_simp [Real.pi_pos.ne', hs_pos.ne']
    rw [hsp, mul_assoc, ← Real.rpow_add hs_div_pi_pos]
    congr 2; field_simp [hden_pos.ne']; ring
  have hterm_high : 2 * S_H / ρ ^ α =
      2 * S_H * (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    dsimp only [ρ]
    rw [← Real.rpow_mul hs_div_pi_pos.le, div_eq_mul_inv, ← Real.rpow_neg hs_div_pi_pos.le]
    congr 2; field_simp [hden_pos.ne']
  have hsp_log : (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) =
      ((2 : ℝ) ^ (N + 1) * c_pw * Real.pi ^ 2) ^ (α / (2 * α + (d : ℝ))) *
        (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
    have hsp_eq : s / Real.pi =
        (Real.log (1 / δ) / ((2 : ℝ) ^ (N + 1) * c_pw * Real.pi ^ 2)) ^ (1 / (2 : ℝ)) := by
      rw [← Real.sqrt_eq_rpow]
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) hs_div_pi_pos.le, div_pow, hs_sq, div_div]
    rw [hsp_eq, ← Real.rpow_mul (by positivity)]
    have hexp : (1 / (2 : ℝ)) * -(2 * α / (2 * α + (d : ℝ))) = -(α / (2 * α + (d : ℝ))) := by
      field_simp [hden_pos.ne']
    rw [hexp, Real.div_rpow hlog_pos.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
  calc ‖η₁_L2 - η₂_L2‖
      = ‖spectralProj B hball (η₁_L2 - η₂_L2) +
          ((η₁_L2 - η₂_L2) - spectralProj B hball (η₁_L2 - η₂_L2))‖ := by rw [← hdecomp]
    _ ≤ ‖spectralProj B hball (η₁_L2 - η₂_L2)‖ +
          ‖(η₁_L2 - η₂_L2) - spectralProj B hball (η₁_L2 - η₂_L2)‖ := norm_add_le _ _
    _ ≤ Real.sqrt (unitBallVol d) * (C_F / s) * ρ ^ ((d : ℝ) / 2) + 2 * S_H / ρ ^ α :=
        add_le_add hlow htail_le
    _ = (Real.sqrt (unitBallVol d) * C_F / Real.pi + 2 * S_H) *
          (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
        rw [mul_assoc (Real.sqrt (unitBallVol d)), hterm_low, hterm_high]; ring
    _ = limitedApertureLogStabilityConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
          (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
        rw [hsp_log]
        unfold limitedApertureLogStabilityConstND
        dsimp only [c_pw, s_min, C_amp, C_rem, C_F, N]
        ring

/-- **Vanishing-Noise Limit (`δ → 0⁺`) of the Limited-Aperture Logarithmic Stability Bound:** -/
theorem limited_aperture_patch_to_L2_tendsto_zero_ND (d : ℕ) (X : Set (Rd d))
    (R k L M_η : ℝ) {α : ℝ} (hα : 0 < α) (S_H φ₁ φ₂ θ₁ θ₂ : ℝ) :
    Tendsto (fun δ : ℝ =>
        limitedApertureLogStabilityConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
          (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hexp_pos : 0 < α / (2 * α + (d : ℝ)) := by positivity
  have hinv : Tendsto (fun δ : ℝ => 1 / δ) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun δ : ℝ => Real.log (1 / δ)) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hrpow : Tendsto
      (fun δ : ℝ => (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (tendsto_rpow_neg_atTop hexp_pos).comp hlog
  simpa only [mul_zero] using
    hrpow.const_mul (limitedApertureLogStabilityConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂)

/-- **TRACK A STEP 14 CAPSTONE — LIMITED-APERTURE REAL-PATCH LOGARITHMIC STABILITY,
MANDACHE OPTIMALITY & QUADRATIC GAUSS–NEWTON SUPER-RESOLUTION (`∀ d ≥ 3`):**
For EVERY spatial dimension `d ≥ 3`, EVERY nonzero wavenumber `k ≠ 0`, EVERY bounded measurable
scatterer `X ⊆ closedBall 0 R` (`L > 2 R`), and EVERY non-empty real detector patch
`[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}` (`φ₁ < φ₂`, `θ₁ < θ₂`):
1. **(Arbitrary-Contrast Limited-Aperture Real-Patch Logarithmic Upper Bound):**
   From purely real `S^{d-1}` discrepancy `≤ δ` ONLY on `[φ₁, φ₂] × [θ₁, θ₂]`, any two `H^α`
   contrasts satisfy `‖η₁_L2 - η₂_L2‖ ≤ C_patch * (log (1 / δ))^{-(α / (2α + d))}` with limit `0`
   as `δ → 0⁺`.
2. **(Sharp Mandache Lower Bound):** even with FULL `S^{d-1} × S^{d-1}` physical far-field data,
   no reconstruction operator can achieve Hölder stability `C δ^γ` (`γ > 0`).
3. **(Sub-Born FUP Super-Resolution — Doubly-Exponential `O((1/2)^{2^n - 1})` Gauss–Newton &
   Optimal Linear `O(δ)` Noise Floor):** concrete all-`d ≥ 3` Riesz–Helmholtz quadratic solver. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem limited_aperture_global_nonlinear_tomography_capstone_ND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r)
    (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (M_η : ℝ) (hM_η : 0 ≤ M_η) {α S_H φ₁ φ₂ θ₁ θ₂ : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
    -- (I) Arbitrary-contrast limited-aperture real-patch logarithmic L² stability & δ → 0⁺ limit
    (∀ (η₁ η₂ : LInfRd d X), ‖η₁‖ ≤ M_η → ‖η₂‖ ≤ M_η →
      Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2) volume →
      (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2 ≤ S_H ^ 2) →
      Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2) volume →
      (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2 ≤ S_H ^ 2) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ limitedApertureLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂ →
        (let c_pw := 164 * R / |k|
         let N := patchTotalOrder φ₁ φ₂ θ₁ θ₂
         let s := Real.sqrt (Real.log (1 / δ) / ((2 : ℝ) ^ (N + 1) * c_pw))
         let ρ := (s / Real.pi) ^ (2 / (2 * α + (d : ℝ)))
         ∀ (hs : 0 < s), ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ,
           ∀ φ ∈ Set.Icc φ₁ φ₂, ∀ θ ∈ Set.Icc θ₁ θ₂,
             ‖scatteringAmpRealND k η₁
                 (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₁ hs hRL)
                 (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ) -
               scatteringAmpRealND k η₂
                 (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₂ hs hRL)
                 (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ) →
        ‖(memLp_two_contrastExtND hX hR hXsub η₁).toLp (contrastExtND X η₁) -
          (memLp_two_contrastExtND hX hR hXsub η₂).toLp (contrastExtND X η₂)‖ ≤
          limitedApertureLogStabilityConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
            (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))) ∧
    Tendsto (fun δ : ℝ =>
        limitedApertureLogStabilityConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
          (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
    -- (II) Sharp Mandache lower bound (no Hölder stability even from full S^{d-1} × S^{d-1} data)
    (∀ (ℛ : (Rd d → Rd d → ℂ) → L2R d) {C γ : ℝ}, 0 ≤ C → 0 < γ →
      ¬ (∀ M : ℝ, max (2 * |k| / Real.pi + 1) 1 ≤ M →
        ∀ δ : ℝ, (∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
            ‖bornFarFieldND k
              (contrastExtND (Metric.closedBall (0 : Rd d) R)
                (modulatedBumpLInfND (by omega : 1 ≤ d) hR α M)) ω θ‖ ≤ δ) →
          max ‖ℛ (bornFarFieldND k 0) - 0‖
              ‖ℛ (bornFarFieldND k 0) -
                modulatedBumpL2ND (by omega : 1 ≤ d) hR α M‖ ≤ C * δ ^ γ)) ∧
    -- (III) Sub-Born FUP doubly-exponential Gauss-Newton quadratic solver + optimal O(δ) floor
    (∃ R_b : ℝ, 0 < R_b ∧
      (∀ η_star : SupportedL2 X hX, ‖η_star‖ ≤ R_b / 2 →
        (∀ n : ℕ, ‖lsGaussNewtonIter S K (S.forwardMap η_star) 0 n - η_star‖ ≤
          ‖η_star‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
        Tendsto (lsGaussNewtonIter S K (S.forwardMap η_star) 0) atTop (𝓝 η_star)) ∧
      (∀ (η_star : SupportedL2 X hX) (ϕ_δ : ι → L2R d) (δ : ℝ),
        ‖η_star‖ ≤ R_b / 2 → 0 ≤ δ →
        4 * (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹) * δ ≤ R_b / 2 →
        ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ →
        ∀ n : ℕ, ‖lsGaussNewtonIter S K ϕ_δ 0 n - η_star‖ ≤
          (1 / 2 : ℝ) ^ n * ‖η_star‖ +
            4 * (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹) * δ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η₁ η₂ hη₁ hη₂ hs1i hs1l hs2i hs2l δ hδ0 hδle hpatch
    exact limited_aperture_patch_to_L2_log_rate_ND hd hX hR hXsub hk hRL η₁ η₂
      hM_η hη₁ hη₂ hα hSH hs1i hs1l hs2i hs2l hφ hθ hδ0 hδle hpatch
  · exact limited_aperture_patch_to_L2_tendsto_zero_ND d X R k L M_η hα S_H φ₁ φ₂ θ₁ θ₂
  · exact (no_holder_stability_for_compact_farField_ND (by omega : 1 ≤ d) k hR hα).choose_spec.2.2.2
  · exact multiAngle_rieszND_gaussNewton_quadratic_convergence (by omega : 1 ≤ d) k_v θ_v
      hαr0 hαrd hR hX Y hY hXsub hnorm hα1

end LimitedApertureL2CapstoneND

end MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
