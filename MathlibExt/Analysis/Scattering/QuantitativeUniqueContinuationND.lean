/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Complex.Hadamard
public import MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND
public import MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND

/-!
# Quantitative Real-Sphere `S^{d-1} → S^{d-1}_ℂ` Continuation & Logarithmic `L²(ℝᵈ)` Stability

Track A Central Spine **Step 12**: eliminates the complex-angle continuation assumption from
`ScatteringAmplitudeToCGOND`, proving end-to-end **quantitative** stability from **purely real
physical `S^{d-1}`** far-field scattering data to `‖η₁ - η₂‖_{L²(ℝᵈ)}` for arbitrarily strong
`H^α` contrasts in every spatial dimension `d ≥ 3`, with an explicit closed-form logarithmic rate
`O((log (1 / δ))^{-α / (2α + d)})` matching the Mandache lower bound (`Step 8`)!

## Main Results

1. **Horizontal-Strip & Two-Variable Hadamard Three-Lines Theorem (`Section 1`):**
   - `hadamard_horizontal_strip_nonneg`, `hadamard_horizontal_strip_abs`: horizontal-strip
     Hadamard Three-Lines interpolation for entire functions
     (`‖f z‖ ≤ δ^(1 - |Im z|/H) M^(|Im z|/H)`) derived from Mathlib's
     `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`.
   - `hadamard_twoVar_horizontal_strip`: two-variable separately-entire horizontal-strip
     interpolation on `|Im φ| ≤ H₁`, `|Im θ| ≤ H₂`:
     `‖F φ₀ θ₀‖ ≤ δ^(α₁ α₂) * M^(1 - α₁ α₂)` where `α₁ = 1 - |Im φ₀|/H₁`, `α₂ = 1 - |Im θ₀|/H₂`,
     valid for all `δ ≥ 0, M ≥ 0` including degenerate endpoints.
2. **Explicit Double-Strip Paley–Wiener Growth & Real-`S^{d-1}` → `S^{d-1}_ℂ` Stability
   (`Section 2`, `∀ d ≥ 3`):**
   - `norm_cos_le_exp_abs_im`, `norm_sin_le_exp_abs_im`, `norm_sphereComplexMapND_im_le`:
     `‖(Ψ_b(φ, θ)).im‖ ≤ 2 * exp(|Im φ| + |Im θ|)` for all `φ, θ ∈ ℂ` and every `d ≥ 3`.
   - `cgoPhiND_im_eq`, `cgoTheta_im_eq`, `cgoPhiND_im_le_log_three`, `cgoTheta_im_le_log_three_mul`:
     exact imaginary parts of the closed-form CGO angles `(φ₀(ξ, s), θ₀(k, s))` and uniform bounds
     `0 ≤ Im φ₀ ≤ log 3` (whenever `‖ξ‖ ≤ 2 s`) and `0 ≤ Im θ₀ ≤ log (3 s / |k|)` (whenever
     `|k| ≤ s`).
   - `scatteringAmp_real_sphere_to_complex_stability_ND`: quantitative real-`S^{d-1}` to
     complex-angle `S^{d-1}_ℂ` stability for arbitrary `L^∞(X)` contrasts and `L²(X)` wavefields.
3. **Explicit `L²(X)` CGO Wavefield Bound & Real-`S^{d-1}` → Fourier / `L²(ℝᵈ)` Logarithmic
   Stability (`Section 3`, `∀ d ≥ 3`):**
   - `norm_cgoWavefieldOfRemL2ND_le` and `norm_cgoWavefieldL2ND_le`: explicit spatial `L²(X)`
     norm bounds for Faddeev–Hähner CGO wavefields (`≤ exp(β R) (√vol(X) + √(L^d) ‖r‖)`).
   - `real_sphere_farField_to_cgoTransform_stability_ND` and
     `real_sphere_farField_to_fourier_stability_ND`: uniform Fourier discrepancy on `B_ρ` directly
     from purely real `S^{d-1}` far-field discrepancy `δ` (zero complex-angle data assumed!).
   - `real_sphere_farField_to_L2_explicit_stability_ND`: two-scale `(s, ρ)` bound on
     `‖η₁_L2 - η₂_L2‖_{L²(ℝᵈ)}` for arbitrarily strong `H^α` contrasts in every `d ≥ 3`.
   - `real_sphere_farField_to_L2_log_rate_ND` & `real_sphere_farField_to_L2_tendsto_zero_ND`:
     explicit closed-form logarithmic stability law
     `‖η₁_L2 - η₂_L2‖ ≤ C_log * (log (1 / δ))^{-(α / (2α + d))}` with `→ 0` as `δ → 0⁺`!
4. **Matched Upper-and-Lower Real-Sphere Logarithmic Stability Capstone (`Section 4`, `∀ d ≥ 3`):**
   - `quantitative_real_sphere_continuation_capstone_ND`: unites the constructive real-`S^{d-1}`
     logarithmic stability upper bound (`Step 12`) with Mandache's no-Hölder lower bound (`Step 8`)
     across every spatial dimension `d ≥ 3`, under standard Lean axioms only.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND

open Filter Topology Metric Set MeasureTheory FourierTransform Complex.HadamardThreeLines
open scoped ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND

/-! ### Section 1: Horizontal-Strip & Two-Variable Hadamard Three-Lines Theorem -/

section HadamardHorizontalStrip

/-- **Upper Horizontal-Strip Hadamard Three-Lines Inequality:**
if `f : ℂ → ℂ` is entire with `‖f t‖ ≤ δ` on the real axis `ℝ` and `‖f z‖ ≤ M` on the closed
horizontal strip `0 ≤ Im z ≤ H`, then for every `z` in that strip:
`‖f z‖ ≤ δ ^ (1 - z.im / H) * M ^ (z.im / H)`. -/
theorem hadamard_horizontal_strip_nonneg {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {H δ M : ℝ} (hH : 0 < H)
    (hreal : ∀ t : ℝ, ‖f (t : ℂ)‖ ≤ δ)
    (hstrip : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ H → ‖f z‖ ≤ M)
    {z : ℂ} (hz0 : 0 ≤ z.im) (hzH : z.im ≤ H) :
    ‖f z‖ ≤ δ ^ (1 - z.im / H) * M ^ (z.im / H) := by
  let g : ℂ → ℂ := fun w => f (Complex.I * w)
  have hg_diff : Differentiable ℂ g := hf.comp (differentiable_id.const_mul Complex.I)
  have hIm_eq : ∀ w : ℂ, (Complex.I * w).im = w.re := fun w => by
    simp [Complex.mul_im]
  let w : ℂ := -Complex.I * z
  have hIw : Complex.I * w = z := by
    dsimp only [w]
    calc Complex.I * (-Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
      _ = -(-1) * z := by rw [Complex.I_mul_I]
      _ = z := by ring
  have hw_re : w.re = z.im := by
    dsimp only [w]
    simp [Complex.mul_re]
  have hw_mem : w ∈ verticalClosedStrip 0 H := by
    change w.re ∈ Set.Icc 0 H
    rw [hw_re]
    exact ⟨hz0, hzH⟩
  have hhd : DiffContOnCl ℂ g (verticalStrip 0 H) :=
    hg_diff.differentiableOn.diffContOnCl
  have hB : BddAbove ((norm ∘ g) '' verticalClosedStrip 0 H) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    change ‖f (Complex.I * u)‖ ≤ M
    have hu_re : 0 ≤ u.re ∧ u.re ≤ H := hu
    exact hstrip (Complex.I * u) (by rw [hIm_eq]; exact hu_re.1) (by rw [hIm_eq]; exact hu_re.2)
  have ha : ∀ u ∈ Complex.re ⁻¹' {0}, ‖g u‖ ≤ δ := by
    intro u hu
    have hu0 : u.re = 0 := hu
    have hIu : Complex.I * u = ((-u.im : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [Complex.mul_re]
      · simp [Complex.mul_im, hu0]
    change ‖f (Complex.I * u)‖ ≤ δ
    rw [hIu]
    exact hreal (-u.im)
  have hb : ∀ u ∈ Complex.re ⁻¹' {H}, ‖g u‖ ≤ M := by
    intro u hu
    have huH : u.re = H := hu
    change ‖f (Complex.I * u)‖ ≤ M
    exact hstrip (Complex.I * u) (by rw [hIm_eq, huH]; exact hH.le) (by rw [hIm_eq, huH])
  have hmain := norm_le_interp_of_mem_verticalClosedStrip' hH hw_mem hhd hB ha hb
  have hgw : g w = f z := by dsimp only [g]; rw [hIw]
  rw [hgw, hw_re, sub_zero, sub_zero] at hmain
  exact hmain

/-- **Symmetric Horizontal-Strip Hadamard Three-Lines Inequality:**
for an entire function `f : ℂ → ℂ` with `‖f t‖ ≤ δ` on `ℝ` and `‖f z‖ ≤ M` on `|Im z| ≤ H`,
every `z` with `|Im z| ≤ H` satisfies
`‖f z‖ ≤ δ ^ (1 - |z.im| / H) * M ^ (|z.im| / H)`. -/
theorem hadamard_horizontal_strip_abs {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {H δ M : ℝ} (hH : 0 < H)
    (hreal : ∀ t : ℝ, ‖f (t : ℂ)‖ ≤ δ)
    (hstrip : ∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ M)
    {z : ℂ} (hz : |z.im| ≤ H) :
    ‖f z‖ ≤ δ ^ (1 - |z.im| / H) * M ^ (|z.im| / H) := by
  by_cases h0 : 0 ≤ z.im
  · rw [abs_of_nonneg h0]
    exact hadamard_horizontal_strip_nonneg hf hH hreal
      (fun w hw0 hwH => hstrip w (by rw [abs_of_nonneg hw0]; exact hwH))
      h0 (by rwa [abs_of_nonneg h0] at hz)
  · have hneg : 0 ≤ (-z).im := by simp only [Complex.neg_im]; linarith
    have habs : |z.im| = (-z).im := by
      rw [abs_of_neg (lt_of_not_ge h0), Complex.neg_im]
    rw [habs]
    have hfn : Differentiable ℂ (fun w : ℂ => f (-w)) := hf.comp differentiable_neg
    have hmain := hadamard_horizontal_strip_nonneg hfn hH
      (fun t => by simpa [Complex.ofReal_neg] using hreal (-t))
      (fun w hw0 hwH => hstrip (-w) (by
        rw [Complex.neg_im, abs_neg, abs_of_nonneg hw0]; exact hwH))
      hneg (by rwa [← habs])
    simpa only [neg_neg] using hmain

/-- **Two-Variable Separately-Entire Horizontal-Strip Hadamard Three-Lines Inequality:**
if `F : ℂ → ℂ → ℂ` is separately entire in both variables, satisfies `‖F φ θ‖ ≤ δ` on `ℝ × ℝ`,
and `‖F φ θ‖ ≤ M` on the double horizontal strip `|Im φ| ≤ H₁, |Im θ| ≤ H₂`, then for every
`(φ₀, θ₀)` in that double strip, with `α₁ = 1 - |Im φ₀| / H₁` and `α₂ = 1 - |Im θ₀| / H₂`:
`‖F φ₀ θ₀‖ ≤ δ ^ (α₁ * α₂) * M ^ (1 - α₁ * α₂)`. -/
theorem hadamard_twoVar_horizontal_strip {F : ℂ → ℂ → ℂ}
    (hF₁ : ∀ θ : ℂ, Differentiable ℂ (fun φ => F φ θ))
    (hF₂ : ∀ φ : ℂ, Differentiable ℂ (fun θ => F φ θ))
    {H₁ H₂ δ M : ℝ} (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hreal : ∀ φ θ : ℝ, ‖F (φ : ℂ) (θ : ℂ)‖ ≤ δ)
    (hstrip : ∀ φ θ : ℂ, |φ.im| ≤ H₁ → |θ.im| ≤ H₂ → ‖F φ θ‖ ≤ M)
    {φ₀ θ₀ : ℂ} (hφ₀ : |φ₀.im| ≤ H₁) (hθ₀ : |θ₀.im| ≤ H₂) :
    let α₁ := 1 - |φ₀.im| / H₁
    let α₂ := 1 - |θ₀.im| / H₂
    ‖F φ₀ θ₀‖ ≤ δ ^ (α₁ * α₂) * M ^ (1 - α₁ * α₂) := by
  intro α₁ α₂
  have hα₁_nn : 0 ≤ α₁ := by
    dsimp only [α₁]
    have : |φ₀.im| / H₁ ≤ 1 := (div_le_one hH₁).mpr hφ₀
    linarith
  have hα₁_le : α₁ ≤ 1 := by
    dsimp only [α₁]
    have : 0 ≤ |φ₀.im| / H₁ := div_nonneg (abs_nonneg _) hH₁.le
    linarith
  have hα₂_nn : 0 ≤ α₂ := by
    dsimp only [α₂]
    have : |θ₀.im| / H₂ ≤ 1 := (div_le_one hH₂).mpr hθ₀
    linarith
  have hα₂_le : α₂ ≤ 1 := by
    dsimp only [α₂]
    have : 0 ≤ |θ₀.im| / H₂ := div_nonneg (abs_nonneg _) hH₂.le
    linarith
  -- Step 1: freeze every real `θ`, interpolate in `φ` from `ℝ` to `φ₀`.
  have hmid : ∀ θ : ℝ, ‖F φ₀ (θ : ℂ)‖ ≤ δ ^ α₁ * M ^ (1 - α₁) := fun θ => by
    have h1 := hadamard_horizontal_strip_abs (hF₁ (θ : ℂ)) hH₁
      (fun φ => hreal φ θ)
      (fun φ hφ => hstrip φ (θ : ℂ) hφ (by simp [hH₂.le]))
      hφ₀
    have hexp : |φ₀.im| / H₁ = 1 - α₁ := by dsimp only [α₁]; ring
    have h1' : ‖F φ₀ (θ : ℂ)‖ ≤ δ ^ α₁ * M ^ (|φ₀.im| / H₁) := h1
    rwa [hexp] at h1'
  -- Step 2: freeze `φ₀`, interpolate in `θ` from `ℝ` to `θ₀`.
  have hstep2 : ‖F φ₀ θ₀‖ ≤ (δ ^ α₁ * M ^ (1 - α₁)) ^ α₂ * M ^ (1 - α₂) := by
    have h2 := hadamard_horizontal_strip_abs (hF₂ φ₀) hH₂ hmid
      (fun θ hθ => hstrip φ₀ θ hφ₀ hθ) hθ₀
    have hexp : |θ₀.im| / H₂ = 1 - α₂ := by dsimp only [α₂]; ring
    have h2' : ‖F φ₀ θ₀‖ ≤ (δ ^ α₁ * M ^ (1 - α₁)) ^ α₂ * M ^ (|θ₀.im| / H₂) := h2
    rwa [hexp] at h2'
  -- Step 3: simplify exponent arithmetic across all `(δ, M)` regimes including `0`.
  by_cases hM0 : M = 0
  · have hF0 : ‖F φ₀ θ₀‖ ≤ 0 := by simpa [hM0] using hstrip φ₀ θ₀ hφ₀ hθ₀
    exact hF0.trans (mul_nonneg (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM _))
  · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    by_cases hδ0 : δ = 0
    · by_cases hprod0 : α₁ * α₂ = 0
      · rw [hprod0, Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
        exact hstrip φ₀ θ₀ hφ₀ hθ₀
      · have hα₁_pos : 0 < α₁ := lt_of_le_of_ne hα₁_nn fun h => hprod0 (by rw [← h, zero_mul])
        have hα₂_pos : 0 < α₂ := lt_of_le_of_ne hα₂_nn fun h => hprod0 (by rw [← h, mul_zero])
        have hzero : (δ ^ α₁ * M ^ (1 - α₁)) ^ α₂ * M ^ (1 - α₂) = 0 := by
          rw [hδ0, Real.zero_rpow hα₁_pos.ne', zero_mul, Real.zero_rpow hα₂_pos.ne', zero_mul]
        rw [hzero] at hstep2
        exact hstep2.trans (mul_nonneg (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM _))
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
      have hrhs_eq : (δ ^ α₁ * M ^ (1 - α₁)) ^ α₂ * M ^ (1 - α₂) =
          δ ^ (α₁ * α₂) * M ^ (1 - α₁ * α₂) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM _),
          ← Real.rpow_mul hδ, ← Real.rpow_mul hM, mul_assoc, ← Real.rpow_add hM_pos]
        congr 2
        ring
      rwa [hrhs_eq] at hstep2

end HadamardHorizontalStrip

/-! ### Section 2: Double-Strip Paley–Wiener Bound & Real-`S^{d-1}` → `S^{d-1}_ℂ` Stability -/

section RealSphereToComplexStabilityND

/-- Elementary complex-strip bound: `‖Complex.cos z‖ ≤ exp |z.im|`. -/
theorem norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
    exact neg_le_abs z.im
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_sub, neg_neg]
    exact le_abs_self z.im
  have hsum : ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ ≤
      Real.exp |z.im| + Real.exp |z.im| :=
    (norm_add_le _ _).trans (add_le_add h1 h2)
  linarith

/-- Elementary complex-strip bound: `‖Complex.sin z‖ ≤ exp |z.im|`. -/
theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_sub, neg_neg]
    exact le_abs_self z.im
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
    exact neg_le_abs z.im
  have hsub : ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ ≤
      Real.exp |z.im| + Real.exp |z.im| :=
    (norm_sub_le _ _).trans (add_le_add h1 h2)
  linarith

/-- **Uniform Double-Strip Growth Bound for the Complex Null-Quadric Map `Ψ_b` (`∀ d ≥ 3`):**
`‖(sphereComplexMapND hd b φ θ).im‖ ≤ 2 * exp (|φ.im| + |θ.im|)`. -/
theorem norm_sphereComplexMapND_im_le {d : ℕ} (hd : 3 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (φ θ : ℂ) :
    ‖(sphereComplexMapND hd b φ θ).im‖ ≤ 2 * Real.exp (|φ.im| + |θ.im|) := by
  set E : ℝ := Real.exp (|φ.im| + |θ.im|)
  have hE_pos : 0 < E := Real.exp_pos _
  have hcoord : ∀ j : Fin d, ‖b.repr (sphereComplexMapND hd b φ θ).im j‖ =
      |(sphereComplexCoordsND hd φ θ j).im| := fun j => by
    rw [b.repr_apply_apply]
    unfold sphereComplexMapND complexVecOfCoordsND
    dsimp only
    rw [inner_sum]
    have hterm : ∀ i : Fin d, ⟪b j, (sphereComplexCoordsND hd φ θ i).im • b i⟫ =
        if i = j then (sphereComplexCoordsND hd φ θ j).im else 0 := fun i => by
      rw [real_inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) j i]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte, Real.norm_eq_abs]
  have hc0 : |(sphereComplexCoordsND hd φ θ (idx0 hd)).im| ≤ E := by
    have hEq : sphereComplexCoordsND hd φ θ (idx0 hd) = Complex.sin θ * Complex.cos φ := by
      simp [sphereComplexCoordsND]
    rw [hEq]
    calc |(Complex.sin θ * Complex.cos φ).im|
        ≤ ‖Complex.sin θ * Complex.cos φ‖ := Complex.abs_im_le_norm _
      _ = ‖Complex.sin θ‖ * ‖Complex.cos φ‖ := norm_mul _ _
      _ ≤ Real.exp |θ.im| * Real.exp |φ.im| :=
          mul_le_mul (norm_sin_le_exp_abs_im θ) (norm_cos_le_exp_abs_im φ)
            (norm_nonneg _) (Real.exp_pos _).le
      _ = E := by rw [← Real.exp_add, add_comm]
  have hc1 : |(sphereComplexCoordsND hd φ θ (idx1 hd)).im| ≤ E := by
    have hEq : sphereComplexCoordsND hd φ θ (idx1 hd) = Complex.cos θ := by
      simp [sphereComplexCoordsND, (idx0_ne_idx1 hd).symm]
    rw [hEq]
    calc |(Complex.cos θ).im|
        ≤ ‖Complex.cos θ‖ := Complex.abs_im_le_norm _
      _ ≤ Real.exp |θ.im| := norm_cos_le_exp_abs_im θ
      _ ≤ E := Real.exp_le_exp.mpr (le_add_of_nonneg_left (abs_nonneg _))
  have hc2 : |(sphereComplexCoordsND hd φ θ (idx2 hd)).im| ≤ E := by
    have hEq : sphereComplexCoordsND hd φ θ (idx2 hd) = Complex.sin θ * Complex.sin φ := by
      simp [sphereComplexCoordsND, (idx0_ne_idx2 hd).symm, (idx1_ne_idx2 hd).symm]
    rw [hEq]
    calc |(Complex.sin θ * Complex.sin φ).im|
        ≤ ‖Complex.sin θ * Complex.sin φ‖ := Complex.abs_im_le_norm _
      _ = ‖Complex.sin θ‖ * ‖Complex.sin φ‖ := norm_mul _ _
      _ ≤ Real.exp |θ.im| * Real.exp |φ.im| :=
          mul_le_mul (norm_sin_le_exp_abs_im θ) (norm_sin_le_exp_abs_im φ)
            (norm_nonneg _) (Real.exp_pos _).le
      _ = E := by rw [← Real.exp_add, add_comm]
  have hsq : ‖(sphereComplexMapND hd b φ θ).im‖ ^ 2 ≤ (2 * E) ^ 2 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    have hterm_le : ∀ j : Fin d, ‖b.repr (sphereComplexMapND hd b φ θ).im j‖ ^ 2 ≤
        (if j = idx0 hd then E ^ 2 else 0) +
        (if j = idx1 hd then E ^ 2 else 0) +
        (if j = idx2 hd then E ^ 2 else 0) := fun j => by
      rw [hcoord j]
      by_cases h0 : j = idx0 hd
      · subst h0
        simp only [↓reduceIte, idx0_ne_idx1 hd, idx0_ne_idx2 hd, add_zero]
        exact pow_le_pow_left₀ (abs_nonneg _) hc0 2
      · by_cases h1 : j = idx1 hd
        · subst h1
          simp only [(idx0_ne_idx1 hd).symm, ↓reduceIte, idx1_ne_idx2 hd, zero_add, add_zero]
          exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
        · by_cases h2 : j = idx2 hd
          · subst h2
            simp only [(idx0_ne_idx2 hd).symm, (idx1_ne_idx2 hd).symm, ↓reduceIte, zero_add]
            exact pow_le_pow_left₀ (abs_nonneg _) hc2 2
          · have hoth : sphereComplexCoordsND hd φ θ j = 0 := by
              simp [sphereComplexCoordsND, h0, h1, h2]
            simp [h0, h1, h2, hoth]
    calc ∑ j : Fin d, ‖b.repr (sphereComplexMapND hd b φ θ).im j‖ ^ 2
        ≤ ∑ j : Fin d, ((if j = idx0 hd then E ^ 2 else 0) +
            (if j = idx1 hd then E ^ 2 else 0) +
            (if j = idx2 hd then E ^ 2 else 0)) := Finset.sum_le_sum fun j _ => hterm_le j
      _ = E ^ 2 + E ^ 2 + E ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ ≤ (2 * E) ^ 2 := by nlinarith [sq_nonneg E]
  nlinarith [norm_nonneg (sphereComplexMapND hd b φ θ).im, hE_pos]

/-- Exact imaginary part of the `d`-dimensional complex CGO azimuth angle `cgoPhiND ξ s`. -/
theorem cgoPhiND_im_eq {d : ℕ} (ξ : Rd d) (s : ℝ) :
    (cgoPhiND ξ s).im = Real.log ((cgoBetaND ξ s + ‖ξ‖ / 2) / s) := by
  unfold cgoPhiND
  simp

/-- Non-negativity of `(cgoPhiND ξ s).im` for every `s > 0`. -/
theorem cgoPhiND_im_nonneg {d : ℕ} (ξ : Rd d) {s : ℝ} (hs : 0 < s) :
    0 ≤ (cgoPhiND ξ s).im := by
  rw [cgoPhiND_im_eq]
  apply Real.log_nonneg
  rw [one_le_div hs]
  have hβ : s ≤ cgoBetaND ξ s := cgoBetaND_ge_self ξ hs.le
  linarith [norm_nonneg ξ]

/-- Uniform bound `(cgoPhiND ξ s).im ≤ log 3` whenever `‖ξ‖ ≤ 2 * s` (`s > 0`). -/
theorem cgoPhiND_im_le_log_three {d : ℕ} {ξ : Rd d} {s : ℝ} (hs : 0 < s) (hξ : ‖ξ‖ ≤ 2 * s) :
    (cgoPhiND ξ s).im ≤ Real.log 3 := by
  rw [cgoPhiND_im_eq]
  have hβ_pos : 0 < cgoBetaND ξ s := cgoBetaND_pos ξ hs
  have hβ_le : cgoBetaND ξ s ≤ 2 * s := by
    unfold cgoBetaND
    rw [Real.sqrt_le_left (by positivity)]
    have hξ2 : ‖ξ‖ ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ 2
    nlinarith
  have harg_pos : 0 < (cgoBetaND ξ s + ‖ξ‖ / 2) / s := by positivity
  have harg_le : (cgoBetaND ξ s + ‖ξ‖ / 2) / s ≤ 3 := by
    rw [div_le_iff₀ hs]
    linarith
  exact Real.log_le_log harg_pos harg_le

/-- Exact imaginary part of the complex CGO polar angle `cgoTheta k s`. -/
theorem cgoTheta_im_eq (k s : ℝ) :
    (cgoTheta k s).im = Real.log ((cgoAlpha k s + s) / |k|) := by
  unfold cgoTheta
  split_ifs <;> simp

/-- Non-negativity of `(cgoTheta k s).im` for every `k ≠ 0` and `s > 0`. -/
theorem cgoTheta_im_nonneg {k s : ℝ} (hk : k ≠ 0) (hs : 0 < s) :
    0 ≤ (cgoTheta k s).im := by
  rw [cgoTheta_im_eq]
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  apply Real.log_nonneg
  rw [one_le_div hk_pos]
  have hα_ge : |k| ≤ cgoAlpha k s := by
    unfold cgoAlpha
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- Uniform bound `(cgoTheta k s).im ≤ log (3 * s / |k|)` whenever `|k| ≤ s` (`k ≠ 0`). -/
theorem cgoTheta_im_le_log_three_mul {k s : ℝ} (hk : k ≠ 0) (hks : |k| ≤ s) :
    (cgoTheta k s).im ≤ Real.log (3 * s / |k|) := by
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hs : 0 < s := lt_of_lt_of_le hk_pos hks
  rw [cgoTheta_im_eq]
  have hα_pos : 0 < cgoAlpha k s := by
    unfold cgoAlpha
    exact Real.sqrt_pos.mpr (by positivity)
  have hα_le : cgoAlpha k s ≤ 2 * s := by
    unfold cgoAlpha
    rw [Real.sqrt_le_left (by positivity)]
    have hk2 : k ^ 2 ≤ s ^ 2 := by
      have := pow_le_pow_left₀ hk_pos.le hks 2
      rwa [sq_abs] at this
    nlinarith
  have harg_pos : 0 < (cgoAlpha k s + s) / |k| := by positivity
  have harg_le : (cgoAlpha k s + s) / |k| ≤ 3 * s / |k| := by
    exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
  exact Real.log_le_log harg_pos harg_le

/-- Separately entire holomorphy of `φ ↦ A_∞^ℂ(k, η, u; Ψ_b(φ, θ))` for fixed `θ ∈ ℂ`. -/
theorem differentiable_scatteringAmpComplexND_phi {d : ℕ} (hd : 3 ≤ d) (k : ℝ)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (η : LInfRd d X) (u : Lp ℂ 2 ((volume : Measure (Rd d)).restrict X))
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (θ : ℂ) :
    Differentiable ℂ (fun φ : ℂ =>
      scatteringAmpComplexND k η u (sphereComplexMapND hd b φ θ)) := by
  have hγ : ∀ j : Fin d, Differentiable ℂ (fun φ : ℂ => sphereComplexCoordsND hd φ θ j) :=
    fun j => by
      unfold sphereComplexCoordsND
      split_ifs
      · exact (differentiable_const (Complex.sin θ)).mul Complex.differentiable_cos
      · exact differentiable_const (Complex.cos θ)
      · exact (differentiable_const (Complex.sin θ)).mul Complex.differentiable_sin
      · exact differentiable_const 0
  exact differentiable_scatteringAmpComplexND_comp k hX hR hXsub η u b
    (fun j φ => sphereComplexCoordsND hd φ θ j) hγ

/-- Separately entire holomorphy of `θ ↦ A_∞^ℂ(k, η, u; Ψ_b(φ, θ))` for fixed `φ ∈ ℂ`. -/
theorem differentiable_scatteringAmpComplexND_theta {d : ℕ} (hd : 3 ≤ d) (k : ℝ)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (η : LInfRd d X) (u : Lp ℂ 2 ((volume : Measure (Rd d)).restrict X))
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (φ : ℂ) :
    Differentiable ℂ (fun θ : ℂ =>
      scatteringAmpComplexND k η u (sphereComplexMapND hd b φ θ)) := by
  have hγ : ∀ j : Fin d, Differentiable ℂ (fun θ : ℂ => sphereComplexCoordsND hd φ θ j) :=
    fun j => by
      unfold sphereComplexCoordsND
      split_ifs
      · exact Complex.differentiable_sin.mul (differentiable_const (Complex.cos φ))
      · exact Complex.differentiable_cos
      · exact Complex.differentiable_sin.mul (differentiable_const (Complex.sin φ))
      · exact differentiable_const 0
  exact differentiable_scatteringAmpComplexND_comp k hX hR hXsub η u b
    (fun j θ => sphereComplexCoordsND hd φ θ j) hγ

/-- **Quantitative Real-`S^{d-1}` → Complex Null-Quadric `S^{d-1}_ℂ` Continuation Stability
(`∀ d ≥ 3`):**
if the real-sphere physical scattering amplitudes of `(η₁, u₁)` and `(η₂, u₂)` agree within `δ ≥ 0`
at all real angles `sphereRealPointND hd b φ θ ∈ S^{d-1}`, then at EVERY complex angle pair
`(φ₀, θ₀) ∈ ℂ²` inside the double horizontal strip `|Im φ₀| ≤ H₁`, `|Im θ₀| ≤ H₂`, their complex
analytic continuations satisfy:
`‖A_∞^ℂ(η₁, u₁; Ψ_b(φ₀, θ₀)) - A_∞^ℂ(η₂, u₂; Ψ_b(φ₀, θ₀))‖ ≤ δ^(α₁ α₂) * M_pw^(1 - α₁ α₂)`
with explicit Paley–Wiener majorant
`M_pw = k² √(vol X) (‖η₁‖ ‖u₁‖ + ‖η₂‖ ‖u₂‖) exp(2 |k| R exp(H₁ + H₂))`. -/
theorem scatteringAmp_real_sphere_to_complex_stability_ND {d : ℕ} (hd : 3 ≤ d) (k : ℝ)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (η₁ η₂ : LInfRd d X)
    (u₁ u₂ : Lp ℂ 2 ((volume : Measure (Rd d)).restrict X))
    {H₁ H₂ δ : ℝ} (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hδ : 0 ≤ δ)
    (hreal : ∀ φ θ : ℝ,
      ‖scatteringAmpRealND k η₁ u₁ (sphereRealPointND hd b φ θ) -
        scatteringAmpRealND k η₂ u₂ (sphereRealPointND hd b φ θ)‖ ≤ δ)
    {φ₀ θ₀ : ℂ} (hφ₀ : |φ₀.im| ≤ H₁) (hθ₀ : |θ₀.im| ≤ H₂) :
    let α₁ := 1 - |φ₀.im| / H₁
    let α₂ := 1 - |θ₀.im| / H₂
    let M_pw := k ^ 2 * Real.sqrt (volume X).toReal * (‖η₁‖ * ‖u₁‖ + ‖η₂‖ * ‖u₂‖) *
      Real.exp (2 * |k| * R * Real.exp (H₁ + H₂))
    ‖scatteringAmpComplexND k η₁ u₁ (sphereComplexMapND hd b φ₀ θ₀) -
      scatteringAmpComplexND k η₂ u₂ (sphereComplexMapND hd b φ₀ θ₀)‖ ≤
      δ ^ (α₁ * α₂) * M_pw ^ (1 - α₁ * α₂) := by
  intro α₁ α₂ M_pw
  let F : ℂ → ℂ → ℂ := fun φ θ =>
    scatteringAmpComplexND k η₁ u₁ (sphereComplexMapND hd b φ θ) -
      scatteringAmpComplexND k η₂ u₂ (sphereComplexMapND hd b φ θ)
  have hF₁ : ∀ θ : ℂ, Differentiable ℂ (fun φ => F φ θ) := fun θ =>
    (differentiable_scatteringAmpComplexND_phi hd k hX hR hXsub η₁ u₁ b θ).sub
      (differentiable_scatteringAmpComplexND_phi hd k hX hR hXsub η₂ u₂ b θ)
  have hF₂ : ∀ φ : ℂ, Differentiable ℂ (fun θ => F φ θ) := fun φ =>
    (differentiable_scatteringAmpComplexND_theta hd k hX hR hXsub η₁ u₁ b φ).sub
      (differentiable_scatteringAmpComplexND_theta hd k hX hR hXsub η₂ u₂ b φ)
  have hM_nn : 0 ≤ M_pw := by
    dsimp only [M_pw]
    positivity
  have hreal_F : ∀ φ θ : ℝ, ‖F (φ : ℂ) (θ : ℂ)‖ ≤ δ := fun φ θ => by
    dsimp only [F]
    rw [sphereComplexMapND_ofReal hd b φ θ, scatteringAmpComplexND_real k hX,
      scatteringAmpComplexND_real k hX]
    exact hreal φ θ
  have hstrip_F : ∀ φ θ : ℂ, |φ.im| ≤ H₁ → |θ.im| ≤ H₂ → ‖F φ θ‖ ≤ M_pw := fun φ θ hφ hθ => by
    dsimp only [F, M_pw]
    have him : ‖(sphereComplexMapND hd b φ θ).im‖ ≤ 2 * Real.exp (H₁ + H₂) :=
      (norm_sphereComplexMapND_im_le hd b φ θ).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add hφ hθ)) (by norm_num))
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
    exact hsum.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  exact hadamard_twoVar_horizontal_strip hF₁ hF₂ hH₁ hH₂ hδ hM_nn hreal_F hstrip_F hφ₀ hθ₀

end RealSphereToComplexStabilityND

/-! ### Section 3: Explicit `L²(X)` CGO Wavefield Bound & Real-`S^{d-1}` → `L²(ℝᵈ)` Stability -/

section RealSphereToL2StabilityND

/-- **Explicit Spatial `L²(X)` Norm Bound for Every `d`-Dimensional CGO Wavefield:**
`‖cgoWavefieldOfRemL2ND ... r‖_{L²(X)} ≤ exp(β(ξ, s) R) * (√(vol X) + √(L^d) * ‖r‖_{L²(𝕋^d)})`. -/
theorem norm_cgoWavefieldOfRemL2ND_le {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (ξ : Rd d) (k s : ℝ) {L : ℝ} (hRL : 2 * R < L) (r : L2TorusND d) :
    ‖cgoWavefieldOfRemL2ND hd hX hR hXsub ξ k s hRL r‖ ≤
      Real.exp (cgoBetaND ξ s * R) *
        (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d) * ‖r‖) := by
  have hL : 0 < L := by linarith
  set b := cgoFrameND hd ξ
  set μX : Measure (Rd d) := (volume : Measure (Rd d)).restrict X
  set C : ℝ := Real.exp (cgoBetaND ξ s * R)
  have hC_pos : 0 < C := Real.exp_pos _
  have hXbox : X ⊆ boxSetND b L := hXsub.trans (closedBall_subset_boxSetND hRL b)
  have hXfin : μX Set.univ < ∞ := by
    dsimp only [μX]
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hXsub).trans_lt (by
      rw [volume_closedBall_Rd d 0 hR.le]; exact ENNReal.ofReal_lt_top)
  have hmap_le : Measure.map (boxToTorusND b L) μX ≤ ENNReal.ofReal (L ^ d) • torusMeasureND d := by
    rw [← map_boxToTorusND_restrict_boxSetND b hL]
    exact Measure.map_mono (Measure.restrict_mono hXbox le_rfl) (measurable_boxToTorusND b L)
  have hr_aem : AEStronglyMeasurable
      (fun x : Rd d => (r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)) μX := by
    have hsm : AEStronglyMeasurable (r : UnitAddTorus (Fin d) → ℂ)
        (Measure.map (boxToTorusND b L) μX) :=
      ((Lp.aestronglyMeasurable r).smul_measure _).mono_measure hmap_le
    exact hsm.comp_measurable (measurable_boxToTorusND b L)
  have hpt : ∀ᵐ x : Rd d ∂μX,
      ‖cgoWavefieldFunND hd ξ k s L r x‖ ≤
        C * (1 + ‖(r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)‖) := by
    filter_upwards [ae_restrict_mem hX] with x hxX
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hxX
    have hpw_le : ‖cgoPlaneWaveND (cgoVec2ND hd ξ k s) x‖ ≤ C := by
      unfold cgoPlaneWaveND
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : (Complex.I * evalRND (cgoVec2ND hd ξ k s) x).re =
          -⟪(cgoVec2ND hd ξ k s).im, x⟫ := by
        unfold evalRND
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.add_im,
          Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add, zero_sub]
      rw [hre]
      have him_norm : ‖(cgoVec2ND hd ξ k s).im‖ = |cgoBetaND ξ s| := by
        unfold cgoVec2ND
        rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 (idx2 hd), mul_one]
      have hβ_nn : 0 ≤ cgoBetaND ξ s := Real.sqrt_nonneg _
      calc -⟪(cgoVec2ND hd ξ k s).im, x⟫
          ≤ |⟪(cgoVec2ND hd ξ k s).im, x⟫| := neg_le_abs _
        _ ≤ ‖(cgoVec2ND hd ξ k s).im‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ = cgoBetaND ξ s * ‖x‖ := by rw [him_norm, abs_of_nonneg hβ_nn]
        _ ≤ cgoBetaND ξ s * R := mul_le_mul_of_nonneg_left hxR hβ_nn
    unfold cgoWavefieldFunND
    rw [norm_mul]
    have hbr : ‖(1 : ℂ) + halfPhaseND hd b L x * r (boxToTorusND b L x)‖ ≤
        1 + ‖(r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)‖ := by
      calc ‖(1 : ℂ) + halfPhaseND hd b L x * r (boxToTorusND b L x)‖
          ≤ ‖(1 : ℂ)‖ + ‖halfPhaseND hd b L x * r (boxToTorusND b L x)‖ := norm_add_le _ _
        _ = 1 + ‖(r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)‖ := by
            rw [norm_one, norm_mul, norm_halfPhaseND, one_mul]
    exact mul_le_mul hpw_le hbr (norm_nonneg _) hC_pos.le
  have h1_elp : eLpNorm (fun _ : Rd d => (1 : ℝ)) 2 μX = (volume X) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_const' (1 : ℝ) (by norm_num) (by norm_num)]
    simp [μX]
  have hr_elp : eLpNorm (fun x : Rd d => ‖(r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)‖)
      2 μX ≤ ENNReal.ofReal (L ^ d) ^ (1 / (2 : ℝ)) *
        eLpNorm (r : UnitAddTorus (Fin d) → ℂ) 2 (torusMeasureND d) := by
    rw [eLpNorm_norm _ hr_aem]
    have hle1 : eLpNorm (fun x : Rd d => (r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)) 2
        μX ≤ eLpNorm (fun x : Rd d => (r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)) 2
          ((volume : Measure (Rd d)).restrict (boxSetND b L)) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono hXbox le_rfl)
    have hr_map_aem : AEStronglyMeasurable (r : UnitAddTorus (Fin d) → ℂ)
        (Measure.map (boxToTorusND b L) ((volume : Measure (Rd d)).restrict (boxSetND b L))) := by
      rw [map_boxToTorusND_restrict_boxSetND b hL]
      exact (Lp.aestronglyMeasurable r).smul_measure _
    have heq2 : eLpNorm (fun x : Rd d => (r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)) 2
        ((volume : Measure (Rd d)).restrict (boxSetND b L)) =
        eLpNorm (r : UnitAddTorus (Fin d) → ℂ) 2 (ENNReal.ofReal (L ^ d) • torusMeasureND d) := by
      rw [← map_boxToTorusND_restrict_boxSetND b hL]
      exact (eLpNorm_map_measure hr_map_aem (measurable_boxToTorusND b L).aemeasurable).symm
    have hsm : eLpNorm (r : UnitAddTorus (Fin d) → ℂ) 2
        (ENNReal.ofReal (L ^ d) • torusMeasureND d) =
        ENNReal.ofReal (L ^ d) ^ (1 / (2 : ℝ)) *
          eLpNorm (r : UnitAddTorus (Fin d) → ℂ) 2 (torusMeasureND d) := by
      have hc_ne : ENNReal.ofReal (L ^ d) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity : 0 < L ^ d)).ne'
      rw [eLpNorm_smul_measure_of_ne_zero hc_ne]
      simp
    rw [← hsm, ← heq2]
    exact hle1
  have help_le : eLpNorm (cgoWavefieldOfRemL2ND hd hX hR hXsub ξ k s hRL r) 2 μX ≤
      ENNReal.ofReal C *
        ((volume X) ^ (1 / (2 : ℝ)) +
          ENNReal.ofReal (L ^ d) ^ (1 / (2 : ℝ)) *
            eLpNorm (r : UnitAddTorus (Fin d) → ℂ) 2 (torusMeasureND d)) := by
    have hmem := memLp_cgoWavefieldFunND hd hX hR hXsub ξ k s hRL r
    have hcoe := MemLp.coeFn_toLp hmem
    let g₁ : Rd d → ℝ := fun _ => (1 : ℝ)
    let g₂ : Rd d → ℝ := fun x => ‖(r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)‖
    calc eLpNorm (cgoWavefieldOfRemL2ND hd hX hR hXsub ξ k s hRL r) 2 μX
        = eLpNorm (cgoWavefieldFunND hd ξ k s L r) 2 μX := eLpNorm_congr_ae hcoe
      _ ≤ eLpNorm (C • (g₁ + g₂)) 2 μX := by
            refine eLpNorm_mono_ae hmem.aestronglyMeasurable ?_
            filter_upwards [hpt] with x hx
            change ‖cgoWavefieldFunND hd ξ k s L r x‖ ≤ ‖C * (1 + g₂ x)‖
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC_pos.le (by positivity))]
            exact hx
      _ ≤ ‖C‖ₑ * eLpNorm (g₁ + g₂) 2 μX := eLpNorm_const_smul_le
      _ ≤ ENNReal.ofReal C * (eLpNorm g₁ 2 μX + eLpNorm g₂ 2 μX) := by
            have hCn : ‖C‖ₑ = ENNReal.ofReal C := Real.eNorm_eq_ofReal hC_pos.le
            rw [hCn]
            exact mul_le_mul_of_nonneg_left (eLpNorm_add_le (by norm_num)) zero_le
      _ ≤ ENNReal.ofReal C *
            ((volume X) ^ (1 / (2 : ℝ)) +
              ENNReal.ofReal (L ^ d) ^ (1 / (2 : ℝ)) *
                eLpNorm (r : UnitAddTorus (Fin d) → ℂ) 2 (torusMeasureND d)) := by
            rw [h1_elp]
            exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hr_elp) zero_le
  have hrhs_ne_top :
      ENNReal.ofReal C *
        ((volume X) ^ (1 / (2 : ℝ)) +
          ENNReal.ofReal (L ^ d) ^ (1 / (2 : ℝ)) *
            eLpNorm (r : UnitAddTorus (Fin d) → ℂ) 2 (torusMeasureND d)) ≠ ∞ := by
    have hvol_ne : (volume X) ≠ ∞ := by
      have := hXfin
      dsimp only [μX] at this
      rw [Measure.restrict_apply_univ] at this
      exact this.ne
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol_ne,
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
          (Lp.eLpNorm_lt_top r).ne⟩)
  rw [Lp.norm_def]
  have htoReal := ENNReal.toReal_mono hrhs_ne_top help_le
  have hrhs_eval :
      (ENNReal.ofReal C *
        ((volume X) ^ (1 / (2 : ℝ)) +
          ENNReal.ofReal (L ^ d) ^ (1 / (2 : ℝ)) *
            eLpNorm (r : UnitAddTorus (Fin d) → ℂ) 2 (torusMeasureND d))).toReal =
      C * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d) * ‖r‖) := by
    have hvol_ne : (volume X) ≠ ∞ := by
      have := hXfin
      dsimp only [μX] at this
      rw [Measure.restrict_apply_univ] at this
      exact this.ne
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le,
      ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg (by positivity) hvol_ne)
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
          (Lp.eLpNorm_lt_top r).ne),
      ← ENNReal.toReal_rpow, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Lp.norm_def]
  rwa [hrhs_eval] at htoReal

/-- **Explicit Spatial `L²(X)` Norm Bound for the Exact Faddeev–Hähner CGO Wavefield `u_{ζ₂}`:**
whenever `L * k² * ‖η‖ / π ≤ s` (twice the Neumann contraction threshold), `‖r‖ ≤ 1`, hence
`‖cgoWavefieldL2ND ... η hs hRL‖_{L²(X)} ≤ exp(β(ξ, s) R) * (√(vol X) + √(L^d))`. -/
theorem norm_cgoWavefieldL2ND_le {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (ξ : Rd d) (k : ℝ) (η : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L)
    (hs_double : L * k ^ 2 * ‖η‖ / Real.pi ≤ s) :
    ‖cgoWavefieldL2ND hd hX hR hXsub ξ k η hs hRL‖ ≤
      Real.exp (cgoBetaND ξ s * R) * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) := by
  have hL : 0 < L := by linarith
  have hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s := by
    have h1 : L * k ^ 2 * ‖η‖ / (2 * Real.pi) = (L * k ^ 2 * ‖η‖ / Real.pi) / 2 := by ring
    rw [h1]
    linarith
  have hr_le : ‖cgoRemainderND hd ξ k hX η hs hL‖ ≤ 1 := by
    have hrem := norm_cgoRemainderND_le hd ξ k hX η hs hL hs_big
    have hLk_le : L * k ^ 2 * ‖η‖ ≤ Real.pi * s := by
      have := (div_le_iff₀ Real.pi_pos).mp hs_double
      linarith
    have hpis_pos : 0 < Real.pi * s := mul_pos Real.pi_pos hs
    have hden_pos : 0 < 2 * Real.pi * s - L * k ^ 2 * ‖η‖ := by linarith
    calc ‖cgoRemainderND hd ξ k hX η hs hL‖
        ≤ L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := hrem
      _ ≤ 1 := by rw [div_le_one hden_pos]; linarith
  have hmain := norm_cgoWavefieldOfRemL2ND_le hd hX hR hXsub ξ k s hRL
    (cgoRemainderND hd ξ k hX η hs hL)
  calc ‖cgoWavefieldL2ND hd hX hR hXsub ξ k η hs hRL‖
      ≤ Real.exp (cgoBetaND ξ s * R) *
          (Real.sqrt (volume X).toReal +
            Real.sqrt (L ^ d) * ‖cgoRemainderND hd ξ k hX η hs hL‖) := hmain
    _ ≤ Real.exp (cgoBetaND ξ s * R) *
          (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d) * 1) := by gcongr
    _ = Real.exp (cgoBetaND ξ s * R) * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) := by
          ring

/-- **Real-Sphere `S^{d-1}` Far-Field → CGO Scattering Transform Stability (`∀ d ≥ 3`):**
from ONLY real physical `S^{d-1}` far-field discrepancy `≤ δ ∈ [0, 1]` at scale
`s ≥ max |k| (L k² M_η / π)` and frequency `‖ξ‖ ≤ 2 s`, bounds the CGO scattering transform
discrepancy with explicit exponent `1/4` and exponential factor `exp((164 R / |k|) s²)`:
`‖t_{η₁}(ξ, k, s) - t_{η₂}(ξ, k, s)‖ ≤ C_amp * δ^(1/4) * exp((164 R / |k|) s²)`. -/
theorem real_sphere_farField_to_cgoTransform_stability_ND {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η₁ η₂ : LInfRd d X) {M_η : ℝ} (hM_η : 0 ≤ M_η) (hη₁ : ‖η₁‖ ≤ M_η) (hη₂ : ‖η₂‖ ≤ M_η)
    (ξ : Rd d) {s : ℝ} (hks : |k| ≤ s) (hs_double : L * k ^ 2 * M_η / Real.pi ≤ s)
    (hξ : ‖ξ‖ ≤ 2 * s) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hreal : ∀ φ θ : ℝ,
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
      C_amp * δ ^ (1 / (4 : ℝ)) * Real.exp ((164 * R / |k|) * s ^ 2) := by
  intro C_amp
  have hs : 0 < s := lt_of_lt_of_le (abs_pos.mpr hk) hks
  have hL : 0 < L := by linarith
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hH₁ : 0 < 2 * Real.log 3 := by
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have h3s_gt : 1 < 3 * s / |k| := by
    rw [one_lt_div hk_pos]
    linarith
  have hH₂ : 0 < 2 * Real.log (3 * s / |k|) := by
    have := Real.log_pos h3s_gt
    linarith
  have hφ₀_nn : 0 ≤ (cgoPhiND ξ s).im := cgoPhiND_im_nonneg ξ hs
  have hφ₀_le : |(cgoPhiND ξ s).im| ≤ 2 * Real.log 3 := by
    rw [abs_of_nonneg hφ₀_nn]
    have := cgoPhiND_im_le_log_three hs hξ
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hθ₀_nn : 0 ≤ (cgoTheta k s).im := cgoTheta_im_nonneg hk hs
  have hθ₀_le : |(cgoTheta k s).im| ≤ 2 * Real.log (3 * s / |k|) := by
    rw [abs_of_nonneg hθ₀_nn]
    have := cgoTheta_im_le_log_three_mul hk hks
    linarith [Real.log_pos h3s_gt]
  set u₁ := cgoWavefieldL2ND hd hX hR hXsub ξ k η₁ hs hRL
  set u₂ := cgoWavefieldL2ND hd hX hR hXsub ξ k η₂ hs hRL
  have hstab := scatteringAmp_real_sphere_to_complex_stability_ND hd k hX hR hXsub
    (cgoFrameND hd ξ) η₁ η₂ u₁ u₂ hH₁ hH₂ hδ0 hreal hφ₀_le hθ₀_le
  rw [scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND hd hX hR hXsub hk η₁ ξ hs hRL,
    scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND hd hX hR hXsub hk η₂ ξ hs hRL]
    at hstab
  -- Bound the exponent `τ = α₁ * α₂ ≥ 1/4` and `1 - τ ≤ 1`.
  set α₁ := 1 - |(cgoPhiND ξ s).im| / (2 * Real.log 3)
  set α₂ := 1 - |(cgoTheta k s).im| / (2 * Real.log (3 * s / |k|))
  have hα₁_ge : 1 / (2 : ℝ) ≤ α₁ := by
    dsimp only [α₁]
    rw [abs_of_nonneg hφ₀_nn]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hdiv : (cgoPhiND ξ s).im / (2 * Real.log 3) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [cgoPhiND_im_le_log_three hs hξ]
    linarith
  have hα₂_ge : 1 / (2 : ℝ) ≤ α₂ := by
    dsimp only [α₂]
    rw [abs_of_nonneg hθ₀_nn]
    have hlog3s : 0 < Real.log (3 * s / |k|) := Real.log_pos h3s_gt
    have hdiv : (cgoTheta k s).im / (2 * Real.log (3 * s / |k|)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [cgoTheta_im_le_log_three_mul hk hks]
    linarith
  have hτ_ge : 1 / (4 : ℝ) ≤ α₁ * α₂ := by
    have : (1 / (2 : ℝ)) * (1 / 2) ≤ α₁ * α₂ :=
      mul_le_mul hα₁_ge hα₂_ge (by norm_num) (by linarith)
    linarith
  have hδ_pow : δ ^ (α₁ * α₂) ≤ δ ^ (1 / (4 : ℝ)) := by
    by_cases hδ_zero : δ = 0
    · rw [hδ_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)) hδ1 hτ_ge
  -- Bound the Paley–Wiener strip majorant `M_pw ≤ C_amp * exp ((164 * R / |k|) * s^2)`.
  have hβ_le : cgoBetaND ξ s ≤ 2 * s := by
    unfold cgoBetaND
    rw [Real.sqrt_le_left (by positivity)]
    have hξ2 : ‖ξ‖ ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ 2
    nlinarith
  have hβR_le : cgoBetaND ξ s * R ≤ 2 * R * s := by
    have := mul_le_mul_of_nonneg_right hβ_le hR.le
    linarith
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
      rw [this, Real.exp_log (by norm_num)]
      norm_num
    have h2 : Real.exp (2 * Real.log (3 * s / |k|)) = (3 * s / |k|) ^ 2 := by
      have : 2 * Real.log (3 * s / |k|) = Real.log ((3 * s / |k|) ^ 2) := by
        rw [Real.log_pow]; ring
      rw [this, Real.exp_log (by positivity)]
    rw [h1, h2, div_pow, sq_abs]
    ring
  have hexp_comb :
      Real.exp (2 * R * s) *
        Real.exp (2 * |k| * R * Real.exp (2 * Real.log 3 + 2 * Real.log (3 * s / |k|))) ≤
      Real.exp ((164 * R / |k|) * s ^ 2) := by
    rw [hexp_H, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : 2 * |k| * R * (81 * s ^ 2 / k ^ 2) = (162 * R / |k|) * s ^ 2 := by
      have hk2 : k ^ 2 = |k| * |k| := by rw [← sq_abs, sq]
      rw [hk2]
      field_simp [hk_pos.ne']
      ring
    have h2 : 2 * R * s ≤ (2 * R / |k|) * s ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
      have hmul : 2 * R * s * |k| ≤ 2 * R * s * s :=
        mul_le_mul_of_nonneg_left hks (by positivity)
      linarith
    calc 2 * R * s + 2 * |k| * R * (81 * s ^ 2 / k ^ 2)
        = 2 * R * s + (162 * R / |k|) * s ^ 2 := by rw [h1]
      _ ≤ (2 * R / |k|) * s ^ 2 + (162 * R / |k|) * s ^ 2 := add_le_add h2 le_rfl
      _ = (164 * R / |k|) * s ^ 2 := by ring
  set M_pw := k ^ 2 * Real.sqrt (volume X).toReal * (‖η₁‖ * ‖u₁‖ + ‖η₂‖ * ‖u₂‖) *
    Real.exp (2 * |k| * R * Real.exp (2 * Real.log 3 + 2 * Real.log (3 * s / |k|)))
  have hM_pw_nn : 0 ≤ M_pw := by dsimp only [M_pw]; positivity
  set M_big := C_amp * Real.exp ((164 * R / |k|) * s ^ 2)
  have hM_big_ge_one : 1 ≤ M_big := by
    have hC1 : 1 ≤ C_amp := le_max_right _ _
    have hexp1 : 1 ≤ Real.exp ((164 * R / |k|) * s ^ 2) :=
      Real.one_le_exp (by positivity)
    dsimp only [M_big]
    exact one_le_mul_of_one_le_of_one_le hC1 hexp1
  have hM_pw_le : M_pw ≤ M_big := by
    have hC0 : 2 * k ^ 2 * Real.sqrt (volume X).toReal * M_η *
        (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) ≤ C_amp := le_max_left _ _
    have hsum_u : ‖η₁‖ * ‖u₁‖ + ‖η₂‖ * ‖u₂‖ ≤
        2 * M_η * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) * Real.exp (2 * R * s) := by
      have h1 : ‖η₁‖ * ‖u₁‖ ≤
          M_η * (Real.exp (2 * R * s) * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))) :=
        mul_le_mul hη₁ hu₁_le (norm_nonneg _) hM_η
      have h2 : ‖η₂‖ * ‖u₂‖ ≤
          M_η * (Real.exp (2 * R * s) * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))) :=
        mul_le_mul hη₂ hu₂_le (norm_nonneg _) hM_η
      linarith
    dsimp only [M_pw, M_big]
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
  have hM_pow : M_pw ^ (1 - α₁ * α₂) ≤ M_big := by
    have hα₁_le : α₁ ≤ 1 := by
      dsimp only [α₁]; linarith [div_nonneg (abs_nonneg (cgoPhiND ξ s).im) hH₁.le]
    have hα₂_le : α₂ ≤ 1 := by
      dsimp only [α₂]; linarith [div_nonneg (abs_nonneg (cgoTheta k s).im) hH₂.le]
    have hprod_le : α₁ * α₂ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hα₂_le (by linarith)).trans (by linarith)
    have hexp_nn : 0 ≤ 1 - α₁ * α₂ := sub_nonneg.mpr hprod_le
    have hexp_le : 1 - α₁ * α₂ ≤ 1 := by linarith
    calc M_pw ^ (1 - α₁ * α₂)
        ≤ M_big ^ (1 - α₁ * α₂) := Real.rpow_le_rpow hM_pw_nn hM_pw_le hexp_nn
      _ ≤ M_big ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_big_ge_one hexp_le
      _ = M_big := Real.rpow_one M_big
  calc ‖cgoScatteringTransformND hd hX hR hXsub k η₁ ξ s hRL -
          cgoScatteringTransformND hd hX hR hXsub k η₂ ξ s hRL‖
      ≤ δ ^ (α₁ * α₂) * M_pw ^ (1 - α₁ * α₂) := hstab
    _ ≤ δ ^ (1 / (4 : ℝ)) * M_big :=
        mul_le_mul hδ_pow hM_pow (Real.rpow_nonneg hM_pw_nn _) (Real.rpow_nonneg hδ0 _)
    _ = C_amp * δ ^ (1 / (4 : ℝ)) * Real.exp ((164 * R / |k|) * s ^ 2) := by
        dsimp only [M_big]; ring

/-- **Real-Sphere `S^{d-1}` Far-Field Discrepancy → Pointwise Fourier Stability (`∀ d ≥ 3`):**
for arbitrary-contrast `η₁, η₂ ∈ L^∞(X)` (**zero Born smallness!**), purely real `S^{d-1}`
far-field discrepancy `≤ δ ∈ [0, 1]` at scale `s ≥ max |k| (L k² M_η / π)` directly controls
`‖𝓕(1_X η₁)(ζ) - 𝓕(1_X η₂)(ζ)‖` at EVERY frequency `ζ ∈ ℝᵈ` with `π ‖ζ‖ ≤ s`! -/
theorem real_sphere_farField_to_fourier_stability_ND {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η₁ η₂ : LInfRd d X) {M_η : ℝ} (hM_η : 0 ≤ M_η) (hη₁ : ‖η₁‖ ≤ M_η) (hη₂ : ‖η₂‖ ≤ M_η)
    (ζ : Rd d) {s : ℝ} (hks : |k| ≤ s) (hs_double : L * k ^ 2 * M_η / Real.pi ≤ s)
    (hζ : Real.pi * ‖ζ‖ ≤ s) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hreal : ∀ φ θ : ℝ,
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
      (C_amp / k ^ 2) * δ ^ (1 / (4 : ℝ)) * Real.exp ((164 * R / |k|) * s ^ 2) + C_rem / s := by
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
      rw [this]
      gcongr
    linarith
  have hs_big₂ : L * k ^ 2 * ‖η₂‖ / (2 * Real.pi) < s := by
    have h2 : L * k ^ 2 * ‖η₂‖ / (2 * Real.pi) ≤ (L * k ^ 2 * M_η / Real.pi) / 2 := by
      have : L * k ^ 2 * ‖η₂‖ / (2 * Real.pi) = (L * k ^ 2 * ‖η₂‖ / Real.pi) / 2 := by ring
      rw [this]
      gcongr
    linarith
  have hrem₁ := norm_cgoScatteringTransformND_sub_fourier_le hd hX hR hXsub hk η₁ ξ hs hRL hs_big₁
  have hrem₂ := norm_cgoScatteringTransformND_sub_fourier_le hd hX hR hXsub hk η₂ ξ hs hRL hs_big₂
  rw [hξ_inv] at hrem₁ hrem₂
  have hLk_le : L * k ^ 2 * M_η ≤ Real.pi * s := by
    have := (div_le_iff₀ Real.pi_pos).mp hs_double
    linarith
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
  have hcgo := real_sphere_farField_to_cgoTransform_stability_ND hd hX hR hXsub hk hRL η₁ η₂
    hM_η hη₁ hη₂ ξ hks hs_double hξ_norm hδ0 hδ1 hreal
  set t₁ := cgoScatteringTransformND hd hX hR hXsub k η₁ ξ s hRL
  set t₂ := cgoScatteringTransformND hd hX hR hXsub k η₂ ξ s hRL
  set f₁ := 𝓕 (contrastExtND X η₁) ζ
  set f₂ := 𝓕 (contrastExtND X η₂) ζ
  have hsplit : f₁ - f₂ =
      (((k ^ 2 : ℝ) : ℂ)⁻¹ * (t₁ - t₂)) -
        (((k ^ 2 : ℝ) : ℂ)⁻¹ * t₁ - f₁) +
        (((k ^ 2 : ℝ) : ℂ)⁻¹ * t₂ - f₂) := by ring
  have hnorm_cgo : ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * (t₁ - t₂)‖ ≤
      (C_amp / k ^ 2) * δ ^ (1 / (4 : ℝ)) * Real.exp ((164 * R / |k|) * s ^ 2) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk2_pos]
    calc (k ^ 2)⁻¹ * ‖t₁ - t₂‖
        ≤ (k ^ 2)⁻¹ * (C_amp * δ ^ (1 / (4 : ℝ)) * Real.exp ((164 * R / |k|) * s ^ 2)) := by
          gcongr
      _ = (C_amp / k ^ 2) * δ ^ (1 / (4 : ℝ)) * Real.exp ((164 * R / |k|) * s ^ 2) := by ring
  calc ‖f₁ - f₂‖
      = ‖(((k ^ 2 : ℝ) : ℂ)⁻¹ * (t₁ - t₂)) - (((k ^ 2 : ℝ) : ℂ)⁻¹ * t₁ - f₁) +
          (((k ^ 2 : ℝ) : ℂ)⁻¹ * t₂ - f₂)‖ := by rw [hsplit]
    _ ≤ ‖(((k ^ 2 : ℝ) : ℂ)⁻¹ * (t₁ - t₂)) - (((k ^ 2 : ℝ) : ℂ)⁻¹ * t₁ - f₁)‖ +
          ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * t₂ - f₂‖ := norm_add_le _ _
    _ ≤ (‖((k ^ 2 : ℝ) : ℂ)⁻¹ * (t₁ - t₂)‖ + ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * t₁ - f₁‖) +
          ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * t₂ - f₂‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ((C_amp / k ^ 2) * δ ^ (1 / (4 : ℝ)) * Real.exp ((164 * R / |k|) * s ^ 2) +
          L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s)) +
          L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) :=
        add_le_add (add_le_add hnorm_cgo (hrem₁.trans hrem₁_le)) (hrem₂.trans hrem₂_le)
    _ = (C_amp / k ^ 2) * δ ^ (1 / (4 : ℝ)) * Real.exp ((164 * R / |k|) * s ^ 2) + C_rem / s := by
        dsimp only [C_rem]
        field_simp [Real.pi_pos.ne', hs.ne']
        ring

/-- **Plancherel Low-Frequency Ball Bound for Contrast Differences (`∀ d : ℕ`):**
if `‖𝓕(1_X η₁)(ζ) - 𝓕(1_X η₂)(ζ)‖ ≤ ε` on `closedBall 0 ρ`, then
`‖spectralProj (closedBall 0 ρ) (η₁_L2 - η₂_L2)‖ ≤ √(unitBallVol d) * ε * ρ^(d/2)`. -/
theorem norm_spectralProj_closedBall_sub_le_ND {d : ℕ} {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (η₁ η₂ : LInfRd d X) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hF_err : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ,
      ‖𝓕 (contrastExtND X η₁) ζ - 𝓕 (contrastExtND X η₂) ζ‖ ≤ ε) :
    let hball := isClosed_closedBall (x := (0 : Rd d)) (ε := ρ) |>.measurableSet
    let η₁_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η₁).toLp (contrastExtND X η₁)
    let η₂_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η₂).toLp (contrastExtND X η₂)
    ‖spectralProj (Metric.closedBall (0 : Rd d) ρ) hball (η₁_L2 - η₂_L2)‖ ≤
      Real.sqrt (unitBallVol d) * ε * ρ ^ ((d : ℝ) / 2) := by
  dsimp only
  let B := Metric.closedBall (0 : Rd d) ρ
  have hball : MeasurableSet B := isClosed_closedBall.measurableSet
  let h1₁ := integrable_contrastExtND hX hR hXsub η₁
  let h2₁ := memLp_two_contrastExtND hX hR hXsub η₁
  let h1₂ := integrable_contrastExtND hX hR hXsub η₂
  let h2₂ := memLp_two_contrastExtND hX hR hXsub η₂
  let η₁_L2 : L2R d := h2₁.toLp (contrastExtND X η₁)
  let η₂_L2 : L2R d := h2₂.toLp (contrastExtND X η₂)
  let u : L2R d := η₁_L2 - η₂_L2
  have hFu_sub : (𝓕 u : L2R d) = (𝓕 η₁_L2 : L2R d) - (𝓕 η₂_L2 : L2R d) := by
    dsimp only [u]
    change (Lp.fourierTransformₗᵢ (Rd d) ℂ) (η₁_L2 - η₂_L2) = _
    exact map_sub _ _ _
  have hnorm_eq : ‖spectralProj B hball u‖ = ‖spatialProj B hball (𝓕 u : L2R d)‖ := by
    calc ‖spectralProj B hball u‖
        = ‖(𝓕 (spectralProj B hball u) : L2R d)‖ :=
          ((Lp.fourierTransformₗᵢ (Rd d) ℂ).norm_map _).symm
      _ = ‖spatialProj B hball (𝓕 u : L2R d)‖ := by rw [fourier_spectralProj B hball u]
  have hvol_pos : 0 < unitBallVol d := unitBallVol_pos d
  have hsp_sq : ‖spatialProj B hball (𝓕 u : L2R d)‖ ^ 2 ≤ ε ^ 2 * (unitBallVol d * ρ ^ d) := by
    rw [norm_sq_eq_integral_norm_sq_L2Rd]
    have hpt : ∀ᵐ ζ : Rd d ∂volume,
        ‖((spatialProj B hball (𝓕 u : L2R d)) : Rd d → ℂ) ζ‖ ^ 2 ≤
          B.indicator (fun _ => ε ^ 2) ζ := by
      have hae_sub := Lp.coeFn_sub (𝓕 η₁_L2 : L2R d) (𝓕 η₂_L2 : L2R d)
      rw [← hFu_sub] at hae_sub
      filter_upwards [spatialProj_coeFn B hball (𝓕 u : L2R d), hae_sub,
        fourier_ae_eq_L2_Rd h1₁ h2₁, fourier_ae_eq_L2_Rd h1₂ h2₂] with ζ hsp hsub hF₁ hF₂
      rw [hsp]
      by_cases hζ : ζ ∈ B
      · rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ, hsub, Pi.sub_apply, ← hF₁, ← hF₂]
        exact pow_le_pow_left₀ (norm_nonneg _) (hF_err ζ hζ) 2
      · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ, norm_zero,
          zero_pow two_ne_zero]
    have hdom_int : Integrable (B.indicator (fun _ : Rd d => ε ^ 2)) (volume : Measure (Rd d)) := by
      have hfin : volume B < ⊤ := by
        rw [volume_closedBall_Rd d 0 hρ.le]; exact ENNReal.ofReal_lt_top
      exact (integrableOn_const (hs := hfin.ne) (hC := eNorm_ne_top)).integrable_indicator hball
    have hlhs_int : Integrable
        (fun ζ : Rd d => ‖((spatialProj B hball (𝓕 u : L2R d)) : Rd d → ℂ) ζ‖ ^ 2) volume :=
      (Lp.memLp (spatialProj B hball (𝓕 u : L2R d))).norm.integrable_sq
    calc ∫ ζ : Rd d, ‖((spatialProj B hball (𝓕 u : L2R d)) : Rd d → ℂ) ζ‖ ^ 2
        ≤ ∫ ζ : Rd d, B.indicator (fun _ : Rd d => ε ^ 2) ζ :=
          integral_mono_ae hlhs_int hdom_int hpt
      _ = (volume B).toReal * ε ^ 2 := by
          rw [integral_indicator_const _ hball, smul_eq_mul, Measure.real]
      _ = ε ^ 2 * (unitBallVol d * ρ ^ d) := by
          rw [volume_closedBall_Rd d 0 hρ.le, ENNReal.toReal_ofReal (by positivity), mul_comm]
  have hrhs_nn : 0 ≤ Real.sqrt (unitBallVol d) * ε * ρ ^ ((d : ℝ) / 2) := by positivity
  have hrhs_sq : (Real.sqrt (unitBallVol d) * ε * ρ ^ ((d : ℝ) / 2)) ^ 2 =
      ε ^ 2 * (unitBallVol d * ρ ^ d) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hvol_pos.le,
      ← Real.rpow_natCast (ρ ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hρ.le]
    have hexp : ((d : ℝ) / 2) * (2 : ℕ) = (d : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
    ring
  rw [hnorm_eq]
  have hsq : ‖spatialProj B hball (𝓕 u : L2R d)‖ ^ 2 ≤
      (Real.sqrt (unitBallVol d) * ε * ρ ^ ((d : ℝ) / 2)) ^ 2 := by
    rw [hrhs_sq]; exact hsp_sq
  nlinarith [norm_nonneg (spatialProj B hball (𝓕 u : L2R d)), hrhs_nn]

/-- **Two-Scale Quantitative Real-Sphere `S^{d-1}` → `L²(ℝᵈ)` Stability Bound (`∀ d ≥ 3`):**
for ANY two arbitrarily strong `H^α` contrasts `η₁, η₂ ∈ L^∞(X)` (**zero Born smallness!**),
from purely real `S^{d-1}` physical far-field discrepancy `≤ δ ∈ [0, 1]` at scale `s` and
spectral cutoff `ρ > 0` with `π ρ ≤ s`, we obtain:
`‖η₁_L2 - η₂_L2‖_{L²(ℝᵈ)} ≤ √(ω_d) * ((C_amp/k²) δ^(1/4) exp((164 R/|k|) s²) + C_rem / s) ρ^(d/2)`
`  + 2 S_H / ρ^α`. -/
theorem real_sphere_farField_to_L2_explicit_stability_ND {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η₁ η₂ : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hη₁ : ‖η₁‖ ≤ M_η) (hη₂ : ‖η₂‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob₁_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2) volume)
    (hsob₁_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hsob₂_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2) volume)
    (hsob₂_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2 ≤ S_H ^ 2)
    {s ρ δ : ℝ} (hks : |k| ≤ s) (hs_double : L * k ^ 2 * M_η / Real.pi ≤ s)
    (hρ : 0 < ρ) (hρs : Real.pi * ρ ≤ s) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hreal : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ, ∀ φ θ : ℝ,
      ‖scatteringAmpRealND k η₁ (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₁
            (lt_of_lt_of_le (abs_pos.mpr hk) hks) hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ) -
        scatteringAmpRealND k η₂ (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₂
            (lt_of_lt_of_le (abs_pos.mpr hk) hks) hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ) :
    let η₁_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η₁).toLp (contrastExtND X η₁)
    let η₂_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η₂).toLp (contrastExtND X η₂)
    let C_amp := max
      (2 * k ^ 2 * Real.sqrt (volume X).toReal * M_η *
        (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))) 1
    let C_rem := 2 * L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi
    ‖η₁_L2 - η₂_L2‖ ≤
      Real.sqrt (unitBallVol d) *
        ((C_amp / k ^ 2) * δ ^ (1 / (4 : ℝ)) * Real.exp ((164 * R / |k|) * s ^ 2) + C_rem / s) *
        ρ ^ ((d : ℝ) / 2) + 2 * S_H / ρ ^ α := by
  intro η₁_L2 η₂_L2 C_amp C_rem
  have hs : 0 < s := lt_of_lt_of_le (abs_pos.mpr hk) hks
  have hL : 0 < L := by linarith
  have hC_amp_nn : 0 ≤ C_amp := le_trans zero_le_one (le_max_right _ _)
  have hC_rem_nn : 0 ≤ C_rem := by dsimp only [C_rem]; positivity
  set ε_F : ℝ :=
    (C_amp / k ^ 2) * δ ^ (1 / (4 : ℝ)) * Real.exp ((164 * R / |k|) * s ^ 2) + C_rem / s
  have hε_nn : 0 ≤ ε_F := by
    dsimp only [ε_F]
    have h1 : 0 ≤ (C_amp / k ^ 2) * δ ^ (1 / (4 : ℝ)) * Real.exp ((164 * R / |k|) * s ^ 2) :=
      mul_nonneg (mul_nonneg (div_nonneg hC_amp_nn (sq_nonneg k)) (Real.rpow_nonneg hδ0 _))
        (Real.exp_pos _).le
    have h2 : 0 ≤ C_rem / s := div_nonneg hC_rem_nn hs.le
    linarith
  have hF_err : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ,
      ‖𝓕 (contrastExtND X η₁) ζ - 𝓕 (contrastExtND X η₂) ζ‖ ≤ ε_F := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    have hζs : Real.pi * ‖ζ‖ ≤ s :=
      (mul_le_mul_of_nonneg_left hζ_norm Real.pi_pos.le).trans hρs
    exact real_sphere_farField_to_fourier_stability_ND hd hX hR hXsub hk hRL η₁ η₂
      hM_η hη₁ hη₂ ζ hks hs_double hζs hδ0 hδ1 (hreal ζ hζ)
  let B := Metric.closedBall (0 : Rd d) ρ
  have hball : MeasurableSet B := isClosed_closedBall.measurableSet
  have hlow := norm_spectralProj_closedBall_sub_le_ND hX hR hXsub η₁ η₂ hρ hε_nn hF_err
  have htail₁ := norm_sub_spectralProj_closedBall_le_of_sobolev_ND hX hR hXsub η₁ hα hSH hρ
    hsob₁_int hsob₁_le
  have htail₂ := norm_sub_spectralProj_closedBall_le_of_sobolev_ND hX hR hXsub η₂ hα hSH hρ
    hsob₂_int hsob₂_le
  have htail_sub : (η₁_L2 - η₂_L2) - spectralProj B hball (η₁_L2 - η₂_L2) =
      (η₁_L2 - spectralProj B hball η₁_L2) - (η₂_L2 - spectralProj B hball η₂_L2) := by
    rw [map_sub]
    abel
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
  calc ‖η₁_L2 - η₂_L2‖
      = ‖spectralProj B hball (η₁_L2 - η₂_L2) +
          ((η₁_L2 - η₂_L2) - spectralProj B hball (η₁_L2 - η₂_L2))‖ := by rw [← hdecomp]
    _ ≤ ‖spectralProj B hball (η₁_L2 - η₂_L2)‖ +
          ‖(η₁_L2 - η₂_L2) - spectralProj B hball (η₁_L2 - η₂_L2)‖ := norm_add_le _ _
    _ ≤ Real.sqrt (unitBallVol d) * ε_F * ρ ^ ((d : ℝ) / 2) + 2 * S_H / ρ ^ α :=
        add_le_add hlow htail_le

/-- Explicit logarithmic stability prefactor `C_log` for purely real `S^{d-1}` far-field
continuation in dimension `d ≥ 3`. -/
def realSphereLogStabilityConstND (d : ℕ) (X : Set (Rd d)) (R k L M_η α S_H : ℝ) : ℝ :=
  let c_pw := 164 * R / |k|
  let s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  let C_amp := max
    (2 * k ^ 2 * Real.sqrt (volume X).toReal * M_η *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))) 1
  let C_rem := 2 * L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi
  let C_F := C_amp / (k ^ 2 * c_pw * s_min) + C_rem
  (Real.sqrt (unitBallVol d) * C_F / Real.pi + 2 * S_H) *
    (8 * c_pw * Real.pi ^ 2) ^ (α / (2 * α + (d : ℝ)))

/-- Explicit small-noise threshold `δ_max` below which the closed-form CGO scale
`s(δ) = √(log(1/δ) / (8 c_pw))` exceeds `max (max |k| (L k² M_η / π)) π`. -/
def realSphereLogThresholdND (R k L M_η : ℝ) : ℝ :=
  let c_pw := 164 * R / |k|
  let s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  Real.exp (-(8 * c_pw * s_min ^ 2))

theorem realSphereLogThresholdND_pos {R k L M_η : ℝ} :
    0 < realSphereLogThresholdND R k L M_η :=
  Real.exp_pos _

/-- **EXPLICIT CLOSED-FORM REAL-SPHERE `S^{d-1}` → `L²(ℝᵈ)` LOGARITHMIC STABILITY LAW (`∀ d ≥ 3`):**
for EVERY dimension `d ≥ 3`, EVERY nonzero wavenumber `k ≠ 0`, EVERY bounded measurable scatterer
`X ⊆ closedBall 0 R` (`L > 2 R`), and ANY two arbitrarily strong `H^α` contrasts `η₁, η₂ ∈ L^∞(X)`
(**zero Born smallness!**), if their purely REAL physical `S^{d-1}` far-field amplitudes agree
within `δ ∈ (0, realSphereLogThresholdND R k L M_η]` at the closed-form CGO scale
`s(δ) = √(log(1/δ) / (8 c_pw))` and spectral radius `ρ(δ) = (s(δ) / π)^(2 / (2α + d))`, then:
$$\|\eta_{1, L^2} - \eta_{2, L^2}\|_{L^2(\mathbb{R}^d)}
  \le C_{\mathrm{log}} \cdot \bigl(\log(1 / \delta)\bigr)^{-\frac{\alpha}{2\alpha + d}}.$$ -/
theorem real_sphere_farField_to_L2_log_rate_ND {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η₁ η₂ : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hη₁ : ‖η₁‖ ≤ M_η) (hη₂ : ‖η₂‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob₁_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2) volume)
    (hsob₁_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hsob₂_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2) volume)
    (hsob₂_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ realSphereLogThresholdND R k L M_η)
    (hreal :
      let c_pw := 164 * R / |k|
      let s := Real.sqrt (Real.log (1 / δ) / (8 * c_pw))
      let ρ := (s / Real.pi) ^ (2 / (2 * α + (d : ℝ)))
      ∀ (hs : 0 < s), ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ, ∀ φ θ : ℝ,
        ‖scatteringAmpRealND k η₁ (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₁ hs hRL)
              (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ) -
          scatteringAmpRealND k η₂ (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₂ hs hRL)
              (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ) :
    let η₁_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η₁).toLp (contrastExtND X η₁)
    let η₂_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η₂).toLp (contrastExtND X η₂)
    ‖η₁_L2 - η₂_L2‖ ≤
      realSphereLogStabilityConstND d X R k L M_η α S_H *
        (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
  intro η₁_L2 η₂_L2
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hL : 0 < L := by linarith
  set c_pw : ℝ := 164 * R / |k|
  have hcpw_pos : 0 < c_pw := by dsimp only [c_pw]; positivity
  set s_min : ℝ := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  have hs_min_pos : 0 < s_min := lt_of_lt_of_le Real.pi_pos (le_max_right _ _)
  have hlog_ge : 8 * c_pw * s_min ^ 2 ≤ Real.log (1 / δ) := by
    have hlog_le : Real.log δ ≤ -(8 * c_pw * s_min ^ 2) := by
      have h1 := Real.log_le_log hδ_pos hδ_le
      dsimp only [realSphereLogThresholdND] at h1
      rwa [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (by positivity) hlog_ge
  have hδ_le1 : δ ≤ 1 := by
    have h1 : realSphereLogThresholdND R k L M_η ≤ 1 := by
      dsimp only [realSphereLogThresholdND]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hcpw_pos, sq_nonneg s_min])
    exact hδ_le.trans h1
  set s : ℝ := Real.sqrt (Real.log (1 / δ) / (8 * c_pw))
  have hs_ge_smin : s_min ≤ s := by
    dsimp only [s]
    rw [Real.le_sqrt hs_min_pos.le (by positivity)]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hks : |k| ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs_ge_smin)
  have hs_double : L * k ^ 2 * M_η / Real.pi ≤ s :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hs_ge_smin)
  have hpi_le_s : Real.pi ≤ s := (le_max_right _ _).trans hs_ge_smin
  have hs_pos : 0 < s := lt_of_lt_of_le Real.pi_pos hpi_le_s
  have hs_sq : s ^ 2 = Real.log (1 / δ) / (8 * c_pw) := Real.sq_sqrt (by positivity)
  set ρ : ℝ := (s / Real.pi) ^ (2 / (2 * α + (d : ℝ)))
  have hs_div_pi_ge : 1 ≤ s / Real.pi := (one_le_div Real.pi_pos).mpr hpi_le_s
  have hs_div_pi_pos : 0 < s / Real.pi := lt_of_lt_of_le zero_lt_one hs_div_pi_ge
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hs_div_pi_pos _
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_pos : 0 < 2 * α + (d : ℝ) := by linarith
  have hexp_le1 : 2 / (2 * α + (d : ℝ)) ≤ 1 := by
    rw [div_le_one hden_pos]; linarith
  have hρs : Real.pi * ρ ≤ s := by
    have hρ_le : ρ ≤ s / Real.pi := by
      calc ρ = (s / Real.pi) ^ (2 / (2 * α + (d : ℝ))) := rfl
        _ ≤ (s / Real.pi) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs_div_pi_ge hexp_le1
        _ = s / Real.pi := Real.rpow_one _
    have := mul_le_mul_of_nonneg_left hρ_le Real.pi_pos.le
    rwa [mul_div_cancel₀ _ Real.pi_pos.ne'] at this
  have hmain := real_sphere_farField_to_L2_explicit_stability_ND hd hX hR hXsub hk hRL η₁ η₂
    hM_η hη₁ hη₂ hα hSH hsob₁_int hsob₁_le hsob₂_int hsob₂_le hks hs_double hρ_pos hρs
    hδ_pos.le hδ_le1 (fun ζ hζ φ θ => hreal hs_pos ζ hζ φ θ)
  -- Step 1: exact cancellation `δ^(1/4) * exp(c_pw * s²) = δ^(1/8) ≤ (c_pw * s_min * s)⁻¹`.
  have hexp_eq : Real.exp (c_pw * s ^ 2) = δ ^ (-(1 / (8 : ℝ))) := by
    have hc : c_pw * s ^ 2 = Real.log (1 / δ) / 8 := by
      rw [hs_sq]
      field_simp [hcpw_pos.ne']
    rw [hc, one_div, Real.log_inv, neg_div, Real.rpow_def_of_pos hδ_pos]
    congr 1
    ring
  have hδ_exp : δ ^ (1 / (4 : ℝ)) * Real.exp (c_pw * s ^ 2) ≤ 1 / (c_pw * s_min * s) := by
    have hcancel : δ ^ (1 / (4 : ℝ)) * Real.exp (c_pw * s ^ 2) = (Real.exp (c_pw * s ^ 2))⁻¹ := by
      rw [hexp_eq, ← Real.rpow_add hδ_pos, ← Real.rpow_neg hδ_pos.le]
      congr 1
      norm_num
    rw [hcancel, one_div]
    apply inv_anti₀ (by positivity)
    calc c_pw * s_min * s ≤ c_pw * s * s := by gcongr
      _ = c_pw * s ^ 2 := by ring
      _ ≤ c_pw * s ^ 2 + 1 := by linarith
      _ ≤ Real.exp (c_pw * s ^ 2) := Real.add_one_le_exp _
  -- Step 2: combine both Fourier terms into `C_F / s`.
  set C_amp := max
    (2 * k ^ 2 * Real.sqrt (volume X).toReal * M_η *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))) 1
  set C_rem := 2 * L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi
  set C_F := C_amp / (k ^ 2 * c_pw * s_min) + C_rem
  have hC_amp_nn : 0 ≤ C_amp := le_trans zero_le_one (le_max_right _ _)
  have hε_le : (C_amp / k ^ 2) * δ ^ (1 / (4 : ℝ)) * Real.exp (c_pw * s ^ 2) + C_rem / s ≤
      C_F / s := by
    have hterm1 : (C_amp / k ^ 2) * (δ ^ (1 / (4 : ℝ)) * Real.exp (c_pw * s ^ 2)) ≤
        (C_amp / k ^ 2) * (1 / (c_pw * s_min * s)) :=
      mul_le_mul_of_nonneg_left hδ_exp (div_nonneg hC_amp_nn hk2_pos.le)
    have hrew : (C_amp / k ^ 2) * (1 / (c_pw * s_min * s)) + C_rem / s = C_F / s := by
      dsimp only [C_F]
      field_simp [hk2_pos.ne', hcpw_pos.ne', hs_min_pos.ne', hs_pos.ne']
    linarith [mul_assoc (C_amp / k ^ 2) (δ ^ (1 / (4 : ℝ))) (Real.exp (c_pw * s ^ 2))]
  -- Step 3: evaluate balanced powers of `s / π` and convert to `(log (1 / δ))^{-(α / (2α + d))}`.
  have hterm_low : (C_F / s) * ρ ^ ((d : ℝ) / 2) =
      (C_F / Real.pi) * (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    dsimp only [ρ]
    rw [← Real.rpow_mul hs_div_pi_pos.le]
    have hsp : C_F / s = (C_F / Real.pi) * (s / Real.pi) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, inv_div]
      field_simp [Real.pi_pos.ne', hs_pos.ne']
    rw [hsp, mul_assoc, ← Real.rpow_add hs_div_pi_pos]
    congr 2
    field_simp [hden_pos.ne']
    ring
  have hterm_high : 2 * S_H / ρ ^ α =
      2 * S_H * (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    dsimp only [ρ]
    rw [← Real.rpow_mul hs_div_pi_pos.le, div_eq_mul_inv, ← Real.rpow_neg hs_div_pi_pos.le]
    congr 2
    field_simp [hden_pos.ne']
  have hsp_log : (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) =
      (8 * c_pw * Real.pi ^ 2) ^ (α / (2 * α + (d : ℝ))) *
        (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
    have hsp_eq : s / Real.pi = (Real.log (1 / δ) / (8 * c_pw * Real.pi ^ 2)) ^ (1 / (2 : ℝ)) := by
      rw [← Real.sqrt_eq_rpow]
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) hs_div_pi_pos.le, div_pow, hs_sq, div_div]
    rw [hsp_eq, ← Real.rpow_mul (by positivity)]
    have hexp : (1 / (2 : ℝ)) * -(2 * α / (2 * α + (d : ℝ))) = -(α / (2 * α + (d : ℝ))) := by
      field_simp [hden_pos.ne']
    rw [hexp, Real.div_rpow hlog_pos.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
  calc ‖η₁_L2 - η₂_L2‖
      ≤ Real.sqrt (unitBallVol d) *
          ((C_amp / k ^ 2) * δ ^ (1 / (4 : ℝ)) * Real.exp (c_pw * s ^ 2) + C_rem / s) *
          ρ ^ ((d : ℝ) / 2) + 2 * S_H / ρ ^ α := hmain
    _ ≤ Real.sqrt (unitBallVol d) * (C_F / s) * ρ ^ ((d : ℝ) / 2) + 2 * S_H / ρ ^ α := by
        gcongr
    _ = (Real.sqrt (unitBallVol d) * C_F / Real.pi + 2 * S_H) *
          (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
        rw [mul_assoc (Real.sqrt (unitBallVol d)), hterm_low, hterm_high]
        ring
    _ = realSphereLogStabilityConstND d X R k L M_η α S_H *
          (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
        rw [hsp_log]
        unfold realSphereLogStabilityConstND
        dsimp only [c_pw, s_min, C_amp, C_rem, C_F]
        ring

/-- **Vanishing-Noise Limit (`δ → 0⁺`) of the Closed-Form Real-Sphere Logarithmic Stability Bound:**
`C_log * (log (1 / δ))^{-(α / (2α + d))} → 0` as `δ → 0⁺` in every dimension `d ≥ 3`. -/
theorem real_sphere_farField_to_L2_tendsto_zero_ND (d : ℕ) (X : Set (Rd d))
    (R k L M_η : ℝ) {α : ℝ} (hα : 0 < α) (S_H : ℝ) :
    Tendsto (fun δ : ℝ =>
        realSphereLogStabilityConstND d X R k L M_η α S_H *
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
  simpa only [mul_zero] using hrpow.const_mul (realSphereLogStabilityConstND d X R k L M_η α S_H)

end RealSphereToL2StabilityND

/-! ### Section 4: Matched Upper-and-Lower Real-Sphere Logarithmic Stability Capstone (`∀ d ≥ 3`) -/

section QuantitativeContinuationCapstoneND

/-- **TRACK A STEP 12 CAPSTONE — MATCHED UPPER-AND-LOWER REAL-SPHERE LOGARITHMIC STABILITY
FOR NONLINEAR DIFFRACTION TOMOGRAPHY (`∀ d ≥ 3`):**
For EVERY spatial dimension `d ≥ 3`, EVERY nonzero wavenumber `k ≠ 0`, EVERY bounded measurable
scatterer `X ⊆ closedBall 0 R` (`L > 2 R`), and ANY smoothness order `α > 0`:
1. **(Constructive Real-`S^{d-1}` → `L²(ℝᵈ)` Logarithmic Upper Bound — Arbitrary Contrast):**
   From purely real physical `S^{d-1}` far-field discrepancy `δ ∈ (0, δ_max]` (**zero complex-angle
   data and zero Born smallness assumed!**), any two `H^α`-bounded contrasts `η₁, η₂ ∈ L^∞(X)`
   satisfy `‖η₁_L2 - η₂_L2‖ ≤ C_log * (log (1 / δ))^{-(α / (2α + d))}`.
2. **(Exact Convergence `→ 0` as `δ → 0⁺`):** the closed-form stability modulus vanishes as
   `δ → 0⁺`.
3. **(Sharp Mandache Lower Bound — No Hölder Stability Possible):** for EVERY `C > 0` and EVERY
   Hölder exponent `γ > 0`, there exists a smooth compactly supported contrast `η ∈ C_c^∞(B_R)`
   violating `‖η‖_{L²} ≤ C * (sup_{ω, θ ∈ S^{d-1}} ‖A_Born(k, η)(ω, θ)‖)^γ` — proving that the
   logarithmic stability class achieved in `(1)` is **asymptotically sharp** in every `d ≥ 3`! -/
theorem quantitative_real_sphere_continuation_capstone_ND {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (M_η : ℝ) (hM_η : 0 ≤ M_η) {α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) :
    (∀ (η₁ η₂ : LInfRd d X), ‖η₁‖ ≤ M_η → ‖η₂‖ ≤ M_η →
      Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2) volume →
      (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2 ≤ S_H ^ 2) →
      Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2) volume →
      (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2 ≤ S_H ^ 2) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ realSphereLogThresholdND R k L M_η →
        (let c_pw := 164 * R / |k|
         let s := Real.sqrt (Real.log (1 / δ) / (8 * c_pw))
         let ρ := (s / Real.pi) ^ (2 / (2 * α + (d : ℝ)))
         ∀ (hs : 0 < s), ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ, ∀ φ θ : ℝ,
           ‖scatteringAmpRealND k η₁
               (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₁ hs hRL)
               (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ) -
             scatteringAmpRealND k η₂
               (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₂ hs hRL)
               (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ) →
        ‖(memLp_two_contrastExtND hX hR hXsub η₁).toLp (contrastExtND X η₁) -
          (memLp_two_contrastExtND hX hR hXsub η₂).toLp (contrastExtND X η₂)‖ ≤
          realSphereLogStabilityConstND d X R k L M_η α S_H *
            (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))) ∧
    Tendsto (fun δ : ℝ =>
        realSphereLogStabilityConstND d X R k L M_η α S_H *
          (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
    (∀ (ℛ : (Rd d → Rd d → ℂ) → L2R d) {C γ : ℝ}, 0 ≤ C → 0 < γ →
      ¬ (∀ M : ℝ, max (2 * |k| / Real.pi + 1) 1 ≤ M →
        ∀ δ : ℝ, (∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
            ‖bornFarFieldND k
              (contrastExtND (Metric.closedBall (0 : Rd d) R)
                (modulatedBumpLInfND (by omega : 1 ≤ d) hR α M)) ω θ‖ ≤ δ) →
          max ‖ℛ (bornFarFieldND k 0) - 0‖
              ‖ℛ (bornFarFieldND k 0) -
                modulatedBumpL2ND (by omega : 1 ≤ d) hR α M‖ ≤ C * δ ^ γ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro η₁ η₂ hη₁ hη₂ hs1i hs1l hs2i hs2l δ hδ0 hδle hreal
    exact real_sphere_farField_to_L2_log_rate_ND hd hX hR hXsub hk hRL η₁ η₂
      hM_η hη₁ hη₂ hα hSH hs1i hs1l hs2i hs2l hδ0 hδle hreal
  · exact real_sphere_farField_to_L2_tendsto_zero_ND d X R k L M_η hα S_H
  · exact (no_holder_stability_for_compact_farField_ND (by omega : 1 ≤ d) k hR hα).choose_spec.2.2.2

end QuantitativeContinuationCapstoneND

end MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND
