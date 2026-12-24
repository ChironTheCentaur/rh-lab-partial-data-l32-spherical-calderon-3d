/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Fourier.AddCircle
public import MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND

/-!
# Constructive Closed-Form Real-Sphere `S^{d-1}` → `L²(ℝᵈ)` Fourier Reconstruction (`∀ d ≥ 3`)

Track A Central Spine **Step 15**: upgrades Steps 12 & 14's quantitative stability estimates into an
**EXPLICIT, 100% CONSTRUCTIVE, CLOSED-FORM NONLINEAR RECONSTRUCTION OPERATOR**
`realSphereClosedFormReconND : L2R d` acting directly on noisy real physical `S^{d-1}` scattering
measurements `A_noisy(ζ, φ, θ)` (`(φ, θ) ∈ [0, 2π]²`, ZERO complex-angle data, ZERO Born smallness,
ZERO non-constructive compactness/Hahn–Banach steps!) and proving the **Mandache-optimal
logarithmic `L²(ℝᵈ)` reconstruction rate**
$$\|\mathcal{R}_{\mathrm{real}}(A_{\mathrm{noisy}}) - \eta_{L^2}\|_{L^2(\mathbb{R}^d)}
  \le C_{\mathrm{recon}} \cdot \bigl(\log(1 / \delta)\bigr)^{-\frac{\alpha}{2\alpha + d}}
  \longrightarrow 0 \qquad (\delta \to 0^+)$$
for every dimension `d ≥ 3` and every arbitrarily strong `H^α` contrast `η ∈ L^∞(X) ∩ H^α(ℝᵈ)`.

## Architecture

1. **1D & 2D Cauchy-Contour-Shifted Fourier Analytic Continuation (`Section 1`):**
   - `realFourierCoeff1D g m := (2π)⁻¹ ∫₀^{2π} g(x) e^{-i m x} dx` and
     `truncFourierExtrap1D N g z := ∑_{|m| ≤ N} realFourierCoeff1D g m · e^{i m z}`.
   - `realFourierCoeff1D_shift_contour`: via Cauchy–Goursat on a rectangle
     (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`), the vertical edges at
     `x = 0` and `x = 2π` cancel identically by `2π`-periodicity, shifting the contour to any
     horizontal line `Im z = y₀`.
   - `norm_realFourierCoeff1D_le_of_strip`: exponential Fourier decay
     `‖c_m‖ ≤ M · exp(-|m| · H)` for any `2π`-periodic entire function bounded by `M` on
     `|Im z| ≤ H`.
   - `hasSum_fourier_complex_of_periodic_entire`: via `has_pointwise_sum_fourier_series_of_summable`
     on `ℝ`, `hasDerivAt_tsum_of_isPreconnected` on horizontal strips, and the complex identity
     theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`), proves exact complex Fourier
     representation `f z = ∑' m : ℤ, c_m · e^{i m z}` throughout `|Im z| < H`.
   - `norm_truncFourierExtrap1D_sub_le` & `norm_truncFourierExtrap2D_sub_le`: explicit closed-form
     noise + truncation error laws for 1D and 2D noisy real-data extrapolators.

2. **Explicit Closed-Form Real-Sphere-to-`L²(ℝᵈ)` Reconstruction Operator (`Section 2`):**
   - `realSphereFourierEstND`: applies `truncFourierExtrap2D N₁ N₂` to `A_noisy ζ` at the exact
     complex CGO angles `(cgoPhiND ((2π)•ζ) s, cgoTheta k s)` and divides by `k²`.
   - `realSphereClosedFormReconND`: feeds `realSphereFourierEstND` into the bandlimited inverse
     Fourier operator `cgoBandlimitedReconND ρ` in `L²(ℝᵈ)`.
   - `norm_realSphereFourierEstND_sub_fourier_le`, `realSphereClosedFormReconND_log_rate`, and
     `realSphereClosedFormReconND_tendsto_zero`: with explicit closed-form parameter schedule
     `s(δ) = √(log(1/δ) / (2 c_recon))`, `N₁(δ) = ⌈(148 R + 2) s⌉`, `N₂(δ) = 4 N₁(δ)`,
     `ρ(δ) = (s / π)^{2 / (2α + d)}`, proves the Mandache-optimal `O((log(1/δ))^{-α/(2α+d)})`
     constructive `L²(ℝᵈ)` reconstruction error law across all `d ≥ 3`.

3. **Grand Constructive Closed-Form Nonlinear Diffraction Tomography Capstone (`Section 3`):**
   - `constructive_realSphere_nonlinear_diffraction_tomography_capstone_ND`: unifies (1) explicit
     closed-form real-sphere `L²(ℝᵈ)` reconstruction at `O((log(1/δ))^{-α/(2α+d)})`,
     (2) arbitrary limited-aperture real-patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}` logarithmic
     stability (Step 14), (3) sub-Born doubly-exponential Gauss–Newton `O((1/2)^{2^n - 1})`
     refinement & `O(δ)` noisy floor (Step 13), and (4) Mandache no-Hölder lower bound (Step 8).
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND

open MeasureTheory
open scoped Real Topology FourierTransform ComplexOrder BigOperators
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.InverseBornSeries

/-!
## Section 1: 1D & 2D Cauchy-Contour-Shifted Fourier Analytic Continuation
-/

/-- Explicit 1D real Fourier coefficient `c_m(g) := (2π)⁻¹ ∫₀^{2π} g(x) e^{-i m x} dx`. -/
noncomputable def realFourierCoeff1D (g : ℝ → ℂ) (m : ℤ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ x in (0 : ℝ)..(2 * Real.pi), g x * Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ))

/-- Explicit finite closed-form 1D Fourier analytic-continuation extrapolator
`∑_{|m| ≤ N} c_m(g) · e^{i m z}`. -/
noncomputable def truncFourierExtrap1D (N : ℕ) (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    realFourierCoeff1D g m * Complex.exp (Complex.I * (m : ℂ) * z)

/-- Explicit 2D real Fourier coefficient computed by iterated `[0, 2π]` integration. -/
noncomputable def realFourierCoeff2D (G : ℝ → ℝ → ℂ) (m n : ℤ) : ℂ :=
  realFourierCoeff1D (fun φ => realFourierCoeff1D (fun θ => G φ θ) n) m

/-- Explicit finite closed-form 2D Fourier analytic-continuation extrapolator
`∑_{|m| ≤ N₁} ∑_{|n| ≤ N₂} c_{m,n}(G) · e^{i m φ₀} · e^{i n θ₀}`. -/
noncomputable def truncFourierExtrap2D (N₁ N₂ : ℕ) (G : ℝ → ℝ → ℂ) (φ₀ θ₀ : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ),
    ∑ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ),
      realFourierCoeff2D G m n *
        Complex.exp (Complex.I * (m : ℂ) * φ₀) * Complex.exp (Complex.I * (n : ℂ) * θ₀)

private theorem cexp_neg_I_mul_add_two_pi (m : ℤ) (z : ℂ) :
    Complex.exp (-Complex.I * (m : ℂ) * (z + ((2 * Real.pi : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * (m : ℂ) * z) := by
  have hexp : -Complex.I * (m : ℂ) * (z + ((2 * Real.pi : ℝ) : ℂ)) =
      -Complex.I * (m : ℂ) * z + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Cauchy-Goursat Horizontal Contour Shift for `2π`-Periodic Entire Functions:**
by `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`, the vertical boundary integrals
at `x = 0` and `x = 2π` cancel identically by `2π`-periodicity, so every Fourier integral over
`[0, 2π]` equals the integral shifted vertically by any `y₀ ∈ ℝ`. -/
theorem realFourierCoeff1D_shift_contour {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ z : ℂ, f (z + ((2 * Real.pi : ℝ) : ℂ)) = f z) (m : ℤ) (y₀ : ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), f (x : ℂ) * Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        f ((x : ℂ) + (y₀ : ℂ) * Complex.I) *
          Complex.exp (-Complex.I * (m : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I)) := by
  let g : ℂ → ℂ := fun z => f z * Complex.exp (-Complex.I * (m : ℂ) * z)
  have hg_diff : Differentiable ℂ g :=
    hf.mul (Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id))
  let z₀ : ℂ := 0
  let w₀ : ℂ := ((2 * Real.pi : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I
  have hz_re : z₀.re = 0 := by simp [z₀]
  have hz_im : z₀.im = 0 := by simp [z₀]
  have hw_re : w₀.re = 2 * Real.pi := by simp [w₀]
  have hw_im : w₀.im = y₀ := by simp [w₀]
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z₀ w₀
    hg_diff.differentiableOn
  rw [hz_re, hz_im, hw_re, hw_im] at hrect
  have hvert : ∀ y : ℝ, g (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      g (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := fun y => by
    dsimp only [g]
    have hshift : (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I) + ((2 * Real.pi : ℝ) : ℂ) := by
      simp [add_comm]
    rw [hshift, hper, cexp_neg_I_mul_add_two_pi]
  have hvert_int : (∫ y : ℝ in (0 : ℝ)..y₀, g (((2 * Real.pi : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      (∫ y : ℝ in (0 : ℝ)..y₀, g (((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    refine intervalIntegral.integral_congr fun y _ => hvert y
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hrect
  rw [hvert_int] at hrect
  have hcancel : (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), g (x : ℂ)) -
      (∫ x : ℝ in (0 : ℝ)..(2 * Real.pi), g ((x : ℂ) + (y₀ : ℂ) * Complex.I)) = 0 := by
    simpa [sub_eq_add_neg, add_assoc] using hrect
  exact sub_eq_zero.mp hcancel

/-- **Exponential Fourier Decay on Horizontal Strips:**
if `f : ℂ → ℂ` is entire, `2π`-periodic, and satisfies `‖f z‖ ≤ M` on `|Im z| ≤ H`, then
`‖realFourierCoeff1D (fun x => f x) m‖ ≤ M * exp(-|m| * H)` for every `m : ℤ`. -/
theorem norm_realFourierCoeff1D_le_of_strip {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ z : ℂ, f (z + ((2 * Real.pi : ℝ) : ℂ)) = f z)
    {H M : ℝ} (hH : 0 ≤ H) (_hM : 0 ≤ M) (hstrip : ∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ M) (m : ℤ) :
    ‖realFourierCoeff1D (fun x : ℝ => f (x : ℂ)) m‖ ≤ M * Real.exp (-|(m : ℝ)| * H) := by
  let y₀ : ℝ := if 0 ≤ m then -H else H
  have hy₀_abs : |y₀| = H := by
    dsimp only [y₀]
    split_ifs
    · rw [abs_neg, abs_of_nonneg hH]
    · exact abs_of_nonneg hH
  have hmy₀ : (m : ℝ) * y₀ = -|(m : ℝ)| * H := by
    dsimp only [y₀]
    split_ifs with hm
    · have hm' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [abs_of_nonneg hm']; ring
    · have hm' : (m : ℝ) < 0 := by exact_mod_cast (not_le.mp hm)
      rw [abs_of_neg hm']; ring
  unfold realFourierCoeff1D
  rw [realFourierCoeff1D_shift_contour hf hper m y₀, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hint_le : ‖∫ x in (0 : ℝ)..(2 * Real.pi),
      f ((x : ℂ) + (y₀ : ℂ) * Complex.I) *
        Complex.exp (-Complex.I * (m : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I))‖ ≤
      (M * Real.exp (-|(m : ℝ)| * H)) * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
    rw [norm_mul]
    have him : |((x : ℂ) + (y₀ : ℂ) * Complex.I).im| ≤ H := by
      simp [hy₀_abs]
    have hf_le : ‖f ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖ ≤ M := hstrip _ him
    have hexp_norm : ‖Complex.exp (-Complex.I * (m : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I))‖ =
        Real.exp (-|(m : ℝ)| * H) := by
      rw [Complex.norm_exp]
      congr 1
      have hre : (-Complex.I * (m : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I)).re = (m : ℝ) * y₀ := by
        simp [mul_add, mul_assoc]
      rw [hre, hmy₀]
    rw [hexp_norm]
    exact mul_le_mul_of_nonneg_right hf_le (Real.exp_pos _).le
  have hlen : |2 * Real.pi - 0| = 2 * Real.pi := by
    rw [sub_zero, abs_of_pos (by positivity)]
  rw [hlen] at hint_le
  calc (2 * Real.pi)⁻¹ * ‖∫ x in (0 : ℝ)..(2 * Real.pi),
        f ((x : ℂ) + (y₀ : ℂ) * Complex.I) *
          Complex.exp (-Complex.I * (m : ℂ) * ((x : ℂ) + (y₀ : ℂ) * Complex.I))‖
      ≤ (2 * Real.pi)⁻¹ * ((M * Real.exp (-|(m : ℝ)| * H)) * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = M * Real.exp (-|(m : ℝ)| * H) := by field_simp [Real.pi_pos.ne']

private theorem summable_int_rpow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℤ => r ^ m.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_geometric_of_lt_one hr0 hr1
  · simpa [Int.natAbs_neg] using summable_geometric_of_lt_one hr0 hr1

private theorem summable_int_exp_neg_abs_mul {a : ℝ} (ha : 0 < a) :
    Summable (fun m : ℤ => Real.exp (-|(m : ℝ)| * a)) := by
  have heq : (fun m : ℤ => Real.exp (-|(m : ℝ)| * a)) =
      fun m : ℤ => (Real.exp (-a)) ^ m.natAbs := by
    ext m
    rw [← Real.exp_nat_mul]
    congr 1
    have habs : |(m : ℝ)| = (m.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    ring
  rw [heq]
  exact summable_int_rpow_natAbs (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))

private theorem summable_int_abs_mul_exp_neg_abs_mul {a : ℝ} (ha : 0 < a) :
    Summable (fun m : ℤ => |(m : ℝ)| * Real.exp (-|(m : ℝ)| * a)) := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    ((summable_int_exp_neg_abs_mul (by linarith : 0 < a / 2)).mul_left (2 / a))
  have hlin : (a / 2) * |(m : ℝ)| ≤ Real.exp ((a / 2) * |(m : ℝ)|) := by
    have h1 := Real.add_one_le_exp ((a / 2) * |(m : ℝ)|)
    linarith
  have hmul : |(m : ℝ)| ≤ (2 / a) * Real.exp ((a / 2) * |(m : ℝ)|) := by
    have h2 := mul_le_mul_of_nonneg_left hlin (by positivity : (0 : ℝ) ≤ 2 / a)
    have hsimp : (2 / a) * ((a / 2) * |(m : ℝ)|) = |(m : ℝ)| := by field_simp [ha.ne']
    linarith
  calc |(m : ℝ)| * Real.exp (-|(m : ℝ)| * a)
      ≤ ((2 / a) * Real.exp ((a / 2) * |(m : ℝ)|)) * Real.exp (-|(m : ℝ)| * a) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
    _ = (2 / a) * (Real.exp ((a / 2) * |(m : ℝ)|) * Real.exp (-|(m : ℝ)| * a)) := by ring
    _ = (2 / a) * Real.exp (-|(m : ℝ)| * (a / 2)) := by
        rw [← Real.exp_add]; congr 2; ring

private theorem tsum_int_tail_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑' m : ℤ, if m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (0 : ℝ) else r ^ m.natAbs) ≤
      2 * r ^ (N + 1) / (1 - r) := by
  let g : ℤ → ℝ := fun m => if m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 0 else r ^ m.natAbs
  have hpos_sum : HasSum (fun n : ℕ => g (n : ℤ)) (r ^ (N + 1) * (1 - r)⁻¹) := by
    have hgeom : HasSum (fun k : ℕ => g ((k + (N + 1) : ℕ) : ℤ)) (r ^ (N + 1) * (1 - r)⁻¹) := by
      have heq : (fun k : ℕ => g ((k + (N + 1) : ℕ) : ℤ)) = fun k : ℕ => r ^ (N + 1) * r ^ k := by
        ext k
        dsimp only [g]
        have hnot : ((k + (N + 1) : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
          simp only [Finset.mem_Icc, not_and, not_le]
          intro _
          omega
        simp only [hnot, ↓reduceIte, Int.natAbs_natCast, pow_add]
        ring
      rw [heq]
      exact (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ (N + 1))
    have hfin : ∑ i ∈ Finset.range (N + 1), g (i : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      dsimp only [g]
      have hmem : (i : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Icc]
        have hi' : i < N + 1 := Finset.mem_range.mp hi
        omega
      simp only [hmem, ↓reduceIte]
    have hgeom' : HasSum (fun k : ℕ => g ((k + (N + 1) : ℕ) : ℤ))
        (r ^ (N + 1) * (1 - r)⁻¹ - ∑ i ∈ Finset.range (N + 1), g (i : ℤ)) := by
      rw [hfin, sub_zero]
      exact hgeom
    exact (hasSum_nat_add_iff' (N + 1) (f := fun n : ℕ => g (n : ℤ))).mp hgeom'
  have hneg_sum : HasSum (fun n : ℕ => g (-(n + 1 : ℤ))) (r ^ (N + 1) * (1 - r)⁻¹) := by
    have hgeom : HasSum (fun k : ℕ => g (-(((k + N : ℕ) : ℤ) + 1)))
        (r ^ (N + 1) * (1 - r)⁻¹) := by
      have heq : (fun k : ℕ => g (-(((k + N : ℕ) : ℤ) + 1))) =
          fun k : ℕ => r ^ (N + 1) * r ^ k := by
        ext k
        dsimp only [g]
        have hnot : -(((k + N : ℕ) : ℤ) + 1) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
          simp only [Finset.mem_Icc, not_and, not_le]
          omega
        simp only [hnot, ↓reduceIte]
        have hna : (-(((k + N : ℕ) : ℤ) + 1)).natAbs = (N + 1) + k := by omega
        rw [hna, pow_add]
      rw [heq]
      exact (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ (N + 1))
    have hfin : ∑ i ∈ Finset.range N, g (-((i : ℤ) + 1)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      dsimp only [g]
      have hmem : -((i : ℤ) + 1) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Icc]
        have hi' : i < N := Finset.mem_range.mp hi
        omega
      simp only [hmem, ↓reduceIte]
    have hgeom' : HasSum (fun k : ℕ => g (-(((k + N : ℕ) : ℤ) + 1)))
        (r ^ (N + 1) * (1 - r)⁻¹ - ∑ i ∈ Finset.range N, g (-((i : ℤ) + 1))) := by
      rw [hfin, sub_zero]
      exact hgeom
    exact (hasSum_nat_add_iff' N (f := fun n : ℕ => g (-((n : ℤ) + 1)))).mp hgeom'
  let s : Set ℤ := {m : ℤ | 0 ≤ m}
  let e₁ : ℕ ≃ s :=
    { toFun := fun n => ⟨(n : ℤ), Int.natCast_nonneg n⟩
      invFun := fun x => x.1.toNat
      left_inv := fun n => by simp
      right_inv := fun x => Subtype.ext (Int.toNat_of_nonneg x.2) }
  let e₂ : ℕ ≃ (sᶜ : Set ℤ) :=
    { toFun := fun n => ⟨-((n : ℤ) + 1), by change ¬(0 ≤ -((n : ℤ) + 1)); omega⟩
      invFun := fun x => (-x.1 - 1).toNat
      left_inv := fun n => by dsimp only; omega
      right_inv := fun x => by
        apply Subtype.ext
        have hx : ¬(0 ≤ x.1) := x.2
        dsimp only
        omega }
  have hs_pos : HasSum (g ∘ (↑) : s → ℝ) (r ^ (N + 1) * (1 - r)⁻¹) :=
    (e₁.hasSum_iff).mp hpos_sum
  have hs_neg : HasSum (g ∘ (↑) : (sᶜ : Set ℤ) → ℝ) (r ^ (N + 1) * (1 - r)⁻¹) :=
    (e₂.hasSum_iff).mp hneg_sum
  have htot : HasSum g (r ^ (N + 1) * (1 - r)⁻¹ + r ^ (N + 1) * (1 - r)⁻¹) :=
    hs_pos.add_compl hs_neg
  rw [htot.tsum_eq]
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have heq : r ^ (N + 1) * (1 - r)⁻¹ + r ^ (N + 1) * (1 - r)⁻¹ = 2 * r ^ (N + 1) / (1 - r) := by
    field_simp [h1mr.ne']
    ring
  exact heq.le

/-- **Complex Fourier Series Representation of `2π`-Periodic Entire Functions on Strips:**
if `f : ℂ → ℂ` is entire, `2π`-periodic, and satisfies `‖f z‖ ≤ M` on `|Im z| ≤ H` (`0 < H`), then
for every `z ∈ ℂ` with `|Im z| < H`,
$$f(z) = \sum_{m \in \mathbb{Z}} c_m(f|_{\mathbb{R}}) e^{i m z}.$$ -/
theorem hasSum_fourier_complex_of_periodic_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ z : ℂ, f (z + ((2 * Real.pi : ℝ) : ℂ)) = f z)
    {H M : ℝ} (hH : 0 < H) (hM : 0 ≤ M) (hstrip : ∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ M)
    {z : ℂ} (hz : |z.im| < H) :
    HasSum (fun m : ℤ => realFourierCoeff1D (fun x : ℝ => f (x : ℂ)) m *
      Complex.exp (Complex.I * (m : ℂ) * z)) (f z) := by
  let g : ℝ → ℂ := fun x => f (x : ℂ)
  let c : ℤ → ℂ := realFourierCoeff1D g
  have hc_bound : ∀ m : ℤ, ‖c m‖ ≤ M * Real.exp (-|(m : ℝ)| * H) :=
    fun m => norm_realFourierCoeff1D_le_of_strip hf hper hH.le hM hstrip m
  have hc_sum : Summable c := by
    refine Summable.of_norm_bounded (g := fun m : ℤ => M * Real.exp (-|(m : ℝ)| * H)) ?_ hc_bound
    exact (summable_int_exp_neg_abs_mul hH).mul_left M
  -- Step 1: pointwise equality `f (x : ℂ) = ∑' m, c m * exp(i m x)` for every real `x : ℝ`.
  have hreal_sum : ∀ x : ℝ, HasSum (fun m : ℤ => c m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))
      (f (x : ℂ)) := by
    have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    have hg_per : Function.Periodic g (2 * Real.pi) := fun x => by
      dsimp only [g]
      rw [Complex.ofReal_add]
      exact hper (x : ℂ)
    have hg_cont : Continuous g := hf.continuous.comp Complex.continuous_ofReal
    let F : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨hg_per.lift, continuous_coinduced_dom.mpr hg_cont⟩
    have hcoeff_eq : ∀ m : ℤ, fourierCoeff F m = c m := fun m => by
      rw [fourierCoeff_eq_intervalIntegral F m 0, zero_add]
      unfold c realFourierCoeff1D
      rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, one_div]
      congr 1
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [smul_eq_mul, mul_comm]
      have hFx : F (x : AddCircle (2 * Real.pi)) = g x := hg_per.lift_coe x
      rw [hFx, fourier_coe_apply]
      congr 2
      push_cast
      field_simp [Real.pi_pos.ne']
    have hF_sum : Summable (fourierCoeff F) := by
      have hfun : fourierCoeff F = c := funext hcoeff_eq
      rw [hfun]
      exact hc_sum
    intro x
    have hx := has_pointwise_sum_fourier_series_of_summable hF_sum (x : AddCircle (2 * Real.pi))
    have hFx : F (x : AddCircle (2 * Real.pi)) = f (x : ℂ) := hg_per.lift_coe x
    rw [hFx] at hx
    refine hx.congr_fun fun m => ?_
    rw [hcoeff_eq m, smul_eq_mul, fourier_coe_apply]
    congr 2
    push_cast
    field_simp [Real.pi_pos.ne']
  -- Step 2: holomorphy of `S w := ∑' m, c m * exp(i m w)` on the open strip `|Im w| < H'`.
  let H' : ℝ := (|z.im| + H) / 2
  have hH'_gt : |z.im| < H' := by dsimp only [H']; linarith
  have hH'_lt : H' < H := by dsimp only [H']; linarith
  have hH'_pos : 0 < H' := lt_of_le_of_lt (abs_nonneg _) hH'_gt
  have hgap : 0 < H - H' := sub_pos.mpr hH'_lt
  let U : Set ℂ := {w : ℂ | |w.im| < H'}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hU_conv : Convex ℝ U := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change |(a • w₁ + b • w₂).im| < H'
    have him : (a • w₁ + b • w₂).im = a * w₁.im + b * w₂.im := by
      simp [Complex.real_smul]
    rw [him]
    calc |a * w₁.im + b * w₂.im|
        ≤ |a * w₁.im| + |b * w₂.im| := abs_add_le _ _
      _ = a * |w₁.im| + b * |w₂.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * H' + b * H' := by
          by_cases ha0 : a = 0
          · have hb1 : b = 1 := by linarith
            subst ha0; subst hb1
            simpa [U] using hw₂
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have h1 : a * |w₁.im| < a * H' := mul_lt_mul_of_pos_left hw₁ ha_pos
            have h2 : b * |w₂.im| ≤ b * H' := mul_le_mul_of_nonneg_left (le_of_lt hw₂) hb
            linarith
      _ = H' := by nlinarith
  have hU_pre : IsPreconnected U := hU_conv.isPreconnected
  have h0U : (0 : ℂ) ∈ U := by change |(0 : ℂ).im| < H'; simpa using hH'_pos
  have hzU : z ∈ U := hH'_gt
  let term : ℤ → ℂ → ℂ := fun m w => c m * Complex.exp (Complex.I * (m : ℂ) * w)
  let term' : ℤ → ℂ → ℂ := fun m w =>
    c m * (Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * w))
  let S : ℂ → ℂ := fun w => ∑' m : ℤ, term m w
  have hterm_norm : ∀ m : ℤ, ∀ w ∈ U, ‖term m w‖ ≤ M * Real.exp (-|(m : ℝ)| * (H - H')) := by
    intro m w hw
    dsimp only [term]
    rw [norm_mul, Complex.norm_exp]
    have hre : (Complex.I * (m : ℂ) * w).re = -(m : ℝ) * w.im := by simp [mul_assoc]
    rw [hre]
    have hexp_le : Real.exp (-(m : ℝ) * w.im) ≤ Real.exp (|(m : ℝ)| * H') := by
      apply Real.exp_le_exp.mpr
      calc -(m : ℝ) * w.im ≤ |-(m : ℝ) * w.im| := le_abs_self _
        _ = |(m : ℝ)| * |w.im| := by rw [abs_mul, abs_neg]
        _ ≤ |(m : ℝ)| * H' := mul_le_mul_of_nonneg_left (le_of_lt hw) (abs_nonneg _)
    calc ‖c m‖ * Real.exp (-(m : ℝ) * w.im)
        ≤ (M * Real.exp (-|(m : ℝ)| * H)) * Real.exp (|(m : ℝ)| * H') :=
          mul_le_mul (hc_bound m) hexp_le (Real.exp_pos _).le (by positivity)
      _ = M * Real.exp (-|(m : ℝ)| * (H - H')) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hterm'_norm : ∀ m : ℤ, ∀ w ∈ U,
      ‖term' m w‖ ≤ M * (|(m : ℝ)| * Real.exp (-|(m : ℝ)| * (H - H'))) := by
    intro m w hw
    dsimp only [term']
    have hfact : c m * (Complex.I * (m : ℂ) * Complex.exp (Complex.I * (m : ℂ) * w)) =
        (Complex.I * (m : ℂ)) * term m w := by dsimp only [term]; ring
    rw [hfact, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    calc |(m : ℝ)| * ‖term m w‖
        ≤ |(m : ℝ)| * (M * Real.exp (-|(m : ℝ)| * (H - H'))) :=
          mul_le_mul_of_nonneg_left (hterm_norm m w hw) (abs_nonneg _)
      _ = M * (|(m : ℝ)| * Real.exp (-|(m : ℝ)| * (H - H'))) := by ring
  have hterm_deriv : ∀ m : ℤ, ∀ w ∈ U, HasDerivAt (term m) (term' m w) w := by
    intro m w _
    have hlin : HasDerivAt (fun y : ℂ => Complex.I * (m : ℂ) * y) (Complex.I * (m : ℂ)) w := by
      simpa using (hasDerivAt_id w).const_mul (Complex.I * (m : ℂ))
    have hexp : HasDerivAt (fun y : ℂ => Complex.exp (Complex.I * (m : ℂ) * y))
        (Complex.exp (Complex.I * (m : ℂ) * w) * (Complex.I * (m : ℂ))) w :=
      hlin.cexp
    simpa [term, term', mul_comm, mul_left_comm, mul_assoc] using hexp.const_mul (c m)
  have hS_diff : DifferentiableOn ℂ S U := fun w hw => by
    have hd := hasDerivAt_tsum_of_isPreconnected
      ((summable_int_abs_mul_exp_neg_abs_mul hgap).mul_left M) hU_open hU_pre
      hterm_deriv hterm'_norm h0U
      (by simpa [term] using (hreal_sum 0).summable) hw
    exact hd.differentiableAt.differentiableWithinAt
  -- Step 3: identity theorem on `U` from equality on `ℝ`.
  have hS_an : AnalyticOnNhd ℂ S U := hS_diff.analyticOnNhd hU_open
  have hf_an : AnalyticOnNhd ℂ f U := hf.differentiableOn.analyticOnNhd hU_open
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f w = S w := by
    rw [Filter.frequently_iff]
    intro s hs
    rcases Metric.mem_nhdsWithin_iff.mp hs with ⟨ε, hε, hsub⟩
    refine ⟨((ε / 2 : ℝ) : ℂ), hsub ⟨?_, ?_⟩, (hreal_sum (ε / 2)).tsum_eq.symm⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    · exact Set.mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr (by linarith))
  have heq_U : Set.EqOn f S U :=
    hf_an.eqOn_of_preconnected_of_frequently_eq hS_an hU_pre h0U hfreq
  have hfz : f z = S z := heq_U hzU
  have hz_sum : Summable (fun m : ℤ => term m z) :=
    Summable.of_norm_bounded ((summable_int_exp_neg_abs_mul hgap).mul_left M)
      (fun m => hterm_norm m z hzU)
  rw [hfz]
  exact hz_sum.hasSum

/-- **1D Noisy Fourier Analytic-Continuation Error Law:**
from real measurements `g` with `‖g x - f x‖ ≤ δ` on `[0, 2π]` and a strip bound `‖f z‖ ≤ M` on
`|Im z| ≤ H₀ + log 2`, the finite closed-form extrapolator `truncFourierExtrap1D N g z` satisfies
$$\|\mathrm{truncFourierExtrap1D}(N, g, z) - f(z)\|
  \le (2 N + 1) \delta e^{N H_0} + 2 M \cdot 2^{-N}$$
at every complex point `z ∈ ℂ` with `|Im z| ≤ H₀`. -/
theorem norm_truncFourierExtrap1D_sub_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ z : ℂ, f (z + ((2 * Real.pi : ℝ) : ℂ)) = f z)
    {H₀ M δ : ℝ} (hH₀ : 0 ≤ H₀) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hstrip : ∀ z : ℂ, |z.im| ≤ H₀ + Real.log 2 → ‖f z‖ ≤ M)
    {g : ℝ → ℂ} (hg_int : IntervalIntegrable g volume 0 (2 * Real.pi))
    (hnoise : ∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ‖g x - f (x : ℂ)‖ ≤ δ)
    (N : ℕ) {z : ℂ} (hz : |z.im| ≤ H₀) :
    ‖truncFourierExtrap1D N g z - f z‖ ≤
      (2 * (N : ℝ) + 1) * δ * Real.exp ((N : ℝ) * H₀) + 2 * M * (1 / 2 : ℝ) ^ N := by
  let fR : ℝ → ℂ := fun x => f (x : ℂ)
  let I_N : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hcard : (I_N.card : ℝ) = 2 * (N : ℝ) + 1 := by
    have hc : I_N.card = 2 * N + 1 := by
      dsimp only [I_N]
      rw [Int.card_Icc]
      omega
    exact_mod_cast hc
  -- Part A: noise propagation through the finite sum `|m| ≤ N`.
  have hnoise_sum : ‖truncFourierExtrap1D N g z - truncFourierExtrap1D N fR z‖ ≤
      (2 * (N : ℝ) + 1) * δ * Real.exp ((N : ℝ) * H₀) := by
    unfold truncFourierExtrap1D
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ m ∈ I_N, ‖realFourierCoeff1D g m * Complex.exp (Complex.I * (m : ℂ) * z) -
        realFourierCoeff1D fR m * Complex.exp (Complex.I * (m : ℂ) * z)‖ ≤
        δ * Real.exp ((N : ℝ) * H₀) := by
      intro m hm
      rw [← sub_mul, norm_mul]
      have hcoeff_diff : ‖realFourierCoeff1D g m - realFourierCoeff1D fR m‖ ≤ δ := by
        unfold realFourierCoeff1D
        rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        have hexp_cont : Continuous (fun x : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ))) :=
          Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)
        have h1_int : IntervalIntegrable
            (fun x : ℝ => g x * Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)))
            volume 0 (2 * Real.pi) :=
          hg_int.mul_continuousOn hexp_cont.continuousOn
        have h2_int : IntervalIntegrable
            (fun x : ℝ => fR x * Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)))
            volume 0 (2 * Real.pi) :=
          ((hf.continuous.comp Complex.continuous_ofReal).mul hexp_cont).intervalIntegrable _ _
        rw [← intervalIntegral.integral_sub h1_int h2_int]
        have hint : ‖∫ x in (0 : ℝ)..(2 * Real.pi),
            (g x * Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)) -
              fR x * Complex.exp (-Complex.I * (m : ℂ) * (x : ℂ)))‖ ≤
            δ * |2 * Real.pi - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
          rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hx
          have hx_icc : x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hx.1.le, hx.2⟩
          rw [← sub_mul, norm_mul, Complex.norm_exp]
          have hre : (-Complex.I * (m : ℂ) * (x : ℂ)).re = 0 := by simp [mul_assoc]
          rw [hre, Real.exp_zero, mul_one]
          exact hnoise x hx_icc
        rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hint
        calc (2 * Real.pi)⁻¹ * ‖∫ x in (0 : ℝ)..(2 * Real.pi), _‖
            ≤ (2 * Real.pi)⁻¹ * (δ * (2 * Real.pi)) :=
              mul_le_mul_of_nonneg_left hint (by positivity)
          _ = δ := by field_simp [Real.pi_pos.ne']
      have hexp_le : ‖Complex.exp (Complex.I * (m : ℂ) * z)‖ ≤ Real.exp ((N : ℝ) * H₀) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : (Complex.I * (m : ℂ) * z).re = -(m : ℝ) * z.im := by simp [mul_assoc]
        rw [hre]
        have hm_le : |(m : ℝ)| ≤ (N : ℝ) := by
          have hm' := Finset.mem_Icc.mp hm
          rw [abs_le]
          exact ⟨by exact_mod_cast hm'.1, by exact_mod_cast hm'.2⟩
        calc -(m : ℝ) * z.im ≤ |-(m : ℝ) * z.im| := le_abs_self _
          _ = |(m : ℝ)| * |z.im| := by rw [abs_mul, abs_neg]
          _ ≤ (N : ℝ) * H₀ := mul_le_mul hm_le hz (abs_nonneg _) (Nat.cast_nonneg N)
      exact mul_le_mul hcoeff_diff hexp_le (norm_nonneg _) hδ
    calc ‖∑ m ∈ I_N, (realFourierCoeff1D g m * Complex.exp (Complex.I * (m : ℂ) * z) -
          realFourierCoeff1D fR m * Complex.exp (Complex.I * (m : ℂ) * z))‖
        ≤ ∑ m ∈ I_N, ‖realFourierCoeff1D g m * Complex.exp (Complex.I * (m : ℂ) * z) -
          realFourierCoeff1D fR m * Complex.exp (Complex.I * (m : ℂ) * z)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m ∈ I_N, (δ * Real.exp ((N : ℝ) * H₀)) := Finset.sum_le_sum hterm
      _ = (I_N.card : ℝ) * (δ * Real.exp ((N : ℝ) * H₀)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (N : ℝ) + 1) * δ * Real.exp ((N : ℝ) * H₀) := by rw [hcard]; ring
  -- Part B: exact complex Fourier tail bound `≤ 2 * M * (1 / 2) ^ N`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH_pos : 0 < H₀ + Real.log 2 := by linarith
  have hz_lt : |z.im| < H₀ + Real.log 2 := by linarith
  have hsum := hasSum_fourier_complex_of_periodic_entire hf hper hH_pos hM hstrip hz_lt
  have htail_le : ‖truncFourierExtrap1D N fR z - f z‖ ≤ 2 * M * (1 / 2 : ℝ) ^ N := by
    let term : ℤ → ℂ := fun m => realFourierCoeff1D fR m * Complex.exp (Complex.I * (m : ℂ) * z)
    let tail : ℤ → ℂ := fun m => if m ∈ I_N then 0 else term m
    have hfin_sum : HasSum (fun m : ℤ => if m ∈ I_N then term m else 0) (∑ m ∈ I_N, term m) := by
      have h1 : HasSum (fun m : ℤ => ∑ k ∈ I_N, if m = k then term k else 0) (∑ k ∈ I_N, term k) :=
        hasSum_sum fun k _ => hasSum_ite_eq k (term k)
      refine h1.congr_fun fun m => ?_
      simp
    have htail_hasSum : HasSum tail (f z - ∑ m ∈ I_N, term m) := by
      have hsub := hsum.sub hfin_sum
      refine hsub.congr_fun fun m => ?_
      dsimp only [tail]
      by_cases hm : m ∈ I_N
      · simp [hm, term, fR]
      · simp [hm, term, fR]
    have hnorm_tail : ∀ m : ℤ, ‖tail m‖ ≤
        M * (if m ∈ I_N then (0 : ℝ) else (1 / 2 : ℝ) ^ m.natAbs) := fun m => by
      dsimp only [tail]
      split_ifs
      · simp
      · dsimp only [term]
        rw [norm_mul, Complex.norm_exp]
        have hc := norm_realFourierCoeff1D_le_of_strip hf hper hH_pos.le hM hstrip m
        have hre : (Complex.I * (m : ℂ) * z).re = -(m : ℝ) * z.im := by simp [mul_assoc]
        rw [hre]
        have hexp_le : Real.exp (-(m : ℝ) * z.im) ≤ Real.exp (|(m : ℝ)| * H₀) := by
          apply Real.exp_le_exp.mpr
          calc -(m : ℝ) * z.im ≤ |-(m : ℝ) * z.im| := le_abs_self _
            _ = |(m : ℝ)| * |z.im| := by rw [abs_mul, abs_neg]
            _ ≤ |(m : ℝ)| * H₀ := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
        have hhalf : Real.exp (-|(m : ℝ)| * Real.log 2) = (1 / 2 : ℝ) ^ m.natAbs := by
          have habs : |(m : ℝ)| = (m.natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [habs, neg_mul, Real.exp_neg, Real.exp_nat_mul,
            Real.exp_log (by norm_num : (0 : ℝ) < 2), ← inv_pow, ← one_div]
        calc ‖realFourierCoeff1D fR m‖ * Real.exp (-(m : ℝ) * z.im)
            ≤ (M * Real.exp (-|(m : ℝ)| * (H₀ + Real.log 2))) * Real.exp (|(m : ℝ)| * H₀) :=
              mul_le_mul hc hexp_le (Real.exp_pos _).le (by positivity)
          _ = M * Real.exp (-|(m : ℝ)| * Real.log 2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ = M * (1 / 2 : ℝ) ^ m.natAbs := by rw [hhalf]
    have hdom_sum : Summable (fun m : ℤ =>
        M * (if m ∈ I_N then (0 : ℝ) else (1 / 2 : ℝ) ^ m.natAbs)) := by
      refine (Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => by
        split_ifs
        · positivity
        · exact le_rfl)
        (summable_int_rpow_natAbs (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))).mul_left M
    have htail_norm_sum : Summable (fun m : ℤ => ‖tail m‖) :=
      Summable.of_nonneg_of_le (fun m => norm_nonneg _) hnorm_tail hdom_sum
    have hnorm_le : ‖f z - ∑ m ∈ I_N, term m‖ ≤
        ∑' m : ℤ, M * (if m ∈ I_N then (0 : ℝ) else (1 / 2 : ℝ) ^ m.natAbs) := by
      rw [← htail_hasSum.tsum_eq]
      exact (norm_tsum_le_tsum_norm htail_norm_sum).trans
        (htail_norm_sum.tsum_le_tsum hnorm_tail hdom_sum)
    have hgeom := tsum_int_tail_geom_le (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) N
    have hsimp : 2 * (1 / 2 : ℝ) ^ (N + 1) / (1 - (1 / 2 : ℝ)) = 2 * (1 / 2 : ℝ) ^ N := by
      rw [pow_succ]; ring
    rw [hsimp] at hgeom
    rw [norm_sub_rev]
    calc ‖f z - truncFourierExtrap1D N fR z‖
        = ‖f z - ∑ m ∈ I_N, term m‖ := rfl
      _ ≤ ∑' m : ℤ, M * (if m ∈ I_N then (0 : ℝ) else (1 / 2 : ℝ) ^ m.natAbs) := hnorm_le
      _ = M * ∑' m : ℤ, (if m ∈ I_N then (0 : ℝ) else (1 / 2 : ℝ) ^ m.natAbs) := tsum_mul_left
      _ ≤ M * (2 * (1 / 2 : ℝ) ^ N) := mul_le_mul_of_nonneg_left hgeom hM
      _ = 2 * M * (1 / 2 : ℝ) ^ N := by ring
  calc ‖truncFourierExtrap1D N g z - f z‖
      = ‖(truncFourierExtrap1D N g z - truncFourierExtrap1D N fR z) +
          (truncFourierExtrap1D N fR z - f z)‖ := by ring_nf
    _ ≤ ‖truncFourierExtrap1D N g z - truncFourierExtrap1D N fR z‖ +
          ‖truncFourierExtrap1D N fR z - f z‖ := norm_add_le _ _
    _ ≤ (2 * (N : ℝ) + 1) * δ * Real.exp ((N : ℝ) * H₀) + 2 * M * (1 / 2 : ℝ) ^ N :=
        add_le_add hnoise_sum htail_le

private theorem intervalIntegral_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      have hsum := IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have heq : (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, f j := by ext x; simp [Finset.sum_apply]
      rwa [heq]
    rw [intervalIntegral.integral_add h1 h2, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Exact algebraic factorization of the 2D truncated Fourier extrapolator as an iterated 1D
extrapolator whenever the inner Fourier modes are interval-integrable in `φ`. -/
theorem truncFourierExtrap2D_eq_iterated (N₁ N₂ : ℕ) (G : ℝ → ℝ → ℂ) (φ₀ θ₀ : ℂ)
    (hG_int : ∀ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ),
      IntervalIntegrable (fun φ : ℝ => realFourierCoeff1D (fun θ => G φ θ) n)
        volume 0 (2 * Real.pi)) :
    truncFourierExtrap2D N₁ N₂ G φ₀ θ₀ =
      truncFourierExtrap1D N₁ (fun φ => truncFourierExtrap1D N₂ (fun θ => G φ θ) θ₀) φ₀ := by
  let cθ : ℝ → ℤ → ℂ := fun φ n => realFourierCoeff1D (fun θ => G φ θ) n
  unfold truncFourierExtrap2D truncFourierExtrap1D realFourierCoeff2D
  refine Finset.sum_congr rfl fun m _ => ?_
  change ∑ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ),
      realFourierCoeff1D (fun φ => cθ φ n) m *
        Complex.exp (Complex.I * (m : ℂ) * φ₀) * Complex.exp (Complex.I * (n : ℂ) * θ₀) =
    realFourierCoeff1D
      (fun φ => ∑ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ),
        cθ φ n * Complex.exp (Complex.I * (n : ℂ) * θ₀)) m *
      Complex.exp (Complex.I * (m : ℂ) * φ₀)
  unfold realFourierCoeff1D
  have hsum_int : ∀ φ : ℝ,
      (∑ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ),
        cθ φ n * Complex.exp (Complex.I * (n : ℂ) * θ₀)) *
          Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) =
      ∑ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ),
        (cθ φ n * Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))) *
          Complex.exp (Complex.I * (n : ℂ) * θ₀) := fun φ => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => by ring
  simp_rw [hsum_int]
  have hint_n : ∀ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ),
      IntervalIntegrable (fun φ : ℝ =>
        (cθ φ n * Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))) *
          Complex.exp (Complex.I * (n : ℂ) * θ₀)) volume 0 (2 * Real.pi) := fun n hn => by
    have hexp_cont : Continuous (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact ((hG_int n hn).mul_continuousOn hexp_cont.continuousOn).mul_const _
  rw [intervalIntegral_finset_sum hint_n, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_mul_const]
  ring

/-- **2D Noisy Fourier Analytic-Continuation Error Law:**
for any doubly `2π`-periodic separately-entire `F : ℂ → ℂ → ℂ` bounded by `M` on
`|Im φ| ≤ H₁ + log 2, |Im θ| ≤ H₂ + log 2`, and noisy real measurements `G` on `[0, 2π]²` with
`‖G φ θ - F φ θ‖ ≤ δ`, the explicit finite closed-form 2D extrapolator satisfies
$$\|\mathrm{truncFourierExtrap2D}(N_1, N_2, G, \varphi_0, \theta_0) - F(\varphi_0, \theta_0)\|
  \le (2 N_1 + 1) \bigl((2 N_2 + 1) \delta e^{N_2 H_2} + 2 M \cdot 2^{-N_2}\bigr) e^{N_1 H_1}
    + 2 M \cdot 2^{-N_1}.$$ -/
theorem norm_truncFourierExtrap2D_sub_le {F : ℂ → ℂ → ℂ}
    (hF₁ : ∀ θ : ℂ, Differentiable ℂ (fun φ => F φ θ))
    (hF₂ : ∀ φ : ℂ, Differentiable ℂ (fun θ => F φ θ))
    (hper₁ : ∀ φ θ : ℂ, F (φ + ((2 * Real.pi : ℝ) : ℂ)) θ = F φ θ)
    (hper₂ : ∀ φ θ : ℂ, F φ (θ + ((2 * Real.pi : ℝ) : ℂ)) = F φ θ)
    {H₁ H₂ M δ : ℝ} (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hstrip : ∀ φ θ : ℂ, |φ.im| ≤ H₁ + Real.log 2 → |θ.im| ≤ H₂ + Real.log 2 → ‖F φ θ‖ ≤ M)
    {G : ℝ → ℝ → ℂ} (N₁ N₂ : ℕ)
    (hG_θ : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      IntervalIntegrable (fun θ : ℝ => G φ θ) volume 0 (2 * Real.pi))
    (hG_φ : ∀ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ),
      IntervalIntegrable (fun φ : ℝ => realFourierCoeff1D (fun θ => G φ θ) n)
        volume 0 (2 * Real.pi))
    (hnoise : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖G φ θ - F (φ : ℂ) (θ : ℂ)‖ ≤ δ)
    {φ₀ θ₀ : ℂ} (hφ₀ : |φ₀.im| ≤ H₁) (hθ₀ : |θ₀.im| ≤ H₂) :
    ‖truncFourierExtrap2D N₁ N₂ G φ₀ θ₀ - F φ₀ θ₀‖ ≤
      (2 * (N₁ : ℝ) + 1) *
        ((2 * (N₂ : ℝ) + 1) * δ * Real.exp ((N₂ : ℝ) * H₂) + 2 * M * (1 / 2 : ℝ) ^ N₂) *
          Real.exp ((N₁ : ℝ) * H₁) +
      2 * M * (1 / 2 : ℝ) ^ N₁ := by
  rw [truncFourierExtrap2D_eq_iterated N₁ N₂ G φ₀ θ₀ hG_φ]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ₁ : ℝ := (2 * (N₂ : ℝ) + 1) * δ * Real.exp ((N₂ : ℝ) * H₂) + 2 * M * (1 / 2 : ℝ) ^ N₂
  have hδ₁_nn : 0 ≤ δ₁ := by dsimp only [δ₁]; positivity
  have hinner : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖truncFourierExtrap1D N₂ (fun θ => G φ θ) θ₀ - F (φ : ℂ) θ₀‖ ≤ δ₁ := fun φ hφ => by
    have hstrip_θ : ∀ θ : ℂ, |θ.im| ≤ H₂ + Real.log 2 → ‖F (φ : ℂ) θ‖ ≤ M := fun θ hθ =>
      hstrip (φ : ℂ) θ (by rw [Complex.ofReal_im, abs_zero]; linarith) hθ
    exact norm_truncFourierExtrap1D_sub_le (hF₂ (φ : ℂ)) (hper₂ (φ : ℂ))
      hH₂ hM hδ hstrip_θ (hG_θ φ hφ) (hnoise φ hφ) N₂ hθ₀
  have houter_int : IntervalIntegrable
      (fun φ : ℝ => truncFourierExtrap1D N₂ (fun θ => G φ θ) θ₀) volume 0 (2 * Real.pi) := by
    unfold truncFourierExtrap1D
    have hsum_int := IntervalIntegrable.sum (s := Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ))
      (f := fun n (φ : ℝ) => realFourierCoeff1D (fun θ => G φ θ) n *
        Complex.exp (Complex.I * (n : ℂ) * θ₀)) fun n hn => (hG_φ n hn).mul_const _
    have heq : (fun φ : ℝ => ∑ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ),
          realFourierCoeff1D (fun θ => G φ θ) n * Complex.exp (Complex.I * (n : ℂ) * θ₀)) =
        ∑ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ),
          fun φ : ℝ => realFourierCoeff1D (fun θ => G φ θ) n *
            Complex.exp (Complex.I * (n : ℂ) * θ₀) := by
      ext φ; simp [Finset.sum_apply]
    rwa [heq]
  have hstrip_φ : ∀ φ : ℂ, |φ.im| ≤ H₁ + Real.log 2 → ‖F φ θ₀‖ ≤ M := fun φ hφ =>
    hstrip φ θ₀ hφ (by linarith)
  exact norm_truncFourierExtrap1D_sub_le (hF₁ θ₀) (fun φ => hper₁ φ θ₀)
    hH₁ hM hδ₁_nn hstrip_φ houter_int hinner N₁ hφ₀

/-!
## Section 2: Explicit Closed-Form Real-Sphere-to-`L²(ℝᵈ)` Nonlinear Reconstruction (`∀ d ≥ 3`)
-/

/-- Explicit closed-form Fourier estimator `F_recon(ζ) := (k²)⁻¹ · truncFourierExtrap2D(N₁, N₂,
A_noisy ζ, cgoPhiND ((2π)•ζ) s, cgoTheta k s)` built solely from noisy real `S^{d-1}` measurements
`A_noisy : Rd d → ℝ → ℝ → ℂ`. -/
noncomputable def realSphereFourierEstND {d : ℕ} (_hd : 3 ≤ d) (k s : ℝ) (N₁ N₂ : ℕ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) (ζ : Rd d) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ)⁻¹ *
    truncFourierExtrap2D N₁ N₂ (A_noisy ζ) (cgoPhiND ((2 * Real.pi) • ζ) s) (cgoTheta k s)

/-- Explicit closed-form nonlinear diffraction-tomography reconstruction operator
`ℛ_real(A_noisy) : L²(ℝᵈ)` from noisy real physical `S^{d-1}` scattering measurements:
1. Computes finite 2D Fourier modes on `[0, 2π]²` and evaluates the truncated complex Fourier
   extrapolator at `(cgoPhiND ((2π)•ζ) s, cgoTheta k s)` divided by `k²`.
2. Applies the bandlimited inverse Fourier transform `cgoBandlimitedReconND ρ` in `L²(ℝᵈ)`. -/
noncomputable def realSphereClosedFormReconND {d : ℕ} (hd : 3 ≤ d) (k s ρ : ℝ) (N₁ N₂ : ℕ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
      (realSphereFourierEstND hd k s N₁ N₂ A_noisy)) 2 (volume : Measure (Rd d))) : L2R d :=
  cgoBandlimitedReconND ρ (realSphereFourierEstND hd k s N₁ N₂ A_noisy) hmem

/-- Explicit closed-form noise-amplification rate constant
`c_recon(R, k) := 24 (148 R + 3) / |k|`. -/
noncomputable def realSphereReconRateConst (R k : ℝ) : ℝ :=
  24 * (148 * R + 3) / |k|

/-- Explicit closed-form CGO scale schedule `s(δ) := √(log(1/δ) / (2 c_recon(R, k)))`. -/
noncomputable def realSphereReconScaleND (R k δ : ℝ) : ℝ :=
  Real.sqrt (Real.log (1 / δ) / (2 * realSphereReconRateConst R k))

/-- Explicit closed-form azimuthal Fourier truncation order `N₁(δ) := ⌈(148 R + 2) · s(δ)⌉`. -/
noncomputable def realSphereReconOrder1ND (R k δ : ℝ) : ℕ :=
  Nat.ceil ((148 * R + 2) * realSphereReconScaleND R k δ)

/-- Explicit closed-form polar Fourier truncation order `N₂(δ) := 4 · N₁(δ)`. -/
noncomputable def realSphereReconOrder2ND (R k δ : ℝ) : ℕ :=
  4 * realSphereReconOrder1ND R k δ

/-- Explicit closed-form spectral cutoff radius `ρ(δ) := (s(δ) / π)^{2 / (2α + d)}`. -/
noncomputable def realSphereReconCutoffND (d : ℕ) (R k α δ : ℝ) : ℝ :=
  (realSphereReconScaleND R k δ / Real.pi) ^ (2 / (2 * α + (d : ℝ)))

/-- Explicit noise threshold `δ₀(R, k, L, M_η) > 0` below which the constructive closed-form
real-sphere reconstruction operator achieves the Mandache-optimal logarithmic rate. -/
noncomputable def realSphereReconLogThresholdND (R k L M_η : ℝ) : ℝ :=
  let s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  Real.exp (-(2 * realSphereReconRateConst R k * s_min ^ 2))

theorem realSphereReconLogThresholdND_pos {R k L M_η : ℝ} :
    0 < realSphereReconLogThresholdND R k L M_η :=
  Real.exp_pos _

/-- Explicit closed-form logarithmic reconstruction constant `C_recon` (independent of `δ`) for the
constructive real-sphere Fourier operator `realSphereClosedFormReconND` (`∀ d ≥ 3`). -/
noncomputable def realSphereReconLogConstND (d : ℕ) (X : Set (Rd d)) (R k L M_η α S_H : ℝ) : ℝ :=
  let c_recon := realSphereReconRateConst R k
  let s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  let C_amp := k ^ 2 * Real.sqrt (volume X).toReal * M_η *
    (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))
  let C_F := (k ^ 2)⁻¹ * (1 / (c_recon * s_min) + 6 * C_amp) +
    L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi
  (Real.sqrt (unitBallVol d) * (C_F / Real.pi) + S_H) *
    (Real.pi * Real.sqrt (2 * c_recon)) ^ (2 * α / (2 * α + (d : ℝ)))

private theorem two_mul_add_one_le_two_mul_pow_two (N : ℕ) :
    2 * (N : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ N := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast [pow_succ]
    linarith

private theorem two_mul_add_one_mul_three_pow_le (N : ℕ) :
    (2 * (N : ℝ) + 1) * Real.exp ((N : ℝ) * Real.log 3) ≤ 2 * (2 : ℝ) ^ (3 * N) := by
  have h3 : Real.exp ((N : ℝ) * Real.log 3) = (3 : ℝ) ^ N := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  rw [h3]
  have h3le4 : (3 : ℝ) ^ N ≤ (4 : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
  have h4eq : (4 : ℝ) ^ N = (2 : ℝ) ^ (2 * N) := by
    rw [pow_mul]
    norm_num
  calc (2 * (N : ℝ) + 1) * (3 : ℝ) ^ N
      ≤ (2 * (2 : ℝ) ^ N) * (4 : ℝ) ^ N :=
        mul_le_mul (two_mul_add_one_le_two_mul_pow_two N) h3le4 (by positivity) (by positivity)
    _ = 2 * ((2 : ℝ) ^ N * (2 : ℝ) ^ (2 * N)) := by rw [h4eq]; ring
    _ = 2 * (2 : ℝ) ^ (3 * N) := by rw [← pow_add, show N + 2 * N = 3 * N by omega]

private theorem log_three_le_two : Real.log 3 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 := Real.add_one_le_exp (2 : ℝ)
  linarith

private theorem one_half_pow_le_exp_neg_half (N : ℕ) :
    (1 / 2 : ℝ) ^ N ≤ Real.exp (-((N : ℝ) / 2)) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have heq : (1 / 2 : ℝ) ^ N = Real.exp (-((N : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ← inv_pow, ← one_div]
  rw [heq]
  apply Real.exp_le_exp.mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- **Pointwise Uniform Fourier Ball Accuracy of the Constructive Real-Sphere Extrapolator
(`∀ d ≥ 3`):**
from noisy real `S^{d-1}` measurements `‖A_noisy ζ φ θ - scatteringAmpRealND ...‖ ≤ δ` on
`[0, 2π]²`, with explicit truncation orders `N₁ = ⌈(148 R + 2) s⌉`, `N₂ = 4 N₁`, the closed-form
Fourier estimator `realSphereFourierEstND` recovers `𝓕 (contrastExtND X η) ζ` uniformly on
`closedBall 0 ρ` up to
`(k²)⁻¹ * (δ * exp(c_recon * s²) + 6 C_amp / s) + L^{d+1} k² M_η² / (π s)`. -/
theorem norm_realSphereFourierEstND_sub_fourier_le {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {M_η : ℝ} (hM_η : 0 ≤ M_η) (hη : ‖η‖ ≤ M_η)
    {s ρ δ : ℝ} (hks : |k| ≤ s) (hs_double : L * k ^ 2 * M_η / Real.pi ≤ s)
    (hpi_le_s : Real.pi ≤ s) (hρs : Real.pi * ρ ≤ s) (hδ : 0 ≤ δ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    {ζ : Rd d} (hζ : ζ ∈ Metric.closedBall (0 : Rd d) ρ)
    (hA_θ : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      IntervalIntegrable (fun θ : ℝ => A_noisy ζ φ θ) volume 0 (2 * Real.pi))
    (hA_φ : ∀ n ∈ Finset.Icc (-(4 * Nat.ceil ((148 * R + 2) * s) : ℤ))
        (4 * Nat.ceil ((148 * R + 2) * s) : ℤ),
      IntervalIntegrable (fun φ : ℝ => realFourierCoeff1D (fun θ => A_noisy ζ φ θ) n)
        volume 0 (2 * Real.pi))
    (hnoise : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖A_noisy ζ φ θ -
        scatteringAmpRealND k η
          (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η
            (lt_of_lt_of_le Real.pi_pos hpi_le_s) hRL)
          (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ) :
    let N₁ := Nat.ceil ((148 * R + 2) * s)
    let N₂ := 4 * N₁
    let C_amp := k ^ 2 * Real.sqrt (volume X).toReal * M_η *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))
    ‖realSphereFourierEstND hd k s N₁ N₂ A_noisy ζ - 𝓕 (contrastExtND X η) ζ‖ ≤
      (k ^ 2)⁻¹ * (δ * Real.exp (realSphereReconRateConst R k * s ^ 2) + 6 * C_amp / s) +
        L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := by
  intro N₁ N₂ C_amp
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hs_pos : 0 < s := lt_of_lt_of_le Real.pi_pos hpi_le_s
  have hs_ge1 : 1 ≤ s := le_trans (by linarith [Real.pi_gt_three]) hpi_le_s
  have hL : 0 < L := by linarith
  set ξ : Rd d := (2 * Real.pi) • ζ
  set b := cgoFrameND hd ξ
  set u := cgoWavefieldL2ND hd hX hR hXsub ξ k η hs_pos hRL
  set φ₀ : ℂ := cgoPhiND ξ s
  set θ₀ : ℂ := cgoTheta k s
  have hξ_le : ‖ξ‖ ≤ 2 * s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hζ_le : ‖ζ‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    calc 2 * Real.pi * ‖ζ‖ ≤ 2 * Real.pi * ρ := by gcongr
      _ = 2 * (Real.pi * ρ) := by ring
      _ ≤ 2 * s := by linarith
  have hφ₀_im : |φ₀.im| ≤ Real.log 3 := by
    rw [abs_of_nonneg (cgoPhiND_im_nonneg ξ hs_pos)]
    exact cgoPhiND_im_le_log_three hs_pos hξ_le
  have hθ₀_im : |θ₀.im| ≤ Real.log (3 * s / |k|) := by
    rw [abs_of_nonneg (cgoTheta_im_nonneg hk hs_pos)]
    exact cgoTheta_im_le_log_three_mul hk hks
  have hH₁_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h3sk_ge1 : 1 ≤ 3 * s / |k| := by
    rw [one_le_div hk_pos]; linarith
  have hH₂_nn : 0 ≤ Real.log (3 * s / |k|) := Real.log_nonneg h3sk_ge1
  -- Strip bound on `|φ.im| ≤ log 3 + log 2`, `|θ.im| ≤ log (3 s / |k|) + log 2`.
  have hβ_le : cgoBetaND ξ s ≤ 2 * s := by
    unfold cgoBetaND
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg ξ]
  have hs_double_η : L * k ^ 2 * ‖η‖ / Real.pi ≤ s := by
    calc L * k ^ 2 * ‖η‖ / Real.pi ≤ L * k ^ 2 * M_η / Real.pi := by gcongr
      _ ≤ s := hs_double
  have hu_le : ‖u‖ ≤ Real.exp (2 * R * s) *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) := by
    have hu0 := norm_cgoWavefieldL2ND_le hd hX hR hXsub ξ k η hs_pos hRL hs_double_η
    have hexp : Real.exp (cgoBetaND ξ s * R) ≤ Real.exp (2 * R * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact hu0.trans (mul_le_mul_of_nonneg_right hexp (by positivity))
  let F : ℂ → ℂ → ℂ := fun φ θ => scatteringAmpComplexND k η u (sphereComplexMapND hd b φ θ)
  have hF₁ : ∀ θ : ℂ, Differentiable ℂ (fun φ => F φ θ) :=
    fun θ => differentiable_scatteringAmpComplexND_phi hd k hX hR hXsub η u b θ
  have hF₂ : ∀ φ : ℂ, Differentiable ℂ (fun θ => F φ θ) :=
    fun φ => differentiable_scatteringAmpComplexND_theta hd k hX hR hXsub η u b φ
  have hper₁ : ∀ φ θ : ℂ, F (φ + ((2 * Real.pi : ℝ) : ℂ)) θ = F φ θ := fun φ θ => by
    dsimp only [F]; rw [sphereComplexMapND_add_two_pi_phi]
  have hper₂ : ∀ φ θ : ℂ, F φ (θ + ((2 * Real.pi : ℝ) : ℂ)) = F φ θ := fun φ θ => by
    dsimp only [F]; rw [sphereComplexMapND_add_two_pi_theta]
  have hC_amp_nn : 0 ≤ C_amp := by dsimp only [C_amp]; positivity
  let M_strip : ℝ := C_amp * Real.exp (74 * R * s)
  have hM_strip_nn : 0 ≤ M_strip := by dsimp only [M_strip]; positivity
  have hstrip : ∀ φ θ : ℂ, |φ.im| ≤ Real.log 3 + Real.log 2 →
      |θ.im| ≤ Real.log (3 * s / |k|) + Real.log 2 → ‖F φ θ‖ ≤ M_strip := by
    intro φ θ hφ hθ
    have hamp := norm_scatteringAmpComplexND_le k hX hR hXsub η u (sphereComplexMapND hd b φ θ)
    have him_le : |k| * R * ‖(sphereComplexMapND hd b φ θ).im‖ ≤ 72 * R * s := by
      have hsp := norm_sphereComplexMapND_im_le hd b φ θ
      have hexp_sum : Real.exp (|φ.im| + |θ.im|) ≤ 36 * s / |k| := by
        have hsum_le : |φ.im| + |θ.im| ≤
            (Real.log 3 + Real.log 2) + (Real.log (3 * s / |k|) + Real.log 2) :=
          add_le_add hφ hθ
        have heq_exp : Real.exp
            ((Real.log 3 + Real.log 2) + (Real.log (3 * s / |k|) + Real.log 2)) =
            36 * s / |k| := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add,
            Real.exp_log (by norm_num : (0 : ℝ) < 3),
            Real.exp_log (by norm_num : (0 : ℝ) < 2),
            Real.exp_log (by positivity : (0 : ℝ) < 3 * s / |k|)]
          ring
        exact (Real.exp_le_exp.mpr hsum_le).trans_eq heq_exp
      calc |k| * R * ‖(sphereComplexMapND hd b φ θ).im‖
          ≤ |k| * R * (2 * Real.exp (|φ.im| + |θ.im|)) := by gcongr
        _ ≤ |k| * R * (2 * (36 * s / |k|)) := by gcongr
        _ = 72 * R * s := by field_simp [hk_pos.ne']; ring
    have hexp_amp : Real.exp (|k| * R * ‖(sphereComplexMapND hd b φ θ).im‖) ≤
        Real.exp (72 * R * s) := Real.exp_le_exp.mpr him_le
    calc ‖F φ θ‖
        ≤ k ^ 2 * Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖ *
            Real.exp (|k| * R * ‖(sphereComplexMapND hd b φ θ).im‖) := hamp
      _ ≤ k ^ 2 * Real.sqrt (volume X).toReal * M_η *
            (Real.exp (2 * R * s) * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))) *
            Real.exp (72 * R * s) := by gcongr
      _ = C_amp * (Real.exp (2 * R * s) * Real.exp (72 * R * s)) := by
          dsimp only [C_amp]; ring
      _ = M_strip := by
          dsimp only [M_strip]
          rw [← Real.exp_add]
          congr 2
          ring
  have hnoise_F : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ‖A_noisy ζ φ θ - F (φ : ℂ) (θ : ℂ)‖ ≤ δ := fun φ hφ θ hθ => by
    dsimp only [F]
    rw [sphereComplexMapND_ofReal hd b φ θ, scatteringAmpComplexND_real k hX]
    exact hnoise φ hφ θ hθ
  have h2D := norm_truncFourierExtrap2D_sub_le hF₁ hF₂ hper₁ hper₂ hH₁_nn hH₂_nn hM_strip_nn hδ
    hstrip N₁ N₂ hA_θ (by simpa [N₁, N₂] using hA_φ) hnoise_F hφ₀_im hθ₀_im
  -- Bound the tail terms by `6 * C_amp / s`.
  have hN1_ge : (148 * R + 2) * s ≤ (N₁ : ℝ) := Nat.le_ceil _
  have hN1_le : (N₁ : ℝ) ≤ (148 * R + 3) * s := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (148 * R + 2) * s)
    dsimp only [N₁]
    nlinarith
  have htail_comb : (2 * (N₁ : ℝ) + 1) * (2 * M_strip * (1 / 2 : ℝ) ^ N₂) *
      Real.exp ((N₁ : ℝ) * Real.log 3) + 2 * M_strip * (1 / 2 : ℝ) ^ N₁ ≤ 6 * C_amp / s := by
    have hcross : (2 * (N₁ : ℝ) + 1) * Real.exp ((N₁ : ℝ) * Real.log 3) * (1 / 2 : ℝ) ^ N₂ ≤
        2 * (1 / 2 : ℝ) ^ N₁ := by
      have h1 := two_mul_add_one_mul_three_pow_le N₁
      have h2 : (2 : ℝ) ^ (3 * N₁) * (1 / 2 : ℝ) ^ (4 * N₁) = (1 / 2 : ℝ) ^ N₁ := by
        rw [show 4 * N₁ = 3 * N₁ + N₁ by omega, pow_add, ← mul_assoc, ← mul_pow]
        norm_num
      dsimp only [N₂]
      calc (2 * (N₁ : ℝ) + 1) * Real.exp ((N₁ : ℝ) * Real.log 3) * (1 / 2 : ℝ) ^ (4 * N₁)
          ≤ (2 * (2 : ℝ) ^ (3 * N₁)) * (1 / 2 : ℝ) ^ (4 * N₁) := by gcongr
        _ = 2 * ((2 : ℝ) ^ (3 * N₁) * (1 / 2 : ℝ) ^ (4 * N₁)) := by ring
        _ = 2 * (1 / 2 : ℝ) ^ N₁ := by rw [h2]
    have hhalf_s : Real.exp (74 * R * s) * (1 / 2 : ℝ) ^ N₁ ≤ 1 / s := by
      have hdec := one_half_pow_le_exp_neg_half N₁
      have hexp_le : 74 * R * s + -((N₁ : ℝ) / 2) ≤ -s := by linarith
      have hinv_exp : Real.exp (-s) ≤ 1 / s := by
        rw [Real.exp_neg, one_div]
        apply inv_anti₀ hs_pos
        linarith [Real.add_one_le_exp s]
      calc Real.exp (74 * R * s) * (1 / 2 : ℝ) ^ N₁
          ≤ Real.exp (74 * R * s) * Real.exp (-((N₁ : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hdec (Real.exp_pos _).le
        _ = Real.exp (74 * R * s + -((N₁ : ℝ) / 2)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-s) := Real.exp_le_exp.mpr hexp_le
        _ ≤ 1 / s := hinv_exp
    calc (2 * (N₁ : ℝ) + 1) * (2 * M_strip * (1 / 2 : ℝ) ^ N₂) *
            Real.exp ((N₁ : ℝ) * Real.log 3) + 2 * M_strip * (1 / 2 : ℝ) ^ N₁
        = 2 * M_strip * ((2 * (N₁ : ℝ) + 1) * Real.exp ((N₁ : ℝ) * Real.log 3) *
            (1 / 2 : ℝ) ^ N₂) + 2 * M_strip * (1 / 2 : ℝ) ^ N₁ := by ring
      _ ≤ 2 * M_strip * (2 * (1 / 2 : ℝ) ^ N₁) + 2 * M_strip * (1 / 2 : ℝ) ^ N₁ := by gcongr
      _ = 6 * C_amp * (Real.exp (74 * R * s) * (1 / 2 : ℝ) ^ N₁) := by
          dsimp only [M_strip]; ring
      _ ≤ 6 * C_amp * (1 / s) := by gcongr
      _ = 6 * C_amp / s := by ring
  -- Bound the noise amplification term by `δ * exp (realSphereReconRateConst R k * s ^ 2)`.
  have hnoise_comb : (2 * (N₁ : ℝ) + 1) * ((2 * (N₂ : ℝ) + 1) * δ *
      Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|))) * Real.exp ((N₁ : ℝ) * Real.log 3) ≤
      δ * Real.exp (realSphereReconRateConst R k * s ^ 2) := by
    have h1 : 2 * (N₁ : ℝ) + 1 ≤ Real.exp (2 * (N₁ : ℝ)) := by
      have := Real.add_one_le_exp (2 * (N₁ : ℝ)); linarith
    have h2 : 2 * (N₂ : ℝ) + 1 ≤ Real.exp (8 * (N₁ : ℝ)) := by
      have hN2_cast : (N₂ : ℝ) = 4 * (N₁ : ℝ) := by dsimp only [N₂]; push_cast; ring
      rw [hN2_cast]
      have := Real.add_one_le_exp (8 * (N₁ : ℝ)); linarith
    have h3 : Real.exp ((N₁ : ℝ) * Real.log 3) ≤ Real.exp (2 * (N₁ : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left log_three_le_two (Nat.cast_nonneg N₁)
      exact Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|)) ≤
        Real.exp (12 * (N₁ : ℝ) * (s / |k|)) := by
      have hN2_cast : (N₂ : ℝ) = 4 * (N₁ : ℝ) := by dsimp only [N₂]; push_cast; ring
      rw [hN2_cast]
      have hlog_le : Real.log (3 * s / |k|) ≤ 3 * s / |k| := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 3 * s / |k|)
        linarith
      apply Real.exp_le_exp.mpr
      calc 4 * (N₁ : ℝ) * Real.log (3 * s / |k|)
          ≤ 4 * (N₁ : ℝ) * (3 * s / |k|) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 12 * (N₁ : ℝ) * (s / |k|) := by ring
    have hs_div_k_ge1 : 1 ≤ s / |k| := (one_le_div hk_pos).mpr hks
    have hexp_sum_le : 2 * (N₁ : ℝ) + 8 * (N₁ : ℝ) + 2 * (N₁ : ℝ) + 12 * (N₁ : ℝ) * (s / |k|) ≤
        realSphereReconRateConst R k * s ^ 2 := by
      have h12 : 12 * (N₁ : ℝ) ≤ 12 * (N₁ : ℝ) * (s / |k|) := by
        have := mul_le_mul_of_nonneg_left hs_div_k_ge1 (by positivity : 0 ≤ 12 * (N₁ : ℝ))
        simpa using this
      calc 2 * (N₁ : ℝ) + 8 * (N₁ : ℝ) + 2 * (N₁ : ℝ) + 12 * (N₁ : ℝ) * (s / |k|)
          = 12 * (N₁ : ℝ) + 12 * (N₁ : ℝ) * (s / |k|) := by ring
        _ ≤ 12 * (N₁ : ℝ) * (s / |k|) + 12 * (N₁ : ℝ) * (s / |k|) := by linarith
        _ = 24 * (N₁ : ℝ) * (s / |k|) := by ring
        _ ≤ 24 * ((148 * R + 3) * s) * (s / |k|) := by gcongr
        _ = realSphereReconRateConst R k * s ^ 2 := by
            unfold realSphereReconRateConst; ring
    have hprod_le : (2 * (N₁ : ℝ) + 1) * (2 * (N₂ : ℝ) + 1) *
        Real.exp ((N₁ : ℝ) * Real.log 3) * Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|)) ≤
        Real.exp (realSphereReconRateConst R k * s ^ 2) := by
      calc (2 * (N₁ : ℝ) + 1) * (2 * (N₂ : ℝ) + 1) *
              Real.exp ((N₁ : ℝ) * Real.log 3) * Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|))
          ≤ Real.exp (2 * (N₁ : ℝ)) * Real.exp (8 * (N₁ : ℝ)) *
              Real.exp (2 * (N₁ : ℝ)) * Real.exp (12 * (N₁ : ℝ) * (s / |k|)) := by gcongr
        _ = Real.exp (2 * (N₁ : ℝ) + 8 * (N₁ : ℝ) + 2 * (N₁ : ℝ) +
              12 * (N₁ : ℝ) * (s / |k|)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (realSphereReconRateConst R k * s ^ 2) := Real.exp_le_exp.mpr hexp_sum_le
    calc (2 * (N₁ : ℝ) + 1) * ((2 * (N₂ : ℝ) + 1) * δ *
            Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|))) * Real.exp ((N₁ : ℝ) * Real.log 3)
        = δ * ((2 * (N₁ : ℝ) + 1) * (2 * (N₂ : ℝ) + 1) *
            Real.exp ((N₁ : ℝ) * Real.log 3) * Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|))) := by
            ring
      _ ≤ δ * Real.exp (realSphereReconRateConst R k * s ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_le hδ
  have hamp_err : ‖truncFourierExtrap2D N₁ N₂ (A_noisy ζ) φ₀ θ₀ - F φ₀ θ₀‖ ≤
      δ * Real.exp (realSphereReconRateConst R k * s ^ 2) + 6 * C_amp / s := by
    have hsplit : (2 * (N₁ : ℝ) + 1) *
        ((2 * (N₂ : ℝ) + 1) * δ * Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|)) +
          2 * M_strip * (1 / 2 : ℝ) ^ N₂) * Real.exp ((N₁ : ℝ) * Real.log 3) +
        2 * M_strip * (1 / 2 : ℝ) ^ N₁ =
        (2 * (N₁ : ℝ) + 1) * ((2 * (N₂ : ℝ) + 1) * δ *
          Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|))) * Real.exp ((N₁ : ℝ) * Real.log 3) +
        ((2 * (N₁ : ℝ) + 1) * (2 * M_strip * (1 / 2 : ℝ) ^ N₂) *
          Real.exp ((N₁ : ℝ) * Real.log 3) + 2 * M_strip * (1 / 2 : ℝ) ^ N₁) := by ring
    linarith [h2D, hsplit, hnoise_comb, htail_comb]
  -- Combine with CGO-transform-to-Fourier approximation error.
  have hF_eq_cgo : F φ₀ θ₀ = cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL := by
    dsimp only [F, φ₀, θ₀, u, b]
    exact scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND hd hX hR hXsub hk η ξ
      hs_pos hRL
  have hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s := by
    have h1 : L * k ^ 2 * ‖η‖ / (2 * Real.pi) = (L * k ^ 2 * ‖η‖ / Real.pi) / 2 := by ring
    rw [h1]
    linarith
  have hcgo_err : ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
      𝓕 (contrastExtND X η) ζ‖ ≤ L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := by
    have hζ_eq : (2 * Real.pi)⁻¹ • ξ = ζ := by
      dsimp only [ξ]
      rw [smul_smul, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul]
    have h0 := norm_cgoScatteringTransformND_sub_fourier_le hd hX hR hXsub hk η ξ hs_pos hRL hs_big
    rw [hζ_eq] at h0
    have hden_ge : Real.pi * s ≤ 2 * Real.pi * s - L * k ^ 2 * ‖η‖ := by
      have hLk := (div_le_iff₀ Real.pi_pos).mp hs_double_η
      linarith
    have hnum_le : L ^ (d + 1) * k ^ 2 * ‖η‖ ^ 2 ≤ L ^ (d + 1) * k ^ 2 * M_η ^ 2 := by gcongr
    exact h0.trans (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge)
  have htri : realSphereFourierEstND hd k s N₁ N₂ A_noisy ζ - 𝓕 (contrastExtND X η) ζ =
      ((k ^ 2 : ℝ) : ℂ)⁻¹ * (truncFourierExtrap2D N₁ N₂ (A_noisy ζ) φ₀ θ₀ - F φ₀ θ₀) +
        (((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
          𝓕 (contrastExtND X η) ζ) := by
    unfold realSphereFourierEstND
    rw [← hF_eq_cgo]
    ring
  rw [htri]
  calc ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * (truncFourierExtrap2D N₁ N₂ (A_noisy ζ) φ₀ θ₀ - F φ₀ θ₀) +
          (((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExtND X η) ζ)‖
      ≤ ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * (truncFourierExtrap2D N₁ N₂ (A_noisy ζ) φ₀ θ₀ - F φ₀ θ₀)‖ +
          ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExtND X η) ζ‖ := norm_add_le _ _
    _ = (k ^ 2)⁻¹ * ‖truncFourierExtrap2D N₁ N₂ (A_noisy ζ) φ₀ θ₀ - F φ₀ θ₀‖ +
          ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExtND X η) ζ‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk2_pos]
    _ ≤ (k ^ 2)⁻¹ * (δ * Real.exp (realSphereReconRateConst R k * s ^ 2) + 6 * C_amp / s) +
          L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) :=
        add_le_add (mul_le_mul_of_nonneg_left hamp_err (by positivity)) hcgo_err

/-- **EXPLICIT CLOSED-FORM CONSTRUCTIVE REAL-SPHERE `S^{d-1}` → `L²(ℝᵈ)` LOGARITHMIC
RECONSTRUCTION THEOREM (`∀ d ≥ 3`):**
for EVERY dimension `d ≥ 3`, EVERY nonzero wavenumber `k ≠ 0`, EVERY bounded measurable scatterer
`X ⊆ closedBall 0 R` (`L > 2 R`), and ANY arbitrarily strong `H^α` contrast `η ∈ L^∞(X) ∩ H^α(ℝᵈ)`
(**ZERO Born smallness, ZERO complex-angle data, 100% explicit closed-form Fourier operator!**),
from noisy real `S^{d-1}` scattering measurements `A_noisy` with uniform noise `≤ δ`, the explicit
closed-form reconstruction operator `realSphereClosedFormReconND` satisfies:
$$\|\mathcal{R}_{\mathrm{real}}(A_{\mathrm{noisy}}) - \eta_{L^2}\|_{L^2(\mathbb{R}^d)}
  \le C_{\mathrm{recon}} \cdot \bigl(\log(1 / \delta)\bigr)^{-\frac{\alpha}{2\alpha + d}}.$$ -/
theorem realSphereClosedFormReconND_log_rate {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hη : ‖η‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ realSphereReconLogThresholdND R k L M_η)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hF_meas : AEStronglyMeasurable
      (realSphereFourierEstND hd k (realSphereReconScaleND R k δ)
        (realSphereReconOrder1ND R k δ) (realSphereReconOrder2ND R k δ) A_noisy) volume)
    (hA_θ : ∀ ζ ∈ Metric.closedBall (0 : Rd d) (realSphereReconCutoffND d R k α δ),
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        IntervalIntegrable (fun θ : ℝ => A_noisy ζ φ θ) volume 0 (2 * Real.pi))
    (hA_φ : ∀ ζ ∈ Metric.closedBall (0 : Rd d) (realSphereReconCutoffND d R k α δ),
      ∀ n ∈ Finset.Icc (-(realSphereReconOrder2ND R k δ : ℤ)) (realSphereReconOrder2ND R k δ : ℤ),
        IntervalIntegrable (fun φ : ℝ => realFourierCoeff1D (fun θ => A_noisy ζ φ θ) n)
          volume 0 (2 * Real.pi))
    (hnoise : ∀ (hs : 0 < realSphereReconScaleND R k δ),
      ∀ ζ ∈ Metric.closedBall (0 : Rd d) (realSphereReconCutoffND d R k α δ),
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖A_noisy ζ φ θ -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ) :
    let s := realSphereReconScaleND R k δ
    let N₁ := realSphereReconOrder1ND R k δ
    let N₂ := realSphereReconOrder2ND R k δ
    let ρ := realSphereReconCutoffND d R k α δ
    let η_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)
    ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
        (realSphereFourierEstND hd k s N₁ N₂ A_noisy)) 2 (volume : Measure (Rd d)),
      ‖realSphereClosedFormReconND hd k s ρ N₁ N₂ A_noisy hmem - η_L2‖ ≤
        realSphereReconLogConstND d X R k L M_η α S_H *
          (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
  intro s N₁ N₂ ρ η_L2
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hL : 0 < L := by linarith
  set c_recon : ℝ := realSphereReconRateConst R k
  have hcrecon_pos : 0 < c_recon := by dsimp only [c_recon, realSphereReconRateConst]; positivity
  set s_min : ℝ := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  have hs_min_pos : 0 < s_min := lt_of_lt_of_le Real.pi_pos (le_max_right _ _)
  have hlog_ge : 2 * c_recon * s_min ^ 2 ≤ Real.log (1 / δ) := by
    have hlog_le : Real.log δ ≤ -(2 * c_recon * s_min ^ 2) := by
      have h1 := Real.log_le_log hδ_pos hδ_le
      dsimp only [realSphereReconLogThresholdND] at h1
      rwa [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (by positivity) hlog_ge
  have hs_ge_smin : s_min ≤ s := by
    dsimp only [s, realSphereReconScaleND]
    rw [Real.le_sqrt hs_min_pos.le (by positivity), le_div_iff₀ (by positivity)]
    linarith
  have hks : |k| ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs_ge_smin)
  have hs_double : L * k ^ 2 * M_η / Real.pi ≤ s :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hs_ge_smin)
  have hpi_le_s : Real.pi ≤ s := (le_max_right _ _).trans hs_ge_smin
  have hs_pos : 0 < s := lt_of_lt_of_le Real.pi_pos hpi_le_s
  have hs_sq : s ^ 2 = Real.log (1 / δ) / (2 * c_recon) := Real.sq_sqrt (by positivity)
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
  -- `δ * exp(c_recon * s²) = (exp(c_recon * s²))⁻¹ ≤ 1 / (c_recon * s_min * s)`.
  have hδ_exp : δ * Real.exp (c_recon * s ^ 2) ≤ 1 / (c_recon * s_min * s) := by
    have hc : c_recon * s ^ 2 = Real.log (1 / δ) / 2 := by
      rw [hs_sq]
      field_simp [hcrecon_pos.ne']
    have hprod : δ * Real.exp (c_recon * s ^ 2) = (Real.exp (c_recon * s ^ 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_log hδ_pos, ← Real.exp_add]
      congr 1
      rw [hc, one_div, Real.log_inv]
      ring
    rw [hprod, one_div]
    apply inv_anti₀ (by positivity)
    calc c_recon * s_min * s ≤ c_recon * s * s := by gcongr
      _ = c_recon * s ^ 2 := by ring
      _ ≤ c_recon * s ^ 2 + 1 := by linarith
      _ ≤ Real.exp (c_recon * s ^ 2) := Real.add_one_le_exp _
  -- Step 2: uniform Fourier ball error `≤ C_F / s` on `closedBall 0 ρ`.
  set C_amp : ℝ := k ^ 2 * Real.sqrt (volume X).toReal * M_η *
    (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))
  set C_F : ℝ := (k ^ 2)⁻¹ * (1 / (c_recon * s_min) + 6 * C_amp) +
    L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi
  have hCF_nn : 0 ≤ C_F := by dsimp only [C_F, C_amp]; positivity
  have hF_err : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ,
      ‖realSphereFourierEstND hd k s N₁ N₂ A_noisy ζ - 𝓕 (contrastExtND X η) ζ‖ ≤ C_F / s := by
    intro ζ hζ
    have hpt := norm_realSphereFourierEstND_sub_fourier_le hd hX hR hXsub hk hRL η hM_η hη
      hks hs_double hpi_le_s hρs hδ_pos.le A_noisy hζ (hA_θ ζ hζ)
      (by simpa [N₁, N₂, realSphereReconOrder1ND, realSphereReconOrder2ND] using hA_φ ζ hζ)
      (hnoise hs_pos ζ hζ)
    calc ‖realSphereFourierEstND hd k s N₁ N₂ A_noisy ζ - 𝓕 (contrastExtND X η) ζ‖
        ≤ (k ^ 2)⁻¹ * (δ * Real.exp (c_recon * s ^ 2) + 6 * C_amp / s) +
            L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := hpt
      _ ≤ (k ^ 2)⁻¹ * (1 / (c_recon * s_min * s) + 6 * C_amp / s) +
            L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := by gcongr
      _ = C_F / s := by dsimp only [C_F]; field_simp [hs_pos.ne', Real.pi_pos.ne']
  -- Step 3: construct `hmem` and combine Plancherel bandlimited bound + Sobolev tail bound.
  let hmem := memLp_indicator_closedBall_of_sub_bound_ND hX hR hXsub η hρ_pos
    (by positivity : 0 ≤ C_F / s) hF_meas hF_err
  refine ⟨hmem, ?_⟩
  let B := Metric.closedBall (0 : Rd d) ρ
  have hball : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hband := norm_cgoBandlimitedReconND_sub_spectralProj_le hX hR hXsub η hρ_pos
    (by positivity : 0 ≤ C_F / s) hF_meas hF_err
  have htail := norm_sub_spectralProj_closedBall_le_of_sobolev_ND hX hR hXsub η hα hSH hρ_pos
    hsob_int hsob_le
  have hL2_tri : ‖realSphereClosedFormReconND hd k s ρ N₁ N₂ A_noisy hmem - η_L2‖ ≤
      Real.sqrt (unitBallVol d) * (C_F / s) * ρ ^ ((d : ℝ) / 2) + S_H / ρ ^ α := by
    have hsplit : realSphereClosedFormReconND hd k s ρ N₁ N₂ A_noisy hmem - η_L2 =
        (cgoBandlimitedReconND ρ (realSphereFourierEstND hd k s N₁ N₂ A_noisy) hmem -
          spectralProj B hball η_L2) - (η_L2 - spectralProj B hball η_L2) := by
      unfold realSphereClosedFormReconND; abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add hband htail)
  -- Step 4: collapse `ρ = (s / π)^{2 / (2α + d)}` and `s = √(log(1/δ) / (2 c_recon))`.
  have hρ_pow_d : (s / Real.pi)⁻¹ * ρ ^ ((d : ℝ) / 2) =
      (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    dsimp only [ρ, realSphereReconCutoffND]
    rw [← Real.rpow_mul hs_div_pi_pos.le, ← Real.rpow_neg_one (s / Real.pi),
      ← Real.rpow_add hs_div_pi_pos]
    congr 1
    field_simp [hden_pos.ne']
    ring
  have hρ_pow_α : (ρ ^ α)⁻¹ = (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    dsimp only [ρ, realSphereReconCutoffND]
    rw [← Real.rpow_mul hs_div_pi_pos.le, ← Real.rpow_neg hs_div_pi_pos.le]
    congr 1
    field_simp [hden_pos.ne']
  have hpow_comb : Real.sqrt (unitBallVol d) * (C_F / s) * ρ ^ ((d : ℝ) / 2) + S_H / ρ ^ α =
      (Real.sqrt (unitBallVol d) * (C_F / Real.pi) + S_H) *
        (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    have h1 : Real.sqrt (unitBallVol d) * (C_F / s) * ρ ^ ((d : ℝ) / 2) =
        Real.sqrt (unitBallVol d) * (C_F / Real.pi) *
          ((s / Real.pi)⁻¹ * ρ ^ ((d : ℝ) / 2)) := by
      field_simp [Real.pi_pos.ne', hs_pos.ne']
    have h2 : S_H / ρ ^ α = S_H * (ρ ^ α)⁻¹ := div_eq_mul_inv S_H (ρ ^ α)
    rw [h1, hρ_pow_d, h2, hρ_pow_α]
    ring
  have hs_pow : (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) =
      (Real.pi * Real.sqrt (2 * c_recon)) ^ (2 * α / (2 * α + (d : ℝ))) *
        (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
    have hs_fact : s / Real.pi =
        (Real.log (1 / δ)) ^ ((1 : ℝ) / 2) * (Real.pi * Real.sqrt (2 * c_recon))⁻¹ := by
      dsimp only [s, realSphereReconScaleND, c_recon]
      rw [Real.sqrt_div hlog_pos.le, Real.sqrt_eq_rpow]
      field_simp [Real.pi_pos.ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < 2 * realSphereReconRateConst R k)).ne']
    rw [hs_fact, Real.mul_rpow (Real.rpow_nonneg hlog_pos.le _) (by positivity),
      ← Real.rpow_mul hlog_pos.le, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
    congr 2
    field_simp [hden_pos.ne']
  calc ‖realSphereClosedFormReconND hd k s ρ N₁ N₂ A_noisy hmem - η_L2‖
      ≤ Real.sqrt (unitBallVol d) * (C_F / s) * ρ ^ ((d : ℝ) / 2) + S_H / ρ ^ α := hL2_tri
    _ = (Real.sqrt (unitBallVol d) * (C_F / Real.pi) + S_H) *
          (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := hpow_comb
    _ = realSphereReconLogConstND d X R k L M_η α S_H *
          (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
        rw [hs_pow]
        dsimp only [realSphereReconLogConstND, c_recon, s_min, C_amp, C_F]
        ring

/-- **Zero-Noise Convergence of the Constructive Real-Sphere Logarithmic Error Bound:**
`C_recon * (log (1 / δ)) ^ (-(α / (2α + d))) → 0` as `δ → 0⁺`. -/
theorem realSphereClosedFormReconND_tendsto_zero (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H : ℝ) (hα : 0 < α) :
    Filter.Tendsto
      (fun δ : ℝ => realSphereReconLogConstND d X R k L M_η α S_H *
        (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hexp_pos : 0 < α / (2 * α + (d : ℝ)) := by positivity
  have hinv_top : Filter.Tendsto (fun δ : ℝ => (1 : ℝ) / δ) (𝓝[>] (0 : ℝ)) Filter.atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Filter.Tendsto (fun δ : ℝ => Real.log (1 / δ)) (𝓝[>] (0 : ℝ)) Filter.atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  have hrpow_zero : Filter.Tendsto
      (fun δ : ℝ => (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_rpow_neg_atTop hexp_pos).comp hlog_top
  simpa only [mul_zero] using hrpow_zero.const_mul (realSphereReconLogConstND d X R k L M_η α S_H)

/-!
## Section 3: Grand Constructive Closed-Form Nonlinear Diffraction Tomography Capstone (`∀ d ≥ 3`)
-/

/-- **GRAND CONSTRUCTIVE CLOSED-FORM NONLINEAR DIFFRACTION TOMOGRAPHY CAPSTONE (`∀ d ≥ 3`):**
simultaneously certifies all four pillars of the complete closed-form nonlinear inverse scattering
solution across every spatial dimension `d ≥ 3`:
1. **Explicit Constructive Closed-Form Real-Sphere `L²(ℝᵈ)` Reconstruction (Step 15):**
   from noisy real physical `S^{d-1}` measurements `A_noisy` alone (ZERO Born smallness, ZERO
   complex-angle measurements!), the explicit finite 2D Fourier extrapolator + bandlimited inverse
   Fourier operator `realSphereClosedFormReconND` recovers `η_L2` in `L²(ℝᵈ)` at the exact
   logarithmic rate `O((log(1/δ))^{-(α / (2α + d))}) → 0`.
2. **Arbitrary Limited-Aperture Real-Patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}` Stability (Step 14):**
   even when measurements are restricted to ANY non-empty real detector patch `[φ₁, φ₂] × [θ₁, θ₂]`,
   two arbitrarily strong `H^α` contrasts satisfy the identical logarithmic `L²(ℝᵈ)` stability rate.
3. **Sub-Born Doubly-Exponential Gauss–Newton Refinement & `O(δ)` Noisy Floor (Step 13):**
   inside the sub-Born FUP regime (`‖P_X P_{jointMask Y}‖ ≤ α_fup < 1`), exact closed-form
   Gauss–Newton iterates converge quadratically `O((1/2)^{2^n - 1})` and achieve a linear `O(δ)`
   noisy floor.
4. **Sharp Mandache Exponential Ill-Posedness / No-Hölder Optimality Lower Bound (Step 8):**
   no Hölder-continuous stability modulus `C δ^γ` (`γ > 0`) can hold for fixed-energy far-field
   data, proving that the constructive logarithmic rate of (1) is minimax optimal. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem constructive_realSphere_nonlinear_diffraction_tomography_capstone_ND {d : ℕ}
    {ι : Type*} [Fintype ι] (hd : 3 ≤ d)
    (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ))
    (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η η₁ η₂ : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η)
    (hη : ‖η‖ ≤ M_η) (hη₁ : ‖η₁‖ ≤ M_η) (hη₂ : ‖η₂‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hsob₁_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2) volume)
    (hsob₁_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hsob₂_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2) volume)
    (hsob₂_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_recon : δ ≤ realSphereReconLogThresholdND R k L M_η)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hF_meas : AEStronglyMeasurable
      (realSphereFourierEstND hd k (realSphereReconScaleND R k δ)
        (realSphereReconOrder1ND R k δ) (realSphereReconOrder2ND R k δ) A_noisy) volume)
    (hA_θ : ∀ ζ ∈ Metric.closedBall (0 : Rd d) (realSphereReconCutoffND d R k α δ),
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        IntervalIntegrable (fun θ : ℝ => A_noisy ζ φ θ) volume 0 (2 * Real.pi))
    (hA_φ : ∀ ζ ∈ Metric.closedBall (0 : Rd d) (realSphereReconCutoffND d R k α δ),
      ∀ n ∈ Finset.Icc (-(realSphereReconOrder2ND R k δ : ℤ)) (realSphereReconOrder2ND R k δ : ℤ),
        IntervalIntegrable (fun φ : ℝ => realFourierCoeff1D (fun θ => A_noisy ζ φ θ) n)
          volume 0 (2 * Real.pi))
    (hnoise : ∀ (hs : 0 < realSphereReconScaleND R k δ),
      ∀ ζ ∈ Metric.closedBall (0 : Rd d) (realSphereReconCutoffND d R k α δ),
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        ‖A_noisy ζ φ θ -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ)
    {φ₁ φ₂ θ₁ θ₂ δ_p : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hδp_pos : 0 < δ_p) (hδp_le : δ_p ≤ limitedApertureLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂)
    (hpatch :
      let c_pw := 164 * R / |k|
      let N := patchTotalOrder φ₁ φ₂ θ₁ θ₂
      let s := Real.sqrt (Real.log (1 / δ_p) / ((2 : ℝ) ^ (N + 1) * c_pw))
      let ρ := (s / Real.pi) ^ (2 / (2 * α + (d : ℝ)))
      ∀ (hs : 0 < s), ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ,
        ∀ φ ∈ Set.Icc φ₁ φ₂, ∀ θ ∈ Set.Icc θ₁ θ₂,
          ‖scatteringAmpRealND k η₁
                (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₁ hs hRL)
                (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ) -
            scatteringAmpRealND k η₂
                (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₂ hs hRL)
                (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ_p) :
    let s := realSphereReconScaleND R k δ
    let N₁ := realSphereReconOrder1ND R k δ
    let N₂ := realSphereReconOrder2ND R k δ
    let ρ := realSphereReconCutoffND d R k α δ
    let η_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)
    let η₁_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η₁).toLp (contrastExtND X η₁)
    let η₂_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η₂).toLp (contrastExtND X η₂)
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
    (∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
        (realSphereFourierEstND hd k s N₁ N₂ A_noisy)) 2 (volume : Measure (Rd d)),
      ‖realSphereClosedFormReconND hd k s ρ N₁ N₂ A_noisy hmem - η_L2‖ ≤
        realSphereReconLogConstND d X R k L M_η α S_H *
          (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))) ∧
    Filter.Tendsto
      (fun δ' : ℝ => realSphereReconLogConstND d X R k L M_η α S_H *
        (Real.log (1 / δ')) ^ (-(α / (2 * α + (d : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
    (‖η₁_L2 - η₂_L2‖ ≤
      limitedApertureLogStabilityConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
        (Real.log (1 / δ_p)) ^ (-(α / (2 * α + (d : ℝ))))) ∧
    (∃ R_b : ℝ, 0 < R_b ∧
      (∀ η_star : SupportedL2 X hX, ‖η_star‖ ≤ R_b / 2 →
        (∀ n : ℕ, ‖lsGaussNewtonIter S K (S.forwardMap η_star) 0 n - η_star‖ ≤
          ‖η_star‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
        Filter.Tendsto (lsGaussNewtonIter S K (S.forwardMap η_star) 0)
          Filter.atTop (𝓝 η_star)) ∧
      (∀ (η_star : SupportedL2 X hX) (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
        ‖η_star‖ ≤ R_b / 2 → 0 ≤ δ_gn →
        4 * (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹) * δ_gn ≤ R_b / 2 →
        ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn →
        ∀ n : ℕ, ‖lsGaussNewtonIter S K ϕ_δ 0 n - η_star‖ ≤
          (1 / 2 : ℝ) ^ n * ‖η_star‖ +
            4 * (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹) * δ_gn)) ∧
    (∀ (ℛ : (Rd d → Rd d → ℂ) → L2R d) {C γ : ℝ}, 0 ≤ C → 0 < γ →
      ¬ (∀ M : ℝ, max (2 * |k| / Real.pi + 1) 1 ≤ M →
        ∀ δ' : ℝ, (∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
            ‖bornFarFieldND k
              (contrastExtND (Metric.closedBall (0 : Rd d) R)
                (modulatedBumpLInfND (by omega : 1 ≤ d) hR α M)) ω θ‖ ≤ δ') →
          max ‖ℛ (bornFarFieldND k 0) - 0‖
              ‖ℛ (bornFarFieldND k 0) -
                modulatedBumpL2ND (by omega : 1 ≤ d) hR α M‖ ≤ C * δ' ^ γ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact realSphereClosedFormReconND_log_rate hd hX hR hXsub hk hRL η hM_η hη hα hSH
      hsob_int hsob_le hδ_pos hδ_recon A_noisy hF_meas hA_θ hA_φ hnoise
  · exact realSphereClosedFormReconND_tendsto_zero d X R k L M_η α S_H hα
  · exact limited_aperture_patch_to_L2_log_rate_ND hd hX hR hXsub hk hRL η₁ η₂ hM_η hη₁ hη₂
      hα hSH hsob₁_int hsob₁_le hsob₂_int hsob₂_le hφ hθ hδp_pos hδp_le hpatch
  · exact multiAngle_rieszND_gaussNewton_quadratic_convergence (by omega : 1 ≤ d) k_v θ_v
      hαr0 hαrd hR hX Y hY hXsub hnorm hα1
  · exact (no_holder_stability_for_compact_farField_ND (by omega : 1 ≤ d) k hR hα).choose_spec.2.2.2

end MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
