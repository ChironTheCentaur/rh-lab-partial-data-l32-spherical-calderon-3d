/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Weyl representation of the outgoing Helmholtz kernel (limiting absorption)

Rung R2b-4 of the far-to-near-field estimate in the noisy diffraction tomography line. Rung R2b-3
(`YukawaAngularSpectrumComplex`) proved, for `Re α > 0`, `x₃ ≠ 0` and every `x' ∈ ℝ²`,

  `e^{-αρ}/(4πρ) = ∫_{ℝ²} e^{2πi⟨ξ, x'⟩} e^{-|x₃| s(α, ξ)} / (2 s(α, ξ)) dξ`,

`ρ = √(|x'|² + x₃²)`, `s(α, ξ) = (α² + 4π²|ξ|²)^{1/2}` (principal root). Here `α = γ - ik`,
`k > 0`, and `γ → 0⁺`. The radicand `q = (γ - ik)² + 4π²|ξ|²` has `Im q = -2γk < 0`, so it tends
to the real number `4π²|ξ|² - k²` from below: when this is negative, `q` approaches the branch cut
of the principal root, which is not continuous there, so Mathlib's continuity lemma for `cpow`
does not apply. The limit is proved by hand:

* `s(γ - ik, ξ)` and the candidate limit `t(ξ) = √((4π²|ξ|² - k²)₊) - i √((k² - 4π²|ξ|²)₊)`
  (`rate0`) both lie in the closed quarter plane `Re ≥ 0`, `Im ≤ 0`, where `|s - t| ≤ |s + t|`,
  hence `|s - t|² ≤ |s² - t²| = |γ² - 2iγk| ≤ γ² + 2γk` (`norm_rateC_sub_rate0_sq_le`).
* `|s| ≥ √|4π²|ξ|² - k²|` and `Re s ≥ √((4π²|ξ|² - k²)₊)` uniformly in `γ > 0`, which dominates the
  angular spectra by `e^{-|x₃|√((4π²|ξ|²-k²)₊)} / (2√|4π²|ξ|² - k²|)`, integrable on `ℝ²` for
  `x₃ ≠ 0` (polar coordinates; the singularity on the Ewald circle `2π|ξ| = k` is `|r - r₀|^{-1/2}`,
  integrated as the derivative of `±√|4π²r² - k²|`).
* Dominated convergence in `ξ` and continuity of the left side in `α` give the Weyl formula.

## Main results

* `rate0_sq`: `t(ξ)² = 4π²|ξ|² - k²`; `rate0` is `√(c-k²)` (evanescent) or `-i√(k²-c)`
  (propagating), so `e^{-|x₃| t} = e^{i|x₃|√(k²-4π²|ξ|²)}` is outgoing.
* `norm_rateC_sub_rate0_sq_le`: `|s(γ - ik, ξ) - t(ξ)|² ≤ γ² + 2γk` for `γ, k > 0` (explicit rate).
* `tendsto_rateC`: `s(γ - ik, ξ) → t(ξ)` as `γ → 0⁺`, every `ξ` (including the Ewald circle).
* `norm_angularSpectrumC_le_helmholtzBound`: the uniform bound for every `γ > 0`.
* `integrable_helmholtzBound`, `integrable_angularSpectrum0`.
* `helmholtzKernel_eq_integral_angularSpectrum0`: the **Weyl representation of the outgoing
  Helmholtz kernel**, for `k > 0`, `x₃ ≠ 0`, every `x'`:
  `e^{ikρ}/(4πρ) = ∫_{ℝ²} e^{2πi⟨ξ, x'⟩} e^{-|x₃| t(ξ)} / (2 t(ξ)) dξ`.

## Not in this file

The identification with `helmholtzGreen3D` on `ℝ³` coordinates and the convolution with a contrast
`h ∈ L²(X)` (rung R2c); the integral above is absolutely convergent only for `x₃ ≠ 0`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum

open MeasureTheory Set Complex Filter Topology Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex

/-! ### Definitions -/

/-- The boundary rate `t(ξ) = √((4π²|ξ|² - k²)₊) - i √((k² - 4π²|ξ|²)₊)`. -/
def rate0 (k : ℝ) (ξ : R2) : ℂ :=
  (Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) : ℂ) -
    I * (Real.sqrt (k ^ 2 - 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℂ)

/-- The Helmholtz angular spectrum `e^{-|x₃| t(ξ)} / (2 t(ξ))`. -/
def angularSpectrum0 (k x₃ : ℝ) (ξ : R2) : ℂ :=
  Complex.exp (-((|x₃| : ℝ) : ℂ) * rate0 k ξ) / (2 * rate0 k ξ)

/-- The outgoing Helmholtz kernel `e^{ikρ}/(4πρ)`, `ρ = √(|x'|² + x₃²)`. -/
def helmholtzKernel (k : ℝ) (x : R2) (x₃ : ℝ) : ℂ :=
  Complex.exp (I * (k : ℂ) * (dist3 x x₃ : ℂ)) / ((4 * Real.pi * dist3 x x₃ : ℝ) : ℂ)

/-- The radial profile of the dominating function,
`e^{-|x₃|√((4π²r² - k²)₊)} / (2√|4π²r² - k²|)`. -/
def helmholtzBoundRadial (k x₃ r : ℝ) : ℝ :=
  Real.exp (-|x₃| * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) /
    (2 * Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2|)

/-! ### The boundary rate -/

section Rate0

theorem rate0_re (k : ℝ) (ξ : R2) :
    (rate0 k ξ).re = Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) := by
  simp [rate0]

theorem rate0_im (k : ℝ) (ξ : R2) :
    (rate0 k ξ).im = -Real.sqrt (k ^ 2 - 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by
  simp [rate0]

theorem rate0_sq (k : ℝ) (ξ : R2) :
    rate0 k ξ ^ 2 = ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := ⟨_, rfl⟩
  rw [rate0, ← hc]
  rcases le_total (k ^ 2) c with h | h
  · rw [Real.sqrt_eq_zero'.mpr (by linarith : k ^ 2 - c ≤ 0), ofReal_zero, mul_zero, sub_zero,
      ← ofReal_pow,
      Real.sq_sqrt (by linarith)]
  · rw [Real.sqrt_eq_zero'.mpr (by linarith : c - k ^ 2 ≤ 0), ofReal_zero, zero_sub, neg_sq,
      mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring

theorem norm_rate0 (k : ℝ) (ξ : R2) :
    ‖rate0 k ξ‖ = Real.sqrt |4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2| := by
  have h : ‖rate0 k ξ‖ ^ 2 = |4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2| := by
    rw [← norm_pow, rate0_sq, Complex.norm_real, Real.norm_eq_abs]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- Off the Ewald circle `2π|ξ| = k` the boundary rate does not vanish. -/
theorem rate0_ne_zero {k : ℝ} (hk : 0 < k) {ξ : R2} (hξ : ‖ξ‖ ≠ k / (2 * Real.pi)) :
    rate0 k ξ ≠ 0 := by
  intro h
  have h2 := rate0_sq k ξ
  rw [h, zero_pow two_ne_zero] at h2
  have h3 : 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 = 0 := by exact_mod_cast h2.symm
  have hfac : (2 * Real.pi * ‖ξ‖ - k) * (2 * Real.pi * ‖ξ‖ + k) = 0 := by
    rw [← h3]; ring
  have hpos : 0 < 2 * Real.pi * ‖ξ‖ + k := by positivity
  rcases mul_eq_zero.mp hfac with h4 | h4
  · exact hξ (by field_simp; linarith)
  · linarith

end Rate0

/-! ### The limit of the principal root, by hand -/

section Limit

/-- In the closed quarter plane `Re ≥ 0`, `Im ≤ 0`: `|s - t|² ≤ |s² - t²|`. -/
theorem norm_sub_sq_le_of_quarter {s t : ℂ} (hs : 0 ≤ s.re) (hs' : s.im ≤ 0) (ht : 0 ≤ t.re)
    (ht' : t.im ≤ 0) : ‖s - t‖ ^ 2 ≤ ‖s ^ 2 - t ^ 2‖ := by
  have hle : ‖s - t‖ ≤ ‖s + t‖ := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im]
    nlinarith [mul_nonneg hs ht, mul_nonneg_of_nonpos_of_nonpos hs' ht']
  calc ‖s - t‖ ^ 2 = ‖s - t‖ * ‖s - t‖ := sq _
    _ ≤ ‖s - t‖ * ‖s + t‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = ‖s ^ 2 - t ^ 2‖ := by rw [← norm_mul]; ring_nf

theorem quadric_im (γ k : ℝ) (ξ : R2) :
    (((γ : ℂ) - (k : ℂ) * I) ^ 2 + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)).im = -2 * γ * k := by
  simp [pow_two]
  ring

theorem quadric_re (γ k : ℝ) (ξ : R2) :
    (((γ : ℂ) - (k : ℂ) * I) ^ 2 + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)).re =
      γ ^ 2 + (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) := by
  simp [pow_two]
  ring

theorem rateC_re_nonneg (α : ℂ) (ξ : R2) : 0 ≤ (rateC α ξ).re := by
  rw [rateC, cpow_inv_two_re]; exact Real.sqrt_nonneg _

theorem rateC_im_nonpos {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) (ξ : R2) :
    (rateC ((γ : ℂ) - (k : ℂ) * I) ξ).im ≤ 0 := by
  have him := quadric_im γ k ξ
  rw [rateC, cpow_inv_two_im_eq_neg_sqrt (by rw [him]; nlinarith)]
  exact neg_nonpos.mpr (Real.sqrt_nonneg _)

/-- **Explicit rate of the limiting absorption:** `|s(γ - ik, ξ) - t(ξ)|² ≤ γ² + 2γk`. -/
theorem norm_rateC_sub_rate0_sq_le {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) (ξ : R2) :
    ‖rateC ((γ : ℂ) - (k : ℂ) * I) ξ - rate0 k ξ‖ ^ 2 ≤ γ ^ 2 + 2 * γ * k := by
  refine (norm_sub_sq_le_of_quarter (rateC_re_nonneg _ ξ) (rateC_im_nonpos hγ hk ξ)
    (by rw [rate0_re]; exact Real.sqrt_nonneg _)
    (by rw [rate0_im]; exact neg_nonpos.mpr (Real.sqrt_nonneg _))).trans ?_
  rw [rateC_sq, rate0_sq]
  have he : ((γ : ℂ) - (k : ℂ) * I) ^ 2 + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) -
      ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 : ℝ) : ℂ) =
        ((γ ^ 2 : ℝ) : ℂ) - ((2 * γ * k : ℝ) : ℂ) * I := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- `s(γ - ik, ξ) → t(ξ)` as `γ → 0⁺`, for every `ξ`. -/
theorem tendsto_rateC {k : ℝ} (hk : 0 < k) (ξ : R2) :
    Tendsto (fun γ : ℝ => rateC ((γ : ℂ) - (k : ℂ) * I) ξ) (𝓝[>] 0) (𝓝 (rate0 k ξ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun γ : ℝ => Real.sqrt (γ ^ 2 + 2 * γ * k)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun γ : ℝ => Real.sqrt (γ ^ 2 + 2 * γ * k)) := by fun_prop
    have := hc.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      add_zero, Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_rateC_sub_rate0_sq_le hγ hk ξ)

/-- `|q| ≥ |4π²|ξ|² - k²|` for the radicand `q = (γ - ik)² + 4π²|ξ|²`. -/
theorem abs_le_norm_quadric (γ k : ℝ) (ξ : R2) :
    |4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2| ≤
      ‖((γ : ℂ) - (k : ℂ) * I) ^ 2 + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ := by
  have hsq : ‖((γ : ℂ) - (k : ℂ) * I) ^ 2 + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 =
      (γ ^ 2 + (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) ^ 2 + (-2 * γ * k) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, quadric_re, quadric_im]; ring
  have hc : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero, sq_abs, hsq]
  nlinarith [sq_nonneg γ, sq_nonneg k, mul_nonneg (sq_nonneg γ) hc,
    mul_nonneg (sq_nonneg γ) (sq_nonneg k), sq_nonneg (γ ^ 2)]

theorem norm_rateC_ge (γ k : ℝ) (ξ : R2) :
    Real.sqrt |4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2| ≤ ‖rateC ((γ : ℂ) - (k : ℂ) * I) ξ‖ := by
  have h : ‖rateC ((γ : ℂ) - (k : ℂ) * I) ξ‖ ^ 2 =
      ‖((γ : ℂ) - (k : ℂ) * I) ^ 2 + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [← norm_pow, rateC_sq]
  rw [← Real.sqrt_sq (norm_nonneg (rateC _ ξ)), h]
  exact Real.sqrt_le_sqrt (abs_le_norm_quadric γ k ξ)

theorem re_rateC_ge_rate0 (γ k : ℝ) (ξ : R2) :
    Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) ≤ (rateC ((γ : ℂ) - (k : ℂ) * I) ξ).re := by
  rw [rateC, cpow_inv_two_re]
  apply Real.sqrt_le_sqrt
  have h1 := abs_le_norm_quadric γ k ξ
  have h2 := quadric_re γ k ξ
  have h3 := le_abs_self (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)
  nlinarith [sq_nonneg γ]

end Limit

/-! ### The uniform bound and its integrability -/

section Bound

/-- **Uniform bound:** for every real `γ` (in particular every `γ > 0`), off the Ewald circle,
`|e^{-|x₃|s}/(2s)| ≤ e^{-|x₃|√((4π²|ξ|²-k²)₊)} / (2√|4π²|ξ|²-k²|)`. -/
theorem norm_angularSpectrumC_le_helmholtzBound (γ : ℝ) {k : ℝ} (hk : 0 < k) (x₃ : ℝ) {ξ : R2}
    (hξ : ‖ξ‖ ≠ k / (2 * Real.pi)) :
    ‖angularSpectrumC ((γ : ℂ) - (k : ℂ) * I) x₃ ξ‖ ≤ helmholtzBoundRadial k x₃ ‖ξ‖ := by
  have ht : 0 < Real.sqrt |4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2| := by
    rw [← norm_rate0]; exact norm_pos_iff.mpr (rate0_ne_zero hk hξ)
  rw [angularSpectrumC, helmholtzBoundRadial, norm_div, Complex.norm_exp, norm_mul,
    Complex.norm_two]
  have hre : (-((|x₃| : ℝ) : ℂ) * rateC ((γ : ℂ) - (k : ℂ) * I) ξ).re =
      -|x₃| * (rateC ((γ : ℂ) - (k : ℂ) * I) ξ).re := by simp
  rw [hre]
  refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) (by positivity) ?_
  · have := re_rateC_ge_rate0 γ k ξ
    nlinarith [abs_nonneg x₃]
  · have := norm_rateC_ge γ k ξ
    linarith

theorem norm_angularSpectrum0 (k x₃ : ℝ) (ξ : R2) :
    ‖angularSpectrum0 k x₃ ξ‖ = helmholtzBoundRadial k x₃ ‖ξ‖ := by
  rw [angularSpectrum0, helmholtzBoundRadial, norm_div, Complex.norm_exp, norm_mul,
    Complex.norm_two, norm_rate0]
  congr 2
  simp [rate0_re]

/-- The Ewald circle is a null set. -/
theorem ae_ne_ewald (k : ℝ) : ∀ᵐ ξ : R2, ‖ξ‖ ≠ k / (2 * Real.pi) := by
  have h := measure_eq_zero_iff_ae_notMem.mp
    (Measure.addHaar_sphere (volume : Measure R2) (0 : R2) (k / (2 * Real.pi)))
  filter_upwards [h] with ξ hξ
  simpa [mem_sphere_iff_norm] using hξ

theorem measurable_helmholtzBoundRadial (k x₃ : ℝ) : Measurable (helmholtzBoundRadial k x₃) := by
  unfold helmholtzBoundRadial; fun_prop

/-- The `|r - r₀|^{-1/2}` singularity: `r/√|4π²r² - k²|` is integrable on `(0, k/π]`, as the
derivative of `∓√|4π²r² - k²|/(4π²)` on each side of `r₀ = k/(2π)`. -/
theorem integrableOn_singular {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun r : ℝ => r / Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2|)
      (Ioc 0 (k / Real.pi)) := by
  have hπ := Real.pi_pos
  set r₀ := k / (2 * Real.pi) with hr₀
  have hr₀pos : 0 < r₀ := by positivity
  have hsplit : Ioc 0 (k / Real.pi) = Ioc 0 r₀ ∪ Ioc r₀ (k / Real.pi) := by
    rw [Ioc_union_Ioc_eq_Ioc hr₀pos.le]
    rw [hr₀]; apply div_le_div_of_nonneg_left hk.le hπ; linarith
  rw [hsplit]
  have hq : ∀ r : ℝ, 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 = 4 * Real.pi ^ 2 * (r ^ 2 - r₀ ^ 2) := by
    intro r; rw [hr₀]; field_simp; ring
  refine IntegrableOn.union ?_ ?_
  · -- inside: `g = -√(k² - 4π²r²)/(4π²)`
    have hint := intervalIntegral.integrableOn_deriv_of_nonneg (a := 0) (b := r₀)
      (g := fun r => -Real.sqrt (k ^ 2 - 4 * Real.pi ^ 2 * r ^ 2) / (4 * Real.pi ^ 2))
      (g' := fun r => r / Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2|)
      (by fun_prop) ?_ ?_
    · exact hint
    · intro r hr
      have hlt : 0 < k ^ 2 - 4 * Real.pi ^ 2 * r ^ 2 := by
        have : r ^ 2 < r₀ ^ 2 := by nlinarith [hr.1, hr.2]
        have h4 : 0 < 4 * Real.pi ^ 2 := by positivity
        have := hq r; nlinarith
      have habs : |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2| = k ^ 2 - 4 * Real.pi ^ 2 * r ^ 2 := by
        rw [abs_of_neg (by linarith)]; ring
      have hp : HasDerivAt (fun r : ℝ => k ^ 2 - 4 * Real.pi ^ 2 * r ^ 2)
          (-(4 * Real.pi ^ 2 * (2 * r))) r := by
        convert ((hasDerivAt_pow 2 r).const_mul (4 * Real.pi ^ 2)).const_sub (k ^ 2) using 1
        ring
      have hd := (HasDerivAt.sqrt hp hlt.ne').neg.div_const (4 * Real.pi ^ 2)
      convert hd using 1
      rw [habs]
      have hs : 0 < Real.sqrt (k ^ 2 - 4 * Real.pi ^ 2 * r ^ 2) := Real.sqrt_pos.mpr hlt
      field_simp
    · intro r hr
      exact div_nonneg hr.1.le (Real.sqrt_nonneg _)
  · -- outside: `g = √(4π²r² - k²)/(4π²)`
    have hint := intervalIntegral.integrableOn_deriv_of_nonneg (a := r₀) (b := k / Real.pi)
      (g := fun r => Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) / (4 * Real.pi ^ 2))
      (g' := fun r => r / Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2|)
      (by fun_prop) ?_ ?_
    · exact hint
    · intro r hr
      have hlt : 0 < 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 := by
        have : r₀ ^ 2 < r ^ 2 := by nlinarith [hr.1, hr.2]
        have h4 : 0 < 4 * Real.pi ^ 2 := by positivity
        have := hq r; nlinarith
      have hp : HasDerivAt (fun r : ℝ => 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)
          (4 * Real.pi ^ 2 * (2 * r)) r := by
        convert ((hasDerivAt_pow 2 r).const_mul (4 * Real.pi ^ 2)).sub_const (k ^ 2) using 1
        ring
      have hd := (HasDerivAt.sqrt hp hlt.ne').div_const (4 * Real.pi ^ 2)
      convert hd using 1
      rw [abs_of_pos hlt]
      have hs : 0 < Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) := Real.sqrt_pos.mpr hlt
      field_simp
    · intro r hr
      exact div_nonneg (hr₀pos.trans hr.1).le (Real.sqrt_nonneg _)

/-- The radial weight `r · helmholtzBoundRadial` is integrable on `(0, ∞)` for `x₃ ≠ 0`. -/
theorem integrableOn_radial {k : ℝ} (hk : 0 < k) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) :
    IntegrableOn (fun r : ℝ => r * helmholtzBoundRadial k x₃ r) (Ioi 0) := by
  have hπ := Real.pi_pos
  have hmeas : Measurable (fun r : ℝ => r * helmholtzBoundRadial k x₃ r) :=
    measurable_id.mul (measurable_helmholtzBoundRadial k x₃)
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (k / Real.pi) ∪ Ioi (k / Real.pi) :=
    (Ioc_union_Ioi_eq_Ioi (by positivity)).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_singular hk).div_const 2).mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 < r := hr.1
    rw [Real.norm_of_nonneg (mul_nonneg hr0.le (by unfold helmholtzBoundRadial; positivity)),
      helmholtzBoundRadial]
    have hs0 := Real.sqrt_nonneg (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)
    have hexp : Real.exp (-|x₃| * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x₃])
    rcases (Real.sqrt_nonneg |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2|).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [div_div, mul_div_assoc', mul_comm 2]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · have hexpint := (exp_neg_integrableOn_Ioi (k / Real.pi)
      (by positivity : 0 < |x₃| * Real.pi)).div_const (2 * Real.pi)
    refine hexpint.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 < r := lt_trans (by positivity) hr
    have hr' : k / Real.pi < r := hr
    have hkr : k < Real.pi * r := by rwa [div_lt_iff₀ hπ, mul_comm] at hr'
    have hlt : Real.pi ^ 2 * r ^ 2 ≤ 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 := by nlinarith
    have hsq : Real.pi * r ≤ Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * r)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have habs : |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2| = 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 :=
      abs_of_nonneg (by nlinarith)
    rw [Real.norm_of_nonneg (mul_nonneg hr0.le (by unfold helmholtzBoundRadial; positivity)),
      helmholtzBoundRadial, habs]
    have hS : 0 < Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) := lt_of_lt_of_le (by positivity) hsq
    have hexp : Real.exp (-|x₃| * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) ≤
        Real.exp (-(|x₃| * Real.pi) * r) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x₃])
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have he0 := Real.exp_pos (-(|x₃| * Real.pi) * r)
    calc r * Real.exp (-|x₃| * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) * (2 * Real.pi)
        ≤ r * Real.exp (-(|x₃| * Real.pi) * r) * (2 * Real.pi) := by gcongr
      _ = Real.exp (-(|x₃| * Real.pi) * r) * (2 * (Real.pi * r)) := by ring
      _ ≤ Real.exp (-(|x₃| * Real.pi) * r) * (2 * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) := by
        gcongr

/-- The dominating function is integrable on `ℝ²` for `x₃ ≠ 0`. -/
theorem integrable_helmholtzBound {k : ℝ} (hk : 0 < k) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) :
    Integrable (fun ξ : R2 => helmholtzBoundRadial k x₃ ‖ξ‖) := by
  rw [integrable_fun_norm_addHaar (volume : Measure R2) (f := helmholtzBoundRadial k x₃)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul]
  exact integrableOn_radial hk hx₃

theorem integrable_angularSpectrum0 {k : ℝ} (hk : 0 < k) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) :
    Integrable (angularSpectrum0 k x₃) := by
  refine (integrable_helmholtzBound hk hx₃).mono' ?_
    (Eventually.of_forall fun ξ => (norm_angularSpectrum0 k x₃ ξ).le)
  exact (by unfold angularSpectrum0 rate0; fun_prop :
    Measurable (angularSpectrum0 k x₃)).aestronglyMeasurable

end Bound

/-! ### The Weyl representation of the outgoing Helmholtz kernel -/

section Weyl

theorem tendsto_angularSpectrumC {k : ℝ} (hk : 0 < k) (x₃ : ℝ) {ξ : R2}
    (hξ : ‖ξ‖ ≠ k / (2 * Real.pi)) :
    Tendsto (fun γ : ℝ => angularSpectrumC ((γ : ℂ) - (k : ℂ) * I) x₃ ξ) (𝓝[>] 0)
      (𝓝 (angularSpectrum0 k x₃ ξ)) := by
  have ht := rate0_ne_zero hk hξ
  have hφ : ContinuousAt (fun z : ℂ => Complex.exp (-((|x₃| : ℝ) : ℂ) * z) / (2 * z))
      (rate0 k ξ) :=
    (by fun_prop : ContinuousAt (fun z : ℂ => Complex.exp (-((|x₃| : ℝ) : ℂ) * z)) _).div
      (by fun_prop) (mul_ne_zero two_ne_zero ht)
  exact hφ.tendsto.comp (tendsto_rateC hk ξ)

theorem tendsto_yukawaC (k : ℝ) (x : R2) (x₃ : ℝ) :
    Tendsto (fun γ : ℝ => yukawaC ((γ : ℂ) - (k : ℂ) * I) x x₃) (𝓝[>] 0)
      (𝓝 (helmholtzKernel k x x₃)) := by
  have hc : Continuous (fun γ : ℝ => yukawaC ((γ : ℂ) - (k : ℂ) * I) x x₃) := by
    unfold yukawaC; fun_prop
  have h0 : yukawaC (((0 : ℝ) : ℂ) - (k : ℂ) * I) x x₃ = helmholtzKernel k x x₃ := by
    rw [yukawaC, helmholtzKernel]
    congr 2
    push_cast
    ring
  exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Weyl (angular-spectrum) representation of the outgoing Helmholtz kernel:** for `k > 0`,
`x₃ ≠ 0` and every `x' ∈ ℝ²`,
`e^{ikρ}/(4πρ) = ∫_{ℝ²} e^{2πi⟨ξ, x'⟩} e^{-|x₃| t(ξ)} / (2 t(ξ)) dξ`, with
`t(ξ) = √((4π²|ξ|² - k²)₊) - i √((k² - 4π²|ξ|²)₊)`. -/
theorem helmholtzKernel_eq_integral_angularSpectrum0 {k : ℝ} (hk : 0 < k) {x₃ : ℝ}
    (hx₃ : x₃ ≠ 0) (x : R2) :
    helmholtzKernel k x x₃ =
      ∫ ξ : R2, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) * angularSpectrum0 k x₃ ξ := by
  have hlim : Tendsto (fun γ : ℝ => ∫ ξ : R2, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
      angularSpectrumC ((γ : ℂ) - (k : ℂ) * I) x₃ ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ : R2, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
        angularSpectrum0 k x₃ ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => helmholtzBoundRadial k x₃ ‖ξ‖) ?_ ?_ (integrable_helmholtzBound hk hx₃) ?_
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact (by unfold angularSpectrumC rateC; fun_prop : Measurable (fun ξ : R2 =>
        Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
          angularSpectrumC ((γ : ℂ) - (k : ℂ) * I) x₃ ξ)).aestronglyMeasurable
    · refine Eventually.of_forall fun γ => ?_
      filter_upwards [ae_ne_ewald k] with ξ hξ
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact norm_angularSpectrumC_le_helmholtzBound γ hk x₃ hξ
    · filter_upwards [ae_ne_ewald k] with ξ hξ
      exact (tendsto_angularSpectrumC hk x₃ hξ).const_mul _
  have hweyl : (fun γ : ℝ => yukawaC ((γ : ℂ) - (k : ℂ) * I) x x₃) =ᶠ[𝓝[>] 0]
      (fun γ : ℝ => ∫ ξ : R2, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
        angularSpectrumC ((γ : ℂ) - (k : ℂ) * I) x₃ ξ) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact yukawaC_eq_integral_angularSpectrumC (by simpa using hγ) hx₃ x
  exact tendsto_nhds_unique ((tendsto_yukawaC k x x₃).congr' hweyl) hlim

end Weyl

end MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
