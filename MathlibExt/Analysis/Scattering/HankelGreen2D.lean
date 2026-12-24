/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# The 2D outgoing Green's function: Hankel `H₀⁽¹⁾`, far fields of volume potentials

Diffraction-tomography link 5 (2D Helmholtz), rung R5a: the forward-theory layer in the plane.

The Hankel function of the first kind and order zero is defined on `(0, ∞)` through Hankel's
absolutely convergent integral (Watson, *A Treatise on the Theory of Bessel Functions*,
Ch. VII, the integral behind Hankel's asymptotic expansion, at order `ν = 0`):

`H₀⁽¹⁾(r) = √(2/(π r)) e^{i(r - π/4)} π^{-1/2} ∫₀^∞ e^{-u} u^{-1/2} (1 + i u / (2r))^{-1/2} du`.

This form suits Lean: the integrand is dominated by the Gamma weight `e^{-u} u^{-1/2}`, so the
far-field asymptotics come with an explicit remainder from a one-line kernel estimate.

## Main definitions

* `hankelInt z`: Hankel's integral, on all of `ℂ` (estimates on the closed upper half-plane).
* `hankel0 r`: `H₀⁽¹⁾(r)`; `hankelLead r = √(2/(π r)) e^{i(r - π/4)}`.
* `green2D k x = (i/4) H₀⁽¹⁾(k |x|)`, the outgoing fundamental solution of `Δ + k²` in `ℝ²`.
* `volumePotential2D k s x = ∫ Φ_k(x - y) s(y) dy`.
* `farField2D k s θ = e^{iπ/4} (8πk)^{-1/2} ∫ e^{-ik θ·y} s(y) dy`.

## Main results

* `norm_hankelInt_sub_le`: `‖hankelInt z - √π‖ ≤ √π / (8 |z|)` for `Im z ≥ 0`.
* `norm_hankel0_sub_hankelLead_le`: `‖H₀⁽¹⁾(r) - √(2/(πr)) e^{i(r-π/4)}‖ ≤ √(2/(πr)) / (8r)`.
* `norm_hankel0_le`: `‖H₀⁽¹⁾(r)‖ ≤ √(2/(π r))`.
* `I_div_four_mul_hankelLead`: `(i/4)` times the leading term of `H₀⁽¹⁾(kρ)` is
  `e^{iπ/4} (8πk)^{-1/2} e^{ikρ} / √ρ`.
* `norm_green2D_sub_farFieldKernel2D_le`: pointwise `O(|x|^{-3/2})` far-field estimate of
  `Φ_k(x - y)` for `|y| ≤ R ≤ |x|/2`, explicit constant `farFieldConst2D k R`.
* `norm_volumePotential2D_sub_farField2D_le`: for `s ∈ L¹` supported in `closedBall 0 R`,
  `|u(x) - e^{ik|x|} |x|^{-1/2} A(x̂)| ≤ C(k,R) ‖s‖₁ |x|^{-3/2}` for `|x| ≥ 2R`, uniformly in `x̂`.
* `tendsto_volumePotential2D_farField2D`: `√r e^{-ikr} u(rθ) → A(θ)` along each unit `θ`.
* `integrable_green2D_mul`: the potential's integrand is integrable for `|x| ≥ 2R`.
* `norm_hankelInt_le_rpow`, `norm_hankel0_le_rpow`: `‖H₀⁽¹⁾(r)‖ ≤ C_θ r^{-(1/2-θ)}` for all
  `r > 0`, `0 ≤ θ < 1/2` (rung R5b: the singularity at `0` is integrable).
* `norm_green2D_le_rpow`, `integrableOn_green2D_ball`: `Φ_k` is integrable on balls.
* `integrable_green2D_mul_of_bounded`: for bounded measurable `s` with bounded support, the
  volume potential's integrand is integrable at every `x ∈ ℝ²`.

## Not here (next rungs)

The Bessel ODE / `(Δ + k²) Φ_k = -δ`, the exact logarithmic singularity at `0`, the
identification of `Re H₀⁽¹⁾` with the power series `J₀`, the 2D Rellich lemma,
Lippmann-Schwinger and Runge.
-/

set_option autoImplicit false

@[expose] public section

open scoped RealInnerProductSpace
open MeasureTheory Complex Filter Topology Set

namespace MathlibExt.Analysis.Scattering.HankelGreen2D

/-- The Hankel kernel `(1 + i u / (2 z))^{-1/2}` (principal branch). -/
noncomputable def hankelKernel (z : ℂ) (u : ℝ) : ℂ :=
  (1 + I * (u : ℂ) / (2 * z)) ^ (-(1 / 2 : ℂ))

theorem re_I_mul_div_nonneg {z : ℂ} (hz : 0 ≤ z.im) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (I * (u : ℂ) / (2 * z)).re := by
  rw [Complex.div_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  norm_num
  exact div_nonneg (mul_nonneg hu (mul_nonneg (by norm_num) hz))
    (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))

theorem norm_one_add_cpow_le_one {ζ : ℂ} (hζ : 0 ≤ ζ.re) {c : ℝ} (hc : c ≤ 0) :
    ‖(1 + ζ) ^ (c : ℂ)‖ ≤ 1 := by
  have hre : 1 ≤ (1 + ζ).re := by simp; linarith
  have hne : (1 + ζ) ≠ 0 := by
    intro h; rw [h] at hre; simp at hre; linarith
  rw [Complex.norm_cpow_of_ne_zero hne]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
  exact Real.rpow_le_one_of_one_le_of_nonpos ((hre.trans (Complex.re_le_norm _))) hc

theorem one_add_mem_slitPlane {ζ : ℂ} (hζ : 0 ≤ ζ.re) : 1 + ζ ∈ Complex.slitPlane := by
  left; simp; linarith

/-- `‖(1 + ζ)^{-1/2} - 1‖ ≤ ‖ζ‖ / 2` on the closed right half-plane. -/
theorem norm_one_add_cpow_neg_half_sub_one_le {ζ : ℂ} (hζ : 0 ≤ ζ.re) :
    ‖(1 + ζ) ^ (-(1 / 2 : ℂ)) - 1‖ ≤ 1 / 2 * ‖ζ‖ := by
  set S : Set ℂ := {w | 0 ≤ w.re}
  have hS : Convex ℝ S := (convex_halfSpace_ge (f := fun w : ℂ => w.re)
    Complex.reLm.isLinear 0)
  have hd : ∀ w ∈ S, HasDerivWithinAt (fun w : ℂ => (1 + w) ^ (-(1 / 2 : ℂ)))
      ((-(1 / 2 : ℂ)) * (1 + w) ^ (-(1 / 2 : ℂ) - 1) * 1) S w := by
    intro w hw
    exact (((hasDerivAt_id w).const_add 1).cpow_const (one_add_mem_slitPlane hw)).hasDerivWithinAt
  have hb : ∀ w ∈ S, ‖(-(1 / 2 : ℂ)) * (1 + w) ^ (-(1 / 2 : ℂ) - 1) * 1‖ ≤ 1 / 2 := by
    intro w hw
    have h32 : (-(1 / 2 : ℂ) - 1) = ((-(3 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [h32, mul_one, norm_mul]
    have := norm_one_add_cpow_le_one (ζ := w) hw (c := -(3 / 2)) (by norm_num)
    have h12 : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by simp
    rw [h12]; linarith
  have h0 : (0 : ℂ) ∈ S := by simp [S]
  have := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb h0 hζ
  simpa using this

theorem norm_hankelKernel_le_one {z : ℂ} (hz : 0 ≤ z.im) {u : ℝ} (hu : 0 ≤ u) :
    ‖hankelKernel z u‖ ≤ 1 := by
  have h := norm_one_add_cpow_le_one (re_I_mul_div_nonneg hz hu) (c := -(1 / 2)) (by norm_num)
  simpa [hankelKernel] using h

theorem norm_hankelKernel_sub_one_le {z : ℂ} (hz : 0 ≤ z.im) {u : ℝ} (hu : 0 ≤ u) :
    ‖hankelKernel z u - 1‖ ≤ u / (4 * ‖z‖) := by
  have h := norm_one_add_cpow_neg_half_sub_one_le (re_I_mul_div_nonneg hz hu)
  refine h.trans (le_of_eq ?_)
  rcases eq_or_ne z 0 with rfl | h0
  · simp
  rw [norm_div, norm_mul, norm_mul]
  simp [Complex.norm_real, abs_of_nonneg hu]
  field_simp
  ring

/-! ### The Hankel integral -/

/-- The Gamma weight `e^{-u} u^{-1/2}` of Hankel's integral. -/
noncomputable def hankelWeight (u : ℝ) : ℝ := Real.exp (-u) * u ^ ((1 / 2 : ℝ) - 1)

theorem hankelWeight_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ hankelWeight u :=
  mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu _)

theorem integrableOn_hankelWeight : IntegrableOn hankelWeight (Ioi 0) :=
  Real.GammaIntegral_convergent (by norm_num)

theorem integral_hankelWeight : ∫ u in Ioi 0, hankelWeight u = Real.sqrt Real.pi := by
  rw [← Real.Gamma_one_half_eq, Real.Gamma_eq_integral (by norm_num)]; rfl

theorem mul_hankelWeight {u : ℝ} (hu : 0 < u) :
    u * hankelWeight u = Real.exp (-u) * u ^ ((3 / 2 : ℝ) - 1) := by
  unfold hankelWeight
  have : u ^ ((3 / 2 : ℝ) - 1) = u ^ (1 : ℝ) * u ^ ((1 / 2 : ℝ) - 1) := by
    rw [← Real.rpow_add hu]; norm_num
  rw [this, Real.rpow_one]; ring

theorem integral_mul_hankelWeight :
    ∫ u in Ioi 0, u * hankelWeight u = Real.sqrt Real.pi / 2 := by
  have h32 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    have : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  rw [← h32, Real.Gamma_eq_integral (by norm_num)]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => mul_hankelWeight hu

theorem integrableOn_mul_hankelWeight : IntegrableOn (fun u => u * hankelWeight u) (Ioi 0) :=
  (Real.GammaIntegral_convergent (s := 3 / 2) (by norm_num)).congr_fun
    (fun u hu => (mul_hankelWeight hu).symm) measurableSet_Ioi

/-- Hankel's integral `∫₀^∞ e^{-u} u^{-1/2} (1 + i u / (2 z))^{-1/2} du`. -/
noncomputable def hankelInt (z : ℂ) : ℂ :=
  ∫ u in Ioi 0, (hankelWeight u : ℂ) * hankelKernel z u

theorem measurable_hankelKernel_uncurry :
    Measurable (fun p : ℂ × ℝ => hankelKernel p.1 p.2) := by
  unfold hankelKernel; fun_prop

theorem measurable_hankelInt : Measurable hankelInt := by
  have hm : Measurable (fun p : ℂ × ℝ => (hankelWeight p.2 : ℂ) * hankelKernel p.1 p.2) := by
    have : Measurable hankelWeight := by unfold hankelWeight; fun_prop
    exact (Complex.measurable_ofReal.comp (this.comp measurable_snd)).mul
      measurable_hankelKernel_uncurry
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

theorem integrableOn_hankel {z : ℂ} (hz : 0 ≤ z.im) :
    IntegrableOn (fun u => (hankelWeight u : ℂ) * hankelKernel z u) (Ioi 0) := by
  refine Integrable.mono' integrableOn_hankelWeight ?_ ?_
  · have : Measurable hankelWeight := by unfold hankelWeight; fun_prop
    exact ((Complex.measurable_ofReal.comp this).mul
      (measurable_hankelKernel_uncurry.comp (measurable_const.prodMk measurable_id))
      ).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hankelWeight_nonneg (le_of_lt hu))]
    exact mul_le_of_le_one_right (hankelWeight_nonneg (le_of_lt hu))
      (norm_hankelKernel_le_one hz (le_of_lt hu))

theorem integral_hankelWeight_complex :
    ∫ u in Ioi 0, (hankelWeight u : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  rw [integral_complex_ofReal, integral_hankelWeight]

theorem norm_hankelInt_le {z : ℂ} (hz : 0 ≤ z.im) : ‖hankelInt z‖ ≤ Real.sqrt Real.pi := by
  rw [← integral_hankelWeight]
  refine norm_integral_le_of_norm_le integrableOn_hankelWeight
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hankelWeight_nonneg (le_of_lt hu))]
  exact mul_le_of_le_one_right (hankelWeight_nonneg (le_of_lt hu))
    (norm_hankelKernel_le_one hz (le_of_lt hu))

/-- First-order Hankel asymptotics, with an explicit constant: on the closed upper half-plane,
`‖∫₀^∞ e^{-u} u^{-1/2} (1 + iu/(2z))^{-1/2} du - √π‖ ≤ √π / (8 ‖z‖)`. -/
theorem norm_hankelInt_sub_le {z : ℂ} (hz : 0 ≤ z.im) :
    ‖hankelInt z - (Real.sqrt Real.pi : ℂ)‖ ≤ Real.sqrt Real.pi / (8 * ‖z‖) := by
  have hsub : hankelInt z - (Real.sqrt Real.pi : ℂ) =
      ∫ u in Ioi 0, (hankelWeight u : ℂ) * (hankelKernel z u - 1) := by
    rw [← integral_hankelWeight_complex, hankelInt]
    simp_rw [mul_sub, mul_one]
    exact (integral_sub (integrableOn_hankel hz) (integrableOn_hankelWeight.ofReal (𝕜 := ℂ))).symm
  have hval : ∫ u in Ioi 0, u * hankelWeight u / (4 * ‖z‖) =
      Real.sqrt Real.pi / (8 * ‖z‖) := by
    rw [integral_div, integral_mul_hankelWeight]; field_simp; ring
  rw [hsub, ← hval]
  refine norm_integral_le_of_norm_le (integrableOn_mul_hankelWeight.div_const _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hankelWeight_nonneg (le_of_lt hu))]
  calc hankelWeight u * ‖hankelKernel z u - 1‖ ≤ hankelWeight u * (u / (4 * ‖z‖)) :=
        mul_le_mul_of_nonneg_left (norm_hankelKernel_sub_one_le hz (le_of_lt hu))
          (hankelWeight_nonneg (le_of_lt hu))
    _ = u * hankelWeight u / (4 * ‖z‖) := by ring

/-! ### The Hankel function `H₀⁽¹⁾` on `(0, ∞)` -/

/-- Leading term `√(2/(π r)) e^{i (r - π/4)}` of `H₀⁽¹⁾(r)`. -/
noncomputable def hankelLead (r : ℝ) : ℂ :=
  (Real.sqrt (2 / (Real.pi * r)) : ℂ) * Complex.exp (((r - Real.pi / 4 : ℝ) : ℂ) * I)

/-- The Hankel function of the first kind and order zero on `(0, ∞)`, through Hankel's integral
`H₀⁽¹⁾(r) = √(2/(π r)) e^{i(r - π/4)} π^{-1/2} ∫₀^∞ e^{-u} u^{-1/2} (1 + iu/(2r))^{-1/2} du`. -/
noncomputable def hankel0 (r : ℝ) : ℂ :=
  hankelLead r * hankelInt r / (Real.sqrt Real.pi : ℂ)

theorem norm_hankelLead (r : ℝ) : ‖hankelLead r‖ = Real.sqrt (2 / (Real.pi * r)) := by
  rw [hankelLead, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem measurable_hankel0 : Measurable hankel0 := by
  have h := measurable_hankelInt.comp Complex.measurable_ofReal
  unfold hankel0 hankelLead
  exact (by fun_prop : Measurable fun r : ℝ => (Real.sqrt (2 / (Real.pi * r)) : ℂ) *
    Complex.exp (((r - Real.pi / 4 : ℝ) : ℂ) * I)).mul h |>.div_const _

theorem norm_hankel0_le (r : ℝ) : ‖hankel0 r‖ ≤ Real.sqrt (2 / (Real.pi * r)) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [hankel0, norm_div, norm_mul, norm_hankelLead, Complex.norm_real,
    Real.norm_of_nonneg hpi.le, div_le_iff₀ hpi]
  exact mul_le_mul_of_nonneg_left (norm_hankelInt_le (by simp)) (Real.sqrt_nonneg _)

/-- **Far-field asymptotics of `H₀⁽¹⁾`** with an explicit remainder:
`‖H₀⁽¹⁾(r) - √(2/(π r)) e^{i(r - π/4)}‖ ≤ √(2/(π r)) / (8 r)` for `r > 0`. -/
theorem norm_hankel0_sub_hankelLead_le {r : ℝ} (hr : 0 < r) :
    ‖hankel0 r - hankelLead r‖ ≤ Real.sqrt (2 / (Real.pi * r)) / (8 * r) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hpi' : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have heq : hankel0 r - hankelLead r =
      hankelLead r * (hankelInt r - (Real.sqrt Real.pi : ℂ)) / (Real.sqrt Real.pi : ℂ) := by
    rw [hankel0]; field_simp
  rw [heq, norm_div, norm_mul, norm_hankelLead, Complex.norm_real, Real.norm_of_nonneg hpi.le]
  have hb := norm_hankelInt_sub_le (z := (r : ℂ)) (by simp)
  rw [Complex.norm_real, Real.norm_of_nonneg hr.le] at hb
  rw [div_le_iff₀ hpi]
  calc Real.sqrt (2 / (Real.pi * r)) * ‖hankelInt ↑r - ↑(Real.sqrt Real.pi)‖
      ≤ Real.sqrt (2 / (Real.pi * r)) * (Real.sqrt Real.pi / (8 * r)) :=
        mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 / (Real.pi * r)) / (8 * r) * Real.sqrt Real.pi := by ring

/-! ### Elementary estimates -/

theorem norm_exp_mul_I_sub_le (α β : ℝ) :
    ‖Complex.exp ((α : ℂ) * I) - Complex.exp ((β : ℂ) * I)‖ ≤ |α - β| := by
  have h : Complex.exp ((α : ℂ) * I) - Complex.exp ((β : ℂ) * I) =
      Complex.exp ((β : ℂ) * I) * (Complex.exp (I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq (Real.norm_eq_abs _))

theorem sqrt_div_four_eq {k : ℝ} (hk : 0 < k) :
    Real.sqrt (2 / (Real.pi * k)) / 4 = 1 / Real.sqrt (8 * Real.pi * k) := by
  have hpk : 0 < Real.pi * k := mul_pos Real.pi_pos hk
  have h : Real.sqrt (8 * Real.pi * k) * Real.sqrt (2 / (Real.pi * k)) = 4 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show 8 * Real.pi * k * (2 / (Real.pi * k)) = 4 ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by norm_num)
  have h8 : 0 < Real.sqrt (8 * Real.pi * k) := Real.sqrt_pos.2 (by positivity)
  rw [eq_div_iff h8.ne']
  linarith

/-- Real-variable core of the far-field geometry: `0 ≤ ρ - a`, `(ρ - a)(ρ + a) ≤ R²` and
`ρ + a ≥ X` give `|ρ - a| ≤ R² / X`. -/
theorem abs_sub_le_of_sq_sub {ρ a X R : ℝ} (hX : 0 < X)
    (hsum : X ≤ ρ + a) (hD0 : 0 ≤ ρ ^ 2 - a ^ 2) (hD : ρ ^ 2 - a ^ 2 ≤ R ^ 2) :
    |ρ - a| ≤ R ^ 2 / X := by
  have hge : 0 ≤ ρ - a := by nlinarith
  rw [abs_of_nonneg hge, le_div_iff₀ hX]
  nlinarith

/-! ### The 2D outgoing Green's function -/

/-- The plane `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- The outgoing fundamental solution `Φ_k(x) = (i/4) H₀⁽¹⁾(k |x|)` of `Δ + k²` in `ℝ²`. -/
noncomputable def green2D (k : ℝ) (x : R2) : ℂ := I / 4 * hankel0 (k * ‖x‖)

/-- The 2D volume potential `u(x) = ∫ Φ_k(x - y) s(y) dy`. -/
noncomputable def volumePotential2D (k : ℝ) (s : R2 → ℂ) (x : R2) : ℂ :=
  ∫ y, green2D k (x - y) * s y

/-- The 2D far-field coefficient `e^{iπ/4} / √(8πk)`. -/
noncomputable def farFieldCoeff2D (k : ℝ) : ℂ :=
  Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I) / (Real.sqrt (8 * Real.pi * k) : ℂ)

/-- The 2D far-field amplitude `A(θ) = e^{iπ/4}/√(8πk) ∫ e^{-ik θ·y} s(y) dy`. -/
noncomputable def farField2D (k : ℝ) (s : R2 → ℂ) (θ : R2) : ℂ :=
  farFieldCoeff2D k * ∫ y, Complex.exp (((-(k * ⟪θ, y⟫)) : ℝ) * I) * s y

theorem measurable_green2D (k : ℝ) : Measurable (green2D k) := by
  unfold green2D
  exact measurable_const.mul (measurable_hankel0.comp (by fun_prop))

theorem norm_farFieldCoeff2D (k : ℝ) :
    ‖farFieldCoeff2D k‖ = 1 / Real.sqrt (8 * Real.pi * k) := by
  rw [farFieldCoeff2D, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- `(i/4) × leading term of H₀⁽¹⁾(kρ)` is the 2D far-field kernel `c_k e^{ikρ} / √ρ`. -/
theorem I_div_four_mul_hankelLead {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) :
    I / 4 * hankelLead (k * ρ) = farFieldCoeff2D k *
      Complex.exp (((k * ρ : ℝ) : ℂ) * I) / (Real.sqrt ρ : ℂ) := by
  have hpk : 0 < Real.pi * k := mul_pos Real.pi_pos hk
  have hsq : Real.sqrt (2 / (Real.pi * (k * ρ))) =
      4 * (1 / Real.sqrt (8 * Real.pi * k)) / Real.sqrt ρ := by
    have e1 : 2 / (Real.pi * (k * ρ)) = 2 / (Real.pi * k) / ρ := by field_simp
    rw [e1, Real.sqrt_div (by positivity), ← sqrt_div_four_eq hk]; ring
  have hexp0 := (Complex.exp_add (↑Real.pi / 2 * I) (((k * ρ - Real.pi / 4 : ℝ) : ℂ) * I)).symm
  rw [Complex.exp_pi_div_two_mul_I] at hexp0
  have hexp : I * Complex.exp (((k * ρ - Real.pi / 4 : ℝ) : ℂ) * I) =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I) * Complex.exp (((k * ρ : ℝ) : ℂ) * I) := by
    rw [hexp0, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hankelLead, farFieldCoeff2D, hsq]
  push_cast at hexp ⊢
  linear_combination (1 / ((Real.sqrt (8 * Real.pi * k) : ℂ) * (Real.sqrt ρ : ℂ))) * hexp

/-! ### Far-field expansion of the 2D volume potential -/

theorem half_sqrt_le_sqrt {X ρ : ℝ} (hX : 0 ≤ X) (hρ : X / 2 ≤ ρ) :
    Real.sqrt X / 2 ≤ Real.sqrt ρ := by
  rw [Real.le_sqrt (by positivity) (by linarith), div_pow, Real.sq_sqrt hX]; linarith

theorem abs_inv_sqrt_sub_le {X ρ R : ℝ} (hX : 0 < X) (hρ : X / 2 ≤ ρ) (h : |ρ - X| ≤ R) :
    |1 / Real.sqrt ρ - 1 / Real.sqrt X| ≤ 2 * R / (X * Real.sqrt X) := by
  have hq : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
  have hp2 := half_sqrt_le_sqrt hX.le hρ
  have hp : 0 < Real.sqrt ρ := by linarith
  have hρ' : ρ = Real.sqrt ρ ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hX' : X = Real.sqrt X ^ 2 := (Real.sq_sqrt hX.le).symm
  set p := Real.sqrt ρ
  set q := Real.sqrt X
  rw [div_sub_div _ _ hp.ne' hq.ne', abs_div, abs_of_pos (mul_pos hp hq),
    div_le_div_iff₀ (mul_pos hp hq) (by positivity)]
  have hR : 0 ≤ R := (abs_nonneg _).trans h
  have h1 : |q - p| * q ≤ R := by
    have : |q - p| * (q + p) = |ρ - X| := by
      rw [hρ', hX', show p ^ 2 - q ^ 2 = -((q - p) * (q + p)) by ring, abs_neg, abs_mul,
        abs_of_pos (by linarith : 0 < q + p)]
    rw [← this] at h
    nlinarith [abs_nonneg (q - p)]
  have h2 : |1 * q - p * 1| * q = |q - p| * q := by ring_nf
  calc |1 * q - p * 1| * (X * q) = (|1 * q - p * 1| * q) * q ^ 2 := by rw [hX']; ring
    _ ≤ R * q ^ 2 := by rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ 2 * R * (p * q) := by
      nlinarith [mul_nonneg (mul_nonneg hR hq.le) (by linarith : 0 ≤ 2 * p - q)]

theorem quarter_hankel_err_le {k X ρ : ℝ} (hk : 0 < k) (hX : 0 < X) (hρ : X / 2 ≤ ρ) :
    1 / 4 * (Real.sqrt (2 / (Real.pi * (k * ρ))) / (8 * (k * ρ))) ≤
      Real.sqrt (2 / Real.pi) / (8 * k * Real.sqrt k) / (X * Real.sqrt X) := by
  have hρ0 : 0 < ρ := by linarith
  have hq : 0 < Real.sqrt X := Real.sqrt_pos.2 hX
  have hp2 := half_sqrt_le_sqrt hX.le hρ
  have hp : 0 < Real.sqrt ρ := by linarith
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have e : Real.sqrt (2 / (Real.pi * (k * ρ))) =
      Real.sqrt (2 / Real.pi) / (Real.sqrt k * Real.sqrt ρ) := by
    rw [← Real.sqrt_mul hk.le, ← Real.sqrt_div (by positivity)]; congr 1; field_simp
  rw [e]
  have hA : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  have key : X * Real.sqrt X ≤ 4 * (ρ * Real.sqrt ρ) := by nlinarith
  have lhs : 1 / 4 * (Real.sqrt (2 / Real.pi) / (Real.sqrt k * Real.sqrt ρ) / (8 * (k * ρ))) =
      Real.sqrt (2 / Real.pi) / (32 * k * Real.sqrt k * (ρ * Real.sqrt ρ)) := by
    field_simp; ring
  rw [lhs, div_div]
  refine div_le_div_of_nonneg_left hA (by positivity) ?_
  have h8 : 0 ≤ 8 * k * Real.sqrt k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key h8]

/-- The constant of the 2D far-field remainder for sources supported in `closedBall 0 R`. -/
noncomputable def farFieldConst2D (k R : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) / (8 * k * Real.sqrt k) +
    (2 * R + k * R ^ 2) / Real.sqrt (8 * Real.pi * k)

/-- The far-field kernel `c_k e^{ik|x|} |x|^{-1/2} e^{-ik x̂·y}`. -/
noncomputable def farFieldKernel2D (k : ℝ) (x y : R2) : ℂ :=
  farFieldCoeff2D k * Complex.exp (((k * ‖x‖ : ℝ) : ℂ) * I) / (Real.sqrt ‖x‖ : ℂ) *
    Complex.exp (((-(k * ⟪‖x‖⁻¹ • x, y⟫)) : ℝ) * I)

/-- **Pointwise far-field estimate of the 2D Green's function**: for `|y| ≤ R` and
`|x| ≥ 2R`, `|Φ_k(x - y) - c_k e^{ik|x|} |x|^{-1/2} e^{-ik x̂·y}| ≤ C(k, R) |x|^{-3/2}`. -/
theorem norm_green2D_sub_farFieldKernel2D_le {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R) {x y : R2}
    (hx : 0 < ‖x‖) (hxR : 2 * R ≤ ‖x‖) (hy : ‖y‖ ≤ R) :
    ‖green2D k (x - y) - farFieldKernel2D k x y‖ ≤
      farFieldConst2D k R / (‖x‖ * Real.sqrt ‖x‖) := by
  set X := ‖x‖ with hXdef
  set ρ := ‖x - y‖ with hρdef
  set t := ⟪x, y⟫ with htdef
  set a := X - t / X with hadef
  have hρX : X / 2 ≤ ρ := by
    have := norm_sub_norm_le x y; linarith
  have hρ0 : 0 < ρ := by linarith
  have hρabs : |ρ - X| ≤ R := by
    have h := abs_norm_sub_norm_le (x - y) x
    rw [show x - y - x = -y by abel, norm_neg] at h
    exact h.trans hy
  have hcs : |t| ≤ X * ‖y‖ := abs_real_inner_le_norm x y
  have htX : t / X ≤ ‖y‖ := by
    rw [div_le_iff₀ hx]; nlinarith [le_abs_self t]
  have ha : X / 2 ≤ a := by simp only [hadef]; linarith
  have hρsq : ρ ^ 2 = X ^ 2 - 2 * t + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hD : ρ ^ 2 - a ^ 2 = ‖y‖ ^ 2 - (t / X) ^ 2 := by
    rw [hρsq, hadef]; field_simp; ring
  have ht2 : (t / X) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have := abs_le_abs_of_nonneg (abs_nonneg t) hcs
    nlinarith [sq_abs t, abs_nonneg t, norm_nonneg y]
  have hρa : |ρ - a| ≤ R ^ 2 / X :=
    abs_sub_le_of_sq_sub hx (by linarith) (by rw [hD]; nlinarith [sq_nonneg (t / X)])
      (by rw [hD]; nlinarith [norm_nonneg y, sq_nonneg (t / X)])
  -- decomposition
  set c := farFieldCoeff2D k
  have hsρ : (Real.sqrt ρ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hρ0).ne'
  have hsX : (Real.sqrt X : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hx).ne'
  have hinner : ⟪‖x‖⁻¹ • x, y⟫ = t / X := by rw [real_inner_smul_left]; ring
  have hker : farFieldKernel2D k x y =
      c * Complex.exp (((k * a : ℝ) : ℂ) * I) / (Real.sqrt X : ℂ) := by
    have hexp : Complex.exp (((k * X : ℝ) : ℂ) * I) *
        Complex.exp (((-(k * (t / X))) : ℝ) * I) = Complex.exp (((k * a : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; simp only [hadef]; push_cast; ring
    rw [farFieldKernel2D, hinner, ← hXdef, ← hexp]; ring
  have hgreen : green2D k (x - y) = I / 4 * (hankel0 (k * ρ) - hankelLead (k * ρ)) +
      c * Complex.exp (((k * ρ : ℝ) : ℂ) * I) / (Real.sqrt ρ : ℂ) := by
    rw [green2D, ← I_div_four_mul_hankelLead hk hρ0]; ring
  have hsplit : green2D k (x - y) - farFieldKernel2D k x y =
      I / 4 * (hankel0 (k * ρ) - hankelLead (k * ρ)) +
      c * (Complex.exp (((k * ρ : ℝ) : ℂ) * I) * (((1 / Real.sqrt ρ - 1 / Real.sqrt X : ℝ)) : ℂ) +
        (Complex.exp (((k * ρ : ℝ) : ℂ) * I) - Complex.exp (((k * a : ℝ) : ℂ) * I)) *
          ((1 / Real.sqrt X : ℝ) : ℂ)) := by
    rw [hgreen, hker]; push_cast; field_simp; ring
  rw [hsplit]
  -- the three estimates
  have e1 : ‖I / 4 * (hankel0 (k * ρ) - hankelLead (k * ρ))‖ ≤
      Real.sqrt (2 / Real.pi) / (8 * k * Real.sqrt k) / (X * Real.sqrt X) := by
    rw [norm_mul, show ‖I / 4‖ = 1 / 4 by simp]
    exact (mul_le_mul_of_nonneg_left (norm_hankel0_sub_hankelLead_le (mul_pos hk hρ0))
      (by norm_num)).trans (quarter_hankel_err_le hk hx hρX)
  have e2 : ‖Complex.exp (((k * ρ : ℝ) : ℂ) * I) * (((1 / Real.sqrt ρ - 1 / Real.sqrt X : ℝ)) : ℂ)‖
      ≤ 2 * R / (X * Real.sqrt X) := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_inv_sqrt_sub_le hx hρX hρabs
  have e3 : ‖(Complex.exp (((k * ρ : ℝ) : ℂ) * I) - Complex.exp (((k * a : ℝ) : ℂ) * I)) *
      ((1 / Real.sqrt X : ℝ) : ℂ)‖ ≤ k * R ^ 2 / (X * Real.sqrt X) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hq : 0 < Real.sqrt X := Real.sqrt_pos.2 hx
    calc ‖Complex.exp (((k * ρ : ℝ) : ℂ) * I) - Complex.exp (((k * a : ℝ) : ℂ) * I)‖ *
          (1 / Real.sqrt X) ≤ k * (R ^ 2 / X) * (1 / Real.sqrt X) := by
          refine mul_le_mul_of_nonneg_right ((norm_exp_mul_I_sub_le _ _).trans ?_) (by positivity)
          rw [← mul_sub, abs_mul, abs_of_pos hk]
          exact mul_le_mul_of_nonneg_left hρa hk.le
      _ = k * R ^ 2 / (X * Real.sqrt X) := by field_simp
  have hc : ‖c‖ = 1 / Real.sqrt (8 * Real.pi * k) := norm_farFieldCoeff2D k
  have hXX : 0 < X * Real.sqrt X := mul_pos hx (Real.sqrt_pos.2 hx)
  calc _ ≤ ‖I / 4 * (hankel0 (k * ρ) - hankelLead (k * ρ))‖ + ‖c‖ *
          (‖Complex.exp (((k * ρ : ℝ) : ℂ) * I) * (((1 / Real.sqrt ρ - 1 / Real.sqrt X : ℝ)) : ℂ)‖
          + ‖(Complex.exp (((k * ρ : ℝ) : ℂ) * I) - Complex.exp (((k * a : ℝ) : ℂ) * I)) *
            ((1 / Real.sqrt X : ℝ) : ℂ)‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ Real.sqrt (2 / Real.pi) / (8 * k * Real.sqrt k) / (X * Real.sqrt X) +
          1 / Real.sqrt (8 * Real.pi * k) * (2 * R / (X * Real.sqrt X) +
            k * R ^ 2 / (X * Real.sqrt X)) := by
        rw [hc]
        exact add_le_add e1 (mul_le_mul_of_nonneg_left (add_le_add e2 e3) (by positivity))
    _ = farFieldConst2D k R / (X * Real.sqrt X) := by
        rw [farFieldConst2D]; field_simp

theorem continuous_farFieldKernel2D (k : ℝ) (x : R2) : Continuous (farFieldKernel2D k x) := by
  unfold farFieldKernel2D; fun_prop

theorem norm_farFieldKernel2D (k : ℝ) (x y : R2) :
    ‖farFieldKernel2D k x y‖ = 1 / Real.sqrt (8 * Real.pi * k) / Real.sqrt ‖x‖ := by
  rw [farFieldKernel2D, norm_mul, norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp_ofReal_mul_I, norm_farFieldCoeff2D, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  ring

/-- **Far-field expansion of the 2D volume potential**, uniform in the direction and with an
explicit rate: for `k > 0`, `s ∈ L¹(ℝ²)` vanishing outside `closedBall 0 R` and `|x| ≥ 2R`,
`|u(x) - e^{ik|x|} |x|^{-1/2} A(x̂)| ≤ C(k, R) ‖s‖₁ |x|^{-3/2}`, where
`u(x) = ∫ Φ_k(x - y) s(y) dy` and `A(θ) = e^{iπ/4} (8πk)^{-1/2} ∫ e^{-ik θ·y} s(y) dy`. -/
theorem norm_volumePotential2D_sub_farField2D_le {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R)
    {s : R2 → ℂ} (hs : Integrable s) (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {x : R2}
    (hx : 0 < ‖x‖) (hxR : 2 * R ≤ ‖x‖) :
    ‖volumePotential2D k s x - Complex.exp (((k * ‖x‖ : ℝ) : ℂ) * I) / (Real.sqrt ‖x‖ : ℂ) *
        farField2D k s (‖x‖⁻¹ • x)‖ ≤
      farFieldConst2D k R / (‖x‖ * Real.sqrt ‖x‖) * ∫ y, ‖s y‖ := by
  set K := farFieldConst2D k R / (‖x‖ * Real.sqrt ‖x‖)
  set f₁ : R2 → ℂ := fun y => (green2D k (x - y) - farFieldKernel2D k x y) * s y
  set f₂ : R2 → ℂ := fun y => farFieldKernel2D k x y * s y
  have hb₁ : ∀ y, ‖f₁ y‖ ≤ K * ‖s y‖ := by
    intro y
    by_cases hy : ‖y‖ ≤ R
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_green2D_sub_farFieldKernel2D_le hk hR hx hxR hy) (norm_nonneg _)
    · simp [f₁, hsupp y (not_le.1 hy)]
  have hm₁ : AEStronglyMeasurable f₁ volume :=
    (((measurable_green2D k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.sub
      (continuous_farFieldKernel2D k x).aestronglyMeasurable).mul hs.aestronglyMeasurable
  have hi₁ : Integrable f₁ :=
    (hs.norm.const_mul K).mono' hm₁ (Eventually.of_forall hb₁)
  have hi₂ : Integrable f₂ := by
    refine (hs.norm.const_mul (1 / Real.sqrt (8 * Real.pi * k) / Real.sqrt ‖x‖)).mono'
      ((continuous_farFieldKernel2D k x).aestronglyMeasurable.mul hs.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    simp only [f₂]; rw [norm_mul, norm_farFieldKernel2D]
  have hV : volumePotential2D k s x = (∫ y, f₁ y) + ∫ y, f₂ y := by
    rw [← integral_add hi₁ hi₂, volumePotential2D]
    congr 1; ext y; simp only [f₁, f₂]; ring
  have hF : Complex.exp (((k * ‖x‖ : ℝ) : ℂ) * I) / (Real.sqrt ‖x‖ : ℂ) *
      farField2D k s (‖x‖⁻¹ • x) = ∫ y, f₂ y := by
    simp only [f₂, farFieldKernel2D, farField2D]
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; ext y; ring
  rw [hV, ← hF, add_sub_cancel_right, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hs.norm.const_mul K) (Eventually.of_forall hb₁)

/-- Integrability of the volume-potential integrand outside the support. -/
theorem integrable_green2D_mul {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R)
    {s : R2 → ℂ} (hs : Integrable s) (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {x : R2}
    (hx : 0 < ‖x‖) (hxR : 2 * R ≤ ‖x‖) :
    Integrable (fun y => green2D k (x - y) * s y) := by
  have h₁ : Integrable fun y => (green2D k (x - y) - farFieldKernel2D k x y) * s y := by
    refine (hs.norm.const_mul (farFieldConst2D k R / (‖x‖ * Real.sqrt ‖x‖))).mono'
      ((((measurable_green2D k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.sub
      (continuous_farFieldKernel2D k x).aestronglyMeasurable).mul hs.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : ‖y‖ ≤ R
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_green2D_sub_farFieldKernel2D_le hk hR hx hxR hy) (norm_nonneg _)
    · simp [hsupp y (not_le.1 hy)]
  have h₂ : Integrable fun y => farFieldKernel2D k x y * s y := by
    refine (hs.norm.const_mul (1 / Real.sqrt (8 * Real.pi * k) / Real.sqrt ‖x‖)).mono'
      ((continuous_farFieldKernel2D k x).aestronglyMeasurable.mul hs.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_farFieldKernel2D]
  exact (h₁.add h₂).congr (Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring)

/-- **The 2D far-field pattern as a limit**: along every unit direction `θ`,
`√r e^{-ikr} u(rθ) → A(θ)` as `r → ∞`. -/
theorem tendsto_volumePotential2D_farField2D {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R)
    {s : R2 → ℂ} (hs : Integrable s) (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {θ : R2}
    (hθ : ‖θ‖ = 1) :
    Tendsto (fun r : ℝ => (Real.sqrt r : ℂ) * Complex.exp ((((-(k * r)) : ℝ) : ℂ) * I) *
      volumePotential2D k s (r • θ)) atTop (𝓝 (farField2D k s θ)) := by
  set M := farFieldConst2D k R * ∫ y, ‖s y‖
  have hM : 0 ≤ M := by
    refine mul_nonneg ?_ (integral_nonneg fun _ => norm_nonneg _)
    unfold farFieldConst2D; positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds.div_atTop tendsto_id) : Tendsto (fun r : ℝ => M / r) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop (max (2 * R) 1)] with r hr
  have hr1 : 1 ≤ r := le_of_max_le_right hr
  have hr0 : 0 < r := by linarith
  have hnorm : ‖r • θ‖ = r := by rw [norm_smul, hθ, Real.norm_of_nonneg hr0.le, mul_one]
  have hdir : r⁻¹ • (r • θ) = θ := by
    rw [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
  have hb := norm_volumePotential2D_sub_farField2D_le hk hR hs hsupp (x := r • θ)
    (by rw [hnorm]; exact hr0) (by rw [hnorm]; exact le_of_max_le_left hr)
  rw [hnorm, hdir] at hb
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr0
  have hsrC : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast hsr.ne'
  have hid : (Real.sqrt r : ℂ) * Complex.exp ((((-(k * r)) : ℝ) : ℂ) * I) *
      volumePotential2D k s (r • θ) - farField2D k s θ =
      (Real.sqrt r : ℂ) * Complex.exp ((((-(k * r)) : ℝ) : ℂ) * I) *
      (volumePotential2D k s (r • θ) - Complex.exp (((k * r : ℝ) : ℂ) * I) /
        (Real.sqrt r : ℂ) * farField2D k s θ) := by
    have he : Complex.exp ((((-(k * r)) : ℝ) : ℂ) * I) *
        Complex.exp (((k * r : ℝ) : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
    have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsrC
    linear_combination (farField2D k s θ * (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ)⁻¹) * he +
      farField2D k s θ * hsq
  rw [hid, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg hsr.le]
  calc Real.sqrt r * ‖volumePotential2D k s (r • θ) - Complex.exp (((k * r : ℝ) : ℂ) * I) /
        (Real.sqrt r : ℂ) * farField2D k s θ‖
      ≤ Real.sqrt r * (farFieldConst2D k R / (r * Real.sqrt r) * ∫ y, ‖s y‖) :=
        mul_le_mul_of_nonneg_left hb hsr.le
    _ = M / r := by simp only [M]; field_simp

/-! ### Small-argument bounds and local integrability (rung R5b) -/

/-- On the closed right half-plane, `‖(1 + w)^{-1/2}‖ ≤ ‖w‖^{-θ}` for `0 ≤ θ ≤ 1/2`, `w ≠ 0`. -/
theorem norm_one_add_cpow_neg_half_le_rpow {w : ℂ} (hw : 0 ≤ w.re) (hw0 : w ≠ 0) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) : ‖(1 + w) ^ (-(1 / 2 : ℂ))‖ ≤ ‖w‖ ^ (-θ) := by
  have hre : 1 ≤ (1 + w).re := by simp; linarith
  have h1 : 1 ≤ ‖1 + w‖ := hre.trans (Complex.re_le_norm _)
  have hne : (1 + w) ≠ 0 := by
    intro h; rw [h] at h1; simp at h1; linarith
  have hww : ‖w‖ ≤ ‖1 + w‖ := by
    have e1 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have e2 : ‖1 + w‖ ^ 2 = (1 + w.re) ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    nlinarith [norm_nonneg w, norm_nonneg (1 + w)]
  have hc : (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.norm_cpow_of_ne_zero hne]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
  calc ‖1 + w‖ ^ (-(1 / 2) : ℝ) ≤ ‖1 + w‖ ^ (-θ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ ≤ ‖w‖ ^ (-θ) := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hw0) hww (by linarith)

theorem norm_hankelKernel_le_rpow {z : ℂ} (hz : 0 ≤ z.im) (hz0 : z ≠ 0) {u : ℝ} (hu : 0 < u)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 2) :
    ‖hankelKernel z u‖ ≤ (2 * ‖z‖) ^ θ * u ^ (-θ) := by
  have hw0 : I * (u : ℂ) / (2 * z) ≠ 0 := by
    have : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    exact div_ne_zero (mul_ne_zero Complex.I_ne_zero this) (mul_ne_zero two_ne_zero hz0)
  have h := norm_one_add_cpow_neg_half_le_rpow (re_I_mul_div_nonneg hz hu.le) hw0 hθ0 hθ
  have hn : ‖I * (u : ℂ) / (2 * z)‖ = u / (2 * ‖z‖) := by
    rw [norm_div, norm_mul, norm_mul]; simp [Complex.norm_real, abs_of_pos hu]
  rw [hankelKernel]
  refine h.trans (le_of_eq ?_)
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz0
  rw [hn, Real.div_rpow hu.le (by positivity), Real.rpow_neg hu.le,
    Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * ‖z‖)]
  field_simp

/-- **Small-argument bound** for Hankel's integral: `‖hankelInt z‖ ≤ (2|z|)^θ Γ(1/2 - θ)` for
`0 ≤ θ < 1/2` on the closed upper half-plane. -/
theorem norm_hankelInt_le_rpow {z : ℂ} (hz : 0 ≤ z.im) (hz0 : z ≠ 0) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : θ < 1 / 2) :
    ‖hankelInt z‖ ≤ (2 * ‖z‖) ^ θ * Real.Gamma (1 / 2 - θ) := by
  have hg : 0 < 1 / 2 - θ := by linarith
  have hint : IntegrableOn (fun u => (2 * ‖z‖) ^ θ * (Real.exp (-u) * u ^ ((1 / 2 - θ) - 1)))
      (Ioi 0) := (Real.GammaIntegral_convergent hg).const_mul _
  rw [Real.Gamma_eq_integral hg, ← integral_const_mul]
  refine norm_integral_le_of_norm_le hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_))
  have hu' : (0 : ℝ) < u := hu
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hankelWeight_nonneg hu'.le)]
  calc hankelWeight u * ‖hankelKernel z u‖ ≤ hankelWeight u * ((2 * ‖z‖) ^ θ * u ^ (-θ)) :=
        mul_le_mul_of_nonneg_left (norm_hankelKernel_le_rpow hz hz0 hu' hθ0 hθ.le)
          (hankelWeight_nonneg hu'.le)
    _ = (2 * ‖z‖) ^ θ * (Real.exp (-u) * u ^ ((1 / 2 - θ) - 1)) := by
        rw [hankelWeight, show (1 / 2 - θ) - 1 = ((1 / 2 : ℝ) - 1) + -θ by ring,
          Real.rpow_add hu']
        ring

theorem hankel0_zero : hankel0 0 = 0 := by simp [hankel0, hankelLead]

/-- The constant of `norm_hankel0_le_rpow`. -/
noncomputable def hankelSmallConst (θ : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * 2 ^ θ * Real.Gamma (1 / 2 - θ) / Real.sqrt Real.pi

theorem hankelSmallConst_nonneg {θ : ℝ} (hθ : θ < 1 / 2) : 0 ≤ hankelSmallConst θ := by
  unfold hankelSmallConst
  have := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < 1 / 2 - θ)
  positivity

/-- **Global power bound for `H₀⁽¹⁾`**: `‖H₀⁽¹⁾(r)‖ ≤ C_θ r^{-(1/2 - θ)}` for every `r > 0`
and `0 ≤ θ < 1/2`; with `θ` close to `1/2` this is the integrable singularity at `0`. -/
theorem norm_hankel0_le_rpow {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) :
    ‖hankel0 r‖ ≤ hankelSmallConst θ * r ^ (-(1 / 2 - θ)) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hb := norm_hankelInt_le_rpow (z := (r : ℂ)) (by simp)
    (by exact_mod_cast hr.ne') hθ0 hθ
  rw [Complex.norm_real, Real.norm_of_nonneg hr.le] at hb
  rw [hankel0, norm_div, norm_mul, norm_hankelLead, Complex.norm_real,
    Real.norm_of_nonneg hpi.le]
  have hs : Real.sqrt (2 / (Real.pi * r)) = Real.sqrt (2 / Real.pi) * r ^ (-(1 / 2 : ℝ)) := by
    rw [show 2 / (Real.pi * r) = 2 / Real.pi / r by field_simp, Real.sqrt_div (by positivity),
      Real.sqrt_eq_rpow r, Real.rpow_neg hr.le, div_eq_mul_inv]
  have hp : r ^ (-(1 / 2 : ℝ)) * r ^ θ = r ^ (-(1 / 2 - θ)) := by
    rw [← Real.rpow_add hr]; ring_nf
  calc Real.sqrt (2 / (Real.pi * r)) * ‖hankelInt ↑r‖ / Real.sqrt Real.pi
      ≤ Real.sqrt (2 / (Real.pi * r)) * ((2 * r) ^ θ * Real.Gamma (1 / 2 - θ)) /
          Real.sqrt Real.pi := by
        gcongr
    _ = hankelSmallConst θ * r ^ (-(1 / 2 - θ)) := by
        rw [hs, Real.mul_rpow (by norm_num) hr.le, ← hp, hankelSmallConst]; ring

/-- `‖Φ_k(x)‖ ≤ (1/4) C_{1/4} k^{-1/4} |x|^{-1/4}` on all of `ℝ²` (also at `x = 0`). -/
theorem norm_green2D_le_rpow {k : ℝ} (hk : 0 < k) (x : R2) :
    ‖green2D k x‖ ≤ 1 / 4 * hankelSmallConst (1 / 4) * k ^ (-(1 / 4 : ℝ)) *
      ‖x‖ ^ (-(1 / 4 : ℝ)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [green2D, hankel0_zero]
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [green2D, norm_mul, show ‖I / 4‖ = 1 / 4 by simp]
  have h := norm_hankel0_le_rpow (mul_pos hk hx') (θ := 1 / 4) (by norm_num) (by norm_num)
  rw [show -(1 / 2 - 1 / 4 : ℝ) = -(1 / 4) by norm_num, Real.mul_rpow hk.le hx'.le] at h
  calc 1 / 4 * ‖hankel0 (k * ‖x‖)‖
      ≤ 1 / 4 * (hankelSmallConst (1 / 4) * (k ^ (-(1 / 4 : ℝ)) * ‖x‖ ^ (-(1 / 4 : ℝ)))) := by
        gcongr
    _ = _ := by ring

/-- `Φ_k` is integrable on every ball centred at the origin. -/
theorem integrableOn_green2D_ball {k : ℝ} (hk : 0 < k) (ρ : ℝ) :
    IntegrableOn (green2D k) (Metric.ball 0 ρ) := by
  refine integrableOn_ball_of_norm_le_rpow (by simp) (α := 1 / 4)
    (C := 1 / 4 * hankelSmallConst (1 / 4) * k ^ (-(1 / 4 : ℝ))) (by simp; norm_num)
    (Eventually.of_forall fun x => (norm_green2D_le_rpow hk x).trans (le_of_eq (by ring)))
    (measurable_green2D k).aestronglyMeasurable

/-- **The 2D volume potential is defined everywhere** for bounded sources with bounded
support: `y ↦ Φ_k(x - y) s(y)` is integrable for every `x ∈ ℝ²`. -/
theorem integrable_green2D_mul_of_bounded {k : ℝ} (hk : 0 < k) {s : R2 → ℂ}
    (hs : AEStronglyMeasurable s) {M R : ℝ} (hM : ∀ y, ‖s y‖ ≤ M)
    (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) (x : R2) :
    Integrable (fun y => green2D k (x - y) * s y) := by
  set g := (Metric.ball (0 : R2) (‖x‖ + R + 1)).indicator (green2D k)
  have hg : Integrable g := (integrableOn_green2D_ball hk _).integrable_indicator
    measurableSet_ball
  refine ((hg.comp_sub_left x).norm.const_mul M).mono'
    (((measurable_green2D k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      hs) (Eventually.of_forall fun y => ?_)
  by_cases hy : ‖y‖ ≤ R
  · have hmem : x - y ∈ Metric.ball (0 : R2) (‖x‖ + R + 1) := by
      rw [mem_ball_zero_iff]
      linarith [norm_sub_le x y]
    simp only [g, Set.indicator_of_mem hmem, norm_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
  · rw [hsupp y (not_le.1 hy), mul_zero, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hM y)) (norm_nonneg _)

end MathlibExt.Analysis.Scattering.HankelGreen2D
