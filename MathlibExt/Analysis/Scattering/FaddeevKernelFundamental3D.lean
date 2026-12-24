/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The explicit Faddeev kernel is a fundamental solution of `Δ + 2ζ·∇` (AH85, rung 3b)

`MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D` defines the explicit kernel
`faddeevKernel3D τ x = e^{i τ x₁} g(x₀, |(x₁, x₂)|)` for `ζ = τ (e₀ - i e₁)` (coordinates
`x 0, x 1, x 2`) and proves `|G(x)| ≤ 8/(π|x|)` (rung 3a). This file proves that it **is** a
fundamental solution of the Faddeev operator `Δ_ζ = Δ + 2ζ·∇`, `ζ·∇ = τ (∂₀ - i ∂₁)`:

* **`integral_faddeevKernel3D_mul_transpose`**: for every real `τ` and every
  `ψ ∈ C_c²(ℝ³, ℂ)`, `∫ G(x) (Δψ(x) - 2ζ·∇ψ(x)) dx = ψ(0)`, i.e. `Δ_ζ G = δ₀` as distributions
  (`Δ - 2ζ·∇` is the formal transpose of `Δ + 2ζ·∇`). No hypotheses.

## Route

Write `e^{x·ζ} G = (H - 1/|x|)/(4π)` off the plane `x₀ = 0`, where
`H(x) = (2π)⁻¹ ∫₀^{2π} ∫₀¹ τ e^{τ t (x₀ + i(x₁ cos θ + x₂ sin θ))} dt dθ` (`faddeevHarm`) is an
average of plane waves `e^{b·x}` with `b·b = 0`:

* `faddeevHarm_eq`: `H = e^{τ x₀} A - sgn(x₀)/|x|`, from `∫₀¹ τ e^{τ t w} dt = (e^{τ w} - 1)/w`,
  rotation invariance of the angular average (`integral_rot`), the vanishing of averages of odd
  functions of `cos θ` (`integral_comp_cos_odd`), and the exact average
  `∫₀^{2π} dθ/(a² + b² cos² θ) = 2π/(a √(a² + b²))` (`integral_inv_sq_add_sq_cos_sq`, via the
  smooth antiderivative `angPrim`).
* `integral_cexp_mul_laplacian`: `∫ e^{L x} Δφ = 0` when `Σ (L eᵢ)² = 0` (two integrations by
  parts per coordinate), and `integral_faddeevHarm_mul_laplacian`: `∫ H Δφ = 0` (Fubini).
* `integral_newton_mul_laplacianC`: `∫ Δφ/(4π|y|) = -φ(0)` for complex `φ`, from the real Newton
  identity `integral_laplacian_mul_newton` of rung 2.
* `laplacian_conj_mul`: `Δ(e^{-x·ζ} ψ) = e^{-x·ζ} (Δψ - 2ζ·∇ψ)`.

Strong form (section `Resolvent`): **`faddeev_resolvent`**: for `τ ≥ 0` and `f ∈ C_c²(ℝ³, ℂ)`,
`u = G ⋆ f` satisfies `Δu + 2ζ·∇u = f` at every point (`locallyIntegrable_faddeevKernel3D`,
`laplacian_convC`, `fderiv_convC_apply`).

That `G = 𝓕⁻¹[1/habSym]` (rung 3c) is **not** proved here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real intervalIntegral Set
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D

namespace MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D


/-- Smooth antiderivative of `k / (cos² θ + k² sin² θ)`. -/
noncomputable def angPrim (k θ : ℝ) : ℝ :=
  θ + arctan ((k - 1) * sin θ * cos θ / (cos θ ^ 2 + k * sin θ ^ 2))

theorem den_pos' {k : ℝ} (hk : 0 < k) (θ : ℝ) : 0 < cos θ ^ 2 + k * sin θ ^ 2 := by
  rcases eq_or_ne (sin θ) 0 with h | h
  · have := sin_sq_add_cos_sq θ; rw [h] at this ⊢; nlinarith
  · have : 0 < sin θ ^ 2 := by positivity
    nlinarith [sq_nonneg (cos θ)]

theorem hasDerivAt_angPrim {k : ℝ} (hk : 0 < k) (θ : ℝ) :
    HasDerivAt (angPrim k) (k / (cos θ ^ 2 + k ^ 2 * sin θ ^ 2)) θ := by
  have hd := den_pos' hk θ
  have hd2 : 0 < cos θ ^ 2 + k ^ 2 * sin θ ^ 2 := den_pos' (by positivity) θ
  have hN := ((hasDerivAt_sin θ).const_mul (k - 1)).mul (hasDerivAt_cos θ)
  have hD := ((hasDerivAt_cos θ).pow 2).add (((hasDerivAt_sin θ).pow 2).const_mul k)
  have hu := hN.div hD hd.ne'
  have := (hasDerivAt_id θ).add hu.arctan
  unfold angPrim
  convert this using 1
  · funext y; simp [Pi.add_apply]
  have hs := sin_sq_add_cos_sq θ
  simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat]
  norm_num
  set c := cos θ
  set s := sin θ
  field_simp
  linear_combination (-k * (c ^ 2 + s ^ 2) * (c ^ 2 + k ^ 2 * s ^ 2)) * hs

theorem angPrim_two_pi (k : ℝ) : angPrim k (2 * π) = 2 * π := by
  simp [angPrim]

theorem angPrim_zero (k : ℝ) : angPrim k 0 = 0 := by
  simp [angPrim]

theorem integral_k_div {k : ℝ} (hk : 0 < k) :
    ∫ θ in (0 : ℝ)..2 * π, k / (cos θ ^ 2 + k ^ 2 * sin θ ^ 2) = 2 * π := by
  rw [integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_angPrim hk θ)]
  · rw [angPrim_two_pi, angPrim_zero, sub_zero]
  · refine (Continuous.intervalIntegrable ?_ _ _)
    exact continuous_const.div
      ((continuous_cos.pow 2).add (continuous_const.mul (continuous_sin.pow 2)))
      fun θ => (den_pos' (pow_pos hk 2) θ).ne'

/-- `∫₀^{2π} dθ / (a² + b² cos² θ) = 2π / (a √(a² + b²))` for `a > 0`. -/
theorem integral_inv_sq_add_sq_cos_sq {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, 1 / (a ^ 2 + b ^ 2 * cos θ ^ 2) = 2 * π / (a * √(a ^ 2 + b ^ 2)) := by
  set C := √(a ^ 2 + b ^ 2) with hC
  have hC0 : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have hC2 : C ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hk : 0 < a / C := div_pos ha hC0
  have hpt : ∀ θ, 1 / (a ^ 2 + b ^ 2 * cos θ ^ 2) =
      (a * C)⁻¹ * ((a / C) / (cos θ ^ 2 + (a / C) ^ 2 * sin θ ^ 2)) := by
    intro θ
    have hs := sin_sq_add_cos_sq θ
    have h1 : 0 < a ^ 2 + b ^ 2 * cos θ ^ 2 := by positivity
    have h2 := den_pos' (by positivity : 0 < (a / C) ^ 2) θ
    have h3 : a ^ 2 + b ^ 2 * cos θ ^ 2 = C ^ 2 * (cos θ ^ 2 + (a / C) ^ 2 * sin θ ^ 2) := by
      field_simp; rw [hC2]; linear_combination (-a ^ 2) * hs
    rw [h3]; field_simp
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, integral_k_div hk]
  field_simp

/-- The average of `x₁ / (x₁² + r² cos² θ)` is `sgn x₁ / √(x₁² + r²)`. -/
theorem integral_x_div {x₁ : ℝ} (hx : x₁ ≠ 0) (r : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, x₁ / (x₁ ^ 2 + r ^ 2 * cos θ ^ 2) =
      2 * π * (x₁ / |x₁|) / √(x₁ ^ 2 + r ^ 2) := by
  have ha : 0 < |x₁| := abs_pos.mpr hx
  have h := integral_inv_sq_add_sq_cos_sq ha r
  rw [sq_abs] at h
  simp_rw [div_eq_mul_one_div x₁]
  rw [intervalIntegral.integral_const_mul, h]
  field_simp

/-- Averages of odd functions of `cos θ` vanish. -/
theorem integral_comp_cos_odd {F : ℝ → ℂ} (hodd : ∀ c, F (-c) = -F c) :
    ∫ θ in (0 : ℝ)..2 * π, F (cos θ) = 0 := by
  have hper : Function.Periodic (fun θ => F (cos θ)) (2 * π) := fun θ => by simp [cos_add_two_pi]
  have h1 : (∫ θ in (0 : ℝ)..2 * π, F (cos (θ + π))) = ∫ θ in (0 : ℝ)..2 * π, F (cos θ) := by
    rw [intervalIntegral.integral_comp_add_right (fun θ => F (cos θ)), zero_add,
      add_comm (2 * π) π, hper.intervalIntegral_add_eq π 0, zero_add]
  have h2 : (∫ θ in (0 : ℝ)..2 * π, F (cos (θ + π))) = -∫ θ in (0 : ℝ)..2 * π, F (cos θ) := by
    simp_rw [cos_add_pi, hodd]; rw [intervalIntegral.integral_neg]
  have : (∫ θ in (0 : ℝ)..2 * π, F (cos θ)) = -∫ θ in (0 : ℝ)..2 * π, F (cos θ) := h1.symm.trans h2
  linear_combination (1 / 2 : ℂ) * this

/-- Rotation invariance of the angular average: `p cos θ + q sin θ = R cos (θ - φ)`. -/
theorem integral_rot (F : ℝ → ℂ) (p q : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, F (p * cos θ + q * sin θ) =
      ∫ θ in (0 : ℝ)..2 * π, F (√(p ^ 2 + q ^ 2) * cos θ) := by
  set z : ℂ := ⟨p, q⟩
  set φ := Complex.arg z
  have hR : ‖z‖ = √(p ^ 2 + q ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp [z]; ring
  have hp : √(p ^ 2 + q ^ 2) * cos φ = p := by rw [← hR, Complex.norm_mul_cos_arg]
  have hq : √(p ^ 2 + q ^ 2) * sin φ = q := by rw [← hR, Complex.norm_mul_sin_arg]
  have hpt : ∀ θ, F (p * cos θ + q * sin θ) = F (√(p ^ 2 + q ^ 2) * cos (θ - φ)) := by
    intro θ
    have : √(p ^ 2 + q ^ 2) * cos (θ - φ) = p * cos θ + q * sin θ := by
      rw [cos_sub]; linear_combination cos θ * hp + sin θ * hq
    rw [this]
  simp_rw [hpt]
  have hper : Function.Periodic (fun θ => F (√(p ^ 2 + q ^ 2) * cos θ)) (2 * π) :=
    fun θ => by simp [cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (fun θ => F (√(p ^ 2 + q ^ 2) * cos θ)), zero_sub,
    show 2 * π - φ = -φ + 2 * π by ring, hper.intervalIntegral_add_eq (-φ) 0, zero_add]

open Complex in
/-- `∫₀¹ τ e^{τ t w} dt = (e^{τ w} - 1)/w` for `w ≠ 0`. -/
theorem integral_exp_mul (τ : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ∫ t in (0 : ℝ)..1, (τ : ℂ) * cexp ((τ : ℂ) * t * w) = (cexp ((τ : ℂ) * w) - 1) / w := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => cexp ((τ : ℂ) * w * t) / w)
      ((τ : ℂ) * cexp ((τ : ℂ) * t * w)) t := by
    intro t
    have h1 := (((hasDerivAt_id (t : ℂ)).const_mul ((τ : ℂ) * w)).cexp.div_const w).comp_ofReal
    convert h1 using 1
    · rfl
    · rw [show (τ : ℂ) * w * id (t : ℂ) = τ * t * w by simp only [id_eq]; ring]; field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
  · simp; ring
  · exact (by fun_prop : Continuous fun t : ℝ =>
      (τ : ℂ) * cexp ((τ : ℂ) * t * w)).intervalIntegrable _ _

/-- The plane-wave phase `x₀ + i (x₁ cos θ + x₂ sin θ)`; note `a_θ · a_θ = 0` for
`a_θ = (1, i cos θ, i sin θ)`. -/
noncomputable def planeArg (θ : ℝ) (x : R3) : ℂ :=
  (x 0 : ℂ) + Complex.I * ((x 1 * cos θ + x 2 * sin θ : ℝ) : ℂ)

/-- Real part of `(e^{τ w} - 1)/w`, `w = x₀ + i r c`. -/
noncomputable def qEven (τ x₀ r c : ℝ) : ℝ :=
  exp (τ * x₀) * ((x₀ * cos (τ * r * c) + r * c * sin (τ * r * c)) / (x₀ ^ 2 + r ^ 2 * c ^ 2)) -
    x₀ / (x₀ ^ 2 + r ^ 2 * c ^ 2)

/-- Imaginary part of `(e^{τ w} - 1)/w`, `w = x₀ + i r c`; odd in `c`. -/
noncomputable def qOdd (τ x₀ r c : ℝ) : ℝ :=
  exp (τ * x₀) * ((x₀ * sin (τ * r * c) - r * c * cos (τ * r * c)) / (x₀ ^ 2 + r ^ 2 * c ^ 2)) +
    r * c / (x₀ ^ 2 + r ^ 2 * c ^ 2)

theorem qOdd_neg (τ x₀ r c : ℝ) : qOdd τ x₀ r (-c) = -qOdd τ x₀ r c := by
  unfold qOdd
  rw [show τ * r * -c = -(τ * r * c) by ring, sin_neg, cos_neg, neg_sq]
  ring

open Complex in
theorem exp_sub_one_div_eq {τ x₀ : ℝ} (hx : x₀ ≠ 0) (r c : ℝ) :
    (cexp ((τ : ℂ) * ((x₀ : ℂ) + I * ((r * c : ℝ) : ℂ))) - 1) / ((x₀ : ℂ) + I * ((r * c : ℝ) : ℂ)) =
      (qEven τ x₀ r c : ℂ) + I * (qOdd τ x₀ r c : ℂ) := by
  have hd : 0 < x₀ ^ 2 + r ^ 2 * c ^ 2 := by positivity
  have hw : (x₀ : ℂ) + I * ((r * c : ℝ) : ℂ) ≠ 0 := by
    intro h; apply hx; simpa using congrArg Complex.re h
  rw [div_eq_iff hw]
  have he : cexp ((τ : ℂ) * ((x₀ : ℂ) + I * ((r * c : ℝ) : ℂ))) =
      (Real.exp (τ * x₀) : ℂ) * ((Real.cos (τ * r * c) : ℂ) + I * (Real.sin (τ * r * c) : ℂ)) := by
    rw [mul_add, Complex.exp_add, ← ofReal_mul, ← ofReal_exp]
    congr 1
    rw [show (τ : ℂ) * (I * ((r * c : ℝ) : ℂ)) = ((τ * r * c : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    ring
  rw [he]
  set a := qEven τ x₀ r c with ha
  set b := qOdd τ x₀ r c with hb
  have h1 : a * x₀ - b * (r * c) = rexp (τ * x₀) * Real.cos (τ * r * c) - 1 := by
    rw [ha, hb]; unfold qEven qOdd; field_simp; ring
  have h2 : a * (r * c) + b * x₀ = rexp (τ * x₀) * Real.sin (τ * r * c) := by
    rw [ha, hb]; unfold qEven qOdd; field_simp; ring
  have h1' : (a : ℂ) * x₀ - b * ((r * c : ℝ) : ℂ) =
      (rexp (τ * x₀) : ℂ) * (Real.cos (τ * r * c) : ℂ) - 1 := by exact_mod_cast h1
  have h2' : (a : ℂ) * ((r * c : ℝ) : ℂ) + b * x₀ =
      (rexp (τ * x₀) : ℂ) * (Real.sin (τ * r * c) : ℂ) := by exact_mod_cast h2
  linear_combination -(h1' + I * h2' + (b : ℂ) * ((r * c : ℝ) : ℂ) * I_sq)

theorem den_pos_c {x₀ : ℝ} (hx : x₀ ≠ 0) (r c : ℝ) : 0 < x₀ ^ 2 + r ^ 2 * c ^ 2 := by positivity

theorem continuous_qEven (τ : ℝ) {x₀ : ℝ} (hx : x₀ ≠ 0) (r : ℝ) : Continuous (qEven τ x₀ r) := by
  unfold qEven
  have hD : Continuous fun c : ℝ => x₀ ^ 2 + r ^ 2 * c ^ 2 := by fun_prop
  exact (continuous_const.mul ((by fun_prop : Continuous fun c : ℝ =>
    x₀ * cos (τ * r * c) + r * c * sin (τ * r * c)).div hD fun c => (den_pos_c hx r c).ne')).sub
    (continuous_const.div hD fun c => (den_pos_c hx r c).ne')

theorem continuous_qOdd (τ : ℝ) {x₀ : ℝ} (hx : x₀ ≠ 0) (r : ℝ) : Continuous (qOdd τ x₀ r) := by
  unfold qOdd
  have hD : Continuous fun c : ℝ => x₀ ^ 2 + r ^ 2 * c ^ 2 := by fun_prop
  exact (continuous_const.mul ((by fun_prop : Continuous fun c : ℝ =>
    x₀ * sin (τ * r * c) - r * c * cos (τ * r * c)).div hD fun c => (den_pos_c hx r c).ne')).add
    ((by fun_prop : Continuous fun c : ℝ => r * c).div hD fun c => (den_pos_c hx r c).ne')

theorem qEven_cos (τ x₀ r θ : ℝ) :
    qEven τ x₀ r (cos θ) =
      exp (τ * x₀) * avgIntegrand τ x₀ r θ - x₀ / (x₀ ^ 2 + r ^ 2 * cos θ ^ 2) := by
  unfold qEven avgIntegrand; ring_nf

/-- The harmonic part `H(x) = (2π)⁻¹ ∫∫_{[0,2π]×[0,1]} τ e^{τ t (x₀ + i(x₁ cos θ + x₂ sin θ))}`,
an average of plane waves `e^{b·x}` with `b·b = 0`. -/
noncomputable def faddeevHarm (τ : ℝ) (x : R3) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ p in Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1,
    (τ : ℂ) * Complex.exp ((τ : ℂ) * p.2 * planeArg p.1 x)

theorem continuous_planeArg_uncurry : Continuous fun q : (ℝ × ℝ) × R3 => planeArg q.1.1 q.2 := by
  unfold planeArg
  have h0 : Continuous fun q : (ℝ × ℝ) × R3 => q.2 0 := (continuous_apply 0).comp
    (PiLp.continuous_ofLp 2 _ |>.comp continuous_snd)
  have h1 : Continuous fun q : (ℝ × ℝ) × R3 => q.2 1 := (continuous_apply 1).comp
    (PiLp.continuous_ofLp 2 _ |>.comp continuous_snd)
  have h2 : Continuous fun q : (ℝ × ℝ) × R3 => q.2 2 := (continuous_apply 2).comp
    (PiLp.continuous_ofLp 2 _ |>.comp continuous_snd)
  have hc : Continuous fun q : (ℝ × ℝ) × R3 => cos q.1.1 := continuous_cos.comp
    (continuous_fst.comp continuous_fst)
  have hs : Continuous fun q : (ℝ × ℝ) × R3 => sin q.1.1 := continuous_sin.comp
    (continuous_fst.comp continuous_fst)
  fun_prop

theorem continuous_harmIntegrand (τ : ℝ) :
    Continuous fun q : (ℝ × ℝ) × R3 =>
      (τ : ℂ) * Complex.exp ((τ : ℂ) * q.1.2 * planeArg q.1.1 q.2) := by
  have := continuous_planeArg_uncurry
  have h2 : Continuous fun q : (ℝ × ℝ) × R3 => ((q.1.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)
  fun_prop

theorem faddeevHarm_eq_iter (τ : ℝ) (x : R3) :
    faddeevHarm τ x = (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..1,
      (τ : ℂ) * Complex.exp ((τ : ℂ) * t * planeArg θ x) := by
  unfold faddeevHarm
  congr 1
  have hc : Continuous fun p : ℝ × ℝ => (τ : ℂ) * Complex.exp ((τ : ℂ) * p.2 * planeArg p.1 x) :=
by
    have : Continuous fun p : ℝ × ℝ => planeArg p.1 x := by unfold planeArg; fun_prop
    fun_prop
  rw [Measure.volume_eq_prod, setIntegral_prod _
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
    intervalIntegral.integral_of_le (by positivity), ← integral_Icc_eq_integral_Ioc]
  congr 1; funext θ
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]

theorem planeArg_ne_zero {x : R3} (hx : x 0 ≠ 0) (θ : ℝ) : planeArg θ x ≠ 0 := by
  intro h; apply hx; simpa [planeArg] using congrArg Complex.re h

/-- **Closed form of the harmonic part** off the plane `x₀ = 0`:
`H(x) = e^{τ x₀} A(x₀, r) - sgn(x₀)/|x|`, `r = |(x₁, x₂)|`. -/
theorem faddeevHarm_eq {τ : ℝ} {x : R3} (hx : x 0 ≠ 0) :
    faddeevHarm τ x = ((exp (τ * x 0) * faddeevAvg τ (x 0) √(x 1 ^ 2 + x 2 ^ 2) -
      (x 0 / |x 0|) / √(x 0 ^ 2 + √(x 1 ^ 2 + x 2 ^ 2) ^ 2) : ℝ) : ℂ) := by
  set r := √(x 1 ^ 2 + x 2 ^ 2) with hr
  rw [faddeevHarm_eq_iter]
  have h1 : ∀ θ, (∫ t in (0 : ℝ)..1, (τ : ℂ) * Complex.exp ((τ : ℂ) * t * planeArg θ x)) =
      (fun s : ℝ => (Complex.exp ((τ : ℂ) * ((x 0 : ℂ) + Complex.I * (s : ℂ))) - 1) /
        ((x 0 : ℂ) + Complex.I * (s : ℂ))) (x 1 * cos θ + x 2 * sin θ) := by
    intro θ; rw [integral_exp_mul τ (planeArg_ne_zero hx θ)]; rfl
  simp_rw [h1]
  have hrot := integral_rot (fun s : ℝ =>
      (Complex.exp ((τ : ℂ) * ((x 0 : ℂ) + Complex.I * (s : ℂ))) - 1) /
        ((x 0 : ℂ) + Complex.I * (s : ℂ))) (x 1) (x 2)
  simp only at hrot
  rw [hrot, ← hr]
  have h2 : ∀ θ, (Complex.exp ((τ : ℂ) * ((x 0 : ℂ) + Complex.I * ((r * cos θ : ℝ) : ℂ))) - 1) /
        ((x 0 : ℂ) + Complex.I * ((r * cos θ : ℝ) : ℂ)) =
      (qEven τ (x 0) r (cos θ) : ℂ) + Complex.I * (qOdd τ (x 0) r (cos θ) : ℂ) :=
    fun θ => exp_sub_one_div_eq hx r (cos θ)
  simp_rw [h2]
  have hE : IntervalIntegrable (fun θ => (qEven τ (x 0) r (cos θ) : ℂ)) volume 0 (2 * π) :=
    (Complex.continuous_ofReal.comp
      ((continuous_qEven τ hx r).comp continuous_cos)).intervalIntegrable _ _
  have hO : IntervalIntegrable (fun θ => Complex.I * (qOdd τ (x 0) r (cos θ) : ℂ))
      volume 0 (2 * π) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_qOdd τ hx r).comp continuous_cos))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hE hO,
    integral_comp_cos_odd (F := fun c => Complex.I * (qOdd τ (x 0) r c : ℂ))
      (fun c => by simp [qOdd_neg]), add_zero, intervalIntegral.integral_ofReal]
  simp_rw [qEven_cos]
  have hA : IntervalIntegrable (fun θ => exp (τ * x 0) * avgIntegrand τ (x 0) r θ)
      volume 0 (2 * π) := by
    have := (continuous_qEven τ hx r).comp continuous_cos
    have h' : (fun θ => exp (τ * x 0) * avgIntegrand τ (x 0) r θ) =
        fun θ => qEven τ (x 0) r (cos θ) + x 0 / (x 0 ^ 2 + r ^ 2 * cos θ ^ 2) := by
      funext θ; rw [qEven_cos]; ring
    rw [h']
    exact (this.add (continuous_const.div (by fun_prop)
      fun θ => (den_pos_c hx r _).ne')).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun θ => x 0 / (x 0 ^ 2 + r ^ 2 * cos θ ^ 2)) volume 0 (2 * π) :=
    (continuous_const.div (by fun_prop) fun θ => (den_pos_c hx r _).ne').intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hA hB, intervalIntegral.integral_const_mul, integral_x_div hx]
  unfold faddeevAvg
  push_cast
  field_simp

section PlaneWave

/-- Diagonal second derivative as an iterated directional derivative (`ℂ`-valued). -/
theorem iteratedFDeriv_two_diagC {F : R3 → ℂ} (hF : ContDiff ℝ 2 F) (x a : R3) :
    iteratedFDeriv ℝ 2 F x ![a, a] = fderiv ℝ (fun y => fderiv ℝ F y a) x a := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  rw [fderiv_clm_apply hd (differentiableAt_const a)]
  simp

/-- `Δφ = Σᵢ ∂ᵢ∂ᵢ φ` for `ℂ`-valued `φ ∈ C²(ℝ³)`. -/
theorem laplacian_eq_sum_e3C {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    Laplacian.laplacian u x = ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (e3 i)) x (e3 i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e3]
  simp only
  congr 1; funext i
  exact iteratedFDeriv_two_diagC hu x (e3 i)

theorem hasFDerivAt_cexp_clm (L : R3 →L[ℝ] ℂ) (x : R3) :
    HasFDerivAt (fun y => Complex.exp (L y)) (Complex.exp (L x) • L) x :=
  (L.hasFDerivAt).cexp

theorem fderiv_cexp_clm (L : R3 →L[ℝ] ℂ) (x v : R3) :
    fderiv ℝ (fun y => Complex.exp (L y)) x v = Complex.exp (L x) * L v := by
  rw [(hasFDerivAt_cexp_clm L x).fderiv]; simp

theorem continuous_cexp_clm (L : R3 →L[ℝ] ℂ) : Continuous fun y => Complex.exp (L y) :=
  Complex.continuous_exp.comp L.continuous

/-- One integration by parts against a plane wave `e^{L x}`. -/
theorem integral_cexp_mul_fderiv (L : R3 →L[ℝ] ℂ) {g : R3 → ℂ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (v : R3) :
    ∫ x, Complex.exp (L x) * fderiv ℝ g x v = -(L v) * ∫ x, Complex.exp (L x) * g x := by
  have he := continuous_cexp_clm L
  have hg' : Continuous fun x => fderiv ℝ g x v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg'c : HasCompactSupport fun x => fderiv ℝ g x v :=
    (hgc.fderiv ℝ).comp_left (g := fun T : R3 →L[ℝ] ℂ => T v) (by simp)
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun x => Complex.exp (L x))]
  · simp_rw [fderiv_cexp_clm]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
    congr 1; funext x; ring
  · simp_rw [fderiv_cexp_clm]
    exact ((he.mul continuous_const).mul hg.continuous).integrable_of_hasCompactSupport
      (hgc.mul_left)
  · exact (he.mul hg').integrable_of_hasCompactSupport hg'c.mul_left
  · exact (he.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  · intro x _; exact (hasFDerivAt_cexp_clm L x).differentiableAt
  · intro x _; exact (hg.differentiable one_ne_zero) x

/-- **Plane waves with `b · b = 0` are harmonic, weakly**: `∫ e^{L x} Δφ = 0`
when `Σᵢ (L eᵢ)² = 0`, for `φ ∈ C_c²(ℝ³, ℂ)`. -/
theorem integral_cexp_mul_laplacian (L : R3 →L[ℝ] ℂ) (hL : ∑ i, (L (e3 i)) ^ 2 = 0)
    {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ x, Complex.exp (L x) * Laplacian.laplacian φ x = 0 := by
  have he := continuous_cexp_clm L
  set D : Fin 3 → R3 → ℂ := fun i y => fderiv ℝ φ y (e3 i) with hD
  have hD1 : ∀ i, ContDiff ℝ 1 (D i) := fun i =>
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hDc : ∀ i, HasCompactSupport (D i) := fun i =>
    (hc.fderiv ℝ).comp_left (g := fun T : R3 →L[ℝ] ℂ => T (e3 i)) (by simp)
  have hDD : ∀ i, Continuous fun y => fderiv ℝ (D i) y (e3 i) := fun i =>
    ((hD1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDDc : ∀ i, HasCompactSupport fun y => fderiv ℝ (D i) y (e3 i) := fun i =>
    ((hDc i).fderiv ℝ).comp_left (g := fun T : R3 →L[ℝ] ℂ => T (e3 i)) (by simp)
  simp_rw [laplacian_eq_sum_e3C hφ, Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum]
  · have hi : ∀ i, ∫ x, Complex.exp (L x) * fderiv ℝ (D i) x (e3 i) =
        (L (e3 i)) ^ 2 * ∫ x, Complex.exp (L x) * φ x := by
      intro i
      rw [integral_cexp_mul_fderiv L (hD1 i) (hDc i), hD]
      rw [integral_cexp_mul_fderiv L (hφ.of_le (by norm_num)) hc]
      ring
    have hi' : ∀ i, ∫ x, Complex.exp (L x) * fderiv ℝ (fun y => fderiv ℝ φ y (e3 i)) x (e3 i) =
        (L (e3 i)) ^ 2 * ∫ x, Complex.exp (L x) * φ x := hi
    simp_rw [hi']
    rw [← Finset.sum_mul, hL, zero_mul]
  · intro i _
    exact (he.mul (hDD i)).integrable_of_hasCompactSupport (hDDc i).mul_left

end PlaneWave

section HarmPart

/-- `x ↦ c · planeArg θ x` as a continuous `ℝ`-linear map. -/
noncomputable def planeCLM (c : ℂ) (θ : ℝ) : R3 →L[ℝ] ℂ :=
  c • (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3)) +
    Complex.I • Complex.ofRealCLM.comp (cos θ • EuclideanSpace.proj (1 : Fin 3) +
      sin θ • EuclideanSpace.proj (2 : Fin 3)))

theorem planeCLM_apply (c : ℂ) (θ : ℝ) (x : R3) : planeCLM c θ x = c * planeArg θ x := by
  simp [planeCLM, planeArg]; ring

theorem planeCLM_null (c : ℂ) (θ : ℝ) : ∑ i, (planeCLM c θ (e3 i)) ^ 2 = 0 := by
  simp [planeCLM, Fin.sum_univ_three, e3]
  have h' := Complex.sin_sq_add_cos_sq (θ : ℂ)
  linear_combination c ^ 2 * (Complex.cos θ ^ 2 + Complex.sin θ ^ 2) * Complex.I_sq - c ^ 2 * h'

theorem hasCompactSupport_laplacianC {φ : R3 → ℂ} (hc : HasCompactSupport φ) :
    HasCompactSupport (Laplacian.laplacian φ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine HasCompactSupport.intro hc.isCompact fun y hy => ?_
  have h0 : iteratedFDeriv ℝ 2 φ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (tsupport_iteratedFDeriv_subset (n := 2) h))
  simp [h0]

theorem continuous_laplacianC {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (Laplacian.laplacian φ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have := hφ.continuous_iteratedFDeriv (m := 2) le_rfl
  fun_prop

/-- **The harmonic part is weakly harmonic**: `∫ H Δφ = 0` for `φ ∈ C_c²(ℝ³, ℂ)`
(Fubini over the plane-wave parameters, then `integral_cexp_mul_laplacian`). -/
theorem integral_faddeevHarm_mul_laplacian (τ : ℝ) {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∫ x, faddeevHarm τ x * Laplacian.laplacian φ x = 0 := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1 with hS
  set k : R3 → ℝ × ℝ → ℂ := fun x p =>
    (τ : ℂ) * Complex.exp ((τ : ℂ) * p.2 * planeArg p.1 x) * Laplacian.laplacian φ x with hk
  have hΔc := hasCompactSupport_laplacianC hc
  have hΔ := continuous_laplacianC hφ
  have hpt : ∀ x, faddeevHarm τ x * Laplacian.laplacian φ x =
      (2 * π : ℂ)⁻¹ * ∫ p in S, k x p := by
    intro x
    unfold faddeevHarm
    rw [mul_assoc, ← MeasureTheory.integral_mul_const]
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul]
  have hkc : Continuous (Function.uncurry k) := by
    have hP : Continuous fun q : R3 × (ℝ × ℝ) => planeArg q.2.1 q.1 := by
      unfold planeArg
      have h0 : Continuous fun q : R3 × (ℝ × ℝ) => q.1 0 := (continuous_apply 0).comp
        (PiLp.continuous_ofLp 2 _ |>.comp continuous_fst)
      have h1 : Continuous fun q : R3 × (ℝ × ℝ) => q.1 1 := (continuous_apply 1).comp
        (PiLp.continuous_ofLp 2 _ |>.comp continuous_fst)
      have h2 : Continuous fun q : R3 × (ℝ × ℝ) => q.1 2 := (continuous_apply 2).comp
        (PiLp.continuous_ofLp 2 _ |>.comp continuous_fst)
      have hc : Continuous fun q : R3 × (ℝ × ℝ) => cos q.2.1 := continuous_cos.comp
        (continuous_fst.comp continuous_snd)
      have hs : Continuous fun q : R3 × (ℝ × ℝ) => sin q.2.1 := continuous_sin.comp
        (continuous_fst.comp continuous_snd)
      fun_prop
    have ht : Continuous fun q : R3 × (ℝ × ℝ) => ((q.2.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)
    have h1 : Continuous fun q : R3 × (ℝ × ℝ) =>
        (τ : ℂ) * Complex.exp ((τ : ℂ) * q.2.2 * planeArg q.2.1 q.1) := by fun_prop
    exact h1.mul (hΔ.comp continuous_fst)
  have hint : Integrable (Function.uncurry k) (volume.prod (volume.restrict S)) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure R3)), Measure.prod_restrict]
    have hK : IsCompact (tsupport (Laplacian.laplacian φ) ×ˢ S) :=
      hΔc.isCompact.prod (isCompact_Icc.prod isCompact_Icc)
    refine (hkc.continuousOn.integrableOn_compact hK).of_forall_sdiff_eq_zero
      (MeasurableSet.univ.prod (measurableSet_Icc.prod measurableSet_Icc)) ?_
    rintro ⟨x, p⟩ ⟨⟨-, hp⟩, hnot⟩
    have hx : x ∉ tsupport (Laplacian.laplacian φ) := fun hx => hnot ⟨hx, hp⟩
    simp [k, image_eq_zero_of_notMem_tsupport hx]
  rw [integral_integral_swap hint]
  have hzero : ∀ p : ℝ × ℝ, ∫ x, k x p = 0 := by
    intro p
    simp only [hk]
    simp_rw [mul_assoc (τ : ℂ) (Complex.exp _)]
    rw [MeasureTheory.integral_const_mul]
    have := integral_cexp_mul_laplacian (planeCLM ((τ : ℂ) * p.2) p.1) (planeCLM_null _ _) hφ hc
    simp_rw [planeCLM_apply] at this
    rw [this, mul_zero]
  simp_rw [hzero]
  simp

end HarmPart

section NewtonC

theorem laplacian_reC {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ) (x : R3) :
    Laplacian.laplacian (fun y => (φ y).re) x = (Laplacian.laplacian φ x).re :=
  by
  have h := (hφ.contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.reCLM)
  have e : (⇑Complex.reCLM ∘ φ) = fun y => (φ y).re := rfl
  rw [e] at h
  rw [h]; rfl

theorem laplacian_imC {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ) (x : R3) :
    Laplacian.laplacian (fun y => (φ y).im) x = (Laplacian.laplacian φ x).im :=
  by
  have h := (hφ.contDiffAt (x := x)).laplacian_CLM_comp_left (l := Complex.imCLM)
  have e : (⇑Complex.imCLM ∘ φ) = fun y => (φ y).im := rfl
  rw [e] at h
  rw [h]; rfl

/-- **Newton identity, complex test functions**: `∫ Δφ(y) / (4π|y|) dy = -φ(0)`. -/
theorem integral_newton_mul_laplacianC {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∫ y, ((1 / (4 * π * ‖y‖) : ℝ) : ℂ) * Laplacian.laplacian φ y = -φ 0 := by
  have hre : ContDiff ℝ 2 fun y => (φ y).re := Complex.reCLM.contDiff.comp hφ
  have him : ContDiff ℝ 2 fun y => (φ y).im := Complex.imCLM.contDiff.comp hφ
  have hrec : HasCompactSupport fun y => (φ y).re := hc.comp_left Complex.zero_re
  have himc : HasCompactSupport fun y => (φ y).im := hc.comp_left Complex.zero_im
  have hR := integral_laplacian_mul_newton hrec hre 0
  have hI := integral_laplacian_mul_newton himc him 0
  simp only [zero_sub, norm_neg] at hR hI
  simp_rw [laplacian_reC hφ] at hR
  simp_rw [laplacian_imC hφ] at hI
  have hK := locallyIntegrable_newtonKernel3D
  have hΔc := hasCompactSupport_laplacianC hc
  have hΔ := continuous_laplacianC hφ
  have hiR : Integrable fun y => (Laplacian.laplacian φ y).re * (1 / (4 * π * ‖y‖)) := by
    have := hK.integrable_smul_left_of_hasCompactSupport (Complex.continuous_re.comp hΔ)
      (hΔc.comp_left Complex.zero_re)
    simpa [newtonKernel3D, smul_eq_mul, mul_comm] using this
  have hiI : Integrable fun y => (Laplacian.laplacian φ y).im * (1 / (4 * π * ‖y‖)) := by
    have := hK.integrable_smul_left_of_hasCompactSupport (Complex.continuous_im.comp hΔ)
      (hΔc.comp_left Complex.zero_im)
    simpa [newtonKernel3D, smul_eq_mul, mul_comm] using this
  have hpt : ∀ y, ((1 / (4 * π * ‖y‖) : ℝ) : ℂ) * Laplacian.laplacian φ y =
      (((Laplacian.laplacian φ y).re * (1 / (4 * π * ‖y‖)) : ℝ) : ℂ) +
        Complex.I * (((Laplacian.laplacian φ y).im * (1 / (4 * π * ‖y‖)) : ℝ) : ℂ) := by
    intro y
    conv_lhs => rw [← Complex.re_add_im (Laplacian.laplacian φ y)]
    push_cast; ring
  rw [show (fun y : R3 => ((1 / (4 * π * ‖y‖) : ℝ) : ℂ) * Laplacian.laplacian φ y) = _ from
    funext hpt]
  have hA : Integrable (fun y : R3 =>
      (((Laplacian.laplacian φ y).re * (1 / (4 * π * ‖y‖)) : ℝ) : ℂ)) := hiR.ofReal
  have hB : Integrable (fun y : R3 => Complex.I *
      (((Laplacian.laplacian φ y).im * (1 / (4 * π * ‖y‖)) : ℝ) : ℂ)) :=
    hiI.ofReal.const_mul Complex.I
  rw [integral_add hA hB, MeasureTheory.integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal, hR, hI]
  conv_rhs => rw [← Complex.re_add_im (φ 0)]
  push_cast; ring

end NewtonC

section Conjugation

theorem fderiv_cexp_mul (L : R3 →L[ℝ] ℂ) {g : R3 → ℂ} {y : R3} (hg : DifferentiableAt ℝ g y)
    (v : R3) :
    fderiv ℝ (fun y => Complex.exp (L y) * g y) y v =
      Complex.exp (L y) * (L v * g y + fderiv ℝ g y v) := by
  rw [fderiv_fun_mul (hasFDerivAt_cexp_clm L y).differentiableAt hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_cexp_clm]; ring

/-- **Conjugation by a plane wave**: `Δ(e^{L} ψ) = e^{L} (Σ (L eᵢ)² ψ + 2 Σ L(eᵢ) ∂ᵢψ + Δψ)`. -/
theorem laplacian_cexp_mul (L : R3 →L[ℝ] ℂ) {ψ : R3 → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : R3) :
    Laplacian.laplacian (fun y => Complex.exp (L y) * ψ y) x =
      Complex.exp (L x) * ((∑ i, (L (e3 i)) ^ 2) * ψ x +
        2 * ∑ i, L (e3 i) * fderiv ℝ ψ x (e3 i) + Laplacian.laplacian ψ x) := by
  have he : ContDiff ℝ 2 fun y => Complex.exp (L y) :=
    Complex.contDiff_exp.comp L.contDiff
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  rw [laplacian_eq_sum_e3C (he.mul hψ), laplacian_eq_sum_e3C hψ]
  have hi : ∀ i, fderiv ℝ (fun y => fderiv ℝ (fun y => Complex.exp (L y) * ψ y) y (e3 i)) x (e3 i) =
      Complex.exp (L x) * (L (e3 i) ^ 2 * ψ x + 2 * (L (e3 i) * fderiv ℝ ψ x (e3 i)) +
        fderiv ℝ (fun y => fderiv ℝ ψ y (e3 i)) x (e3 i)) := by
    intro i
    have h1 : (fun y => fderiv ℝ (fun y => Complex.exp (L y) * ψ y) y (e3 i)) =
        fun y => Complex.exp (L y) * (L (e3 i) * ψ y + fderiv ℝ ψ y (e3 i)) := by
      funext y; exact fderiv_cexp_mul L (hψd y) (e3 i)
    have hD1 : ContDiff ℝ 1 (fun y => fderiv ℝ ψ y (e3 i)) :=
      (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hg : DifferentiableAt ℝ (fun y => L (e3 i) * ψ y + fderiv ℝ ψ y (e3 i)) x :=
      ((differentiableAt_const _).mul (hψd x)).add ((hD1.differentiable one_ne_zero) x)
    have hF : HasFDerivAt (fun y => L (e3 i) * ψ y + fderiv ℝ ψ y (e3 i))
        (L (e3 i) • fderiv ℝ ψ x + fderiv ℝ (fun y => fderiv ℝ ψ y (e3 i)) x) x :=
      (((hψd x).hasFDerivAt).const_mul (L (e3 i))).add
        ((hD1.differentiable one_ne_zero) x).hasFDerivAt
    rw [h1, fderiv_cexp_mul L hg, hF.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [hi, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul]

/-- The conjugating phase `e^{-x·ζ} = e^{-τ x₀ + i τ x₁}` for `ζ = τ (e₀ - i e₁)`, as `e^{L x}`. -/
noncomputable def conjCLM (τ : ℝ) : R3 →L[ℝ] ℂ :=
  (-(τ : ℂ)) • Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3)) +
    (Complex.I * τ) • Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 3))

theorem conjCLM_apply (τ : ℝ) (x : R3) :
    conjCLM τ x = -(τ : ℂ) * x 0 + Complex.I * τ * x 1 := by
  simp [conjCLM]

theorem conjCLM_null (τ : ℝ) : ∑ i, (conjCLM τ (e3 i)) ^ 2 = 0 := by
  simp [conjCLM, Fin.sum_univ_three, e3]
  linear_combination (τ : ℂ) ^ 2 * Complex.I_sq

theorem conjCLM_sum (τ : ℝ) (ψ : R3 → ℂ) (x : R3) :
    2 * ∑ i, conjCLM τ (e3 i) * fderiv ℝ ψ x (e3 i) =
      -(2 * τ * (fderiv ℝ ψ x (e3 0) - Complex.I * fderiv ℝ ψ x (e3 1))) := by
  simp [conjCLM, Fin.sum_univ_three, e3]; ring

/-- `Δ(e^{-x·ζ} ψ) = e^{-x·ζ} (Δψ - 2ζ·∇ψ)`, `ζ·∇ = τ (∂₀ - i ∂₁)`. -/
theorem laplacian_conj_mul (τ : ℝ) {ψ : R3 → ℂ} (hψ : ContDiff ℝ 2 ψ) (x : R3) :
    Laplacian.laplacian (fun y => Complex.exp (conjCLM τ y) * ψ y) x =
      Complex.exp (conjCLM τ x) * (Laplacian.laplacian ψ x -
        2 * τ * (fderiv ℝ ψ x (e3 0) - Complex.I * fderiv ℝ ψ x (e3 1))) := by
  rw [laplacian_cexp_mul _ hψ, conjCLM_null, conjCLM_sum]; ring

end Conjugation

section Fundamental

/-- The conjugated real kernel `e^{x·ζ} G(x) = e^{τ x₀} g(x)`. -/
noncomputable def faddeevConjKernel (τ : ℝ) (x : R3) : ℝ :=
  exp (τ * x 0) * faddeevProfile τ (x 0) √(x 1 ^ 2 + x 2 ^ 2)

theorem faddeevKernel3D_eq_conj (τ : ℝ) (x : R3) :
    faddeevKernel3D τ x = Complex.exp (conjCLM τ x) * (faddeevConjKernel τ x : ℂ) := by
  unfold faddeevKernel3D faddeevConjKernel
  rw [conjCLM_apply]
  push_cast
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Off the plane `x₀ = 0`, `e^{x·ζ} G = (H - 1/|x|)/(4π)`. -/
theorem faddeevConjKernel_eq {τ : ℝ} {x : R3} (hx : x 0 ≠ 0) :
    (faddeevConjKernel τ x : ℂ) = (4 * π : ℂ)⁻¹ * faddeevHarm τ x -
      ((1 / (4 * π * ‖x‖) : ℝ) : ℂ) := by
  rw [faddeevHarm_eq hx, norm_R3_eq]
  unfold faddeevConjKernel faddeevProfile
  set A := faddeevAvg τ (x 0) √(x 1 ^ 2 + x 2 ^ 2)
  set R := √(x 0 ^ 2 + √(x 1 ^ 2 + x 2 ^ 2) ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hpi : 0 < π := pi_pos
  rcases lt_or_gt_of_ne hx with h | h
  · have ha : x 0 / |x 0| = -1 := by rw [abs_of_neg h]; field_simp
    simp only [not_lt.mpr h.le, ite_false, ha]
    push_cast
    field_simp
    ring
  · have ha : x 0 / |x 0| = 1 := by rw [abs_of_pos h]; field_simp
    simp only [h, ite_true, ha]
    push_cast
    have he : (exp (τ * x 0) : ℂ) * (exp (-(τ * x 0)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    have he2 : Complex.exp ((τ : ℂ) * (x 0 : ℂ)) * Complex.exp (-((τ : ℂ) * (x 0 : ℂ))) = 1 := by
      rw [← Complex.exp_add]; simp
    field_simp
    linear_combination (-(2 : ℂ) * (R : ℂ)⁻¹) * he2

theorem ae_coord_ne_zero : ∀ᵐ x : R3, x 0 ≠ 0 := by
  have h : (volume : Measure R3)
      (LinearMap.ker ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ) : R3 →ₗ[ℝ] ℝ)) = 0 := by
    apply Measure.addHaar_submodule
    intro htop
    have : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ LinearMap.ker
        ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ) : R3 →ₗ[ℝ] ℝ) := htop ▸ Submodule.mem_top
    simp at this
  rw [ae_iff]
  convert h using 2
  ext x; simp

theorem continuous_faddeevHarm (τ : ℝ) : Continuous (faddeevHarm τ) := by
  unfold faddeevHarm
  refine continuous_const.mul ?_
  have hc : Continuous (Function.uncurry fun (x : R3) (p : ℝ × ℝ) =>
      (τ : ℂ) * Complex.exp ((τ : ℂ) * p.2 * planeArg p.1 x)) := by
    have hP : Continuous fun q : R3 × (ℝ × ℝ) => planeArg q.2.1 q.1 := by
      unfold planeArg
      have h0 : Continuous fun q : R3 × (ℝ × ℝ) => q.1 0 := (continuous_apply 0).comp
        (PiLp.continuous_ofLp 2 _ |>.comp continuous_fst)
      have h1 : Continuous fun q : R3 × (ℝ × ℝ) => q.1 1 := (continuous_apply 1).comp
        (PiLp.continuous_ofLp 2 _ |>.comp continuous_fst)
      have h2 : Continuous fun q : R3 × (ℝ × ℝ) => q.1 2 := (continuous_apply 2).comp
        (PiLp.continuous_ofLp 2 _ |>.comp continuous_fst)
      have hc : Continuous fun q : R3 × (ℝ × ℝ) => cos q.2.1 := continuous_cos.comp
        (continuous_fst.comp continuous_snd)
      have hs : Continuous fun q : R3 × (ℝ × ℝ) => sin q.2.1 := continuous_sin.comp
        (continuous_fst.comp continuous_snd)
      fun_prop
    have ht : Continuous fun q : R3 × (ℝ × ℝ) => ((q.2.2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)
    change Continuous fun q : R3 × (ℝ × ℝ) =>
      (τ : ℂ) * Complex.exp ((τ : ℂ) * q.2.2 * planeArg q.2.1 q.1)
    fun_prop
  exact continuous_parametric_integral_of_continuous hc (isCompact_Icc.prod isCompact_Icc)

/-- **Rung 3b (AH85).** The explicit Faddeev kernel is a fundamental solution of
`Δ_ζ = Δ + 2ζ·∇`, `ζ = τ (e₀ - i e₁)`: for every `ψ ∈ C_c²(ℝ³, ℂ)`,
`∫ G(x) (Δψ - 2ζ·∇ψ)(x) dx = ψ(0)`, i.e. `Δ_ζ G = δ₀` in the sense of distributions
(the formal transpose of `Δ + 2ζ·∇` is `Δ - 2ζ·∇`). Every real `τ`, no hypotheses. -/
theorem integral_faddeevKernel3D_mul_transpose (τ : ℝ) {ψ : R3 → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (hc : HasCompactSupport ψ) :
    ∫ x, faddeevKernel3D τ x * (Laplacian.laplacian ψ x -
      2 * τ * (fderiv ℝ ψ x (e3 0) - Complex.I * fderiv ℝ ψ x (e3 1))) = ψ 0 := by
  set χ : R3 → ℂ := fun y => Complex.exp (conjCLM τ y) * ψ y with hχ
  have hχC : ContDiff ℝ 2 χ := (Complex.contDiff_exp.comp (conjCLM τ).contDiff).mul hψ
  have hχc : HasCompactSupport χ := hc.mul_left
  have hpt : ∀ x, faddeevKernel3D τ x * (Laplacian.laplacian ψ x -
      2 * τ * (fderiv ℝ ψ x (e3 0) - Complex.I * fderiv ℝ ψ x (e3 1))) =
      (faddeevConjKernel τ x : ℂ) * Laplacian.laplacian χ x := by
    intro x
    rw [faddeevKernel3D_eq_conj, hχ, laplacian_conj_mul τ hψ]; ring
  simp_rw [hpt]
  have hae : (fun x => (faddeevConjKernel τ x : ℂ) * Laplacian.laplacian χ x) =ᵐ[volume]
      fun x => (4 * π : ℂ)⁻¹ * (faddeevHarm τ x * Laplacian.laplacian χ x) -
        ((1 / (4 * π * ‖x‖) : ℝ) : ℂ) * Laplacian.laplacian χ x := by
    filter_upwards [ae_coord_ne_zero] with x hx
    rw [faddeevConjKernel_eq hx]; ring
  rw [integral_congr_ae hae]
  have hΔc := hasCompactSupport_laplacianC hχc
  have hΔ := continuous_laplacianC hχC
  have hi1 : Integrable fun x => (4 * π : ℂ)⁻¹ * (faddeevHarm τ x * Laplacian.laplacian χ x) :=
    (((continuous_faddeevHarm τ).mul hΔ).integrable_of_hasCompactSupport hΔc.mul_left).const_mul _
  have hi2 : Integrable fun x : R3 => ((1 / (4 * π * ‖x‖) : ℝ) : ℂ) * Laplacian.laplacian χ x := by
    have := locallyIntegrable_newtonKernel3D.integrable_smul_right_of_hasCompactSupport hΔ hΔc
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [newtonKernel3D, mul_comm]
  rw [integral_sub hi1 hi2, MeasureTheory.integral_const_mul,
    integral_faddeevHarm_mul_laplacian τ hχC hχc, integral_newton_mul_laplacianC hχC hχc]
  simp [hχ, conjCLM_apply]

end Fundamental

section Resolvent

/-! ### Strong form: `(Δ + 2ζ·∇)(G ⋆ f) = f`

`G` is locally integrable (`|G| ≤ 8/(π|x|)` a.e., rung 3a), so `G ⋆ f` is `C²` for `f ∈ C_c²`,
derivatives fall on `f`, and the distributional identity applied to `y ↦ f(x - y)` gives the
resolvent identity at every point. -/

open Filter
open scoped Convolution

local notation "Lc" => ContinuousLinearMap.lsmul ℝ ℂ

theorem fderiv_convC_apply {g ψ : R3 → ℂ} (hg : LocallyIntegrable g volume)
    (hψc : HasCompactSupport ψ) (hψ : ContDiff ℝ 1 ψ) (x a : R3) :
    fderiv ℝ (g ⋆[Lc, volume] ψ) x a = (g ⋆[Lc, volume] fun z => fderiv ℝ ψ z a) x := by
  rw [(HasCompactSupport.hasFDerivAt_convolution_right Lc hψc hg hψ x).fderiv]
  exact convolution_precompR_apply _ hg (hψc.fderiv ℝ) (hψ.continuous_fderiv one_ne_zero) x a

theorem fderiv_convC {g ψ : R3 → ℂ} (hg : LocallyIntegrable g volume)
    (hψc : HasCompactSupport ψ) (hψ : ContDiff ℝ 1 ψ) (a : R3) :
    (fun x => fderiv ℝ (g ⋆[Lc, volume] ψ) x a) = (g ⋆[Lc, volume] fun z => fderiv ℝ ψ z a) := by
  funext x; exact fderiv_convC_apply hg hψc hψ x a

theorem laplacian_convC {g ψ : R3 → ℂ} (hg : LocallyIntegrable g volume)
    (hψc : HasCompactSupport ψ) (hψ : ContDiff ℝ 2 ψ) (x : R3) :
    Laplacian.laplacian (g ⋆[Lc, volume] ψ) x = (g ⋆[Lc, volume] Laplacian.laplacian ψ) x := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hconv2 : ContDiff ℝ 2 (g ⋆[Lc, volume] ψ) :=
    HasCompactSupport.contDiff_convolution_right Lc (n := 2) hψc hg hψ
  have hD : ∀ i, ContDiff ℝ 1 (fun z => fderiv ℝ ψ z (e3 i)) := fun i =>
    (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hDc : ∀ i, HasCompactSupport (fun z => fderiv ℝ ψ z (e3 i)) := fun i =>
    (hψc.fderiv ℝ).comp_left (g := fun L : R3 →L[ℝ] ℂ => L (e3 i)) (by simp)
  have hDD : ∀ i, Continuous fun z => fderiv ℝ (fun z => fderiv ℝ ψ z (e3 i)) z (e3 i) := fun i =>
    ((hD i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDDc : ∀ i, HasCompactSupport fun z => fderiv ℝ (fun z => fderiv ℝ ψ z (e3 i)) z (e3 i) :=
    fun i => ((hDc i).fderiv ℝ).comp_left (g := fun L : R3 →L[ℝ] ℂ => L (e3 i)) (by simp)
  rw [laplacian_eq_sum_e3C hconv2]
  simp_rw [fderiv_convC hg hψc hψ1, fderiv_convC_apply hg (hDc _) (hD _)]
  have hl : Laplacian.laplacian ψ =
      fun z => ∑ i, fderiv ℝ (fun z => fderiv ℝ ψ z (e3 i)) z (e3 i) :=
    funext (laplacian_eq_sum_e3C hψ)
  rw [hl]
  simp only [convolution_def]
  rw [← MeasureTheory.integral_finsetSum]
  · congr 1; funext y; simp
  · intro i _
    exact (hDDc i).convolutionExists_right Lc hg (hDD i) x

theorem fderiv_reflect {f : R3 → ℂ} (hf : Differentiable ℝ f) (x y v : R3) :
    fderiv ℝ (fun y => f (x - y)) y v = -fderiv ℝ f (x - y) v := by
  have h : HasFDerivAt (fun y => f (x - y)) _ y :=
    ((hf (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x))
  rw [h.fderiv]; simp

theorem laplacian_reflect {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (x y : R3) :
    Laplacian.laplacian (fun y => f (x - y)) y = Laplacian.laplacian f (x - y) := by
  have hψ : ContDiff ℝ 2 fun y => f (x - y) := hf.comp (contDiff_const.sub contDiff_id)
  rw [laplacian_eq_sum_e3C hψ, laplacian_eq_sum_e3C hf]
  congr 1; funext i
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hD : Differentiable ℝ fun z => fderiv ℝ f z (e3 i) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  have h1 : (fun y => fderiv ℝ (fun y => f (x - y)) y (e3 i)) =
      fun y => -(fun z => fderiv ℝ f z (e3 i)) (x - y) := by
    funext y; exact fderiv_reflect hfd x y (e3 i)
  rw [h1, fderiv_fun_neg, neg_apply, fderiv_reflect hD x y (e3 i), neg_neg]

theorem aestronglyMeasurable_faddeevKernel3D (τ : ℝ) :
    AEStronglyMeasurable (faddeevKernel3D τ) volume := by
  have hm : AEStronglyMeasurable (fun x : R3 => Complex.exp (conjCLM τ x) *
      ((4 * π : ℂ)⁻¹ * faddeevHarm τ x - ((1 / (4 * π * ‖x‖) : ℝ) : ℂ))) volume := by
    refine ((continuous_cexp_clm _).aestronglyMeasurable).mul ?_
    refine ((continuous_const.mul (continuous_faddeevHarm τ)).aestronglyMeasurable).sub ?_
    exact (Complex.measurable_ofReal.comp
      (measurable_const.div (measurable_const.mul measurable_norm))).aestronglyMeasurable
  refine hm.congr ?_
  filter_upwards [ae_coord_ne_zero] with x hx
  rw [faddeevKernel3D_eq_conj, faddeevConjKernel_eq hx]

theorem locallyIntegrable_faddeevKernel3D {τ : ℝ} (hτ : 0 ≤ τ) :
    LocallyIntegrable (faddeevKernel3D τ) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 8 / π) (α := 1) (by simp) (by simp) ?_
    (aestronglyMeasurable_faddeevKernel3D τ)
  filter_upwards [ae_coord_ne_zero] with x hx
  rw [Real.rpow_neg_one]
  refine (norm_faddeevKernel3D_le hτ x hx).trans (le_of_eq ?_)
  field_simp

/-- **The Faddeev resolvent identity** (AH85, rung 3b, strong form): for `τ ≥ 0` and
`f ∈ C_c²(ℝ³, ℂ)`, `u = G ⋆ f` solves `Δu + 2ζ·∇u = f`, `ζ·∇ = τ (∂₀ - i ∂₁)`. -/
theorem faddeev_resolvent {τ : ℝ} (hτ : 0 ≤ τ) {f : R3 → ℂ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (x : R3) :
    Laplacian.laplacian (faddeevKernel3D τ ⋆[Lc, volume] f) x +
      2 * τ * (fderiv ℝ (faddeevKernel3D τ ⋆[Lc, volume] f) x (e3 0) -
        Complex.I * fderiv ℝ (faddeevKernel3D τ ⋆[Lc, volume] f) x (e3 1)) = f x := by
  have hG := locallyIntegrable_faddeevKernel3D hτ
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hD : ∀ i, Continuous fun z => fderiv ℝ f z (e3 i) := fun i =>
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDc : ∀ i, HasCompactSupport fun z => fderiv ℝ f z (e3 i) := fun i =>
    (hc.fderiv ℝ).comp_left (g := fun L : R3 →L[ℝ] ℂ => L (e3 i)) (by simp)
  have hΔ := continuous_laplacianC hf
  have hΔc := hasCompactSupport_laplacianC hc
  rw [laplacian_convC hG hc hf, fderiv_convC_apply hG hc hf1, fderiv_convC_apply hG hc hf1]
  have e1 := (hΔc.convolutionExists_right Lc hG hΔ x).integrable
  have e2 := ((hDc 0).convolutionExists_right Lc hG (hD 0) x).integrable
  have e3' := ((hDc 1).convolutionExists_right Lc hG (hD 1) x).integrable
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at e1 e2 e3' ⊢
  have hcomb : ∫ a, (faddeevKernel3D τ a * Laplacian.laplacian f (x - a) +
      2 * τ * (faddeevKernel3D τ a * fderiv ℝ f (x - a) (e3 0) -
        Complex.I * (faddeevKernel3D τ a * fderiv ℝ f (x - a) (e3 1)))) =
      (∫ a, faddeevKernel3D τ a * Laplacian.laplacian f (x - a)) +
        2 * τ * ((∫ a, faddeevKernel3D τ a * fderiv ℝ f (x - a) (e3 0)) -
          Complex.I * ∫ a, faddeevKernel3D τ a * fderiv ℝ f (x - a) (e3 1)) := by
    have e4 : Integrable (fun a => 2 * (τ : ℂ) *
        (faddeevKernel3D τ a * fderiv ℝ f (x - a) (e3 0) -
          Complex.I * (faddeevKernel3D τ a * fderiv ℝ f (x - a) (e3 1)))) :=
      (e2.sub (e3'.const_mul Complex.I)).const_mul _
    have e5 : Integrable (fun a => Complex.I * (faddeevKernel3D τ a * fderiv ℝ f (x - a) (e3 1))) :=
      e3'.const_mul Complex.I
    rw [integral_add e1 e4, MeasureTheory.integral_const_mul, integral_sub e2 e5,
      MeasureTheory.integral_const_mul]
  rw [← hcomb]
  set ψ : R3 → ℂ := fun y => f (x - y) with hψ
  have hψC : ContDiff ℝ 2 ψ := hf.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have key := integral_faddeevKernel3D_mul_transpose τ hψC hψc
  simp only [hψ, sub_zero] at key
  rw [← key]
  congr 1; funext y
  rw [laplacian_reflect hf, fderiv_reflect hfd, fderiv_reflect hfd]
  ring

end Resolvent

end MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D
