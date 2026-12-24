/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D

/-!
# 2D Homogeneous Energy Identity: Zero Far Field in Passive Media (DT link 5, rung R5e-2)

Rung R5e-1 (`LippmannSchwingerFredholm2D`) reduced invertibility of `1 - V_k η` on `L²(X)`,
`X ⊆ closedBall 0 R ⊆ ℝ²`, to uniqueness for the homogeneous equation `V_k η u = u`. This file
proves the energy half of that uniqueness in 2D: a homogeneous solution radiates no energy when the
medium is passive. It is the 2D analogue of link 1's 3D rung R2
(`HomogeneousFarFieldVanishing3DND`), redone from the 2D layer (R5a–R5e-1) without the 3D files.

## Main results

* `memLp_two_integral_mul_sub`: Young's inequality `L¹ ⋆ (L¹ ∩ L²) ⊆ L²` on `ℝ²` (lintegral
  Cauchy–Schwarz, `lintegral_mul_sq_le`).
* `damped_pairing2D`: for every `s ∈ L¹ ∩ L²(ℝ²)`, `k, γ > 0`,
  `Im ∫ conj((G_{γ-ik} ⋆ s)(x)) s(x) dx = -∫ L_{k,γ}(|ξ|) |ŝ(ξ)|² dξ` (Plancherel), with the
  Lorentzian `L_{k,γ}(r) = 2kγ / ((4π²r² - k² + γ²)² + (2kγ)²)` (`lorentzian2D`).
* `tendsto_lorentzian2D_radial`, `tendsto_lorentzian2D_fourier_sq`: as `γ → 0⁺`,
  `∫ L_{k,γ}(|ξ|) |𝓕 f(ξ)|² dξ → (8π)⁻¹ ∫_{S¹} |𝓕 f((k/2π) ω)|² dσ(ω)` for every `f ∈ L¹(ℝ²)`
  (polar coordinates `integral_R2_eq_polar` and the exact arctan antiderivative of `r L_{k,γ}`).
* `tendsto_damped_pairing2D`: physical-side limiting absorption,
  `∫ conj(G_{γ-ik} ⋆ s) s → ∫ conj(Φ_k ⋆ s) s` for `s ∈ L¹ ∩ L²` with bounded support (uniform
  majorant `|G_{γ-ik}(z)|, |Φ_k(z)| ≤ c₀ |z|^{-1/2}`, AM–GM against `1_{B} |z|^{-1} ∈ L¹(ℝ²)`).
* **`homogeneous_energy_identity2D`**: for every `k > 0`, every bounded contrast `η ∈ L²(X)` and
  every `u ∈ L²(X)` with `V_k η u = u`,
  `k² ∫_X (Im η) |u|² + k ∫_{S¹} |A(θ)|² dσ(θ) = 0`, `A = lsFarField2D k η u`.
* **`lsFarField2D_eq_zero_of_homogeneous`**: if moreover `Im η ≥ 0` a.e., then
  `∫_X (Im η)|u|² = 0` and `A(θ) = 0` for every unit `θ`;
  `scatteredField2D_eq_zero_of_homogeneous`: with Rellich (R5d-2), the scattered field of `u`
  vanishes at every `|x| > R`.
* `eq_zero_of_homogeneous_of_absorbing`, **`isUnit_one_sub_lsOp2D_of_absorbing`**: if
  `Im η > 0` a.e. on `X`, `u = 0`, so the 2D forward problem is uniquely solvable for every
  `k > 0`, no smallness.
* `isUnit_one_sub_lsOp2D_of_passive_of_farField_uniqueness`,
  `isUnit_one_sub_lsOp2D_of_passive_of_exterior_uniqueness`: for passive bounded `η`,
  invertibility follows from "homogeneous + zero exterior field ⇒ `u = 0`", which is the unique
  continuation rung R5e-3.

## Honest scope

Contrasts are bounded (`|η| ≤ B` a.e.), as in R5e-1's Rellich hookup, so that the source
`k² η u` is in `L²`. NOT proved here: unique continuation (R5e-3: the distributional identity
`(Δ + k²) Φ_k = -δ` and the very-weak PDE for the scattered field), hence not invertibility for
passive non-absorbing `η` (R5e-4 glue), nor Runge density or far-field uniqueness T5b (R5f).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric FourierTransform Complex
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.DampedGreen2D
open MathlibExt.Analysis.Scattering.RellichVolumePotential2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D

/-! ## Section 1: Young's inequality `L¹ ⋆ L² ⊆ L²` on `ℝ²` (lintegral Cauchy–Schwarz) -/

section Young

/-- Weighted Cauchy–Schwarz for lower integrals: `(∫ a b)² ≤ (∫ a) (∫ a b²)`. -/
theorem lintegral_mul_sq_le {μ : Measure R2} {a b : R2 → ℝ≥0∞} (ha : AEMeasurable a μ)
    (hb : AEMeasurable b μ) :
    (∫⁻ y, a y * b y ∂μ) ^ 2 ≤ (∫⁻ y, a y ∂μ) * ∫⁻ y, a y * b y ^ 2 ∂μ := by
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two)
    (ha.pow_const (1 / 2 : ℝ)) ((ha.pow_const (1 / 2 : ℝ)).mul hb)
  have hfg : (fun y => a y ^ (1 / 2 : ℝ) * (a y ^ (1 / 2 : ℝ) * b y)) =
      fun y => a y * b y := by
    ext y
    rw [← mul_assoc, ← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have h1 : (fun y => (a y ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) = a := funext fun y => hsq _
  have h2 : (fun y => (a y ^ (1 / 2 : ℝ) * b y) ^ (2 : ℝ)) = fun y => a y * b y ^ 2 := by
    ext y
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq, ENNReal.rpow_two]
  simp only [Pi.mul_apply] at h
  rw [hfg, h1, h2] at h
  calc (∫⁻ y, a y * b y ∂μ) ^ 2
      ≤ ((∫⁻ y, a y ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ y, a y * b y ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ bot_le h 2
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- **Young's inequality `L¹ ⋆ L² ⊆ L²`** on `ℝ²` (for `f ∈ L¹ ∩ L²`). -/
theorem memLp_two_integral_mul_sub {g f : R2 → ℂ} (hg : Integrable g) (hf1 : Integrable f)
    (hf2 : MemLp f 2) : MemLp (fun x => ∫ y, g (x - y) * f y) 2 := by
  have hconv : (fun x => ∫ y, g (x - y) * f y) =
      MeasureTheory.convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume := by
    ext x; rw [convolution_def]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  have hF1 : Integrable (fun x => ∫ y, g (x - y) * f y) := by
    rw [hconv]; exact hf1.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hF1.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hgm : AEMeasurable (fun y => ‖g y‖ₑ) := hg.aestronglyMeasurable.eNorm
  have hfm : AEMeasurable (fun y => ‖f y‖ₑ) := hf1.aestronglyMeasurable.eNorm
  set G1 : ℝ≥0∞ := ∫⁻ y, ‖g y‖ₑ with hG1
  set F2 : ℝ≥0∞ := ∫⁻ y, ‖f y‖ₑ ^ 2 with hF2
  have hG1fin : G1 < ⊤ := hg.2
  have hF2fin : F2 < ⊤ := by
    have := hf2.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hf2.aestronglyMeasurable] at this
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using this
  have hprod : AEMeasurable (fun p : R2 × R2 => ‖g (p.1 - p.2)‖ₑ * ‖f p.2‖ₑ ^ 2)
      ((volume : Measure R2).prod volume) := by
    have h1 : AEMeasurable (fun p : R2 × R2 => ‖g (p.1 - p.2)‖ₑ)
        ((volume : Measure R2).prod volume) :=
      hgm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
    exact h1.mul (hfm.comp_snd.pow_const 2)
  have hpt : ∀ x : R2, ‖∫ y, g (x - y) * f y‖ₑ ^ 2 ≤
      G1 * ∫⁻ y, ‖g (x - y)‖ₑ * ‖f y‖ₑ ^ 2 := fun x => by
    have hgx : AEMeasurable (fun y => ‖g (x - y)‖ₑ) :=
      hgm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left volume x)
    calc ‖∫ y, g (x - y) * f y‖ₑ ^ 2
        ≤ (∫⁻ y, ‖g (x - y)‖ₑ * ‖f y‖ₑ) ^ 2 := by
          refine pow_le_pow_left₀ bot_le ?_ 2
          refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
          simp only [eNorm_mul]
      _ ≤ (∫⁻ y, ‖g (x - y)‖ₑ) * ∫⁻ y, ‖g (x - y)‖ₑ * ‖f y‖ₑ ^ 2 :=
          lintegral_mul_sq_le hgx hfm
      _ = G1 * ∫⁻ y, ‖g (x - y)‖ₑ * ‖f y‖ₑ ^ 2 := by
          rw [lintegral_sub_left_eq_self (fun y => ‖g y‖ₑ) x]
  calc ∫⁻ x, ‖∫ y, g (x - y) * f y‖ₑ ^ 2
      ≤ ∫⁻ x, G1 * ∫⁻ y, ‖g (x - y)‖ₑ * ‖f y‖ₑ ^ 2 := lintegral_mono hpt
    _ = G1 * ∫⁻ y, ∫⁻ x, ‖g (x - y)‖ₑ * ‖f y‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ hG1fin.ne, lintegral_lintegral_swap hprod]
    _ = G1 * ∫⁻ y, G1 * ‖f y‖ₑ ^ 2 := by
        congr 1
        refine lintegral_congr fun y => ?_
        rw [lintegral_mul_const' _ _ (by
          exact (ENNReal.pow_lt_top eNorm_lt_top).ne),
          lintegral_sub_right_eq_self (fun z => ‖g z‖ₑ) y]
    _ = G1 * (G1 * F2) := by rw [lintegral_const_mul' _ _ hG1fin.ne]
    _ < ⊤ := ENNReal.mul_lt_top hG1fin (ENNReal.mul_lt_top hG1fin hF2fin)

end Young

/-! ## Section 2: the damped radiation pairing (Plancherel) -/

section DampedPairing

/-- The damped Helmholtz symbol denominator `4π²|ξ|² + (γ - ik)²` (Fourier transform of
`G_{γ-ik}` is its inverse, `fourier_dampedGreen2D`). -/
def dampedDen2D (k γ : ℝ) (ξ : R2) : ℂ :=
  (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) + ((γ : ℂ) - I * k) ^ 2

/-- Radial Lorentzian kernel `L_{k,γ}(r) = 2kγ / ((4π²r² - k² + γ²)² + (2kγ)²)` (same formula as
link 1's 3D `lorentzianEwaldKernel`); it is `-Im (1 / conj D)` at `r = |ξ|`. -/
def lorentzian2D (k γ r : ℝ) : ℝ :=
  2 * k * γ / ((4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 + γ ^ 2) ^ 2 + (2 * k * γ) ^ 2)

theorem lorentzian2D_pos {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (r : ℝ) :
    0 < lorentzian2D k γ r := by
  unfold lorentzian2D; positivity

theorem continuous_lorentzian2D {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) :
    Continuous (lorentzian2D k γ) := by
  unfold lorentzian2D
  exact continuous_const.div (by fun_prop) fun r => by positivity

theorem dampedDen2D_eq (k γ : ℝ) (ξ : R2) :
    dampedDen2D k γ ξ = (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + γ ^ 2 : ℝ)) : ℂ) -
      (((2 * k * γ : ℝ)) : ℂ) * I := by
  unfold dampedDen2D; push_cast; ring_nf; rw [I_sq]; ring

/-- `Im (conj(z / D) z) = -L_{k,γ}(|ξ|) |z|²`. -/
theorem im_conj_div_dampedDen2D_mul_self {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (ξ : R2) (z : ℂ) :
    (starRingEnd ℂ (z / dampedDen2D k γ ξ) * z).im = -(lorentzian2D k γ ‖ξ‖ * ‖z‖ ^ 2) := by
  set a : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + γ ^ 2
  set b : ℝ := 2 * k * γ
  have hb : 0 < b := by simp only [b]; positivity
  have hD : dampedDen2D k γ ξ = (a : ℂ) - (b : ℂ) * I := dampedDen2D_eq k γ ξ
  have hden : (a : ℂ) + (b : ℂ) * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this; linarith
  have hconj : starRingEnd ℂ (z / dampedDen2D k γ ξ) * z =
      (((‖z‖ ^ 2 : ℝ)) : ℂ) / ((a : ℂ) + (b : ℂ) * I) := by
    rw [map_div₀, hD]
    have h1 : starRingEnd ℂ ((a : ℂ) - (b : ℂ) * I) = (a : ℂ) + (b : ℂ) * I := by
      simp [Complex.conj_ofReal]
    rw [h1, div_mul_eq_mul_div, mul_comm, Complex.mul_conj']
    push_cast; ring
  rw [hconj, Complex.div_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.normSq_apply]
  unfold lorentzian2D
  have hpos : 0 < a * a + b * b := by nlinarith [mul_self_nonneg a, mul_pos hb hb]
  have hpos2 : a ^ 2 + b ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- **Damped Plancherel radiation identity** for every `s ∈ L¹ ∩ L²(ℝ²)`, `k > 0`, `γ > 0`:
`∫ conj((G_{γ-ik} ⋆ s)(x)) s(x) dx = ∫ conj(ŝ(ξ) / D(ξ)) ŝ(ξ) dξ`, the integrand on the right is
integrable, and the imaginary part is `-∫ L_{k,γ}(|ξ|) |ŝ(ξ)|² dξ`. -/
theorem damped_pairing2D {s : R2 → ℂ} (hs1 : Integrable s) (hs2 : MemLp s 2) {k γ : ℝ}
    (hk : 0 < k) (hγ : 0 < γ) :
    Integrable (fun ξ : R2 => lorentzian2D k γ ‖ξ‖ * ‖𝓕 s ξ‖ ^ 2) ∧
      (∫ x, starRingEnd ℂ (∫ y, dampedGreen2D ((γ : ℂ) - I * k) (x - y) * s y) * s x).im =
        -∫ ξ, lorentzian2D k γ ‖ξ‖ * ‖𝓕 s ξ‖ ^ 2 := by
  set α : ℂ := (γ : ℂ) - I * k with hα_def
  have hα : 0 < α.re := by simpa [hα_def] using hγ
  have hG1 := integrable_dampedGreen2D hα
  set f : R2 → ℂ := fun x => ∫ y, dampedGreen2D α (x - y) * s y with hf_def
  have hconv : f = convolution s (dampedGreen2D α) (ContinuousLinearMap.mul ℂ ℂ) volume := by
    ext x; rw [convolution_def]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  have hf1 : Integrable f := by
    rw [hconv]; exact hs1.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hG1
  have hf2 : MemLp f 2 := memLp_two_integral_mul_sub hG1 hs1 hs2
  have hFf : ∀ ξ, 𝓕 f ξ = 𝓕 s ξ / dampedDen2D k γ ξ := by
    intro ξ
    rw [hconv, Real.fourier_mul_convolution_eq hs1 hG1, fourier_dampedGreen2D hα,
      div_eq_mul_inv]
    rfl
  set fL : Lp ℂ 2 (volume : Measure R2) := hf2.toLp f
  set sL : Lp ℂ 2 (volume : Measure R2) := hs2.toLp s
  have hphys : inner ℂ fL sL = ∫ x, starRingEnd ℂ (f x) * s x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp, hs2.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  have hint_c : Integrable (fun ξ : R2 => inner ℂ ((𝓕 fL : Lp ℂ 2 volume) ξ)
      ((𝓕 sL : Lp ℂ 2 volume) ξ)) := L2.integrable_inner _ _
  have hae : (fun ξ : R2 => inner ℂ ((𝓕 fL : Lp ℂ 2 volume) ξ) ((𝓕 sL : Lp ℂ 2 volume) ξ))
      =ᵐ[volume] fun ξ => starRingEnd ℂ (𝓕 s ξ / dampedDen2D k γ ξ) * 𝓕 s ξ := by
    filter_upwards [(fourier_ae_eq_L2_R2 hf1 hf2).symm, (fourier_ae_eq_L2_R2 hs1 hs2).symm]
      with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, hFf, mul_comm]
  have hfour : inner ℂ fL sL = ∫ ξ, starRingEnd ℂ (𝓕 s ξ / dampedDen2D k γ ξ) * 𝓕 s ξ := by
    rw [← Lp.inner_fourier_eq fL sL, L2.inner_def]
    exact integral_congr_ae hae
  have hint : Integrable (fun ξ => starRingEnd ℂ (𝓕 s ξ / dampedDen2D k γ ξ) * 𝓕 s ξ) :=
    hint_c.congr hae
  have him_ae : (fun ξ => (starRingEnd ℂ (𝓕 s ξ / dampedDen2D k γ ξ) * 𝓕 s ξ).im) =
      fun ξ => -(lorentzian2D k γ ‖ξ‖ * ‖𝓕 s ξ‖ ^ 2) :=
    funext fun ξ => im_conj_div_dampedDen2D_mul_self hk hγ ξ _
  have hint_im : Integrable (fun ξ => -(lorentzian2D k γ ‖ξ‖ * ‖𝓕 s ξ‖ ^ 2)) := by
    rw [← him_ae]; exact Complex.imCLM.integrable_comp hint
  refine ⟨by simpa using hint_im.neg, ?_⟩
  change (∫ x, starRingEnd ℂ (f x) * s x).im = _
  rw [← hphys, hfour, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
  simp only [Complex.imCLM_apply]
  rw [him_ae, integral_neg]

end DampedPairing

/-! ## Section 3: the radial Lorentzian approximate identity on the circle `2πr = k` -/

section RadialLimit

theorem hasDerivAt_lorentzian2DAntideriv {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (r : ℝ) :
    HasDerivAt
      (fun t : ℝ => (8 * Real.pi ^ 2)⁻¹ *
        Real.arctan ((4 * Real.pi ^ 2 * t ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ)))
      (lorentzian2D k γ r * r) r := by
  have h2kγ : 2 * k * γ ≠ 0 := by positivity
  have h8pi : 8 * Real.pi ^ 2 ≠ 0 := by positivity
  have harg : HasDerivAt (fun t : ℝ => (4 * Real.pi ^ 2 * t ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ))
      (8 * Real.pi ^ 2 * r / (2 * k * γ)) r := by
    have h1 : HasDerivAt (fun t : ℝ => 4 * Real.pi ^ 2 * t ^ 2) (8 * Real.pi ^ 2 * r) r := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      exact (hsq.const_mul (4 * Real.pi ^ 2)).congr_deriv (by ring)
    exact ((h1.sub_const (k ^ 2)).add_const (γ ^ 2)).div_const (2 * k * γ)
  have hatan := (Real.hasDerivAt_arctan _).comp r harg
  refine (hatan.const_mul (8 * Real.pi ^ 2)⁻¹).congr_deriv ?_
  unfold lorentzian2D
  have hden_ne : (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 + γ ^ 2) ^ 2 + (2 * k * γ) ^ 2 ≠ 0 := by
    positivity
  field_simp [h2kγ, h8pi, hden_ne]; ring

/-- The arctan argument `A_γ(r) = (4π²r² - k² + γ²) / (2kγ)`. -/
def lorentzArg (k γ r : ℝ) : ℝ := (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ)

theorem integral_Ioc_lorentzian2D_mul {k γ a b : ℝ} (hk : 0 < k) (hγ : 0 < γ) (hab : a ≤ b) :
    ∫ r in Set.Ioc a b, lorentzian2D k γ r * r =
      (8 * Real.pi ^ 2)⁻¹ * (Real.arctan (lorentzArg k γ b) - Real.arctan (lorentzArg k γ a)) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hcont : Continuous (fun r : ℝ => lorentzian2D k γ r * r) :=
    (continuous_lorentzian2D hk hγ).mul continuous_id
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_lorentzian2DAntideriv hk hγ r) (hcont.intervalIntegrable a b)]
  unfold lorentzArg; ring

theorem tendsto_lorentzArg_atTop {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) :
    Tendsto (lorentzArg k γ) atTop atTop := by
  unfold lorentzArg
  refine Tendsto.atTop_div_const (by positivity) ?_
  refine tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ ?_)
  exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)

theorem integrableOn_Ioi_lorentzian2D_mul {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (c : ℝ) :
    IntegrableOn (fun r => lorentzian2D k γ r * r) (Set.Ioi c) ∧
      ∫ r in Set.Ioi c, lorentzian2D k γ r * r =
        (8 * Real.pi ^ 2)⁻¹ * (Real.pi / 2 - Real.arctan (lorentzArg k γ c)) := by
  have hderiv : ∀ r ∈ Set.Ioi c, HasDerivAt
      (fun t : ℝ => (8 * Real.pi ^ 2)⁻¹ * Real.arctan (lorentzArg k γ t))
      (lorentzian2D k γ r * r) r := fun r _ => hasDerivAt_lorentzian2DAntideriv hk hγ r
  have hcont : ContinuousWithinAt (fun t : ℝ => (8 * Real.pi ^ 2)⁻¹ * Real.arctan
      (lorentzArg k γ t)) (Set.Ici c) c := by
    unfold lorentzArg; fun_prop
  have hlim : Tendsto (fun t : ℝ => (8 * Real.pi ^ 2)⁻¹ * Real.arctan (lorentzArg k γ t)) atTop
      (𝓝 ((8 * Real.pi ^ 2)⁻¹ * (Real.pi / 2))) :=
    ((tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp
      (tendsto_lorentzArg_atTop hk hγ)).const_mul _
  have hnn : ∀ r ∈ Set.Ioi c, (0 : ℝ) ≤ lorentzian2D k γ r * r ∨ True := fun _ _ => Or.inr trivial
  clear hnn
  have hint : IntegrableOn (fun r => lorentzian2D k γ r * r) (Set.Ioi c) := by
    rcases le_or_gt 0 c with hc | hc
    · exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv
        (fun r hr => mul_nonneg (lorentzian2D_pos hk hγ r).le (hc.trans hr.le)) hlim
    · have h0 : IntegrableOn (fun r => lorentzian2D k γ r * r) (Set.Ioi 0) := by
        refine integrableOn_Ioi_deriv_of_nonneg (by fun_prop)
          (fun r _ => hasDerivAt_lorentzian2DAntideriv hk hγ r)
          (fun r hr => mul_nonneg (lorentzian2D_pos hk hγ r).le (le_of_lt hr)) hlim
      have h1 : IntegrableOn (fun r => lorentzian2D k γ r * r) (Set.Ioc c 0) :=
        ((continuous_lorentzian2D hk hγ).mul continuous_id).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      rw [← Set.Ioc_union_Ioi_eq_Ioi hc.le]
      exact h1.union h0
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim]
  ring

/-- **Radial Lorentzian approximate identity in 2D (`γ → 0⁺`):** for every `k > 0` and every
continuous `h : ℝ → ℝ` with `0 ≤ h ≤ M`,
`∫_0^∞ r L_{k,γ}(r) h(r) dr → h(k / 2π) / (8π)`. -/
theorem tendsto_lorentzian2D_radial {k M : ℝ} (hk : 0 < k) (h : ℝ → ℝ) (hcont : Continuous h)
    (hbd : ∀ r : ℝ, 0 ≤ h r ∧ h r ≤ M) :
    Tendsto (fun γ : ℝ => ∫ r in Set.Ioi (0 : ℝ), r * lorentzian2D k γ r * h r)
      (𝓝[>] 0) (𝓝 ((8 * Real.pi)⁻¹ * h (k / (2 * Real.pi)))) := by
  set r₀ : ℝ := k / (2 * Real.pi) with hr₀_def
  have hr₀_pos : 0 < r₀ := by positivity
  have hM : 0 ≤ M := (hbd 0).1.trans (hbd 0).2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε_g : 0 < ε * Real.pi := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (ε * Real.pi) hε_g
  set δ : ℝ := min (r₀ / 2) (δ₀ / 2) with hδ_def
  have hδ_pos : 0 < δ := lt_min (half_pos hr₀_pos) (half_pos hδ₀_pos)
  set a : ℝ := r₀ - δ with ha_def
  set b : ℝ := r₀ + δ with hb_def
  have hδr : δ ≤ r₀ / 2 := min_le_left _ _
  have hδδ : δ ≤ δ₀ / 2 := min_le_right _ _
  have ha_pos : 0 < a := by linarith
  have hab : a ≤ b := by linarith
  have hb_pos : 0 < b := by linarith
  have hh_near : ∀ r ∈ Set.Ioc a b, |h r - h r₀| ≤ ε * Real.pi := fun r hr => by
    have hdist : dist r r₀ < δ₀ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
    exact (hδ₀ hdist).le
  -- signs of the arctan arguments at `0`, `a`, `b`
  have hkpi : k = 2 * Real.pi * r₀ := by rw [hr₀_def]; field_simp
  have hd0 : 4 * Real.pi ^ 2 * 0 ^ 2 - k ^ 2 < 0 := by nlinarith
  have hda : 4 * Real.pi ^ 2 * a ^ 2 - k ^ 2 < 0 := by
    rw [hkpi]
    have h1 : a < r₀ := by linarith
    have : (2 * Real.pi * a) ^ 2 < (2 * Real.pi * r₀) ^ 2 := by
      apply pow_lt_pow_left₀ _ (by positivity) two_ne_zero
      exact mul_lt_mul_of_pos_left h1 (by positivity)
    nlinarith
  have hdb : 0 < 4 * Real.pi ^ 2 * b ^ 2 - k ^ 2 := by
    rw [hkpi]
    have h1 : r₀ < b := by linarith
    have : (2 * Real.pi * r₀) ^ 2 < (2 * Real.pi * b) ^ 2 := by
      apply pow_lt_pow_left₀ _ (by positivity) two_ne_zero
      exact mul_lt_mul_of_pos_left h1 (by positivity)
    nlinarith
  have harg_pos : ∀ {d : ℝ}, 0 < d →
      Tendsto (fun γ : ℝ => Real.arctan ((d + γ ^ 2) / (2 * k * γ))) (𝓝[>] 0)
        (𝓝 (Real.pi / 2)) := fun {d} hd => by
    have hdiv : Tendsto (fun γ : ℝ => (d + γ ^ 2) / (2 * k * γ)) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun γ : ℝ => (2 * k * γ)⁻¹) (𝓝[>] 0) atTop := by
        have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop
          (show 0 < (2 * k)⁻¹ by positivity)
        exact this.congr fun γ => by rw [mul_inv, mul_inv, mul_inv]
      have h2 : Tendsto (fun γ : ℝ => d + γ ^ 2) (𝓝[>] 0) (𝓝 d) := by
        have : Continuous (fun γ : ℝ => d + γ ^ 2) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [div_eq_mul_inv] using h2.pos_mul_atTop hd h1
    exact (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp hdiv
  have harg_neg : ∀ {d : ℝ}, d < 0 →
      Tendsto (fun γ : ℝ => Real.arctan ((d + γ ^ 2) / (2 * k * γ))) (𝓝[>] 0)
        (𝓝 (-(Real.pi / 2))) := fun {d} hd => by
    have hdiv : Tendsto (fun γ : ℝ => (d + γ ^ 2) / (2 * k * γ)) (𝓝[>] 0) atBot := by
      have h1 : Tendsto (fun γ : ℝ => (2 * k * γ)⁻¹) (𝓝[>] 0) atTop := by
        have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop
          (show 0 < (2 * k)⁻¹ by positivity)
        exact this.congr fun γ => by rw [mul_inv, mul_inv, mul_inv]
      have h2 : Tendsto (fun γ : ℝ => d + γ ^ 2) (𝓝[>] 0) (𝓝 d) := by
        have : Continuous (fun γ : ℝ => d + γ ^ 2) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [div_eq_mul_inv] using h2.neg_mul_atTop hd h1
    exact (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atBot).1.comp hdiv
  have hA : ∀ (c γ : ℝ), lorentzArg k γ c = ((4 * Real.pi ^ 2 * c ^ 2 - k ^ 2) + γ ^ 2) /
      (2 * k * γ) := fun c γ => by unfold lorentzArg; ring_nf
  set I1 : ℝ → ℝ := fun γ => (8 * Real.pi ^ 2)⁻¹ *
    (Real.arctan (lorentzArg k γ a) - Real.arctan (lorentzArg k γ 0)) with hI1
  set I2 : ℝ → ℝ := fun γ => (8 * Real.pi ^ 2)⁻¹ *
    (Real.arctan (lorentzArg k γ b) - Real.arctan (lorentzArg k γ a)) with hI2
  set I3 : ℝ → ℝ := fun γ => (8 * Real.pi ^ 2)⁻¹ *
    (Real.pi / 2 - Real.arctan (lorentzArg k γ b)) with hI3
  have hI1_lim : Tendsto I1 (𝓝[>] 0) (𝓝 0) := by
    have h := (harg_neg hda).sub (harg_neg hd0)
    simp_rw [← hA] at h
    have h0 : -(Real.pi / 2) - -(Real.pi / 2) = 0 := by ring
    rw [h0] at h
    simpa only [hI1, mul_zero] using h.const_mul (8 * Real.pi ^ 2)⁻¹
  have hI2_lim : Tendsto I2 (𝓝[>] 0) (𝓝 (8 * Real.pi)⁻¹) := by
    have h := (harg_pos hdb).sub (harg_neg hda)
    simp_rw [← hA] at h
    have hval : (8 * Real.pi ^ 2)⁻¹ * (Real.pi / 2 - -(Real.pi / 2)) = (8 * Real.pi)⁻¹ := by
      field_simp; ring
    rw [← hval]
    exact h.const_mul (8 * Real.pi ^ 2)⁻¹
  have hI3_lim : Tendsto I3 (𝓝[>] 0) (𝓝 0) := by
    have h := (harg_pos hdb)
    simp_rw [← hA] at h
    have h' := (tendsto_const_nhds (x := Real.pi / 2)).sub h
    rw [sub_self] at h'
    simpa only [hI3, mul_zero] using h'.const_mul (8 * Real.pi ^ 2)⁻¹
  have hev1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, M * I1 γ < ε / 4 := by
    have hlim : Tendsto (fun γ => M * I1 γ) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hI1_lim.const_mul M
    exact hlim.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ γ : ℝ in 𝓝[>] 0, |I2 γ - (8 * Real.pi)⁻¹| * (h r₀ + 1) < ε / 4 := by
    have hlim : Tendsto (fun γ => |I2 γ - (8 * Real.pi)⁻¹| * (h r₀ + 1)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hI2_lim).mul_const (h r₀ + 1)
      simpa only [Real.norm_eq_abs, zero_mul] using h1
    exact hlim.eventually (gt_mem_nhds (by linarith))
  have hev3 : ∀ᶠ γ : ℝ in 𝓝[>] 0, I2 γ < (4 * Real.pi)⁻¹ := by
    have hlt : (8 * Real.pi)⁻¹ < (4 * Real.pi)⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) (by positivity)]; linarith [Real.pi_pos]
    exact hI2_lim.eventually (gt_mem_nhds hlt)
  have hev4 : ∀ᶠ γ : ℝ in 𝓝[>] 0, M * I3 γ < ε / 4 := by
    have hlim : Tendsto (fun γ => M * I3 γ) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hI3_lim.const_mul M
    exact hlim.eventually (gt_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, hev1, hev2, hev3, hev4] with γ hγ h1 h2 h3 h4
  have hγ_pos : 0 < γ := hγ
  rw [Real.dist_eq]
  set φ : ℝ → ℝ := fun r => r * lorentzian2D k γ r * h r with hφ_def
  have hLr : Continuous (fun r => lorentzian2D k γ r * r) :=
    (continuous_lorentzian2D hk hγ_pos).mul continuous_id
  have hφ_cont : Continuous φ :=
    (continuous_id.mul (continuous_lorentzian2D hk hγ_pos)).mul hcont
  have hφ_le : ∀ r, 0 ≤ r → φ r ≤ M * (lorentzian2D k γ r * r) := fun r hr => by
    have hL := (lorentzian2D_pos hk hγ_pos r).le
    calc r * lorentzian2D k γ r * h r ≤ r * lorentzian2D k γ r * M :=
          mul_le_mul_of_nonneg_left (hbd r).2 (mul_nonneg hr hL)
      _ = M * (lorentzian2D k γ r * r) := by ring
  have hφ_nn : ∀ r, 0 ≤ r → 0 ≤ φ r := fun r hr =>
    mul_nonneg (mul_nonneg hr (lorentzian2D_pos hk hγ_pos r).le) (hbd r).1
  have hInt1 : IntegrableOn φ (Set.Ioc 0 a) :=
    hφ_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hInt2 : IntegrableOn φ (Set.Ioc a b) :=
    hφ_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  obtain ⟨hInt3L, hI3eq⟩ := integrableOn_Ioi_lorentzian2D_mul hk hγ_pos b
  have hInt3 : IntegrableOn φ (Set.Ioi b) := by
    refine (hInt3L.const_mul M).mono' hφ_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : b < r)
    rw [Real.norm_of_nonneg (hφ_nn r (by linarith))]
    exact hφ_le r (by linarith)
  have hU1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := (Set.Ioc_union_Ioi_eq_Ioi ha_pos.le).symm
  have hU2 : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
  have hsplit : ∫ r in Set.Ioi (0 : ℝ), φ r =
      (∫ r in Set.Ioc 0 a, φ r) + (∫ r in Set.Ioc a b, φ r) + (∫ r in Set.Ioi b, φ r) := by
    rw [hU1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hInt1
        (by rw [hU2]; exact hInt2.union hInt3),
      hU2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hInt2 hInt3, add_assoc]
  have hp1_nn : 0 ≤ ∫ r in Set.Ioc 0 a, φ r :=
    setIntegral_nonneg measurableSet_Ioc fun r hr => hφ_nn r hr.1.le
  have hp1_le : ∫ r in Set.Ioc 0 a, φ r ≤ M * I1 γ := by
    have hle := setIntegral_mono_on hInt1
      ((hLr.const_mul M).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc fun r hr => hφ_le r hr.1.le
    rw [integral_const_mul, integral_Ioc_lorentzian2D_mul hk hγ_pos ha_pos.le] at hle
    exact hle
  have hp3_nn : 0 ≤ ∫ r in Set.Ioi b, φ r :=
    setIntegral_nonneg measurableSet_Ioi fun r (hr : b < r) => hφ_nn r (by linarith)
  have hp3_le : ∫ r in Set.Ioi b, φ r ≤ M * I3 γ := by
    have hle := setIntegral_mono_on hInt3 (hInt3L.const_mul M) measurableSet_Ioi
      fun r (hr : b < r) => hφ_le r (by linarith)
    rw [integral_const_mul, hI3eq] at hle
    exact hle
  have hI2_eq : ∫ r in Set.Ioc a b, lorentzian2D k γ r * r = I2 γ :=
    integral_Ioc_lorentzian2D_mul hk hγ_pos hab
  have hIntL : IntegrableOn (fun r => lorentzian2D k γ r * r) (Set.Ioc a b) :=
    hLr.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hp2_diff : |(∫ r in Set.Ioc a b, φ r) - h r₀ * I2 γ| ≤ (ε * Real.pi) * I2 γ := by
    have heq_sub : (∫ r in Set.Ioc a b, φ r) - h r₀ * I2 γ =
        ∫ r in Set.Ioc a b, (h r - h r₀) * (lorentzian2D k γ r * r) := by
      rw [← hI2_eq, ← integral_const_mul, ← integral_sub hInt2 (hIntL.const_mul _)]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      simp only [hφ_def]; ring
    rw [heq_sub, ← Real.norm_eq_abs]
    have hInt_diff : IntegrableOn
        (fun r => (h r - h r₀) * (lorentzian2D k γ r * r)) (Set.Ioc a b) := by
      refine (hInt2.sub (hIntL.const_mul (h r₀))).congr_fun (fun r _ => ?_) measurableSet_Ioc
      simp only [hφ_def, Pi.sub_apply]; ring
    calc ‖∫ r in Set.Ioc a b, (h r - h r₀) * (lorentzian2D k γ r * r)‖
        ≤ ∫ r in Set.Ioc a b, ‖(h r - h r₀) * (lorentzian2D k γ r * r)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ r in Set.Ioc a b, (ε * Real.pi) * (lorentzian2D k γ r * r) := by
          refine setIntegral_mono_on hInt_diff.norm (hIntL.const_mul _) measurableSet_Ioc
            fun r hr => ?_
          rw [Real.norm_eq_abs, abs_mul]
          have hrL_nn : 0 ≤ lorentzian2D k γ r * r :=
            mul_nonneg (lorentzian2D_pos hk hγ_pos r).le (ha_pos.trans hr.1).le
          rw [abs_of_nonneg hrL_nn]
          exact mul_le_mul_of_nonneg_right (hh_near r hr) hrL_nn
      _ = (ε * Real.pi) * I2 γ := by rw [integral_const_mul, hI2_eq]
  have hp2_total : |(∫ r in Set.Ioc a b, φ r) - (8 * Real.pi)⁻¹ * h r₀| < ε / 4 + ε / 4 := by
    have hhr0 : 0 ≤ h r₀ := (hbd r₀).1
    have htermA : (ε * Real.pi) * I2 γ < ε / 4 := by
      have h1a := mul_lt_mul_of_pos_left h3 hε_g
      have h2a : ε * Real.pi * (4 * Real.pi)⁻¹ = ε / 4 := by field_simp
      linarith
    have htermB : |h r₀ * I2 γ - (8 * Real.pi)⁻¹ * h r₀| < ε / 4 := by
      rw [show h r₀ * I2 γ - (8 * Real.pi)⁻¹ * h r₀ = (I2 γ - (8 * Real.pi)⁻¹) * h r₀ by ring,
        abs_mul, abs_of_nonneg hhr0]
      have hle : |I2 γ - (8 * Real.pi)⁻¹| * h r₀ ≤ |I2 γ - (8 * Real.pi)⁻¹| * (h r₀ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      linarith
    have htri := abs_sub_le (∫ r in Set.Ioc a b, φ r) (h r₀ * I2 γ) ((8 * Real.pi)⁻¹ * h r₀)
    linarith
  rw [hsplit]
  have hfinal : |(∫ r in Set.Ioc 0 a, φ r) + (∫ r in Set.Ioc a b, φ r) +
      (∫ r in Set.Ioi b, φ r) - (8 * Real.pi)⁻¹ * h r₀| ≤
      (∫ r in Set.Ioc 0 a, φ r) + |(∫ r in Set.Ioc a b, φ r) - (8 * Real.pi)⁻¹ * h r₀| +
        (∫ r in Set.Ioi b, φ r) := by
    rw [abs_le]; constructor <;>
      linarith [abs_le.mp (le_refl |(∫ r in Set.Ioc a b, φ r) - (8 * Real.pi)⁻¹ * h r₀|)]
  linarith

end RadialLimit

/-! ## Section 4: polar coordinates in `ℝ²` and the Fourier-side `γ → 0⁺` limit -/

section FourierLimit

/-- **Polar coordinates in `ℝ²`:** for every `F ∈ L¹(ℝ²)`,
`∫ F = ∫_0^∞ r ∫_{S¹} F(r ω) dσ(ω) dr`. -/
theorem integral_R2_eq_polar {F : R2 → ℝ} (hF : Integrable F) :
    ∫ ξ, F ξ = ∫ r in Set.Ioi (0 : ℝ), r *
      ∫ ω : Metric.sphere (0 : R2) 1, F (r • (ω : R2)) ∂((volume : Measure R2).toSphere) := by
  have hdim : Module.finrank ℝ R2 - 1 = 1 := by rw [finrank_euclideanSpace_fin]
  have hF_compl : Integrable (fun x : ({(0 : R2)}ᶜ : Set R2) => F x.1)
      ((volume : Measure R2).comap Subtype.val) := by
    change Integrable (F ∘ Subtype.val) ((volume : Measure R2).comap Subtype.val)
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hF.integrableOn
  have hmp := (volume : Measure R2).measurePreserving_homeomorphUnitSphereProd
  let G : Metric.sphere (0 : R2) 1 × Set.Ioi (0 : ℝ) → ℝ := fun p => F (p.2.1 • p.1.1)
  have hcomp_eq : G ∘ homeomorphUnitSphereProd R2 = fun x : ({(0 : R2)}ᶜ : Set R2) => F x.1 := by
    ext x
    simp only [Function.comp_apply, G, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    have hnorm_ne : ‖(x : R2)‖ ≠ 0 := norm_ne_zero_iff.mpr x.2
    rw [smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
  have hG_int : Integrable G
      ((volume : Measure R2).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ R2 - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _), hcomp_eq]
    exact hF_compl
  have hstep1 : ∫ ξ : R2, F ξ = ∫ x : ({(0 : R2)}ᶜ : Set R2), F x.1
      ∂((volume : Measure R2).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
  have hstep2 : ∫ x : ({(0 : R2)}ᶜ : Set R2), F x.1 ∂((volume : Measure R2).comap Subtype.val) =
      ∫ p, G p ∂((volume : Measure R2).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ R2 - 1))) := by
    rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _) G]
    exact integral_congr_ae (Eventually.of_forall fun x => (congrFun hcomp_eq x).symm)
  rw [hstep1, hstep2, integral_prod_symm G hG_int, hdim]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const 1).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ 1) •
        ∫ ω : Metric.sphere (0 : R2) 1, F (r • (ω : R2)) ∂((volume : Measure R2).toSphere))]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [NNReal.smul_def, pow_one, Real.coe_toNNReal _ (le_of_lt hr), smul_eq_mul]

theorem norm_fourier_le_integral_norm2D {f : R2 → ℂ} (ξ : R2) : ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := by
  rw [Real.fourier_eq]
  calc ‖∫ x : R2, Real.fourierChar (-⟪x, ξ⟫) • f x‖
      ≤ ∫ x : R2, ‖Real.fourierChar (-⟪x, ξ⟫) • f x‖ := norm_integral_le_integral_norm _
    _ = ∫ x : R2, ‖f x‖ := by simp_rw [Circle.norm_smul]

theorem integrable_lorentzian2D_norm {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) :
    Integrable (fun ξ : R2 => lorentzian2D k γ ‖ξ‖) := by
  have hdim : Module.finrank ℝ R2 - 1 = 1 := by rw [finrank_euclideanSpace_fin]
  rw [integrable_fun_norm_addHaar (μ := (volume : Measure R2)) (f := lorentzian2D k γ), hdim]
  refine ((integrableOn_Ioi_lorentzian2D_mul hk hγ 0).1).congr_fun (fun r _ => ?_)
    measurableSet_Ioi
  simp [mul_comm]

/-- **Fourier-side limit (`γ → 0⁺`):** for every `f ∈ L¹(ℝ²)`,
`∫ L_{k,γ}(|ξ|) |𝓕 f(ξ)|² dξ → (8π)⁻¹ ∫_{S¹} |𝓕 f((k/2π) ω)|² dσ(ω)`. -/
theorem tendsto_lorentzian2D_fourier_sq {k : ℝ} (hk : 0 < k) {f : R2 → ℂ} (hf : Integrable f) :
    Tendsto (fun γ : ℝ => ∫ ξ, lorentzian2D k γ ‖ξ‖ * ‖𝓕 f ξ‖ ^ 2) (𝓝[>] 0)
      (𝓝 ((8 * Real.pi)⁻¹ *
        ∫ ω : Metric.sphere (0 : R2) 1, ‖𝓕 f ((k / (2 * Real.pi)) • (ω : R2))‖ ^ 2
          ∂((volume : Measure R2).toSphere))) := by
  have hFf_cont : Continuous (fun ξ : R2 => 𝓕 f ξ) := continuous_fourier_R2 hf
  set M_f : ℝ := ∫ x, ‖f x‖
  have hFf_bd : ∀ ξ : R2, ‖𝓕 f ξ‖ ^ 2 ≤ M_f ^ 2 := fun ξ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_le_integral_norm2D ξ) 2
  set σ : Measure (Metric.sphere (0 : R2) 1) := (volume : Measure R2).toSphere
  set F_sph : ℝ → Metric.sphere (0 : R2) 1 → ℝ := fun r ω => ‖𝓕 f (r • (ω : R2))‖ ^ 2
  set h : ℝ → ℝ := fun r => ∫ ω, F_sph r ω ∂σ with hh_def
  have hF_cont_ω : ∀ r : ℝ, Continuous (F_sph r) := fun r =>
    (hFf_cont.comp (continuous_subtype_val.const_smul r)).norm.pow 2
  have hF_cont_r : ∀ ω : Metric.sphere (0 : R2) 1, Continuous (fun r : ℝ => F_sph r ω) :=
    fun ω => (hFf_cont.comp (continuous_id.smul continuous_const)).norm.pow 2
  have hbound : ∀ r ω, ‖F_sph r ω‖ ≤ M_f ^ 2 := fun r ω => by
    simp only [F_sph]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hFf_bd _
  have hh_cont : Continuous h :=
    continuous_of_dominated (fun r => (hF_cont_ω r).aestronglyMeasurable)
      (fun r => Eventually.of_forall (hbound r)) (integrable_const _)
      (Eventually.of_forall hF_cont_r)
  have hh_bd : ∀ r : ℝ, 0 ≤ h r ∧ h r ≤ σ.real Set.univ * M_f ^ 2 := fun r => by
    refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
    have hint_l : Integrable (F_sph r) σ :=
      (integrable_const (M_f ^ 2)).mono' (hF_cont_ω r).aestronglyMeasurable
        (Eventually.of_forall (hbound r))
    have hle := integral_mono hint_l (integrable_const (M_f ^ 2)) fun ω => hFf_bd (r • (ω : R2))
    rwa [integral_const, smul_eq_mul] at hle
  have hrad := tendsto_lorentzian2D_radial hk h hh_cont hh_bd
  refine hrad.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  have hF_int : Integrable (fun ξ : R2 => lorentzian2D k γ ‖ξ‖ * ‖𝓕 f ξ‖ ^ 2) := by
    refine ((integrable_lorentzian2D_norm hk hγ).mul_const (M_f ^ 2)).mono'
      (((continuous_lorentzian2D hk hγ).comp continuous_norm).mul
        (hFf_cont.norm.pow 2)).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    have hL := (lorentzian2D_pos hk hγ ‖ξ‖).le
    rw [Real.norm_of_nonneg (mul_nonneg hL (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hFf_bd ξ) hL
  symm
  rw [integral_R2_eq_polar hF_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have hnorm_smul : ∀ ω : Metric.sphere (0 : R2) 1, ‖r • (ω : R2)‖ = r := fun ω => by
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
  simp_rw [hnorm_smul]
  rw [integral_const_mul]
  simp only [h, F_sph]; ring

end FourierLimit

/-! ## Section 5: the physical-side `γ → 0⁺` limit of the damped pairing -/

section PhysicalLimit

/-- The constant in the uniform bound `|G_{γ-ik}(z)|, |Φ_k(z)| ≤ c₀(k) |z|^{-1/2}`. -/
def greenBoundConst (k : ℝ) : ℝ := (2 * k) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi / (2 * Real.pi)

theorem greenBoundConst_nonneg {k : ℝ} (hk : 0 < k) : 0 ≤ greenBoundConst k := by
  unfold greenBoundConst; positivity

/-- `|G_α(z)| ≤ c₀(k) |z|^{-1/2}` for every `α` with `Re α ≥ 0` and `|α| ≥ k`. -/
theorem norm_dampedGreen2D_le_rpow {k : ℝ} (hk : 0 < k) {α : ℂ} (hα : 0 ≤ α.re) (hkα : k ≤ ‖α‖)
    (z : R2) : ‖dampedGreen2D α z‖ ≤ greenBoundConst k * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
  refine (norm_dampedGreen2D_le hα z).trans ?_
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have he : Real.exp (-(α.re * ‖z‖)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hr : (2 * ‖α‖ * ‖z‖) ^ (-(1 / 2 : ℝ)) ≤ (2 * k * ‖z‖) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) hzp.le) (by norm_num)
  have h0 : 0 ≤ (2 * ‖α‖ * ‖z‖) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hsplit : (2 * k * ‖z‖) ^ (-(1 / 2 : ℝ)) =
      (2 * k) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (-(1 / 2 : ℝ)) := Real.mul_rpow (by positivity) hzp.le
  rw [hsplit] at hr
  unfold greenBoundConst
  calc Real.exp (-(α.re * ‖z‖)) * (2 * ‖α‖ * ‖z‖) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi /
        (2 * Real.pi)
      ≤ 1 * ((2 * k) ^ (-(1 / 2 : ℝ)) * ‖z‖ ^ (-(1 / 2 : ℝ))) * Real.sqrt Real.pi /
        (2 * Real.pi) := by gcongr
    _ = _ := by ring

/-- The same bound for the outgoing Green function `Φ_k = G_{-ik}`. -/
theorem norm_green2D_le_rpow_half {k : ℝ} (hk : 0 < k) (z : R2) :
    ‖green2D k z‖ ≤ greenBoundConst k * ‖z‖ ^ (-(1 / 2 : ℝ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [green2D, hankel0_zero]
  rw [← dampedGreen2D_neg_I_mul hk hz]
  exact norm_dampedGreen2D_le_rpow hk (by simp) (by simp [abs_of_pos hk]) z

/-- The majorant kernel `κ(z) = 1_{|z| < ρ} |z|^{-1}`, integrable on `ℝ²`. -/
def invNormBall (ρ : ℝ) : R2 → ℝ := (Metric.ball (0 : R2) ρ).indicator fun z => ‖z‖ ^ (-1 : ℝ)

theorem integrable_invNormBall (ρ : ℝ) : Integrable (invNormBall ρ) := by
  unfold invNormBall
  rw [integrable_indicator_iff measurableSet_ball]
  refine integrableOn_ball_of_norm_le_rpow (by simp) (α := 1) (C := 1) (by simp)
    (Eventually.of_forall fun z => ?_) (measurable_norm.pow_const _).aestronglyMeasurable
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]

theorem invNormBall_nonneg (ρ : ℝ) (z : R2) : 0 ≤ invNormBall ρ z := by
  unfold invNormBall
  exact Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg _) _) z

/-- **AM–GM majorant:** if `|g(z)| ≤ c₀|z|^{-1/2}`, `s` vanishes outside `closedBall 0 R` and
`|x| ≤ R`, then `|g(x - y) s(y)| ≤ (c₀/2)(κ(x - y) + |s(y)|²)` with `κ = invNormBall (2R + 1)`. -/
theorem norm_kernel_mul_source_le {g : R2 → ℂ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hg : ∀ z, ‖g z‖ ≤ c₀ * ‖z‖ ^ (-(1 / 2 : ℝ))) {s : R2 → ℂ} {R : ℝ}
    (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {x : R2} (hx : ‖x‖ ≤ R) (y : R2) :
    ‖g (x - y) * s y‖ ≤ c₀ / 2 * (invNormBall (2 * R + 1) (x - y) + ‖s y‖ ^ 2) := by
  by_cases hy : ‖y‖ ≤ R
  · have hxy : x - y ∈ Metric.ball (0 : R2) (2 * R + 1) := by
      rw [mem_ball_zero_iff]
      have := norm_sub_le x y
      linarith
    unfold invNormBall
    rw [Set.indicator_of_mem hxy, norm_mul]
    set a : ℝ := ‖x - y‖ ^ (-(1 / 2 : ℝ))
    have ha : 0 ≤ a := Real.rpow_nonneg (norm_nonneg _) _
    have hsq : a ^ 2 = ‖x - y‖ ^ (-1 : ℝ) := by
      simp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    calc ‖g (x - y)‖ * ‖s y‖ ≤ (c₀ * a) * ‖s y‖ :=
          mul_le_mul_of_nonneg_right (hg _) (norm_nonneg _)
      _ ≤ c₀ / 2 * (a ^ 2 + ‖s y‖ ^ 2) := by
          have := two_mul_le_add_sq a ‖s y‖
          nlinarith [mul_nonneg hc₀ (sq_nonneg (a - ‖s y‖))]
      _ = _ := by rw [hsq]
  · rw [hsupp y (not_le.mp hy), mul_zero, norm_zero]
    exact mul_nonneg (by linarith) (add_nonneg (invNormBall_nonneg _ _) (sq_nonneg _))

/-- The integrated majorant is independent of `x`. -/
theorem integral_majorant_eq {s : R2 → ℂ} (hs2 : MemLp s 2) (ρ c : ℝ) (x : R2) :
    Integrable (fun y => c * (invNormBall ρ (x - y) + ‖s y‖ ^ 2)) ∧
      ∫ y, c * (invNormBall ρ (x - y) + ‖s y‖ ^ 2) =
        c * ((∫ z, invNormBall ρ z) + ∫ y, ‖s y‖ ^ 2) := by
  have h1 : Integrable (fun y => invNormBall ρ (x - y)) :=
    (integrable_invNormBall ρ).comp_sub_left x
  have h2 : Integrable (fun y => ‖s y‖ ^ 2) := hs2.integrable_norm_pow two_ne_zero
  refine ⟨(h1.add h2).const_mul c, ?_⟩
  rw [integral_const_mul, integral_add h1 h2, integral_sub_left_eq_self (invNormBall ρ) volume x]

/-- **Physical-side limiting absorption for the pairing:** for `s ∈ L¹ ∩ L²(ℝ²)` vanishing
outside `closedBall 0 R`,
`∫ conj((G_{γ-ik} ⋆ s)(x)) s(x) dx → ∫ conj(u(x)) s(x) dx` as `γ → 0⁺`, `u = Φ_k ⋆ s`. -/
theorem tendsto_damped_pairing2D {k : ℝ} (hk : 0 < k) {s : R2 → ℂ} (hs1 : Integrable s)
    (hs2 : MemLp s 2) {R : ℝ} (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) :
    Tendsto (fun γ : ℝ => ∫ x, starRingEnd ℂ
        (∫ y, dampedGreen2D ((γ : ℂ) - I * k) (x - y) * s y) * s x) (𝓝[>] 0)
      (𝓝 (∫ x, starRingEnd ℂ (volumePotential2D k s x) * s x)) := by
  set c₀ := greenBoundConst k
  have hc₀ := greenBoundConst_nonneg hk
  set ρ : ℝ := 2 * R + 1
  set C : ℝ := c₀ / 2 * ((∫ z, invNormBall ρ z) + ∫ y, ‖s y‖ ^ 2)
  have hGb : ∀ γ : ℝ, 0 ≤ γ → ∀ z,
      ‖dampedGreen2D ((γ : ℂ) - I * k) z‖ ≤ c₀ * ‖z‖ ^ (-(1 / 2 : ℝ)) := fun γ hγ z =>
    norm_dampedGreen2D_le_rpow hk (by simpa using hγ) (norm_sub_I_mul_ge hk γ) z
  -- inner integrals: pointwise bound and convergence for `|x| ≤ R`
  have hinner_bd : ∀ (g : R2 → ℂ), (∀ z, ‖g z‖ ≤ c₀ * ‖z‖ ^ (-(1 / 2 : ℝ))) →
      ∀ x : R2, ‖x‖ ≤ R → ‖∫ y, g (x - y) * s y‖ ≤ C := fun g hg x hx => by
    obtain ⟨hint, heq⟩ := integral_majorant_eq hs2 ρ (c₀ / 2) x
    calc ‖∫ y, g (x - y) * s y‖ ≤ ∫ y, ‖g (x - y) * s y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, c₀ / 2 * (invNormBall ρ (x - y) + ‖s y‖ ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint
            (Eventually.of_forall (norm_kernel_mul_source_le hc₀ hg hsupp hx))
      _ = C := heq
  have hinner_lim : ∀ x : R2, ‖x‖ ≤ R →
      Tendsto (fun γ : ℝ => ∫ y, dampedGreen2D ((γ : ℂ) - I * k) (x - y) * s y) (𝓝[>] 0)
        (𝓝 (volumePotential2D k s x)) := fun x hx => by
    unfold volumePotential2D
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => c₀ / 2 * (invNormBall ρ (x - y) + ‖s y‖ ^ 2)) ?_ ?_
      (integral_majorant_eq hs2 ρ (c₀ / 2) x).1 ?_
    · exact Eventually.of_forall fun γ => (((measurable_dampedGreen2D _).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable).mul hs1.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
      exact Eventually.of_forall (norm_kernel_mul_source_le hc₀ (hGb γ hγ.le) hsupp hx)
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton x)] with y hy
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr fun h => hy (by simp [h])
      exact (tendsto_dampedGreen2D hk hxy).mul tendsto_const_nhds
  -- outer dominated convergence
  have hmeas : ∀ γ : ℝ, 0 < γ → AEStronglyMeasurable (fun x => starRingEnd ℂ
      (∫ y, dampedGreen2D ((γ : ℂ) - I * k) (x - y) * s y) * s x) := fun γ hγ => by
    have hα : 0 < ((γ : ℂ) - I * k).re := by simpa using hγ
    have hconv : (fun x => ∫ y, dampedGreen2D ((γ : ℂ) - I * k) (x - y) * s y) =
        convolution s (dampedGreen2D ((γ : ℂ) - I * k)) (ContinuousLinearMap.mul ℂ ℂ) volume := by
      ext x; rw [convolution_def]
      exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
    have hf1 : AEStronglyMeasurable
        (fun x => ∫ y, dampedGreen2D ((γ : ℂ) - I * k) (x - y) * s y) := by
      rw [hconv]
      exact (hs1.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ)
        (integrable_dampedGreen2D hα)).aestronglyMeasurable
    exact (Complex.continuous_conj.comp_aestronglyMeasurable hf1).mul hs1.aestronglyMeasurable
  refine tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖s x‖) ?_ ?_
    (hs1.norm.const_mul C) ?_
  · filter_upwards [self_mem_nhdsWithin] with γ hγ using hmeas γ hγ
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul, Complex.norm_conj]
    by_cases hx : ‖x‖ ≤ R
    · exact mul_le_mul_of_nonneg_right (hinner_bd _ (hGb γ hγ.le) x hx) (norm_nonneg _)
    · rw [hsupp x (not_le.mp hx), norm_zero, mul_zero, mul_zero]
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : ‖x‖ ≤ R
    · exact ((Complex.continuous_conj.tendsto _).comp (hinner_lim x hx)).mul tendsto_const_nhds
    · simp only [hsupp x (not_le.mp hx), mul_zero]
      exact tendsto_const_nhds

end PhysicalLimit

/-! ## Section 6: the homogeneous energy identity for the 2D Lippmann–Schwinger equation -/

section Homogeneous

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ Metric.closedBall (0 : R2) R)

/-- The 2D far field is the Fourier transform of the source on the circle `|ξ| = k / 2π`:
`A(θ) = e^{iπ/4}/√(8πk) · 𝓕 s((k/2π) θ)`. -/
theorem lsFarField2D_eq_fourier (k : ℝ) (η u : Lp ℂ 2 (volX X)) (θ : R2) :
    lsFarField2D k η u θ =
      farFieldCoeff2D k * 𝓕 (lsSource2D (X := X) k η u) ((k / (2 * Real.pi)) • θ) := by
  unfold lsFarField2D farField2D
  rw [fourier_smul_eq_farField_integral2D]

include hk in
theorem norm_sq_lsFarField2D (η u : Lp ℂ 2 (volX X)) (θ : R2) :
    ‖lsFarField2D k η u θ‖ ^ 2 =
      (8 * Real.pi * k)⁻¹ * ‖𝓕 (lsSource2D (X := X) k η u) ((k / (2 * Real.pi)) • θ)‖ ^ 2 := by
  rw [lsFarField2D_eq_fourier, norm_mul, mul_pow, norm_farFieldCoeff2D, div_pow,
    Real.sq_sqrt (by positivity)]
  ring

include hX in
theorem continuous_lsFarField2D (k : ℝ) (η u : Lp ℂ 2 (volX X)) :
    Continuous (lsFarField2D (X := X) k η u) := by
  have h : lsFarField2D (X := X) k η u =
      fun θ => farFieldCoeff2D k * 𝓕 (lsSource2D (X := X) k η u) ((k / (2 * Real.pi)) • θ) :=
    funext (lsFarField2D_eq_fourier k η u)
  rw [h]
  exact continuous_const.mul ((continuous_fourier_R2 (integrable_lsSource2D hX k η u)).comp
    (continuous_const_smul _))

/-- For a bounded contrast, `y ↦ conj(u(y)) η(y) u(y)` is integrable on `X`. -/
theorem integrable_conj_mul_eta_mul (η u : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) :
    Integrable (fun y => starRingEnd ℂ (u y) * ((η : R2 → ℂ) y * u y)) (volX X) := by
  have hu2 : Integrable (fun y => ‖(u : R2 → ℂ) y‖ ^ 2) (volX X) :=
    (Lp.memLp u).integrable_norm_pow two_ne_zero
  refine (hu2.const_mul B).mono' ?_ ?_
  · exact (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).mul
      ((Lp.aestronglyMeasurable η).mul (Lp.aestronglyMeasurable u))
  · filter_upwards [hB] with y hy
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc ‖(u : R2 → ℂ) y‖ * (‖(η : R2 → ℂ) y‖ * ‖(u : R2 → ℂ) y‖)
        ≤ ‖(u : R2 → ℂ) y‖ * (B * ‖(u : R2 → ℂ) y‖) := by gcongr
      _ = B * ‖(u : R2 → ℂ) y‖ ^ 2 := by ring

theorem im_conj_mul_eta_mul_self (a e : ℂ) :
    (starRingEnd ℂ a * (e * a)).im = e.im * ‖a‖ ^ 2 := by
  have h1 : starRingEnd ℂ a * (e * a) = e * (((‖a‖ ^ 2 : ℝ)) : ℂ) := by
    rw [mul_comm e, ← mul_assoc, Complex.conj_mul']; push_cast; ring
  rw [h1, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]

theorem im_integral_conj_mul_eta_mul_self (η u : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) :
    (∫ y in X, starRingEnd ℂ (u y) * ((η : R2 → ℂ) y * u y)).im =
      ∫ y in X, ((η : R2 → ℂ) y).im * ‖(u : R2 → ℂ) y‖ ^ 2 := by
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM
    (integrable_conj_mul_eta_mul η u hB)]
  exact integral_congr_ae (Eventually.of_forall fun y => im_conj_mul_eta_mul_self _ _)

include hk hX hXsub in
/-- On a homogeneous solution `V_k η u = u`, the undamped pairing of the scattered field with the
source is `k² ∫_X conj(u) η u`. -/
theorem pairing_eq_of_homogeneous (η : Lp ℂ 2 (volX X)) {u : Lp ℂ 2 (volX X)}
    (hu : lsOp2D hk hX hXsub η u = u) :
    ∫ x, starRingEnd ℂ (volumePotential2D k (lsSource2D (X := X) k η u) x) *
        lsSource2D (X := X) k η u x =
      ((k ^ 2 : ℝ) : ℂ) * ∫ y in X, starRingEnd ℂ (u y) * ((η : R2 → ℂ) y * u y) := by
  have hind : (fun x => starRingEnd ℂ (volumePotential2D k (lsSource2D (X := X) k η u) x) *
      lsSource2D (X := X) k η u x) = X.indicator (fun x =>
        starRingEnd ℂ (scatteredField2D k η u x) * (((k ^ 2 : ℝ) : ℂ) * (η : R2 → ℂ) x * u x)) := by
    ext x
    unfold lsSource2D
    by_cases hx : x ∈ X <;> simp [hx, scatteredField2D, lsSource2D]
  rw [hind, integral_indicator hX, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [lsOp2D_ae_eq_scatteredField2D hk hX hXsub η u] with x hx
  rw [hu] at hx
  rw [← hx]; ring

include hk hX hXsub in
/-- **HOMOGENEOUS ENERGY IDENTITY IN 2D (optical theorem with zero incident field):** for every
`k > 0`, every bounded contrast `η ∈ L²(X)` (`|η| ≤ B` a.e. on `X`) and every solution of the
homogeneous Lippmann–Schwinger equation `V_k η u = u` in `L²(X)`,
`k² ∫_X (Im η) |u|² + k ∫_{S¹} |A(θ)|² dσ(θ) = 0`, `A = lsFarField2D k η u` the far field. -/
theorem homogeneous_energy_identity2D (η : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) {u : Lp ℂ 2 (volX X)}
    (hu : lsOp2D hk hX hXsub η u = u) :
    k ^ 2 * (∫ y in X, ((η : R2 → ℂ) y).im * ‖(u : R2 → ℂ) y‖ ^ 2) +
      k * (∫ ω : Metric.sphere (0 : R2) 1, ‖lsFarField2D k η u (ω : R2)‖ ^ 2
        ∂((volume : Measure R2).toSphere)) = 0 := by
  set s := lsSource2D (X := X) k η u with hs_def
  have hs1 : Integrable s := integrable_lsSource2D hX k η u
  have hs2 : MemLp s 2 := memLp_lsSource2D_of_bounded hX k η u hB
  have hsupp : ∀ y : R2, R < ‖y‖ → s y = 0 := fun y hy => lsSource2D_eq_zero hXsub k η u hy
  set S : ℝ := ∫ ω : Metric.sphere (0 : R2) 1, ‖𝓕 s ((k / (2 * Real.pi)) • (ω : R2))‖ ^ 2
    ∂((volume : Measure R2).toSphere) with hS
  have hLHS := (Complex.continuous_im.tendsto _).comp (tendsto_damped_pairing2D hk hs1 hs2 hsupp)
  rw [pairing_eq_of_homogeneous hk hX hXsub η hu, Complex.im_ofReal_mul,
    im_integral_conj_mul_eta_mul_self η u hB] at hLHS
  have hRHS := (tendsto_lorentzian2D_fourier_sq hk hs1).neg
  have hEq : (fun γ : ℝ => -∫ ξ, lorentzian2D k γ ‖ξ‖ * ‖𝓕 s ξ‖ ^ 2) =ᶠ[𝓝[>] 0]
      (Complex.im ∘ fun γ : ℝ => ∫ x, starRingEnd ℂ
        (∫ y, dampedGreen2D ((γ : ℂ) - I * k) (x - y) * s y) * s x) := by
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    exact (damped_pairing2D hs1 hs2 hk hγ).2.symm
  have habs : k ^ 2 * ∫ y in X, ((η : R2 → ℂ) y).im * ‖(u : R2 → ℂ) y‖ ^ 2 =
      -((8 * Real.pi)⁻¹ * S) := tendsto_nhds_unique hLHS (hRHS.congr' hEq)
  have hpt : ∀ ω : Metric.sphere (0 : R2) 1, ‖lsFarField2D k η u (ω : R2)‖ ^ 2 =
      (8 * Real.pi * k)⁻¹ * ‖𝓕 s ((k / (2 * Real.pi)) • (ω : R2))‖ ^ 2 := fun ω =>
    norm_sq_lsFarField2D hk η u _
  simp_rw [hpt]
  rw [integral_const_mul, habs, ← hS]
  field_simp
  ring

end Homogeneous

/-! ## Section 7: passive media — zero far field, absorbing media, non-resonance reductions -/

section Passive

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ Metric.closedBall (0 : R2) R)

include hk hX hXsub in
/-- **ZERO FAR FIELD FOR HOMOGENEOUS SOLUTIONS IN PASSIVE 2D MEDIA:** for every `k > 0`, every
bounded passive contrast `η ∈ L²(X)` (`|η| ≤ B` and `0 ≤ Im η` a.e. on `X`) and every `u ∈ L²(X)`
with `V_k η u = u`: `∫_X (Im η)|u|² = 0`, `∫_{S¹} |A|² = 0`, and `A(θ) = 0` for every unit `θ`. -/
theorem lsFarField2D_eq_zero_of_homogeneous (η : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B)
    (hpassive : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) {u : Lp ℂ 2 (volX X)}
    (hu : lsOp2D hk hX hXsub η u = u) :
    (∫ y in X, ((η : R2 → ℂ) y).im * ‖(u : R2 → ℂ) y‖ ^ 2) = 0 ∧
      (∫ ω : Metric.sphere (0 : R2) 1, ‖lsFarField2D k η u (ω : R2)‖ ^ 2
        ∂((volume : Measure R2).toSphere)) = 0 ∧
      ∀ θ : R2, ‖θ‖ = 1 → lsFarField2D k η u θ = 0 := by
  have hid := homogeneous_energy_identity2D hk hX hXsub η hB hu
  have habs_nn : 0 ≤ ∫ y in X, ((η : R2 → ℂ) y).im * ‖(u : R2 → ℂ) y‖ ^ 2 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hpassive] with y hy
    exact mul_nonneg hy (sq_nonneg _)
  have hrad_nn : 0 ≤ ∫ ω : Metric.sphere (0 : R2) 1, ‖lsFarField2D k η u (ω : R2)‖ ^ 2
      ∂((volume : Measure R2).toSphere) := integral_nonneg fun _ => sq_nonneg _
  have ht1 := mul_nonneg (sq_nonneg k) habs_nn
  have ht2 := mul_nonneg hk.le hrad_nn
  have habs_zero : (∫ y in X, ((η : R2 → ℂ) y).im * ‖(u : R2 → ℂ) y‖ ^ 2) = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left (pow_ne_zero 2 hk.ne')
  have hrad_zero : (∫ ω : Metric.sphere (0 : R2) 1, ‖lsFarField2D k η u (ω : R2)‖ ^ 2
      ∂((volume : Measure R2).toSphere)) = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left hk.ne'
  refine ⟨habs_zero, hrad_zero, fun θ hθ => ?_⟩
  have hcont_sq : Continuous (fun ω : Metric.sphere (0 : R2) 1 =>
      ‖lsFarField2D k η u (ω : R2)‖ ^ 2) :=
    ((continuous_lsFarField2D hX k η u).comp continuous_subtype_val).norm.pow 2
  obtain ⟨C, hC⟩ := (isCompact_univ.image hcont_sq).isBounded.exists_norm_le
  have hint_sq : Integrable (fun ω : Metric.sphere (0 : R2) 1 =>
      ‖lsFarField2D k η u (ω : R2)‖ ^ 2) ((volume : Measure R2).toSphere) :=
    (integrable_const C).mono' hcont_sq.aestronglyMeasurable
      (Eventually.of_forall fun ω => hC _ ⟨ω, trivial, rfl⟩)
  have hae_zero : (fun ω : Metric.sphere (0 : R2) 1 => ‖lsFarField2D k η u (ω : R2)‖ ^ 2)
      =ᵐ[(volume : Measure R2).toSphere] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp hrad_zero
  have hall_zero : (fun ω : Metric.sphere (0 : R2) 1 => ‖lsFarField2D k η u (ω : R2)‖ ^ 2) =
      (0 : Metric.sphere (0 : R2) 1 → ℝ) :=
    (hcont_sq.ae_eq_iff_eq ((volume : Measure R2).toSphere) continuous_const).mp hae_zero
  have hpt := congrFun hall_zero ⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩
  change ‖lsFarField2D k η u θ‖ ^ 2 = 0 at hpt
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hpt)

include hk hX hXsub in
/-- **Homogeneous solutions are invisible outside the scatterer (passive 2D media):** with the
2D Rellich lemma (R5d-2), the scattered field `u^s = Φ_k ⋆ (k² η u)` of every solution of
`V_k η u = u` vanishes at every `x` with `|x| > R`. -/
theorem scatteredField2D_eq_zero_of_homogeneous (hR : 0 ≤ R) (η : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B)
    (hpassive : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im) {u : Lp ℂ 2 (volX X)}
    (hu : lsOp2D hk hX hXsub η u = u) {x : R2} (hx : R < ‖x‖) :
    scatteredField2D k η u x = 0 :=
  scatteredField2D_eq_zero_of_lsFarField2D_eq_zero hk hX hXsub hR η u hB
    (lsFarField2D_eq_zero_of_homogeneous hk hX hXsub η hB hpassive hu).2.2 hx

include hk hX hXsub in
/-- **Strictly absorbing 2D media have no homogeneous solutions:** for `k > 0`, bounded `η` with
`0 < Im η` a.e. on `X`, `V_k η u = u` forces `u = 0`. -/
theorem eq_zero_of_homogeneous_of_absorbing (η : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B)
    (habsorb : ∀ᵐ y ∂volX X, 0 < ((η : R2 → ℂ) y).im) {u : Lp ℂ 2 (volX X)}
    (hu : lsOp2D hk hX hXsub η u = u) : u = 0 := by
  have hpassive : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im := by
    filter_upwards [habsorb] with y hy using hy.le
  have h0 := (lsFarField2D_eq_zero_of_homogeneous hk hX hXsub η hB hpassive hu).1
  have hint : Integrable (fun y => ((η : R2 → ℂ) y).im * ‖(u : R2 → ℂ) y‖ ^ 2) (volX X) := by
    refine (Complex.imCLM.integrable_comp (integrable_conj_mul_eta_mul η u hB)).congr
      (Eventually.of_forall fun y => ?_)
    exact im_conj_mul_eta_mul_self _ _
  have hae : (fun y => ((η : R2 → ℂ) y).im * ‖(u : R2 → ℂ) y‖ ^ 2) =ᵐ[volX X] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [hpassive] with y hy using mul_nonneg hy (sq_nonneg _)) hint).mp h0
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hae, habsorb] with y hy hpos
  have h2 : ‖(u : R2 → ℂ) y‖ ^ 2 = 0 := (mul_eq_zero.mp hy).resolve_left hpos.ne'
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)

include hk hX hXsub in
/-- **2D FORWARD FIELD EXISTENCE FOR STRICTLY ABSORBING CONTRASTS (no smallness):** for every
`k > 0` and every bounded `η ∈ L²(X)` with `0 < Im η` a.e. on `X`, `1 - V_k η` is invertible on
`L²(X)`, so the 2D Lippmann–Schwinger equation is uniquely solvable for every incident field. -/
theorem isUnit_one_sub_lsOp2D_of_absorbing (η : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B)
    (habsorb : ∀ᵐ y ∂volX X, 0 < ((η : R2 → ℂ) y).im) :
    IsUnit (1 - lsOp2D hk hX hXsub η) :=
  (isUnit_one_sub_lsOp2D_iff hk hX hXsub η).mpr fun _ hu =>
    eq_zero_of_homogeneous_of_absorbing hk hX hXsub η hB habsorb hu

include hk hX hXsub in
/-- **Reduction of passive 2D non-resonance to far-field uniqueness:** for bounded passive `η`,
if every homogeneous solution with vanishing far field on `S¹` is zero, `1 - V_k η` is
invertible. -/
theorem isUnit_one_sub_lsOp2D_of_passive_of_farField_uniqueness (η : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B)
    (hpassive : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im)
    (huniq : ∀ u : Lp ℂ 2 (volX X), lsOp2D hk hX hXsub η u = u →
      (∀ θ : R2, ‖θ‖ = 1 → lsFarField2D k η u θ = 0) → u = 0) :
    IsUnit (1 - lsOp2D hk hX hXsub η) :=
  (isUnit_one_sub_lsOp2D_iff hk hX hXsub η).mpr fun u hu =>
    huniq u hu (lsFarField2D_eq_zero_of_homogeneous hk hX hXsub η hB hpassive hu).2.2

include hk hX hXsub in
/-- **Reduction of passive 2D non-resonance to unique continuation (the R5e-3 interface):** for
bounded passive `η`, if every homogeneous solution whose scattered field vanishes outside
`closedBall 0 R` is zero, `1 - V_k η` is invertible. -/
theorem isUnit_one_sub_lsOp2D_of_passive_of_exterior_uniqueness (hR : 0 ≤ R)
    (η : Lp ℂ 2 (volX X)) {B : ℝ} (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B)
    (hpassive : ∀ᵐ y ∂volX X, 0 ≤ ((η : R2 → ℂ) y).im)
    (huniq : ∀ u : Lp ℂ 2 (volX X), lsOp2D hk hX hXsub η u = u →
      (∀ x : R2, R < ‖x‖ → scatteredField2D k η u x = 0) → u = 0) :
    IsUnit (1 - lsOp2D hk hX hXsub η) :=
  (isUnit_one_sub_lsOp2D_iff hk hX hXsub η).mpr fun u hu =>
    huniq u hu fun _ hx =>
      scatteredField2D_eq_zero_of_homogeneous hk hX hXsub hR η hB hpassive hu hx

end Passive

end MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing2D
