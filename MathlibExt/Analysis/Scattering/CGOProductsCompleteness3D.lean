/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-!
# Sylvester–Uhlmann Completeness of Products of CGO Solutions (3D)

`FaddeevCGOInversion3D` builds Hähner's periodic Faddeev CGO solution only for the one complex
direction `ζ₂ = -ξ/2 + √(s² + k²) e₁ + i √(s² + ‖ξ‖²/4) e₂` of the frame `cgoFrame ξ`. The
Sylvester–Uhlmann argument multiplies a CGO solution of the first contrast with direction `ζ₂`
by a CGO solution of the **second** contrast with direction `-ζ₁`, where
`ζ₁ = ξ/2 + √(s² + k²) e₁ + i √(s² + ‖ξ‖²/4) e₂`, so that the exponentials cancel to
`e^{i(-ζ₁)·x} e^{iζ₂·x} = e^{-i⟨ξ, x⟩}`. This file builds that second CGO family and proves that
products of the two families are complete. No Rellich lemma is used.

## Main results

1. **Frame-general Faddeev resolvent (`FaddeevAdmissible`, `faddeevEigG`, `faddeevTorusOpG`,
   `norm_faddeevTorusOpG_le`, `helmholtz_planeWave_mul_shiftedModeG`):** for any complex
   wavevector `ζ` and orthonormal frame `b` with `Im ζ = β b₂`, `|β| ≥ c > 0`, the half-integer
   symbol `λ_n(ζ, b)` satisfies `‖λ_n‖ ≥ 2 π c / L` for every `n ∈ ℤ³`, so Hähner's periodic
   resolvent has norm at most `L / (2 π c)`; for `ζ · ζ = k²` the modulated modes satisfy
   `(Δ + k²)(e^{iζ·x} φ_n) = -λ_n e^{iζ·x} φ_n`.
2. **Second CGO family (`cgoVec1Neg`, `admissible_cgoVec1Neg`, `cgoRemainderG`,
   `cgoRemainderG_solves`, `norm_cgoRemainderG_le`, `cgoRemainderG_cgoVec2`):** the direction
   `-ζ₁` is admissible at level `s` in the frame `cgoFrame ξ`; its Neumann remainder solves the
   periodic Faddeev equation with `‖r‖₂ ≤ L k² ‖η‖ / (2 π s - L k² ‖η‖)`. At `ζ₂` the general
   remainder is main's `cgoRemainder` (definitional).
3. **Product asymptotics (`cgoProductPairing`, `norm_cgoProductPairing_sub_fourier_le`,
   `tendsto_cgoProductPairing_eq_fourier`):** for `f ∈ L^∞(X)`, the pairing
   `L³ ∫_{𝕋³} f · u₂ · u₁` of the `-ζ₁`-CGO wave `u₂` of `η₂` with the `ζ₂`-CGO wave `u₁` of `η₁`
   (both written in the box chart of `cgoFrame ξ`, `L > 2R`) is within
   `L⁴ ‖f‖ (ε₁ + ε₂ + ε₁ ε₂)`, `εⱼ = L k² ‖ηⱼ‖ / (2 π s - L k² ‖ηⱼ‖)`, of `𝓕(1_X f)(ξ / 2π)`,
   hence converges to it as `s → ∞`, for arbitrary bounded `η₁`, `η₂` (no smallness).
4. **Completeness and uniqueness (`eq_zero_of_cgoProducts_orthogonal`,
   `eq_of_cgoProducts_orthogonal`):** if `f` is orthogonal to these CGO products for every `ξ`
   and all large `s`, then `f = 0`; with `f = η₁ - η₂`, orthogonality of the CGO products gives
   `η₁ = η₂`.

## Honest scope

The CGO waves are the box-chart objects of `FaddeevCGOInversion3D`: the remainder is an
`L²(𝕋³)` solution of the periodic Faddeev fixed-point equation, and the pairing is written on the
torus chart (`L³ ∫_{𝕋³} = ∫_{box}` by `integral_torusToBox`). Showing that these waves are limits
of total fields of plane-wave or Herglotz incident fields (Runge density, which needs Rellich) is
not done here; that is what turns this completeness into Ramm's Property C.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-! ### Section 1: the second complex direction `-ζ₁` -/

section SecondDirection

/-- Negation `-ζ` of a complex wavevector. -/
def negVec (ζ : ComplexVec3) : ComplexVec3 := ⟨-ζ.re, -ζ.im⟩

theorem evalR_negVec (ζ : ComplexVec3) (x : R3) : evalR (negVec ζ) x = -evalR ζ x := by
  unfold evalR negVec
  simp only [inner_neg_left, Complex.ofReal_neg]
  ring

theorem cdot_negVec_self (ζ : ComplexVec3) : cdot (negVec ζ) (negVec ζ) = cdot ζ ζ := by
  simp only [cdot, negVec, inner_neg_neg]

/-- Second Sylvester–Uhlmann CGO direction `-ζ₁ = -ξ/2 - √(s² + k²) e₁ - i √(s² + ‖ξ‖²/4) e₂`. -/
def cgoVec1Neg (ξ : R3) (k s : ℝ) : ComplexVec3 := negVec (cgoVec1 ξ k s)

theorem cdot_cgoVec1Neg_self (ξ : R3) (k s : ℝ) :
    cdot (cgoVec1Neg ξ k s) (cgoVec1Neg ξ k s) = (k : ℂ) ^ 2 := by
  rw [cgoVec1Neg, cdot_negVec_self, cdot_cgoVec1_self]

/-- **Classical 3D Helmholtz PDE for the second CGO plane wave:**
`(Δ + k²) (e^{-i ζ₁ · x}) = 0` everywhere on `ℝ³`. -/
theorem helmholtz_cgoPlaneWave_cgoVec1Neg (ξ : R3) (k s : ℝ) (x : R3) :
    Δ (cgoPlaneWave (cgoVec1Neg ξ k s)) x + (k : ℂ) ^ 2 * cgoPlaneWave (cgoVec1Neg ξ k s) x =
      0 := by
  simpa [cdot_cgoVec1Neg_self] using laplacian_cgoPlaneWave (cgoVec1Neg ξ k s) x

/-- **Sylvester–Uhlmann exponential cancellation:**
`e^{i(-ζ₁)·x} e^{iζ₂·x} = e^{-i⟨ξ, x⟩}` identically on `ℝ³`. -/
theorem cgoPlaneWave_cgoVec1Neg_mul_cgoVec2 (ξ : R3) (k s : ℝ) (x : R3) :
    cgoPlaneWave (cgoVec1Neg ξ k s) x * cgoPlaneWave (cgoVec2 ξ k s) x =
      Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) := by
  unfold cgoPlaneWave cgoVec1Neg
  rw [evalR_negVec, ← Complex.exp_add]
  congr 1
  have hsub := evalR_cgoVec1_sub_cgoVec2 ξ k s x
  linear_combination (-Complex.I) * hsub

end SecondDirection

/-! ### Section 2: frame-general Faddeev symbol and periodic resolvent -/

section GeneralResolvent

/-- Frame-general Hähner–Faddeev symbol
`λ_n(ζ, b) = ∑_j (ν_L(n)_j² + 2 (ζ · b_j) ν_L(n)_j)`. -/
def faddeevEigG (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (n : Fin 3 → ℤ) : ℂ :=
  ∑ j : Fin 3,
    (((shiftedFreq L n j : ℝ) : ℂ) ^ 2 + 2 * evalR ζ (b j) * ((shiftedFreq L n j : ℝ) : ℂ))

theorem faddeevEigG_cgoVec2 (ξ : R3) (k s L : ℝ) (n : Fin 3 → ℤ) :
    faddeevEigG (cgoVec2 ξ k s) (cgoFrame ξ) L n = faddeevEig ξ k s L n := rfl

private def shiftedModeCLMG (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ) :
    R3 →L[ℝ] ℂ :=
  ∑ j : Fin 3, (Complex.I * (shiftedFreq L n j : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ (b j)))

private theorem shiftedModeCLMG_apply (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (n : Fin 3 → ℤ) (x : R3) :
    shiftedModeCLMG b L n x =
      Complex.I * ∑ j : Fin 3, ((shiftedFreq L n j * ⟪b j, x⟫ : ℝ) : ℂ) := by
  simp only [shiftedModeCLMG, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

private theorem shiftedModeCLMG_basis (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (n : Fin 3 → ℤ) (j : Fin 3) :
    shiftedModeCLMG b L n (b j) = Complex.I * (shiftedFreq L n j : ℂ) := by
  rw [shiftedModeCLMG_apply]
  have hinner : ∀ m : Fin 3, ⟪b m, b j⟫ = if m = j then 1 else 0 := fun m =>
    (orthonormal_iff_ite.mp b.orthonormal) m j
  simp_rw [hinner, mul_ite, mul_one, mul_zero, apply_ite Complex.ofReal, Complex.ofReal_zero,
    Finset.sum_ite_eq', Finset.mem_univ]
  simp only [ite_true]

/-- **Frame-general Helmholtz eigenfunction identity:** for `ζ · ζ = k²` and any orthonormal
frame `b`, `(Δ + k²) (e^{iζ·x} φ_n(x)) = -λ_n(ζ, b) e^{iζ·x} φ_n(x)` everywhere on `ℝ³`. -/
theorem helmholtz_planeWave_mul_shiftedModeG (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    {k : ℝ} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (L : ℝ) (n : Fin 3 → ℤ) (x : R3) :
    Δ (fun y : R3 => cgoPlaneWave ζ y * shiftedMode b L n y) x +
        (k : ℂ) ^ 2 * (cgoPlaneWave ζ x * shiftedMode b L n x) =
      -(faddeevEigG ζ b L n) * (cgoPlaneWave ζ x * shiftedMode b L n x) := by
  let Ltot : R3 →L[ℝ] ℂ := Complex.I • evalRCLM ζ + shiftedModeCLMG b L n
  have hfun : (fun y : R3 => cgoPlaneWave ζ y * shiftedMode b L n y) =
      fun y : R3 => Complex.exp (Ltot y) := by
    ext y
    simp only [cgoPlaneWave, shiftedMode, ← Complex.exp_add, Ltot,
      add_apply, smul_apply, evalRCLM_apply, smul_eq_mul,
      shiftedModeCLMG_apply]
  have hpt : cgoPlaneWave ζ x * shiftedMode b L n x = Complex.exp (Ltot x) := congrFun hfun x
  rw [hfun, hpt, laplacian_cexp_clm Ltot b x]
  have hsum : ∑ j : Fin 3, (Ltot (b j)) ^ 2 + (k : ℂ) ^ 2 = -(faddeevEigG ζ b L n) := by
    have hsq : ∀ j : Fin 3, (Ltot (b j)) ^ 2 =
        -(evalR ζ (b j)) ^ 2 -
          (((shiftedFreq L n j : ℝ) : ℂ) ^ 2 +
            2 * evalR ζ (b j) * (shiftedFreq L n j : ℂ)) := by
      intro j
      simp only [Ltot, add_apply, smul_apply,
        evalRCLM_apply, smul_eq_mul, shiftedModeCLMG_basis]
      ring_nf
      simp only [Complex.I_sq]
      ring
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      sum_sq_evalR_orthonormalBasis ζ b, hζ]
    unfold faddeevEigG
    ring
  calc (∑ j : Fin 3, (Ltot (b j)) ^ 2) * Complex.exp (Ltot x) + (k : ℂ) ^ 2 * Complex.exp (Ltot x)
      = (∑ j : Fin 3, (Ltot (b j)) ^ 2 + (k : ℂ) ^ 2) * Complex.exp (Ltot x) := by ring
    _ = -(faddeevEigG ζ b L n) * Complex.exp (Ltot x) := by rw [hsum]

/-- `ζ` is **Faddeev-admissible** for the frame `b` at level `c`: `c > 0` and
`Im ζ = β b₂` with `c ≤ |β|`. -/
structure FaddeevAdmissible (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (c : ℝ) :
    Prop where
  pos : 0 < c
  im_eq : ∃ β : ℝ, ζ.im = β • b 2 ∧ c ≤ |β|

theorem admissible_cgoVec2 (ξ : R3) (k : ℝ) {s : ℝ} (hs : 0 < s) :
    FaddeevAdmissible (cgoVec2 ξ k s) (cgoFrame ξ) s :=
  ⟨hs, cgoBeta ξ s, rfl, by rw [abs_of_pos (cgoBeta_pos ξ hs)]; exact cgoBeta_ge_self ξ hs.le⟩

theorem admissible_cgoVec1Neg (ξ : R3) (k : ℝ) {s : ℝ} (hs : 0 < s) :
    FaddeevAdmissible (cgoVec1Neg ξ k s) (cgoFrame ξ) s :=
  ⟨hs, -cgoBeta ξ s, by simp [cgoVec1Neg, negVec, cgoVec1, neg_smul], by
    rw [abs_neg, abs_of_pos (cgoBeta_pos ξ hs)]; exact cgoBeta_ge_self ξ hs.le⟩

/-- Exact imaginary part of the frame-general symbol when `Im ζ = β b₂`:
`Im λ_n(ζ, b) = 2 β ν_L(n)₂`. -/
theorem faddeevEigG_im (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) {β : ℝ}
    (hζ : ζ.im = β • b 2) (L : ℝ) (n : Fin 3 → ℤ) :
    (faddeevEigG ζ b L n).im = 2 * β * shiftedFreq L n 2 := by
  have hterm : ∀ j : Fin 3,
      ((((shiftedFreq L n j : ℝ) : ℂ) ^ 2 +
        2 * evalR ζ (b j) * ((shiftedFreq L n j : ℝ) : ℂ))).im =
        2 * ⟪ζ.im, b j⟫ * shiftedFreq L n j := by
    intro j
    simp [evalR, Complex.mul_im, Complex.mul_re, sq]
  unfold faddeevEigG
  rw [Complex.im_sum]
  simp_rw [hterm, hζ, real_inner_smul_left]
  rw [Fin.sum_univ_three, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0),
    b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1), real_inner_self_eq_norm_sq,
    b.orthonormal.1 2]
  ring

/-- **Uniform frame-general Faddeev eigenvalue lower bound:**
`‖λ_n(ζ, b)‖ ≥ 2 π c / L` for EVERY `n ∈ ℤ³` when `ζ` is admissible at level `c`. -/
theorem norm_faddeevEigG_ge {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℤ) :
    2 * Real.pi * c / L ≤ ‖faddeevEigG ζ b L n‖ := by
  obtain ⟨β, hζ, hcβ⟩ := h.im_eq
  have hc := h.pos
  have hcoeff : 0 < 2 * Real.pi / L := by positivity
  calc 2 * Real.pi * c / L
      ≤ 2 * |β| * ((2 * Real.pi / L) * (1 / 2)) := by
        have : 2 * Real.pi * c / L = 2 * c * ((2 * Real.pi / L) * (1 / 2)) := by ring
        rw [this]
        gcongr
    _ ≤ 2 * |β| * ((2 * Real.pi / L) * |(n 2 : ℝ) + 1 / 2|) := by
        gcongr
        exact half_le_abs_int_add_half (n 2)
    _ = |2 * β * shiftedFreq L n 2| := by
        unfold shiftedFreq
        simp only [↓reduceIte]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by positivity : 0 < 2 * Real.pi / L)]
    _ = |(faddeevEigG ζ b L n).im| := by rw [faddeevEigG_im ζ b hζ]
    _ ≤ ‖faddeevEigG ζ b L n‖ := Complex.abs_im_le_norm _

theorem norm_inv_faddeevEigG_le {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℤ) :
    ‖(faddeevEigG ζ b L n)⁻¹‖ ≤ L / (2 * Real.pi * c) := by
  have hc := h.pos
  rw [norm_inv]
  have hpos : 0 < 2 * Real.pi * c / L := by positivity
  calc ‖faddeevEigG ζ b L n‖⁻¹
      ≤ (2 * Real.pi * c / L)⁻¹ := inv_anti₀ hpos (norm_faddeevEigG_ge h hL n)
    _ = L / (2 * Real.pi * c) := by field_simp [hL.ne', hc.ne', Real.pi_pos.ne']

theorem resolventBound_nonneg {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) : 0 ≤ L / (2 * Real.pi * c) := by
  have hc := h.pos
  positivity

/-- **Frame-general Hähner periodic Faddeev resolvent** on `L²(𝕋³)` with symbol
`(λ_n(ζ, b))⁻¹`. -/
def faddeevTorusOpG (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) {c : ℝ}
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) : L2Torus3 →L[ℂ] L2Torus3 :=
  ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
    ).comp
    ((l2Z3DiagCLM (fun n => (faddeevEigG ζ b L n)⁻¹) (resolventBound_nonneg h hL)
        (norm_inv_faddeevEigG_le h hL)).comp
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem faddeevTorusOpG_cgoVec2 (ξ : R3) (k : ℝ) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    faddeevTorusOpG (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL =
      faddeevTorusOp ξ k hs hL := rfl

/-- **Norm bound of the frame-general resolvent:** `‖G_{ζ,b}‖ ≤ L / (2 π c)`. -/
theorem norm_faddeevTorusOpG_le {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) :
    ‖faddeevTorusOpG ζ b h hL‖ ≤ L / (2 * Real.pi * c) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (resolventBound_nonneg h hL) fun f => ?_
  unfold faddeevTorusOpG
  change ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm
      (l2Z3DiagCLM (fun n => (faddeevEigG ζ b L n)⁻¹) (resolventBound_nonneg h hL)
        (norm_inv_faddeevEigG_le h hL)
        ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  calc ‖l2Z3DiagCLM (fun n => (faddeevEigG ζ b L n)⁻¹) (resolventBound_nonneg h hL)
          (norm_inv_faddeevEigG_le h hL)
          ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f)‖
      ≤ L / (2 * Real.pi * c) * ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f‖ :=
        ((l2Z3DiagCLM _ _ _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_l2Z3DiagCLM_le _ _ _) (norm_nonneg _))
    _ = L / (2 * Real.pi * c) * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]

/-- Fourier-coefficient diagonalization of the frame-general resolvent. -/
theorem faddeevTorusOpG_repr {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (f : L2Torus3) (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (faddeevTorusOpG ζ b h hL f) n =
      (faddeevEigG ζ b L n)⁻¹ * (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n := by
  unfold faddeevTorusOpG
  change (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
      ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm
        (l2Z3DiagCLM (fun n => (faddeevEigG ζ b L n)⁻¹) (resolventBound_nonneg h hL)
          (norm_inv_faddeevEigG_le h hL)
          ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f))) n = _
  rw [LinearIsometryEquiv.apply_symm_apply, l2Z3DiagCLM_apply]

end GeneralResolvent

/-! ### Section 3: frame-general Neumann CGO remainder -/

section GeneralRemainder

/-- Frame-general Faddeev CGO iteration operator `G_{ζ,b} ∘ M_{k²η}`. -/
def cgoIterOpG (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) (η : LInfR3 X) {c : ℝ} (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) : L2Torus3 →L[ℂ] L2Torus3 :=
  faddeevTorusOpG ζ b h hL * torusContrastMulCLM k hX η b hL

theorem norm_cgoIterOpG_le (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ)
    {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X) {c : ℝ} (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) :
    ‖cgoIterOpG ζ b k hX η h hL‖ ≤ L * k ^ 2 * ‖η‖ / (2 * Real.pi * c) := by
  have hc := h.pos
  unfold cgoIterOpG
  calc ‖faddeevTorusOpG ζ b h hL * torusContrastMulCLM k hX η b hL‖
      ≤ ‖faddeevTorusOpG ζ b h hL‖ * ‖torusContrastMulCLM k hX η b hL‖ := norm_mul_le _ _
    _ ≤ (L / (2 * Real.pi * c)) * (k ^ 2 * ‖η‖) :=
        mul_le_mul (norm_faddeevTorusOpG_le h hL) (norm_torusContrastMulCLM_le k hX η b hL)
          (norm_nonneg _) (by positivity)
    _ = L * k ^ 2 * ‖η‖ / (2 * Real.pi * c) := by ring

theorem norm_cgoIterOpG_lt_one (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ)
    {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X) {c : ℝ} (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) (hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) :
    ‖cgoIterOpG ζ b k hX η h hL‖ < 1 := by
  have hc := h.pos
  refine (norm_cgoIterOpG_le ζ b k hX η h hL).trans_lt ?_
  rw [div_lt_one (by positivity)]
  have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hc_big
  linarith

/-- **Frame-general closed-form Faddeev CGO remainder**
`r_{ζ,b} = ∑' n, (G_{ζ,b} M_{k²η})^n (G_{ζ,b} source)` for every `η ∈ L^∞(X)`. -/
def cgoRemainderG (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) (η : LInfR3 X) {c : ℝ} (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) : L2Torus3 :=
  neumannInverse (cgoIterOpG ζ b k hX η h hL) (faddeevTorusOpG ζ b h hL (torusSource k hX η b hL))

/-- At `ζ₂` in `cgoFrame ξ`, the frame-general remainder is main's `cgoRemainder`. -/
theorem cgoRemainderG_cgoVec2 (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : LInfR3 X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η (admissible_cgoVec2 ξ k hs) hL =
      cgoRemainder ξ k hX η hs hL := rfl

/-- **Fixed-point equation of the frame-general remainder:**
`r - G_{ζ,b}(M_{k²η} r) = G_{ζ,b}(source)` whenever `c > L k² ‖η‖ / (2 π)`. -/
theorem cgoRemainderG_solves (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ)
    {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X) {c : ℝ} (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) (hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) :
    cgoRemainderG ζ b k hX η h hL -
        faddeevTorusOpG ζ b h hL
          (torusContrastMulCLM k hX η b hL (cgoRemainderG ζ b k hX η h hL)) =
      faddeevTorusOpG ζ b h hL (torusSource k hX η b hL) :=
  neumannInverse_solves (norm_cgoIterOpG_lt_one ζ b k hX η h hL hc_big) _

/-- **`O(c⁻¹)` decay of the frame-general remainder:**
`‖r_{ζ,b}‖₂ ≤ L k² ‖η‖ / (2 π c - L k² ‖η‖)`. -/
theorem norm_cgoRemainderG_le (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ)
    {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X) {c : ℝ} (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) (hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) :
    ‖cgoRemainderG ζ b k hX η h hL‖ ≤
      L * k ^ 2 * ‖η‖ / (2 * Real.pi * c - L * k ^ 2 * ‖η‖) := by
  have hc := h.pos
  set T := cgoIterOpG ζ b k hX η h hL
  set q := L * k ^ 2 * ‖η‖ / (2 * Real.pi * c)
  have hT_le : ‖T‖ ≤ q := norm_cgoIterOpG_le ζ b k hX η h hL
  have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hc_big
  have hq_lt : q < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hT_lt : ‖T‖ < 1 := hT_le.trans_lt hq_lt
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hinv_le : (1 - ‖T‖)⁻¹ ≤ (1 - q)⁻¹ := inv_anti₀ h1q (by linarith)
  have hg_le : ‖faddeevTorusOpG ζ b h hL (torusSource k hX η b hL)‖ ≤ q := by
    calc ‖faddeevTorusOpG ζ b h hL (torusSource k hX η b hL)‖
        ≤ ‖faddeevTorusOpG ζ b h hL‖ * ‖torusSource k hX η b hL‖ :=
          (faddeevTorusOpG ζ b h hL).le_opNorm _
      _ ≤ (L / (2 * Real.pi * c)) * (k ^ 2 * ‖η‖) :=
          mul_le_mul (norm_faddeevTorusOpG_le h hL) (norm_torusSource_le k hX η b hL)
            (norm_nonneg _) (by positivity)
      _ = q := by dsimp only [q]; ring
  have h2pic : (2 * Real.pi * c) ≠ 0 := by positivity
  have hden_pos : 0 < 2 * Real.pi * c - L * k ^ 2 * ‖η‖ := by linarith
  calc ‖cgoRemainderG ζ b k hX η h hL‖
      ≤ ‖neumannInverse T‖ * ‖faddeevTorusOpG ζ b h hL (torusSource k hX η b hL)‖ :=
        (neumannInverse T).le_opNorm _
    _ ≤ (1 - ‖T‖)⁻¹ * q :=
        mul_le_mul (norm_neumannInverse_le hT_lt) hg_le (norm_nonneg _) (by positivity)
    _ ≤ (1 - q)⁻¹ * q := mul_le_mul_of_nonneg_right hinv_le (by dsimp only [q]; positivity)
    _ = L * k ^ 2 * ‖η‖ / (2 * Real.pi * c - L * k ^ 2 * ‖η‖) := by
        dsimp only [q]
        field_simp [h2pic, hden_pos.ne']

end GeneralRemainder

/-! ### Section 4: products of the two CGO families and their completeness -/

section CGOProducts

/-- `∫ ‖r‖ ≤ ‖r‖₂` on the probability torus. -/
theorem integral_norm_le_norm (r : L2Torus3) : ∫ τ, ‖r τ‖ ∂torusMeasure3 ≤ ‖r‖ := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := torusMeasure3)
    (f := (r : UnitAddTorus (Fin 3) → ℂ)) one_le_two (Lp.aestronglyMeasurable r)
  have huniv : torusMeasure3 Set.univ = 1 := measure_univ
  rw [huniv, ENNReal.one_rpow, mul_one] at h1
  have he1 : (eLpNorm (r : UnitAddTorus (Fin 3) → ℂ) 1 torusMeasure3).toReal =
      ∫ τ, ‖r τ‖ ∂torusMeasure3 := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable r),
      ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp r).integrable one_le_two),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  rw [← he1, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top r) h1

/-- Cauchy–Schwarz on the torus: `∫ ‖r₁‖ ‖r₂‖ ≤ ‖r₁‖₂ ‖r₂‖₂`. -/
theorem integral_norm_mul_norm_le (r₁ r₂ : L2Torus3) :
    ∫ τ, ‖r₁ τ‖ * ‖r₂ τ‖ ∂torusMeasure3 ≤ ‖r₁‖ * ‖r₂‖ := by
  have hL2 : ∀ r : L2Torus3,
      (∫ τ, ‖r τ‖ ^ (2 : ℝ) ∂torusMeasure3) ^ (1 / (2 : ℝ)) = ‖r‖ := by
    intro r
    have h := (Lp.memLp r).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    rw [Lp.norm_def, h, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
    norm_num
  have hm : ∀ r : L2Torus3, MemLp (r : UnitAddTorus (Fin 3) → ℂ) (ENNReal.ofReal 2)
      torusMeasure3 := by
    intro r
    rw [ENNReal.ofReal_ofNat]
    exact Lp.memLp r
  calc ∫ τ, ‖r₁ τ‖ * ‖r₂ τ‖ ∂torusMeasure3
      ≤ (∫ τ, ‖r₁ τ‖ ^ (2 : ℝ) ∂torusMeasure3) ^ (1 / (2 : ℝ)) *
          (∫ τ, ‖r₂ τ‖ ^ (2 : ℝ) ∂torusMeasure3) ^ (1 / (2 : ℝ)) :=
        integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hm r₁) (hm r₂)
    _ = ‖r₁‖ * ‖r₂‖ := by rw [hL2, hL2]

/-- Box-chart CGO wave `u(x) = e^{iζ·x} (1 + e^{iπ⟨b₂, x⟩/L} r(τ))` at `x = torusToBox b L τ`. -/
def cgoWave (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (r : L2Torus3)
    (τ : UnitAddTorus (Fin 3)) : ℂ :=
  cgoPlaneWave ζ (torusToBox b L τ) * (1 + halfPhase b L (torusToBox b L τ) * r τ)

/-- **Sylvester–Uhlmann CGO product pairing:**
$$P(f; \xi, s) = L^3 \int_{\mathbb T^3} f(x)\, u_2(x)\, u_1(x)\,d\tau,\qquad x = Q_L(\tau),$$
with `u₁` the `ζ₂`-CGO wave of `η₁` and `u₂` the `-ζ₁`-CGO wave of `η₂`, both in the box chart of
`cgoFrame ξ` (`L > 2R`, totalized to `0` for `s ≤ 0`). -/
def cgoProductPairing {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (k : ℝ)
    (η₁ η₂ f : LInfR3 X) (ξ : R3) (s : ℝ) {L : ℝ} (hRL : 2 * R < L) : ℂ :=
  if hs : 0 < s then
    have hL : 0 < L := by linarith
    ((L ^ 3 : ℝ) : ℂ) * ∫ τ,
      torusContrastFun 1 f (cgoFrame ξ) L τ *
        cgoWave (cgoVec1Neg ξ k s) (cgoFrame ξ) L
          (cgoRemainderG (cgoVec1Neg ξ k s) (cgoFrame ξ) k hX η₂ (admissible_cgoVec1Neg ξ k hs) hL)
          τ *
        cgoWave (cgoVec2 ξ k s) (cgoFrame ξ) L
          (cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η₁ (admissible_cgoVec2 ξ k hs) hL) τ
      ∂torusMeasure3
  else 0

/-- A torus integrand dominated by `‖f‖ · w` with `w` integrable is integrable, with
`‖∫ g‖ ≤ ‖f‖ ∫ w`. -/
theorem integrable_and_norm_integral_le {g : UnitAddTorus (Fin 3) → ℂ}
    {w : UnitAddTorus (Fin 3) → ℝ} (C : ℝ) (hw : Integrable w torusMeasure3)
    (hg : AEStronglyMeasurable g torusMeasure3) (hb : ∀ᵐ τ ∂torusMeasure3, ‖g τ‖ ≤ C * w τ) :
    Integrable g torusMeasure3 ∧ ‖∫ τ, g τ ∂torusMeasure3‖ ≤ C * ∫ τ, w τ ∂torusMeasure3 := by
  have hgi : Integrable g torusMeasure3 := (hw.const_mul C).mono' hg hb
  refine ⟨hgi, ?_⟩
  calc ‖∫ τ, g τ ∂torusMeasure3‖
      ≤ ∫ τ, ‖g τ‖ ∂torusMeasure3 := norm_integral_le_integral_norm _
    _ ≤ ∫ τ, C * w τ ∂torusMeasure3 := integral_mono_ae hgi.norm (hw.const_mul C) hb
    _ = C * ∫ τ, w τ ∂torusMeasure3 := integral_const_mul _ _

/-- **Quantitative Sylvester–Uhlmann product asymptotics (3D):** for ANY bounded contrasts
`η₁, η₂ ∈ L^∞(X)` and ANY `f ∈ L^∞(X)`, with `εⱼ = L k² ‖ηⱼ‖ / (2 π s - L k² ‖ηⱼ‖)`,
`‖P(f; ξ, s) - 𝓕(1_X f)(ξ / 2π)‖ ≤ L³ ‖f‖ (ε₁ + ε₂ + ε₁ ε₂)` once `s > L k² ‖ηⱼ‖ / (2 π)`. -/
theorem norm_cgoProductPairing_sub_fourier_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ f : LInfR3 X)
    (ξ : R3) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L)
    (hs₁ : L * k ^ 2 * ‖η₁‖ / (2 * Real.pi) < s) (hs₂ : L * k ^ 2 * ‖η₂‖ / (2 * Real.pi) < s) :
    ‖cgoProductPairing hX hR k η₁ η₂ f ξ s hRL - 𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      L ^ 3 * ‖f‖ *
        (L * k ^ 2 * ‖η₁‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₁‖) +
          L * k ^ 2 * ‖η₂‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₂‖) +
          L * k ^ 2 * ‖η₁‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₁‖) *
            (L * k ^ 2 * ‖η₂‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₂‖))) := by
  have hL : 0 < L := by linarith
  set b := cgoFrame ξ with hb
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  set r₁ := cgoRemainderG (cgoVec2 ξ k s) b k hX η₁ (admissible_cgoVec2 ξ k hs) hL with hr₁def
  set r₂ := cgoRemainderG (cgoVec1Neg ξ k s) b k hX η₂ (admissible_cgoVec1Neg ξ k hs) hL
    with hr₂def
  have hr₁ := norm_cgoRemainderG_le _ _ k hX η₁ (admissible_cgoVec2 ξ k hs) hL hs₁
  have hr₂ := norm_cgoRemainderG_le _ _ k hX η₂ (admissible_cgoVec1Neg ξ k hs) hL hs₂
  rw [← hr₁def] at hr₁
  rw [← hr₂def] at hr₂
  set ε₁ := L * k ^ 2 * ‖η₁‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₁‖)
  set ε₂ := L * k ^ 2 * ‖η₂‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₂‖)
  let e : UnitAddTorus (Fin 3) → ℂ := fun τ =>
    Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ))
  let q : UnitAddTorus (Fin 3) → ℂ := torusContrastFun 1 f b L
  let hp : UnitAddTorus (Fin 3) → ℂ := fun τ => halfPhase b L (torusToBox b L τ)
  let g1 : UnitAddTorus (Fin 3) → ℂ := fun τ => e τ * q τ
  let gA : UnitAddTorus (Fin 3) → ℂ := fun τ => e τ * q τ * (hp τ * r₁ τ)
  let gB : UnitAddTorus (Fin 3) → ℂ := fun τ => e τ * q τ * (hp τ * r₂ τ)
  let gC : UnitAddTorus (Fin 3) → ℂ := fun τ => e τ * q τ * (hp τ * hp τ * (r₁ τ * r₂ τ))
  have hdef : cgoProductPairing hX hR k η₁ η₂ f ξ s hRL =
      ((L ^ 3 : ℝ) : ℂ) * ∫ τ, (g1 τ + gA τ + gB τ + gC τ) ∂torusMeasure3 := by
    simp only [cgoProductPairing, hs, ↓reduceDIte]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    have hc := cgoPlaneWave_cgoVec1Neg_mul_cgoVec2 ξ k s (torusToBox b L τ)
    simp only [cgoWave, g1, gA, gB, gC, e, q, hp]
    linear_combination (torusContrastFun 1 f b L τ *
      (1 + halfPhase b L (torusToBox b L τ) * r₂ τ) *
      (1 + halfPhase b L (torusToBox b L τ) * r₁ τ)) * hc
  have he_meas : Measurable e :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp (measurable_torusToBox b L))))
  have he_norm : ∀ τ, ‖e τ‖ = 1 := fun τ => by
    have harg : -Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ) =
        ((-⟪ξ, torusToBox b L τ⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [e]
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hp_meas : Measurable hp := (measurable_halfPhase b L).comp (measurable_torusToBox b L)
  have hp_norm : ∀ τ, ‖hp τ‖ = 1 := fun τ => norm_halfPhase b L _
  have hq_meas : AEStronglyMeasurable q torusMeasure3 :=
    aestronglyMeasurable_torusContrastFun 1 hX f b hL
  have hq_bd : ∀ᵐ τ ∂torusMeasure3, ‖q τ‖ ≤ ‖f‖ := by
    filter_upwards [ae_norm_torusContrastFun_le 1 hX f b hL] with τ hτ
    simpa using hτ
  have heq_meas : AEStronglyMeasurable (fun τ => e τ * q τ) torusMeasure3 :=
    he_meas.aestronglyMeasurable.mul hq_meas
  have hr₁m := Lp.aestronglyMeasurable r₁
  have hr₂m := Lp.aestronglyMeasurable r₂
  have hr₁i : Integrable (fun τ => ‖r₁ τ‖) torusMeasure3 :=
    ((Lp.memLp r₁).integrable one_le_two).norm
  have hr₂i : Integrable (fun τ => ‖r₂ τ‖) torusMeasure3 :=
    ((Lp.memLp r₂).integrable one_le_two).norm
  have hr₁₂i : Integrable (fun τ => ‖r₁ τ‖ * ‖r₂ τ‖) torusMeasure3 := by
    have := ((Lp.memLp r₁).integrable_mul (Lp.memLp r₂)).norm
    simpa [norm_mul] using this
  obtain ⟨hg1i, -⟩ := integrable_and_norm_integral_le (w := fun _ => (1 : ℝ)) ‖f‖
    (integrable_const _) heq_meas (by
      filter_upwards [hq_bd] with τ hτ
      rw [norm_mul, he_norm, one_mul, mul_one]
      exact hτ)
  obtain ⟨hgAi, hgA⟩ := integrable_and_norm_integral_le (g := gA) ‖f‖ hr₁i
    (heq_meas.mul (hp_meas.aestronglyMeasurable.mul hr₁m)) (by
      filter_upwards [hq_bd] with τ hτ
      simp only [gA]
      rw [norm_mul, norm_mul, norm_mul, he_norm, hp_norm, one_mul, one_mul]
      exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _))
  obtain ⟨hgBi, hgB⟩ := integrable_and_norm_integral_le (g := gB) ‖f‖ hr₂i
    (heq_meas.mul (hp_meas.aestronglyMeasurable.mul hr₂m)) (by
      filter_upwards [hq_bd] with τ hτ
      simp only [gB]
      rw [norm_mul, norm_mul, norm_mul, he_norm, hp_norm, one_mul, one_mul]
      exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _))
  obtain ⟨hgCi, hgC⟩ := integrable_and_norm_integral_le (g := gC) ‖f‖ hr₁₂i
    (heq_meas.mul ((hp_meas.aestronglyMeasurable.mul hp_meas.aestronglyMeasurable).mul
      (hr₁m.mul hr₂m))) (by
      filter_upwards [hq_bd] with τ hτ
      simp only [gC]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, he_norm, hp_norm, one_mul, one_mul,
        one_mul]
      exact mul_le_mul_of_nonneg_right hτ (by positivity))
  have hlead : ((L ^ 3 : ℝ) : ℂ) * ∫ τ, g1 τ ∂torusMeasure3 =
      𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ) := by
    let F : R3 → ℂ := fun x => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * contrastExt X f x
    have hFg1 : ∀ τ, g1 τ = F (torusToBox b L τ) := fun τ => by
      simp [g1, F, e, q, torusContrastFun, contrastExt]
    have hF_meas : AEStronglyMeasurable F ((volume : Measure R3).restrict (boxSet b L)) := by
      have h1 : AEStronglyMeasurable (contrastExt X f) (volume : Measure R3) :=
        (integrable_contrastExt hX hR hXsub f).aestronglyMeasurable
      have h2 : Measurable (fun x : R3 => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp
              (continuous_const.inner continuous_id).measurable))
      exact (h2.aestronglyMeasurable.mul h1).restrict
    simp_rw [hFg1]
    rw [integral_torusToBox b hL hF_meas]
    have hscale : ((L ^ 3 : ℝ) : ℂ) * ((L ^ 3)⁻¹ • ∫ x in boxSet b L, F x) =
        ∫ x in boxSet b L, F x := by
      rw [Complex.real_smul, ← mul_assoc]
      have hL3 : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL 3).ne'
      rw [Complex.ofReal_inv, mul_inv_cancel₀ hL3, one_mul]
    rw [hscale]
    have hbox_univ : ∫ x in boxSet b L, F x = ∫ x, F x := by
      rw [← integral_indicator (measurableSet_boxSet b L)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hbx : x ∈ boxSet b L
      · simp [hbx]
      · have hxX : x ∉ X := fun h => hbx (hXbox h)
        simp [hbx, F, contrastExt, hxX]
    rw [hbox_univ, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [F]
    rw [smul_eq_mul]
    congr 2
    rw [real_inner_smul_right, real_inner_comm]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [h2pi]
  have hsplit : cgoProductPairing hX hR k η₁ η₂ f ξ s hRL -
        𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ) =
      ((L ^ 3 : ℝ) : ℂ) * (∫ τ, gA τ ∂torusMeasure3 + ∫ τ, gB τ ∂torusMeasure3 +
        ∫ τ, gC τ ∂torusMeasure3) := by
    rw [hdef, ← hlead,
      integral_add (f := fun τ => g1 τ + gA τ + gB τ) (by exact (hg1i.add hgAi).add hgBi) hgCi,
      integral_add (f := fun τ => g1 τ + gA τ) (by exact hg1i.add hgAi) hgBi,
      integral_add (f := g1) hg1i hgAi]
    ring
  have hr₁L1 := integral_norm_le_norm r₁
  have hr₂L1 := integral_norm_le_norm r₂
  have hr₁₂L1 := integral_norm_mul_norm_le r₁ r₂
  have hε₁ : 0 ≤ ε₁ := (norm_nonneg _).trans hr₁
  have hf0 : 0 ≤ ‖f‖ := norm_nonneg _
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hL 3)]
  calc L ^ 3 * ‖∫ τ, gA τ ∂torusMeasure3 + ∫ τ, gB τ ∂torusMeasure3 + ∫ τ, gC τ ∂torusMeasure3‖
      ≤ L ^ 3 * (‖f‖ * ∫ τ, ‖r₁ τ‖ ∂torusMeasure3 + ‖f‖ * ∫ τ, ‖r₂ τ‖ ∂torusMeasure3 +
          ‖f‖ * ∫ τ, ‖r₁ τ‖ * ‖r₂ τ‖ ∂torusMeasure3) := by
        gcongr
        exact (norm_add₃_le).trans (add_le_add_three hgA hgB hgC)
    _ ≤ L ^ 3 * (‖f‖ * ‖r₁‖ + ‖f‖ * ‖r₂‖ + ‖f‖ * (‖r₁‖ * ‖r₂‖)) := by gcongr
    _ ≤ L ^ 3 * (‖f‖ * ε₁ + ‖f‖ * ε₂ + ‖f‖ * (ε₁ * ε₂)) := by gcongr
    _ = L ^ 3 * ‖f‖ * (ε₁ + ε₂ + ε₁ * ε₂) := by ring

theorem tendsto_div_two_pi_mul_sub (A : ℝ) :
    Tendsto (fun s : ℝ => A / (2 * Real.pi * s - A)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop ?_
  have h := tendsto_atTop_add_const_right atTop (-A)
    (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 * Real.pi by positivity))
  simpa [sub_eq_add_neg] using h

/-- **Sylvester–Uhlmann product limit (3D):** for ANY bounded contrasts `η₁, η₂` and ANY
`f ∈ L^∞(X)`, `P(f; ξ, s) → 𝓕(1_X f)(ξ / 2π)` as `s → ∞`. -/
theorem tendsto_cgoProductPairing_eq_fourier {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ f : LInfR3 X)
    (ξ : R3) {L : ℝ} (hRL : 2 * R < L) :
    Tendsto (fun s : ℝ => cgoProductPairing hX hR k η₁ η₂ f ξ s hRL) atTop
      (𝓝 (𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ))) := by
  have h1 := tendsto_div_two_pi_mul_sub (L * k ^ 2 * ‖η₁‖)
  have h2 := tendsto_div_two_pi_mul_sub (L * k ^ 2 * ‖η₂‖)
  have hbound := (((h1.add h2).add (h1.mul h2)).const_mul (L ^ 3 * ‖f‖))
  simp only [add_zero, mul_zero] at hbound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (L * k ^ 2 * ‖η₁‖ / (2 * Real.pi)),
    eventually_gt_atTop (L * k ^ 2 * ‖η₂‖ / (2 * Real.pi))] with s hs hs₁ hs₂
  exact norm_cgoProductPairing_sub_fourier_le hX hR hXsub k η₁ η₂ f ξ hs hRL hs₁ hs₂

/-- **Completeness of products of CGO solutions (Sylvester–Uhlmann, 3D):** if `f ∈ L^∞(X)` is
orthogonal to the products `u₂ u₁` of the `-ζ₁`-CGO waves of `η₂` and the `ζ₂`-CGO waves of
`η₁` for every `ξ ∈ ℝ³` and all large `s`, then `f = 0`. `η₁`, `η₂` are arbitrary. -/
theorem eq_zero_of_cgoProducts_orthogonal {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ f : LInfR3 X)
    {L : ℝ} (hRL : 2 * R < L)
    (horth : ∀ ξ : R3, ∀ᶠ s in atTop, cgoProductPairing hX hR k η₁ η₂ f ξ s hRL = 0) :
    f = 0 := by
  have hF : ∀ ζ : R3, 𝓕 (contrastExt X f) ζ = 0 := by
    intro ζ
    let ξ : R3 := (2 * Real.pi) • ζ
    have hζ : (2 * Real.pi)⁻¹ • ξ = ζ := by
      dsimp only [ξ]
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have ht := tendsto_cgoProductPairing_eq_fourier hX hR hXsub k η₁ η₂ f ξ hRL
    have h0 : Tendsto (fun s : ℝ => cgoProductPairing hX hR k η₁ η₂ f ξ s hRL) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [horth ξ] with s hs; rw [hs])
    rw [← hζ]
    exact tendsto_nhds_unique ht h0
  have h_int := integrable_contrastExt hX hR hXsub f
  have h_L2 := memLp_two_contrastExt hX hR hXsub f
  have hLp_fourier : (𝓕 (h_L2.toLp (contrastExt X f)) : L2R 3) = 0 := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_R3 h_int h_L2,
      Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with ζ h1 h2
    rw [h2, ← h1, hF ζ]
    rfl
  have hLp : h_L2.toLp (contrastExt X f) = 0 :=
    (Lp.fourierTransformₗᵢ R3 ℂ).injective (by rw [map_zero]; exact hLp_fourier)
  have hae : contrastExt X f =ᵐ[volume] 0 := by
    filter_upwards [h_L2.coeFn_toLp, Lp.ext_iff.mp hLp,
      Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x hx1 hx2 hx3
    rw [← hx1, hx2, hx3]
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae (μ := (volume : Measure R3)) (s := X) hae, ae_restrict_mem hX,
    Lp.coeFn_zero ℂ ∞ ((volume : Measure R3).restrict X)] with x hx hxX h0
  rw [h0]
  simpa only [contrastExt, Set.indicator_of_mem hxX] using hx

/-- **Sylvester–Uhlmann uniqueness from orthogonality of CGO products (3D):** if
`∫_X (η₁ - η₂) u₂ u₁ = 0` for the `-ζ₁`-CGO waves `u₂` of `η₂` and the `ζ₂`-CGO waves `u₁` of
`η₁`, for every `ξ` and all large `s`, then `η₁ = η₂`. -/
theorem eq_of_cgoProducts_orthogonal {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ : LInfR3 X)
    {L : ℝ} (hRL : 2 * R < L)
    (horth : ∀ ξ : R3, ∀ᶠ s in atTop,
      cgoProductPairing hX hR k η₁ η₂ (η₁ - η₂) ξ s hRL = 0) :
    η₁ = η₂ :=
  sub_eq_zero.mp (eq_zero_of_cgoProducts_orthogonal hX hR hXsub k η₁ η₂ _ hRL horth)

end CGOProducts

end MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
