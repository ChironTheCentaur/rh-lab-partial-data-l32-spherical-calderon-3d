/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D

/-!
# Bukhgeim Remainder Decay in Two Dimensions (DT closure link 5, rung 3a)

Rung 2 built Bukhgeim's CGO solutions `u = e^{τ(z - z₀)²}(1 + r_τ)` on the disc `D_ρ` with
`‖r_τ‖_{L²} → 0`. Stationary phase (rung 1) needs the remainder pairing to be `o(1/τ)`, which
`‖r_τ‖ → 0` alone does not give. The missing ingredient is Bukhgeim's oscillatory decay of the
Cauchy transform against the phase `e^{2iσψ}`, `ψ(ζ) = Im (ζ - z₀)²`, for **`C¹` data with
compact support in `D_ρ`**:

* `exists_eLpNorm_cauchyT_phase_le`: `‖∂̄⁻¹(e^{2iσψ} f)‖_{L²(D_ρ)} ≤ K |σ|^{-6/11}` for `|σ| ≥ 1`,
  with `K` depending only on `ρ` and `f` (**uniform in the centre `z₀`**). Since `6/11 > 1/2`
  this is `o(|σ|^{-1/2})`, the rate the `o(1/τ)` moment estimate needs (two such factors).
* `exists_eLpNorm_conjCauchyT_phase_le`: the same for `∂⁻¹`.
* `exists_norm_twistedDbarInv_le`, `exists_norm_dInv_phase_le`: the same bounds for the operators
  `A_τ = twistedDbarInv` and `dInv` of rung 2b, on `L²` classes of `C¹_c(D_ρ)` functions.

Proof (explicit, no limits). With `w = ζ - z₀`, `∂̄ e^{2iσψ} = -2σ w̄ e^{2iσψ}`
(`dbar_bukhgeimPhase`). For `δ > 0` put `h = w / (|w|² + δ²)` (`regInv`) and
`H = e^{2iσψ} f h ∈ C¹_c(D_ρ)` (`ibpH`). Then (`phase_mul_eq`)
`e^{2iσψ} f = -(2σ)⁻¹ ∂̄H + e^{2iσψ} f δ²/(|w|² + δ²) + (2σ)⁻¹ e^{2iσψ}(h ∂̄f + f ∂̄h)`, and
`∂̄⁻¹ ∂̄H = H` (Cauchy–Pompeiu, `cauchyT_dbar`). The concentrated middle term is split at
`|w| = L`: inside, Schur's test with separate row and column constants
(`eLpNorm_kernelApply_sq_le`) and the row bound `∫_{B(z₀,L)} |z - ζ|⁻¹ ≤ 6πL`
(`lintegral_cauchyKernel_ball_le`) give `√(24ρL)`; outside it is `≤ M δ²/L²`. With
`∫_ℂ (|w|² + δ²)⁻² = c/δ²` (`integral_radial`, by scaling) this yields
`eLpNorm_cauchyT_phase_le_explicit`; `δ = t⁵`, `L = t²`, `t = |σ|^{-1/11}` gives `|σ|^{-6/11}`.

Not here (rung 3b): uniform-in-`z₀` remainder bounds `‖r_τ‖ = O(τ^{-6/11})`, the duality step
for the linear term, and the `o(1/τ)` moment feeding `ae_eq_zero_of_bukhgeimMoment_isLittleO`.

## References

* A. L. Bukhgeim, *Recovering a potential from Cauchy data in the two-dimensional case*,
  J. Inverse Ill-Posed Probl. 16 (2008), 19-33.
* E. Blåsten, *On the Gel'fand-Calderón inverse problem in two dimensions*, PhD thesis,
  University of Helsinki (2013).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Real Complex
open scoped ComplexConjugate ENNReal NNReal
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D

namespace MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D

section Schur
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

theorem lintegral_sq_le_of_row_col {k : α × α → ℂ} {A B : ℝ≥0∞}
    (hk : AEStronglyMeasurable k (μ.prod μ))
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖k (x, y)‖ₑ ∂μ ≤ A) (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖k (x, y)‖ₑ ∂μ ≤ B)
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, (∫⁻ y, ‖k (x, y)‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 ∂μ ≤ A * B * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  have hkm : AEMeasurable (fun p : α × α => ‖k p‖ₑ) (μ.prod μ) := hk.aemeasurable.eNorm
  have hfm : AEMeasurable (fun p : α × α => ‖f p.2‖ₑ ^ 2) (μ.prod μ) :=
    (hf.aemeasurable.eNorm.pow_const 2).comp_snd
  calc ∫⁻ x, (∫⁻ y, ‖k (x, y)‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 ∂μ
      ≤ ∫⁻ x, A * ∫⁻ y, ‖k (x, y)‖ₑ * ‖f y‖ₑ ^ 2 ∂μ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hrow, hk.prodMk_left] with x hx hkx
        refine (sq_lintegral_mul_le hkx.aemeasurable.eNorm hf.aemeasurable.eNorm).trans ?_
        gcongr
    _ = A * ∫⁻ y, ‖f y‖ₑ ^ 2 * ∫⁻ x, ‖k (x, y)‖ₑ ∂μ ∂μ := by
        have hpm : AEMeasurable (fun p : α × α => ‖k p‖ₑ * ‖f p.2‖ₑ ^ 2) (μ.prod μ) :=
          hkm.mul hfm
        rw [lintegral_const_mul'' A hpm.lintegral_prod_right']
        congr 1
        rw [lintegral_lintegral_swap hpm]
        refine lintegral_congr_ae ?_
        filter_upwards [hk.prodMk_right] with y hy
        rw [← lintegral_const_mul'' _ hy.aemeasurable.eNorm]
        congr 1; ext x; ring
    _ ≤ A * ∫⁻ y, ‖f y‖ₑ ^ 2 * B ∂μ := by
        gcongr A * ?_
        refine lintegral_mono_ae ?_
        filter_upwards [hcol] with y hy
        gcongr
    _ = _ := by
        rw [lintegral_mul_const'' _ (hf.aemeasurable.eNorm.pow_const 2)]; ring

/-- **Schur's test with separate row and column constants**: `‖T f‖₂² ≤ A B ‖f‖₂²`. -/
theorem eLpNorm_kernelApply_sq_le {k : α × α → ℂ} {A B : ℝ≥0∞}
    (hk : AEStronglyMeasurable k (μ.prod μ))
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖k (x, y)‖ₑ ∂μ ≤ A) (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖k (x, y)‖ₑ ∂μ ≤ B)
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) (hT : AEStronglyMeasurable (kernelApply μ k f) μ) :
    eLpNorm (kernelApply μ k f) 2 μ ^ 2 ≤ A * B * eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_two_sq_eq hT, eLpNorm_two_sq_eq hf]
  refine le_trans ?_ (lintegral_sq_le_of_row_col hk hrow hcol hf)
  exact lintegral_mono fun x => by gcongr; exact enorm_kernelApply_le k f x

end Schur

section Radial

/-- `∫_ℂ ((|v|² + 1)²)⁻¹`. -/
def radialConst : ℝ := ∫ v : ℂ, ((‖v‖ ^ 2 + 1) ^ 2)⁻¹

theorem integrable_radial_one : Integrable (fun v : ℂ => ((‖v‖ ^ 2 + 1) ^ 2)⁻¹) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4)
    (by rw [Complex.finrank_real_complex]; norm_num)
  refine h.congr (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [show -(4 : ℝ) / 2 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, add_comm]
  norm_cast

theorem radial_eq (δ : ℝ) (hδ : 0 < δ) (w : ℂ) :
    ((‖w‖ ^ 2 + δ ^ 2) ^ 2)⁻¹ = (δ ^ 4)⁻¹ * ((‖δ⁻¹ • w‖ ^ 2 + 1) ^ 2)⁻¹ := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ]
  field_simp

/-- `∫_ℂ ((|w - z₀|² + δ²)²)⁻¹ = c / δ²`. -/
theorem integral_radial (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ w : ℂ, ((‖w - z₀‖ ^ 2 + δ ^ 2) ^ 2)⁻¹ = radialConst / δ ^ 2 := by
  rw [integral_sub_right_eq_self (fun w : ℂ => ((‖w‖ ^ 2 + δ ^ 2) ^ 2)⁻¹) z₀]
  simp_rw [radial_eq δ hδ]
  rw [integral_const_mul, Measure.integral_comp_smul (μ := volume)
    (fun v : ℂ => ((‖v‖ ^ 2 + 1) ^ 2)⁻¹) δ⁻¹, Complex.finrank_real_complex, radialConst]
  rw [smul_eq_mul, inv_pow, inv_inv, abs_of_pos (by positivity)]
  field_simp

theorem integrable_radial (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun w : ℂ => ((‖w - z₀‖ ^ 2 + δ ^ 2) ^ 2)⁻¹) := by
  have h : Integrable (fun w : ℂ => (δ ^ 4)⁻¹ * ((‖δ⁻¹ • w‖ ^ 2 + 1) ^ 2)⁻¹) :=
    ((integrable_radial_one.comp_smul (inv_ne_zero hδ.ne')).const_mul _)
  have h2 := (h.congr (Eventually.of_forall fun w => (radial_eq δ hδ w).symm)).comp_sub_right z₀
  exact h2

theorem radialConst_nonneg : 0 ≤ radialConst :=
  integral_nonneg fun _ => by positivity

theorem lintegral_radial (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ w : ℂ, ENNReal.ofReal ((‖w - z₀‖ ^ 2 + δ ^ 2) ^ 2)⁻¹ =
      ENNReal.ofReal (radialConst / δ ^ 2) := by
  rw [← integral_radial z₀ hδ, ofReal_integral_eq_lintegral_ofReal (integrable_radial z₀ hδ)
    (Eventually.of_forall fun _ => by positivity)]

end Radial

section Calc

theorem dz_eq_deriv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dz f z = deriv f z := by
  rw [dz, hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  have h1 : fderiv ℂ f z I = I * fderiv ℂ f z 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h1, ← fderiv_apply_one_eq_deriv]
  linear_combination (-(1 / 2) * fderiv ℂ f z 1) * I_sq

/-- Chain rule: `∂̄ (g ∘ N) = g'(N) ∂̄ N` for `g` holomorphic. -/
theorem dbar_comp {g N : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g (N z))
    (hN : DifferentiableAt ℝ N z) :
    dbar (fun w => g (N w)) z = deriv g (N z) * dbar N z := by
  have h : HasFDerivAt (fun w => g (N w))
      (((fderiv ℂ g (N z)).restrictScalars ℝ).comp (fderiv ℝ N z)) z :=
    (hg.hasFDerivAt.restrictScalars ℝ).comp z hN.hasFDerivAt
  rw [dbar, dbar, h.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars']
  have e : ∀ v, fderiv ℂ g (N z) v = deriv g (N z) * v := fun v => by
    conv_lhs => rw [show v = v • (1 : ℂ) by simp]
    rw [map_smul, smul_eq_mul, fderiv_apply_one_eq_deriv, mul_comm]
  rw [e, e]; ring

theorem dbar_const_mul {f : ℂ → ℂ} {z : ℂ} (c : ℂ) (hf : DifferentiableAt ℝ f z) :
    dbar (fun w => c * f w) z = c * dbar f z := by
  rw [dbar_mul (differentiableAt_const c) hf,
    dbar_eq_zero_of_differentiableAt (differentiableAt_const c)]
  ring

/-- `∂̄ (ζ ↦ conj (ζ - z₀)) = 1`. -/
theorem dbar_conj_sub (z₀ z : ℂ) : dbar (fun w => conj (w - z₀)) z = 1 := by
  have hd : Differentiable ℂ (fun w : ℂ => w - z₀) := by fun_prop
  rw [show (fun w => conj (w - z₀)) = fun w => conj ((fun w : ℂ => w - z₀) w) from rfl,
    dbar_conj (by fun_prop : ContDiff ℝ 1 (fun w : ℂ => w - z₀)) z, dz_eq_deriv (hd z)]
  simp

/-- Bukhgeim's phase as a holomorphic times an antiholomorphic factor. -/
theorem bukhgeimPhase_eq_mul (z₀ : ℂ) (σ : ℝ) (ζ : ℂ) :
    bukhgeimPhase z₀ σ ζ =
      Complex.exp (σ * (ζ - z₀) ^ 2) * conj (Complex.exp (-(σ * (ζ - z₀) ^ 2))) := by
  unfold bukhgeimPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  generalize ζ - z₀ = w
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, sq]; ring

theorem contDiff_bukhgeimPhase (z₀ : ℂ) (σ : ℝ) : ContDiff ℝ ⊤ (bukhgeimPhase z₀ σ) := by
  rw [show bukhgeimPhase z₀ σ = fun w => Complex.exp (σ * (w - z₀) ^ 2) *
      conj (Complex.exp (-(σ * (w - z₀) ^ 2))) from funext (bukhgeimPhase_eq_mul z₀ σ)]
  exact (by fun_prop : ContDiff ℝ ⊤ fun w : ℂ => Complex.exp (σ * (w - z₀) ^ 2)).mul
    ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp (by fun_prop))

/-- `∂̄ e^{2iσψ} = -2σ (ζ̄ - z̄₀) e^{2iσψ}`. -/
theorem dbar_bukhgeimPhase (z₀ : ℂ) (σ : ℝ) (z : ℂ) :
    dbar (bukhgeimPhase z₀ σ) z = -2 * σ * conj (z - z₀) * bukhgeimPhase z₀ σ z := by
  have hG₁ : Differentiable ℂ (fun w : ℂ => Complex.exp (σ * (w - z₀) ^ 2)) := by fun_prop
  have hG₂ : Differentiable ℂ (fun w : ℂ => Complex.exp (-(σ * (w - z₀) ^ 2))) := by fun_prop
  have e : bukhgeimPhase z₀ σ = fun w => Complex.exp (σ * (w - z₀) ^ 2) *
      conj (Complex.exp (-(σ * (w - z₀) ^ 2))) := funext (bukhgeimPhase_eq_mul z₀ σ)
  have hc : DifferentiableAt ℝ (fun w => conj (Complex.exp (-(σ * (w - z₀) ^ 2)))) z :=
    ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).differentiable.comp (hG₂.restrictScalars ℝ)) z
  rw [e, dbar_mul ((hG₁ z).restrictScalars ℝ) hc, dbar_eq_zero_of_differentiableAt (hG₁ z),
    dbar_conj (by fun_prop : ContDiff ℝ 1 (fun w : ℂ => Complex.exp (-(σ * (w - z₀) ^ 2)))) z,
    dz_eq_deriv (hG₂ z)]
  have hd : deriv (fun w : ℂ => Complex.exp (-(σ * (w - z₀) ^ 2))) z =
      Complex.exp (-(σ * (z - z₀) ^ 2)) * (-(σ * (2 * (z - z₀)))) := by
    have : HasDerivAt (fun w : ℂ => -(σ * (w - z₀) ^ 2)) (-(σ * (2 * (z - z₀)))) z := by
      have h1 := ((hasDerivAt_id z).sub_const z₀).pow 2
      convert (h1.const_mul (σ : ℂ)).neg using 1
      · ext w; simp
      · simp
    exact this.cexp.deriv
  rw [hd, map_mul, map_neg, map_mul, map_mul, Complex.conj_ofReal]
  simp only [map_ofNat]
  ring

/-- The complex form of `|ζ - z₀|² + δ²`. -/
def bracketC (z₀ : ℂ) (δ : ℝ) (ζ : ℂ) : ℂ := (ζ - z₀) * conj (ζ - z₀) + (δ : ℂ) ^ 2

theorem bracketC_eq (z₀ : ℂ) (δ : ℝ) (ζ : ℂ) :
    bracketC z₀ δ ζ = ((‖ζ - z₀‖ ^ 2 + δ ^ 2 : ℝ) : ℂ) := by
  rw [bracketC, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

theorem bracketC_ne_zero (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) (ζ : ℂ) : bracketC z₀ δ ζ ≠ 0 := by
  rw [bracketC_eq]; exact_mod_cast (by positivity : (0 : ℝ) < ‖ζ - z₀‖ ^ 2 + δ ^ 2).ne'

theorem differentiable_bracketC (z₀ : ℂ) (δ : ℝ) : Differentiable ℝ (bracketC z₀ δ) := by
  unfold bracketC
  have : Differentiable ℝ (fun w : ℂ => conj (w - z₀)) :=
    (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).differentiable.comp (by fun_prop)
  fun_prop

theorem dbar_bracketC (z₀ : ℂ) (δ : ℝ) (z : ℂ) : dbar (bracketC z₀ δ) z = z - z₀ := by
  have hc : DifferentiableAt ℝ (fun w : ℂ => conj (w - z₀)) z :=
    ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).differentiable.comp (by fun_prop)) z
  have hl : DifferentiableAt ℂ (fun w : ℂ => w - z₀) z := by fun_prop
  have e : bracketC z₀ δ = fun w => (fun w => (w - z₀) * conj (w - z₀)) w + (δ : ℂ) ^ 2 := rfl
  have hp : DifferentiableAt ℝ (fun w : ℂ => (w - z₀) * conj (w - z₀)) z :=
    (hl.restrictScalars ℝ).mul hc
  rw [e]
  rw [dbar, fderiv_add_const, ← dbar, dbar_mul (hl.restrictScalars ℝ) hc,
    dbar_eq_zero_of_differentiableAt hl, dbar_conj_sub]
  ring

/-- Bukhgeim's regularised `1 / (ζ̄ - z̄₀)`: `h(ζ) = (ζ - z₀) / (|ζ - z₀|² + δ²)`. -/
def regInv (z₀ : ℂ) (δ : ℝ) (ζ : ℂ) : ℂ := (ζ - z₀) * (bracketC z₀ δ ζ)⁻¹

theorem differentiableAt_regInv (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    DifferentiableAt ℝ (regInv z₀ δ) z := by
  unfold regInv
  have h1 : DifferentiableAt ℝ (fun w => (bracketC z₀ δ w)⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) (bracketC_ne_zero z₀ hδ z)).restrictScalars ℝ).comp z
      (differentiable_bracketC z₀ δ z)
  exact (by fun_prop : DifferentiableAt ℝ (fun w : ℂ => w - z₀) z).mul h1

theorem dbar_regInv (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    dbar (regInv z₀ δ) z = -((z - z₀) ^ 2 * ((bracketC z₀ δ z) ^ 2)⁻¹) := by
  have hne := bracketC_ne_zero z₀ hδ z
  have hl : DifferentiableAt ℂ (fun w : ℂ => w - z₀) z := by fun_prop
  have h1 : DifferentiableAt ℝ (fun w => (bracketC z₀ δ w)⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) hne).restrictScalars ℝ).comp z (differentiable_bracketC z₀ δ z)
  have hi : dbar (fun w => (bracketC z₀ δ w)⁻¹) z = -((bracketC z₀ δ z) ^ 2)⁻¹ * (z - z₀) := by
    rw [dbar_comp (g := fun x => x⁻¹) (differentiableAt_inv (𝕜 := ℂ) hne)
      (differentiable_bracketC z₀ δ z), deriv_inv, dbar_bracketC]
  unfold regInv
  rw [dbar_mul (hl.restrictScalars ℝ) h1, hi, dbar_eq_zero_of_differentiableAt hl]
  ring

theorem contDiff_regInv (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ⊤ (regInv z₀ δ) := by
  have hb : ContDiff ℝ ⊤ (bracketC z₀ δ) := by
    unfold bracketC
    have : ContDiff ℝ ⊤ (fun w : ℂ => conj (w - z₀)) :=
      (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp (by fun_prop)
    fun_prop
  unfold regInv
  exact (by fun_prop : ContDiff ℝ ⊤ (fun w : ℂ => w - z₀)).mul
    (hb.inv fun z => bracketC_ne_zero z₀ hδ z)

end Calc

section L2

theorem ennreal_le_of_sq_le {X : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a) (h : X ^ 2 ≤ ENNReal.ofReal (a ^ 2)) :
    X ≤ ENNReal.ofReal a := by
  rw [ENNReal.ofReal_pow ha] at h
  have h2 := ENNReal.rpow_le_rpow h (z := (1 / 2 : ℝ)) (by norm_num)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at h2

/-- `L²(D_ρ)` bound from a pointwise bound `‖g‖² ≤ F` with `∫_{D_ρ} F ≤ a²`. -/
theorem eLpNorm_le_of_sq_le {ρ : ℝ} {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (μD ρ))
    {F : ℂ → ℝ} (hF : ∀ ζ, ‖g ζ‖ ^ 2 ≤ F ζ) {a : ℝ} (ha : 0 ≤ a)
    (hint : ∫⁻ ζ, ENNReal.ofReal (F ζ) ∂μD ρ ≤ ENNReal.ofReal (a ^ 2)) :
    eLpNorm g 2 (μD ρ) ≤ ENNReal.ofReal a := by
  refine ennreal_le_of_sq_le ha ?_
  rw [eLpNorm_two_sq_eq hg]
  refine le_trans (lintegral_mono fun ζ => ?_) hint
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hF ζ)

theorem lintegral_const_disc {ρ : ℝ} (hρ : 0 ≤ ρ) {K : ℝ} :
    ∫⁻ _ζ, ENNReal.ofReal (K ^ 2) ∂μD ρ = ENNReal.ofReal ((K * (√π * ρ)) ^ 2) := by
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Complex.volume_ball, ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_pow, mul_pow, Real.sq_sqrt pi_pos.le]; ring

/-- Sup bound on the disc: `‖g‖ ≤ K` gives `‖g‖_{L²(D_ρ)} ≤ K √π ρ`. -/
theorem eLpNorm_le_of_bound {ρ : ℝ} (hρ : 0 ≤ ρ) {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (μD ρ))
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ ζ, ‖g ζ‖ ≤ K) :
    eLpNorm g 2 (μD ρ) ≤ ENNReal.ofReal (K * (√π * ρ)) :=
  eLpNorm_le_of_sq_le hg (F := fun _ => K ^ 2)
    (fun ζ => pow_le_pow_left₀ (norm_nonneg _) (hb ζ) 2) (by positivity)
    (lintegral_const_disc hρ).le

/-- Radial bound: `‖g‖ ≤ K (|ζ - z₀|² + δ²)⁻¹` gives `‖g‖_{L²(D_ρ)} ≤ K √c / δ`. -/
theorem eLpNorm_le_of_radial {ρ : ℝ} {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (μD ρ))
    (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ ζ, ‖g ζ‖ ≤ K * (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹) :
    eLpNorm g 2 (μD ρ) ≤ ENNReal.ofReal (K * √radialConst / δ) := by
  refine eLpNorm_le_of_sq_le hg (F := fun ζ => K ^ 2 * ((‖ζ - z₀‖ ^ 2 + δ ^ 2) ^ 2)⁻¹)
    (fun ζ => ?_) (by have := radialConst_nonneg; positivity) ?_
  · calc ‖g ζ‖ ^ 2 ≤ (K * (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hb ζ) 2
      _ = _ := by rw [mul_pow, inv_pow]
  · refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    simp_rw [ENNReal.ofReal_mul (sq_nonneg K)]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_radial z₀ hδ,
      ← ENNReal.ofReal_mul (sq_nonneg K)]
    congr 1
    rw [div_pow, mul_pow, Real.sq_sqrt radialConst_nonneg]; ring

end L2

section Cauchy

/-- The Cauchy transform on `D_ρ` at the level of functions. -/
abbrev cauchyT (ρ : ℝ) (g : ℂ → ℂ) : ℂ → ℂ := kernelApply (μD ρ) cauchyKernel g

theorem enorm_cauchyKernel (z ζ : ℂ) :
    ‖cauchyKernel (z, ζ)‖ₑ = ENNReal.ofReal (π⁻¹ * (dist z ζ)⁻¹) := by
  rw [← ofReal_norm, norm_cauchyKernel]

theorem integrable_cauchyKernel_mul {ρ : ℝ} (z : ℂ) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (μD ρ)) {C : ℝ} (hC : ∀ ζ, ‖g ζ‖ ≤ C) :
    Integrable (fun ζ => cauchyKernel (z, ζ) * g ζ) (μD ρ) := by
  have hk : Integrable (fun ζ => cauchyKernel (z, ζ)) (μD ρ) := by
    refine ⟨(isCauchyType_cauchyKernel.meas.comp (by fun_prop)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    set R := ‖z‖ + |ρ| + 1
    calc ∫⁻ ζ, ‖cauchyKernel (z, ζ)‖ₑ ∂μD ρ ≤ ∫⁻ ζ, coulombCut R (z, ζ) ∂μD ρ := by
          refine setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet
            (Eventually.of_forall fun ζ hζ => isCauchyType_cauchyKernel.enorm_le_cut ?_)
          rw [Metric.mem_ball, dist_zero_right] at hζ
          rw [dist_eq_norm]
          linarith [norm_sub_le z ζ, le_abs_self ρ]
      _ ≤ ∫⁻ ζ, coulombCut R (z, ζ) := setLIntegral_le_lintegral _ _
      _ < ⊤ := by rw [lintegral_coulombCut_row]; exact ENNReal.ofReal_lt_top
  exact hk.mul_bdd hg (Eventually.of_forall hC)

theorem lintegral_sq_cauchyT_le {ρ : ℝ} {g : ℂ → ℂ} (hg : AEStronglyMeasurable g (μD ρ))
    (hT : AEStronglyMeasurable (cauchyT ρ g) (μD ρ)) :
    eLpNorm (cauchyT ρ g) 2 (μD ρ) ≤ ENNReal.ofReal (4 * ρ) * eLpNorm g 2 (μD ρ) := by
  have hS := isCauchyType_cauchyKernel.isSchurKernel ρ
  have h := eLpNorm_kernelApply_sq_le hS.aesm hS.row hS.col hg hT
  have e : ((Real.toNNReal (4 * ρ) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (4 * ρ) := rfl
  rw [e, show ∀ A Y : ℝ≥0∞, A * A * Y ^ 2 = (A * Y) ^ 2 from fun A Y => by ring] at h
  have h2 := ENNReal.rpow_le_rpow h (z := (1 / 2 : ℝ)) (by norm_num)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at h2

theorem aestronglyMeasurable_cauchyT {ρ : ℝ} {g : ℂ → ℂ} (hg : MemLp g 2 (μD ρ)) :
    AEStronglyMeasurable (cauchyT ρ g) (μD ρ) :=
  (memLp_kernelApply_of_isSchurKernel (isCauchyType_cauchyKernel.isSchurKernel ρ)
    hg).1.aestronglyMeasurable

/-- **Cauchy transform bound**: `‖∂̄⁻¹ g‖_{L²(D_ρ)} ≤ 4ρ ‖g‖_{L²(D_ρ)}`. -/
theorem eLpNorm_cauchyT_le {ρ : ℝ} {g : ℂ → ℂ} (hg : MemLp g 2 (μD ρ)) :
    eLpNorm (cauchyT ρ g) 2 (μD ρ) ≤ ENNReal.ofReal (4 * ρ) * eLpNorm g 2 (μD ρ) :=
  lintegral_sq_cauchyT_le hg.aestronglyMeasurable (aestronglyMeasurable_cauchyT hg)

/-- Row bound of the Cauchy kernel restricted to a small ball `B(z₀, L)`: `≤ 6L` uniformly. -/
theorem lintegral_cauchyKernel_ball_le (z z₀ : ℂ) {L : ℝ} (hL : 0 < L) :
    ∫⁻ ζ, (Metric.ball z₀ L).indicator (fun ζ => ‖cauchyKernel (z, ζ)‖ₑ) ζ ≤
      ENNReal.ofReal (6 * L) := by
  have hmeas : Measurable fun ζ : ℂ => ENNReal.ofReal (dist ζ z)⁻¹ := by fun_prop
  by_cases hz : dist z z₀ < 2 * L
  · calc ∫⁻ ζ, (Metric.ball z₀ L).indicator (fun ζ => ‖cauchyKernel (z, ζ)‖ₑ) ζ
        ≤ ∫⁻ ζ, ENNReal.ofReal π⁻¹ *
            (Metric.ball z (3 * L)).indicator (fun ζ => ENNReal.ofReal (dist ζ z)⁻¹) ζ := by
          refine lintegral_mono fun ζ => ?_
          by_cases hζ : ζ ∈ Metric.ball z₀ L
          · have hζ' : ζ ∈ Metric.ball z (3 * L) := by
              rw [Metric.mem_ball] at hζ ⊢
              linarith [dist_triangle ζ z₀ z, dist_comm z z₀]
            rw [indicator_of_mem hζ, indicator_of_mem hζ', enorm_cauchyKernel,
              ENNReal.ofReal_mul (inv_nonneg.2 pi_pos.le), dist_comm]
          · rw [indicator_of_notMem hζ]; exact bot_le
      _ = ENNReal.ofReal (6 * L) := by
          rw [lintegral_const_mul _ (hmeas.indicator Metric.isOpen_ball.measurableSet),
            lintegral_ball_inv_dist, ← ENNReal.ofReal_mul (inv_nonneg.2 pi_pos.le)]
          congr 1; field_simp; ring
  · push Not at hz
    calc ∫⁻ ζ, (Metric.ball z₀ L).indicator (fun ζ => ‖cauchyKernel (z, ζ)‖ₑ) ζ
        ≤ ∫⁻ ζ, (Metric.ball z₀ L).indicator (fun _ => ENNReal.ofReal (π⁻¹ * L⁻¹)) ζ := by
          refine lintegral_mono fun ζ => ?_
          by_cases hζ : ζ ∈ Metric.ball z₀ L
          · rw [indicator_of_mem hζ, indicator_of_mem hζ, enorm_cauchyKernel]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
            rw [Metric.mem_ball] at hζ
            refine inv_anti₀ hL ?_
            linarith [dist_triangle z ζ z₀]
          · rw [indicator_of_notMem hζ]; exact bot_le
      _ = ENNReal.ofReal (π⁻¹ * L⁻¹) * volume (Metric.ball z₀ L) :=
          lintegral_indicator_const Metric.isOpen_ball.measurableSet _
      _ ≤ ENNReal.ofReal (6 * L) := by
          rw [Complex.volume_ball, ← ENNReal.ofReal_pow hL.le, ← ENNReal.ofReal_coe_nnreal,
            NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le (b := L) ?_ (by linarith))
          field_simp

/-- **Localised Schur bound**: for `g` supported in `B(z₀, L)`,
`‖∂̄⁻¹ g‖_{L²(D_ρ)} ≤ √(24 ρ L) ‖g‖_{L²(D_ρ)}`. -/
theorem eLpNorm_cauchyT_ball_le {ρ : ℝ} (hρ : 0 ≤ ρ) (z₀ : ℂ) {L : ℝ} (hL : 0 < L) {g : ℂ → ℂ}
    (hg : MemLp g 2 (μD ρ)) :
    eLpNorm (cauchyT ρ ((Metric.ball z₀ L).indicator g)) 2 (μD ρ) ≤
      ENNReal.ofReal (√(24 * ρ * L)) * eLpNorm g 2 (μD ρ) := by
  set k : ℂ × ℂ → ℂ := fun p => (Metric.ball z₀ L).indicator (fun _ => (1 : ℂ)) p.2 *
    cauchyKernel p with hk
  have hind : Measurable fun p : ℂ × ℂ => (Metric.ball z₀ L).indicator (fun _ => (1 : ℂ)) p.2 :=
    ((measurable_const (a := (1 : ℂ))).indicator Metric.isOpen_ball.measurableSet).comp
      measurable_snd
  have hkm : Measurable k := hind.mul isCauchyType_cauchyKernel.meas
  have hnk : ∀ z ζ, ‖k (z, ζ)‖ₑ = (Metric.ball z₀ L).indicator
      (fun ζ => ‖cauchyKernel (z, ζ)‖ₑ) ζ := by
    intro z ζ
    by_cases hζ : ζ ∈ Metric.ball z₀ L <;> simp [hk, hζ]
  have he : cauchyT ρ ((Metric.ball z₀ L).indicator g) = kernelApply (μD ρ) k g := by
    ext z
    simp only [cauchyT, kernelApply, hk]
    congr 1; ext ζ
    by_cases hζ : ζ ∈ Metric.ball z₀ L <;> simp [hζ]
  have hgi : MemLp ((Metric.ball z₀ L).indicator g) 2 (μD ρ) :=
    hg.indicator (s := Metric.ball z₀ L) measurableSet_ball.nullMeasurableSet
  have hT := aestronglyMeasurable_cauchyT hgi
  rw [he] at hT ⊢
  have hS := isCauchyType_cauchyKernel.isSchurKernel ρ
  have hrow : ∀ᵐ z ∂μD ρ, ∫⁻ ζ, ‖k (z, ζ)‖ₑ ∂μD ρ ≤ ENNReal.ofReal (6 * L) :=
    Eventually.of_forall fun z => by
      simp_rw [hnk]
      exact (setLIntegral_le_lintegral _ _).trans (lintegral_cauchyKernel_ball_le z z₀ hL)
  have hcol : ∀ᵐ ζ ∂μD ρ, ∫⁻ z, ‖k (z, ζ)‖ₑ ∂μD ρ ≤ ENNReal.ofReal (4 * ρ) := by
    filter_upwards [hS.col] with ζ hζ
    refine le_trans (lintegral_mono fun z => ?_) hζ
    rw [hnk]; exact indicator_le_self _ _ _
  have h := eLpNorm_kernelApply_sq_le hkm.aestronglyMeasurable hrow hcol hg.aestronglyMeasurable hT
  rw [← ENNReal.ofReal_mul (by positivity)] at h
  have e2 : ENNReal.ofReal (6 * L * (4 * ρ)) = ENNReal.ofReal (√(24 * ρ * L)) ^ 2 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]; ring_nf
  rw [e2, ← mul_pow] at h
  have h2 := ENNReal.rpow_le_rpow h (z := (1 / 2 : ℝ)) (by norm_num)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at h2

end Cauchy

section Decomp
variable (z₀ : ℂ) (σ δ : ℝ) (f : ℂ → ℂ)

/-- `H = e^{2iσψ} f h`, whose `∂̄` reproduces `-2σ e^{2iσψ} f` up to small terms. -/
def ibpH (ζ : ℂ) : ℂ := bukhgeimPhase z₀ σ ζ * f ζ * regInv z₀ δ ζ

/-- The concentrated term `e^{2iσψ} f δ² / (|ζ - z₀|² + δ²)`. -/
def concTerm (ζ : ℂ) : ℂ := bukhgeimPhase z₀ σ ζ * f ζ * ((δ : ℂ) ^ 2 * (bracketC z₀ δ ζ)⁻¹)

/-- The derivative term `e^{2iσψ} (h ∂̄f + f ∂̄h)`. -/
def derivTerm (ζ : ℂ) : ℂ :=
  bukhgeimPhase z₀ σ ζ * (regInv z₀ δ ζ * dbar f ζ + f ζ * dbar (regInv z₀ δ) ζ)

theorem regInv_mul_conj {δ : ℝ} (hδ : 0 < δ) (ζ : ℂ) :
    regInv z₀ δ ζ * conj (ζ - z₀) = 1 - (δ : ℂ) ^ 2 * (bracketC z₀ δ ζ)⁻¹ := by
  have hne := bracketC_ne_zero z₀ hδ ζ
  unfold regInv
  field_simp
  unfold bracketC
  ring

variable {z₀ σ δ f}

/-- **The integration-by-parts identity** behind Bukhgeim's decay. -/
theorem phase_mul_eq (hσ : σ ≠ 0) (hδ : 0 < δ) {ζ : ℂ} (hf : DifferentiableAt ℝ f ζ) :
    bukhgeimPhase z₀ σ ζ * f ζ = -(2 * σ : ℂ)⁻¹ * dbar (ibpH z₀ σ δ f) ζ +
      concTerm z₀ σ δ f ζ + (2 * σ : ℂ)⁻¹ * derivTerm z₀ σ δ f ζ := by
  have hE : DifferentiableAt ℝ (bukhgeimPhase z₀ σ) ζ :=
    (contDiff_bukhgeimPhase z₀ σ).differentiable (by simp) ζ
  have hEf : DifferentiableAt ℝ (fun w => bukhgeimPhase z₀ σ w * f w) ζ := hE.mul hf
  have e : ibpH z₀ σ δ f = fun w => (bukhgeimPhase z₀ σ w * f w) * regInv z₀ δ w := rfl
  rw [e, dbar_mul hEf (differentiableAt_regInv z₀ hδ ζ), dbar_mul hE hf, dbar_bukhgeimPhase]
  have hA := regInv_mul_conj z₀ hδ ζ
  have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
  unfold concTerm derivTerm
  field_simp
  linear_combination (-(2 * (σ : ℂ)) * bukhgeimPhase z₀ σ ζ * f ζ) * hA

end Decomp

section Pompeiu
variable {z₀ : ℂ} {σ δ ρ : ℝ} {f : ℂ → ℂ}

theorem cauchyKernel_swap (z ζ : ℂ) : cauchyKernel (z, ζ) = -cauchyKernel (ζ, z) := by
  simp only [cauchyKernel]
  rw [← neg_sub ζ z, mul_neg, inv_neg]

/-- **Cauchy–Pompeiu on `D_ρ`, pointwise**: `∂̄⁻¹ ∂̄ φ = φ` for `φ ∈ C¹_c(D_ρ)`. -/
theorem cauchyT_dbar {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ disc ρ) (z : ℂ) : cauchyT ρ (dbar φ) z = φ z := by
  simp only [cauchyT, kernelApply]
  rw [integral_disc_eq_integral (fun ζ hζ => by
    rw [dbar_eq_zero_of_notMem fun h => hζ (hs h), mul_zero])]
  simp_rw [cauchyKernel_swap z, neg_mul]
  rw [integral_neg, integral_cauchyKernel_mul_dbar hφ hc, neg_neg]

theorem contDiff_ibpH (hδ : 0 < δ) (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (ibpH z₀ σ δ f) :=
  (((contDiff_bukhgeimPhase z₀ σ).of_le le_top).mul hf).mul
    ((contDiff_regInv z₀ hδ).of_le le_top)

theorem tsupport_ibpH_subset : tsupport (ibpH z₀ σ δ f) ⊆ tsupport f := by
  have e : ibpH z₀ σ δ f = (fun w => bukhgeimPhase z₀ σ w * f w) * regInv z₀ δ := rfl
  rw [e]
  refine (tsupport_mul_subset_left).trans ?_
  have e2 : (fun w => bukhgeimPhase z₀ σ w * f w) = bukhgeimPhase z₀ σ * f := rfl
  rw [e2]
  exact tsupport_mul_subset_right

theorem hasCompactSupport_ibpH (hc : HasCompactSupport f) : HasCompactSupport (ibpH z₀ σ δ f) :=
  hc.mono' (subset_tsupport _ |>.trans tsupport_ibpH_subset)

end Pompeiu

section Bounds
variable {z₀ : ℂ} {σ δ : ℝ} {f : ℂ → ℂ}

theorem norm_bracketC_inv (z₀ : ℂ) (δ : ℝ) (ζ : ℂ) :
    ‖(bracketC z₀ δ ζ)⁻¹‖ = (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹ := by
  rw [bracketC_eq, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

theorem norm_regInv_le (z₀ : ℂ) (hδ : 0 < δ) (ζ : ℂ) : ‖regInv z₀ δ ζ‖ ≤ (2 * δ)⁻¹ := by
  rw [regInv, norm_mul, norm_bracketC_inv, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖ζ - z₀‖ - δ)]

theorem norm_dbar_regInv_le (z₀ : ℂ) (hδ : 0 < δ) (ζ : ℂ) :
    ‖dbar (regInv z₀ δ) ζ‖ ≤ (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹ := by
  rw [dbar_regInv z₀ hδ, norm_neg, norm_mul, norm_pow, norm_inv, norm_pow, bracketC_eq,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _)]
  have hN : 0 < ‖ζ - z₀‖ ^ 2 + δ ^ 2 := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  rw [show (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹ * (‖ζ - z₀‖ ^ 2 + δ ^ 2) ^ 2 = ‖ζ - z₀‖ ^ 2 + δ ^ 2 by
    field_simp]
  nlinarith [sq_nonneg δ]

variable {M : ℝ} (hM : ∀ ζ, ‖f ζ‖ ≤ M)
include hM

theorem norm_concTerm_le (hδ : 0 < δ) (ζ : ℂ) :
    ‖concTerm z₀ σ δ f ζ‖ ≤ M * δ ^ 2 * (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹ := by
  rw [concTerm, norm_mul, norm_mul, norm_bukhgeimPhase, one_mul, norm_mul, norm_bracketC_inv,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, ← mul_assoc]
  gcongr
  · exact hM ζ

theorem norm_concTerm_le_of_notMem (hδ : 0 < δ) {L : ℝ} (hL : 0 < L) {ζ : ℂ}
    (hζ : ζ ∉ Metric.ball z₀ L) : ‖concTerm z₀ σ δ f ζ‖ ≤ M * δ ^ 2 * (L ^ 2)⁻¹ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ζ)
  refine (norm_concTerm_le hM hδ ζ).trans ?_
  gcongr
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hζ
  nlinarith [sq_nonneg δ]

theorem norm_concTerm_le_const (hδ : 0 < δ) (ζ : ℂ) : ‖concTerm z₀ σ δ f ζ‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ζ)
  refine (norm_concTerm_le hM hδ ζ).trans ?_
  rw [mul_assoc]
  refine mul_le_of_le_one_right hM0 ?_
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  nlinarith [sq_nonneg ‖ζ - z₀‖]

end Bounds

section Assembly
variable {z₀ : ℂ} {σ δ ρ : ℝ} {f : ℂ → ℂ}

theorem continuous_bracketC_inv (z₀ : ℂ) (hδ : 0 < δ) :
    Continuous fun ζ => (bracketC z₀ δ ζ)⁻¹ :=
  (differentiable_bracketC z₀ δ).continuous.inv₀ (bracketC_ne_zero z₀ hδ)

theorem continuous_concTerm (hδ : 0 < δ) (hf : Continuous f) :
    Continuous (concTerm z₀ σ δ f) := by
  unfold concTerm
  exact (((contDiff_bukhgeimPhase z₀ σ).continuous.mul hf).mul
    (continuous_const.mul (continuous_bracketC_inv z₀ hδ)))

theorem continuous_derivTerm (hδ : 0 < δ) (hf : ContDiff ℝ 1 f) :
    Continuous (derivTerm z₀ σ δ f) := by
  unfold derivTerm
  have h1 := continuous_dbar hf
  have h2 := continuous_dbar ((contDiff_regInv z₀ hδ).of_le le_top : ContDiff ℝ 1 (regInv z₀ δ))
  have h3 := ((contDiff_regInv z₀ hδ).of_le le_top : ContDiff ℝ 1 (regInv z₀ δ)).continuous
  exact (contDiff_bukhgeimPhase z₀ σ).continuous.mul ((h3.mul h1).add (hf.continuous.mul h2))

theorem norm_derivTerm_le (hδ : 0 < δ) {M M' : ℝ} (hM : ∀ ζ, ‖f ζ‖ ≤ M)
    (hM' : ∀ ζ, ‖dbar f ζ‖ ≤ M') (ζ : ℂ) :
    ‖derivTerm z₀ σ δ f ζ‖ ≤ (2 * δ)⁻¹ * M' + M * (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ζ)
  rw [derivTerm, norm_mul, norm_bukhgeimPhase, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
  · exact mul_le_mul (norm_regInv_le z₀ hδ ζ) (hM' ζ) (norm_nonneg _) (by positivity)
  · exact mul_le_mul (hM ζ) (norm_dbar_regInv_le z₀ hδ ζ) (norm_nonneg _) hM0

theorem norm_ibpH_le (hδ : 0 < δ) {M : ℝ} (hM : ∀ ζ, ‖f ζ‖ ≤ M) (ζ : ℂ) :
    ‖ibpH z₀ σ δ f ζ‖ ≤ M * (2 * δ)⁻¹ := by
  rw [ibpH, norm_mul, norm_mul, norm_bukhgeimPhase, one_mul]
  exact mul_le_mul (hM ζ) (norm_regInv_le z₀ hδ ζ) (norm_nonneg _)
    ((norm_nonneg _).trans (hM ζ))

theorem norm_cinv (σ : ℝ) : ‖(2 * σ : ℂ)⁻¹‖ = (2 * |σ|)⁻¹ := by
  rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]

theorem eLpNorm_cmul_le {ρ : ℝ} (c : ℂ) {F : ℂ → ℂ} {B : ℝ}
    (h : eLpNorm F 2 (μD ρ) ≤ ENNReal.ofReal B) :
    eLpNorm (fun z => c * F z) 2 (μD ρ) ≤ ENNReal.ofReal (‖c‖ * B) := by
  have e : (fun z => c * F z) = c • F := rfl
  rw [e, eLpNorm_const_smul, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]
  gcongr

variable (hρ : 0 < ρ) (hσ : σ ≠ 0) (hδ : 0 < δ) {L : ℝ} (hL : 0 < L) (hf : ContDiff ℝ 1 f)
  (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ disc ρ) {M M' : ℝ} (hM : ∀ ζ, ‖f ζ‖ ≤ M)
  (hM' : ∀ ζ, ‖dbar f ζ‖ ≤ M')
include hσ hδ hf hfc hfs hM hM'

/-- **Decomposition** of `∂̄⁻¹ (e^{2iσψ} f)` on `D_ρ`. -/
theorem cauchyT_phase_eq :
    cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) = fun z =>
      -(2 * σ : ℂ)⁻¹ * ibpH z₀ σ δ f z +
        cauchyT ρ ((Metric.ball z₀ L).indicator (concTerm z₀ σ δ f)) z +
        cauchyT ρ ((Metric.ball z₀ L)ᶜ.indicator (concTerm z₀ σ δ f)) z +
        (2 * σ : ℂ)⁻¹ * cauchyT ρ (derivTerm z₀ σ δ f) z := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hH1 := contDiff_ibpH (z₀ := z₀) (σ := σ) hδ hf
  have hHc := hasCompactSupport_ibpH (z₀ := z₀) (σ := σ) (δ := δ) hfc
  obtain ⟨CH, hCH⟩ := exists_bound_dbar hH1 hHc
  have hc := continuous_concTerm (z₀ := z₀) (σ := σ) hδ hf.continuous
  have hcb := norm_concTerm_le_const (z₀ := z₀) (σ := σ) hM hδ
  have hq := norm_derivTerm_le (z₀ := z₀) (σ := σ) hδ hM hM'
  have hqb : ∀ ζ, ‖derivTerm z₀ σ δ f ζ‖ ≤ (2 * δ)⁻¹ * M' + M * (δ ^ 2)⁻¹ := fun ζ =>
    (hq ζ).trans (by gcongr; nlinarith [sq_nonneg ‖ζ - z₀‖])
  ext z
  have i1 := integrable_cauchyKernel_mul (ρ := ρ) z (continuous_dbar hH1).aestronglyMeasurable hCH
  have i2 := integrable_cauchyKernel_mul (ρ := ρ) z
    (hc.aestronglyMeasurable.indicator (measurableSet_ball (x := z₀) (ε := L)))
    (fun ζ => (norm_indicator_le_norm_self _ _).trans (hcb ζ))
  have i3 := integrable_cauchyKernel_mul (ρ := ρ) z
    (hc.aestronglyMeasurable.indicator (measurableSet_ball (x := z₀) (ε := L)).compl)
    (fun ζ => (norm_indicator_le_norm_self _ _).trans (hcb ζ))
  have i4 := integrable_cauchyKernel_mul (ρ := ρ) z
    (continuous_derivTerm (z₀ := z₀) (σ := σ) hδ hf).aestronglyMeasurable hqb
  simp only [cauchyT, kernelApply]
  have e : ∀ ζ, cauchyKernel (z, ζ) * (bukhgeimPhase z₀ σ ζ * f ζ) =
      -(2 * σ : ℂ)⁻¹ * (cauchyKernel (z, ζ) * dbar (ibpH z₀ σ δ f) ζ) +
      cauchyKernel (z, ζ) * (Metric.ball z₀ L).indicator (concTerm z₀ σ δ f) ζ +
      cauchyKernel (z, ζ) * (Metric.ball z₀ L)ᶜ.indicator (concTerm z₀ σ δ f) ζ +
      (2 * σ : ℂ)⁻¹ * (cauchyKernel (z, ζ) * derivTerm z₀ σ δ f ζ) := by
    intro ζ
    rw [phase_mul_eq hσ hδ ((hf.differentiable one_ne_zero) ζ),
      ← indicator_self_add_compl_apply (Metric.ball z₀ L) (concTerm z₀ σ δ f) ζ]
    ring
  simp_rw [e]
  set c : ℂ := (2 * σ : ℂ)⁻¹
  have h12 : Integrable (fun ζ => -c * (cauchyKernel (z, ζ) * dbar (ibpH z₀ σ δ f) ζ) +
      cauchyKernel (z, ζ) * (Metric.ball z₀ L).indicator (concTerm z₀ σ δ f) ζ) (μD ρ) :=
    (i1.const_mul _).add i2
  have h123 : Integrable (fun ζ => -c * (cauchyKernel (z, ζ) * dbar (ibpH z₀ σ δ f) ζ) +
      cauchyKernel (z, ζ) * (Metric.ball z₀ L).indicator (concTerm z₀ σ δ f) ζ +
      cauchyKernel (z, ζ) * (Metric.ball z₀ L)ᶜ.indicator (concTerm z₀ σ δ f) ζ) (μD ρ) :=
    h12.add i3
  rw [integral_add h123 (i4.const_mul _), integral_add h12 i3, integral_add (i1.const_mul _) i2,
    integral_const_mul, integral_const_mul]
  have hP := cauchyT_dbar hH1 hHc (tsupport_ibpH_subset.trans hfs) z
  simp only [cauchyT, kernelApply] at hP
  rw [hP]

include hρ hL in
/-- **Bukhgeim decay, explicit form**: for `f ∈ C¹_c(D_ρ)`, `δ, L > 0`,
`‖∂̄⁻¹(e^{2iσψ} f)‖_{L²(D_ρ)}` is at most an explicit sum of `1/(|σ| δ)`, `√L δ` and `δ²/L²`
terms, uniformly in the centre `z₀`. -/
theorem eLpNorm_cauchyT_phase_le_explicit :
    eLpNorm (cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) 2 (μD ρ) ≤ ENNReal.ofReal
      ((2 * |σ|)⁻¹ * (M * (2 * δ)⁻¹ * (√π * ρ)) +
        √(24 * ρ * L) * (M * δ ^ 2 * √radialConst / δ) +
        4 * ρ * (M * δ ^ 2 * (L ^ 2)⁻¹ * (√π * ρ)) +
        (2 * |σ|)⁻¹ * (4 * ρ * ((2 * δ)⁻¹ * M' * (√π * ρ) + M * √radialConst / δ))) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  have hc0 := radialConst_nonneg
  rw [cauchyT_phase_eq hσ hδ (L := L) hf hfc hfs hM hM']
  have hc := continuous_concTerm (z₀ := z₀) (σ := σ) hδ hf.continuous
  have hcb := norm_concTerm_le_const (z₀ := z₀) (σ := σ) hM hδ
  have hcm : MemLp (concTerm z₀ σ δ f) 2 (μD ρ) :=
    MemLp.of_bound hc.aestronglyMeasurable M (Eventually.of_forall hcb)
  -- the four pieces
  have b1 : eLpNorm (fun z => -(2 * σ : ℂ)⁻¹ * ibpH z₀ σ δ f z) 2 (μD ρ) ≤
      ENNReal.ofReal ((2 * |σ|)⁻¹ * (M * (2 * δ)⁻¹ * (√π * ρ))) := by
    have hH := (contDiff_ibpH (z₀ := z₀) (σ := σ) hδ hf).continuous
    have := eLpNorm_cmul_le (ρ := ρ) (-(2 * σ : ℂ)⁻¹)
      (eLpNorm_le_of_bound hρ.le hH.aestronglyMeasurable (by positivity)
        (norm_ibpH_le hδ hM))
    rwa [norm_neg, norm_cinv] at this
  have b2 : eLpNorm (cauchyT ρ ((Metric.ball z₀ L).indicator (concTerm z₀ σ δ f))) 2 (μD ρ) ≤
      ENNReal.ofReal (√(24 * ρ * L) * (M * δ ^ 2 * √radialConst / δ)) := by
    refine (eLpNorm_cauchyT_ball_le hρ.le z₀ hL hcm).trans ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    gcongr
    exact eLpNorm_le_of_radial hc.aestronglyMeasurable z₀ hδ (by positivity)
      (norm_concTerm_le hM hδ)
  have b3 : eLpNorm (cauchyT ρ ((Metric.ball z₀ L)ᶜ.indicator (concTerm z₀ σ δ f))) 2 (μD ρ) ≤
      ENNReal.ofReal (4 * ρ * (M * δ ^ 2 * (L ^ 2)⁻¹ * (√π * ρ))) := by
    refine (eLpNorm_cauchyT_le (hcm.indicator
      (measurableSet_ball (x := z₀) (ε := L)).compl.nullMeasurableSet)).trans ?_
    rw [ENNReal.ofReal_mul (q := M * δ ^ 2 * (L ^ 2)⁻¹ * (√π * ρ)) (by positivity)]
    gcongr
    refine eLpNorm_le_of_bound hρ.le
      (hc.aestronglyMeasurable.indicator (measurableSet_ball (x := z₀) (ε := L)).compl)
      (by positivity) fun ζ => ?_
    by_cases hζ : ζ ∈ Metric.ball z₀ L
    · rw [indicator_of_notMem (fun h : ζ ∈ (Metric.ball z₀ L)ᶜ => h hζ), norm_zero]; positivity
    · rw [indicator_of_mem (show ζ ∈ (Metric.ball z₀ L)ᶜ from hζ)]
      exact norm_concTerm_le_of_notMem hM hδ hL hζ
  have b4 : eLpNorm (fun z => (2 * σ : ℂ)⁻¹ * cauchyT ρ (derivTerm z₀ σ δ f) z) 2 (μD ρ) ≤
      ENNReal.ofReal ((2 * |σ|)⁻¹ *
        (4 * ρ * ((2 * δ)⁻¹ * M' * (√π * ρ) + M * √radialConst / δ))) := by
    rw [← norm_cinv]
    refine eLpNorm_cmul_le _ ?_
    have hq := continuous_derivTerm (z₀ := z₀) (σ := σ) hδ hf
    have hqb : ∀ ζ, ‖derivTerm z₀ σ δ f ζ‖ ≤ (2 * δ)⁻¹ * M' + M * (δ ^ 2)⁻¹ := fun ζ =>
      (norm_derivTerm_le hδ hM hM' ζ).trans (by gcongr; nlinarith [sq_nonneg ‖ζ - z₀‖])
    refine (eLpNorm_cauchyT_le (MemLp.of_bound hq.aestronglyMeasurable _
      (Eventually.of_forall hqb))).trans ?_
    rw [ENNReal.ofReal_mul (q := (2 * δ)⁻¹ * M' * (√π * ρ) + M * √radialConst / δ)
      (by positivity)]
    gcongr
    set D1 : ℂ → ℂ := fun ζ => bukhgeimPhase z₀ σ ζ * (regInv z₀ δ ζ * dbar f ζ)
    set D2 : ℂ → ℂ := fun ζ => bukhgeimPhase z₀ σ ζ * (f ζ * dbar (regInv z₀ δ) ζ)
    have hD : derivTerm z₀ σ δ f = D1 + D2 := by
      ext ζ; simp only [derivTerm, D1, D2, Pi.add_apply]; ring
    have hr1 : ContDiff ℝ 1 (regInv z₀ δ) := (contDiff_regInv z₀ hδ).of_le le_top
    have hD1 : Continuous D1 := (contDiff_bukhgeimPhase z₀ σ).continuous.mul
      (hr1.continuous.mul (continuous_dbar hf))
    have hD2 : Continuous D2 := (contDiff_bukhgeimPhase z₀ σ).continuous.mul
      (hf.continuous.mul (continuous_dbar hr1))
    rw [hD, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · refine eLpNorm_le_of_bound hρ.le hD1.aestronglyMeasurable (by positivity) fun ζ => ?_
      simp only [D1, norm_mul, norm_bukhgeimPhase, one_mul]
      exact mul_le_mul (norm_regInv_le z₀ hδ ζ) (hM' ζ) (norm_nonneg _) (by positivity)
    · refine eLpNorm_le_of_radial hD2.aestronglyMeasurable z₀ hδ hM0 fun ζ => ?_
      simp only [D2, norm_mul, norm_bukhgeimPhase, one_mul]
      exact mul_le_mul (hM ζ) (norm_dbar_regInv_le z₀ hδ ζ) (norm_nonneg _) hM0
  -- assemble
  have e : (fun z => -(2 * σ : ℂ)⁻¹ * ibpH z₀ σ δ f z +
        cauchyT ρ ((Metric.ball z₀ L).indicator (concTerm z₀ σ δ f)) z +
        cauchyT ρ ((Metric.ball z₀ L)ᶜ.indicator (concTerm z₀ σ δ f)) z +
        (2 * σ : ℂ)⁻¹ * cauchyT ρ (derivTerm z₀ σ δ f) z) =
      (fun z => -(2 * σ : ℂ)⁻¹ * ibpH z₀ σ δ f z) +
        cauchyT ρ ((Metric.ball z₀ L).indicator (concTerm z₀ σ δ f)) +
        cauchyT ρ ((Metric.ball z₀ L)ᶜ.indicator (concTerm z₀ σ δ f)) +
        (fun z => (2 * σ : ℂ)⁻¹ * cauchyT ρ (derivTerm z₀ σ δ f) z) := rfl
  rw [e, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ b4)
  refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ b3)
  exact (eLpNorm_add_le one_le_two).trans (add_le_add b1 b2)

end Assembly

section Decay
variable {ρ : ℝ} {f : ℂ → ℂ}

/-- **Bukhgeim's oscillatory decay** (rung 3a). For `f ∈ C¹` with compact support in `D_ρ`
there is `K` such that for every centre `z₀` and every `|σ| ≥ 1`,
`‖∂̄⁻¹(e^{2iσψ} f)‖_{L²(D_ρ)} ≤ K |σ|^{-6/11}`; in particular it is `o(|σ|^{-1/2})`,
uniformly in `z₀`. -/
theorem exists_eLpNorm_cauchyT_phase_le (hρ : 0 < ρ) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ disc ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 ≤ |σ| → ∀ z₀ : ℂ,
      eLpNorm (cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) 2 (μD ρ) ≤
        ENNReal.ofReal (K * |σ| ^ (-(6 / 11 : ℝ))) := by
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨M', hM'⟩ := exists_bound_dbar hf hfc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  have hc0 := radialConst_nonneg
  set c := √radialConst
  refine ⟨M / 4 * (√π * ρ) + √(24 * ρ) * M * c + 4 * ρ * M * (√π * ρ) +
    2 * ρ * (M' * (√π * ρ) / 2 + M * c), by positivity, fun σ hσ1 z₀ => ?_⟩
  have hs : 0 < |σ| := lt_of_lt_of_le one_pos hσ1
  have hσ : σ ≠ 0 := abs_pos.1 hs
  set u : ℝ := |σ| ^ (-(1 / 11 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hs _
  have hsu : |σ| = (u ^ 11)⁻¹ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
    rw [Real.rpow_neg_one, inv_inv]
  have h6 : |σ| ^ (-(6 / 11 : ℝ)) = u ^ 6 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have hb := eLpNorm_cauchyT_phase_le_explicit (z₀ := z₀) hρ hσ (pow_pos hu0 5)
    (pow_pos hu0 2) hf hfc hfs hM hM'
  refine hb.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [h6, show 24 * ρ * u ^ 2 = 24 * ρ * u ^ 2 from rfl,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le, hsu]
  simp only [c]
  field_simp
  ring

end Decay

section Operators
variable {ρ : ℝ} {f : ℂ → ℂ}

theorem conjCauchyKernel_eq (p : ℂ × ℂ) : conjCauchyKernel p = conj (cauchyKernel p) := by
  simp [conjCauchyKernel, cauchyKernel, map_inv₀, map_mul, Complex.conj_ofReal]

theorem kernelApply_conjCauchyKernel (g : ℂ → ℂ) (z : ℂ) :
    kernelApply (μD ρ) conjCauchyKernel g z = conj (cauchyT ρ (fun ζ => conj (g ζ)) z) := by
  simp only [cauchyT, kernelApply]
  rw [← integral_conj]
  congr 1; ext ζ
  rw [map_mul, conj_conj, conjCauchyKernel_eq]

/-- The same decay for the conjugate Cauchy transform `∂⁻¹`. -/
theorem exists_eLpNorm_conjCauchyT_phase_le (hρ : 0 < ρ) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ disc ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 ≤ |σ| → ∀ z₀ : ℂ,
      eLpNorm (kernelApply (μD ρ) conjCauchyKernel (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) 2
        (μD ρ) ≤ ENNReal.ofReal (K * |σ| ^ (-(6 / 11 : ℝ))) := by
  have hg : ContDiff ℝ 1 (fun ζ => conj (f ζ)) :=
    (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp hf
  have hgs : tsupport (fun ζ => conj (f ζ)) ⊆ tsupport f :=
    tsupport_comp_subset (map_zero _) f
  obtain ⟨K, hK0, hK⟩ := exists_eLpNorm_cauchyT_phase_le hρ hg
    (hfc.mono' ((subset_tsupport _).trans hgs))
    (hgs.trans hfs)
  refine ⟨K, hK0, fun σ hσ z₀ => ?_⟩
  have h := hK (-σ) (by rwa [abs_neg]) z₀
  rw [abs_neg] at h
  have he : kernelApply (μD ρ) conjCauchyKernel (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) =
      fun z => conj (cauchyT ρ (fun ζ => bukhgeimPhase z₀ (-σ) ζ * conj (f ζ)) z) := by
    have hfun : (fun ζ => conj (bukhgeimPhase z₀ σ ζ * f ζ)) =
        fun ζ => bukhgeimPhase z₀ (-σ) ζ * conj (f ζ) := by
      ext ζ; rw [map_mul, ← bukhgeimPhase_neg]
    ext z
    rw [kernelApply_conjCauchyKernel, hfun]
  obtain ⟨Mf, hMf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hm : MemLp (fun ζ => bukhgeimPhase z₀ (-σ) ζ * conj (f ζ)) 2 (μD ρ) :=
    MemLp.of_bound (((contDiff_bukhgeimPhase z₀ (-σ)).continuous.mul
      hg.continuous).aestronglyMeasurable) Mf (Eventually.of_forall fun ζ => by
        rw [norm_mul, norm_bukhgeimPhase, one_mul, Complex.norm_conj]; exact hMf ζ)
  have hT := aestronglyMeasurable_cauchyT hm
  refine le_trans (le_of_eq ?_) h
  rw [he]
  exact eLpNorm_congr_norm_ae (Complex.continuous_conj.comp_aestronglyMeasurable hT) hT
    (Eventually.of_forall fun z => Complex.norm_conj _)

/-- **Interface for rung 3b**: Bukhgeim decay of the twisted Cauchy transform
`A_τ = ∂̄⁻¹ e^{-2iτψ}` of R2b on (the `L²` class of) a `C¹_c(D_ρ)` function, uniformly in `z₀`. -/
theorem exists_norm_twistedDbarInv_le (hρ : 0 < ρ) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ disc ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, 1 ≤ |τ| → ∀ z₀ : ℂ, ∀ y : Lp ℂ 2 (μD ρ), y =ᵐ[μD ρ] f →
      ‖twistedDbarInv ρ z₀ τ y‖ ≤ K * |τ| ^ (-(6 / 11 : ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := exists_eLpNorm_cauchyT_phase_le hρ hf hfc hfs
  refine ⟨K, hK0, fun τ hτ z₀ y hy => ?_⟩
  have h := hK (-τ) (by rwa [abs_neg]) z₀
  rw [abs_neg] at h
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq ?_) h)
  refine eLpNorm_congr_ae ((twistedDbarInv_ae_eq ρ z₀ τ y).trans
    (Eventually.of_forall fun z => ?_))
  simp only [cauchyT, kernelApply]
  refine integral_congr_ae ?_
  filter_upwards [hy] with ζ hζ
  rw [hζ, mul_assoc]

/-- **Interface for rung 3b**: Bukhgeim decay of `∂⁻¹ (e^{2iσψ} f)` for `f ∈ C¹_c(D_ρ)`,
uniformly in `z₀`. -/
theorem exists_norm_dInv_phase_le (hρ : 0 < ρ) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ disc ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 ≤ |σ| → ∀ z₀ : ℂ, ∀ y : Lp ℂ 2 (μD ρ),
      y =ᵐ[μD ρ] (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) →
      ‖dInv ρ y‖ ≤ K * |σ| ^ (-(6 / 11 : ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := exists_eLpNorm_conjCauchyT_phase_le hρ hf hfc hfs
  refine ⟨K, hK0, fun σ hσ z₀ y hy => ?_⟩
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq ?_) (hK σ hσ z₀))
  refine eLpNorm_congr_ae ((dInv_ae_eq ρ y).trans (Eventually.of_forall fun z => ?_))
  simp only [kernelApply]
  refine integral_congr_ae ?_
  filter_upwards [hy] with ζ hζ
  rw [hζ]

end Operators

end MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D

end
