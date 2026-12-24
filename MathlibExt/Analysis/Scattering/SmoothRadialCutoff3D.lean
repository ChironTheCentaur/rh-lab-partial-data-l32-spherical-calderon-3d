/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D
public import MathlibExt.Analysis.Scattering.CutoffTestIdentity3D

/-!
# Explicit `C^∞` radial shell cutoff in `ℝ³` with elementary derivative bounds

Part of Track AG rung `AG2` (elementary closed-form 3D stability constants), the 3D mirror of
`SmoothRadialCutoff2D` (rung `AF4a`).

The noisy 3D dual Runge cutoff `NoisyDualRunge3D.shellCutoff` was built from Mathlib's abstract
`ContDiffBump`, so its derivative suprema `shellM₁`, `shellM₂` had no closed-form bound. Here the
cutoff is `ψ ∘ u` with the explicit smooth transition `ψ = Real.smoothTransition` and the smooth
radial polynomial `u(x) = ((R + d)² - ‖x‖²) / δ`, `δ = (R + d)² - R² = d (2R + d)`, so `u ≥ 1` on
`‖x‖ ≤ R` and `u ≤ 0` on `‖x‖ ≥ R + d`. The one-dimensional bounds `|ψ'| ≤ 8 e⁴` and
`|ψ''| ≤ 352 e⁶` are reused from `SmoothRadialCutoff2D`. In `ℝ³`, `∇u = -2x/δ` and `Δu = -6/δ`, so

  `Δ (ψ ∘ u) = ψ''(u) · 4‖x‖²/δ² - ψ'(u) · 6/δ`,

the polynomial form of `f''(‖x‖) + (2/‖x‖) f'(‖x‖)` for the radial profile `f(r) = ψ(u)`.

## Main results

* `smoothRadialCutoff3D R d`: the real `C^∞` cutoff, `1` on `closedBall 0 R`, `0` on
  `R + d ≤ ‖x‖`, with values in `[0, 1]` (`contDiff_smoothRadialCutoff3D`,
  `smoothRadialCutoff3D_one_of_mem_closedBall`, `smoothRadialCutoff3D_zero_of_le_dist`).
* `smoothRadialCutoff3DC R d`: its complex-valued version.
* `elemShellM₁3D`, `elemShellM₂3D`: elementary closed-form bounds on `‖fderiv ℝ χ x‖` and
  `‖Δ χ x‖` for all `x : ℝ³` (`norm_fderiv_smoothRadialCutoff3DC_le`,
  `norm_laplacian_smoothRadialCutoff3DC_le`).
* `RadialCutoff3D`: a bundled pair `(R, d)` with a coercion to `ℝ³ → ℝ` and the `ContDiffBump`
  style API (`nonneg`, `le_one`, `contDiff`, `one_of_mem_closedBall`, `zero_of_le_dist`), so that it
  can replace a `ContDiffBump` with no change in downstream proofs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D

open MeasureTheory Filter Topology Metric Set Real
open scoped Laplacian RealInnerProductSpace
open MathlibExt.Analysis.Scattering.CutoffTestIdentity3D
open MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D

/-! ### The radial polynomial -/

section RadialPoly

/-- The denominator `δ = (R + d)² - R² = d (2R + d)` of the radial polynomial. -/
def radialDelta3D (R d : ℝ) : ℝ := d * (2 * R + d)

theorem radialDelta3D_pos {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) : 0 < radialDelta3D R d := by
  unfold radialDelta3D; positivity

theorem radialDelta3D_eq (R d : ℝ) : radialDelta3D R d = (R + d) ^ 2 - R ^ 2 := by
  unfold radialDelta3D; ring

/-- The smooth radial polynomial `u(x) = ((R + d)² - (x₀² + x₁² + x₂²)) / δ`:
`≥ 1` on `‖x‖ ≤ R` and `≤ 0` on `‖x‖ ≥ R + d`. -/
def radialPoly3D (R d : ℝ) (x : E3) : ℝ :=
  ((R + d) ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) / radialDelta3D R d

theorem norm_sq_eq_sum_coords3D (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

theorem radialPoly3D_eq (R d : ℝ) (x : E3) :
    radialPoly3D R d x = ((R + d) ^ 2 - ‖x‖ ^ 2) / radialDelta3D R d := by
  rw [radialPoly3D, norm_sq_eq_sum_coords3D]

theorem contDiff_radialPoly3D (R d : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radialPoly3D R d) := by
  unfold radialPoly3D
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (contDiff_const.sub (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2))).div_const _

theorem one_le_radialPoly3D {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) {x : E3} (hx : ‖x‖ ≤ R) :
    1 ≤ radialPoly3D R d x := by
  have hδ := radialDelta3D_pos hR hd
  rw [radialPoly3D_eq, one_le_div hδ, radialDelta3D_eq]
  nlinarith [norm_nonneg x]

theorem radialPoly3D_nonpos {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) {x : E3} (hx : R + d ≤ ‖x‖) :
    radialPoly3D R d x ≤ 0 := by
  have hδ := radialDelta3D_pos hR hd
  have hRd : 0 ≤ R + d := by linarith
  rw [radialPoly3D_eq]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x]) hδ.le

theorem radialPoly3D_neg {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) {x : E3} (hx : R + d < ‖x‖) :
    radialPoly3D R d x < 0 := by
  have hδ := radialDelta3D_pos hR hd
  have hRd : 0 ≤ R + d := by linarith
  rw [radialPoly3D_eq]
  exact div_neg_of_neg_of_pos (by nlinarith [norm_nonneg x]) hδ

end RadialPoly

/-! ### The explicit `C^∞` radial cutoff on `ℝ³` -/

section RadialCutoff

/-- **The explicit `C^∞` radial cutoff on `ℝ³`**: `ψ(u(x))`, equal to `1` on `closedBall 0 R` and
to `0` on `R + d ≤ ‖x‖`. -/
def smoothRadialCutoff3D (R d : ℝ) (x : E3) : ℝ :=
  Real.smoothTransition (radialPoly3D R d x)

/-- The complex-valued version of `smoothRadialCutoff3D`. -/
def smoothRadialCutoff3DC (R d : ℝ) (x : E3) : ℂ :=
  ((smoothRadialCutoff3D R d x : ℝ) : ℂ)

/-- Elementary closed-form upper bound for `‖fderiv ℝ (smoothRadialCutoff3DC R d) x‖`. -/
def elemShellM₁3D (R d : ℝ) : ℝ :=
  8 * Real.exp 4 * (2 * (R + d) / radialDelta3D R d)

/-- Elementary closed-form upper bound for `‖Δ (smoothRadialCutoff3DC R d) x‖`. -/
def elemShellM₂3D (R d : ℝ) : ℝ :=
  352 * Real.exp 6 * (4 * (R + d) ^ 2 / radialDelta3D R d ^ 2) +
    8 * Real.exp 4 * (6 / radialDelta3D R d)

theorem elemShellM₁3D_nonneg {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) : 0 ≤ elemShellM₁3D R d := by
  have hδ := radialDelta3D_pos hR hd
  have hRd : 0 ≤ R + d := by linarith
  unfold elemShellM₁3D; positivity

theorem elemShellM₂3D_nonneg {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) : 0 ≤ elemShellM₂3D R d := by
  have hδ := radialDelta3D_pos hR hd
  unfold elemShellM₂3D; positivity

theorem contDiff_smoothRadialCutoff3D (R d : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothRadialCutoff3D R d) :=
  Real.smoothTransition.contDiff.comp (contDiff_radialPoly3D R d)

theorem contDiff_smoothRadialCutoff3DC (R d : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothRadialCutoff3DC R d) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_smoothRadialCutoff3D R d)

theorem smoothRadialCutoff3D_nonneg (R d : ℝ) (x : E3) : 0 ≤ smoothRadialCutoff3D R d x :=
  Real.smoothTransition.nonneg _

theorem smoothRadialCutoff3D_le_one (R d : ℝ) (x : E3) : smoothRadialCutoff3D R d x ≤ 1 :=
  Real.smoothTransition.le_one _

theorem smoothRadialCutoff3D_one_of_mem_closedBall {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) {x : E3}
    (hx : x ∈ closedBall (0 : E3) R) : smoothRadialCutoff3D R d x = 1 := by
  rw [mem_closedBall_zero_iff] at hx
  rw [smoothRadialCutoff3D, Real.smoothTransition.one_of_one_le (one_le_radialPoly3D hR hd hx)]

theorem smoothRadialCutoff3D_zero_of_le_dist {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) {x : E3}
    (hx : R + d ≤ dist x 0) : smoothRadialCutoff3D R d x = 0 := by
  rw [dist_zero_right] at hx
  rw [smoothRadialCutoff3D, Real.smoothTransition.zero_of_nonpos (radialPoly3D_nonpos hR hd hx)]

theorem norm_smoothRadialCutoff3DC_le (R d : ℝ) (x : E3) : ‖smoothRadialCutoff3DC R d x‖ ≤ 1 := by
  rw [smoothRadialCutoff3DC, Complex.norm_real,
    Real.norm_of_nonneg (smoothRadialCutoff3D_nonneg R d x)]
  exact smoothRadialCutoff3D_le_one R d x

theorem hasCompactSupport_smoothRadialCutoff3DC {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) :
    HasCompactSupport (smoothRadialCutoff3DC R d) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) (R + d)) fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [smoothRadialCutoff3DC,
      smoothRadialCutoff3D_zero_of_le_dist hR hd (by rw [dist_zero_right]; exact hx.le),
      Complex.ofReal_zero]

/-- Fréchet derivative of the radial polynomial `radialPoly3D R d`. -/
theorem hasFDerivAt_radialPoly3D (R d : ℝ) (x : E3) :
    HasFDerivAt (radialPoly3D R d) ((-(2 / radialDelta3D R d)) • innerSL ℝ x) x := by
  have h0 : HasFDerivAt (fun y : E3 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E3 => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E3 => y 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hsq : HasFDerivAt (fun y : E3 => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    convert ((h0.pow 2).fun_add (h1.pow 2)).fun_add (h2.pow 2) using 1
    ext v
    simp only [add_apply, smul_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, star_trivial,
      smul_eq_mul]
    change 2 * (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) =
      2 • x 0 ^ (2 - 1) * v 0 + 2 • x 1 ^ (2 - 1) * v 1 + 2 • x 2 ^ (2 - 1) * v 2
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hpoly : radialPoly3D R d =
      fun y => (radialDelta3D R d)⁻¹ * ((R + d) ^ 2 - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) := by
    funext y; rw [radialPoly3D, div_eq_inv_mul]
  rw [hpoly]
  have hsub := (hasFDerivAt_const ((R + d) ^ 2) x).fun_sub hsq
  convert hsub.const_mul (radialDelta3D R d)⁻¹ using 1
  ext v
  simp only [smul_apply, zero_sub, neg_apply, innerSL_apply_apply, smul_eq_mul]
  ring

theorem fderiv_radialPoly3D_apply (R d : ℝ) (x v : E3) :
    fderiv ℝ (radialPoly3D R d) x v = -(2 / radialDelta3D R d) * ⟪x, v⟫ := by
  rw [(hasFDerivAt_radialPoly3D R d x).fderiv]
  simp [innerSL_apply_apply]

theorem norm_fderiv_radialPoly3D_le {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) (x : E3) :
    ‖fderiv ℝ (radialPoly3D R d) x‖ ≤ 2 * ‖x‖ / radialDelta3D R d := by
  have hδ := radialDelta3D_pos hR hd
  rw [(hasFDerivAt_radialPoly3D R d x).fderiv, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity : 0 < 2 / radialDelta3D R d), innerSL_apply_norm]
  ring_nf; exact le_rfl

theorem hasFDerivAt_smoothRadialCutoff3D (R d : ℝ) (x : E3) :
    HasFDerivAt (smoothRadialCutoff3D R d)
      (deriv Real.smoothTransition (radialPoly3D R d x) • fderiv ℝ (radialPoly3D R d) x) x := by
  have hψ : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (radialPoly3D R d x)) (radialPoly3D R d x) :=
    (hasDerivAt_smoothTransition _).deriv ▸ hasDerivAt_smoothTransition _
  have hu : HasFDerivAt (radialPoly3D R d) (fderiv ℝ (radialPoly3D R d) x) x :=
    (hasFDerivAt_radialPoly3D R d x).fderiv ▸ hasFDerivAt_radialPoly3D R d x
  exact hψ.comp_hasFDerivAt x hu

theorem fderiv_smoothRadialCutoff3DC_eq (R d : ℝ) (x : E3) :
    fderiv ℝ (smoothRadialCutoff3DC R d) x =
      Complex.ofRealCLM.comp (fderiv ℝ (smoothRadialCutoff3D R d) x) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_smoothRadialCutoff3D R d x)
  rw [(hasFDerivAt_smoothRadialCutoff3D R d x).fderiv]
  exact h.fderiv

/-- **Elementary first-derivative bound** for the explicit 3D cutoff:
`‖fderiv ℝ (smoothRadialCutoff3DC R d) x‖ ≤ elemShellM₁3D R d` for all `x : ℝ³`. -/
theorem norm_fderiv_smoothRadialCutoff3DC_le {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) (x : E3) :
    ‖fderiv ℝ (smoothRadialCutoff3DC R d) x‖ ≤ elemShellM₁3D R d := by
  have hδ := radialDelta3D_pos hR hd
  rw [fderiv_smoothRadialCutoff3DC_eq]
  have h1 : ‖Complex.ofRealCLM.comp (fderiv ℝ (smoothRadialCutoff3D R d) x)‖ ≤
      ‖fderiv ℝ (smoothRadialCutoff3D R d) x‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
      rw [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
      exact (fderiv ℝ (smoothRadialCutoff3D R d) x).le_opNorm v
  refine h1.trans ?_
  rw [(hasFDerivAt_smoothRadialCutoff3D R d x).fderiv, norm_smul, Real.norm_eq_abs]
  by_cases hx : R + d < ‖x‖
  · rw [deriv_smoothTransition_eq_zero_of_neg (radialPoly3D_neg hR hd hx), abs_zero, zero_mul]
    exact elemShellM₁3D_nonneg hR hd
  · push Not at hx
    have hψ := abs_deriv_smoothTransition_le (radialPoly3D R d x)
    have hu : ‖fderiv ℝ (radialPoly3D R d) x‖ ≤ 2 * (R + d) / radialDelta3D R d :=
      (norm_fderiv_radialPoly3D_le hR hd x).trans (by gcongr)
    have hRd : 0 ≤ R + d := by linarith
    unfold elemShellM₁3D
    exact mul_le_mul hψ hu (norm_nonneg _) (by positivity)

/-- Exact Laplacian formula for the explicit 3D cutoff:
`Δ χ = ψ''(u) · 4‖x‖²/δ² - ψ'(u) · 6/δ`. -/
theorem laplacian_smoothRadialCutoff3DC_eq (R d : ℝ) (x : E3) :
    Δ (smoothRadialCutoff3DC R d) x =
      (((deriv (deriv Real.smoothTransition) (radialPoly3D R d x) *
          (4 * ‖x‖ ^ 2 / radialDelta3D R d ^ 2) -
        deriv Real.smoothTransition (radialPoly3D R d x) * (6 / radialDelta3D R d)) : ℝ) : ℂ) := by
  have h2 : ContDiff ℝ 2 (smoothRadialCutoff3DC R d) :=
    (contDiff_smoothRadialCutoff3DC R d).of_le (by simp)
  rw [laplacian_eq_sum_fderiv_apply h2 x, Fin.sum_univ_three]
  have hinner_e3 : ∀ (y : E3) (i : Fin 3), ⟪y, e3 i⟫ = y i := by
    intro y i
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    fin_cases i <;> simp [e3, EuclideanSpace.basisFun_apply]
  have hcoord : ∀ i : Fin 3,
      (fun y : E3 => fderiv ℝ (smoothRadialCutoff3DC R d) y (e3 i)) =
        fun y : E3 =>
          ((deriv Real.smoothTransition (radialPoly3D R d y) *
            (-(2 / radialDelta3D R d) * y i) : ℝ) : ℂ) := by
    intro i
    funext y
    rw [fderiv_smoothRadialCutoff3DC_eq, ContinuousLinearMap.comp_apply,
      (hasFDerivAt_smoothRadialCutoff3D R d y).fderiv, smul_apply,
      fderiv_radialPoly3D_apply, Complex.ofRealCLM_apply, smul_eq_mul, hinner_e3]
  have hpartial : ∀ i : Fin 3,
      fderiv ℝ (fun y : E3 => fderiv ℝ (smoothRadialCutoff3DC R d) y (e3 i)) x (e3 i) =
        (((deriv (deriv Real.smoothTransition) (radialPoly3D R d x) *
            ((2 / radialDelta3D R d) ^ 2 * x i ^ 2) -
          deriv Real.smoothTransition (radialPoly3D R d x) * (2 / radialDelta3D R d)) : ℝ) :
            ℂ) := by
    intro i
    rw [hcoord i]
    have hu : HasFDerivAt (radialPoly3D R d) (fderiv ℝ (radialPoly3D R d) x) x :=
      (hasFDerivAt_radialPoly3D R d x).fderiv ▸ hasFDerivAt_radialPoly3D R d x
    have hψ' : HasDerivAt (deriv Real.smoothTransition)
        (deriv (deriv Real.smoothTransition) (radialPoly3D R d x)) (radialPoly3D R d x) :=
      (hasDerivAt_deriv_smoothTransition _).deriv ▸ hasDerivAt_deriv_smoothTransition _
    have hA : HasFDerivAt (fun y : E3 => deriv Real.smoothTransition (radialPoly3D R d y))
        (deriv (deriv Real.smoothTransition) (radialPoly3D R d x) •
          fderiv ℝ (radialPoly3D R d) x) x :=
      hψ'.comp_hasFDerivAt x hu
    have hB : HasFDerivAt (fun y : E3 => -(2 / radialDelta3D R d) * y i)
        ((-(2 / radialDelta3D R d)) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul _
    have hR := hA.fun_mul hB
    have hC : HasFDerivAt
        (fun y : E3 =>
          ((deriv Real.smoothTransition (radialPoly3D R d y) *
            (-(2 / radialDelta3D R d) * y i) : ℝ) : ℂ)) _ x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hR
    rw [hC.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    simp only [add_apply, smul_apply, fderiv_radialPoly3D_apply, smul_eq_mul, hinner_e3]
    change (((deriv Real.smoothTransition (radialPoly3D R d x) *
        (-(2 / radialDelta3D R d) * e3 i i) +
      -(2 / radialDelta3D R d) * x i *
        (deriv (deriv Real.smoothTransition) (radialPoly3D R d x) *
          (-(2 / radialDelta3D R d) * x i))) : ℝ) : ℂ) = _
    have hproj : e3 i i = 1 := by
      simp [e3, EuclideanSpace.basisFun_apply]
    rw [hproj]
    congr 1
    ring
  rw [hpartial 0, hpartial 1, hpartial 2, ← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 1
  rw [norm_sq_eq_sum_coords3D]
  ring

/-- **Elementary Laplacian bound** for the explicit 3D cutoff:
`‖Δ (smoothRadialCutoff3DC R d) x‖ ≤ elemShellM₂3D R d` for all `x : ℝ³`. -/
theorem norm_laplacian_smoothRadialCutoff3DC_le {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) (x : E3) :
    ‖Δ (smoothRadialCutoff3DC R d) x‖ ≤ elemShellM₂3D R d := by
  have hδ := radialDelta3D_pos hR hd
  rw [laplacian_smoothRadialCutoff3DC_eq, Complex.norm_real, Real.norm_eq_abs]
  by_cases hx : R + d < ‖x‖
  · have hu := radialPoly3D_neg hR hd hx
    rw [deriv_smoothTransition_eq_zero_of_neg hu,
      deriv_deriv_smoothTransition_eq_zero_of_neg hu]
    simp only [zero_mul, sub_self, abs_zero]
    exact elemShellM₂3D_nonneg hR hd
  · push Not at hx
    have h1 := abs_deriv_smoothTransition_le (radialPoly3D R d x)
    have h2 := abs_deriv_deriv_smoothTransition_le (radialPoly3D R d x)
    have hnx : ‖x‖ ^ 2 ≤ (R + d) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    have hterm1 : |deriv (deriv Real.smoothTransition) (radialPoly3D R d x) *
        (4 * ‖x‖ ^ 2 / radialDelta3D R d ^ 2)| ≤
        352 * Real.exp 6 * (4 * (R + d) ^ 2 / radialDelta3D R d ^ 2) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 4 * ‖x‖ ^ 2 / radialDelta3D R d ^ 2 by positivity)]
      exact mul_le_mul h2 (by gcongr) (by positivity) (by positivity)
    have hterm2 : |deriv Real.smoothTransition (radialPoly3D R d x) * (6 / radialDelta3D R d)| ≤
        8 * Real.exp 4 * (6 / radialDelta3D R d) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 6 / radialDelta3D R d by positivity)]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    refine (abs_sub _ _).trans ?_
    unfold elemShellM₂3D
    linarith

end RadialCutoff

/-! ### A bundled cutoff with the `ContDiffBump` API -/

section Bundled

/-- A bundled explicit radial cutoff: the pair `(R, d)` with `0 ≤ R`, `0 < d`. Its coercion to a
function is `smoothRadialCutoff3D R d`, and it carries the `ContDiffBump`-style API, so it is a
drop-in replacement for a `ContDiffBump (0 : ℝ³)` with `rIn = R`, `rOut = R + d`. -/
structure RadialCutoff3D where
  /-- The radius of the ball on which the cutoff is `1`. -/
  R : ℝ
  /-- The width of the transition shell `R ≤ ‖x‖ ≤ R + d`. -/
  d : ℝ
  R_nonneg : 0 ≤ R
  d_pos : 0 < d

namespace RadialCutoff3D

/-- The cutoff as a function `ℝ³ → ℝ`. -/
@[coe] def toFun (f : RadialCutoff3D) : E3 → ℝ := smoothRadialCutoff3D f.R f.d

instance : CoeFun RadialCutoff3D fun _ => E3 → ℝ := ⟨toFun⟩

variable (f : RadialCutoff3D) {x : E3}

theorem coe_eq : (f : E3 → ℝ) = smoothRadialCutoff3D f.R f.d := rfl

theorem nonneg : 0 ≤ f x := smoothRadialCutoff3D_nonneg f.R f.d x

theorem le_one : f x ≤ 1 := smoothRadialCutoff3D_le_one f.R f.d x

protected theorem contDiff : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_smoothRadialCutoff3D f.R f.d

theorem one_of_mem_closedBall (hx : x ∈ closedBall (0 : E3) f.R) : f x = 1 :=
  smoothRadialCutoff3D_one_of_mem_closedBall f.R_nonneg f.d_pos hx

theorem zero_of_le_dist (hx : f.R + f.d ≤ dist x 0) : f x = 0 :=
  smoothRadialCutoff3D_zero_of_le_dist f.R_nonneg f.d_pos hx

end RadialCutoff3D

end Bundled

end MathlibExt.Analysis.Scattering.SmoothRadialCutoff3D
