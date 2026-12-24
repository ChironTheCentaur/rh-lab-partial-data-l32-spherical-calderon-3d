/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ElementaryConstants2D
public import MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D
public import MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D
public import MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent

/-!
# Wiring the elementary 2D constants into reconstruction, optimality and Sobolev scaling (AG1)

`ElementaryConstants2D` (AF4a) proves closed-form bounds
`elemNoiseLevel2D k ρ M ≤ explicitNoiseLevel2D hk hρ M`,
`explicitStabilityConst2D hk hρ L M ≤ elemStabilityConst2D k ρ L M` and the open-arc analogues
`elemArcNoiseLevel2D_le`, `arcStabilityConst2D_le_elem`. AF4a builds the elementary constants
from rational arithmetic, `π`, `√`, `exp`, `log`, `max`, `min`, `|·|` and real powers only. This
file substitutes them into the three downstream 2D modules. No existing file is changed.

## Main results

* **Data-only reconstruction** (`NoisyDataReconstruction2D`, #873):
  `integral_norm_sq_recon2D_sub_le_elementary` and
  `integral_norm_sq_recon2DArcs_sub_le_elementary` bound
  `∫ |recon2D δ A - η|²` by `elemStabilityConst2D k ρ (2L) (2M) · (log (3δ)⁻¹)^{-1/22}`
  (open arcs: `elemArcStabilityConst2D`) when `3δ ≤ elemNoiseLevel2D k ρ (2M)`
  (open arcs: `3δ ≤ elemArcNoiseLevel2D k ρ (2M) ε ε'`). The same bounds hold for the
  `L²(D_ρ)` distance of the `contrastLp` classes (`norm_contrastLp_recon2D_sub_sq_le_elementary`,
  `norm_contrastLp_recon2DArcs_sub_sq_le_elementary`). The rates `elemReconRate2D` and
  `elemArcReconRate2D` tend to `0` as `δ → 0⁺` (`tendsto_elemReconRate2D`,
  `tendsto_elemArcReconRate2D`).
* **Nonlinear Mandache optimality** (`MandacheNonlinearOptimality2D`, #876):
  `logType_sharp2D_elementary` has the statement of `logType_sharp2D`, with
  `elemStabilityConst2D` and `elemNoiseLevel2D` in the upper bound.
  `logType_sharp2D_arcs_elementary` is the open-arc form. Its upper bound is the elementary
  open-arc rate. Its lower bound is the squared full-aperture Mandache pair
  (`mandache2D_log_lower_bound_sq`), restricted to the arcs.
* **Sobolev scaling** (`SobolevScalingStabilityExponent`, #881): the elementary forms of
  `integral_norm_sq_sub_le_full2D`, `sqrt_integral_norm_sq_sub_le_full2D`,
  `integral_weighted_fourier_sub_le_full2D`, `sobolevLogStabilityBound_full2D` and their
  open-arc counterparts (suffix `_elementary`).

## Scope

* Only the constants and noise levels change. Each exponent stays as it is upstream: the
  Bukhgeim exponent `1/22` for `∫ |η₁ - η₂|²` (`2 θ_2D`), `1/44` for the `L²` norm (`θ_2D`), and
  `2 θ_2D (1 - s/α)` for the `Ḣ^s` seminorm.
* `recon2D` and `recon2DArcs` are used unchanged. They still need strict interior support
  `ρ₀ < ρ`, and their candidates lie in the class with constants `(2L, 2M)`. The grid width still
  contains the forward constant `fwdConst`, which contains `greenL2Mass` (a lintegral). It fixes
  the net but does not enter the rate or the noise level.
* `NoisyDataReconstruction2D`'s docstring names `norm_contrastLp_recon2D_sub_sq_le`, but that
  file declares no such theorem. The elementary versions here come from
  `norm_contrastLp_sub_sq_eq` and `isLipc_recon2D` / `isLipc_recon2DArcs` (proved here).
* The Mandache lower-bound constants `mandacheConst2D`, `mandacheC₄` and `mandacheNoise2D` are
  unchanged AF5a closed forms. They go through `entropyLogConst`, `expDecayCoverConst` and
  `explicitResolventBound2D`; they are not replaced by elementary constants. The covering still
  uses Taylor (monomial) modes. The exponents still differ: the lower bound has `-5/2` for the
  `L²` norm, the upper bound `-1/44`. Only the logarithmic type is shown optimal.
* The open-arc lower bound in `logType_sharp2D_arcs_elementary` is the full-aperture pair.
  Restricting to arcs only shrinks the data distance, so the pair is not arc-specific.
* The Sobolev bounds keep the interpolation term `(2 S_H)²`. In
  `sobolevLogStabilityBound_arcs2D_elementary` the noise level is `elemArcNoiseLevel2D` itself.
  It is below `1` (`elemArcNoiseLevel2D_lt_one`), so the upstream `min … (1/2)` is not needed.
* The names follow the upstream theorems: the Sobolev squared-norm and `L²`-norm bounds are
  `integral_norm_sq_sub_le_full2D` and `sqrt_integral_norm_sq_sub_le_full2D` upstream, so their
  elementary forms here are `integral_norm_sq_sub_le_full2D_elementary` and
  `sqrt_integral_norm_sq_sub_le_full2D_elementary`.
* All results depend on the standard axioms `propext`, `Classical.choice`, `Quot.sound` only.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped RealInnerProductSpace ENNReal NNReal ComplexConjugate
open MeasureTheory Filter Topology Set Metric FourierTransform
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D
open MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability
open MathlibExt.Analysis.Scattering.ElementaryConstants2D
open MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D
open MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D
open MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent

namespace MathlibExt.Analysis.Scattering.ElementaryWiring2D

/-! ### Section 1: the elementary constants at `(2L, 2M)` and below `1` -/

section Constants

/-- The elementary noise level at `2M` is below the explicit one. -/
theorem elemNoiseLevel2D_two_mul_le {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (M : ℝ≥0) :
    elemNoiseLevel2D k ρ (2 * M) ≤ explicitNoiseLevel2D hk hρ (2 * M) := by
  have h := elemNoiseLevel2D_le_explicit hk hρ (2 * M)
  push_cast at h
  exact h

/-- The explicit stability constant at `(2L, 2M)` is below the elementary one. -/
theorem explicitStabilityConst2D_two_mul_le_elem {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (L M : ℝ≥0) :
    explicitStabilityConst2D hk hρ (2 * L) (2 * M) ≤ elemStabilityConst2D k ρ (2 * L) (2 * M) := by
  have h := explicitStabilityConst2D_le_elem hk hρ (2 * L) (2 * M)
  push_cast at h
  exact h

/-- The elementary open-arc noise level at `2M` is below the explicit one. -/
theorem elemArcNoiseLevel2D_two_mul_le {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (M : ℝ≥0)
    {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    elemArcNoiseLevel2D k ρ (2 * M) ε ε' ≤ arcNoiseLevel2D hk hρ (2 * M) ε ε' := by
  have h := elemArcNoiseLevel2D_le hk hρ (2 * M) hε hε'
  push_cast at h
  exact h

/-- The explicit open-arc stability constant at `(2L, 2M)` is below the elementary one. -/
theorem arcStabilityConst2D_two_mul_le_elem {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0)
    {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    arcStabilityConst2D hk hρ (2 * L) (2 * M) ε ε' ≤
      elemArcStabilityConst2D k ρ (2 * L) (2 * M) ε ε' := by
  have h := arcStabilityConst2D_le_elem hk hρ (2 * L) (2 * M) hε hε'
  push_cast at h
  exact h

/-- The elementary open-arc noise level is below `1`. -/
theorem elemArcNoiseLevel2D_lt_one {k ρ M : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hM : 0 ≤ M)
    {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') : elemArcNoiseLevel2D k ρ M ε ε' < 1 :=
  (elemArcNoiseLevel2D_le hk hρ ⟨M, hM⟩ hε hε').trans_lt
    (arcNoiseLevel2D_lt_one' hk hρ ⟨M, hM⟩ ε ε')

end Constants

/-! ### Section 2: data-only noisy reconstruction with elementary constants -/

section Recon

/-- The elementary full-aperture reconstruction rate
`elemStabilityConst2D k ρ (2L) (2M) · (log (3δ)⁻¹)^{-1/22}`. -/
def elemReconRate2D (k ρ L M δ : ℝ) : ℝ :=
  elemStabilityConst2D k ρ (2 * L) (2 * M) * (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ))

/-- The elementary open-arc reconstruction rate
`elemArcStabilityConst2D k ρ (2L) (2M) ε ε' · (log (3δ)⁻¹)^{-1/22}`. -/
def elemArcReconRate2D (k ρ L M ε ε' δ : ℝ) : ℝ :=
  elemArcStabilityConst2D k ρ (2 * L) (2 * M) ε ε' * (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ))

/-- The elementary full-aperture rate tends to `0` as `δ → 0⁺`. -/
theorem tendsto_elemReconRate2D (k ρ L M : ℝ) :
    Tendsto (elemReconRate2D k ρ L M) (𝓝[>] 0) (𝓝 0) :=
  tendsto_reconRate (elemStabilityConst2D k ρ (2 * L) (2 * M))

/-- The elementary open-arc rate tends to `0` as `δ → 0⁺`. -/
theorem tendsto_elemArcReconRate2D (k ρ L M ε ε' : ℝ) :
    Tendsto (elemArcReconRate2D k ρ L M ε ε') (𝓝[>] 0) (𝓝 0) :=
  tendsto_reconRate (elemArcStabilityConst2D k ρ (2 * L) (2 * M) ε ε')

/-- The full-aperture reconstruction is Lipschitz with compact support in `D_ρ`. -/
theorem isLipc_recon2D {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0)
    (δ : ℝ) (A : R2 → R2 → ℂ) : IsLipc ρ (recon2D hk hρ ρ₀ L M δ A) := by
  unfold recon2D
  split
  · exact isLipc_candOfNat hρ₀ _
  · exact isLipc_zero ρ

/-- The open-arc reconstruction is Lipschitz with compact support in `D_ρ`. -/
theorem isLipc_recon2DArcs {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0)
    (p p' : R2) (ε ε' δ : ℝ) (A : R2 → R2 → ℂ) :
    IsLipc ρ (recon2DArcs hk hρ ρ₀ L M p p' ε ε' δ A) := by
  unfold recon2DArcs
  split
  · exact isLipc_candOfNat hρ₀ _
  · exact isLipc_zero ρ

/-- **Data-only noisy reconstruction (full aperture), elementary constants.** Let `0 < ρ₀ < ρ`
and let `η` be Lipschitz `L`, `|η| ≤ M`, passive, compactly supported in `D_{ρ₀}`. If the data
`A` are within `δ > 0` of the far field of `η` on `S¹ × S¹` and `3δ ≤ elemNoiseLevel2D k ρ (2M)`,
then `∫ |recon2D δ A - η|² ≤ elemStabilityConst2D k ρ (2L) (2M) · (log (3δ)⁻¹)^{-1/22}`. -/
theorem integral_norm_sq_recon2D_sub_le_elementary {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {η : ℂ → ℂ} (hη : IsLipc ρ₀ η) (hL : LipschitzWith L η)
    (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) {δ : ℝ} (hδ : 0 < δ)
    (hlevel : 3 * δ ≤ elemNoiseLevel2D k ρ (2 * M)) {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ∫ z, ‖recon2D hk hρ ρ₀ L M δ A z - η z‖ ^ 2 ≤
      elemStabilityConst2D k ρ (2 * L) (2 * M) * (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have hmain := integral_norm_sq_recon2D_sub_le hk hρ hρ₀ L M hη hL hM hp hδ
    (hlevel.trans (elemNoiseLevel2D_two_mul_le hk hρ M)) hA
  have h1 : 3 * δ < 1 := hlevel.trans_lt (elemNoiseLevel2D_lt_one _ _ _)
  have hlog : 0 ≤ Real.log (3 * δ)⁻¹ := (log_inv_pos_of_lt_one (by positivity) h1).le
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (explicitStabilityConst2D_two_mul_le_elem hk hρ L M) (Real.rpow_nonneg hlog _))

/-- **Data-only noisy reconstruction from two open arcs, elementary constants.** As
`integral_norm_sq_recon2D_sub_le_elementary`, with data known only for `θ` in `{|θ - p| < ε}`
and `θ'` in `{|θ' - p'| < ε'}`, `3δ ≤ elemArcNoiseLevel2D k ρ (2M) ε ε'`, and constant
`elemArcStabilityConst2D k ρ (2L) (2M) ε ε'`. -/
theorem integral_norm_sq_recon2DArcs_sub_le_elementary {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {η : ℂ → ℂ} (hη : IsLipc ρ₀ η) (hL : LipschitzWith L η)
    (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) {p p' : R2} (hpn : ‖p‖ = 1)
    (hpn' : ‖p'‖ = 1) {ε ε' δ : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ)
    (hlevel : 3 * δ ≤ elemArcNoiseLevel2D k ρ (2 * M) ε ε') {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ∫ z, ‖recon2DArcs hk hρ ρ₀ L M p p' ε ε' δ A z - η z‖ ^ 2 ≤
      elemArcStabilityConst2D k ρ (2 * L) (2 * M) ε ε' *
        (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have hmain := integral_norm_sq_recon2DArcs_sub_le hk hρ hρ₀ L M hη hL hM hp hpn hpn' hε hε'
    hδ (hlevel.trans (elemArcNoiseLevel2D_two_mul_le hk hρ M hε hε')) hA
  have h1 : 3 * δ < 1 :=
    hlevel.trans_lt (elemArcNoiseLevel2D_lt_one hk hρ (by positivity) hε hε')
  have hlog : 0 ≤ Real.log (3 * δ)⁻¹ := (log_inv_pos_of_lt_one (by positivity) h1).le
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (arcStabilityConst2D_two_mul_le_elem hk hρ L M hε hε') (Real.rpow_nonneg hlog _))

/-- **The reconstruction error in `L²(D_ρ)` (full aperture), elementary constants.** -/
theorem norm_contrastLp_recon2D_sub_sq_le_elementary {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {η : ℂ → ℂ} (hη : IsLipc ρ₀ η) (hL : LipschitzWith L η)
    (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) {δ : ℝ} (hδ : 0 < δ)
    (hlevel : 3 * δ ≤ elemNoiseLevel2D k ρ (2 * M)) {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ‖contrastLp ρ (recon2D hk hρ ρ₀ L M δ A) - contrastLp ρ η‖ ^ 2 ≤
      elemStabilityConst2D k ρ (2 * L) (2 * M) * (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have hηρ : IsLipc ρ η :=
    ⟨hη.lipschitz, hη.hasCompactSupport, hη.tsupport_subset.trans (ball_subset_ball hρ₀.le)⟩
  rw [norm_contrastLp_sub_sq_eq (isBddc_of_isLipc (isLipc_recon2D hk hρ hρ₀ L M δ A))
    (isBddc_of_isLipc hηρ)]
  exact integral_norm_sq_recon2D_sub_le_elementary hk hρ hρ₀ L M hη hL hM hp hδ hlevel hA

/-- **The reconstruction error in `L²(D_ρ)` (two open arcs), elementary constants.** -/
theorem norm_contrastLp_recon2DArcs_sub_sq_le_elementary {k ρ ρ₀ : ℝ} (hk : 0 < k)
    (hρ : 0 < ρ) (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {η : ℂ → ℂ} (hη : IsLipc ρ₀ η)
    (hL : LipschitzWith L η) (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) {p p' : R2}
    (hpn : ‖p‖ = 1) (hpn' : ‖p'‖ = 1) {ε ε' δ : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ)
    (hlevel : 3 * δ ≤ elemArcNoiseLevel2D k ρ (2 * M) ε ε') {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ‖contrastLp ρ (recon2DArcs hk hρ ρ₀ L M p p' ε ε' δ A) - contrastLp ρ η‖ ^ 2 ≤
      elemArcStabilityConst2D k ρ (2 * L) (2 * M) ε ε' *
        (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have hηρ : IsLipc ρ η :=
    ⟨hη.lipschitz, hη.hasCompactSupport, hη.tsupport_subset.trans (ball_subset_ball hρ₀.le)⟩
  rw [norm_contrastLp_sub_sq_eq
    (isBddc_of_isLipc (isLipc_recon2DArcs hk hρ hρ₀ L M p p' ε ε' δ A)) (isBddc_of_isLipc hηρ)]
  exact integral_norm_sq_recon2DArcs_sub_le_elementary hk hρ hρ₀ L M hη hL hM hp hpn hpn' hε
    hε' hδ hlevel hA

end Recon

/-! ### Section 3: nonlinear Mandache optimality with elementary upper constants -/

section Mandache

/-- **Logarithmic stability is sharp in type (2D, full aperture), elementary upper constants.**
The statement of `logType_sharp2D`, with `elemStabilityConst2D k ρ L M` and
`elemNoiseLevel2D k ρ M` in the upper bound. The lower-bound constants `mandacheConst2D`,
`mandacheC₄` and `mandacheNoise2D` are unchanged. -/
theorem logType_sharp2D_elementary {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0)
    (hL : 0 < L) (hM : 0 < M) {δ : ℝ} (hδ0 : 0 < δ) (hδ₁ : δ ≤ mandacheNoise2D k hρ M)
    (hδ₂ : δ ≤ elemNoiseLevel2D k ρ M) :
    (∀ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ → InClass ρ L M η₂ →
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) →
      ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
        elemStabilityConst2D k ρ L M * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ))) ∧
    ∃ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ ∧ InClass ρ L M η₂ ∧
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) ∧
      (mandacheConst2D k hρ L M * (Real.log (mandacheC₄ k hρ M / δ)) ^ (-(5 / 2 : ℝ))) ^ 2 ≤
        ∫ z, ‖η₁ z - η₂ z‖ ^ 2 :=
  ⟨fun _ _ h₁ h₂ hd => integral_norm_sq_sub_le_log_rate_elementary hk hρ L M h₁.lipc h₂.lipc
      h₁.lip h₂.lip h₁.bound h₂.bound h₁.passive h₂.passive hδ0 hδ₂ hd,
    mandache2D_log_lower_bound_sq hk hρ L M hL hM hδ0 hδ₁⟩

/-- **Logarithmic stability is sharp in type (2D, open arcs), elementary upper constants.**
For incidence in `{|θ - p| < ε}` and observation in `{|θ' - p'| < ε'}`: every two class
contrasts whose far fields differ by `≤ δ` on the arcs satisfy
`∫ |η₁ - η₂|² ≤ elemArcStabilityConst2D k ρ L M ε ε' · (log 1/δ)^{-1/22}`, and two class
contrasts with arc data `≤ δ` apart satisfy `∫ |η₁ - η₂|² ≥ (c (log (C₄/δ))^{-5/2})²`. The
lower-bound pair is the full-aperture pair of `mandache2D_log_lower_bound_sq`. -/
theorem logType_sharp2D_arcs_elementary {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0)
    (hL : 0 < L) (hM : 0 < M) {p p' : R2} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' δ : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (hδ0 : 0 < δ) (hδ₁ : δ ≤ mandacheNoise2D k hρ M)
    (hδ₂ : δ ≤ elemArcNoiseLevel2D k ρ M ε ε') :
    (∀ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ → InClass ρ L M η₂ →
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) →
      ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
        elemArcStabilityConst2D k ρ L M ε ε' * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ))) ∧
    ∃ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ ∧ InClass ρ L M η₂ ∧
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) ∧
      (mandacheConst2D k hρ L M * (Real.log (mandacheC₄ k hρ M / δ)) ^ (-(5 / 2 : ℝ))) ^ 2 ≤
        ∫ z, ‖η₁ z - η₂ z‖ ^ 2 := by
  refine ⟨fun _ _ h₁ h₂ hd => integral_norm_sq_sub_le_log_of_arcs_elementary hk hρ L M h₁.lipc
      h₂.lipc h₁.lip h₂.lip h₁.bound h₂.bound h₁.passive h₂.passive hp hp' hε hε' hδ0 hδ₂ hd, ?_⟩
  obtain ⟨η₁, η₂, h₁, h₂, hd, hs⟩ := mandache2D_log_lower_bound_sq hk hρ L M hL hM hδ0 hδ₁
  exact ⟨η₁, η₂, h₁, h₂, fun θ θ' hθ hθ' _ _ => hd θ θ' hθ hθ', hs⟩

end Mandache

/-! ### Section 4: Sobolev-scaling stability bounds with elementary constants -/

section Sobolev

variable {k ρ : ℝ} {L M : ℝ≥0} {α S_H : ℝ} {η₁ η₂ : ℂ → ℂ}

/-- **2D full aperture, squared norm, elementary constants:**
`∫ |η₁ - η₂|² ≤ elemStabilityConst2D k ρ L M · (log 1/δ)^{-2 θ_2D}`, `2 θ_2D = 1/22`. -/
theorem integral_norm_sq_sub_le_full2D_elementary (hk : 0 < k) (hρ : 0 < ρ)
    (h₁ : InSobolevClass2D ρ L M α S_H η₁) (h₂ : InSobolevClass2D ρ L M α S_H η₂) {δ : ℝ}
    (hδ : 0 < δ) (hδ₀ : δ ≤ elemNoiseLevel2D k ρ M) (hdata : FarFieldClose2D hk ρ η₁ η₂ δ) :
    ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
      elemStabilityConst2D k ρ L M * (Real.log δ⁻¹) ^ (-(2 * theta2D)) := by
  rw [two_mul_theta2D]
  exact integral_norm_sq_sub_le_log_rate_elementary hk hρ L M h₁.isLipc h₂.isLipc
    h₁.lipschitz h₂.lipschitz h₁.bound h₂.bound h₁.passive h₂.passive hδ hδ₀ hdata

/-- **2D full aperture, `L²` norm, elementary constants:**
`‖η₁ - η₂‖_{L²} ≤ √(elemStabilityConst2D k ρ L M) · (log 1/δ)^{-θ_2D}`, `θ_2D = 1/44`. -/
theorem sqrt_integral_norm_sq_sub_le_full2D_elementary (hk : 0 < k) (hρ : 0 < ρ)
    (h₁ : InSobolevClass2D ρ L M α S_H η₁) (h₂ : InSobolevClass2D ρ L M α S_H η₂) {δ : ℝ}
    (hδ : 0 < δ) (hδ₀ : δ ≤ elemNoiseLevel2D k ρ M) (hdata : FarFieldClose2D hk ρ η₁ η₂ δ) :
    √(∫ z, ‖η₁ z - η₂ z‖ ^ 2) ≤
      √(elemStabilityConst2D k ρ L M) * (Real.log δ⁻¹) ^ (-theta2D) :=
  sqrt_le_of_le_mul_rpow (elemStabilityConst2D_nonneg hk hρ L.2 M.2)
    (log_inv_pos_of_lt_one hδ (hδ₀.trans_lt (elemNoiseLevel2D_lt_one k ρ M))).le
    (integral_norm_sq_sub_le_full2D_elementary hk hρ h₁ h₂ hδ hδ₀ hdata)

/-- **2D full aperture, `Ḣ^s` seminorm, elementary constants.** For `0 ≤ s ≤ α`,
`∫ ‖ζ‖^{2s} |𝓕(η₁ - η₂)|² ≤ (elemStabilityConst2D + (2 S_H)²) (log 1/δ)^{-2θ_2D(1 - s/α)}`. -/
theorem integral_weighted_fourier_sub_le_full2D_elementary (hk : 0 < k) (hρ : 0 < ρ) {s : ℝ}
    (hα : 0 < α) (hs : 0 ≤ s) (hsα : s ≤ α) (h₁ : InSobolevClass2D ρ L M α S_H η₁)
    (h₂ : InSobolevClass2D ρ L M α S_H η₂) {δ : ℝ} (hδ : 0 < δ)
    (hδ₀ : δ ≤ elemNoiseLevel2D k ρ M) (hdata : FarFieldClose2D hk ρ η₁ η₂ δ) :
    ∫ ζ : ℂ, ‖ζ‖ ^ (2 * s) * ‖𝓕 (η₁ - η₂) ζ‖ ^ 2 ≤
      (elemStabilityConst2D k ρ L M + (2 * S_H) ^ 2) *
        (Real.log δ⁻¹) ^ (-(2 * sobolevScaleExponent theta2D α s)) := by
  have hℓ := log_inv_pos_of_lt_one hδ (hδ₀.trans_lt (elemNoiseLevel2D_lt_one k ρ M))
  have hS := h₁.hasSobolevBound_sub h₂
  have key := le_mul_rpow_of_split hℓ hα (fun t ht => hS.integral_weighted_le
    (h₁.integrable.sub h₂.integrable) (h₁.memLp.sub h₂.memLp) hs hsα ht)
    (integral_norm_sq_sub_le_full2D_elementary hk hρ h₁ h₂ hδ hδ₀ hdata)
  rwa [show 2 * theta2D * (1 - s / α) = 2 * sobolevScaleExponent theta2D α s by
    unfold sobolevScaleExponent; ring] at key

/-- **2D open arcs, squared norm, elementary constants:**
`∫ |η₁ - η₂|² ≤ elemArcStabilityConst2D k ρ L M ε ε' · (log 1/δ)^{-2 θ_2D}`. -/
theorem integral_norm_sq_sub_le_arcs2D_elementary (hk : 0 < k) (hρ : 0 < ρ)
    (h₁ : InSobolevClass2D ρ L M α S_H η₁) (h₂ : InSobolevClass2D ρ L M α S_H η₂) {p p' : R2}
    (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' δ : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ)
    (hδ₀ : δ ≤ elemArcNoiseLevel2D k ρ M ε ε')
    (hdata : ArcFarFieldClose2D hk ρ p p' ε ε' η₁ η₂ δ) :
    ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
      elemArcStabilityConst2D k ρ L M ε ε' * (Real.log δ⁻¹) ^ (-(2 * theta2D)) := by
  rw [two_mul_theta2D]
  exact integral_norm_sq_sub_le_log_of_arcs_elementary hk hρ L M h₁.isLipc h₂.isLipc
    h₁.lipschitz h₂.lipschitz h₁.bound h₂.bound h₁.passive h₂.passive hp hp' hε hε' hδ hδ₀ hdata

/-- **2D open arcs, `L²` norm, elementary constants:**
`‖η₁ - η₂‖_{L²} ≤ √(elemArcStabilityConst2D k ρ L M ε ε') · (log 1/δ)^{-θ_2D}`. -/
theorem sqrt_integral_norm_sq_sub_le_arcs2D_elementary (hk : 0 < k) (hρ : 0 < ρ)
    (h₁ : InSobolevClass2D ρ L M α S_H η₁) (h₂ : InSobolevClass2D ρ L M α S_H η₂) {p p' : R2}
    (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' δ : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ)
    (hδ₀ : δ ≤ elemArcNoiseLevel2D k ρ M ε ε')
    (hdata : ArcFarFieldClose2D hk ρ p p' ε ε' η₁ η₂ δ) :
    √(∫ z, ‖η₁ z - η₂ z‖ ^ 2) ≤
      √(elemArcStabilityConst2D k ρ L M ε ε') * (Real.log δ⁻¹) ^ (-theta2D) :=
  sqrt_le_of_le_mul_rpow (elemArcStabilityConst2D_nonneg hk hρ L.2 M.2 ε ε')
    (log_inv_pos_of_lt_one hδ (hδ₀.trans_lt (elemArcNoiseLevel2D_lt_one hk hρ M.2 hε hε'))).le
    (integral_norm_sq_sub_le_arcs2D_elementary hk hρ h₁ h₂ hp hp' hε hε' hδ hδ₀ hdata)

/-- **2D open arcs, `Ḣ^s` seminorm, elementary constants.** For `0 ≤ s ≤ α`,
`∫ ‖ζ‖^{2s} |𝓕(η₁ - η₂)|² ≤ (elemArcStabilityConst2D + (2 S_H)²) (log 1/δ)^{-2θ_2D(1 - s/α)}`.
-/
theorem integral_weighted_fourier_sub_le_arcs2D_elementary (hk : 0 < k) (hρ : 0 < ρ) {s : ℝ}
    (hα : 0 < α) (hs : 0 ≤ s) (hsα : s ≤ α) (h₁ : InSobolevClass2D ρ L M α S_H η₁)
    (h₂ : InSobolevClass2D ρ L M α S_H η₂) {p p' : R2} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1)
    {ε ε' δ : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ)
    (hδ₀ : δ ≤ elemArcNoiseLevel2D k ρ M ε ε')
    (hdata : ArcFarFieldClose2D hk ρ p p' ε ε' η₁ η₂ δ) :
    ∫ ζ : ℂ, ‖ζ‖ ^ (2 * s) * ‖𝓕 (η₁ - η₂) ζ‖ ^ 2 ≤
      (elemArcStabilityConst2D k ρ L M ε ε' + (2 * S_H) ^ 2) *
        (Real.log δ⁻¹) ^ (-(2 * sobolevScaleExponent theta2D α s)) := by
  have hℓ := log_inv_pos_of_lt_one hδ
    (hδ₀.trans_lt (elemArcNoiseLevel2D_lt_one hk hρ M.2 hε hε'))
  have hS := h₁.hasSobolevBound_sub h₂
  have key := le_mul_rpow_of_split hℓ hα (fun t ht => hS.integral_weighted_le
    (h₁.integrable.sub h₂.integrable) (h₁.memLp.sub h₂.memLp) hs hsα ht)
    (integral_norm_sq_sub_le_arcs2D_elementary hk hρ h₁ h₂ hp hp' hε hε' hδ hδ₀ hdata)
  rwa [show 2 * theta2D * (1 - s / α) = 2 * sobolevScaleExponent theta2D α s by
    unfold sobolevScaleExponent; ring] at key

/-- **2D full aperture, logarithmic-type bound, elementary constants** (`L²` norm,
`θ_2D = 1/44`, noise level `elemNoiseLevel2D k ρ M`). -/
theorem sobolevLogStabilityBound_full2D_elementary (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0)
    (α S_H : ℝ) :
    SobolevLogStabilityBound
      (fun δ η₁ η₂ => InSobolevClass2D ρ L M α S_H η₁ ∧ InSobolevClass2D ρ L M α S_H η₂ ∧
        FarFieldClose2D hk ρ η₁ η₂ δ)
      (fun η₁ η₂ : ℂ → ℂ => √(∫ z, ‖η₁ z - η₂ z‖ ^ 2))
      (√(elemStabilityConst2D k ρ L M)) theta2D (elemNoiseLevel2D k ρ M) :=
  ⟨theta2D_pos, elemNoiseLevel2D_pos k ρ M, elemNoiseLevel2D_lt_one k ρ M,
    fun _ hδ hδ₀ _ _ h =>
      sqrt_integral_norm_sq_sub_le_full2D_elementary hk hρ h.1 h.2.1 hδ hδ₀ h.2.2⟩

/-- **2D open arcs, logarithmic-type bound, elementary constants** (`L²` norm, `θ_2D = 1/44`,
noise level `elemArcNoiseLevel2D k ρ M ε ε'`). -/
theorem sobolevLogStabilityBound_arcs2D_elementary (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0)
    (α S_H : ℝ) {p p' : R2} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : 0 < ε') :
    SobolevLogStabilityBound
      (fun δ η₁ η₂ => InSobolevClass2D ρ L M α S_H η₁ ∧ InSobolevClass2D ρ L M α S_H η₂ ∧
        ArcFarFieldClose2D hk ρ p p' ε ε' η₁ η₂ δ)
      (fun η₁ η₂ : ℂ → ℂ => √(∫ z, ‖η₁ z - η₂ z‖ ^ 2))
      (√(elemArcStabilityConst2D k ρ L M ε ε')) theta2D (elemArcNoiseLevel2D k ρ M ε ε') :=
  ⟨theta2D_pos, elemArcNoiseLevel2D_pos hk hρ M.2 ε ε',
    elemArcNoiseLevel2D_lt_one hk hρ M.2 hε hε',
    fun _ hδ hδ₀ _ _ h => sqrt_integral_norm_sq_sub_le_arcs2D_elementary hk hρ h.1 h.2.1 hp hp'
      hε hε' hδ hδ₀ h.2.2⟩

end Sobolev

end MathlibExt.Analysis.Scattering.ElementaryWiring2D
