/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND

/-!
# Forward Field Existence at Real `k`, Rung 1: Fredholm Reduction to Uniqueness

Seventeen `Scattering` files on main assume, rather than prove, that the literal 3D outgoing
Helmholtz Lippmann–Schwinger operator is non-resonant,
`IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)` on `U = L^∞(X)`, for a contrast
`η ∈ SupportedL2 X hX` (an `L²` contrast supported on the bounded scatterer `X ⊆ closedBall 0 R`).

This file proves the **Fredholm half** of the classical existence theorem, for EVERY real `k` and
EVERY `η ∈ SupportedL2 X hX`: the forward field exists (and depends continuously on the incident
field) as soon as the homogeneous Lippmann–Schwinger equation has only the zero solution.

## Main results

* `helmholtzVolumeBilin_eq_comp`: the factorization `V_k(η) = a_k ∘ b_η` through `L²(X)`, where
  `b_η u = η u : L^∞(X) → L²(X)` (`mulOp`) and
  `(a_k f)(x) = k² ∫_X G_k(x - y) f(y) dy : L²(X) → L^∞(X)` (`potOp`).
* `mulOp_comp_potOp_eq_hsOp`, `isCompactOperator_mulOp_comp_potOp`: the swapped operator
  `b_η ∘ a_k` on `L²(X)` is the Hilbert–Schmidt operator of the kernel
  `k² η(x) G_k(x - y) ∈ L²(X × X)` (`fwdKernel`), hence compact (Z4's `isCompactOperator_hsOp`).
* **`isUnit_one_sub_helmholtzVolumeBilin_iff`**: for every `k : ℝ` and every `η`,
  `IsUnit (1 - V_k(η)) ↔ ∀ u : L^∞(X), V_k(η) u = u → u = 0`.
  Proof: injectivity transfers from `1 - a ∘ b` to `1 - b ∘ a`, the Fredholm dichotomy on the
  Hilbert space `L²(X)` (Z4's `isUnit_one_sub_iff_injective`) inverts `1 - b ∘ a`, and the
  push-through identity (Step 39's `isUnit_one_sub_comp_of_isUnit`) inverts `1 - a ∘ b`.
* `isUnit_one_sub_helmholtz3DSystem_G_iff`: the same statement for `helmholtz3DSystem`, i.e. the
  exact hypothesis the downstream files carry, reduced to uniqueness.
* `isUnit_or_exists_resonanceState`: Fredholm alternative on `L^∞(X)`: either `1 - V_k(η)` is
  invertible or a nonzero bounded resonance state `u = V_k(η) u` exists.
* `contrastResonanceSet`, `eventually_not_mem_contrastResonanceSet`,
  `isClosed_contrastResonanceSet`, `finite_contrastResonanceSet_inter_closedBall`,
  `countable_contrastResonanceSet`, `zero_not_mem_contrastResonanceSet`: for every fixed `k : ℝ`
  and `η`, the resonant scalings `{t ∈ ℂ | ¬IsUnit (1 - V_k(t η))}` form a closed discrete set with
  finitely many points in every disc (analytic Fredholm, Z4's `analytic_fredholm`). So the forward
  field exists for all but countably many complex multiples of ANY contrast, at every real `k`.

## Honest scope

This is rung 1 of 4. Fidelity: invertibility is NOT true for every complex `η` (if `λ ≠ 0` is an
eigenvalue of `V_k(η)` then `V_k(η / λ)` has the eigenvalue `1`), so the physical theorem is
"`k > 0`, `Im η ≥ 0` a.e. ⇒ uniqueness". NOT ATTACKED here: (R2) a homogeneous solution with
`Im η ≥ 0` has zero far field; (R3) Rellich's lemma for general radiating fields (Z3 #720 covers
finite Hankel multipole expansions only); (R4) unique continuation for `Δ + k²(1 + η)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
  (isUnit_one_sub_comp_of_isUnit)
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND

variable {X : Set R3} (hX : MeasurableSet X)

/-! ## Section 1: multiplication by an `L²` contrast, `L^∞(X) → L²(X)` -/

section MulOp

/-- The contrast `η ∈ SupportedL2 X hX`, viewed in `L²(X)`. -/
def contrastL2 (η : SupportedL2 X hX) : Lp ℂ 2 (volX X) :=
  ((Lp.memLp (η : L2R 3)).restrict X).toLp _

theorem contrastL2_coeFn (η : SupportedL2 X hX) :
    (contrastL2 hX η : R3 → ℂ) =ᵐ[volX X] ((η : L2R 3) : R3 → ℂ) :=
  ((Lp.memLp (η : L2R 3)).restrict X).coeFn_toLp

theorem norm_contrastL2_le (η : SupportedL2 X hX) : ‖contrastL2 hX η‖ ≤ ‖η‖ := by
  change ‖contrastL2 hX η‖ ≤ ‖(η : L2R 3)‖
  rw [contrastL2, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_restrict_le _ _ _ _)

theorem memLp_mulFun (η : SupportedL2 X hX) (u : LInfR3 X) :
    MemLp (fun y => (η : L2R 3) y * u y) 2 (volX X) := by
  refine (Lp.memLp (contrastL2 hX η)).of_le_mul (c := ‖u‖)
    ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [contrastL2_coeFn hX η, ae_norm_le_norm_LInfR3 u] with y hy hu
  rw [hy, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)

/-- `b_η u = η u : L^∞(X) →L[ℂ] L²(X)`, `‖b_η‖ ≤ ‖η‖`. -/
def mulOp (η : SupportedL2 X hX) : LInfR3 X →L[ℂ] Lp ℂ 2 (volX X) :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_mulFun hX η u).toLp _
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(memLp_mulFun hX η (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mulFun hX η u).toLp _) ((memLp_mulFun hX η v).toLp _),
          (memLp_mulFun hX η u).coeFn_toLp, (memLp_mulFun hX η v).coeFn_toLp,
          Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
        ring
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(memLp_mulFun hX η (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mulFun hX η u).toLp _),
          (memLp_mulFun hX η u).coeFn_toLp, Lp.coeFn_smul c u] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    ‖η‖
    fun u => by
      change ‖(memLp_mulFun hX η u).toLp _‖ ≤ ‖η‖ * ‖u‖
      refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := ‖u‖) (g := contrastL2 hX η) ?_).trans ?_
      · filter_upwards [(memLp_mulFun hX η u).coeFn_toLp, contrastL2_coeFn hX η,
          ae_norm_le_norm_LInfR3 u] with y h1 h2 hu
        rw [h1, h2, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_contrastL2_le hX η) (norm_nonneg _)

theorem mulOp_coeFn (η : SupportedL2 X hX) (u : LInfR3 X) :
    (mulOp hX η u : R3 → ℂ) =ᵐ[volX X] fun y => (η : L2R 3) y * u y := by
  simp only [mulOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_mulFun hX η u).coeFn_toLp

end MulOp

/-! ## Section 2: extension by zero `L²(X) → SupportedL2 X` and the potential `L²(X) → L^∞(X)` -/

section PotOp

include hX in
theorem memLp_indicator_L2 (f : Lp ℂ 2 (volX X)) :
    MemLp (X.indicator (f : R3 → ℂ)) 2 (volume : Measure R3) :=
  (memLp_indicator_iff_restrict hX.nullMeasurableSet).mpr (Lp.memLp f)

/-- Extension by zero, as an element of `L²(ℝ³)`. -/
def extFun (f : Lp ℂ 2 (volX X)) : L2R 3 :=
  (memLp_indicator_L2 hX f).toLp _

theorem extFun_coeFn (f : Lp ℂ 2 (volX X)) :
    (extFun hX f : R3 → ℂ) =ᵐ[volume] X.indicator (f : R3 → ℂ) :=
  (memLp_indicator_L2 hX f).coeFn_toLp

theorem extFun_mem (f : Lp ℂ 2 (volX X)) : extFun hX f ∈ SupportedL2 X hX := by
  rw [mem_supportedL2_iff]
  apply Lp.ext
  filter_upwards [spatialProj_coeFn X hX (extFun hX f), extFun_coeFn hX f] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ X
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, h2, Set.indicator_of_notMem hx]

theorem norm_extFun (f : Lp ℂ 2 (volX X)) : ‖extFun hX f‖ = ‖f‖ := by
  rw [extFun, Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet]

/-- Extension by zero `L²(X) →L[ℂ] SupportedL2 X hX` (an isometry). -/
def extOp : Lp ℂ 2 (volX X) →L[ℂ] SupportedL2 X hX :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨extFun hX f, extFun_mem hX f⟩
      map_add' := fun f g => by
        apply Subtype.ext
        apply Lp.ext
        filter_upwards [extFun_coeFn hX (f + g),
          Lp.coeFn_add (extFun hX f) (extFun hX g),
          extFun_coeFn hX f, extFun_coeFn hX g,
          (ae_restrict_iff' hX).mp (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
        change (extFun hX (f + g) : R3 → ℂ) x = ((extFun hX f + extFun hX g : L2R 3) : R3 → ℂ) x
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ X
        · simp only [Set.indicator_of_mem hx, h5 hx, Pi.add_apply]
        · simp [Set.indicator_of_notMem hx]
      map_smul' := fun c f => by
        apply Subtype.ext
        apply Lp.ext
        filter_upwards [extFun_coeFn hX (c • f),
          Lp.coeFn_smul c (extFun hX f),
          extFun_coeFn hX f,
          (ae_restrict_iff' hX).mp (Lp.coeFn_smul c f)] with x h1 h2 h3 h5
        change (extFun hX (c • f) : R3 → ℂ) x = ((c • extFun hX f : L2R 3) : R3 → ℂ) x
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hx : x ∈ X
        · simp only [Set.indicator_of_mem hx, h5 hx, Pi.smul_apply]
        · simp [Set.indicator_of_notMem hx] }
    1
    fun f => by
      change ‖extFun hX f‖ ≤ 1 * ‖f‖
      rw [norm_extFun, one_mul]

theorem extOp_coeFn (f : Lp ℂ 2 (volX X)) :
    (((extOp hX f : SupportedL2 X hX) : L2R 3) : R3 → ℂ) =ᵐ[volume] X.indicator (f : R3 → ℂ) :=
  extFun_coeFn hX f

theorem extOp_coeFn_restrict (f : Lp ℂ 2 (volX X)) :
    (((extOp hX f : SupportedL2 X hX) : L2R 3) : R3 → ℂ) =ᵐ[volX X] (f : R3 → ℂ) := by
  filter_upwards [ae_restrict_of_ae (extOp_coeFn hX f), ae_restrict_mem hX] with x h1 hx
  rw [h1, Set.indicator_of_mem hx]

/-- The constant wavefield `1 ∈ L^∞(X)`. -/
def oneLInf (X : Set R3) : LInfR3 X := (memLp_top_const (1 : ℂ)).toLp _

theorem oneLInf_coeFn (X : Set R3) : (oneLInf X : R3 → ℂ) =ᵐ[volX X] fun _ => (1 : ℂ) :=
  (memLp_top_const (1 : ℂ)).coeFn_toLp

variable (k : ℝ) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

/-- **The free outgoing potential** `(a_k f)(x) = k² ∫_X G_k(x - y) f(y) dy : L²(X) →L[ℂ] L^∞(X)`,
built from main's `helmholtzVolumeBilin` evaluated at the contrast `ext f` and the field `1`. -/
def potOp : Lp ℂ 2 (volX X) →L[ℂ] LInfR3 X :=
  ((helmholtzVolumeBilin k hX hR hXsub).flip (oneLInf X)).comp (extOp hX)

theorem potOp_coeFn (f : Lp ℂ 2 (volX X)) :
    ∀ᵐ x ∂volX X, potOp hX k hR hXsub f x =
      ((k ^ 2 : ℝ) : ℂ) * ∫ y in X, helmholtzGreen3D k (x - y) * f y := by
  have h0 : potOp hX k hR hXsub f = helmholtzVolumeOp k hX hR hXsub (extOp hX f) (oneLInf X) := by
    simp only [potOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      helmholtzVolumeBilin_apply]
  filter_upwards [helmholtzVolumeOp_coeFn k hX hR hXsub (extOp hX f) (oneLInf X)] with x hx
  rw [h0, hx]
  unfold helmholtzVolumeRaw
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [extOp_coeFn_restrict hX f, oneLInf_coeFn X] with y h1 h2
  rw [h1, h2, mul_one]

/-! ## Section 3: the factorization `V_k(η) = a_k ∘ b_η` -/

/-- **Factorization through `L²(X)`:** `V_k(η) = a_k ∘ b_η` on `L^∞(X)`. -/
theorem helmholtzVolumeBilin_eq_comp (η : SupportedL2 X hX) :
    helmholtzVolumeBilin k hX hR hXsub η = (potOp hX k hR hXsub).comp (mulOp hX η) := by
  ext1 u
  apply Lp.ext
  rw [helmholtzVolumeBilin_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [helmholtzVolumeOp_coeFn k hX hR hXsub η u,
    potOp_coeFn hX k hR hXsub (mulOp hX η u)] with x h1 h2
  rw [h1, h2]
  unfold helmholtzVolumeRaw
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [mulOp_coeFn hX η u] with y hy
  rw [hy]

/-! ## Section 4: the swapped operator `b_η ∘ a_k` is Hilbert–Schmidt on `L²(X)` -/

/-- The kernel `k² η(x) G_k(x - y)` of `b_η ∘ a_k`. -/
def fwdKernelFun (η : SupportedL2 X hX) (p : R3 × R3) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) * (η : L2R 3) p.1 * helmholtzGreen3D k (p.1 - p.2)

theorem aestronglyMeasurable_fwdKernelFun (η : SupportedL2 X hX) :
    AEStronglyMeasurable (fwdKernelFun hX k η) ((volX X).prod (volX X)) :=
  (aestronglyMeasurable_const.mul
    ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.comp_fst)).mul
    ((measurable_helmholtzGreen3D k).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable

include hR hXsub in
theorem memLp_fwdKernelFun (η : SupportedL2 X hX) :
    MemLp (fwdKernelFun hX k η) 2 ((volX X).prod (volX X)) := by
  have hg := aestronglyMeasurable_fwdKernelFun hX k η
  rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos two_pos, eLpNorm_two_rpow_eq hg,
    lintegral_prod _ (hg.aemeasurable.eNorm.pow_const _)]
  set c : ℝ≥0∞ := ‖((k ^ 2 : ℝ) : ℂ)‖ₑ ^ (2 : ℝ)
  set C : ℝ≥0∞ := ENNReal.ofReal (R / (2 * Real.pi))
  have hη : ∫⁻ x, ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) ∂volX X < ⊤ := by
    have hm := (Lp.memLp (η : L2R 3)).restrict X
    rw [← eLpNorm_two_rpow_eq hm.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hm.eLpNorm_ne_top
  calc ∫⁻ x, ∫⁻ y, ‖fwdKernelFun hX k η (x, y)‖ₑ ^ (2 : ℝ) ∂volX X ∂volX X
      ≤ ∫⁻ x, c * C * ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) ∂volX X := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hX] with x hx
        have hpt : ∀ y, ‖fwdKernelFun hX k η (x, y)‖ₑ ^ (2 : ℝ) =
            (c * ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ)) * ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) := by
          intro y
          simp only [fwdKernelFun, eNorm_mul, c,
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        simp only [hpt]
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top))]
        have hG : ∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) ∂volX X ≤ C := by
          simpa only [ENNReal.rpow_two] using
            lintegral_eNorm_sq_helmholtzGreen3D_sub_le k hX hR hXsub hx
        calc c * ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) *
              ∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) ∂volX X
            ≤ c * ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) * C := by gcongr
          _ = c * C * ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) := by ring
    _ = c * C * ∫⁻ x, ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) ∂volX X :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top) ENNReal.ofReal_ne_top)
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) eNorm_ne_top) ENNReal.ofReal_lt_top) hη

/-- The kernel of `b_η ∘ a_k` in `L²(X × X)`. -/
def fwdKernel (η : SupportedL2 X hX) : Lp ℂ 2 ((volX X).prod (volX X)) :=
  (memLp_fwdKernelFun hX k hR hXsub η).toLp _

/-- **`b_η ∘ a_k` is the Hilbert–Schmidt operator** of `k² η(x) G_k(x - y)`. -/
theorem mulOp_comp_potOp_eq_hsOp (η : SupportedL2 X hX) :
    (mulOp hX η).comp (potOp hX k hR hXsub) = hsOp (fwdKernel hX k hR hXsub η) := by
  ext1 f
  apply Lp.ext
  rw [ContinuousLinearMap.comp_apply, hsOp_apply]
  have hk : (fwdKernel hX k hR hXsub η : R3 × R3 → ℂ) =ᵐ[(volX X).prod (volX X)]
      fwdKernelFun hX k η := (memLp_fwdKernelFun hX k hR hXsub η).coeFn_toLp
  filter_upwards [mulOp_coeFn hX η (potOp hX k hR hXsub f), potOp_coeFn hX k hR hXsub f,
    hsApply_ae_eq (fwdKernel hX k hR hXsub η) f,
    kernelApply_ae_congr_left hk (f : R3 → ℂ)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  unfold kernelApply fwdKernelFun
  rw [show (η : L2R 3) x * (((k ^ 2 : ℝ) : ℂ) * ∫ y in X, helmholtzGreen3D k (x - y) * f y) =
      (((k ^ 2 : ℝ) : ℂ) * (η : L2R 3) x) * ∫ y in X, helmholtzGreen3D k (x - y) * f y by ring,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  ring

/-- **`b_η ∘ a_k` is compact** on `L²(X)`, for every real `k` and every `L²` contrast `η`. -/
theorem isCompactOperator_mulOp_comp_potOp (η : SupportedL2 X hX) :
    IsCompactOperator ((mulOp hX η).comp (potOp hX k hR hXsub)) := by
  rw [mulOp_comp_potOp_eq_hsOp]
  exact isCompactOperator_hsOp _

/-! ## Section 5: invertibility iff uniqueness, at every real `k` -/

/-- **Fredholm reduction (forward field existence ⇔ uniqueness):** for EVERY `k : ℝ` and EVERY
`L²` contrast `η` supported in the bounded scatterer `X`,
`1 - V_k(η)` is invertible on `L^∞(X)` iff the homogeneous Lippmann–Schwinger equation
`u = V_k(η) u` has only the zero solution in `L^∞(X)`. -/
theorem isUnit_one_sub_helmholtzVolumeBilin_iff (η : SupportedL2 X hX) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) ↔
      ∀ u : LInfR3 X, helmholtzVolumeBilin k hX hR hXsub η u = u → u = 0 := by
  set a := potOp hX k hR hXsub
  set b := mulOp hX η
  have hG : helmholtzVolumeBilin k hX hR hXsub η = a.comp b :=
    helmholtzVolumeBilin_eq_comp hX k hR hXsub η
  constructor
  · intro h u hu
    have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp h).1
    apply hinj
    simp [hu]
  · intro huniq
    have hinj : Function.Injective ⇑(1 - b.comp a) := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      have hf' : b (a f) = f := by
        have h2 : f - b (a f) = 0 := by simpa using hf
        exact (sub_eq_zero.mp h2).symm
      have hu : helmholtzVolumeBilin k hX hR hXsub η (a f) = a f := by
        rw [hG, ContinuousLinearMap.comp_apply, hf']
      rw [← hf', huniq _ hu, map_zero]
    have hba : IsUnit (1 - b.comp a) :=
      (isUnit_one_sub_iff_injective (isCompactOperator_mulOp_comp_potOp hX k hR hXsub η)).mpr hinj
    rw [hG]
    exact (isUnit_one_sub_comp_of_isUnit a b hba).1

/-- **Fredholm alternative on `L^∞(X)`:** either `1 - V_k(η)` is invertible, or there is a nonzero
bounded resonance state `u = V_k(η) u`. -/
theorem isUnit_or_exists_resonanceState (η : SupportedL2 X hX) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) ∨
      ∃ u : LInfR3 X, u ≠ 0 ∧ helmholtzVolumeBilin k hX hR hXsub η u = u := by
  by_cases h : ∀ u : LInfR3 X, helmholtzVolumeBilin k hX hR hXsub η u = u → u = 0
  · exact Or.inl ((isUnit_one_sub_helmholtzVolumeBilin_iff hX k hR hXsub η).mpr h)
  · push Not at h
    obtain ⟨u, hu, hne⟩ := h
    exact Or.inr ⟨u, hne, hu⟩

/-- **The downstream hypothesis, reduced to uniqueness:** for the concrete 3D outgoing Helmholtz
system of main (`helmholtz3DSystem`, any real `k`, any direction `θ`, any mask `Y`),
`IsUnit (1 - S.G η)` holds iff the homogeneous Lippmann–Schwinger equation has only `u = 0`. -/
theorem isUnit_one_sub_helmholtz3DSystem_G_iff (θ : R3) {Y : Set R3} (hY : MeasurableSet Y)
    (η : SupportedL2 X hX) :
    IsUnit (1 - (helmholtz3DSystem k θ hX hY hR hXsub).G η) ↔
      ∀ u : LInfR3 X, (helmholtz3DSystem k θ hX hY hR hXsub).G η u = u → u = 0 :=
  isUnit_one_sub_helmholtzVolumeBilin_iff hX k hR hXsub η

/-! ## Section 6: resonant scalings of a fixed contrast are discrete -/

/-- The **resonant scalings** of a contrast `η` at wavenumber `k`:
`{t ∈ ℂ | 1 - V_k(t η) is not invertible}`. -/
def contrastResonanceSet (η : SupportedL2 X hX) : Set ℂ :=
  {t | ¬IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (t • η))}

theorem isUnit_scaled_iff (η : SupportedL2 X hX) (t : ℂ) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (t • η)) ↔
      IsUnit (1 - t • (mulOp hX η).comp (potOp hX k hR hXsub)) := by
  set a := potOp hX k hR hXsub
  set b := mulOp hX η
  have h1 : helmholtzVolumeBilin k hX hR hXsub (t • η) = (t • a).comp b := by
    rw [map_smul, helmholtzVolumeBilin_eq_comp hX k hR hXsub η, ContinuousLinearMap.smul_comp]
  have h2 : t • b.comp a = b.comp (t • a) := by
    rw [ContinuousLinearMap.comp_smul]
  rw [h1, h2]
  exact ⟨fun h => (isUnit_one_sub_comp_of_isUnit b (t • a) h).1,
    fun h => (isUnit_one_sub_comp_of_isUnit (t • a) b h).1⟩

/-- **Analytic Fredholm in the contrast strength:** every `t ∈ ℂ` has a punctured neighbourhood
free of resonant scalings. -/
theorem eventually_not_mem_contrastResonanceSet (η : SupportedL2 X hX) (z : ℂ) :
    ∀ᶠ t in 𝓝[≠] z, t ∉ contrastResonanceSet hX k hR hXsub η := by
  set T := (mulOp hX η).comp (potOp hX k hR hXsub)
  have hT := isCompactOperator_mulOp_comp_potOp hX k hR hXsub η
  have h := analytic_fredholm (K := fun t : ℂ => t • T) isOpen_univ isPreconnected_univ
    (differentiable_id.smul_const T).differentiableOn
    (fun t _ => by simpa only [FunLike.coe_smul] using hT.smul t) (mem_univ 0)
    (by
      convert (isUnit_one : IsUnit (1 : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X))) using 1
      ext1 x; simp)
    z (mem_univ z)
  filter_upwards [h] with t ht using fun h' => h' ((isUnit_scaled_iff hX k hR hXsub η t).mpr ht)

theorem isClosed_contrastResonanceSet (η : SupportedL2 X hX) :
    IsClosed (contrastResonanceSet hX k hR hXsub η) := by
  have hc : Continuous fun t : ℂ => 1 - helmholtzVolumeBilin k hX hR hXsub (t • η) :=
    continuous_const.sub ((helmholtzVolumeBilin k hX hR hXsub).continuous.comp
      (continuous_id.smul continuous_const))
  exact (Units.isOpen.preimage hc).isClosed_compl

theorem finite_contrastResonanceSet_inter_closedBall (η : SupportedL2 X hX) (r : ℝ) :
    (contrastResonanceSet hX k hR hXsub η ∩ Metric.closedBall 0 r).Finite := by
  have hc : IsCompact (contrastResonanceSet hX k hR hXsub η ∩ Metric.closedBall 0 r) :=
    (isCompact_closedBall 0 r).inter_left (isClosed_contrastResonanceSet hX k hR hXsub η)
  refine hc.finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
  intro z _
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [eventually_not_mem_contrastResonanceSet hX k hR hXsub η z] with w hw hw'
  exact hw hw'.1

/-- **Countably many resonant scalings:** for every real `k` and every `L²` contrast `η`, the
forward field `u = u₀ + V_k(t η) u` exists for all but countably many `t ∈ ℂ`. -/
theorem countable_contrastResonanceSet (η : SupportedL2 X hX) :
    (contrastResonanceSet hX k hR hXsub η).Countable := by
  have h : contrastResonanceSet hX k hR hXsub η =
      ⋃ n : ℕ, contrastResonanceSet hX k hR hXsub η ∩ Metric.closedBall 0 n := by
    ext w
    simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hw
      obtain ⟨n, hn⟩ := exists_nat_ge ‖w‖
      exact ⟨n, hw, hn⟩
    · rintro ⟨_, hw, _⟩
      exact hw
  rw [h]
  exact countable_iUnion fun n =>
    (finite_contrastResonanceSet_inter_closedBall hX k hR hXsub η n).countable

theorem zero_not_mem_contrastResonanceSet (η : SupportedL2 X hX) :
    (0 : ℂ) ∉ contrastResonanceSet hX k hR hXsub η := fun h =>
  h (by rw [zero_smul, map_zero, sub_zero]; exact isUnit_one)

end PotOp

end MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND
