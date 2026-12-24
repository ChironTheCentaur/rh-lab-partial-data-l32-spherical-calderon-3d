/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND
public import MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D

/-!
# Forward Field and Plane-Wave Uniqueness for Non-Passive `L²` Contrasts at Generic `k`

The DT spine proves the 3D forward problem (`IsUnit (1 - V_k(η))` on `L^∞(X)`) and plane-wave
far-field uniqueness for **passive** contrasts `η ∈ L²(X)`, `Im η ≥ 0` (#746, #749, #773). For an
active (gain) medium invertibility can fail at isolated real frequencies. This file proves that it
fails ONLY there: for EVERY contrast `η ∈ SupportedL2 X hX`, with no sign, size or boundedness
condition, the real resonant frequencies `{k ∈ ℝ | ¬IsUnit (1 - V_k(η))}` form a countable,
closed set with finitely many points in every bounded interval. Off that set the forward field
exists uniquely and plane-wave far-field data determine the contrast.

## Main results

* `genOp`, `isCompactOperator_genOp`, `differentiable_genOp`: the swapped operator
  `b_η ∘ a_w` of the Fredholm reduction, continued to complex frequency `w`: the
  Hilbert–Schmidt operator on `L²(X)` of the kernel `w² e^{i w |x - y|} η(x) / (4 π |x - y|)`,
  compact for every `w` and entire in `w`. Its kernel is dominated by the left Coulomb kernel
  `|η(x)| / (4 π |x - y|) ∈ L²(X × X)`, which needs only `η ∈ L²` (Z4's `lsOp` used the right
  Coulomb kernel `|η(y)| / (4 π |x - y|)`, which needs `η ∈ L^∞`).
* `genOp_ofReal`: at real `w = k` it is exactly `mulOp η ∘ potOp k` of the Fredholm reduction.
* `isUnit_one_sub_helmholtzVolumeBilin_iff_genOp`: `IsUnit (1 - V_k(η)) ↔ IsUnit (1 - genOp k)`.
* **`countable_realResonanceSet`**, `isClosed_realResonanceSet`,
  `finite_realResonanceSet_inter_closedBall`: analytic Fredholm (Z4's `analytic_fredholm`) in the
  frequency.
* `isUnit_one_sub_helmholtzVolumeBilin_of_small`: explicit resonance-free low-frequency band
  `k² e^{2 R |k|} ‖G₀ η‖_{L²(X×X)} < 1`.
* `existsUnique_lippmannSchwinger_of_not_mem`, `isUnit_one_sub_helmholtz3DSystem_G_of_not_mem`:
  unique forward field off the resonant frequencies, in main's operator and in the
  `helmholtz3DSystem` form the downstream files carry.
* **`planeWave_farField_uniqueness_generic_L2`**: for any two contrasts `η₁, η₂ ∈ L²(X)` there is a
  countable set `S ⊆ ℝ` such that equal plane-wave far fields at one `k > 0`, `k ∉ S`, force
  `η₁ = η₂`. `planeWave_farField_uniqueness_of_uncountable_L2`: equal data on any uncountable set
  of positive frequencies (e.g. any interval) force `η₁ = η₂`.
* `realResonanceSet_inter_Ioi_eq_empty_of_passive`: consistency with #749 (no positive resonances
  for passive media).

## Honest scope

The countable exceptional set is in general nonempty for active media (it is not an artifact):
invertibility fails for suitable complex `η`. Not attacked: how the exceptional set depends on
`η` (no uniformity over a class), and `k ≤ 0` beyond the statements above, which hold for every
real `k`.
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
open MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND
open MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D (IsPassiveL2)
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND

variable {X : Set R3} (hX : MeasurableSet X)

/-! ## Section 1: the left Coulomb kernel `G₀(x - y) η(x)` -/

section LeftKernel

/-- The left Coulomb base kernel `G₀(x - y) η(x)`. -/
def leftBase (η : SupportedL2 X hX) (p : R3 × R3) : ℂ :=
  helmholtzGreen3D 0 (p.1 - p.2) * (η : L2R 3) p.1

theorem aestronglyMeasurable_leftBase (η : SupportedL2 X hX) :
    AEStronglyMeasurable (leftBase hX η) ((volX X).prod (volX X)) :=
  ((measurable_helmholtzGreen3D 0).comp
    (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.comp_fst)

theorem norm_leftBase (η : SupportedL2 X hX) (p : R3 × R3) :
    ‖leftBase hX η p‖ = ‖fwdKernelFun hX 1 η p‖ := by
  simp only [leftBase, fwdKernelFun, norm_mul, norm_helmholtzGreen3D]
  simp only [one_pow, Complex.ofReal_one, norm_one, one_mul]
  ring

variable {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

include hR hXsub in
theorem memLp_leftBase (η : SupportedL2 X hX) :
    MemLp (leftBase hX η) 2 ((volX X).prod (volX X)) :=
  (memLp_fwdKernelFun hX 1 hR hXsub η).of_le (aestronglyMeasurable_leftBase hX η)
    (Eventually.of_forall fun p => (norm_leftBase hX η p).le)

include hX hXsub in
theorem ae_prod_norm_sub_le :
    ∀ᵐ p ∂(volX X).prod (volX X), ‖p.1 - p.2‖ ≤ 2 * R := by
  filter_upwards [ae_mem_prod hX] with p hp
  have h1 : ‖p.1‖ ≤ R := by simpa using hXsub hp.1
  have h2 : ‖p.2‖ ≤ R := by simpa using hXsub hp.2
  linarith [norm_sub_le p.1 p.2]

/-- Kernel built from a radial factor `F` over the left Coulomb base. -/
def leftRadialFun (F : ℝ → ℂ) (η : SupportedL2 X hX) (p : R3 × R3) : ℂ :=
  F ‖p.1 - p.2‖ * leftBase hX η p

include hR hXsub in
theorem memLp_leftRadialFun (η : SupportedL2 X hX) {F : ℝ → ℂ} (hF : Continuous F) {c : ℝ}
    (hc : ∀ r, 0 ≤ r → r ≤ 2 * R → ‖F r‖ ≤ c) :
    MemLp (leftRadialFun hX F η) 2 ((volX X).prod (volX X)) := by
  refine (memLp_leftBase hX hR hXsub η).of_le_mul (c := c)
    (((hF.comp (continuous_fst.sub continuous_snd).norm).aestronglyMeasurable).mul
      (aestronglyMeasurable_leftBase hX η)) ?_
  filter_upwards [ae_prod_norm_sub_le hX hXsub] with p hp
  rw [leftRadialFun, norm_mul]
  exact mul_le_mul_of_nonneg_right (hc _ (norm_nonneg _) hp) (norm_nonneg _)

variable (η : SupportedL2 X hX)

/-- The left Coulomb base as an element of `L²(X × X)`. -/
def leftBaseLp : Lp ℂ 2 ((volX X).prod (volX X)) :=
  (memLp_leftBase hX hR hXsub η).toLp _

/-- The complex-frequency kernel `w² e^{i w |x - y|} η(x) / (4 π |x - y|)` in `L²(X × X)`. -/
def genKernel (w : ℂ) : Lp ℂ 2 ((volX X).prod (volX X)) :=
  (memLp_leftRadialFun hX hR hXsub η (continuous_lsPhase w)
    (fun _ h0 h1 => norm_lsPhase_le w h0 h1)).toLp _

/-- Its `w`-derivative kernel. -/
def genKernelDeriv (w : ℂ) : Lp ℂ 2 ((volX X).prod (volX X)) :=
  (memLp_leftRadialFun hX hR hXsub η (continuous_lsPhaseDeriv w)
    (fun _ h0 h1 => norm_lsPhaseDeriv_le w h0 h1)).toLp _

theorem norm_le_of_ae_eq_leftRadial {f : Lp ℂ 2 ((volX X).prod (volX X))} {F : ℝ → ℂ}
    (hf : (f : R3 × R3 → ℂ) =ᵐ[(volX X).prod (volX X)] leftRadialFun hX F η) {c : ℝ}
    (hc : ∀ r, 0 ≤ r → r ≤ 2 * R → ‖F r‖ ≤ c) :
    ‖f‖ ≤ c * ‖leftBaseLp hX hR hXsub η‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hf, (memLp_leftBase hX hR hXsub η).coeFn_toLp,
    ae_prod_norm_sub_le hX hXsub] with p hp hq hn
  rw [hp, leftBaseLp, hq, leftRadialFun, norm_mul]
  exact mul_le_mul_of_nonneg_right (hc _ (norm_nonneg _) hn) (norm_nonneg _)

theorem norm_genKernel_le (w : ℂ) :
    ‖genKernel hX hR hXsub η w‖ ≤
      ‖w‖ ^ 2 * Real.exp (‖w‖ * (2 * R)) * ‖leftBaseLp hX hR hXsub η‖ :=
  norm_le_of_ae_eq_leftRadial hX hR hXsub η (MemLp.coeFn_toLp _)
    (fun _ h0 h1 => norm_lsPhase_le w h0 h1)

theorem genKernel_zero : genKernel hX hR hXsub η 0 = 0 := by
  rw [← norm_le_zero_iff]
  refine (norm_le_of_ae_eq_leftRadial hX hR hXsub η (MemLp.coeFn_toLp _) (c := 0) ?_).trans
    (by simp)
  intro r _ _
  simp [lsPhase]

theorem norm_genKernel_taylor_le (z w : ℂ) (hw1 : ‖w - z‖ ≤ 1)
    (hwR : ‖w - z‖ * (2 * R) ≤ 1) :
    ‖genKernel hX hR hXsub η w - genKernel hX hR hXsub η z -
        (w - z) • genKernelDeriv hX hR hXsub η z‖ ≤
      lsTaylorConst z (2 * R) * ‖w - z‖ ^ 2 * ‖leftBaseLp hX hR hXsub η‖ := by
  refine norm_le_of_ae_eq_leftRadial hX hR hXsub η
    (F := fun r => lsPhase w r - lsPhase z r - (w - z) * lsPhaseDeriv z r) ?_
    (fun r h0 h1 => norm_lsPhase_taylor_le z w h0 h1 hw1 hwR)
  filter_upwards [Lp.coeFn_sub (genKernel hX hR hXsub η w - genKernel hX hR hXsub η z)
      ((w - z) • genKernelDeriv hX hR hXsub η z),
    Lp.coeFn_sub (genKernel hX hR hXsub η w) (genKernel hX hR hXsub η z),
    Lp.coeFn_smul (w - z) (genKernelDeriv hX hR hXsub η z),
    (memLp_leftRadialFun hX hR hXsub η (continuous_lsPhase w)
      (fun _ h0 h1 => norm_lsPhase_le w h0 h1)).coeFn_toLp,
    (memLp_leftRadialFun hX hR hXsub η (continuous_lsPhase z)
      (fun _ h0 h1 => norm_lsPhase_le z h0 h1)).coeFn_toLp,
    (memLp_leftRadialFun hX hR hXsub η (continuous_lsPhaseDeriv z)
      (fun _ h0 h1 => norm_lsPhaseDeriv_le z h0 h1)).coeFn_toLp] with p h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply, Pi.smul_apply, genKernel, genKernel,
    genKernelDeriv, h4, h5, h6]
  simp only [leftRadialFun, smul_eq_mul]
  ring

theorem hasDerivAt_genKernel (z : ℂ) :
    HasDerivAt (genKernel hX hR hXsub η) (genKernelDeriv hX hR hXsub η z) z := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set C := lsTaylorConst z (2 * R) * ‖leftBaseLp hX hR hXsub η‖
  have hC : 0 ≤ C := by
    unfold C lsTaylorConst
    have : 0 ≤ 2 * R := by linarith
    positivity
  have hcont : Continuous fun w : ℂ => ‖w - z‖ := (continuous_id.sub continuous_const).norm
  have hev : ∀ᶠ w in 𝓝 z, ‖w - z‖ < min 1 (min (1 / (2 * R)) (c / (C + 1))) := by
    have h0 : (0 : ℝ) < min 1 (min (1 / (2 * R)) (c / (C + 1))) :=
      lt_min one_pos (lt_min (by positivity) (by positivity))
    have := hcont.tendsto z
    simp only [sub_self, norm_zero] at this
    exact this (Iio_mem_nhds h0)
  filter_upwards [hev] with w hw
  have hw1 : ‖w - z‖ ≤ 1 := (hw.trans_le (min_le_left _ _)).le
  have hw2 : ‖w - z‖ < 1 / (2 * R) := hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hw3 : ‖w - z‖ < c / (C + 1) := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hwR : ‖w - z‖ * (2 * R) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hw2; exact hw2.le
  have hb := norm_genKernel_taylor_le hX hR hXsub η z w hw1 hwR
  have hd0 : 0 ≤ ‖w - z‖ := norm_nonneg _
  have hCd : C * ‖w - z‖ ≤ c := by
    rw [lt_div_iff₀ (by positivity)] at hw3
    nlinarith
  calc _ ≤ lsTaylorConst z (2 * R) * ‖w - z‖ ^ 2 * ‖leftBaseLp hX hR hXsub η‖ := hb
    _ = (C * ‖w - z‖) * ‖w - z‖ := by unfold C; ring
    _ ≤ c * ‖w - z‖ := mul_le_mul_of_nonneg_right hCd hd0

theorem differentiable_genKernel : Differentiable ℂ (genKernel hX hR hXsub η) :=
  fun z => (hasDerivAt_genKernel hX hR hXsub η z).differentiableAt

/-- At real frequency the kernel is the Fredholm reduction's `fwdKernel`. -/
theorem leftRadialFun_lsPhase_ofReal (k : ℝ) (p : R3 × R3) :
    leftRadialFun hX (lsPhase (k : ℂ)) η p = fwdKernelFun hX k η p := by
  simp only [leftRadialFun, leftBase, fwdKernelFun, lsPhase, helmholtzGreen3D]
  push_cast
  simp only [mul_zero, zero_mul, Complex.exp_zero]
  ring

theorem genKernel_ofReal (k : ℝ) :
    genKernel hX hR hXsub η (k : ℂ) = fwdKernel hX k hR hXsub η := by
  apply Lp.ext
  filter_upwards [(memLp_leftRadialFun hX hR hXsub η (continuous_lsPhase (k : ℂ))
      (fun _ h0 h1 => norm_lsPhase_le (k : ℂ) h0 h1)).coeFn_toLp,
    (memLp_fwdKernelFun hX k hR hXsub η).coeFn_toLp] with p h1 h2
  rw [genKernel, h1, fwdKernel, h2, leftRadialFun_lsPhase_ofReal]

end LeftKernel

/-! ## Section 2: the complex-frequency operator and its resonances -/

section Operator

variable {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
  (η : SupportedL2 X hX)

/-- **The swapped Lippmann–Schwinger operator at complex frequency** `w`: the Hilbert–Schmidt
operator on `L²(X)` with kernel `w² e^{i w |x - y|} η(x) / (4 π |x - y|)`. -/
def genOp (w : ℂ) : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X) :=
  hsOp (genKernel hX hR hXsub η w)

theorem isCompactOperator_genOp (w : ℂ) : IsCompactOperator (genOp hX hR hXsub η w) :=
  isCompactOperator_hsOp _

theorem genOp_zero : genOp hX hR hXsub η 0 = 0 := by
  rw [genOp, genKernel_zero, map_zero]

theorem norm_genOp_le (w : ℂ) :
    ‖genOp hX hR hXsub η w‖ ≤
      ‖w‖ ^ 2 * Real.exp (‖w‖ * (2 * R)) * ‖leftBaseLp hX hR hXsub η‖ :=
  (norm_hsOp_le _).trans (norm_genKernel_le hX hR hXsub η w)

/-- `w ↦ genOp w` is entire. -/
theorem differentiable_genOp : Differentiable ℂ (genOp hX hR hXsub η) :=
  (hsOp (μ := volX X)).differentiable.comp (differentiable_genKernel hX hR hXsub η)

/-- At real `k`, `genOp k = b_η ∘ a_k` of the Fredholm reduction. -/
theorem genOp_ofReal (k : ℝ) :
    genOp hX hR hXsub η (k : ℂ) = (mulOp hX η).comp (potOp hX k hR hXsub) := by
  rw [mulOp_comp_potOp_eq_hsOp, genOp, genKernel_ofReal]

/-- **Main's forward operator is non-resonant iff `genOp` is**, at every real `k`. -/
theorem isUnit_one_sub_helmholtzVolumeBilin_iff_genOp (k : ℝ) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) ↔
      IsUnit (1 - genOp hX hR hXsub η (k : ℂ)) := by
  rw [helmholtzVolumeBilin_eq_comp hX k hR hXsub η, genOp_ofReal]
  exact ⟨fun h => (isUnit_one_sub_comp_of_isUnit _ _ h).1,
    fun h => (isUnit_one_sub_comp_of_isUnit _ _ h).1⟩

/-- The complex resonance set `{w ∈ ℂ | 1 - genOp w is not invertible}`. -/
def genResonanceSet : Set ℂ := {w | ¬IsUnit (1 - genOp hX hR hXsub η w)}

theorem eventually_not_mem_genResonanceSet (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, w ∉ genResonanceSet hX hR hXsub η := by
  have h := analytic_fredholm (K := genOp hX hR hXsub η) isOpen_univ isPreconnected_univ
    (differentiable_genOp hX hR hXsub η).differentiableOn
    (fun w _ => isCompactOperator_genOp hX hR hXsub η w) (mem_univ 0)
    (by rw [genOp_zero, sub_zero]; exact isUnit_one) z (mem_univ z)
  filter_upwards [h] with w hw using fun h' => h' hw

theorem isClosed_genResonanceSet : IsClosed (genResonanceSet hX hR hXsub η) := by
  have hopen : IsOpen {w : ℂ | IsUnit (1 - genOp hX hR hXsub η w)} :=
    Units.isOpen.preimage (continuous_const.sub (differentiable_genOp hX hR hXsub η).continuous)
  exact hopen.isClosed_compl

theorem finite_genResonanceSet_inter_closedBall (r : ℝ) :
    (genResonanceSet hX hR hXsub η ∩ Metric.closedBall 0 r).Finite := by
  have hc : IsCompact (genResonanceSet hX hR hXsub η ∩ Metric.closedBall 0 r) :=
    (isCompact_closedBall 0 r).inter_left (isClosed_genResonanceSet hX hR hXsub η)
  refine hc.finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
  intro z _
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [eventually_not_mem_genResonanceSet hX hR hXsub η z] with w hw hw'
  exact hw hw'.1

theorem countable_genResonanceSet : (genResonanceSet hX hR hXsub η).Countable := by
  have h : genResonanceSet hX hR hXsub η =
      ⋃ n : ℕ, genResonanceSet hX hR hXsub η ∩ Metric.closedBall 0 n := by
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
    (finite_genResonanceSet_inter_closedBall hX hR hXsub η n).countable

end Operator

/-! ## Section 3: real resonant frequencies of an arbitrary `L²` contrast -/

section RealFrequency

variable {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
  (η : SupportedL2 X hX)

/-- The **real resonant frequencies** of `η`: `{k ∈ ℝ | 1 - V_k(η) is not invertible on L^∞(X)}`. -/
def realResonanceSet : Set ℝ := {k | ¬IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)}

theorem realResonanceSet_eq_preimage :
    realResonanceSet hX hR hXsub η = (fun k : ℝ => (k : ℂ)) ⁻¹' genResonanceSet hX hR hXsub η := by
  ext k
  simp only [realResonanceSet, genResonanceSet, mem_ofPred_eq, mem_preimage,
    isUnit_one_sub_helmholtzVolumeBilin_iff_genOp]

/-- **Analytic Fredholm in the frequency: countably many real resonances.** For EVERY contrast
`η ∈ L²(X)` (no sign, size or boundedness condition), `1 - V_k(η)` is invertible on `L^∞(X)` for
all real `k` outside a countable set. -/
theorem countable_realResonanceSet : (realResonanceSet hX hR hXsub η).Countable := by
  rw [realResonanceSet_eq_preimage]
  exact (countable_genResonanceSet hX hR hXsub η).preimage Complex.ofReal_injective

theorem isClosed_realResonanceSet : IsClosed (realResonanceSet hX hR hXsub η) := by
  rw [realResonanceSet_eq_preimage]
  exact (isClosed_genResonanceSet hX hR hXsub η).preimage Complex.continuous_ofReal

/-- **Finitely many real resonances in every bounded frequency window.** -/
theorem finite_realResonanceSet_inter_closedBall (r : ℝ) :
    (realResonanceSet hX hR hXsub η ∩ Metric.closedBall 0 r).Finite := by
  have hsub : realResonanceSet hX hR hXsub η ∩ Metric.closedBall 0 r ⊆
      (fun k : ℝ => (k : ℂ)) ⁻¹' (genResonanceSet hX hR hXsub η ∩ Metric.closedBall 0 r) := by
    rintro k ⟨hk, hr⟩
    rw [realResonanceSet_eq_preimage] at hk
    refine ⟨hk, ?_⟩
    simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right, Complex.norm_real]
      using hr
  exact ((finite_genResonanceSet_inter_closedBall hX hR hXsub η r).preimage
    Complex.ofReal_injective.injOn).subset hsub

/-- **Explicit low-frequency band without resonances:** `1 - V_k(η)` is invertible as soon as
`k² e^{2 R |k|} ‖G₀(x - y) η(x)‖_{L²(X × X)} < 1`. -/
theorem isUnit_one_sub_helmholtzVolumeBilin_of_small (k : ℝ)
    (hk : k ^ 2 * Real.exp (|k| * (2 * R)) * ‖leftBaseLp hX hR hXsub η‖ < 1) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) := by
  rw [isUnit_one_sub_helmholtzVolumeBilin_iff_genOp]
  refine (Units.oneSub _ ((norm_genOp_le hX hR hXsub η (k : ℂ)).trans_lt ?_)).isUnit
  rwa [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem isUnit_of_not_mem_realResonanceSet {k : ℝ} (hk : k ∉ realResonanceSet hX hR hXsub η) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) :=
  not_not.mp hk

/-- **Unique forward field for an arbitrary `L²` contrast at a non-resonant frequency.** -/
theorem existsUnique_lippmannSchwinger_of_not_mem {k : ℝ}
    (hk : k ∉ realResonanceSet hX hR hXsub η) (u₀ : LInfR3 X) :
    ∃! u : LInfR3 X, u = u₀ + helmholtzVolumeBilin k hX hR hXsub η u := by
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp
    (isUnit_of_not_mem_realResonanceSet hX hR hXsub η hk)
  obtain ⟨u, hu, huniq⟩ := hbij.existsUnique u₀
  refine ⟨u, ?_, fun v hv => huniq v ?_⟩
  · have h : u - helmholtzVolumeBilin k hX hR hXsub η u = u₀ := by simpa using hu
    exact sub_eq_iff_eq_add.mp h
  · have h : v - helmholtzVolumeBilin k hX hR hXsub η v = u₀ := sub_eq_iff_eq_add.mpr hv
    simpa using h

/-- **The downstream hypothesis at a non-resonant frequency:** main's `helmholtz3DSystem` (any
direction `θ`, any mask `Y`) is non-resonant for every `L²` contrast off its countable set of
real resonant frequencies. -/
theorem isUnit_one_sub_helmholtz3DSystem_G_of_not_mem {k : ℝ} (θ : R3) {Y : Set R3}
    (hY : MeasurableSet Y) (hk : k ∉ realResonanceSet hX hR hXsub η) :
    IsUnit (1 - (helmholtz3DSystem k θ hX hY hR hXsub).G η) :=
  isUnit_of_not_mem_realResonanceSet hX hR hXsub η hk

/-- **Consistency with the passive theorem (#749):** a passive contrast has no positive resonant
frequency. -/
theorem realResonanceSet_inter_Ioi_eq_empty_of_passive (hp : IsPassiveL2 η) :
    realResonanceSet hX hR hXsub η ∩ Ioi 0 = ∅ := by
  ext k
  simp only [mem_inter_iff, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
  intro hk hpos
  exact hk (ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX
    hpos hR hXsub η hp)

end RealFrequency

/-! ## Section 4: plane-wave uniqueness for non-passive `L²` contrasts -/

section Uniqueness

variable {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

/-- **Plane-wave far-field uniqueness for arbitrary `L²` contrasts at generic `k`.** For any two
contrasts `η₁, η₂ ∈ L²(X)` (active, passive or mixed; no size bound) there is a countable set
`S ⊆ ℝ` of exceptional frequencies such that equal plane-wave far fields `A(ω; θ)` for all
`θ, ω ∈ S²` at ONE `k > 0`, `k ∉ S`, force `η₁ = η₂`. -/
theorem planeWave_farField_uniqueness_generic_L2 (η₁ η₂ : SupportedL2 X hX) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ k : ℝ, 0 < k → k ∉ S →
      SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂ → η₁ = η₂ := by
  refine ⟨realResonanceSet hX hR hXsub η₁ ∪ realResonanceSet hX hR hXsub η₂,
    (countable_realResonanceSet hX hR hXsub η₁).union (countable_realResonanceSet hX hR hXsub η₂),
    fun k hk hS hdata => ?_⟩
  simp only [mem_union, not_or] at hS
  exact planeWave_farField_uniqueness_L2 hk hX hR hXsub η₁ η₂
    (isUnit_of_not_mem_realResonanceSet hX hR hXsub η₁ hS.1)
    (isUnit_of_not_mem_realResonanceSet hX hR hXsub η₂ hS.2) hdata

/-- **Multi-frequency uniqueness for arbitrary `L²` contrasts:** equal plane-wave far fields at
every frequency of an uncountable set `K ⊆ (0, ∞)` (for instance any nonempty open interval)
force `η₁ = η₂`. No passivity, size or non-resonance hypothesis. -/
theorem planeWave_farField_uniqueness_of_uncountable_L2 (η₁ η₂ : SupportedL2 X hX) {K : Set ℝ}
    (hK : ¬K.Countable) (hpos : ∀ k ∈ K, 0 < k)
    (hdata : ∀ k ∈ K, SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂) : η₁ = η₂ := by
  obtain ⟨S, hS, hu⟩ := planeWave_farField_uniqueness_generic_L2 hX hR hXsub η₁ η₂
  obtain ⟨k, hkK, hkS⟩ : (K \ S).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    exact hK (hS.mono h)
  exact hu k (hpos k hkK) hkS (hdata k hkK)

/-- **Interval version:** equal plane-wave far fields on a frequency band `(a, b)`, `0 ≤ a < b`,
determine any `L²` contrast. -/
theorem planeWave_farField_uniqueness_of_Ioo_L2 (η₁ η₂ : SupportedL2 X hX) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hdata : ∀ k ∈ Ioo a b, SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂) : η₁ = η₂ :=
  planeWave_farField_uniqueness_of_uncountable_L2 hX hR hXsub η₁ η₂
    (fun h => by
      have h0 := h.measure_zero volume
      rw [Real.volume_Ioo] at h0
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h0)
    (fun k (hk : k ∈ Ioo a b) => ha.trans_lt hk.1) hdata

/-- **Low-frequency uniqueness without exceptional set:** at any `k > 0` in the explicit Born band
of both contrasts, equal plane-wave far fields force `η₁ = η₂`. -/
theorem planeWave_farField_uniqueness_of_small_L2 (η₁ η₂ : SupportedL2 X hX) {k : ℝ} (hk : 0 < k)
    (h₁ : k ^ 2 * Real.exp (|k| * (2 * R)) * ‖leftBaseLp hX hR hXsub η₁‖ < 1)
    (h₂ : k ^ 2 * Real.exp (|k| * (2 * R)) * ‖leftBaseLp hX hR hXsub η₂‖ < 1)
    (hdata : SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂) : η₁ = η₂ :=
  planeWave_farField_uniqueness_L2 hk hX hR hXsub η₁ η₂
    (isUnit_one_sub_helmholtzVolumeBilin_of_small hX hR hXsub η₁ k h₁)
    (isUnit_one_sub_helmholtzVolumeBilin_of_small hX hR hXsub η₂ k h₂) hdata

end Uniqueness

end MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND
