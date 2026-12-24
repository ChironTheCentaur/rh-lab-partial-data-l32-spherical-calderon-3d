/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D

/-!
# The Bounded-Contrast Neumann Series (rung R4a)

For a bounded measurable contrast `q` on `D_ρ`, a smooth cut-off `χ` supported in `{|z| ≤ r}`,
`r < ρ`, a centre `z₀`, a phase parameter `σ` and a constant `c`, the Cârstea–Wang Neumann
operator and initial correction are
`S W = ∂⁻¹(e^{2iσψ} χ ∂̄⁻¹(e^{-2iσψ} (-q/4) W))`, `B = ∂⁻¹(e^{2iσψ} χ (∂̄⁻¹(-q/4) - c))`,
as operators on `L²(D_ρ)` (`neumannOp`, `neumannInit`). The remainder `W = Σ_j S^j B` solves
`W = B + S W`; with it `u = e^{τ(z-z₀)²} + e^{τ conj (z-z₀)²} W` is the bounded-contrast CGO
solution (the weak PDE is rung R4b).

* `ae_norm_neumannOp_le`: `|S U| ≤ (Q/4) K κ_b |σ|^{-1/2}` a.e. when `|U| ≤ K` a.e.;
* `ae_norm_neumannInit_le`, `norm_neumannInit_le`: `|B| ≤ supConst · |σ|^{-1/2}` a.e. and
  `‖B‖₂ ≤ sobConst · |σ|^{-6/11}`;
* `neumannSol_eq`: `W = B + S W` once `(Q/4) κ_b |σ|^{-1/2} ≤ 1/2`;
* `ae_norm_neumannSol_le`: `|W| ≤ 2 supConst · |σ|^{-1/2}` a.e.;
* `norm_neumannSol_le`: `‖W‖_{L²(D_ρ)} ≤ (sobConst_B + sobConst_S) · |σ|^{-6/11}`;
* `exists_neumannSol`: the packaged statement, constants independent of `z₀`, `σ` and of `c`
  beyond a bound on `|c|`.

## References

* C. Cârstea, J.-N. Wang, arXiv:2609.28046 (2026, unreviewed), Lemma 4.1 and Prop. 4.2.
* E. Blåsten, O. Imanuvilov, M. Yamamoto, Inverse Probl. Imaging 9 (2015).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Real Complex
open scoped ComplexConjugate ENNReal NNReal
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
open MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D

namespace MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D

/-! ### Generalities: a.e. bounds in `L²` -/

section General
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **A.e. bounds are closed in `L²`.** -/
theorem ae_norm_le_of_tendsto {f : ℕ → Lp ℂ 2 μ} {g : Lp ℂ 2 μ}
    (hfg : Tendsto f atTop (𝓝 g)) {K : ℝ} (hK : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ K) :
    ∀ᵐ x ∂μ, ‖g x‖ ≤ K := by
  have hm : TendstoInMeasure μ (fun n => (f n : α → ℂ)) atTop g :=
    tendstoInMeasure_of_tendsto_Lp hfg
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.2 hK, hns] with x hx hlim
  exact le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hlim) fun n => hx (ns n)

/-- `‖f‖_{L²(μ)} ≤ μ(α)^{1/2} K` when `|f| ≤ K` a.e., `μ` finite. -/
theorem norm_le_of_ae_bound [IsFiniteMeasure μ] (f : Lp ℂ 2 μ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᵐ x ∂μ, ‖f x‖ ≤ K) : ‖f‖ ≤ (μ univ).toReal ^ (1 / 2 : ℝ) * K := by
  rw [Lp.norm_def]
  have h := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable f) hK
  have hfin : (μ univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ univ)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) h).trans
    (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0, ← ENNReal.toReal_rpow]
  norm_num

end General

/-! ### The operators -/

section Ops
variable {ρ : ℝ} (z₀ : ℂ) (σ : ℝ)
variable {q : ℂ → ℂ} (hq : Measurable q) {Q : ℝ≥0} (hQ : ∀ z, ‖q z‖ ≤ Q)
variable {χ : ℂ → ℂ} (hχm : Measurable χ) {Cχ : ℝ≥0} (hCχ : ∀ z, ‖χ z‖ ≤ Cχ)

/-- The inner multiplier `e^{-2iσψ} (-q/4)`. -/
def innerMult (z₀ : ℂ) (σ : ℝ) (q : ℂ → ℂ) (z : ℂ) : ℂ :=
  bukhgeimPhase z₀ (-σ) z * (-(1 / 4 : ℂ) * q z)

/-- The outer multiplier `e^{2iσψ} χ`. -/
def outerMult (z₀ : ℂ) (σ : ℝ) (χ : ℂ → ℂ) (z : ℂ) : ℂ := bukhgeimPhase z₀ σ z * χ z

omit hχm hCχ in
include hq in
theorem measurable_innerMult : Measurable (innerMult z₀ σ q) :=
  (measurable_bukhgeimPhase z₀ (-σ)).mul (measurable_const.mul hq)

omit hχm hCχ in
theorem norm_innerMult (z : ℂ) : ‖innerMult z₀ σ q z‖ = ‖q z‖ / 4 := by
  rw [innerMult, norm_mul, norm_bukhgeimPhase, one_mul, norm_mul]
  norm_num; ring

omit hq hχm hCχ in
include hQ in
theorem norm_innerMult_le (z : ℂ) : ‖innerMult z₀ σ q z‖ ≤ Q := by
  rw [norm_innerMult]; linarith [hQ z, norm_nonneg (q z)]

omit hq hQ hCχ in
include hχm in
theorem measurable_outerMult : Measurable (outerMult z₀ σ χ) :=
  (measurable_bukhgeimPhase z₀ σ).mul hχm

omit hq hQ hχm in
include hCχ in
theorem norm_outerMult_le (z : ℂ) : ‖outerMult z₀ σ χ z‖ ≤ Cχ := by
  rw [outerMult, norm_mul, norm_bukhgeimPhase, one_mul]; exact hCχ z

/-- **The Neumann operator** `S W = ∂⁻¹(e^{2iσψ} χ ∂̄⁻¹(e^{-2iσψ} (-q/4) W))` on `L²(D_ρ)`. -/
def neumannOp (ρ : ℝ) : Lp ℂ 2 (μD ρ) →L[ℂ] Lp ℂ 2 (μD ρ) :=
  dInv ρ ∘L mulOp (measurable_outerMult z₀ σ hχm) (norm_outerMult_le z₀ σ hCχ) ∘L dbarInv ρ ∘L
    mulOp (measurable_innerMult z₀ σ hq) (norm_innerMult_le z₀ σ hQ)

/-- The contrast `-q/4` as an element of `L²(D_ρ)`. -/
def qLp (ρ : ℝ) : Lp ℂ 2 (μD ρ) :=
  mulOp (g := fun z => -(1 / 4 : ℂ) * q z) (M := Q) (measurable_const.mul hq)
    (fun z => by
      rw [norm_mul]; norm_num; linarith [hQ z, norm_nonneg (q z)]) (oneLp ρ)

/-- **The initial correction** `B = ∂⁻¹(e^{2iσψ} χ (∂̄⁻¹(-q/4) - c))` on `L²(D_ρ)`. -/
def neumannInit (ρ : ℝ) (c : ℂ) : Lp ℂ 2 (μD ρ) :=
  dInv ρ (mulOp (measurable_outerMult z₀ σ hχm) (norm_outerMult_le z₀ σ hCχ)
    (dbarInv ρ (qLp hq hQ ρ) - c • oneLp ρ))

omit hχm hCχ in
theorem qLp_ae_eq : (qLp hq hQ ρ : ℂ → ℂ) =ᵐ[μD ρ] fun z => -(1 / 4 : ℂ) * q z := by
  filter_upwards [mulOp_ae_eq (g := fun z => -(1 / 4 : ℂ) * q z) (M := Q) (measurable_const.mul hq)
    (fun z => by rw [norm_mul]; norm_num; linarith [hQ z, norm_nonneg (q z)]) (oneLp ρ),
    oneLp_ae_eq ρ] with z h1 h2
  rw [qLp, h1, h2, mul_one]

omit hχm hCχ in
theorem ae_norm_qLp_le : ∀ᵐ z ∂μD ρ, ‖(qLp hq hQ ρ : ℂ → ℂ) z‖ ≤ (Q : ℝ) / 4 := by
  filter_upwards [qLp_ae_eq hq hQ] with z hz
  rw [hz, norm_mul]; norm_num; linarith [hQ z]

/-- An `L²(D_ρ)` element whose function is a Cauchy-type integral of `u` a.e. -/
theorem kernelApply_congr {k : ℂ × ℂ → ℂ} {u v : ℂ → ℂ} (h : u =ᵐ[μD ρ] v) :
    kernelApply (μD ρ) k u = kernelApply (μD ρ) k v :=
  funext fun z => kernelApply_congr_right h z

/-- `S U` is the R3b step with data `e^{-2iσψ}(-q/4) U`. -/
theorem neumannOp_ae_eq (U : Lp ℂ 2 (μD ρ)) :
    (neumannOp z₀ σ hq hQ hχm hCχ ρ U : ℂ → ℂ) =ᵐ[μD ρ]
      kernelApply (μD ρ) conjCauchyKernel (fun ζ => bukhgeimPhase z₀ σ ζ *
        (χ ζ * cauchyT ρ (mulOp (measurable_innerMult z₀ σ hq) (norm_innerMult_le z₀ σ hQ) U :
          ℂ → ℂ) ζ)) := by
  set V := mulOp (μ := μD ρ) (measurable_innerMult z₀ σ hq) (norm_innerMult_le z₀ σ hQ) U
  filter_upwards [dInv_ae_eq ρ (mulOp (measurable_outerMult z₀ σ hχm)
    (norm_outerMult_le z₀ σ hCχ) (dbarInv ρ V))] with z hz
  change (dInv ρ (mulOp (measurable_outerMult z₀ σ hχm) (norm_outerMult_le z₀ σ hCχ)
    (dbarInv ρ V)) : ℂ → ℂ) z = _
  rw [hz]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae_eq (measurable_outerMult z₀ σ hχm) (norm_outerMult_le z₀ σ hCχ)
    (dbarInv ρ V), dbarInv_ae_eq ρ V] with ζ h1 h2
  rw [h1, h2, outerMult, mul_assoc]
  rfl

/-- `B` is the R3b step with data `-q/4` and constant `c`. -/
theorem neumannInit_ae_eq (c : ℂ) :
    (neumannInit z₀ σ hq hQ hχm hCχ ρ c : ℂ → ℂ) =ᵐ[μD ρ]
      kernelApply (μD ρ) conjCauchyKernel (fun ζ => bukhgeimPhase z₀ σ ζ *
        (χ ζ * (cauchyT ρ (qLp hq hQ ρ : ℂ → ℂ) ζ - c))) := by
  set D := dbarInv ρ (qLp hq hQ ρ) - c • oneLp ρ
  filter_upwards [dInv_ae_eq ρ (mulOp (measurable_outerMult z₀ σ hχm)
    (norm_outerMult_le z₀ σ hCχ) D)] with z hz
  change (dInv ρ (mulOp (measurable_outerMult z₀ σ hχm) (norm_outerMult_le z₀ σ hCχ) D) :
    ℂ → ℂ) z = _
  rw [hz]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae_eq (measurable_outerMult z₀ σ hχm) (norm_outerMult_le z₀ σ hCχ) D,
    Lp.coeFn_sub (dbarInv ρ (qLp hq hQ ρ)) (c • oneLp ρ), dbarInv_ae_eq ρ (qLp hq hQ ρ),
    Lp.coeFn_smul c (oneLp ρ), oneLp_ae_eq ρ] with ζ h1 h2 h3 h4 h5
  rw [h1, h2, Pi.sub_apply, h3, h4, Pi.smul_apply, h5, outerMult, smul_eq_mul, mul_one, mul_assoc]
  rfl

end Ops

/-! ### Bounds of one step -/

section Bounds
variable {ρ r : ℝ} (z₀ : ℂ) {σ : ℝ}
variable {q : ℂ → ℂ} (hq : Measurable q) {Q : ℝ≥0} (hQ : ∀ z, ‖q z‖ ≤ Q)
variable {χ : ℂ → ℂ} {Cχ : ℝ≥0} (hCχ : ∀ z, ‖χ z‖ ≤ Cχ)

/-- The contraction constant `κ_b` of R3b (independent of `z₀`, `σ`, the data). -/
def stepConst (ρ b : ℝ) (Cχ C'χ : ℝ) : ℝ :=
  supConst ρ b (Cχ * cauchySup ρ) (cutDerivConst ρ b Cχ C'χ 1 0)

theorem stepConst_nonneg {ρ b Cχ C'χ : ℝ} (hρ : 0 ≤ ρ) (hb : 2 < b) (hCχ : 0 ≤ Cχ)
    (hC'χ : 0 ≤ C'χ) : 0 ≤ stepConst ρ b Cχ C'χ :=
  supConst_nonneg hρ hb (mul_nonneg hCχ (cauchySup_nonneg ρ))
    (cutDerivConst_nonneg 0 (by linarith) hCχ hC'χ zero_le_one)

omit hq in
include hQ in
theorem ae_norm_innerMul_le (U : Lp ℂ 2 (μD ρ)) {K : ℝ}
    (hK : ∀ᵐ ζ ∂μD ρ, ‖U ζ‖ ≤ K) (hq' : Measurable q) :
    ∀ᵐ ζ ∂μD ρ, ‖(mulOp (measurable_innerMult z₀ σ hq') (norm_innerMult_le z₀ σ hQ) U :
      ℂ → ℂ) ζ‖ ≤ (Q : ℝ) / 4 * K := by
  filter_upwards [mulOp_ae_eq (measurable_innerMult z₀ σ hq') (norm_innerMult_le z₀ σ hQ) U, hK]
    with ζ h1 h2
  rw [h1, norm_mul, norm_innerMult]
  exact mul_le_mul (by linarith [hQ ζ]) h2 (norm_nonneg _) (by positivity)

/-- **Sup bound of the Neumann operator**: `|S U| ≤ (Q/4) K κ_b |σ|^{-1/2}` a.e. on `D_ρ`. -/
theorem ae_norm_neumannOp_le (hρ : 0 < ρ) (hrρ : r < ρ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : ∀ z, r < ‖z‖ → χ z = 0) {C'χ : ℝ} (hC'χ : ∀ z, ‖dz χ z‖ ≤ C'χ) {b : ℝ}
    (hb : 2 < b) (hσ : σ ≠ 0) (U : Lp ℂ 2 (μD ρ)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᵐ ζ ∂μD ρ, ‖U ζ‖ ≤ K) :
    ∀ᵐ z ∂μD ρ, ‖(neumannOp z₀ σ hq hQ hχ.continuous.measurable hCχ ρ U : ℂ → ℂ) z‖ ≤
      (Q : ℝ) / 4 * K * stepConst ρ b Cχ C'χ * |σ| ^ (-(1 / 2 : ℝ)) := by
  have hV := ae_norm_innerMul_le z₀ (σ := σ) hQ U hK hq
  have h := ae_norm_step_le_mul hρ hrρ hχ hχs _ (by positivity) hV (Cχ := Cχ) hCχ hC'χ hb hσ z₀
  filter_upwards [neumannOp_ae_eq z₀ σ hq hQ hχ.continuous.measurable hCχ U, h] with z h1 h2
  rw [h1]; exact h2

/-- **Sup bound of the initial correction**: `|B| ≤ supConst ρ b M N |σ|^{-1/2}` a.e. -/
theorem ae_norm_neumannInit_le (hρ : 0 < ρ) (hrρ : r < ρ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : ∀ z, r < ‖z‖ → χ z = 0) {C'χ : ℝ} (hC'χ : ∀ z, ‖dz χ z‖ ≤ C'χ) {b : ℝ}
    (hb : 2 < b) (hσ : σ ≠ 0) (c : ℂ) :
    ∀ᵐ z ∂μD ρ, ‖(neumannInit z₀ σ hq hQ hχ.continuous.measurable hCχ ρ c : ℂ → ℂ) z‖ ≤
      supConst ρ b (Cχ * (cauchySup ρ * ((Q : ℝ) / 4) + ‖c‖))
        (cutDerivConst ρ b Cχ C'χ ((Q : ℝ) / 4) c) * |σ| ^ (-(1 / 2 : ℝ)) := by
  have h := ae_norm_step_le hρ hrρ hχ hχs (qLp hq hQ ρ) (by positivity) (ae_norm_qLp_le hq hQ) c
    (Cχ := Cχ) hCχ hC'χ hb hσ z₀
  filter_upwards [neumannInit_ae_eq z₀ σ hq hQ hχ.continuous.measurable hCχ c, h] with z h1 h2
  rw [h1]; exact h2

/-- **`L²` bound of the initial correction**: `‖B‖ ≤ sobConst ρ M N₂ |σ|^{-6/11}`, `|σ| ≥ 1`. -/
theorem norm_neumannInit_le (hρ : 0 < ρ) (hrρ : r < ρ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : ∀ z, r < ‖z‖ → χ z = 0) {C'χ : ℝ} (hC'χ : ∀ z, ‖dz χ z‖ ≤ C'χ)
    (hσ1 : 1 ≤ |σ|) (c : ℂ) :
    ‖neumannInit z₀ σ hq hQ hχ.continuous.measurable hCχ ρ c‖ ≤
      sobConst ρ (Cχ * (cauchySup ρ * ((Q : ℝ) / 4) + ‖c‖))
        (cutDerivConst ρ 2 Cχ C'χ ((Q : ℝ) / 4) c) * |σ| ^ (-(6 / 11 : ℝ)) := by
  have h := eLpNorm_step_le hρ hrρ hχ hχs (qLp hq hQ ρ) (by positivity) (ae_norm_qLp_le hq hQ) c
    (Cχ := Cχ) hCχ hC'χ hσ1 z₀
  rw [Lp.norm_def, eLpNorm_congr_ae (neumannInit_ae_eq z₀ σ hq hQ hχ.continuous.measurable hCχ c)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (le_of_eq ?_)
  rw [ENNReal.toReal_ofReal]
  have := discVol_nonneg ρ; have := cauchySup_nonneg ρ
  have hC'χ0 : 0 ≤ C'χ := (norm_nonneg _).trans (hC'χ 0)
  exact mul_nonneg (sobConst_nonneg hρ.le (by positivity)
    (cutDerivConst_nonneg c one_le_two (by positivity) hC'χ0 (by positivity))) (by positivity)

/-- **`L²` bound of the Neumann operator on bounded data**:
`‖S U‖ ≤ sobConst ρ (Cχ cauchySup (Q/4) K) N₂ |σ|^{-6/11}`, `|σ| ≥ 1`. -/
theorem norm_neumannOp_le (hρ : 0 < ρ) (hrρ : r < ρ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : ∀ z, r < ‖z‖ → χ z = 0) {C'χ : ℝ} (hC'χ : ∀ z, ‖dz χ z‖ ≤ C'χ)
    (hσ1 : 1 ≤ |σ|) (U : Lp ℂ 2 (μD ρ)) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ᵐ ζ ∂μD ρ, ‖U ζ‖ ≤ K) :
    ‖neumannOp z₀ σ hq hQ hχ.continuous.measurable hCχ ρ U‖ ≤
      sobConst ρ (Cχ * (cauchySup ρ * ((Q : ℝ) / 4 * K) + ‖(0 : ℂ)‖))
        (cutDerivConst ρ 2 Cχ C'χ ((Q : ℝ) / 4 * K) 0) * |σ| ^ (-(6 / 11 : ℝ)) := by
  have hV := ae_norm_innerMul_le z₀ (σ := σ) hQ U hK hq
  have h := eLpNorm_step_le hρ hrρ hχ hχs _ (by positivity) hV 0 (Cχ := Cχ) hCχ hC'χ hσ1 z₀
  simp only [sub_zero] at h
  rw [Lp.norm_def, eLpNorm_congr_ae (neumannOp_ae_eq z₀ σ hq hQ hχ.continuous.measurable hCχ U)]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (le_of_eq ?_)
  rw [ENNReal.toReal_ofReal]
  have := discVol_nonneg ρ; have := cauchySup_nonneg ρ
  have hC'χ0 : 0 ≤ C'χ := (norm_nonneg _).trans (hC'χ 0)
  exact mul_nonneg (sobConst_nonneg hρ.le (by positivity)
    (cutDerivConst_nonneg 0 one_le_two (by positivity) hC'χ0 (by positivity))) (by positivity)

end Bounds


/-! ### The series -/

section Series
variable {ρ r : ℝ} (z₀ : ℂ) {σ : ℝ}
variable {q : ℂ → ℂ} (hq : Measurable q) {Q : ℝ≥0} (hQ : ∀ z, ‖q z‖ ≤ Q)
variable {χ : ℂ → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {Cχ : ℝ≥0} (hCχ : ∀ z, ‖χ z‖ ≤ Cχ)
variable (c : ℂ)

/-- **The remainder** `W = Σ_j S^j B` (an `L²(D_ρ)` element; `0` if the series diverges). -/
def neumannSol (σ ρ : ℝ) : Lp ℂ 2 (μD ρ) :=
  ∑' n, (neumannOp z₀ σ hq hQ hχ.continuous.measurable hCχ ρ ^ n)
    (neumannInit z₀ σ hq hQ hχ.continuous.measurable hCχ ρ c)

/-- The sup constant of the initial correction. -/
def initSup (ρ b : ℝ) (Cχ C'χ Q : ℝ) (c : ℂ) : ℝ :=
  supConst ρ b (Cχ * (cauchySup ρ * (Q / 4) + ‖c‖)) (cutDerivConst ρ b Cχ C'χ (Q / 4) c)

theorem initSup_nonneg {ρ b Cχ C'χ Q : ℝ} (c : ℂ) (hρ : 0 ≤ ρ) (hb : 2 < b) (hCχ : 0 ≤ Cχ)
    (hC'χ : 0 ≤ C'χ) (hQ : 0 ≤ Q) : 0 ≤ initSup ρ b Cχ C'χ Q c := by
  have := cauchySup_nonneg ρ
  exact supConst_nonneg hρ hb (by positivity)
    (cutDerivConst_nonneg c (by linarith) hCχ hC'χ (by positivity))

variable (hρ : 0 < ρ) (hrρ : r < ρ) (hχs : ∀ z, r < ‖z‖ → χ z = 0) {C'χ : ℝ}
  (hC'χ : ∀ z, ‖dz χ z‖ ≤ C'χ) {b : ℝ} (hb : 2 < b) (hσ : σ ≠ 0)
  (hsmall : (Q : ℝ) / 4 * stepConst ρ b Cχ C'χ * |σ| ^ (-(1 / 2 : ℝ)) ≤ 1 / 2)
include hρ hrρ hχs hC'χ hb hσ hsmall

/-- **Geometric decay of the iterates**: `|S^n B| ≤ initSup · |σ|^{-1/2} · 2^{-n}` a.e. -/
theorem ae_norm_iterate_le (n : ℕ) :
    ∀ᵐ z ∂μD ρ, ‖((neumannOp z₀ σ hq hQ hχ.continuous.measurable hCχ ρ ^ n)
      (neumannInit z₀ σ hq hQ hχ.continuous.measurable hCχ ρ c) : ℂ → ℂ) z‖ ≤
      initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) * (1 / 2) ^ n := by
  have hC'χ0 : 0 ≤ C'χ := (norm_nonneg _).trans (hC'χ 0)
  have hKB : 0 ≤ initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (initSup_nonneg c hρ.le hb Cχ.2 hC'χ0 Q.2) (by positivity)
  induction n with
  | zero =>
    simpa [initSup] using ae_norm_neumannInit_le z₀ hq hQ hCχ hρ hrρ hχ hχs hC'χ hb hσ c
  | succ n ih =>
    rw [pow_succ']
    change ∀ᵐ z ∂μD ρ, ‖((neumannOp z₀ σ hq hQ hχ.continuous.measurable hCχ ρ)
      ((neumannOp z₀ σ hq hQ hχ.continuous.measurable hCχ ρ ^ n)
        (neumannInit z₀ σ hq hQ hχ.continuous.measurable hCχ ρ c)) : ℂ → ℂ) z‖ ≤ _
    have hK0 : 0 ≤ initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) * (1 / 2) ^ n := by positivity
    filter_upwards [ae_norm_neumannOp_le z₀ hq hQ hCχ hρ hrρ hχ hχs hC'χ hb hσ _ hK0 ih]
      with z hz
    refine hz.trans ?_
    have hκ := stepConst_nonneg hρ.le hb Cχ.2 hC'χ0
    calc (Q : ℝ) / 4 * (initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) * (1 / 2) ^ n) *
          stepConst ρ b Cχ C'χ * |σ| ^ (-(1 / 2 : ℝ))
        = ((Q : ℝ) / 4 * stepConst ρ b Cχ C'χ * |σ| ^ (-(1 / 2 : ℝ))) *
          (initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) * (1 / 2) ^ n) := by ring
      _ ≤ 1 / 2 * (initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) * (1 / 2) ^ n) :=
        mul_le_mul_of_nonneg_right hsmall hK0
      _ = _ := by rw [pow_succ]; ring

theorem norm_iterate_le (n : ℕ) :
    ‖(neumannOp z₀ σ hq hQ hχ.continuous.measurable hCχ ρ ^ n)
      (neumannInit z₀ σ hq hQ hχ.continuous.measurable hCχ ρ c)‖ ≤
      (μD ρ univ).toReal ^ (1 / 2 : ℝ) *
        (initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ))) * (1 / 2) ^ n := by
  have hC'χ0 : 0 ≤ C'χ := (norm_nonneg _).trans (hC'χ 0)
  have hKB : 0 ≤ initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (initSup_nonneg c hρ.le hb Cχ.2 hC'χ0 Q.2) (by positivity)
  have := norm_le_of_ae_bound _ (by positivity)
    (ae_norm_iterate_le z₀ hq hQ hχ hCχ c hρ hrρ hχs hC'χ hb hσ hsmall n)
  rw [mul_assoc]; exact this

theorem summable_iterate :
    Summable fun n => (neumannOp z₀ σ hq hQ hχ.continuous.measurable hCχ ρ ^ n)
      (neumannInit z₀ σ hq hQ hχ.continuous.measurable hCχ ρ c) :=
  Summable.of_norm_bounded
    ((summable_geometric_two).mul_left
      ((μD ρ univ).toReal ^ (1 / 2 : ℝ) * (initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)))))
    (fun n => by
      simpa [one_div] using norm_iterate_le z₀ hq hQ hχ hCχ c hρ hrρ hχs hC'χ hb hσ hsmall n)

/-- **The remainder solves the Neumann equation** `W = B + S W`. -/
theorem neumannSol_eq :
    neumannSol z₀ hq hQ hχ hCχ c σ ρ = neumannInit z₀ σ hq hQ hχ.continuous.measurable hCχ ρ c +
      neumannOp z₀ σ hq hQ hχ.continuous.measurable hCχ ρ (neumannSol z₀ hq hQ hχ hCχ c σ ρ) := by
  have hs := summable_iterate z₀ hq hQ hχ hCχ c hρ hrρ hχs hC'χ hb hσ hsmall
  unfold neumannSol
  rw [ContinuousLinearMap.map_tsum _ hs, hs.tsum_eq_zero_add]
  congr 1
  refine tsum_congr fun n => ?_
  rw [pow_succ']; rfl

/-- **Sup bound of the remainder**: `|W| ≤ 2 initSup · |σ|^{-1/2}` a.e. on `D_ρ`. -/
theorem ae_norm_neumannSol_le :
    ∀ᵐ z ∂μD ρ, ‖(neumannSol z₀ hq hQ hχ hCχ c σ ρ : ℂ → ℂ) z‖ ≤
      2 * initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) := by
  have hC'χ0 : 0 ≤ C'χ := (norm_nonneg _).trans (hC'χ 0)
  have hKB : 0 ≤ initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (initSup_nonneg c hρ.le hb Cχ.2 hC'χ0 Q.2) (by positivity)
  have hs := summable_iterate z₀ hq hQ hχ hCχ c hρ hrρ hχs hC'χ hb hσ hsmall
  set T := neumannOp z₀ σ hq hQ hχ.continuous.measurable hCχ ρ
  set B := neumannInit z₀ σ hq hQ hχ.continuous.measurable hCχ ρ c
  have hpart : ∀ N, ∀ᵐ z ∂μD ρ, ‖((∑ n ∈ Finset.range N, (T ^ n) B : Lp ℂ 2 (μD ρ)) :
      ℂ → ℂ) z‖ ≤ initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) *
        ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n := by
    intro N
    induction N with
    | zero =>
      filter_upwards [Lp.coeFn_zero ℂ 2 (μD ρ)] with z hz
      simp only [Finset.range_zero, Finset.sum_empty]
      rw [hz]; simp
    | succ N ih =>
      filter_upwards [ih, Lp.coeFn_add (∑ n ∈ Finset.range N, (T ^ n) B) ((T ^ N) B),
        ae_norm_iterate_le z₀ hq hQ hχ hCχ c hρ hrρ hχs hC'χ hb hσ hsmall N] with z h1 h2 h3
      rw [Finset.sum_range_succ, h2, Pi.add_apply, Finset.sum_range_succ, mul_add]
      exact (norm_add_le _ _).trans (add_le_add h1 h3)
  refine ae_norm_le_of_tendsto hs.hasSum.tendsto_sum_nat fun N => ?_
  filter_upwards [hpart N] with z hz
  refine hz.trans ?_
  calc initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) * ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n
      ≤ initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le N) hKB
    _ = _ := by ring

/-- The `L²` constant of one Neumann step per unit sup bound of its input. -/
def stepL2 (ρ Cχ C'χ Q : ℝ) : ℝ :=
  sobConst ρ (Cχ * cauchySup ρ * (Q / 4)) (Q / 4 * cutDerivConst ρ 2 Cχ C'χ 1 0)

/-- The `L²` constant of the initial correction. -/
def initL2 (ρ Cχ C'χ Q : ℝ) (c : ℂ) : ℝ :=
  sobConst ρ (Cχ * (cauchySup ρ * (Q / 4) + ‖c‖)) (cutDerivConst ρ 2 Cχ C'χ (Q / 4) c)

omit hρ hrρ hχs hC'χ hb hσ hsmall in
theorem sobConst_mul (ρ K M N : ℝ) : sobConst ρ (K * M) (K * N) = K * sobConst ρ M N := by
  unfold sobConst; ring

/-- **`L²` rate of the remainder**: `‖W‖_{L²(D_ρ)} ≤ (initL2 + 2 initSup · stepL2) |σ|^{-6/11}`
for `|σ| ≥ 1`; every constant is independent of `z₀`, `σ`, and of `c` beyond `|c|`. -/
theorem norm_neumannSol_le (hσ1 : 1 ≤ |σ|) :
    ‖neumannSol z₀ hq hQ hχ hCχ c σ ρ‖ ≤
      (initL2 ρ Cχ C'χ Q c + 2 * initSup ρ b Cχ C'χ Q c * stepL2 ρ Cχ C'χ Q) *
        |σ| ^ (-(6 / 11 : ℝ)) := by
  have hC'χ0 : 0 ≤ C'χ := (norm_nonneg _).trans (hC'χ 0)
  have hI := initSup_nonneg c hρ.le hb Cχ.2 hC'χ0 Q.2
  have hs0 : 0 ≤ |σ| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg σ) _
  have hs1 : |σ| ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hσ1 (by norm_num)
  have hK0 : 0 ≤ 2 * initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (mul_nonneg zero_le_two hI) hs0
  rw [neumannSol_eq z₀ hq hQ hχ hCχ c hρ hrρ hχs hC'χ hb hσ hsmall]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_neumannInit_le z₀ hq hQ hCχ hρ hrρ hχ hχs hC'χ hσ1 c
  have h2 := norm_neumannOp_le z₀ hq hQ hCχ hρ hrρ hχ hχs hC'χ hσ1 _ hK0
    (ae_norm_neumannSol_le z₀ hq hQ hχ hCχ c hρ hrρ hχs hC'χ hb hσ hsmall)
  rw [norm_zero, add_zero, cutDerivConst_zero,
    show (Cχ : ℝ) * (cauchySup ρ * ((Q : ℝ) / 4 * (2 * initSup ρ b Cχ C'χ Q c *
      |σ| ^ (-(1 / 2 : ℝ))))) = (2 * initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ))) *
        (Cχ * cauchySup ρ * ((Q : ℝ) / 4)) by ring,
    show (Q : ℝ) / 4 * (2 * initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ))) *
      cutDerivConst ρ 2 Cχ C'χ 1 0 = (2 * initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ))) *
        ((Q : ℝ) / 4 * cutDerivConst ρ 2 Cχ C'χ 1 0) by ring, sobConst_mul] at h2
  have hL2 : 0 ≤ stepL2 ρ Cχ C'χ Q := by
    have := cauchySup_nonneg ρ
    exact sobConst_nonneg hρ.le (by positivity) (mul_nonneg (by positivity)
      (cutDerivConst_nonneg 0 one_le_two Cχ.2 hC'χ0 zero_le_one))
  have h2' : 2 * initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) * stepL2 ρ Cχ C'χ Q ≤
      2 * initSup ρ b Cχ C'χ Q c * stepL2 ρ Cχ C'χ Q := by
    have : 2 * initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) ≤ 2 * initSup ρ b Cχ C'χ Q c :=
      mul_le_of_le_one_right (mul_nonneg zero_le_two hI) hs1
    exact mul_le_mul_of_nonneg_right this hL2
  have hs6 : 0 ≤ |σ| ^ (-(6 / 11 : ℝ)) := Real.rpow_nonneg (abs_nonneg σ) _
  unfold initL2 stepL2 at *
  calc _ ≤ initL2 ρ Cχ C'χ Q c * |σ| ^ (-(6 / 11 : ℝ)) +
        2 * initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)) * stepL2 ρ Cχ C'χ Q *
          |σ| ^ (-(6 / 11 : ℝ)) := add_le_add h1 h2
    _ ≤ initL2 ρ Cχ C'χ Q c * |σ| ^ (-(6 / 11 : ℝ)) +
        2 * initSup ρ b Cχ C'χ Q c * stepL2 ρ Cχ C'χ Q * |σ| ^ (-(6 / 11 : ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right h2' hs6)
    _ = _ := by unfold initL2 stepL2; ring

end Series

/-! ### Packaged: the remainder for every large `|σ|`, every centre -/

section Spec

/-- The threshold `σ₀ = max 1 ((Q κ_b / 2)²)` past which `S` halves sup bounds. -/
def neumannThreshold (ρ b Cχ C'χ Q : ℝ) : ℝ := max 1 ((Q * stepConst ρ b Cχ C'χ / 2) ^ 2)

theorem small_of_threshold {ρ b Cχ C'χ Q σ : ℝ}
    (hσ : neumannThreshold ρ b Cχ C'χ Q ≤ |σ|) :
    Q / 4 * stepConst ρ b Cχ C'χ * |σ| ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
  have h1 : 1 ≤ |σ| := (le_max_left _ _).trans hσ
  have h2 : (Q * stepConst ρ b Cχ C'χ / 2) ^ 2 ≤ |σ| := (le_max_right _ _).trans hσ
  have hpos : 0 < |σ| ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hsq : Q * stepConst ρ b Cχ C'χ / 2 ≤ |σ| ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le h2
  rw [Real.rpow_neg (abs_nonneg σ), ← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith

/-- **The bounded-contrast CGO remainder** (rung R4a). Let `q` be measurable with `|q| ≤ Q`,
`χ` smooth with `|χ| ≤ Cχ`, `|∂χ| ≤ C'χ`, vanishing outside `{|z| ≤ r}`, `r < ρ`, and `b > 2`.
For every `σ` with `|σ| ≥ σ₀ = neumannThreshold`, every centre `z₀` and every constant `c`, the
remainder `W = Σ S^j B` solves `W = B + S W` and
`|W| ≤ 2 initSup · |σ|^{-1/2}` a.e. on `D_ρ`,
`‖W‖_{L²(D_ρ)} ≤ (initL2 + 2 initSup stepL2) |σ|^{-6/11}`,
with `σ₀`, `initSup`, `initL2`, `stepL2` depending only on `ρ, b, Q, Cχ, C'χ, |c|`. -/
theorem neumannSol_spec {ρ r : ℝ} (hρ : 0 < ρ) (hrρ : r < ρ) {q : ℂ → ℂ} (hq : Measurable q)
    {Q : ℝ≥0} (hQ : ∀ z, ‖q z‖ ≤ Q) {χ : ℂ → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : ∀ z, r < ‖z‖ → χ z = 0) {Cχ : ℝ≥0} (hCχ : ∀ z, ‖χ z‖ ≤ Cχ) {C'χ : ℝ}
    (hC'χ : ∀ z, ‖dz χ z‖ ≤ C'χ) {b : ℝ} (hb : 2 < b) {σ : ℝ}
    (hσ : neumannThreshold ρ b Cχ C'χ Q ≤ |σ|) (z₀ c : ℂ) :
    neumannSol z₀ hq hQ hχ hCχ c σ ρ = neumannInit z₀ σ hq hQ hχ.continuous.measurable hCχ ρ c +
        neumannOp z₀ σ hq hQ hχ.continuous.measurable hCχ ρ (neumannSol z₀ hq hQ hχ hCχ c σ ρ) ∧
      (∀ᵐ z ∂μD ρ, ‖(neumannSol z₀ hq hQ hχ hCχ c σ ρ : ℂ → ℂ) z‖ ≤
        2 * initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ))) ∧
      ‖neumannSol z₀ hq hQ hχ hCχ c σ ρ‖ ≤
        (initL2 ρ Cχ C'χ Q c + 2 * initSup ρ b Cχ C'χ Q c * stepL2 ρ Cχ C'χ Q) *
          |σ| ^ (-(6 / 11 : ℝ)) := by
  have hC'χ0 : 0 ≤ C'χ := (norm_nonneg _).trans (hC'χ 0)
  have h1 : 1 ≤ |σ| := (le_max_left _ _).trans hσ
  have hσ0 : σ ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith
  have hsmall := small_of_threshold hσ
  exact ⟨neumannSol_eq z₀ hq hQ hχ hCχ c hρ hrρ hχs hC'χ hb hσ0 hsmall,
    ae_norm_neumannSol_le z₀ hq hQ hχ hCχ c hρ hrρ hχs hC'χ hb hσ0 hsmall,
    norm_neumannSol_le z₀ hq hQ hχ hCχ c hρ hrρ hχs hC'χ hb hσ0 hsmall h1⟩

end Spec

end MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D

end
