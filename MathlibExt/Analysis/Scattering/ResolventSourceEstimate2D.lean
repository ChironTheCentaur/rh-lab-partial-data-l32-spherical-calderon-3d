/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D
public import MathlibExt.Analysis.Scattering.HahnerSourceEstimateND

/-!
# Quantitative unique continuation for the 2D Lippmann–Schwinger residual

Rung E2 of the explicit 2D resolvent bound (R7 of the AB4 2D noisy plane-wave stability line;
the 2D analogue of the E2b + Hähner steps of `ExplicitResolventBound3D`). For EVERY `u ∈ L²(X)`,
`X ⊆ closedBall 0 R`, and a bounded contrast `|η| ≤ M` (no sign condition), let
`g = u - V_k(η) u` and `W = Φ_k * (k² η u)` the scattered field. Then:

* `scatteredField2D_veryWeak`: `W` solves `Δ W + k²(1 + 1_X η) W = -k² 1_X η g` very weakly on
  all of `ℝ²` (because `W = u - g` on `X`); for `g = 0` this is the homogeneous equation of
  `HelmholtzGreenUniqueness2D.scatteredField2D_isVeryWeakSol`.
* With the cutoff `χ = shellCutoff2D` of rung R3 (`χ = 1` on `|x| < R + 1/4`, `χ = 0` on
  `|x| > R + 1/2`), `v = χ W` solves `Δ v + k²(1 + 1_X η) v = c - k² 1_X η g`, `c` the cutoff
  commutator (supported on the shell `R + 1/4 ≤ |x| ≤ R + 1/2`, `CutoffTestIdentity2D`), and
  Hähner's estimate with a source (`HahnerSourceEstimateND` at `d = 2`) bounds `∫ |v|²`.
* **`norm_lsOp2D_sq_le_of_shell`**: if `|W| ≤ CV` and `|DW| ≤ CD` on the shell (and `W` is
  differentiable on `|x| ≥ R + 1/4`), then
  `‖V_k(η) u‖²_{L²(X)} ≤ K² · 2 ((4 M₁ CD + CV M₂)² π (R + 1/2)² + k⁴ M² ‖g‖²)`,
  `K = hahnerSourceConst (k² (1 + M)) (R + 1/2)`, `M₁, M₂` the fixed cutoff norms of R3.
  Since `u = g + V_k(η) u`, this is a bound on `‖u‖` by the residual and the shell size of `W`.

The shell sizes `CV, CD` are controlled by the far field (rung R2,
`HelmholtzSpectralFactorFarField2D` / `HelmholtzVolumeGradientBound2D`), and the far field by the
residual in passive media (rung E1, `QuantitativeFarFieldEnergy2D`); the assembly into an
explicit `Λ(k, R, M)` is rung E3 (not in this file).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped RealInnerProductSpace ENNReal NNReal Laplacian
open MeasureTheory Filter Topology Set Metric
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D
open MathlibExt.Analysis.Scattering.CutoffTestIdentity2D
open MathlibExt.Analysis.Scattering.NoisyDualRungeDisc2D
open MathlibExt.Analysis.Scattering.HahnerSourceEstimateND

namespace MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D

/-! ### Section 1: `L²` helpers -/

section Helpers

variable {X : Set R2}

/-- `‖f‖² = ∫_X ‖f‖²` on `L²(X)`. -/
theorem norm_sq_eq_integral (f : Lp ℂ 2 (volX X)) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : R2 → ℂ) x‖ ^ 2 ∂volX X := by
  have h1 : ‖f‖ ^ 2 = RCLike.re (inner ℂ f f) := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f
  rw [h1, L2.inner_def]
  have hint : Integrable (fun x => inner ℂ (f x) (f x)) (volX X) := L2.integrable_inner (𝕜 := ℂ) f f
  rw [← integral_re hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

/-- A bounded measurable function vanishing outside a ball is in `L²(ℝ²)`. -/
theorem memLp_two_of_bound_of_eq_zero {f : R2 → ℂ} (hf : AEStronglyMeasurable f volume)
    {r C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) (h0 : ∀ x, r < ‖x‖ → f x = 0) : MemLp f 2 := by
  have hfi : (closedBall (0 : R2) r).indicator f = f := by
    refine Set.indicator_eq_self.2 fun x hx => ?_
    by_contra h
    rw [mem_closedBall_zero_iff, not_le] at h
    exact hx (h0 x h)
  rw [← hfi, memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
  have : IsFiniteMeasure ((volume : Measure R2).restrict (closedBall (0 : R2) r)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  exact MemLp.of_bound hf.restrict C (Eventually.of_forall hb)

/-- `vol(closedBall 0 r) = π r²` in `ℝ²`. -/
theorem volume_real_closedBall {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure R2).real (closedBall (0 : R2) r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

end Helpers

/-! ### Section 2: the residual equation for the scattered field -/

section Residual

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ closedBall (0 : R2) R)

include hk hX hXsub in
/-- **The scattered field solves the residual equation very weakly:** for EVERY `u ∈ L²(X)` and
every `η ∈ L²(X)`, `W = Φ_k * (k² η u)` satisfies
`∫ W (Δφ + k²(1 + 1_X η) φ) = -∫ (k² 1_X η g) φ`, `g = u - V_k(η) u`, for every smooth compactly
supported `φ`. -/
theorem scatteredField2D_veryWeak (η u : Lp ℂ 2 (volX X)) (φ : R2 → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, scatteredField2D k η u x *
        (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : R2 → ℂ) x) * φ x) =
      -∫ x, lsSource2D (X := X) k η (u - lsOp2D hk hX hXsub η u) x * φ x := by
  set g := u - lsOp2D hk hX hXsub η u with hg
  set s := lsSource2D (X := X) k η u with hs
  set W := scatteredField2D k η u with hW
  have hs1 : Integrable s := integrable_lsSource2D hX k η u
  obtain ⟨hI, hval⟩ := integral_volumePotential2D_helmholtz hk hs1 hφ hφc
  have hWX : ∀ᵐ x ∂volX X, W x = u x - g x := by
    filter_upwards [lsOp2D_ae_eq_scatteredField2D hk hX hXsub η u,
      Lp.coeFn_sub u (lsOp2D hk hX hXsub η u)] with x h1 h2
    rw [hg, h2, Pi.sub_apply, h1, hW]; ring
  have hWX' : ∀ᵐ x, x ∈ X → W x = u x - g x := (ae_restrict_iff' hX).1 hWX
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hφm : AEStronglyMeasurable φ volume := hφ.continuous.aestronglyMeasurable
  have isφ : Integrable (fun x => s x * φ x) := hs1.mul_bdd hφm (Eventually.of_forall hCφ)
  have igφ : Integrable (fun x => lsSource2D (X := X) k η g x * φ x) :=
    (integrable_lsSource2D hX k η g).mul_bdd hφm (Eventually.of_forall hCφ)
  have hJ : (fun x => W x * ((k : ℂ) ^ 2 * X.indicator (η : R2 → ℂ) x * φ x)) =ᵐ[volume]
      fun x => s x * φ x - lsSource2D (X := X) k η g x * φ x := by
    filter_upwards [hWX'] with x hx
    by_cases hxX : x ∈ X
    · simp only [hs, lsSource2D, Set.indicator_of_mem hxX, hx hxX]
      push_cast; ring
    · simp [hs, lsSource2D, Set.indicator_of_notMem hxX]
  have hsplit : (fun x => W x * (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : R2 → ℂ) x) * φ x)) =
      fun x => W x * (Δ φ x + (k : ℂ) ^ 2 * φ x) +
        W x * ((k : ℂ) ^ 2 * X.indicator (η : R2 → ℂ) x * φ x) := by
    funext x; ring
  have hI' : Integrable fun x => W x * (Δ φ x + (k : ℂ) ^ 2 * φ x) := hI
  have hval' : ∫ x, W x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = -∫ y, s y * φ y := hval
  rw [hsplit, integral_add hI' ((isφ.sub igφ).congr hJ.symm), integral_congr_ae hJ, hval',
    integral_sub isφ igφ]
  ring

end Residual

/-! ### Section 3: the cut-off field and Hähner's estimate -/

section Hahner

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ closedBall (0 : R2) R)

include hk hX hXsub in
/-- The scattered field is bounded on every closed ball (`L²` source, `Φ_k ∈ L²_loc`). -/
theorem exists_bound_scatteredField2D (η u : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) {r : ℝ} (hRr : R ≤ r) :
    ∃ C, ∀ x : R2, ‖x‖ ≤ r → ‖scatteredField2D k η u x‖ ≤ C := by
  have hs2 := memLp_lsSource2D_of_bounded hX k η u hB
  set C : ℝ≥0∞ := greenL2Mass k r ^ (1 / 2 : ℝ) * eLpNorm (lsSource2D (X := X) k η u) 2 volume
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (greenL2Mass_lt_top hk r).ne) hs2.eLpNorm_ne_top
  refine ⟨C.toReal, fun x hx => ?_⟩
  have h := enorm_volumePotential2D_le (k := k) hs2.aestronglyMeasurable
    (fun y hy => lsSource2D_eq_zero hXsub k η u (lt_of_le_of_lt hRr hy)) hx
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hC).1 h

/-- The pure-real step `‖a - b‖² ≤ 2 ‖a‖² + 2 ‖b‖²`. -/
theorem norm_sub_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  nlinarith [norm_nonneg (a - b), sq_nonneg (‖a‖ - ‖b‖)]

include hk hX hXsub in
/-- **Quantitative unique continuation for the residual (rung E2):** let `0 < R`,
`X ⊆ closedBall 0 R`, `|η| ≤ M` a.e. on `X`, `u ∈ L²(X)`, `g = u - V_k(η) u`, and suppose the
scattered field `W = scatteredField2D k η u` is differentiable on `|x| ≥ R + 1/4` with `|W| ≤ CV`,
`|DW| ≤ CD` on the shell `R + 1/4 ≤ |x| ≤ R + 1/2`. Then
`‖V_k(η) u‖² ≤ K² · 2 ((4 M₁ CD + CV M₂)² π (R + 1/2)² + k⁴ M² ‖g‖²)`,
`K = hahnerSourceConst (k² (1 + M)) (R + 1/2)`. -/
theorem norm_lsOp2D_sq_le_of_shell (hR : 0 < R) (η u : Lp ℂ 2 (volX X)) {M : ℝ} (hM0 : 0 ≤ M)
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ M) {CD CV : ℝ} (hCD : 0 ≤ CD) (hCV : 0 ≤ CV)
    (hWd : ∀ x : R2, R + 1 / 4 ≤ ‖x‖ → DifferentiableAt ℝ (scatteredField2D k η u) x)
    (hDW : ∀ x : R2, R + 1 / 4 ≤ ‖x‖ → ‖x‖ ≤ R + 1 / 2 →
      ‖fderiv ℝ (scatteredField2D k η u) x‖ ≤ CD)
    (hWv : ∀ x : R2, R + 1 / 4 ≤ ‖x‖ → ‖x‖ ≤ R + 1 / 2 → ‖scatteredField2D k η u x‖ ≤ CV) :
    ‖lsOp2D hk hX hXsub η u‖ ^ 2 ≤ hahnerSourceConst (k ^ 2 * (1 + M)) (R + 1 / 2) ^ 2 *
      (2 * ((4 * shellM₁2D hR * CD + CV * shellM₂2D hR) ^ 2 * (Real.pi * (R + 1 / 2) ^ 2) +
        k ^ 4 * M ^ 2 * ‖u - lsOp2D hk hX hXsub η u‖ ^ 2)) := by
  set g := u - lsOp2D hk hX hXsub η u with hg
  set W := scatteredField2D k η u with hWdef
  set χ := shellCutoff2D hR with hχdef
  set c := cutoffCommutator χ W with hcdef
  set S := lsSource2D (X := X) k η g with hSdef
  set ηX : R2 → ℂ := X.indicator (η : R2 → ℂ) with hηXdef
  set Q : R2 → ℂ := fun x => (k : ℂ) ^ 2 * (1 + ηX x) with hQdef
  set r₂ : ℝ := R + 1 / 2 with hr₂
  set Cc := 4 * shellM₁2D hR * CD + CV * shellM₂2D hR with hCcdef
  set KH := hahnerSourceConst (k ^ 2 * (1 + M)) r₂ with hKH
  have hr₂0 : 0 ≤ r₂ := by positivity
  have hχ2 : ContDiff ℝ 2 χ := (contDiff_shellCutoff2D hR).of_le (by simp)
  have hs2 : MemLp (lsSource2D (X := X) k η u) 2 := memLp_lsSource2D_of_bounded hX k η u hB
  have hWm : AEStronglyMeasurable W volume :=
    aestronglyMeasurable_volumePotential2D k hs2.aestronglyMeasurable
  obtain ⟨CW, hCW⟩ := exists_bound_scatteredField2D hk hX hXsub η u hB (r := r₂) (by linarith)
  have hCW0 : 0 ≤ CW := (norm_nonneg _).trans (hCW 0 (by simpa using hr₂0))
  have hηXm : AEStronglyMeasurable ηX volume :=
    (aestronglyMeasurable_indicator_iff hX).2 (Lp.aestronglyMeasurable _)
  have hηXb : ∀ᵐ x, ‖ηX x‖ ≤ M := by
    filter_upwards [(ae_restrict_iff' hX).1 hB] with x hx
    by_cases hxX : x ∈ X
    · rw [hηXdef, Set.indicator_of_mem hxX]; exact hx hxX
    · rw [hηXdef, Set.indicator_of_notMem hxX, norm_zero]; exact hM0
  have hQm : AEStronglyMeasurable Q volume :=
    aestronglyMeasurable_const.mul (aestronglyMeasurable_const.add hηXm)
  have hQb : ∀ᵐ x, ‖Q x‖ ≤ ‖(k : ℂ) ^ 2‖ * (1 + M) := by
    filter_upwards [hηXb] with x hx
    rw [hQdef, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_one]; linarith
  -- the cutoff test identity
  have hid : ∀ E : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) E →
      ∫ x, χ x * W x * (Δ E x + Q x * E x) = -(∫ x, S x * E x) + ∫ x, c x * E x :=
    fun E hE => cutoff_test_identity (R := R) (r₁ := R + 1 / 4) (r₂ := R + 1 / 2)
      (by linarith) hCD
      (fun φ hφ hφc => scatteredField2D_veryWeak hk hX hXsub η u φ hφ hφc)
      (fun x hx => lsSource2D_eq_zero hXsub k η g hx)
      hWm hCW hQm hQb hWd hDW (contDiff_shellCutoff2D hR) (shellCutoff2D_eq_one hR)
      (shellCutoff2D_eq_zero hR) hE
  -- the commutator
  have hCc : ∀ x, ‖c x‖ ≤ Cc := norm_cutoffCommutator_shell_le hR hCD hCV hDW hWv
  have hCc0 : 0 ≤ Cc := (norm_nonneg _).trans (hCc 0)
  have hc0 : ∀ x : R2, r₂ < ‖x‖ → c x = 0 := fun x hx =>
    cutoffCommutator_eq_zero_of_gt hχ2 W (shellCutoff2D_eq_zero hR) hx
  have hcm : AEStronglyMeasurable c volume := aestronglyMeasurable_cutoffCommutator hχ2 hWm
  have hcL2 : MemLp c 2 := memLp_two_of_bound_of_eq_zero hcm hCc hc0
  have hSL2 : MemLp S 2 := memLp_lsSource2D_of_bounded hX k η g hB
  have hS0 : ∀ x : R2, r₂ < ‖x‖ → S x = 0 := fun x hx =>
    lsSource2D_eq_zero hXsub k η g (by linarith)
  -- the cut-off field
  set v : R2 → ℂ := fun x => χ x * W x with hvdef
  have hv0 : ∀ x : R2, r₂ < ‖x‖ → v x = 0 := fun x hx => by
    rw [hvdef]; simp only [hχdef, shellCutoff2D_eq_zero hR x hx, zero_mul]
  have hvb : ∀ x, ‖v x‖ ≤ CW := fun x => by
    by_cases hx : ‖x‖ ≤ r₂
    · rw [hvdef]; simp only
      rw [norm_mul]
      have h1 := norm_shellCutoff2D_le hR x
      have h2 := hCW x hx
      nlinarith [norm_nonneg (χ x), norm_nonneg (W x)]
    · rw [hv0 x (lt_of_not_ge hx), norm_zero]; exact hCW0
  have hvm : AEStronglyMeasurable v volume :=
    (contDiff_shellCutoff2D hR).continuous.aestronglyMeasurable.mul hWm
  have hvL2 : MemLp v 2 := memLp_two_of_bound_of_eq_zero hvm hvb hv0
  -- the very weak equation for `v`
  have hweak : ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, v x * (Δ φ x + (k : ℂ) ^ 2 * (1 + ηX x) * φ x) = ∫ x, (c x - S x) * φ x := by
    intro φ hφ hφc
    obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    have hφm : AEStronglyMeasurable φ volume := hφ.continuous.aestronglyMeasurable
    have iS : Integrable (fun x => S x * φ x) :=
      (integrable_lsSource2D hX k η g).mul_bdd hφm (Eventually.of_forall hCφ)
    have ic : Integrable (fun x => c x * φ x) := by
      refine integrable_of_bound_closedBall (hcm.mul hφm) (r := r₂) (C := Cc * Cφ)
        (fun x hx => by rw [hc0 x hx, zero_mul]) (fun x _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hCc x) (hCφ x) (norm_nonneg _) hCc0
    have h := hid φ hφ
    have e1 : (fun x => (c x - S x) * φ x) = fun x => c x * φ x - S x * φ x := by
      funext x; ring
    rw [e1, integral_sub ic iS]
    refine h.trans ?_
    ring
  -- Hähner's estimate on `closedBall 0 r₂`
  have hH := helmholtz_source_estimate (u := v) (η := ηX) (f := fun x => c x - S x)
    (c := (0 : R2)) (R := r₂) (B := M) (k := k) hvL2 (hcL2.sub hSL2)
    (Eventually.of_forall fun x hx => hv0 x (by rwa [mem_closedBall_zero_iff, not_le] at hx))
    (Eventually.of_forall fun x hx => by
      rw [mem_closedBall_zero_iff, not_le] at hx
      simp only [hc0 x hx, hS0 x hx, sub_zero])
    hηXm hηXb hweak
  -- the size of the right-hand side
  have hcS : ∫ x, ‖c x - S x‖ ^ 2 ≤
      2 * (Cc ^ 2 * (Real.pi * r₂ ^ 2) + k ^ 4 * M ^ 2 * ‖g‖ ^ 2) := by
    have ic2 : Integrable (fun x => ‖c x‖ ^ 2) := hcL2.integrable_norm_pow two_ne_zero
    have iS2 : Integrable (fun x => ‖S x‖ ^ 2) := hSL2.integrable_norm_pow two_ne_zero
    have icS2 : Integrable (fun x => ‖c x - S x‖ ^ 2) :=
      (hcL2.sub hSL2).integrable_norm_pow two_ne_zero
    have h1 : ∫ x, ‖c x - S x‖ ^ 2 ≤ ∫ x, (2 * ‖c x‖ ^ 2 + 2 * ‖S x‖ ^ 2) :=
      integral_mono icS2 ((ic2.const_mul 2).add (iS2.const_mul 2))
        fun x => norm_sub_sq_le (c x) (S x)
    have h2 : ∫ x, ‖c x‖ ^ 2 ≤ Cc ^ 2 * (Real.pi * r₂ ^ 2) := by
      have hI : ∫ x, (closedBall (0 : R2) r₂).indicator (fun _ => Cc ^ 2) x =
          Cc ^ 2 * (Real.pi * r₂ ^ 2) := by
        rw [integral_indicator_const _ measurableSet_closedBall, volume_real_closedBall hr₂0,
          smul_eq_mul, mul_comm]
      rw [← hI]
      refine integral_mono ic2 ((integrableOn_const (μ := volume)
        (s := closedBall (0 : R2) r₂) measure_closedBall_lt_top.ne).integrable_indicator
          measurableSet_closedBall) fun x => ?_
      by_cases hx : ‖x‖ ≤ r₂
      · rw [Set.indicator_of_mem (by simpa using hx)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hCc x) 2
      · rw [Set.indicator_of_notMem (by simpa using hx), hc0 x (lt_of_not_ge hx), norm_zero]
        norm_num
    have h3 : ∫ x, ‖S x‖ ^ 2 ≤ k ^ 4 * M ^ 2 * ‖g‖ ^ 2 := by
      have e : (fun x => ‖S x‖ ^ 2) =
          X.indicator (fun x => ‖((k ^ 2 : ℝ) : ℂ) * (η : R2 → ℂ) x * g x‖ ^ 2) := by
        funext x
        by_cases hxX : x ∈ X
        · simp [hSdef, lsSource2D, Set.indicator_of_mem hxX]
        · simp [hSdef, lsSource2D, Set.indicator_of_notMem hxX]
      rw [e, integral_indicator hX, norm_sq_eq_integral g, ← integral_const_mul]
      have iS2X :
          Integrable (fun x => ‖((k ^ 2 : ℝ) : ℂ) * (η : R2 → ℂ) x * g x‖ ^ 2) (volX X) := by
        have := (integrable_indicator_iff hX).1 (e ▸ iS2)
        exact this
      refine integral_mono_ae iS2X
        (((Lp.memLp g).integrable_norm_pow two_ne_zero).const_mul _) ?_
      filter_upwards [hB] with x hx
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : ‖(η : R2 → ℂ) x‖ * ‖(g : R2 → ℂ) x‖ ≤ M * ‖(g : R2 → ℂ) x‖ :=
        mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      calc (k ^ 2 * ‖(η : R2 → ℂ) x‖ * ‖(g : R2 → ℂ) x‖) ^ 2
          = (k ^ 2) ^ 2 * (‖(η : R2 → ℂ) x‖ * ‖(g : R2 → ℂ) x‖) ^ 2 := by ring
        _ ≤ (k ^ 2) ^ 2 * (M * ‖(g : R2 → ℂ) x‖) ^ 2 := by
            gcongr
        _ = k ^ 4 * M ^ 2 * ‖(g : R2 → ℂ) x‖ ^ 2 := by ring
    have h4 : ∫ x, (2 * ‖c x‖ ^ 2 + 2 * ‖S x‖ ^ 2) =
        2 * (∫ x, ‖c x‖ ^ 2) + 2 * ∫ x, ‖S x‖ ^ 2 := by
      rw [integral_add (ic2.const_mul 2) (iS2.const_mul 2), integral_const_mul,
        integral_const_mul]
    linarith
  -- `‖V_k η u‖² = ∫_X |W|² = ∫_X |v|² ≤ ∫ |v|²`
  have hLHS : ‖lsOp2D hk hX hXsub η u‖ ^ 2 ≤ ∫ x, ‖v x‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    have hae : ∀ᵐ x ∂volX X, ‖(lsOp2D hk hX hXsub η u : R2 → ℂ) x‖ ^ 2 = ‖v x‖ ^ 2 := by
      filter_upwards [lsOp2D_ae_eq_scatteredField2D hk hX hXsub η u, ae_restrict_mem hX]
        with x h1 hxX
      have hxR : ‖x‖ ≤ R := by simpa using hXsub hxX
      rw [h1, hvdef]
      simp only [hχdef, shellCutoff2D_eq_one hR x (by linarith), one_mul, hWdef]
    rw [integral_congr_ae hae]
    exact setIntegral_le_integral (hvL2.integrable_norm_pow two_ne_zero)
      (Eventually.of_forall fun _ => sq_nonneg _)
  calc ‖lsOp2D hk hX hXsub η u‖ ^ 2 ≤ ∫ x, ‖v x‖ ^ 2 := hLHS
    _ ≤ KH ^ 2 * ∫ x, ‖c x - S x‖ ^ 2 := hH
    _ ≤ KH ^ 2 * (2 * (Cc ^ 2 * (Real.pi * r₂ ^ 2) + k ^ 4 * M ^ 2 * ‖g‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcS (sq_nonneg _)

end Hahner

end MathlibExt.Analysis.Scattering.ResolventSourceEstimate2D
