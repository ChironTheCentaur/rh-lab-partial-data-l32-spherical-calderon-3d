/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# The uniform `L^{6/5} → L^6` Faddeev resolvent on `ℝ³` (AH85, rung 2 S4 and rung 4)

For `ζ = τ (e₀ - i e₁)`, `τ ≥ 0`, with the explicit kernel `G_ζ = faddeevKernel3D τ` of
`MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D`:

* **`eLpNorm_newtonMajorant_le`** (rung 2, S4): `‖Φ ⋆ |f|‖₆ ≤ S² ‖f‖_{6/5}` for **every**
  `f ∈ L^{6/5}(ℝ³)`, `Φ = 1/(4π|x|)`, `S = gnsConst` (Mathlib's Gagliardo–Nirenberg–Sobolev
  constant). Extends the `C_c²` bound `eLpNorm_newtonPotential3D_le` by Fatou along squares of
  smooth approximants of `√|f|`.
* **`faddeevResolventOp`** (rung 4): `R_ζ f = G_ζ ⋆ f` as a bounded operator
  `L^{6/5} → L^6`, with **`norm_faddeevResolventOp_le`**: `‖R_ζ‖ ≤ 32 S²` uniformly in `τ ≥ 0`
  (domination `|G_ζ| ≤ 32 Φ` from rung 3a). The convolution is the one of rung 3b, so
  **`faddeevResolventOp_solves`**: on `C_c²` data `R_ζ f = G_ζ ⋆ f` solves `Δu + 2ζ·∇u = f`.
* **`existsUnique_cgo_faddeev`** (rungs 1 + 4): if `32 S² ‖q‖_{3/2} < 1`, the CGO equation
  `u = f + R_ζ (q u)` has exactly one solution in `L^6`, `‖u‖ ≤ ‖f‖ / (1 - 32 S² ‖q‖)`, uniformly
  in `τ ≥ 0`.

That `G_ζ = 𝓕⁻¹[1/habSym]` (rung 3c) is **not** used or proved here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff Convolution
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D

namespace MathlibExt.Analysis.Scattering.FaddeevResolventLp3D

/-- Fatou for the `L^6` norm of `ℝ≥0∞`-valued functions: if `U ≤ liminf Vₙ` pointwise, then
`‖U‖₆ ≤ liminf ‖Vₙ‖₆`. -/
theorem eLpNorm_six_le_liminf {U : R3 → ℝ≥0∞} {V : ℕ → R3 → ℝ≥0∞}
    (hU : AEMeasurable U) (hV : ∀ n, AEMeasurable (V n))
    (h : ∀ x, U x ≤ liminf (fun n => V n x) atTop) :
    eLpNorm U 6 volume ≤ liminf (fun n => eLpNorm (V n) 6 volume) atTop := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hU.aestronglyMeasurable]
  have hVn : ∀ n, eLpNorm (V n) 6 volume = (∫⁻ x, V n x ^ (6 : ℝ≥0∞).toReal) ^
      (1 / (6 : ℝ≥0∞).toReal) := fun n => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hV n).aestronglyMeasurable]
    simp only [eNorm_eq_self]
  simp only [hVn, eNorm_eq_self]
  have h6 : (6 : ℝ≥0∞).toReal = 6 := by norm_num
  rw [h6]
  have hmono : Monotone (fun a : ℝ≥0∞ => a ^ (6 : ℝ)) :=
    fun a b hab => ENNReal.rpow_le_rpow hab (by norm_num)
  have hmono' : Monotone (fun a : ℝ≥0∞ => a ^ (1 / 6 : ℝ)) :=
    fun a b hab => ENNReal.rpow_le_rpow hab (by norm_num)
  have hpt : ∀ x, U x ^ (6 : ℝ) ≤ liminf (fun n => V n x ^ (6 : ℝ)) atTop := by
    intro x
    calc U x ^ (6 : ℝ) ≤ (liminf (fun n => V n x) atTop) ^ (6 : ℝ) := hmono (h x)
      _ = _ := hmono.map_liminf_of_continuousAt _
          (ENNReal.continuous_rpow_const.continuousAt)
  calc (∫⁻ x, U x ^ (6 : ℝ)) ^ (1 / 6 : ℝ)
      ≤ (∫⁻ x, liminf (fun n => V n x ^ (6 : ℝ)) atTop) ^ (1 / 6 : ℝ) :=
        hmono' (lintegral_mono hpt)
    _ ≤ (liminf (fun n => ∫⁻ x, V n x ^ (6 : ℝ)) atTop) ^ (1 / 6 : ℝ) :=
        hmono' (lintegral_liminf_le' fun n => (hV n).pow_const _)
    _ = _ := hmono'.map_liminf_of_continuousAt _
          (ENNReal.continuous_rpow_const.continuousAt)
    _ = _ := rfl

/-- `(6/5) / (1/2) = 12/5`, in the form produced by `MemLp.norm_rpow_div` and
`eLpNorm_norm_rpow`. -/
theorem exponent_eq : (6 / 5 : ℝ≥0∞) / (2 : ℝ≥0∞)⁻¹ = 6 / 5 * ENNReal.ofReal 2 := by
  rw [ENNReal.div_eq_inv_mul, inv_inv, mul_comm]; simp

/-- The exponent `12/5` is finite. -/
theorem exponent_ne_top : (6 / 5 : ℝ≥0∞) * ENNReal.ofReal 2 ≠ ⊤ := by
  simp [ENNReal.mul_eq_top, ENNReal.div_eq_top]

/-- The exponent `12/5` is at least `1`. -/
theorem one_le_exponent : (1 : ℝ≥0∞) ≤ 6 / 5 * ENNReal.ofReal 2 := by
  have h1 : (1 : ℝ≥0∞) ≤ 6 / 5 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num
  exact h1.trans (le_mul_of_one_le_right' (by simp))

/-- **Nonnegative smooth approximants.** For `f ∈ L^{6/5}` there are `φₙ ∈ C_c^∞(ℝ³, ℝ)` with
`φₙ² → ‖f‖` a.e. and `‖φₙ²‖_{6/5} ≤ bₙ → ‖f‖_{6/5}`: approximate `√‖f‖ ∈ L^{12/5}` in `L^{12/5}`
(Mathlib `MemLp.exist_eLpNorm_sub_le`), pass to an a.e. convergent subsequence, and square. -/
theorem exists_sq_approx {E : Type*} [NormedAddCommGroup E] {f : R3 → E}
    (hf : MemLp f (6 / 5) volume) :
    ∃ φ : ℕ → R3 → ℝ, (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n)) ∧
      (∀ᵐ y, Tendsto (fun n => φ n y ^ 2) atTop (𝓝 ‖f y‖)) ∧
      ∃ b : ℕ → ℝ≥0∞, (∀ n, eLpNorm (fun y => φ n y ^ 2) (6 / 5) volume ≤ b n) ∧
        Tendsto b atTop (𝓝 (eLpNorm f (6 / 5) volume)) := by
  set p' : ℝ≥0∞ := 6 / 5 * ENNReal.ofReal 2 with hp'
  set s : R3 → ℝ := fun y => ‖f y‖ ^ (1 / 2 : ℝ) with hs_def
  have hs : MemLp s p' volume := by
    have := hf.norm_rpow_div (2 : ℝ≥0∞)⁻¹
    rw [exponent_eq] at this
    convert this using 3
    simp
  have hsq : ∀ y, s y ^ 2 = ‖f y‖ := fun y => by
    rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose g hgs hgc hgn using fun n : ℕ =>
    hs.exist_eLpNorm_sub_le exponent_ne_top one_le_exponent (hε n)
  have hεt : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hgt : Tendsto (fun n => eLpNorm (g n - s) p' volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεt (fun _ => bot_le)
      (fun n => by rw [eLpNorm_sub_comm]; exact hgn n)
  have hp0 : p' ≠ 0 := (lt_of_lt_of_le zero_lt_one one_le_exponent).ne'
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp0 hgt).exists_seq_tendsto_ae
  refine ⟨fun i => g (ns i), fun i => ⟨hgc (ns i), hgs (ns i)⟩, ?_, ?_⟩
  · filter_upwards [hae] with y hy
    rw [← hsq y]
    exact hy.pow 2
  · refine ⟨fun i => (eLpNorm s p' volume + ENNReal.ofReal (1 / ((ns i : ℝ) + 1))) ^ (2 : ℝ),
      fun i => ?_, ?_⟩
    · have hgm : AEStronglyMeasurable (g (ns i)) volume :=
        (hgc (ns i)).continuous.aestronglyMeasurable
      have h1 := eLpNorm_norm_rpow (p := 6 / 5) (g (ns i)) hgm (q := 2) (by norm_num)
      have e1 : (fun y => ‖g (ns i) y‖ ^ (2 : ℝ)) = fun y => g (ns i) y ^ 2 := by
        funext y; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [e1] at h1
      rw [h1]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      calc eLpNorm (g (ns i)) p' volume = eLpNorm (s + (g (ns i) - s)) p' volume := by
            congr 1; abel
        _ ≤ eLpNorm s p' volume + eLpNorm (g (ns i) - s) p' volume :=
            eLpNorm_add_le one_le_exponent
        _ ≤ _ := by gcongr; rw [eLpNorm_sub_comm]; exact hgn (ns i)
    · have hsm : AEStronglyMeasurable s volume := hs.aestronglyMeasurable
      have h2 := eLpNorm_norm_rpow (p := 6 / 5) s hsm (q := 2) (by norm_num)
      have e2 : (fun y => ‖s y‖ ^ (2 : ℝ)) = fun y => ‖f y‖ := by
        funext y; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, hsq]
      rw [e2, eLpNorm_norm f hf.aestronglyMeasurable] at h2
      rw [h2]
      have ht : Tendsto (fun i => eLpNorm s p' volume + ENNReal.ofReal (1 / ((ns i : ℝ) + 1)))
          atTop (𝓝 (eLpNorm s p' volume)) := by
        simpa using tendsto_const_nhds.add (hεt.comp hns.tendsto_atTop)
      exact (ENNReal.continuous_rpow_const.tendsto _).comp ht

/-- `Φ ⋆ |f|` as an extended integral, `Φ = newtonKernel3D = 1/(4π|x|)`; defined for every
`f`, with no integrability hypothesis. -/
noncomputable def newtonMajorant {E : Type*} [NormedAddCommGroup E] (f : R3 → E) (x : R3) :
    ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (newtonKernel3D t) * ‖f (x - t)‖ₑ

/-- `Φ ≥ 0`. -/
theorem newtonKernel3D_nonneg (t : R3) : 0 ≤ newtonKernel3D t := by
  unfold newtonKernel3D; positivity

/-- `Φ` is measurable. -/
theorem measurable_newtonKernel3D : Measurable newtonKernel3D := by
  unfold newtonKernel3D; fun_prop

/-- `Φ ⋆ |f|` is a.e. measurable when `f` is. -/
theorem aemeasurable_newtonMajorant {E : Type*} [NormedAddCommGroup E] {f : R3 → E}
    (hf : AEStronglyMeasurable f volume) : AEMeasurable (newtonMajorant f) volume := by
  have h : AEStronglyMeasurable (fun p : R3 × R3 => f (p.1 - p.2)) (volume.prod volume) :=
    hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant _ _)
  have h2 : AEMeasurable (fun p : R3 × R3 =>
      ENNReal.ofReal (newtonKernel3D p.2) * ‖f (p.1 - p.2)‖ₑ) (volume.prod volume) :=
    ((measurable_newtonKernel3D.comp measurable_snd).ennreal_ofReal.aemeasurable).mul
      h.eNorm
  exact h2.lintegral_prod_right'

/-- The Newton potential of `ψ ≥ 0` in `C_c` is `Φ ⋆ ψ` as an extended integral. -/
theorem lintegral_newton_eq {ψ : R3 → ℝ} (hc : HasCompactSupport ψ) (hψ : Continuous ψ)
    (h0 : ∀ y, 0 ≤ ψ y) (x : R3) :
    ∫⁻ t, ENNReal.ofReal (newtonKernel3D t) * ENNReal.ofReal (ψ (x - t)) =
      ENNReal.ofReal (newtonPotential3D ψ x) := by
  have hi := hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_newtonKernel3D hψ x
  have hi' : Integrable (fun t => newtonKernel3D t * ψ (x - t)) volume := by
    simpa [ConvolutionExistsAt] using hi
  rw [newtonPotential3D, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [ofReal_integral_eq_lintegral_ofReal hi'
    (Eventually.of_forall fun t => mul_nonneg (newtonKernel3D_nonneg t) (h0 _))]
  congr 1; funext t
  rw [ENNReal.ofReal_mul (newtonKernel3D_nonneg t)]

/-- **AH85 rung 2, S4: the `L^{6/5} → L^6` bound for `1/|x|` on all of `L^{6/5}`.**
For every `f ∈ L^{6/5}(ℝ³)`, `‖Φ ⋆ |f|‖₆ ≤ S² ‖f‖_{6/5}`, `S = gnsConst`. From the `C_c²` case
`eLpNorm_newtonPotential3D_le` by Fatou twice: pointwise in the convolution variable along the
squares `φₙ²` of `exists_sq_approx`, then in `L^6` (`eLpNorm_six_le_liminf`). -/
theorem eLpNorm_newtonMajorant_le {E : Type*} [NormedAddCommGroup E] {f : R3 → E}
    (hf : MemLp f (6 / 5) volume) :
    eLpNorm (newtonMajorant f) 6 volume ≤
      ((gnsConst ^ 2 : ℝ≥0) : ℝ≥0∞) * eLpNorm f (6 / 5) volume := by
  obtain ⟨φ, hφ, hae, b, hb, hbt⟩ := exists_sq_approx hf
  set ψ : ℕ → R3 → ℝ := fun n y => φ n y ^ 2 with hψ_def
  have hψc : ∀ n, HasCompactSupport (ψ n) := fun n =>
    (hφ n).2.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  have hψd : ∀ n, ContDiff ℝ 2 (ψ n) := fun n => ((hφ n).1.pow 2).of_le (by simp)
  set V : ℕ → R3 → ℝ≥0∞ := fun n x => ‖newtonPotential3D (ψ n) x‖ₑ with hV_def
  have hVm : ∀ n, AEMeasurable (V n) volume := fun n =>
    (contDiff_newtonPotential3D (hψc n) (hψd n)).continuous.measurable.eNorm.aemeasurable
  have hpt : ∀ x, newtonMajorant f x ≤ liminf (fun n => V n x) atTop := by
    intro x
    have hae' : ∀ᵐ t : R3, Tendsto (fun n => ψ n (x - t)) atTop (𝓝 ‖f (x - t)‖) :=
      ((volume : Measure R3).measurePreserving_sub_left x).quasiMeasurePreserving.ae
        (p := fun y => Tendsto (fun n => ψ n y) atTop (𝓝 ‖f y‖)) hae
    calc newtonMajorant f x
        = ∫⁻ t, liminf (fun n => ENNReal.ofReal (newtonKernel3D t) *
            ENNReal.ofReal (ψ n (x - t))) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae'] with t ht
          refine (Tendsto.liminf_eq ?_).symm
          rw [← ofReal_norm]
          exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ht) (Or.inr ENNReal.ofReal_ne_top)
      _ ≤ liminf (fun n => ∫⁻ t, ENNReal.ofReal (newtonKernel3D t) *
            ENNReal.ofReal (ψ n (x - t))) atTop := by
          refine lintegral_liminf_le' fun n => ?_
          exact (measurable_newtonKernel3D.ennreal_ofReal.mul
            (((hψd n).continuous.comp (continuous_const.sub continuous_id)).measurable
              ).ennreal_ofReal).aemeasurable
      _ = liminf (fun n => ENNReal.ofReal (newtonPotential3D (ψ n) x)) atTop := by
          congr 1; funext n
          exact lintegral_newton_eq (hψc n) (hψd n).continuous (fun y => sq_nonneg _) x
      _ ≤ liminf (fun n => V n x) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          simp only [hV_def, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  calc eLpNorm (newtonMajorant f) 6 volume
      ≤ liminf (fun n => eLpNorm (V n) 6 volume) atTop :=
        eLpNorm_six_le_liminf (aemeasurable_newtonMajorant hf.aestronglyMeasurable) hVm hpt
    _ ≤ liminf (fun n => ((gnsConst ^ 2 : ℝ≥0) : ℝ≥0∞) * b n) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        rw [hV_def, eLpNorm_eNorm _
          (contDiff_newtonPotential3D (hψc n) (hψd n)).continuous.aestronglyMeasurable]
        exact (eLpNorm_newtonPotential3D_le (hψc n) (hψd n)).trans (by gcongr; exact hb n)
    _ = _ := (ENNReal.Tendsto.const_mul hbt (Or.inr ENNReal.coe_ne_top)).liminf_eq

section Rung4
local notation "Lc" => ContinuousLinearMap.lsmul ℝ ℂ

/-- Rung 3a as a domination: `|G_ζ| ≤ 32 Φ` a.e. -/
theorem faddeevKernel_le_newton {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ᵐ t : R3, ‖faddeevKernel3D τ t‖ₑ ≤ 32 * ENNReal.ofReal (newtonKernel3D t) := by
  filter_upwards [ae_coord_ne_zero] with t ht
  rw [← ofReal_norm]
  have e : 8 / (Real.pi * ‖t‖) = 32 * newtonKernel3D t := by
    simp only [newtonKernel3D, div_eq_mul_inv, mul_inv]; ring
  calc ENNReal.ofReal ‖faddeevKernel3D τ t‖ ≤ ENNReal.ofReal (8 / (Real.pi * ‖t‖)) :=
        ENNReal.ofReal_le_ofReal (norm_faddeevKernel3D_le hτ t ht)
    _ = _ := by
        rw [e, ENNReal.ofReal_mul (by norm_num)]; simp

/-- `∫ |G_ζ(t) f(x - t)| dt ≤ 32 (Φ ⋆ |f|)(x)`. -/
theorem lintegral_enorm_faddeevConv_le {τ : ℝ} (hτ : 0 ≤ τ) (f : R3 → ℂ) (x : R3) :
    ∫⁻ t, ‖Lc (faddeevKernel3D τ t) (f (x - t))‖ₑ ≤ 32 * newtonMajorant f x := by
  rw [newtonMajorant, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono_ae ?_
  filter_upwards [faddeevKernel_le_newton hτ] with t ht
  rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, eNorm_mul, ← mul_assoc]
  gcongr

/-- `G_ζ ⋆ f` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_faddeevConv (τ : ℝ) {f : R3 → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (faddeevKernel3D τ ⋆[Lc, volume] f) volume :=
  ((aestronglyMeasurable_faddeevKernel3D τ).convolution_integrand Lc hf).integral_prod_right'

/-- **Uniform `L^{6/5} → L^6` bound for the Faddeev convolution.** For `τ ≥ 0` and
`f ∈ L^{6/5}`, `‖G_ζ ⋆ f‖₆ ≤ 32 S² ‖f‖_{6/5}`. -/
theorem eLpNorm_faddeevConv_le {τ : ℝ} (hτ : 0 ≤ τ) {f : R3 → ℂ}
    (hf : MemLp f (6 / 5) volume) :
    eLpNorm (faddeevKernel3D τ ⋆[Lc, volume] f) 6 volume ≤
      ((32 * gnsConst ^ 2 : ℝ≥0) : ℝ≥0∞) * eLpNorm f (6 / 5) volume := by
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := 32) (g := newtonMajorant f)
    (aestronglyMeasurable_faddeevConv τ hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => (eNorm_integral_le_lintegral_eNorm _).trans
      ((lintegral_enorm_faddeevConv_le hτ f x).trans_eq (by simp))) 6
  calc _ ≤ _ := h
    _ ≤ (32 : ℝ≥0) * (((gnsConst ^ 2 : ℝ≥0) : ℝ≥0∞) * eLpNorm f (6 / 5) volume) := by
        gcongr; exact eLpNorm_newtonMajorant_le hf
    _ = _ := by push_cast; ring

/-- `G_ζ ⋆ f ∈ L^6` for `f ∈ L^{6/5}`. -/
theorem memLp_faddeevConv {τ : ℝ} (hτ : 0 ≤ τ) {f : R3 → ℂ} (hf : MemLp f (6 / 5) volume) :
    MemLp (faddeevKernel3D τ ⋆[Lc, volume] f) 6 volume :=
  (eLpNorm_faddeevConv_le hτ hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)

/-- For `f ∈ L^{6/5}` the integral defining `(G_ζ ⋆ f)(x)` converges absolutely for a.e. `x`. -/
theorem ae_convolutionExistsAt_faddeev {τ : ℝ} (hτ : 0 ≤ τ) {f : R3 → ℂ}
    (hf : MemLp f (6 / 5) volume) :
    ∀ᵐ x, ConvolutionExistsAt (faddeevKernel3D τ) f x Lc volume := by
  have hU := aemeasurable_newtonMajorant hf.aestronglyMeasurable
  have hfin : eLpNorm (newtonMajorant f) 6 volume < ⊤ :=
    (eLpNorm_newtonMajorant_le hf).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
  have h6 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hfin
  simp only [eNorm_eq_self] at h6
  filter_upwards [ae_lt_top' (hU.pow_const _) h6.ne] with x hx
  have hxU : newtonMajorant f x < ⊤ := by
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc] at hx
    simp at hx
  refine ⟨?_, ?_⟩
  · have hg : AEStronglyMeasurable (fun t => f (x - t)) volume :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_left_of_right_invariant volume x)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact (aestronglyMeasurable_faddeevKernel3D τ).mul hg
  · exact (lintegral_enorm_faddeevConv_le hτ f x).trans_lt
      (ENNReal.mul_lt_top (by simp) hxU)

/-- Additivity of `G_ζ ⋆ ·` on `L^{6/5}`, a.e. -/
theorem faddeevConv_add_ae {τ : ℝ} (hτ : 0 ≤ τ) {f g : R3 → ℂ} (hf : MemLp f (6 / 5) volume)
    (hg : MemLp g (6 / 5) volume) :
    faddeevKernel3D τ ⋆[Lc, volume] (f + g) =ᵐ[volume]
      faddeevKernel3D τ ⋆[Lc, volume] f + faddeevKernel3D τ ⋆[Lc, volume] g := by
  filter_upwards [ae_convolutionExistsAt_faddeev hτ hf, ae_convolutionExistsAt_faddeev hτ hg]
    with x hx1 hx2
  exact hx1.distrib_add hx2

/-- `G_ζ ⋆ (c f) = c (G_ζ ⋆ f)`. -/
theorem faddeevConv_smul (τ : ℝ) (c : ℂ) (f : R3 → ℂ) :
    faddeevKernel3D τ ⋆[Lc, volume] (c • f) = c • (faddeevKernel3D τ ⋆[Lc, volume] f) := by
  funext x
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.smul_apply]
  rw [← integral_const_mul]
  congr 1; funext t; ring

/-- The Faddeev resolvent `f ↦ G_ζ ⋆ f` as a linear map `L^{6/5} → L^6`, `τ ≥ 0`. -/
noncomputable def faddeevResolventLin {τ : ℝ} (hτ : 0 ≤ τ) : L65 →ₗ[ℂ] L6 where
  toFun u := (memLp_faddeevConv hτ (Lp.memLp u)).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    rw [convolution_congr Lc (EventuallyEq.refl _ _) (Lp.coeFn_add u v)]
    exact faddeevConv_add_ae hτ (Lp.memLp u) (Lp.memLp v)
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    rw [convolution_congr Lc (EventuallyEq.refl _ _) (Lp.coeFn_smul c u), faddeevConv_smul]

/-- The operator bound behind `faddeevResolventOp`. -/
theorem norm_faddeevResolventLin_le {τ : ℝ} (hτ : 0 ≤ τ) (u : L65) :
    ‖faddeevResolventLin hτ u‖ ≤ (32 * gnsConst ^ 2 : ℝ≥0) * ‖u‖ := by
  change ‖(memLp_faddeevConv hτ (Lp.memLp u)).toLp _‖ ≤ _
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  have h := eLpNorm_faddeevConv_le hτ (Lp.memLp u)
  calc (eLpNorm (faddeevKernel3D τ ⋆[Lc, volume] ⇑u) 6 volume).toReal
      ≤ (((32 * gnsConst ^ 2 : ℝ≥0) : ℝ≥0∞) * eLpNorm u (6 / 5) volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp u).ne) h
    _ = _ := by rw [ENNReal.toReal_mul]; rfl

/-- **AH85 rung 4.** The Faddeev resolvent `R_ζ f = G_ζ ⋆ f` as a bounded operator
`L^{6/5}(ℝ³) → L^6(ℝ³)`, for `ζ = τ (e₀ - i e₁)`, `τ ≥ 0`. -/
noncomputable def faddeevResolventOp {τ : ℝ} (hτ : 0 ≤ τ) : L65 →L[ℂ] L6 :=
  (faddeevResolventLin hτ).mkContinuous (32 * gnsConst ^ 2 : ℝ≥0)
    (norm_faddeevResolventLin_le hτ)

/-- `R_ζ u = G_ζ ⋆ u` a.e. -/
theorem faddeevResolventOp_ae {τ : ℝ} (hτ : 0 ≤ τ) (u : L65) :
    faddeevResolventOp hτ u =ᵐ[volume] faddeevKernel3D τ ⋆[Lc, volume] u :=
  MemLp.coeFn_toLp (memLp_faddeevConv hτ (Lp.memLp u))

/-- `R_ζ f = G_ζ ⋆ f` a.e., for a function `f ∈ L^{6/5}`. -/
theorem faddeevResolventOp_toLp_ae {τ : ℝ} (hτ : 0 ≤ τ) {f : R3 → ℂ}
    (hf : MemLp f (6 / 5) volume) :
    faddeevResolventOp hτ (hf.toLp f) =ᵐ[volume] faddeevKernel3D τ ⋆[Lc, volume] f := by
  rw [← convolution_congr Lc (EventuallyEq.refl _ _) (MemLp.coeFn_toLp hf)]
  exact faddeevResolventOp_ae hτ _

/-- **Uniform resolvent bound (AH85 rung 4).** `‖R_ζ‖_{L^{6/5} → L^6} ≤ 32 S²`, with `S` the
Gagliardo–Nirenberg–Sobolev constant of Mathlib, independent of `τ ≥ 0`. -/
theorem norm_faddeevResolventOp_le {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖faddeevResolventOp hτ‖ ≤ 32 * (gnsConst : ℝ) ^ 2 := by
  have := LinearMap.mkContinuous_norm_le (faddeevResolventLin hτ)
    (by positivity : (0 : ℝ) ≤ ((32 * gnsConst ^ 2 : ℝ≥0) : ℝ)) (norm_faddeevResolventLin_le hτ)
  unfold faddeevResolventOp
  simpa using this

/-- **CGO solutions for small `L^{3/2}` potentials, with the Faddeev resolvent (rungs 1 + 4).**
If `32 S² ‖q‖_{3/2} < 1`, then for every `τ ≥ 0` and `f ∈ L^6` the equation
`u = f + R_ζ (q u)` has exactly one solution `u ∈ L^6`, and `‖u‖ ≤ ‖f‖ / (1 - 32 S² ‖q‖)`,
a bound uniform in `τ`. -/
theorem existsUnique_cgo_faddeev {τ : ℝ} (hτ : 0 ≤ τ) (q : L32)
    (hq : 32 * (gnsConst : ℝ) ^ 2 * ‖q‖ < 1) (f : L6) :
    ∃! u : L6, u = f + faddeevResolventOp hτ (mulPot q u) ∧
      ‖u‖ ≤ ‖f‖ / (1 - 32 * (gnsConst : ℝ) ^ 2 * ‖q‖) := by
  set G := faddeevResolventOp hτ
  have hG : ‖G‖ * ‖q‖ ≤ 32 * (gnsConst : ℝ) ^ 2 * ‖q‖ :=
    mul_le_mul_of_nonneg_right (norm_faddeevResolventOp_le hτ) (norm_nonneg _)
  have hsmall : ‖G‖ * ‖q‖ < 1 := hG.trans_lt hq
  obtain ⟨u, ⟨hu, hb⟩, huniq⟩ := existsUnique_cgo_fixed G q hsmall f
  refine ⟨u, ⟨hu, hb.trans ?_⟩, fun v hv => huniq v ⟨hv.1, ?_⟩⟩
  · exact div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) (by linarith)
  · exact norm_le_of_eq_add (cgoOp G q) (norm_cgoOp_le G q) hsmall hv.1

/-- **The operator solves the Faddeev equation on smooth data (rungs 3b + 4).** For
`f ∈ C_c²(ℝ³, ℂ)` and `τ ≥ 0`, `R_ζ f` is a.e. equal to `u = G_ζ ⋆ f`, and
`Δu + 2ζ·∇u = f` at every point. -/
theorem faddeevResolventOp_solves {τ : ℝ} (hτ : 0 ≤ τ) {f : R3 → ℂ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    faddeevResolventOp hτ ((hf.continuous.memLp_of_hasCompactSupport hc :
        MemLp f (6 / 5) volume).toLp f) =ᵐ[volume] faddeevKernel3D τ ⋆[Lc, volume] f ∧
      ∀ x, Laplacian.laplacian (faddeevKernel3D τ ⋆[Lc, volume] f) x +
        2 * τ * (fderiv ℝ (faddeevKernel3D τ ⋆[Lc, volume] f) x (e3 0) -
          Complex.I * fderiv ℝ (faddeevKernel3D τ ⋆[Lc, volume] f) x (e3 1)) = f x :=
  ⟨faddeevResolventOp_toLp_ae hτ _, faddeev_resolvent hτ hf hc⟩

end Rung4

end MathlibExt.Analysis.Scattering.FaddeevResolventLp3D
