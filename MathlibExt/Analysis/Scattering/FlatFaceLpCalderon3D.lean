/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Partial-data Calderón uniqueness with one flat hidden face, `q ∈ L^{3/2}` (AH102b)

**Main theorem** (`flatFace_calderon_uniqueness_L32`). Let `H L = {x | -L/2 < ⟪x, e₀⟫}` and
`q₁, q₂ ∈ L^{3/2}(ℝ³)` vanish a.e. off `closedBall 0 R ∩ H L`. If every half-space very weak
solution of `(-Δ + q₁) u = 0` vanishing on the face `{⟪x, e₀⟫ = -L/2}` agrees a.e. on
`H L \ closedBall 0 R` with such a solution for `q₂` (`HalfDataSubset L R q₁ q₂`), then `q₁ = q₂`.
Nothing is measured on the face. The data are exterior Cauchy data on the accessible side, not a
Dirichlet-to-Neumann map; the equal-data-sets form is `flatFace_calderon_uniqueness_L32_of_eq`.
No hypothesis is named: no smallness, no `H¹`, no boundedness of `q`.

This is Isakov's flat-face partial-data setting (Isakov 2007, potentials in `L^∞`) with `L^∞`
replaced by `L^{3/2}`, in the very weak / exterior-data formulation of AH97a (#1159).

## Proof

* `FlatFaceLpReflection3D`: the even extension `q̃ = q + q ∘ refl L` stays in `L^{3/2}`; odd
  extensions of half-space solutions solve `(-Δ + q̃) u = 0` on `ℝ³` and back.
* Here: `u₁ = c₁ - c₁ ∘ refl L` with `c₁` the AH97a CGO for `q̃₁`, tested in the AH97a Alessandrini
  identity against the CGO `c₂` for `q̃₂`. The real direction `a` of the phases is chosen tangent
  to the face (`exists_face_pair`), so in the reflected cross term the real exponentials cancel and
  the phase is `θ e^{-i x·η}` with `|η| ≥ 2κ |⟪b, e₀⟫| → ∞` (`cgo_phase_mul_refl`). The cross plane
  wave goes to zero by Riemann-Lebesgue (`tendsto_integral_exp_neg_inner`); all four remainders are
  bounded by the AH97a Hölder split only (`lintegral_remainder_le`), the reflected corrections
  having the same `L⁶` and local `L^{6/5}` bounds since `refl L` preserves measure.
* Frequencies with `⟪ξ, e₁⟫ = 0` by continuity of the Fourier transform
  (`fourier_evenExt_sub_eq_zero`), then `L¹` Fourier injectivity.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal Laplacian InnerProductSpace FourierTransform
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D
open MathlibExt.Analysis.Scattering.FaddeevResolventLp3D
open MathlibExt.Analysis.Scattering.FaddeevCGOBall3D
open MathlibExt.Analysis.Scattering.LpPotentialCalderon3D
open MathlibExt.Analysis.Scattering.LpPotentialCalderonUniqueness3D
open MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D

namespace MathlibExt.Analysis.Scattering.FlatFaceLpCalderon3D

/-! ### Frames tangent to the face -/

section Frames

theorem inner_e3 (i j : Fin 3) : ⟪e3 i, e3 j⟫_ℝ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.1 e3.orthonormal i j

/-- An orthonormal pair orthogonal to `ξ` with `a` tangent to the face and `b` not, when
`⟪ξ, e₁⟫ ≠ 0`. -/
theorem exists_face_pair {ξ : R3} (hξ : ⟪ξ, e3 1⟫_ℝ ≠ 0) :
    ∃ a b : R3, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫_ℝ = 0 ∧ ⟪a, ξ⟫_ℝ = 0 ∧ ⟪b, ξ⟫_ℝ = 0 ∧
      ⟪a, e0⟫_ℝ = 0 ∧ ⟪b, e0⟫_ℝ ≠ 0 := by
  set r := ⟪ξ, e3 0⟫_ℝ
  set s := ⟪ξ, e3 1⟫_ℝ
  set t := ⟪ξ, e3 2⟫_ℝ
  set n := Real.sqrt (s ^ 2 + t ^ 2)
  set m := Real.sqrt (s ^ 2 + t ^ 2 + r ^ 2)
  have hs2 : 0 < s ^ 2 := by positivity
  have hn2 : n ^ 2 = s ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hm2 : m ^ 2 = s ^ 2 + t ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hn : 0 < n := Real.sqrt_pos.2 (by positivity)
  have hm : 0 < m := Real.sqrt_pos.2 (by positivity)
  have i00 := inner_e3 0 0
  have i11 := inner_e3 1 1
  have i22 := inner_e3 2 2
  have i01 := inner_e3 0 1
  have i02 := inner_e3 0 2
  have i10 := inner_e3 1 0
  have i12 := inner_e3 1 2
  have i20 := inner_e3 2 0
  have i21 := inner_e3 2 1
  simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false] at i00 i11 i22 i01 i02 i10 i12 i20 i21
  have hξ0 : ⟪e3 0, ξ⟫_ℝ = r := real_inner_comm _ _
  have hξ1 : ⟪e3 1, ξ⟫_ℝ = s := real_inner_comm _ _
  have hξ2 : ⟪e3 2, ξ⟫_ℝ = t := real_inner_comm _ _
  set a : R3 := n⁻¹ • (t • e3 1 - s • e3 2)
  set b : R3 := (n * m)⁻¹ • ((-(n ^ 2)) • e3 0 + (r * s) • e3 1 + (r * t) • e3 2)
  have hnm : n * m ≠ 0 := by positivity
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine norm_eq_one_of_inner ?_
    simp only [a, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, i11, i22,
      i12, i21, RCLike.conj_to_real]
    field_simp
    nlinarith [hn2]
  · refine norm_eq_one_of_inner ?_
    simp only [b, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, i00, i11,
      i22, i01, i02, i10, i12, i20, i21, RCLike.conj_to_real]
    field_simp
    nlinarith [hn2, hm2]
  · simp only [a, b, inner_smul_left, inner_smul_right, inner_add_right, inner_sub_left, i11, i22,
      i10, i12, i20, i21, RCLike.conj_to_real]
    ring
  · simp only [a, inner_smul_left, inner_sub_left, inner_smul_left, hξ1, hξ2,
      RCLike.conj_to_real]
    ring
  · simp only [b, inner_smul_left, inner_add_left, hξ0, hξ1, hξ2, RCLike.conj_to_real]
    rw [hn2]; ring
  · simp only [a, e0, inner_smul_left, inner_sub_left, i10, i20, RCLike.conj_to_real]
    ring
  · simp only [b, e0, inner_smul_left, inner_add_left, i00, i10, i20, RCLike.conj_to_real]
    have : (n * m)⁻¹ * (-(n ^ 2) * 1 + r * s * 0 + r * t * 0) = -(n / m) := by
      field_simp; ring
    rw [this, neg_ne_zero]
    positivity

/-- The two frames for frequency `ξ` at a given large `τ`, built on a given pair `a, b`. -/
theorem exists_face_frames {ξ a b : R3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℝ = 0)
    (haξ : ⟪a, ξ⟫_ℝ = 0) (hbξ : ⟪b, ξ⟫_ℝ = 0) {τ : ℝ} (hτ : 0 < τ)
    (hτξ : ‖ξ‖ ^ 2 / 4 ≤ τ ^ 2) :
    ∃ O₁ O₂ : R3 ≃ₗᵢ[ℝ] R3, ∃ c₁ c₂ : R3, τ • (c₁ + c₂) = ξ ∧ O₁ (e3 0) = a ∧
      O₁ (e3 1) = c₁ ∧ O₂ (e3 0) = -a ∧ O₂ (e3 1) = c₂ ∧
      2 * (τ * ⟪c₁, e0⟫_ℝ) = ⟪ξ, e0⟫_ℝ + 2 * Real.sqrt (τ ^ 2 - ‖ξ‖ ^ 2 / 4) * ⟪b, e0⟫_ℝ := by
  set κ := Real.sqrt (τ ^ 2 - ‖ξ‖ ^ 2 / 4)
  have hκ : κ ^ 2 = τ ^ 2 - ‖ξ‖ ^ 2 / 4 := Real.sq_sqrt (by linarith)
  have hτ0 : τ ≠ 0 := hτ.ne'
  set c₁ : R3 := τ⁻¹ • ((1 / 2 : ℝ) • ξ + κ • b)
  set c₂ : R3 := τ⁻¹ • ((1 / 2 : ℝ) • ξ - κ • b)
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hξξ : ⟪ξ, ξ⟫_ℝ = ‖ξ‖ ^ 2 := real_inner_self_eq_norm_sq ξ
  have hξb : ⟪ξ, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact hbξ
  have h1 : ‖c₁‖ = 1 := by
    refine norm_eq_one_of_inner ?_
    simp only [c₁, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hbb, hξξ,
      hξb, hbξ, RCLike.conj_to_real]
    field_simp
    nlinarith [hκ]
  have h2 : ‖c₂‖ = 1 := by
    refine norm_eq_one_of_inner ?_
    simp only [c₂, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hbb, hξξ,
      hξb, hbξ, RCLike.conj_to_real]
    field_simp
    nlinarith [hκ]
  have hac₁ : ⟪a, c₁⟫_ℝ = 0 := by
    simp [c₁, inner_smul_right, inner_add_right, haξ, hab]
  have hac₂ : ⟪-a, c₂⟫_ℝ = 0 := by
    simp [c₂, inner_smul_right, inner_sub_right, haξ, hab]
  obtain ⟨O₁, h10, h11⟩ := exists_rot ha h1 hac₁
  obtain ⟨O₂, h20, h21⟩ := exists_rot (by rw [norm_neg, ha]) h2 hac₂
  refine ⟨O₁, O₂, c₁, c₂, ?_, h10, h11, h20, h21, ?_⟩
  · simp only [c₁, c₂, ← smul_add, smul_smul, mul_inv_cancel₀ hτ0, one_smul]
    rw [add_add_sub_cancel, ← add_smul]; norm_num
  · simp only [c₁, inner_smul_left, inner_add_left, RCLike.conj_to_real]
    field_simp

/-- **The reflected cross phase.** With the real direction `a` tangent to the face, the real
exponentials cancel and the product is a constant of modulus one times a plane wave. -/
theorem cgo_phase_mul_refl (L τ : ℝ) {ξ a c₁ c₂ : R3} (hξ : τ • (c₁ + c₂) = ξ)
    (hae : ⟪a, e0⟫_ℝ = 0) {O₁ O₂ : R3 ≃ₗᵢ[ℝ] R3} (h10 : O₁ (e3 0) = a) (h11 : O₁ (e3 1) = c₁)
    (h20 : O₂ (e3 0) = -a) (h21 : O₂ (e3 1) = c₂) (x : R3) :
    Complex.exp (-conjCLM τ (O₁.symm (refl L x))) * Complex.exp (-conjCLM τ (O₂.symm x)) =
      Complex.exp (Complex.I * ((τ * L * ⟪c₁, e0⟫_ℝ : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (⟪x, ξ - (2 * (τ * ⟪c₁, e0⟫_ℝ)) • e0⟫_ℝ : ℂ))) := by
  rw [← Complex.exp_add, ← Complex.exp_add, neg_conjCLM_rot_symm, neg_conjCLM_rot_symm, h10, h11,
    h20, h21]
  congr 1
  rw [inner_refl_left, inner_refl_left, hae, inner_sub_right, real_inner_smul_right, ← hξ,
    inner_smul_right, inner_add_right, inner_neg_left, real_inner_comm x c₁,
    real_inner_comm x c₂]
  push_cast; ring

end Frames

/-! ### Riemann-Lebesgue and the remainder bound -/

section Remainder

/-- Riemann-Lebesgue in the form used here. -/
theorem tendsto_integral_exp_neg_inner {ι : Type*} {l : Filter ι} (f : R3 → ℂ) {η : ι → R3}
    (hη : Tendsto (fun i => ‖η i‖) l atTop) :
    Tendsto (fun i => ∫ x, Complex.exp (-(Complex.I * (⟪x, η i⟫_ℝ : ℂ))) * f x) l (𝓝 0) := by
  have RL := tendsto_integral_exp_inner_smul_cocompact (V := R3) f
  have hc : Tendsto (fun i => (2 * π)⁻¹ • η i) l (cocompact R3) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
    simp only [dist_zero_right, norm_smul, norm_inv, norm_mul, Real.norm_ofNat, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    exact Tendsto.const_mul_atTop (by positivity) hη
  refine (RL.comp hc).congr fun i => ?_
  simp only [Function.comp_apply]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, real_inner_smul_right]
  congr 1
  congr 1
  push_cast
  field_simp

/-- The constant `‖1_{B_R}‖₆`. -/
def ballC (R : ℝ) : ℝ≥0∞ :=
  eLpNorm ((Metric.closedBall (0 : R3) R).indicator fun _ => (1 : ℂ)) 6 volume

theorem ballC_ne_top (R : ℝ) : ballC R ≠ ⊤ :=
  (memLp_indicator_const 6 measurableSet_closedBall.nullMeasurableSet (1 : ℂ)
    (Or.inr measure_closedBall_lt_top.ne)).eLpNorm_ne_top

/-- **The remainder bound** (the AH97a Hölder split, for two arbitrary corrections). -/
theorem lintegral_remainder_le {d E Q₁ Q₂ f₁ f₂ : R3 → ℂ} {R : ℝ} {M : ℝ≥0}
    (hEn : ∀ x, ‖E x‖ₑ = 1) (hdm : AEStronglyMeasurable d volume)
    (hdB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → d x = 0)
    (hQ₁ : AEStronglyMeasurable Q₁ volume) (hsplit : ∀ x, d x = Q₁ x + Q₂ x)
    (hM : ∀ x, ‖Q₂ x‖ₑ ≤ M)
    (hQ₂B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → Q₂ x = 0)
    (hf₁ : AEStronglyMeasurable f₁ volume) (hf₂ : AEStronglyMeasurable f₂ volume)
    {K₁ K₂ j₁ j₂ : ℝ≥0∞} (hK₁ : eLpNorm f₁ 6 volume ≤ K₁) (hK₂ : eLpNorm f₂ 6 volume ≤ K₂)
    (hj₁ : eLpNorm ((Metric.closedBall (0 : R3) R).indicator f₁) (6 / 5) volume ≤ j₁)
    (hj₂ : eLpNorm ((Metric.closedBall (0 : R3) R).indicator f₂) (6 / 5) volume ≤ j₂) :
    ∫⁻ x, ‖E x * d x * (f₁ x + f₂ x + f₁ x * f₂ x)‖ₑ ≤
      eLpNorm Q₁ (3 / 2) volume * (K₁ * ballC R + K₂ * ballC R + K₁ * K₂) +
        M * (j₁ * ballC R + j₂ * ballC R + j₁ * K₂) := by
  set B := Metric.closedBall (0 : R3) R
  set one : R3 → ℂ := B.indicator fun _ => (1 : ℂ)
  set c := ballC R
  have hone_m : AEStronglyMeasurable one volume :=
    aestronglyMeasurable_const.indicator measurableSet_closedBall
  have hpt2 : ∀ᵐ x ∂volume, ‖E x * d x * (f₁ x + f₂ x + f₁ x * f₂ x)‖ₑ ≤
      ‖Q₁ x + Q₂ x‖ₑ * ‖f₁ x‖ₑ * ‖one x‖ₑ + ‖Q₁ x + Q₂ x‖ₑ * ‖f₂ x‖ₑ * ‖one x‖ₑ +
        ‖Q₁ x + Q₂ x‖ₑ * ‖f₁ x‖ₑ * ‖f₂ x‖ₑ := by
    filter_upwards [hdB] with x hx
    rw [← hsplit x]
    by_cases hxB : x ∈ B
    · have h1 : ‖one x‖ₑ = 1 := by simp [one, indicator_of_mem hxB]
      rw [h1, eNorm_mul, eNorm_mul, hEn, one_mul, mul_one, mul_one]
      calc ‖d x‖ₑ * ‖f₁ x + f₂ x + f₁ x * f₂ x‖ₑ
          ≤ ‖d x‖ₑ * (‖f₁ x‖ₑ + ‖f₂ x‖ₑ + ‖f₁ x‖ₑ * ‖f₂ x‖ₑ) := by
            gcongr
            exact (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) (eNorm_mul _ _).le)
        _ = _ := by ring
    · rw [hx hxB]; simp
  have hQ₂m : AEStronglyMeasurable Q₂ volume := by
    have : Q₂ = fun x => d x - Q₁ x := funext fun x => by rw [hsplit x]; ring
    rw [this]; exact hdm.sub hQ₁
  have hdm' : AEStronglyMeasurable (fun x => Q₁ x + Q₂ x) volume := hQ₁.add hQ₂m
  have L1 := lintegral_split_le hQ₁ hf₁ hone_m hM hQ₂B
  have L2 := lintegral_split_le hQ₁ hf₂ hone_m hM hQ₂B
  have L3 := lintegral_split_le hQ₁ hf₁ hf₂ hM hQ₂B
  calc ∫⁻ x, ‖E x * d x * (f₁ x + f₂ x + f₁ x * f₂ x)‖ₑ
      ≤ ∫⁻ x, (‖Q₁ x + Q₂ x‖ₑ * ‖f₁ x‖ₑ * ‖one x‖ₑ + ‖Q₁ x + Q₂ x‖ₑ * ‖f₂ x‖ₑ * ‖one x‖ₑ +
        ‖Q₁ x + Q₂ x‖ₑ * ‖f₁ x‖ₑ * ‖f₂ x‖ₑ) := lintegral_mono_ae hpt2
    _ = (∫⁻ x, ‖Q₁ x + Q₂ x‖ₑ * ‖f₁ x‖ₑ * ‖one x‖ₑ) +
        (∫⁻ x, ‖Q₁ x + Q₂ x‖ₑ * ‖f₂ x‖ₑ * ‖one x‖ₑ) +
        ∫⁻ x, ‖Q₁ x + Q₂ x‖ₑ * ‖f₁ x‖ₑ * ‖f₂ x‖ₑ := by
      have hm1 : AEMeasurable (fun x => ‖Q₁ x + Q₂ x‖ₑ * ‖f₁ x‖ₑ * ‖one x‖ₑ) volume :=
        (hdm'.eNorm.mul hf₁.eNorm).mul hone_m.eNorm
      have hm2 : AEMeasurable (fun x => ‖Q₁ x + Q₂ x‖ₑ * ‖f₂ x‖ₑ * ‖one x‖ₑ) volume :=
        (hdm'.eNorm.mul hf₂.eNorm).mul hone_m.eNorm
      have hm12 : AEMeasurable (fun x => ‖Q₁ x + Q₂ x‖ₑ * ‖f₁ x‖ₑ * ‖one x‖ₑ +
          ‖Q₁ x + Q₂ x‖ₑ * ‖f₂ x‖ₑ * ‖one x‖ₑ) volume := hm1.add hm2
      rw [lintegral_add_left' hm12, lintegral_add_left' hm1]
    _ ≤ (eLpNorm Q₁ (3 / 2) volume * eLpNorm f₁ 6 volume * c +
          M * (eLpNorm (B.indicator f₁) (6 / 5) volume * c)) +
        (eLpNorm Q₁ (3 / 2) volume * eLpNorm f₂ 6 volume * c +
          M * (eLpNorm (B.indicator f₂) (6 / 5) volume * c)) +
        (eLpNorm Q₁ (3 / 2) volume * eLpNorm f₁ 6 volume * eLpNorm f₂ 6 volume +
          M * (eLpNorm (B.indicator f₁) (6 / 5) volume * eLpNorm f₂ 6 volume)) :=
      add_le_add (add_le_add L1 L2) L3
    _ ≤ (eLpNorm Q₁ (3 / 2) volume * K₁ * c + M * (j₁ * c)) +
        (eLpNorm Q₁ (3 / 2) volume * K₂ * c + M * (j₂ * c)) +
        (eLpNorm Q₁ (3 / 2) volume * K₁ * K₂ + M * (j₁ * K₂)) := by
      gcongr
    _ = _ := by ring

theorem eLpNorm_indicator_mono_ball {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) {r s : ℝ}
    (hrs : r ≤ s) (p : ℝ≥0∞) :
    eLpNorm ((Metric.closedBall (0 : R3) r).indicator f) p volume ≤
      eLpNorm ((Metric.closedBall (0 : R3) s).indicator f) p volume := by
  refine eLpNorm_mono (hf.indicator measurableSet_closedBall) fun x => ?_
  by_cases hx : x ∈ Metric.closedBall (0 : R3) r
  · rw [indicator_of_mem hx, indicator_of_mem (Metric.closedBall_subset_closedBall hrs hx)]
  · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _

theorem eLpNorm_indicator_comp_refl_le (L : ℝ) {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume)
    {r : ℝ} (p : ℝ≥0∞) :
    eLpNorm ((Metric.closedBall (0 : R3) r).indicator fun x => f (refl L x)) p volume ≤
      eLpNorm ((Metric.closedBall (0 : R3) (r + |L|)).indicator f) p volume := by
  have hm : AEStronglyMeasurable ((Metric.closedBall (0 : R3) (r + |L|)).indicator f) volume :=
    hf.indicator measurableSet_closedBall
  rw [← eLpNorm_comp_measurePreserving hm (measurePreserving_refl L)]
  refine eLpNorm_mono ((hf.comp_measurePreserving (measurePreserving_refl L)).indicator
    measurableSet_closedBall) fun x => ?_
  by_cases hx : x ∈ Metric.closedBall (0 : R3) r
  · have hx' : refl L x ∈ Metric.closedBall (0 : R3) (r + |L|) := by
      simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      linarith [norm_refl_le L x]
    rw [indicator_of_mem hx]
    simp only [Function.comp_apply, indicator_of_mem hx', le_refl]
  · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _

end Remainder

/-! ### The CGO limit with the reflected cross term -/

section Main

/-- The even extension of an `L^{3/2}` potential as an element of `L^{3/2}`. -/
def evenL (L : ℝ) (q : L32) : L32 := (memLp_evenExt L (Lp.memLp q)).toLp _

theorem evenL_ae (L : ℝ) (q : L32) : (evenL L q : R3 → ℂ) =ᵐ[volume] evenExt L q :=
  MemLp.coeFn_toLp _

theorem evenL_vanish (L : ℝ) {q : L32} {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) :
    ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) (R + |L|) → evenL L q x = 0 := by
  filter_upwards [evenL_ae L q, evenExt_ae_vanish L hqB] with x h1 h2 hx
  rw [h1, h2 hx]

theorem vanish_mono {q : R3 → ℂ} {r s : ℝ} (hrs : r ≤ s)
    (h : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) r → q x = 0) :
    ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) s → q x = 0 := by
  filter_upwards [h] with x hx hxs
  exact hx fun h' => hxs (Metric.closedBall_subset_closedBall hrs h')

/-- The modulus of the reflected cross frequency grows linearly in `τ`. -/
theorem tendsto_norm_crossFreq {ξ b : R3} (hb0 : ⟪b, e0⟫_ℝ ≠ 0) :
    Tendsto (fun τ : ℝ => ‖ξ - (⟪ξ, e0⟫_ℝ + 2 * Real.sqrt (τ ^ 2 - ‖ξ‖ ^ 2 / 4) * ⟪b, e0⟫_ℝ) •
      e0‖) atTop atTop := by
  have hb : 0 < 2 * |⟪b, e0⟫_ℝ| := by positivity
  have hlin : Tendsto (fun τ : ℝ => 2 * |⟪b, e0⟫_ℝ| * (τ - ‖ξ‖)) atTop atTop :=
    Tendsto.const_mul_atTop hb (tendsto_atTop_add_const_right _ _ tendsto_id)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop ‖ξ‖] with τ hτ
  set κ := Real.sqrt (τ ^ 2 - ‖ξ‖ ^ 2 / 4)
  have hκ : τ - ‖ξ‖ ≤ κ := by
    have h0 : 0 ≤ τ - ‖ξ‖ := by linarith
    rw [← Real.sqrt_sq h0]
    exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg ξ])
  have hin : ⟪ξ - (⟪ξ, e0⟫_ℝ + 2 * κ * ⟪b, e0⟫_ℝ) • e0, e0⟫_ℝ = -(2 * κ * ⟪b, e0⟫_ℝ) := by
    rw [inner_sub_left, real_inner_smul_left, inner_e0_e0]; ring
  have hle := abs_real_inner_le_norm (ξ - (⟪ξ, e0⟫_ℝ + 2 * κ * ⟪b, e0⟫_ℝ) • e0) e0
  rw [hin, norm_e0, mul_one, abs_neg, abs_mul, abs_mul, abs_two,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hle
  calc 2 * |⟪b, e0⟫_ℝ| * (τ - ‖ξ‖) ≤ 2 * |⟪b, e0⟫_ℝ| * κ := by gcongr
    _ = 2 * κ * |⟪b, e0⟫_ℝ| := by ring
    _ ≤ _ := hle

theorem norm_exp_I_mul (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- **The CGO limit for the flat face.** Under half-space data inclusion with the face hidden, the
even extension of `q₁ - q₂` has vanishing Fourier transform at every `ξ` with `⟪ξ, e₁⟫ ≠ 0`. -/
theorem fourier_evenL_sub_eq_zero_of_ne {R L : ℝ} (q₁ q₂ : L32)
    (hq₁ : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R ∩ H L → q₁ x = 0)
    (hq₂ : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R ∩ H L → q₂ x = 0)
    (h : HalfDataSubset L R q₁ q₂) {ξ : R3} (hξ1 : ⟪ξ, e3 1⟫_ℝ ≠ 0) :
    ∫ x, Complex.exp (-(Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) * (evenL L q₁ x - evenL L q₂ x) = 0 := by
  have hq₁H : ∀ᵐ x ∂volume, x ∉ H L → (q₁ : R3 → ℂ) x = 0 := by
    filter_upwards [hq₁] with x hx hxH; exact hx fun h' => hxH h'.2
  have hq₂H : ∀ᵐ x ∂volume, x ∉ H L → (q₂ : R3 → ℂ) x = 0 := by
    filter_upwards [hq₂] with x hx hxH; exact hx fun h' => hxH h'.2
  have hq₁B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → (q₁ : R3 → ℂ) x = 0 := by
    filter_upwards [hq₁] with x hx hxB; exact hx fun h' => hxB h'.1
  have hq₂B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → (q₂ : R3 → ℂ) x = 0 := by
    filter_upwards [hq₂] with x hx hxB; exact hx fun h' => hxB h'.1
  set R₁ := R + |L|
  set R₂ := R₁ + |L|
  have hR₁₂ : R₁ ≤ R₂ := le_add_of_nonneg_right (abs_nonneg L)
  set V₁ := evenL L q₁
  set V₂ := evenL L q₂
  have hV₁B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R₁ → V₁ x = 0 := evenL_vanish L hq₁B
  have hV₂B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R₁ → V₂ x = 0 := evenL_vanish L hq₂B
  have hV₁B₂ := vanish_mono hR₁₂ hV₁B
  have hV₂B₂ := vanish_mono hR₁₂ hV₂B
  set B₁ := Metric.closedBall (0 : R3) R₁
  set B₂ := Metric.closedBall (0 : R3) R₂
  set E : R3 → ℂ := fun x => Complex.exp (-(Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) with hEdef
  set d : R3 → ℂ := fun x => V₁ x - V₂ x with hddef
  set F := ∫ x, E x * d x with hFdef
  have hEn : ∀ x, ‖E x‖ₑ = 1 := fun x => enorm_exp_neg_I_mul _
  have hEc : Continuous E := by simp only [E]; fun_prop
  have hdm : MemLp d (3 / 2) volume := (Lp.memLp V₁).sub (Lp.memLp V₂)
  have hdB : ∀ᵐ x ∂volume, x ∉ B₁ → d x = 0 := by
    filter_upwards [hV₁B, hV₂B] with x h1 h2 hx
    simp only [d]; rw [h1 hx, h2 hx, sub_zero]
  have hdi : Integrable d volume := integrable_sub_pot V₁ V₂ hV₁B hV₂B
  set c := ballC R₁
  have hc : c ≠ ⊤ := ballC_ne_top R₁
  -- the fixed pair tangent to the face
  obtain ⟨a, b, ha, hb, hab, haξ, hbξ, hae, hbe⟩ := exists_face_pair hξ1
  set η : ℝ → R3 := fun τ =>
    ξ - (⟪ξ, e0⟫_ℝ + 2 * Real.sqrt (τ ^ 2 - ‖ξ‖ ^ 2 / 4) * ⟪b, e0⟫_ℝ) • e0 with hηdef
  set G : ℝ → ℂ := fun τ => ∫ x, Complex.exp (-(Complex.I * (⟪x, η τ⟫_ℝ : ℂ))) * d x
  have hG : Tendsto (fun τ => ‖G τ‖ₑ) atTop (𝓝 0) := by
    have h1 := tendsto_integral_exp_neg_inner (l := atTop) d (η := η)
      (tendsto_norm_crossFreq (ξ := ξ) hbe)
    have h2 := h1.eNorm
    rwa [eNorm_zero] at h2
  obtain ⟨τ₁, hτ₁, hS₁⟩ := exists_tau_norm_cgoBallOp_rot_le V₁ hV₁B₂
  obtain ⟨τ₂, hτ₂, hS₂⟩ := exists_tau_norm_cgoBallOp_rot_le V₂ hV₂B₂
  set P₁ := eLpNorm (potBall V₁ R₂) (6 / 5) volume
  set P₂ := eLpNorm (potBall V₂ R₂) (6 / 5) volume
  set K₁ := ENNReal.ofReal (64 * (gnsConst : ℝ) ^ 2 * ‖potBall V₁ R₂‖)
  set K₂ := ENNReal.ofReal (64 * (gnsConst : ℝ) ^ 2 * ‖potBall V₂ R₂‖)
  set J : ℝ → ℝ≥0∞ := fun τ =>
    ∫⁻ t in Metric.closedBall (0 : R3) (2 * R₂), ‖faddeevKernel3D τ t‖ₑ
  set T := max (max τ₁ τ₂) (1 + ‖ξ‖)
  set A := K₁ * c + K₂ * c + K₁ * K₂
  -- the key bound at one large `τ`, for every split of `d`
  have key : ∀ τ, T ≤ τ → ∀ (Q₁ Q₂ : R3 → ℂ) (M : ℝ≥0), AEStronglyMeasurable Q₁ volume →
      (∀ x, d x = Q₁ x + Q₂ x) → (∀ x, ‖Q₂ x‖ₑ ≤ M) →
      (∀ᵐ x ∂volume, x ∉ B₁ → Q₂ x = 0) →
      ‖F‖ₑ ≤ (eLpNorm Q₁ (3 / 2) volume * A + J τ * (M * (2 * P₁ * c + 2 * P₂ * c + 2 * P₁ * K₂)))
        + (eLpNorm Q₁ (3 / 2) volume * A +
          J τ * (M * (2 * P₁ * c + 2 * P₂ * c + 2 * P₁ * K₂))) + ‖G τ‖ₑ := by
    intro τ hτT
    have hξτ : 1 + ‖ξ‖ ≤ τ := (le_max_right _ _).trans hτT
    have hτ0 : 0 ≤ τ := by linarith [norm_nonneg ξ]
    have hτpos : 0 < τ := by linarith [norm_nonneg ξ]
    have hτξ : ‖ξ‖ ^ 2 / 4 ≤ τ ^ 2 := by nlinarith [norm_nonneg ξ]
    have hτ₁ : τ₁ ≤ τ := (le_max_left _ _).trans ((le_max_left _ _).trans hτT)
    have hτ₂ : τ₂ ≤ τ := (le_max_right _ _).trans ((le_max_left _ _).trans hτT)
    obtain ⟨O₁, O₂, c₁, c₂, hξ, h10, h11, h20, h21, hc₁e⟩ :=
      exists_face_frames ha hb hab haξ hbξ hτpos hτξ
    obtain ⟨ψ₁, hψ₁, hK₁, hJ₁⟩ :=
      exists_psi_of_norm_le hτ0 (rotL_vanish O₁ hV₁B₂) (hS₁ τ hτ0 hτ₁ O₁)
    obtain ⟨ψ₂, hψ₂, hK₂, hJ₂⟩ :=
      exists_psi_of_norm_le hτ0 (rotL_vanish O₂ hV₂B₂) (hS₂ τ hτ0 hτ₂ O₂)
    set u₁ : R3 → ℂ := cgoU τ ψ₁ ∘ O₁.symm
    set v : R3 → ℂ := cgoU τ ψ₂ ∘ O₂.symm
    have hu₁ : IsVWSol V₁ u₁ := IsVWSol.comp_rot_symm O₁
      (IsVWSol.congr_pot (isVWSol_cgoU hτ0 (rotL_vanish O₁ hV₁B₂) hψ₁) (rotL_ae O₁ V₁))
    have hv : IsVWSol V₂ v := IsVWSol.comp_rot_symm O₂
      (IsVWSol.congr_pot (isVWSol_cgoU hτ0 (rotL_vanish O₂ hV₂B₂) hψ₂) (rotL_ae O₂ V₂))
    -- the odd solution and the data
    have hu₁e : IsVWSol (evenExt L q₁) u₁ := IsVWSol.congr_pot hu₁ (evenL_ae L q₁)
    obtain ⟨w₁, hw₁def⟩ : ∃ f : R3 → ℂ, f = fun x => u₁ x - u₁ (refl L x) := ⟨_, rfl⟩
    have hw₁e : IsVWSol (evenExt L q₁) w₁ := by
      rw [hw₁def]
      exact IsVWSol.sub (memLp_evenExt L (Lp.memLp q₁)) hu₁e
        (IsVWSol.comp_refl L hu₁e (evenExt_refl L q₁))
    have hodd : ∀ x, w₁ (refl L x) = -w₁ x := fun x => by rw [hw₁def]; simp only [refl_refl]; ring
    have hhalf : IsHalfSol L q₁ w₁ := isHalfSol_of_odd L hq₁H (Lp.memLp q₁) hw₁e hodd
    obtain ⟨u₂, hu₂, hag⟩ := h w₁ hhalf
    have hU₂ : IsVWSol V₂ (oddExt L u₂) :=
      IsVWSol.congr_pot (isVWSol_oddExt L (Lp.memLp q₂) hq₂H hu₂) (evenL_ae L q₂).symm
    have hw₁ : IsVWSol V₁ w₁ := IsVWSol.congr_pot hw₁e (evenL_ae L q₁).symm
    have hext := oddExt_ae_eq_off_ball L hodd hag
    have hP₁ : IsPot R₁ (V₁ : R3 → ℂ) := ⟨Lp.memLp V₁, hV₁B⟩
    have hP₂ : IsPot R₁ (V₂ : R3 → ℂ) := ⟨Lp.memLp V₂, hV₂B⟩
    have hA : ∫ x, (V₁ x - V₂ x) * w₁ x * v x = 0 :=
      integral_sub_mul_mul_eq_zero hP₁ hP₂ hw₁ hU₂ hext hv
    -- corrections
    obtain ⟨φ₁, hφ₁⟩ : ∃ f : R3 → ℂ, f = fun x => ψ₁ (O₁.symm x) := ⟨_, rfl⟩
    obtain ⟨φ₂, hφ₂⟩ : ∃ f : R3 → ℂ, f = fun x => ψ₂ (O₂.symm x) := ⟨_, rfl⟩
    obtain ⟨φ₃, hφ₃⟩ : ∃ f : R3 → ℂ, f = fun x => φ₁ (refl L x) := ⟨_, rfl⟩
    obtain ⟨Hh, hHh⟩ : ∃ f : R3 → ℂ, f = fun x => φ₁ x + φ₂ x + φ₁ x * φ₂ x := ⟨_, rfl⟩
    obtain ⟨Hr, hHr⟩ : ∃ f : R3 → ℂ, f = fun x => φ₃ x + φ₂ x + φ₃ x * φ₂ x := ⟨_, rfl⟩
    obtain ⟨θ, hθdef⟩ : ∃ z : ℂ, z = Complex.exp (Complex.I * ((τ * L * ⟪c₁, e0⟫_ℝ : ℝ) : ℂ)) :=
      ⟨_, rfl⟩
    obtain ⟨E', hE'def⟩ : ∃ f : R3 → ℂ,
        f = fun x => Complex.exp (-(Complex.I * (⟪x, η τ⟫_ℝ : ℂ))) := ⟨_, rfl⟩
    have hE'n : ∀ x, ‖E' x‖ₑ = 1 := fun x => by rw [hE'def]; exact enorm_exp_neg_I_mul _
    have hE'c : Continuous E' := by rw [hE'def]; fun_prop
    have hθ : ‖θ‖ₑ = 1 := by
      rw [hθdef, ← ofReal_norm, norm_exp_I_mul, ENNReal.ofReal_one]
    have hGτ : G τ = ∫ x, E' x * d x := by rw [hE'def]
    have hη : ξ - (2 * (τ * ⟪c₁, e0⟫_ℝ)) • e0 = η τ := by
      simp only [η]; rw [hc₁e]
    have hφ₁m : AEStronglyMeasurable φ₁ volume := by
      rw [hφ₁]
      exact (Lp.aestronglyMeasurable ψ₁).comp_measurePreserving (measurePreserving_rot O₁.symm)
    have hφ₂m : AEStronglyMeasurable φ₂ volume := by
      rw [hφ₂]
      exact (Lp.aestronglyMeasurable ψ₂).comp_measurePreserving (measurePreserving_rot O₂.symm)
    have hφ₃m : AEStronglyMeasurable φ₃ volume := by
      rw [hφ₃]; exact hφ₁m.comp_measurePreserving (measurePreserving_refl L)
    have hpt : ∀ x, (V₁ x - V₂ x) * w₁ x * v x =
        (E x * d x + E x * d x * Hh x) - θ * (E' x * d x + E' x * d x * Hr x) := fun x => by
      have hph := cgo_phase_mul ((hξ : τ • (c₁ + c₂) = ξ)) h10 h11 h20 h21 x
      have hph' := cgo_phase_mul_refl L τ hξ hae h10 h11 h20 h21 x
      rw [hη] at hph'
      rw [hHh, hHr, hφ₃, hφ₁, hφ₂, hw₁def, hθdef, hE'def]
      simp only [u₁, v, Function.comp_apply, cgoU, E, d]
      linear_combination (V₁ x - V₂ x) * (1 + ψ₁ (O₁.symm x)) * (1 + ψ₂ (O₂.symm x)) * hph -
        (V₁ x - V₂ x) * (1 + ψ₁ (O₁.symm (refl L x))) * (1 + ψ₂ (O₂.symm x)) * hph'
    -- the `L⁶` and local `L^{6/5}` bounds on the corrections
    have h6 : ∀ (O : R3 ≃ₗᵢ[ℝ] R3) (q : L32) (ψ : L6),
        ‖ψ‖ ≤ 64 * (gnsConst : ℝ) ^ 2 * ‖potBall (rotL O q) R₂‖ →
        (∀ᵐ x ∂volume, x ∉ B₂ → q x = 0) →
        eLpNorm (fun x => ψ (O.symm x)) 6 volume ≤
          ENNReal.ofReal (64 * (gnsConst : ℝ) ^ 2 * ‖potBall q R₂‖) := by
      intro O q ψ hψ hqB
      rw [eLpNorm_comp_rot_symm O (Lp.aestronglyMeasurable ψ),
        ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top ψ), ← Lp.norm_def,
        ← norm_potBall_rotL O hqB]
      exact ENNReal.ofReal_le_ofReal hψ
    have h65 : ∀ (O : R3 ≃ₗᵢ[ℝ] R3) (q : L32) (ψ : L6),
        eLpNorm (B₂.indicator ψ) (6 / 5) volume ≤
          2 * J τ * eLpNorm (potBall (rotL O q) R₂) (6 / 5) volume →
        (∀ᵐ x ∂volume, x ∉ B₂ → q x = 0) →
        eLpNorm (B₂.indicator fun x => ψ (O.symm x)) (6 / 5) volume ≤
          2 * J τ * eLpNorm (potBall q R₂) (6 / 5) volume := by
      intro O q ψ hψ hqB
      rw [indicator_comp_rot_symm, eLpNorm_comp_rot_symm O
        ((Lp.aestronglyMeasurable ψ).indicator measurableSet_closedBall),
        ← eLpNorm_potBall_rotL O hqB]
      exact hψ
    have hb₁ : eLpNorm φ₁ 6 volume ≤ K₁ := by rw [hφ₁]; exact h6 O₁ V₁ ψ₁ hK₁ hV₁B₂
    have hb₂ : eLpNorm φ₂ 6 volume ≤ K₂ := by rw [hφ₂]; exact h6 O₂ V₂ ψ₂ hK₂ hV₂B₂
    have hb₃ : eLpNorm φ₃ 6 volume ≤ K₁ := by
      rw [hφ₃]
      exact le_of_eq_of_le (eLpNorm_comp_measurePreserving hφ₁m (measurePreserving_refl L)) hb₁
    have hc₁' : eLpNorm (B₂.indicator φ₁) (6 / 5) volume ≤ 2 * J τ * P₁ := by
      rw [hφ₁]; exact h65 O₁ V₁ ψ₁ hJ₁ hV₁B₂
    have hc₂' : eLpNorm (B₂.indicator φ₂) (6 / 5) volume ≤ 2 * J τ * P₂ := by
      rw [hφ₂]; exact h65 O₂ V₂ ψ₂ hJ₂ hV₂B₂
    have hc₁ : eLpNorm (B₁.indicator φ₁) (6 / 5) volume ≤ 2 * J τ * P₁ :=
      (eLpNorm_indicator_mono_ball hφ₁m hR₁₂ _).trans hc₁'
    have hc₂ : eLpNorm (B₁.indicator φ₂) (6 / 5) volume ≤ 2 * J τ * P₂ :=
      (eLpNorm_indicator_mono_ball hφ₂m hR₁₂ _).trans hc₂'
    have hc₃ : eLpNorm (B₁.indicator φ₃) (6 / 5) volume ≤ 2 * J τ * P₁ := by
      rw [hφ₃]; exact (eLpNorm_indicator_comp_refl_le L hφ₁m _).trans hc₁'
    have gen : ∀ (E₀ : R3 → ℂ), (∀ x, ‖E₀ x‖ₑ = 1) → ∀ (f : R3 → ℂ),
        AEStronglyMeasurable f volume → eLpNorm f 6 volume ≤ K₁ →
        eLpNorm (B₁.indicator f) (6 / 5) volume ≤ 2 * J τ * P₁ →
        ∀ (Q₁ Q₂ : R3 → ℂ) (M : ℝ≥0), AEStronglyMeasurable Q₁ volume →
        (∀ x, d x = Q₁ x + Q₂ x) → (∀ x, ‖Q₂ x‖ₑ ≤ M) →
        (∀ᵐ x ∂volume, x ∉ B₁ → Q₂ x = 0) →
        ∫⁻ x, ‖E₀ x * d x * (f x + φ₂ x + f x * φ₂ x)‖ₑ ≤ eLpNorm Q₁ (3 / 2) volume * A +
          J τ * (M * (2 * P₁ * c + 2 * P₂ * c + 2 * P₁ * K₂)) := by
      intro E₀ hE₀ f hfm hfK hfj Q₁ Q₂ M hQ₁ hsplit hM hQ₂B
      refine (lintegral_remainder_le hE₀ hdm.aestronglyMeasurable hdB hQ₁ hsplit hM hQ₂B hfm hφ₂m
        hfK hb₂ hfj hc₂).trans (le_of_eq ?_)
      simp only [A, c]; ring
    have hfin : ∀ (E₀ : R3 → ℂ), (∀ x, ‖E₀ x‖ₑ = 1) → Continuous E₀ → ∀ (f : R3 → ℂ),
        AEStronglyMeasurable f volume → eLpNorm f 6 volume ≤ K₁ →
        eLpNorm (B₁.indicator f) (6 / 5) volume ≤ 2 * J τ * P₁ →
        Integrable (fun x => E₀ x * d x * (f x + φ₂ x + f x * φ₂ x)) volume := by
      intro E₀ hE₀ hE₀c f hfm hfK hfj
      refine ⟨(hE₀c.aestronglyMeasurable.mul hdi.aestronglyMeasurable).mul
        ((hfm.add hφ₂m).add (hfm.mul hφ₂m)), ?_⟩
      refine (gen E₀ hE₀ f hfm hfK hfj d 0 0 hdm.aestronglyMeasurable (fun x => by simp)
        (fun x => by simp) (Eventually.of_forall fun x _ => rfl)).trans_lt ?_
      simp only [ENNReal.coe_zero, zero_mul, mul_zero, add_zero]
      refine ENNReal.mul_lt_top hdm.eLpNorm_lt_top ?_
      simp only [A]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        hc.lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.lt_top⟩,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    have hEd : Integrable (fun x => E x * d x) volume :=
      hdi.mono (hEc.aestronglyMeasurable.mul hdi.aestronglyMeasurable)
        (Eventually.of_forall fun x => by rw [norm_mul, norm_exp_neg_I_mul, one_mul])
    have hE'n' : ∀ x, ‖E' x‖ = 1 := fun x => by rw [hE'def]; exact norm_exp_neg_I_mul _
    have hE'd : Integrable (fun x => E' x * d x) volume :=
      hdi.mono (hE'c.aestronglyMeasurable.mul hdi.aestronglyMeasurable)
        (Eventually.of_forall fun x => by rw [norm_mul, hE'n' x, one_mul])
    have hEdH : Integrable (fun x => E x * d x * Hh x) volume := by
      rw [hHh]; exact hfin E hEn hEc φ₁ hφ₁m hb₁ hc₁
    have hE'dH : Integrable (fun x => E' x * d x * Hr x) volume := by
      rw [hHr]; exact hfin E' hE'n hE'c φ₃ hφ₃m hb₃ hc₃
    have hFeq : F = -(∫ x, E x * d x * Hh x) + θ * (G τ + ∫ x, E' x * d x * Hr x) := by
      have h0 : ∫ x, ((E x * d x + E x * d x * Hh x) -
          θ * (E' x * d x + E' x * d x * Hr x)) = 0 := by
        rw [← hA]; exact integral_congr_ae (Eventually.of_forall fun x => (hpt x).symm)
      rw [integral_sub (f := fun x => E x * d x + E x * d x * Hh x)
        (g := fun x => θ * (E' x * d x + E' x * d x * Hr x)) (hEd.add hEdH)
        ((hE'd.add hE'dH).const_mul θ), integral_const_mul,
        integral_add hEd hEdH, integral_add hE'd hE'dH] at h0
      rw [← hGτ] at h0
      linear_combination h0
    intro Q₁ Q₂ M hQ₁ hsplit hM hQ₂B
    have b1 : ‖∫ x, E x * d x * Hh x‖ₑ ≤ eLpNorm Q₁ (3 / 2) volume * A +
        J τ * (M * (2 * P₁ * c + 2 * P₂ * c + 2 * P₁ * K₂)) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [hHh]; exact gen E hEn φ₁ hφ₁m hb₁ hc₁ Q₁ Q₂ M hQ₁ hsplit hM hQ₂B
    have b2 : ‖∫ x, E' x * d x * Hr x‖ₑ ≤ eLpNorm Q₁ (3 / 2) volume * A +
        J τ * (M * (2 * P₁ * c + 2 * P₂ * c + 2 * P₁ * K₂)) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [hHr]; exact gen E' hE'n φ₃ hφ₃m hb₃ hc₃ Q₁ Q₂ M hQ₁ hsplit hM hQ₂B
    rw [hFeq]
    calc ‖-(∫ x, E x * d x * Hh x) + θ * (G τ + ∫ x, E' x * d x * Hr x)‖ₑ
        ≤ ‖∫ x, E x * d x * Hh x‖ₑ + (‖G τ‖ₑ + ‖∫ x, E' x * d x * Hr x‖ₑ) := by
          refine (eNorm_add_le _ _).trans ?_
          rw [eNorm_neg, eNorm_mul, hθ, one_mul]
          gcongr; exact eNorm_add_le _ _
      _ ≤ (eLpNorm Q₁ (3 / 2) volume * A +
            J τ * (M * (2 * P₁ * c + 2 * P₂ * c + 2 * P₁ * K₂))) +
          (‖G τ‖ₑ + (eLpNorm Q₁ (3 / 2) volume * A +
            J τ * (M * (2 * P₁ * c + 2 * P₂ * c + 2 * P₁ * K₂)))) := by gcongr
      _ = _ := by ring
  -- conclude: `‖F‖ ≤ 2 ε A` for every `ε = 1/(n+1)`
  have hA_top : A ≠ ⊤ := by
    simp only [A]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hc, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have hn : ∀ n : ℕ, ‖F‖ₑ ≤ 2 * (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * A) := by
    intro n
    obtain ⟨Q₁, Q₂, M, hQ₁, -, hsplit, hM, hQ₂B, hQ₁ε⟩ :=
      exists_split hdm hdB (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    set D := M * (2 * P₁ * c + 2 * P₂ * c + 2 * P₁ * K₂)
    have hD : D ≠ ⊤ := by
      simp only [D]
      refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (Lp.eLpNorm_ne_top _)) hc,
          ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (Lp.eLpNorm_ne_top _)) hc⟩,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (Lp.eLpNorm_ne_top _))
          ENNReal.ofReal_ne_top⟩)
    set εA := ENNReal.ofReal (1 / ((n : ℝ) + 1)) * A
    have hJ := tendsto_lintegral_faddeevKernel3D_closedBall (2 * R₂)
    have hJD : Tendsto (fun τ => J τ * D) atTop (𝓝 (0 * D)) :=
      ENNReal.Tendsto.mul_const hJ (Or.inr hD)
    rw [zero_mul] at hJD
    have hlim : Tendsto (fun τ => (εA + J τ * D) + (εA + J τ * D) + ‖G τ‖ₑ) atTop
        (𝓝 ((εA + 0) + (εA + 0) + 0)) :=
      ((tendsto_const_nhds.add hJD).add (tendsto_const_nhds.add hJD)).add hG
    simp only [add_zero] at hlim
    rw [two_mul]
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop T] with τ hτ
    refine (key τ hτ Q₁ Q₂ M hQ₁ hsplit hM hQ₂B).trans ?_
    simp only [εA]
    gcongr
  have hlim : Tendsto (fun n : ℕ => 2 * (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * A)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [ENNReal.ofReal_zero] at this
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h1 (Or.inr hA_top))
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    simpa using h2
  have h0 : ‖F‖ₑ ≤ 0 := ge_of_tendsto' hlim hn
  exact eNorm_eq_zero.1 (le_antisymm h0 bot_le)

/-- Every frequency, by continuity of the Fourier transform. -/
theorem fourier_evenL_sub_eq_zero {R L : ℝ} (q₁ q₂ : L32)
    (hq₁ : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R ∩ H L → q₁ x = 0)
    (hq₂ : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R ∩ H L → q₂ x = 0)
    (h : HalfDataSubset L R q₁ q₂) (ξ : R3) :
    ∫ x, Complex.exp (-(Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) * (evenL L q₁ x - evenL L q₂ x) = 0 := by
  by_cases hξ : ⟪ξ, e3 1⟫_ℝ ≠ 0
  · exact fourier_evenL_sub_eq_zero_of_ne q₁ q₂ hq₁ hq₂ h hξ
  push Not at hξ
  set d : R3 → ℂ := fun x => evenL L q₁ x - evenL L q₂ x
  have hdm : AEStronglyMeasurable d volume :=
    (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
  have hq₁B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → (q₁ : R3 → ℂ) x = 0 := by
    filter_upwards [hq₁] with x hx hxB; exact hx fun h' => hxB h'.1
  have hq₂B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → (q₂ : R3 → ℂ) x = 0 := by
    filter_upwards [hq₂] with x hx hxB; exact hx fun h' => hxB h'.1
  have hdi : Integrable d volume :=
    integrable_sub_pot (evenL L q₁) (evenL L q₂) (evenL_vanish L hq₁B) (evenL_vanish L hq₂B)
  set ξn : ℕ → R3 := fun n => ξ + (1 / ((n : ℝ) + 1)) • e3 1
  have hξn : Tendsto ξn atTop (𝓝 ξ) := by
    have := tendsto_const_nhds (x := ξ).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (e3 1))
    simpa [ξn] using this
  have h1 : ∀ n, ⟪ξn n, e3 1⟫_ℝ ≠ 0 := fun n => by
    have i11 : ⟪e3 1, e3 1⟫_ℝ = 1 := by rw [inner_e3]; simp
    simp only [ξn, inner_add_left, hξ, real_inner_smul_left, i11, zero_add, mul_one]
    positivity
  have hlim : Tendsto (fun n => ∫ x, Complex.exp (-(Complex.I * (⟪x, ξn n⟫_ℝ : ℂ))) * d x)
      atTop (𝓝 (∫ x, Complex.exp (-(Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) * d x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖d x‖) (fun n => ?_) hdi.norm
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hdm
    · rw [norm_mul, norm_exp_neg_I_mul, one_mul]
    · refine Tendsto.mul_const _ ?_
      have hc : Continuous fun y : R3 => Complex.exp (-(Complex.I * (⟪x, y⟫_ℝ : ℂ))) := by
        fun_prop
      exact (hc.tendsto ξ).comp hξn
  have h0 : ∀ n, ∫ x, Complex.exp (-(Complex.I * (⟪x, ξn n⟫_ℝ : ℂ))) * d x = 0 := fun n =>
    fourier_evenL_sub_eq_zero_of_ne q₁ q₂ hq₁ hq₂ h (h1 n)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (h0 n).symm) hlim |>.symm

/-- **AH102b: partial-data Calderón uniqueness with one flat hidden face, for potentials in
`L^{3/2}(ℝ³)`, with no named hypotheses.** Let `q₁, q₂ ∈ L^{3/2}(ℝ³)` vanish a.e. off
`closedBall 0 R ∩ H L`. If every half-space solution of `(-Δ + q₁) u = 0` vanishing on the face
`{⟪x, e₀⟫ = -L/2}` agrees a.e. on `H L \ closedBall 0 R` with a half-space solution of
`(-Δ + q₂) u = 0` vanishing on the face, then `q₁ = q₂`. -/
theorem flatFace_calderon_uniqueness_L32 {R L : ℝ} (q₁ q₂ : L32)
    (hq₁ : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R ∩ H L → q₁ x = 0)
    (hq₂ : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R ∩ H L → q₂ x = 0)
    (h : HalfDataSubset L R q₁ q₂) : q₁ = q₂ := by
  have hq₁B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → (q₁ : R3 → ℂ) x = 0 := by
    filter_upwards [hq₁] with x hx hxB; exact hx fun h' => hxB h'.1
  have hq₂B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → (q₂ : R3 → ℂ) x = 0 := by
    filter_upwards [hq₂] with x hx hxB; exact hx fun h' => hxB h'.1
  have hq₁H : ∀ᵐ x ∂volume, x ∉ H L → (q₁ : R3 → ℂ) x = 0 := by
    filter_upwards [hq₁] with x hx hxH; exact hx fun h' => hxH h'.2
  have hq₂H : ∀ᵐ x ∂volume, x ∉ H L → (q₂ : R3 → ℂ) x = 0 := by
    filter_upwards [hq₂] with x hx hxH; exact hx fun h' => hxH h'.2
  have hz := ae_eq_zero_of_fourier_eq_zero
    (integrable_sub_pot (evenL L q₁) (evenL L q₂) (evenL_vanish L hq₁B) (evenL_vanish L hq₂B))
    (fourier_evenL_sub_eq_zero q₁ q₂ hq₁ hq₂ h)
  refine Lp.ext ?_
  filter_upwards [hz, evenL_ae L q₁, evenL_ae L q₂, evenExt_ae_eq_on_H L hq₁H,
    evenExt_ae_eq_on_H L hq₂H, hq₁H, hq₂H] with x hx e1 e2 f1 f2 g1 g2
  by_cases hxH : x ∈ H L
  · rw [← f1 hxH, ← f2 hxH, ← e1, ← e2]; exact sub_eq_zero.1 hx
  · rw [g1 hxH, g2 hxH]

/-- The **half-space Cauchy data** of `q` with the face hidden: the functions that agree a.e. on
`H L \ closedBall 0 R` with a half-space solution of `(-Δ + q) u = 0` vanishing on the face. -/
def halfCauchyData (L R : ℝ) (q : R3 → ℂ) : Set (R3 → ℂ) :=
  {f | ∃ u, IsHalfSol L q u ∧
    ∀ᵐ x ∂volume, x ∈ H L → x ∉ Metric.closedBall (0 : R3) R → f x = u x}

theorem halfDataSubset_of_subset {L R : ℝ} {q₁ q₂ : R3 → ℂ}
    (h : halfCauchyData L R q₁ ⊆ halfCauchyData L R q₂) : HalfDataSubset L R q₁ q₂ := by
  intro u₁ hu₁
  obtain ⟨u₂, hu₂, hext⟩ := h ⟨u₁, hu₁, Eventually.of_forall fun _ _ _ => rfl⟩
  refine ⟨u₂, hu₂, ?_⟩
  filter_upwards [hext] with x hx hxH hxB
  exact (hx hxH hxB).symm

/-- **Flat-face partial-data uniqueness from Cauchy data, standard form.** Equal half-space Cauchy
data on the accessible side (inclusion one way suffices) determine an `L^{3/2}` potential supported
in `closedBall 0 R ∩ H L`. -/
theorem flatFace_calderon_uniqueness_L32_of_eq {R L : ℝ} (q₁ q₂ : L32)
    (hq₁ : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R ∩ H L → q₁ x = 0)
    (hq₂ : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R ∩ H L → q₂ x = 0)
    (h : halfCauchyData L R q₁ = halfCauchyData L R q₂) : q₁ = q₂ :=
  flatFace_calderon_uniqueness_L32 q₁ q₂ hq₁ hq₂ (halfDataSubset_of_subset h.le)

end Main

end MathlibExt.Analysis.Scattering.FlatFaceLpCalderon3D

end
