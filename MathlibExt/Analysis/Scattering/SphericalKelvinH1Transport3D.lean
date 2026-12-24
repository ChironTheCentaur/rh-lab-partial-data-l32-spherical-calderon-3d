/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalIsakovUniqueness3D

/-!
# AH80 rung 7c, R5 piece T1: weak `H¹` transport through a Kelvin inversion (ℝ³)

Let `I = kelvin a R` be the inversion in the sphere `‖x - a‖ = R` (`R ≠ 0`), and let `Ω` be a
measurable set with `a ∉ Ω`. Write `Ω' = I⁻¹ Ω` (`= I Ω`, since `I` is an involution off `a`) and
`J(x) = (R / ‖x - a‖)⁶` for the Jacobian of `I`.

This file pulls weak `H¹` functions back through `I`: for `U = (u, g₀, g₁, g₂) ∈ H1Dom Ω`, the
tuple
```
  (compAmb U)(y) = (u(I y), (DI(y)ᵀ g(I y))₀, (DI(y)ᵀ g(I y))₁, (DI(y)ᵀ g(I y))₂)
```
lies in `H1Dom Ω'` (the chain rule in weak form, `compAmb_mem_H1Dom`).

* **`contDiff_comp_kelvin`**: `φ ∘ I` is `C²` on all of `ℝ³` for a compactly supported `C²` `φ`
  (it vanishes near `a`).
* **`quasiMeasurePreserving_kelvin`**: `I` is quasi-measure-preserving from `μDom (I⁻¹ S)` to
  `μDom S`, so `f ∘ I` is a.e.-well defined.
* **`inner_compAmb_eq`**: change of variables at the level of `L²` inner products,
  `⟪compAmb U, Φ⟫_{Ω'} = ⟪U, W⟫_Ω` for `W = J · pushJet (Φ ∘ I) (I ·)` (the adjoint transport).
* **`piola_ae`**: the Piola identity `div_x (J(x) DI(I x) e_j φ(I x)) = J(x) (∂_j φ)(I x)`, a.e.,
  proved distributionally (change of variables + integration by parts on `ℝ³`), without second
  derivatives of `I`.
* **`compAmb_mem_H1Dom`**: the main result.

The Piola identity is the reason the pulled-back test for the value slot is only needed as a
continuous function: the `C²` tests of `H1Dom Ω` are the fields `J · φ(I ·) · DI(I ·) e_j`, which
are `C²`, while `(∂_j φ) ∘ I` (only `C¹`) multiplies `u` alone.

Plan of the whole rung: `/mnt/project-files/board-1215-sidework/AH80-spherical-kelvin/r7c-r5/`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
  (kelvin kAmp kelvin_kelvin kelvin_ne norm_kelvin_sub contDiffAt_kelvin contDiffAt_kAmp
    kelvinD fderiv_kelvin_apply)
open MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D
  (kelvin_center kelvin_eq_inversion measurable_kelvin)
open MathlibExt.Analysis.Scattering.SphericalKelvinOddPairing3D
  (setIntegral_kelvin_preimage_smul measurableSet_kelvin_preimage)
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (gradVec)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D (ibpTestVec)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1 — Smoothness of pull-backs -/

section Smooth

variable {a : E3} {R : ℝ}

/-- A function `C²` off `a` that vanishes near `a` is `C²` on all of `ℝ³`. -/
theorem contDiff_of_eventually_zero {n : WithTop ℕ∞} {f : E3 → ℝ}
    (hoff : ∀ x, x ≠ a → ContDiffAt ℝ n f x) (hev : f =ᶠ[𝓝 a] fun _ => 0) : ContDiff ℝ n f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = a
  · subst hx; exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact hoff x hx

/-- A compactly supported `φ` with `φ a = 0`, composed with the inversion, vanishes near `a`:
`I` sends a small punctured ball around `a` outside any bounded set. -/
theorem comp_kelvin_eventually_zero (hR : R ≠ 0) {φ : E3 → ℝ} (hφc : HasCompactSupport φ)
    (hφa : φ a = 0) : (fun x => φ (kelvin a R x)) =ᶠ[𝓝 a] fun _ => 0 := by
  obtain ⟨M, hM⟩ := hφc.isCompact.isBounded.subset_closedBall a
  set M' : ℝ := max M 0 + 1
  have hM' : 0 < M' := by positivity
  have hR2 : 0 < R ^ 2 := by positivity
  filter_upwards [Metric.ball_mem_nhds a (show 0 < R ^ 2 / M' by positivity)] with y hy
  by_cases hya : y = a
  · subst hya; simpa [kelvin_center] using hφa
  · have hpos : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hya)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hfar : M' < ‖kelvin a R y - a‖ := by
      rw [norm_kelvin_sub hya, lt_div_iff₀ hpos]
      rwa [lt_div_iff₀ hM', mul_comm] at hy
    have hnot : kelvin a R y ∉ tsupport φ := fun hm => by
      have := hM hm
      rw [Metric.mem_closedBall, dist_eq_norm] at this
      have : M ≤ max M 0 := le_max_left _ _
      linarith
    exact image_eq_zero_of_notMem_tsupport hnot

/-- A compactly supported `C²` function with `φ a = 0`, composed with the inversion, is `C²` on
all of `ℝ³`. -/
theorem contDiff_comp_kelvin (hR : R ≠ 0) {n : WithTop ℕ∞} {φ : E3 → ℝ} (hφ : ContDiff ℝ n φ)
    (hφc : HasCompactSupport φ) (hφa : φ a = 0) :
    ContDiff ℝ n (fun x => φ (kelvin a R x)) :=
  contDiff_of_eventually_zero (fun x hx => hφ.contDiffAt.comp x (contDiffAt_kelvin R hx))
    (comp_kelvin_eventually_zero hR hφc hφa)

/-- A weight smooth off `a` times `φ ∘ I` is smooth on all of `ℝ³`. -/
theorem contDiff_mul_comp_kelvin (hR : R ≠ 0) {n : WithTop ℕ∞} {w φ : E3 → ℝ}
    (hw : ∀ x, x ≠ a → ContDiffAt ℝ n w x) (hφ : ContDiff ℝ n φ) (hφc : HasCompactSupport φ)
    (hφa : φ a = 0) : ContDiff ℝ n (fun x => w x * φ (kelvin a R x)) := by
  refine contDiff_of_eventually_zero (fun x hx => (hw x hx).mul
    (hφ.contDiffAt.comp x (contDiffAt_kelvin R hx))) ?_
  filter_upwards [comp_kelvin_eventually_zero hR hφc hφa] with y hy
  rw [hy, mul_zero]

/-- The inversion of a compact set avoiding `a` is a compact set avoiding `a`. -/
theorem isCompact_kelvin_image {K : Set E3} (hK : IsCompact K) (haK : a ∉ K) :
    IsCompact (kelvin a R '' K) :=
  hK.image_of_continuousOn fun x hx =>
    (contDiffAt_kelvin (n := 0) R (by rintro rfl; exact haK hx)).continuousAt.continuousWithinAt

/-- Away from the inversion image of `tsupport φ`, `φ ∘ I` vanishes (given `φ a = 0`). -/
theorem comp_kelvin_eq_zero_of_notMem (hR : R ≠ 0) {φ : E3 → ℝ} (hφa : φ a = 0) {x : E3}
    (hx : x ∉ kelvin a R '' tsupport φ) : φ (kelvin a R x) = 0 := by
  by_cases hxa : x = a
  · subst hxa; rw [kelvin_center]; exact hφa
  · refine image_eq_zero_of_notMem_tsupport fun hm => hx ⟨kelvin a R x, hm, ?_⟩
    exact kelvin_kelvin hR hxa

/-- A function that vanishes wherever `φ ∘ I` does, and outside the inversion image of the compact
`tsupport φ` (which avoids `a`), has compact support inside that image. -/
theorem tsupport_subset_kelvin_image (hR : R ≠ 0) {φ f : E3 → ℝ} (hφc : HasCompactSupport φ)
    (haφ : a ∉ tsupport φ) (hf : ∀ x, φ (kelvin a R x) = 0 → f x = 0) :
    HasCompactSupport f ∧ tsupport f ⊆ kelvin a R '' tsupport φ := by
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport haφ
  have hK := isCompact_kelvin_image (R := R) hφc haφ
  have hz : ∀ x ∉ kelvin a R '' tsupport φ, f x = 0 := fun x hx =>
    hf x (comp_kelvin_eq_zero_of_notMem hR hφa hx)
  refine ⟨HasCompactSupport.intro hK hz, closure_minimal ?_ hK.isClosed⟩
  intro x hx
  by_contra h
  exact hx (hz x h)

end Smooth

/-! ## Section 2 — The inversion is quasi-measure-preserving -/

section QMP

variable {a : E3} {R : ℝ}

/-- The inversion preimage of a null set is null. -/
theorem volume_kelvin_preimage_eq_zero (hR : R ≠ 0) {T : Set E3} (hT : volume T = 0) :
    volume (kelvin a R ⁻¹' T) = 0 := by
  have hsub : kelvin a R ⁻¹' T ⊆ insert a (kelvin a R '' (T \ {a})) := by
    intro y hy
    by_cases hya : y = a
    · exact Or.inl hya
    · refine Or.inr ⟨kelvin a R y, ⟨hy, kelvin_ne hR hya⟩, kelvin_kelvin hR hya⟩
  have hdiff : DifferentiableOn ℝ (kelvin a R) (T \ {a}) := fun x hx =>
    ((contDiffAt_kelvin (n := 1) R hx.2).differentiableAt one_ne_zero).differentiableWithinAt
  have himg : volume (kelvin a R '' (T \ {a})) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff
      (measure_mono_null Set.sdiff_subset hT)
  refine measure_mono_null hsub ?_
  rw [Set.insert_eq]
  exact measure_union_null (measure_singleton a) himg

/-- `I : (I⁻¹ S, dx) → (S, dx)` is quasi-measure-preserving. -/
theorem quasiMeasurePreserving_kelvin (hR : R ≠ 0) {S : Set E3} (_hS : MeasurableSet S) :
    QuasiMeasurePreserving (kelvin a R) (μDom (kelvin a R ⁻¹' S)) (μDom S) := by
  refine ⟨(measurable_kelvin a R).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (measurable_kelvin a R) hs,
    Measure.restrict_apply (measurable_kelvin a R hs), ← Set.preimage_inter]
  rw [Measure.restrict_apply hs] at h0
  exact volume_kelvin_preimage_eq_zero hR h0

/-- `I⁻¹ (I⁻¹ Ω) = Ω` when `a ∉ Ω`. -/
theorem kelvin_preimage_preimage (hR : R ≠ 0) {Ω : Set E3} (haΩ : a ∉ Ω) :
    kelvin a R ⁻¹' (kelvin a R ⁻¹' Ω) = Ω := by
  ext x
  simp only [Set.mem_preimage]
  by_cases hxa : x = a
  · subst hxa; simp only [kelvin_center]
  · rw [kelvin_kelvin hR hxa]

/-- `a ∉ I⁻¹ Ω` when `a ∉ Ω`. -/
theorem notMem_kelvin_preimage {Ω : Set E3} (haΩ : a ∉ Ω) : a ∉ kelvin a R ⁻¹' Ω := by
  simpa [Set.mem_preimage, kelvin_center] using haΩ

end QMP

/-! ## Section 3 — Pull-back and push-forward of jets -/

section Jets

variable (a : E3) (R : ℝ)

/-- Chain rule on jets: `(v₀, g) ↦ (v₀, DI(y)ᵀ g)`, i.e. component `j + 1` is
`∑ᵢ gᵢ (DI(y) eⱼ)ᵢ`. -/
def pullJet (v : EuclideanSpace ℝ (Fin 4)) (y : E3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (v 0) (fun j : Fin 3 =>
    ∑ i : Fin 3, v i.succ * (kelvinD a R y (EuclideanSpace.single j 1)) i) k)

/-- The adjoint of `pullJet`: component `i + 1` is `∑ⱼ wⱼ₊₁ (DI(y) eⱼ)ᵢ`. -/
def pushJet (w : EuclideanSpace ℝ (Fin 4)) (y : E3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (w 0) (fun i : Fin 3 =>
    ∑ j : Fin 3, w j.succ * (kelvinD a R y (EuclideanSpace.single j 1)) i) k)

theorem inner_pullJet (v w : EuclideanSpace ℝ (Fin 4)) (y : E3) :
    ⟪pullJet a R v y, w⟫ = ⟪v, pushJet a R w y⟫ := by
  simp only [pullJet, pushJet, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_zero]
  ring

end Jets

/-! ## Section 4 — Bounds -/

section Bounds

variable {a : E3} {R : ℝ}

theorem norm_kelvinD_le (y h : E3) : ‖kelvinD a R y h‖ ≤ 3 * R ^ 2 * kAmp a y ^ 2 * ‖h‖ := by
  have hk : 0 ≤ kAmp a y := inv_nonneg.2 (norm_nonneg _)
  have hk2 : kAmp a y ^ 2 * ‖y - a‖ ^ 2 ≤ 1 := by
    by_cases hya : y = a
    · subst hya; simp
    · have hn : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hya)
      simp only [kAmp]; rw [inv_pow, inv_mul_cancel₀ (by positivity)]
  have hin : |⟪y - a, h⟫| ≤ ‖y - a‖ * ‖h‖ := abs_real_inner_le_norm _ _
  unfold kelvinD
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * R ^ 2 *
      kAmp a y ^ 4)]
  have h1 : 2 * R ^ 2 * kAmp a y ^ 4 * |⟪y - a, h⟫| * ‖y - a‖ ≤
      2 * R ^ 2 * kAmp a y ^ 2 * ‖h‖ := by
    have : kAmp a y ^ 4 * |⟪y - a, h⟫| * ‖y - a‖ ≤ kAmp a y ^ 2 * ‖h‖ := by
      calc kAmp a y ^ 4 * |⟪y - a, h⟫| * ‖y - a‖
          ≤ kAmp a y ^ 4 * (‖y - a‖ * ‖h‖) * ‖y - a‖ := by gcongr
        _ = kAmp a y ^ 2 * ‖h‖ * (kAmp a y ^ 2 * ‖y - a‖ ^ 2) := by ring
        _ ≤ kAmp a y ^ 2 * ‖h‖ * 1 := by gcongr
        _ = _ := by ring
    nlinarith [sq_nonneg R]
  nlinarith [sq_nonneg R, norm_nonneg h, sq_nonneg (kAmp a y)]

/-- `‖pullJet v y‖ ≤ (1 + 27 R⁴ ρ(y)⁴) ‖v‖`. -/
theorem norm_pullJet_le (v : EuclideanSpace ℝ (Fin 4)) (y : E3) :
    ‖pullJet a R v y‖ ≤ (1 + 27 * (R ^ 2 * kAmp a y ^ 2) ^ 2) * ‖v‖ := by
  set c : ℝ := 3 * R ^ 2 * kAmp a y ^ 2
  have hc : ∀ j : Fin 3, ∑ i : Fin 3, ((kelvinD a R y (EuclideanSpace.single j 1)) i) ^ 2 ≤
      c ^ 2 := fun j => by
    have h := norm_kelvinD_le (a := a) (R := R) y (EuclideanSpace.single j 1)
    have h1 : ‖(EuclideanSpace.single j (1 : ℝ) : E3)‖ = 1 := by simp
    rw [h1, mul_one] at h
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [EuclideanSpace.norm_sq_eq] at h2
    simpa only [Real.norm_eq_abs, sq_abs] using h2
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 + ∑ i : Fin 3, v i.succ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp
  have hp : ‖pullJet a R v y‖ ^ 2 = v 0 ^ 2 + ∑ j : Fin 3,
      (∑ i : Fin 3, v i.succ * (kelvinD a R y (EuclideanSpace.single j 1)) i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [pullJet]
  have hCS : ∀ j : Fin 3,
      (∑ i : Fin 3, v i.succ * (kelvinD a R y (EuclideanSpace.single j 1)) i) ^ 2 ≤
        (∑ i : Fin 3, v i.succ ^ 2) * c ^ 2 := fun j =>
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left (hc j) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsum : ‖pullJet a R v y‖ ^ 2 ≤ (1 + 3 * c ^ 2) * ‖v‖ ^ 2 := by
    rw [hp, hv]
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hCS j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at this
    have h0 : 0 ≤ ∑ i : Fin 3, v i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [sq_nonneg (v 0), sq_nonneg c]
  have hC : 1 + 3 * c ^ 2 = 1 + 27 * (R ^ 2 * kAmp a y ^ 2) ^ 2 := by simp only [c]; ring
  rw [hC] at hsum
  set C : ℝ := 1 + 27 * (R ^ 2 * kAmp a y ^ 2) ^ 2
  have hC1 : 1 ≤ C := by simp only [C]; nlinarith [sq_nonneg (R ^ 2 * kAmp a y ^ 2)]
  have : ‖pullJet a R v y‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg ‖v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

end Bounds

/-! ## Section 5 — The pull-back on `L²(Ω; ℝ⁴)` -/

section Comp

variable {a : E3} {R : ℝ} {Ω : Set E3}

theorem measurable_kelvinD (h : E3) : Measurable fun y => kelvinD a R y h := by
  unfold kelvinD kAmp; fun_prop

theorem measurable_pullJet :
    Measurable fun p : EuclideanSpace ℝ (Fin 4) × E3 => pullJet a R p.1 p.2 := by
  unfold pullJet
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun k => ?_)
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.cases_zero]
    exact (EuclideanSpace.proj (0 : Fin 4)).continuous.measurable.comp measurable_fst
  · simp only [Fin.cases_succ]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact ((EuclideanSpace.proj i.succ).continuous.measurable.comp measurable_fst).mul
      ((EuclideanSpace.proj i).continuous.measurable.comp
        ((measurable_kelvinD (EuclideanSpace.single j 1)).comp measurable_snd))

theorem pullJet_add (v w : EuclideanSpace ℝ (Fin 4)) (y : E3) :
    pullJet a R (v + w) y = pullJet a R v y + pullJet a R w y := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [pullJet]
  · simp only [pullJet, PiLp.add_apply, Fin.cases_succ, PiLp.toLp_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem pullJet_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 4)) (y : E3) :
    pullJet a R (c • v) y = c • pullJet a R v y := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [pullJet]
  · simp only [pullJet, PiLp.smul_apply, Fin.cases_succ, PiLp.toLp_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- `‖F‖² = ∫ ‖F‖²` in `L²`. -/
theorem norm_sq_L2_eq_integral {μ : Measure E3} (F : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ) :
    ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

/-- Points of `I⁻¹ Ω` are not `a`, and `ρ(y) = ‖I y - a‖ / R²` there. -/
theorem kAmp_eq_of_ne (hR : R ≠ 0) {y : E3} (hya : y ≠ a) :
    kAmp a y = ‖kelvin a R y - a‖ / R ^ 2 := by
  have hn : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hya)
  rw [norm_kelvin_sub hya, kAmp]
  field_simp

variable {d D : ℝ}

theorem ne_of_mem_of_dist (hd : 0 < d) (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - a‖) {x : E3} (hx : x ∈ Ω) :
    x ≠ a := by
  rintro rfl; have := hdΩ x hx; simp at this; linarith

theorem notMem_of_dist (hd : 0 < d) (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - a‖) : a ∉ Ω := fun h =>
  ne_of_mem_of_dist hd hdΩ h rfl

/-- On `I⁻¹ Ω`, `R² ρ² ≤ D² / R²`. -/
theorem sq_kAmp_le (hR : R ≠ 0) (hd : 0 < d) (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - a‖)
    (hDΩ : ∀ x ∈ Ω, ‖x - a‖ ≤ D) {y : E3} (hy : y ∈ kelvin a R ⁻¹' Ω) :
    R ^ 2 * kAmp a y ^ 2 ≤ D ^ 2 / R ^ 2 := by
  have hya : y ≠ a := fun h =>
    notMem_of_dist hd hdΩ (by rw [h] at hy; simpa [kelvin_center] using hy)
  rw [kAmp_eq_of_ne hR hya]
  have h0 := norm_nonneg (kelvin a R y - a)
  have h1 := hDΩ _ hy
  have hR2 : 0 < R ^ 2 := by positivity
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hR2]
  have : ‖kelvin a R y - a‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith

/-- The pulled-back jet field. -/
def compFun (a : E3) (R : ℝ) {Ω : Set E3} (U : H1DomAmbient Ω) (y : E3) :
    EuclideanSpace ℝ (Fin 4) :=
  pullJet a R (U (kelvin a R y)) y

theorem aestronglyMeasurable_comp_kelvin (hR : R ≠ 0) (hΩ : MeasurableSet Ω)
    (U : H1DomAmbient Ω) :
    AEStronglyMeasurable (fun y => U (kelvin a R y)) (μDom (kelvin a R ⁻¹' Ω)) :=
  (Lp.aestronglyMeasurable U).comp_quasiMeasurePreserving (quasiMeasurePreserving_kelvin hR hΩ)

theorem aestronglyMeasurable_compFun (hR : R ≠ 0) (hΩ : MeasurableSet Ω) (U : H1DomAmbient Ω) :
    AEStronglyMeasurable (compFun a R U) (μDom (kelvin a R ⁻¹' Ω)) :=
  (measurable_pullJet.comp_aemeasurable
    ((aestronglyMeasurable_comp_kelvin hR hΩ U).aemeasurable.prodMk
      aemeasurable_id)).aestronglyMeasurable

/-- `∫_{I⁻¹Ω} ‖U ∘ I‖² = ∫_Ω J ‖U‖²`, and the integrand is integrable. -/
theorem integrable_norm_sq_comp_kelvin (hR : R ≠ 0) (hΩ : MeasurableSet Ω) (hd : 0 < d)
    (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - a‖) (U : H1DomAmbient Ω) :
    IntegrableOn (fun y => ‖U (kelvin a R y)‖ ^ 2) (kelvin a R ⁻¹' Ω) ∧
      ∫ y in kelvin a R ⁻¹' Ω, ‖U (kelvin a R y)‖ ^ 2 =
        ∫ x in Ω, (R / ‖x - a‖) ^ 6 * ‖U x‖ ^ 2 := by
  have haΩ := notMem_of_dist hd hdΩ
  have hpt : ∀ x ∈ Ω, (R / ‖x - a‖) ^ 6 • ‖U (kelvin a R (kelvin a R x))‖ ^ 2 =
      (R / ‖x - a‖) ^ 6 * ‖U x‖ ^ 2 := fun x hx => by
    rw [kelvin_kelvin hR (ne_of_mem_of_dist hd hdΩ hx), smul_eq_mul]
  have hU2 : Integrable (fun x => ‖U x‖ ^ 2) (μDom Ω) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).1 (Lp.memLp U)
  have hJ : Integrable (fun x => (R / ‖x - a‖) ^ 6 * ‖U x‖ ^ 2) (μDom Ω) := by
    refine hU2.bdd_mul (c := (|R| / d) ^ 6)
      (by fun_prop : Measurable fun x : E3 => (R / ‖x - a‖) ^ 6).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx
    have hn : 0 < ‖x - a‖ := hd.trans_le (hdΩ x hx)
    rw [Real.norm_eq_abs, abs_pow, abs_div, abs_norm]
    gcongr
    exact hdΩ x hx
  constructor
  · rw [MathlibExt.Analysis.Scattering.SphericalKelvinOddPairing3D.integrableOn_kelvin_preimage_iff
      hΩ haΩ hR]
    refine hJ.congr ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact (hpt x hx).symm
  · rw [setIntegral_kelvin_preimage_smul hΩ haΩ hR]
    exact setIntegral_congr_fun hΩ hpt

theorem memLp_comp_kelvin (hR : R ≠ 0) (hΩ : MeasurableSet Ω) (hd : 0 < d)
    (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - a‖) (U : H1DomAmbient Ω) :
    MemLp (fun y => U (kelvin a R y)) 2 (μDom (kelvin a R ⁻¹' Ω)) :=
  (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_comp_kelvin hR hΩ U)).2
    (integrable_norm_sq_comp_kelvin hR hΩ hd hdΩ U).1

theorem memLp_compFun (hR : R ≠ 0) (hΩ : MeasurableSet Ω) (hd : 0 < d)
    (hdΩ : ∀ x ∈ Ω, d ≤ ‖x - a‖) (hDΩ : ∀ x ∈ Ω, ‖x - a‖ ≤ D) (U : H1DomAmbient Ω) :
    MemLp (compFun a R U) 2 (μDom (kelvin a R ⁻¹' Ω)) := by
  refine ((memLp_comp_kelvin hR hΩ hd hdΩ U).const_smul (1 + 27 * (D ^ 2 / R ^ 2) ^ 2)).of_le
    (aestronglyMeasurable_compFun hR hΩ U) ?_
  filter_upwards [ae_restrict_mem (measurableSet_kelvin_preimage hΩ a R)] with y hy
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (norm_pullJet_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h := sq_kAmp_le hR hd hdΩ hDΩ hy
  have h0 : 0 ≤ R ^ 2 * kAmp a y ^ 2 := by positivity
  gcongr

end Comp

/-! ## Section 6 — The Piola identity -/

section Piola

variable {a : E3} {R : ℝ}

theorem contDiffAt_jac {n : WithTop ℕ∞} {x : E3} (hx : x ≠ a) :
    ContDiffAt ℝ n (fun y : E3 => (R / ‖y - a‖) ^ 6) x := by
  have h0 : x - a ≠ 0 := sub_ne_zero.2 hx
  exact (contDiffAt_const.div ((contDiffAt_norm ℝ h0).comp x (contDiffAt_id.sub contDiffAt_const))
    (norm_ne_zero_iff.2 h0)).pow 6

theorem contDiffAt_kelvinD {n : WithTop ℕ∞} {y : E3} (hy : y ≠ a) (h : E3) :
    ContDiffAt ℝ n (fun z => kelvinD a R z h) y := by
  unfold kelvinD
  exact ((contDiffAt_const.mul ((contDiffAt_kAmp hy).pow 2)).smul contDiffAt_const).sub
    (((contDiffAt_const.mul ((contDiffAt_kAmp hy).pow 4)).mul
      ((contDiffAt_id.sub contDiffAt_const).inner ℝ contDiffAt_const)).smul
      (contDiffAt_id.sub contDiffAt_const))

/-- The weight of the pulled-back test: `J(x) (DI(I x) eⱼ)ᵢ`. -/
def piolaWeight (a : E3) (R : ℝ) (j i : Fin 3) (x : E3) : ℝ :=
  (R / ‖x - a‖) ^ 6 * (kelvinD a R (kelvin a R x) (EuclideanSpace.single j 1)) i

theorem contDiffAt_piolaWeight (hR : R ≠ 0) {n : WithTop ℕ∞} (j i : Fin 3) {x : E3}
    (hx : x ≠ a) : ContDiffAt ℝ n (piolaWeight a R j i) x := by
  unfold piolaWeight
  refine (contDiffAt_jac hx).mul ?_
  exact (EuclideanSpace.proj i).contDiff.contDiffAt.comp x
    ((contDiffAt_kelvinD (kelvin_ne hR hx) _).comp x (contDiffAt_kelvin R hx))

/-- The pulled-back test field, component `i`: `J(x) (DI(I x) eⱼ)ᵢ φ(I x)`. -/
def piolaField (a : E3) (R : ℝ) (φ : E3 → ℝ) (j i : Fin 3) (x : E3) : ℝ :=
  piolaWeight a R j i x * φ (kelvin a R x)

theorem contDiff_piolaField (hR : R ≠ 0) {n : WithTop ℕ∞} {φ : E3 → ℝ} (hφ : ContDiff ℝ n φ)
    (hφc : HasCompactSupport φ) (hφa : φ a = 0) (j i : Fin 3) :
    ContDiff ℝ n (piolaField a R φ j i) :=
  contDiff_mul_comp_kelvin hR (fun _ hx => contDiffAt_piolaWeight hR j i hx) hφ hφc hφa

theorem piolaField_support (hR : R ≠ 0) {φ : E3 → ℝ} (hφc : HasCompactSupport φ)
    (haφ : a ∉ tsupport φ) (j i : Fin 3) :
    HasCompactSupport (piolaField a R φ j i) ∧
      tsupport (piolaField a R φ j i) ⊆ kelvin a R '' tsupport φ :=
  tsupport_subset_kelvin_image hR hφc haφ fun x hx => by simp [piolaField, hx]

/-- `L v = ∑ᵢ vᵢ L eᵢ`. -/
theorem clm_apply_eq_sum (L : E3 →L[ℝ] ℝ) (v : E3) :
    L v = ∑ i : Fin 3, v i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
  simp [map_sum, map_smul, smul_eq_mul]

/-- Chain rule for `w ∘ I` in coordinates. -/
theorem gradVec_comp_kelvin {w : E3 → ℝ} (hw : ContDiff ℝ 1 w) {y : E3} (hy : y ≠ a)
    (j : Fin 3) :
    gradVec (fun x => w (kelvin a R x)) y j =
      ∑ i : Fin 3, gradVec w (kelvin a R y) i *
        (kelvinD a R y (EuclideanSpace.single j 1)) i := by
  have hK : DifferentiableAt ℝ (kelvin a R) y :=
    (contDiffAt_kelvin (n := 1) R hy).differentiableAt one_ne_zero
  have hW : DifferentiableAt ℝ w (kelvin a R y) := (hw.differentiable one_ne_zero) _
  change fderiv ℝ (w ∘ kelvin a R) y (EuclideanSpace.single j 1) = _
  rw [fderiv_comp y hW hK, ContinuousLinearMap.comp_apply, fderiv_kelvin_apply R hy,
    clm_apply_eq_sum]
  simp only [gradVec]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `J(y) J(I y) = 1`. -/
theorem jac_mul_jac_kelvin (hR : R ≠ 0) {y : E3} (hy : y ≠ a) :
    (R / ‖y - a‖) ^ 6 * (R / ‖kelvin a R y - a‖) ^ 6 = 1 := by
  have hn : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  rw [norm_kelvin_sub hy, ← mul_pow]
  have : R / ‖y - a‖ * (R / (R ^ 2 / ‖y - a‖)) = 1 := by field_simp
  rw [this, one_pow]

theorem ae_ne (a : E3) : ∀ᵐ x ∂(volume : Measure E3), x ≠ a :=
  measure_eq_zero_iff_ae_notMem.1 (measure_singleton a)

/-- **Piola identity**, distributional form: for a smooth compactly supported `w` vanishing near
`a`, `∫ w · (div B - A) = 0`, where `Bᵢ = piolaField φ j i` and `A = J · (∂ⱼφ) ∘ I`. -/
theorem integral_piola_eq (hR : R ≠ 0) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (haφ : a ∉ tsupport φ) (j : Fin 3) {w : E3 → ℝ}
    (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w) (hwa : w a = 0) :
    ∫ x, w x * ((R / ‖x - a‖) ^ 6 * gradVec φ (kelvin a R x) j) =
      ∫ x, w x * ∑ i : Fin 3, gradVec (piolaField a R φ j i) x i := by
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport haφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  set wI : E3 → ℝ := fun x => w (kelvin a R x) with hwI_def
  have hwI : ContDiff ℝ 2 wI := contDiff_comp_kelvin hR hw hwc hwa
  have hwI1 : ContDiff ℝ 1 wI := hwI.of_le (by norm_num)
  have hB : ∀ i, ContDiff ℝ 2 (piolaField a R φ j i) := fun i =>
    contDiff_piolaField hR hφ hφc hφa j i
  have hBc : ∀ i, HasCompactSupport (piolaField a R φ j i) := fun i =>
    (piolaField_support hR hφc haφ j i).1
  -- Step 1: change of variables in the left side
  have step1 : ∫ x, w x * ((R / ‖x - a‖) ^ 6 * gradVec φ (kelvin a R x) j) =
      ∫ y, wI y * gradVec φ y j := by
    rw [MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D.integral_kelvin_rad a hR]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne a] with y hy
    rw [kelvin_kelvin hR hy]
    have := jac_mul_jac_kelvin hR hy
    simp only [wI]
    linear_combination (w (kelvin a R y) * gradVec φ y j) * this
  -- Step 2: integration by parts on ℝ³
  have hdφ : Continuous fun y => gradVec φ y j :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1 hφ1 j
  have hdwI : Continuous fun y => gradVec wI y j :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1 hwI1 j
  have hcdφ : HasCompactSupport fun y => gradVec φ y j :=
    (hφc.fderiv ℝ).comp_left (g := fun T : E3 →L[ℝ] ℝ => T (EuclideanSpace.single j 1))
      (by simp)
  have step2 : ∫ y, wI y * gradVec φ y j = -∫ y, gradVec wI y j * φ y := by
    have i1 : Integrable (fun y => fderiv ℝ wI y (EuclideanSpace.single j 1) * φ y) :=
      (hdwI.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    have i2 : Integrable (fun y => wI y * fderiv ℝ φ y (EuclideanSpace.single j 1)) :=
      (hwI.continuous.mul hdφ).integrable_of_hasCompactSupport hcdφ.mul_left
    have i3 : Integrable (fun y => wI y * φ y) :=
      (hwI.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3
      (fun x _ => hwI1.differentiable one_ne_zero x) (fun x _ => hφ1.differentiable one_ne_zero x)
  -- Step 3+4: chain rule, change of variables back
  have step3 : ∫ y, gradVec wI y j * φ y =
      ∫ x, ∑ i : Fin 3, gradVec w x i * piolaField a R φ j i x := by
    have h3a : ∫ y, gradVec wI y j * φ y = ∫ y, (∑ i : Fin 3, gradVec w (kelvin a R y) i *
        (kelvinD a R y (EuclideanSpace.single j 1)) i) * φ y := by
      refine integral_congr_ae ?_
      filter_upwards [ae_ne a] with y hy
      rw [gradVec_comp_kelvin hw1 hy j]
    rw [h3a, MathlibExt.Analysis.Scattering.SphericalKelvinOddTest3D.integral_kelvin_rad a hR]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne a] with x hx
    rw [kelvin_kelvin hR hx, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [piolaField, piolaWeight]
    ring
  -- Step 5: integration by parts in each slot
  have hdw : ∀ i, Continuous fun x => gradVec w x i := fun i =>
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1 hw1 i
  have hdB : ∀ i, Continuous fun x => gradVec (piolaField a R φ j i) x i := fun i =>
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1
      ((hB i).of_le (by norm_num)) i
  have step5 : ∀ i : Fin 3, ∫ x, gradVec w x i * piolaField a R φ j i x =
      -∫ x, w x * gradVec (piolaField a R φ j i) x i := fun i => by
    have hcdB : HasCompactSupport fun x => gradVec (piolaField a R φ j i) x i :=
      ((hBc i).fderiv ℝ).comp_left (g := fun T : E3 →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
        (by simp)
    have i1 : Integrable (fun x => fderiv ℝ w x (EuclideanSpace.single i 1) *
        piolaField a R φ j i x) :=
      ((hdw i).mul (hB i).continuous).integrable_of_hasCompactSupport (hBc i).mul_left
    have i2 : Integrable (fun x => w x * fderiv ℝ (piolaField a R φ j i) x
        (EuclideanSpace.single i 1)) :=
      (hw.continuous.mul (hdB i)).integrable_of_hasCompactSupport hcdB.mul_left
    have i3 : Integrable (fun x => w x * piolaField a R φ j i x) :=
      (hw.continuous.mul (hB i).continuous).integrable_of_hasCompactSupport (hBc i).mul_left
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3
      (fun x _ => hw1.differentiable one_ne_zero x)
      (fun x _ => ((hB i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero x)
    change ∫ x, w x * gradVec (piolaField a R φ j i) x i =
      -∫ x, gradVec w x i * piolaField a R φ j i x at this
    linarith
  have hint1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => gradVec w x i * piolaField a R φ j i x) := fun i _ =>
    ((hdw i).mul (hB i).continuous).integrable_of_hasCompactSupport (hBc i).mul_left
  have hint2 : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun x => w x * gradVec (piolaField a R φ j i) x i) := fun i _ =>
    (hw.continuous.mul (hdB i)).integrable_of_hasCompactSupport
      ((((hBc i).fderiv ℝ).comp_left (g := fun T : E3 →L[ℝ] ℝ => T (EuclideanSpace.single i 1))
        (by simp)).mul_left)
  rw [step1, step2, step3, integral_finsetSum _ hint1]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ hint2, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [step5 i]; ring

/-- **Piola identity**, a.e. form:
`∑ᵢ ∂ᵢ (J(x) (DI(I x) eⱼ)ᵢ φ(I x)) = J(x) (∂ⱼ φ)(I x)` for a.e. `x`. -/
theorem piola_ae (hR : R ≠ 0) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (haφ : a ∉ tsupport φ) (j : Fin 3) :
    ∀ᵐ x ∂(volume : Measure E3), ∑ i : Fin 3, gradVec (piolaField a R φ j i) x i =
      (R / ‖x - a‖) ^ 6 * gradVec φ (kelvin a R x) j := by
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport haφ
  set F : E3 → ℝ := fun x => ∑ i : Fin 3, gradVec (piolaField a R φ j i) x i -
    (R / ‖x - a‖) ^ 6 * gradVec φ (kelvin a R x) j
  have hFc : ContinuousOn F {a}ᶜ := by
    intro x hx
    have hx' : x ≠ a := hx
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuous_finsetSum _ fun i _ =>
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1
        ((contDiff_piolaField hR hφ hφc hφa j i).of_le (by norm_num)) i).continuousAt.sub ?_
    exact (contDiffAt_jac (n := 0) hx').continuousAt.mul
      ((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1
        (hφ.of_le (by norm_num)) j).continuousAt.comp
          (contDiffAt_kelvin (n := 0) R hx').continuousAt)
  have hzero := isOpen_compl_singleton.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hFc.locallyIntegrableOn (measurableSet_singleton a).compl) (fun g hg hgc hga => by
      have hga' : g a = 0 := image_eq_zero_of_notMem_tsupport fun h => hga h rfl
      have h := integral_piola_eq hR hφ hφc haφ j (hg.of_le (by simp)) hgc hga'
      have i1 : Integrable fun x => g x * ∑ i : Fin 3, gradVec (piolaField a R φ j i) x i :=
        Continuous.integrable_of_hasCompactSupport
          (hg.continuous.mul (continuous_finsetSum _ fun i _ =>
            MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1
              ((contDiff_piolaField hR hφ hφc hφa j i).of_le (by norm_num)) i))
          hgc.mul_right
      have i2 : Integrable fun x => g x * ((R / ‖x - a‖) ^ 6 * gradVec φ (kelvin a R x) j) := by
        have hc : Continuous fun x => g x * ((R / ‖x - a‖) ^ 6 * gradVec φ (kelvin a R x) j) := by
          rw [continuous_iff_continuousAt]
          intro x
          by_cases hx : x = a
          · subst hx
            have hev : (fun y => g y * ((R / ‖y - x‖) ^ 6 * gradVec φ (kelvin x R y) j)) =ᶠ[𝓝 x]
                fun _ => 0 := by
              have : ∀ᶠ y in 𝓝 x, g y = 0 := by
                have : x ∉ tsupport g := fun h => hga h rfl
                exact (notMem_tsupport_iff_eventuallyEq.1 this)
              filter_upwards [this] with y hy; rw [hy, zero_mul]
            exact (continuousAt_const.congr hev.symm)
          · exact hg.continuous.continuousAt.mul ((contDiffAt_jac (n := 0) hx).continuousAt.mul
              ((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_gradVec_coord_h1
                (hφ.of_le (by norm_num)) j).continuousAt.comp
                  (contDiffAt_kelvin (n := 0) R hx).continuousAt))
        exact hc.integrable_of_hasCompactSupport hgc.mul_right
      simp only [F, smul_eq_mul, mul_sub]
      rw [integral_sub i1 i2, h, sub_self])
  filter_upwards [hzero, ae_ne a] with x hx hxa
  exact sub_eq_zero.1 (hx hxa)

end Piola

/-! ## Section 7 — The pull-back on `H1Dom` -/

/-- Standing hypotheses on the inversion data: `R ≠ 0`, `Ω` measurable, and `‖x - a‖` bounded
above and away from `0` on `Ω` (so `a ∉ closure Ω` and `Ω` is bounded). -/
structure KelvinDom (a : E3) (R : ℝ) (Ω : Set E3) : Prop where
  hR : R ≠ 0
  hΩ : MeasurableSet Ω
  bdd : ∃ d D : ℝ, 0 < d ∧ (∀ x ∈ Ω, d ≤ ‖x - a‖) ∧ ∀ x ∈ Ω, ‖x - a‖ ≤ D

namespace KelvinDom

variable {a : E3} {R : ℝ} {Ω : Set E3}

theorem notMem (h : KelvinDom a R Ω) : a ∉ Ω := by
  obtain ⟨d, D, hd, hdΩ, -⟩ := h.bdd; exact notMem_of_dist hd hdΩ

theorem ne_of_mem (h : KelvinDom a R Ω) {x : E3} (hx : x ∈ Ω) : x ≠ a := by
  rintro rfl; exact h.notMem hx

theorem measurableSet_preimage (h : KelvinDom a R Ω) : MeasurableSet (kelvin a R ⁻¹' Ω) :=
  measurableSet_kelvin_preimage h.hΩ a R

/-- The hypotheses are symmetric: they hold for `I⁻¹ Ω`. -/
theorem preimage (h : KelvinDom a R Ω) : KelvinDom a R (kelvin a R ⁻¹' Ω) := by
  obtain ⟨d, D, hd, hdΩ, hDΩ⟩ := h.bdd
  have hR2 : 0 < R ^ 2 := by have := h.hR; positivity
  set D' : ℝ := max D d
  have hD' : 0 < D' := lt_max_of_lt_right hd
  refine ⟨h.hR, h.measurableSet_preimage, R ^ 2 / D', R ^ 2 / d, by positivity, ?_, ?_⟩
  all_goals
    intro y hy
    have hya : y ≠ a := fun e => h.notMem (by rw [e] at hy; simpa [kelvin_center] using hy)
    have hn : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hya)
    have hI := norm_kelvin_sub (R := R) hya
    have h1 := hdΩ _ hy
    have h2 : ‖kelvin a R y - a‖ ≤ D' := (hDΩ _ hy).trans (le_max_left _ _)
    rw [hI] at h1 h2
  · rw [div_le_iff₀ hD']
    rw [div_le_iff₀ hn] at h2
    linarith
  · rw [le_div_iff₀ hn] at h1
    rw [le_div_iff₀ hd]
    linarith

theorem memLp_compFun (h : KelvinDom a R Ω) (U : H1DomAmbient Ω) :
    MemLp (compFun a R U) 2 (μDom (kelvin a R ⁻¹' Ω)) := by
  obtain ⟨d, D, hd, hdΩ, hDΩ⟩ := h.bdd
  exact SphericalKelvinH1Transport3D.memLp_compFun h.hR h.hΩ hd hdΩ hDΩ U

end KelvinDom

section H1

variable {a : E3} {R : ℝ} {Ω : Set E3}

/-- The pull-back of an `L²(Ω; ℝ⁴)` jet field to `I⁻¹ Ω`. -/
def compAmb (h : KelvinDom a R Ω) (U : H1DomAmbient Ω) : H1DomAmbient (kelvin a R ⁻¹' Ω) :=
  (h.memLp_compFun U).toLp _

theorem compAmb_coeFn (h : KelvinDom a R Ω) (U : H1DomAmbient Ω) :
    compAmb h U =ᵐ[μDom (kelvin a R ⁻¹' Ω)] compFun a R U :=
  (h.memLp_compFun U).coeFn_toLp

/-- **Change of variables for `L²` inner products.** `⟪compAmb U, Φ⟫_{I⁻¹Ω} = ⟪U, W⟫_Ω` for
`W = J · pushJet (Φ ∘ I) (I ·)`. -/
theorem inner_compAmb (h : KelvinDom a R Ω) (U : H1DomAmbient Ω)
    (Φ : H1DomAmbient (kelvin a R ⁻¹' Ω)) (W : H1DomAmbient Ω)
    (hW : ∀ᵐ x ∂(μDom Ω),
      W x = (R / ‖x - a‖) ^ 6 • pushJet a R (Φ (kelvin a R x)) (kelvin a R x)) :
    ⟪compAmb h U, Φ⟫ = ⟪U, W⟫ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have e1 : ∫ y, ⟪compAmb h U y, Φ y⟫ ∂(μDom (kelvin a R ⁻¹' Ω)) =
      ∫ y in kelvin a R ⁻¹' Ω, ⟪pullJet a R (U (kelvin a R y)) y, Φ y⟫ := by
    refine integral_congr_ae ?_
    filter_upwards [compAmb_coeFn h U] with y hy
    rw [hy]; rfl
  rw [e1, setIntegral_kelvin_preimage_smul h.hΩ h.notMem h.hR]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem h.hΩ, hW] with x hx hWx
  rw [kelvin_kelvin h.hR (h.ne_of_mem hx), hWx, inner_smul_right, inner_pullJet, smul_eq_mul]

/-- The pulled-back test field as an element of `L²(Ω; ℝ⁴)`. -/
def piolaTestLp (h : KelvinDom a R Ω) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (haφ : a ∉ tsupport φ) (j i : Fin 3) : H1DomAmbient Ω :=
  ibpTestLpDom Ω (piolaField a R φ j i)
    ((contDiff_piolaField h.hR hφ hφc (image_eq_zero_of_notMem_tsupport haφ) j i).of_le
      (by norm_num))
    (piolaField_support h.hR hφc haφ j i).1 i

theorem piolaTestLp_coeFn (h : KelvinDom a R Ω) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (haφ : a ∉ tsupport φ) (j i : Fin 3) :
    piolaTestLp h hφ hφc haφ j i =ᵐ[μDom Ω] ibpTestVec (piolaField a R φ j i) i := by
  unfold piolaTestLp ibpTestLpDom; exact MemLp.coeFn_toLp _

/-- Pointwise: the push-forward of the `ibp` test vector is the sum of the three pulled-back
`ibp` test vectors, given the Piola identity at the point. -/
theorem pushJet_ibpTestVec (φ : E3 → ℝ) (j : Fin 3) (x : E3)
    (hP : ∑ i : Fin 3, gradVec (piolaField a R φ j i) x i =
      (R / ‖x - a‖) ^ 6 * gradVec φ (kelvin a R x) j) :
    (R / ‖x - a‖) ^ 6 • pushJet a R (ibpTestVec φ j (kelvin a R x)) (kelvin a R x) =
      ibpTestVec (piolaField a R φ j 0) 0 x + ibpTestVec (piolaField a R φ j 1) 1 x +
        ibpTestVec (piolaField a R φ j 2) 2 x := by
  rw [Fin.sum_univ_three] at hP
  ext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [pushJet, ibpTestVec, PiLp.smul_apply, PiLp.add_apply, Fin.cases_zero, ite_true,
      smul_eq_mul]
    linarith
  · simp only [pushJet, PiLp.smul_apply, PiLp.add_apply, Fin.cases_succ, smul_eq_mul,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [ibpTestVec, piolaField, piolaWeight] <;> ring

/-- **Weak chain rule.** The pull-back of an `H¹(Ω)` jet field is an `H¹(I⁻¹ Ω)` jet field. -/
theorem compAmb_mem_H1Dom (h : KelvinDom a R Ω) {U : H1DomAmbient Ω} (hU : U ∈ H1Dom Ω) :
    compAmb h U ∈ H1Dom (kelvin a R ⁻¹' Ω) := by
  intro φ hφ hT j
  obtain ⟨hφc, hφs⟩ := hT
  have haφ : a ∉ tsupport φ := fun ha => notMem_kelvin_preimage h.notMem (hφs ha)
  have hsub : ∀ i, tsupport (piolaField a R φ j i) ⊆ Ω := fun i => by
    refine (piolaField_support h.hR hφc haφ j i).2.trans ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hφs hy
  set W : H1DomAmbient Ω := piolaTestLp h hφ hφc haφ j 0 + piolaTestLp h hφ hφc haφ j 1 +
    piolaTestLp h hφ hφc haφ j 2
  have hΦ : ibpTestLpDom (kelvin a R ⁻¹' Ω) φ (hφ.of_le (by norm_num)) hφc j
      =ᵐ[μDom (kelvin a R ⁻¹' Ω)] ibpTestVec φ j := by
    unfold ibpTestLpDom; exact MemLp.coeFn_toLp _
  have hΦI := (quasiMeasurePreserving_kelvin (a := a) h.hR h.measurableSet_preimage).ae_eq_comp hΦ
  rw [kelvin_preimage_preimage h.hR h.notMem] at hΦI
  have hW : ∀ᵐ x ∂(μDom Ω), W x = (R / ‖x - a‖) ^ 6 • pushJet a R
      (ibpTestLpDom (kelvin a R ⁻¹' Ω) φ (hφ.of_le (by norm_num)) hφc j (kelvin a R x))
        (kelvin a R x) := by
    filter_upwards [Lp.coeFn_add (piolaTestLp h hφ hφc haφ j 0 + piolaTestLp h hφ hφc haφ j 1)
        (piolaTestLp h hφ hφc haφ j 2),
      Lp.coeFn_add (piolaTestLp h hφ hφc haφ j 0) (piolaTestLp h hφ hφc haφ j 1),
      piolaTestLp_coeFn h hφ hφc haφ j 0, piolaTestLp_coeFn h hφ hφc haφ j 1,
      piolaTestLp_coeFn h hφ hφc haφ j 2, hΦI,
      ae_restrict_of_ae (piola_ae h.hR hφ hφc haφ j)] with x h1 h2 h3 h4 h5 h6 h7
    simp only [W]
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5]
    simp only [Function.comp_apply] at h6
    rw [h6, pushJet_ibpTestVec φ j x h7]
  rw [inner_compAmb h U _ W hW]
  simp only [W, inner_add_right]
  rw [show ⟪U, piolaTestLp h hφ hφc haφ j 0⟫ = 0 from
      hU _ (contDiff_piolaField h.hR hφ hφc (image_eq_zero_of_notMem_tsupport haφ) j 0)
        ⟨(piolaField_support h.hR hφc haφ j 0).1, hsub 0⟩ 0,
    show ⟪U, piolaTestLp h hφ hφc haφ j 1⟫ = 0 from
      hU _ (contDiff_piolaField h.hR hφ hφc (image_eq_zero_of_notMem_tsupport haφ) j 1)
        ⟨(piolaField_support h.hR hφc haφ j 1).1, hsub 1⟩ 1,
    show ⟪U, piolaTestLp h hφ hφc haφ j 2⟫ = 0 from
      hU _ (contDiff_piolaField h.hR hφ hφc (image_eq_zero_of_notMem_tsupport haφ) j 2)
        ⟨(piolaField_support h.hR hφc haφ j 2).1, hsub 2⟩ 2]
  ring

end H1

/-! ## Section 8 — The pull-back is a bounded linear map -/

section CLM

variable {a : E3} {R : ℝ} {Ω : Set E3}

theorem compAmb_add (h : KelvinDom a R Ω) (U V : H1DomAmbient Ω) :
    compAmb h (U + V) = compAmb h U + compAmb h V := by
  apply Lp.ext
  have hq := (quasiMeasurePreserving_kelvin (a := a) h.hR h.hΩ).ae_eq_comp (Lp.coeFn_add U V)
  filter_upwards [compAmb_coeFn h (U + V), compAmb_coeFn h U, compAmb_coeFn h V,
    Lp.coeFn_add (compAmb h U) (compAmb h V), hq] with y h1 h2 h3 h4 h5
  rw [h4, Pi.add_apply, h1, h2, h3]
  simp only [Function.comp_apply, Pi.add_apply] at h5
  simp only [compFun, h5, pullJet_add]

theorem compAmb_smul (h : KelvinDom a R Ω) (c : ℝ) (U : H1DomAmbient Ω) :
    compAmb h (c • U) = c • compAmb h U := by
  apply Lp.ext
  have hq := (quasiMeasurePreserving_kelvin (a := a) h.hR h.hΩ).ae_eq_comp (Lp.coeFn_smul c U)
  filter_upwards [compAmb_coeFn h (c • U), compAmb_coeFn h U,
    Lp.coeFn_smul c (compAmb h U), hq] with y h1 h2 h3 h4
  rw [h3, Pi.smul_apply, h1, h2]
  simp only [Function.comp_apply, Pi.smul_apply] at h4
  simp only [compFun, h4, pullJet_smul]

theorem jac_le {d : ℝ} (hd : 0 < d) {x : E3} (hx : d ≤ ‖x - a‖) :
    (R / ‖x - a‖) ^ 6 ≤ (|R| / d) ^ 6 := by
  have hn : 0 < ‖x - a‖ := hd.trans_le hx
  have h1 : |R / ‖x - a‖| ≤ |R| / d := by
    rw [abs_div, abs_norm]
    exact div_le_div_of_nonneg_left (abs_nonneg R) hd hx
  calc (R / ‖x - a‖) ^ 6 = |R / ‖x - a‖| ^ 6 := (Even.pow_abs ⟨3, by norm_num⟩ _).symm
    _ ≤ (|R| / d) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) h1 6

theorem norm_compAmb_le (h : KelvinDom a R Ω) :
    ∃ C, ∀ U : H1DomAmbient Ω, ‖compAmb h U‖ ≤ C * ‖U‖ := by
  obtain ⟨d, D, hd, hdΩ, hDΩ⟩ := h.bdd
  set Cp : ℝ := 1 + 27 * (D ^ 2 / R ^ 2) ^ 2
  have hCp : 0 ≤ Cp := by positivity
  refine ⟨Cp * (|R| / d) ^ 3, fun U => ?_⟩
  have hK := h.measurableSet_preimage
  obtain ⟨hint, heq⟩ := integrable_norm_sq_comp_kelvin h.hR h.hΩ hd hdΩ U
  have hpt : ∀ᵐ y ∂(μDom (kelvin a R ⁻¹' Ω)),
      ‖compAmb h U y‖ ^ 2 ≤ Cp ^ 2 * ‖U (kelvin a R y)‖ ^ 2 := by
    filter_upwards [compAmb_coeFn h U, ae_restrict_mem hK] with y hy hyK
    rw [hy, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_pullJet_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := sq_kAmp_le h.hR hd hdΩ hDΩ hyK
    have h0 : 0 ≤ R ^ 2 * kAmp a y ^ 2 := by positivity
    simp only [Cp]; gcongr
  have h1 : ‖compAmb h U‖ ^ 2 ≤ Cp ^ 2 * ∫ x in Ω, (R / ‖x - a‖) ^ 6 * ‖U x‖ ^ 2 := by
    rw [norm_sq_L2_eq_integral, ← heq, ← integral_const_mul]
    exact integral_mono_ae ((memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)) (hint.const_mul _) hpt
  have h2 : ∫ x in Ω, (R / ‖x - a‖) ^ 6 * ‖U x‖ ^ 2 ≤ (|R| / d) ^ 6 * ‖U‖ ^ 2 := by
    rw [norm_sq_L2_eq_integral, ← integral_const_mul]
    have hU2 : Integrable (fun x => ‖U x‖ ^ 2) (μDom Ω) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).1 (Lp.memLp U)
    refine integral_mono_ae ?_ (hU2.const_mul _) ?_
    · refine hU2.bdd_mul (c := (|R| / d) ^ 6)
        (by fun_prop : Measurable fun x : E3 => (R / ‖x - a‖) ^ 6).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem h.hΩ] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact jac_le hd (hdΩ x hx)
    · filter_upwards [ae_restrict_mem h.hΩ] with x hx
      exact mul_le_mul_of_nonneg_right (jac_le hd (hdΩ x hx)) (by positivity)
  have h3 : ‖compAmb h U‖ ^ 2 ≤ (Cp * (|R| / d) ^ 3 * ‖U‖) ^ 2 := by
    calc ‖compAmb h U‖ ^ 2 ≤ Cp ^ 2 * ((|R| / d) ^ 6 * ‖U‖ ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (Cp * (|R| / d) ^ 3 * ‖U‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3

/-- The pull-back as a continuous linear map on the ambient `L²` spaces. -/
def compCLM (h : KelvinDom a R Ω) : H1DomAmbient Ω →L[ℝ] H1DomAmbient (kelvin a R ⁻¹' Ω) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := compAmb h
      map_add' := compAmb_add h
      map_smul' := compAmb_smul h }
    (norm_compAmb_le h)

theorem compCLM_apply (h : KelvinDom a R Ω) (U : H1DomAmbient Ω) : compCLM h U = compAmb h U :=
  rfl

/-- The pull-back as a continuous linear map `H1Dom Ω → H1Dom (I⁻¹ Ω)`. -/
def compH1 (h : KelvinDom a R Ω) : H1Dom Ω →L[ℝ] H1Dom (kelvin a R ⁻¹' Ω) :=
  ((compCLM h).comp (H1Dom Ω).subtypeL).codRestrict (H1Dom (kelvin a R ⁻¹' Ω))
    fun U => compAmb_mem_H1Dom h U.2

theorem compH1_val (h : KelvinDom a R Ω) (U : H1Dom Ω) : (compH1 h U).1 = compAmb h U.1 :=
  rfl

end CLM

/-! ## Section 9 — Multiplication by the Kelvin weight `k(y) = R / ‖y - a‖` -/

section Mul

variable {a : E3} {R : ℝ}

/-- The Kelvin weight `k(y) = R ρ(y) = R / ‖y - a‖`. -/
def kel (a : E3) (R : ℝ) (y : E3) : ℝ := R * kAmp a y

theorem contDiffAt_kel {n : WithTop ℕ∞} {y : E3} (hy : y ≠ a) : ContDiffAt ℝ n (kel a R) y :=
  contDiffAt_const.mul (contDiffAt_kAmp hy)

theorem gradVec_kel {y : E3} (hy : y ≠ a) (j : Fin 3) :
    gradVec (kel a R) y j = -R * kAmp a y ^ 3 * (y - a) j := by
  have hA := (MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.hasFDerivAt_kAmp
    hy).const_mul R
  change fderiv ℝ (fun z => R * kAmp a z) y (EuclideanSpace.single j 1) = _
  rw [hA.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [EuclideanSpace.inner_single_right]
  simp only [one_mul, conj_trivial]
  ring

/-- Jets of `k · u`: `(k v₀, k vⱼ₊₁ + v₀ ∂ⱼk)`. -/
def mulJet (a : E3) (R : ℝ) (v : EuclideanSpace ℝ (Fin 4)) (y : E3) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (kel a R y * v 0)
    (fun j : Fin 3 => kel a R y * v j.succ + v 0 * gradVec (kel a R) y j) k)

theorem mulJet_add (v w : EuclideanSpace ℝ (Fin 4)) (y : E3) :
    mulJet a R (v + w) y = mulJet a R v y + mulJet a R w y := by
  ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp [mulJet] <;> ring

theorem mulJet_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 4)) (y : E3) :
    mulJet a R (c • v) y = c • mulJet a R v y := by
  ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp [mulJet] <;> ring

theorem measurable_mulJet :
    Measurable fun p : EuclideanSpace ℝ (Fin 4) × E3 => mulJet a R p.1 p.2 := by
  have hk : Measurable (kel a R) := by unfold kel kAmp; fun_prop
  have hg : ∀ j : Fin 3, Measurable fun y => gradVec (kel a R) y j := fun j =>
    measurable_fderiv_apply_const ℝ (kel a R) (EuclideanSpace.single j 1)
  unfold mulJet
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun k => ?_)
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Fin.cases_zero]
    exact (hk.comp measurable_snd).mul
      ((EuclideanSpace.proj (0 : Fin 4)).continuous.measurable.comp measurable_fst)
  · simp only [Fin.cases_succ]
    exact ((hk.comp measurable_snd).mul
      ((EuclideanSpace.proj j.succ).continuous.measurable.comp measurable_fst)).add
      (((EuclideanSpace.proj (0 : Fin 4)).continuous.measurable.comp measurable_fst).mul
        ((hg j).comp measurable_snd))

/-- `‖mulJet v y‖² ≤ 2 (R² ρ² + R² ρ⁴) ‖v‖²` off `a`. -/
theorem norm_mulJet_le {y : E3} (hy : y ≠ a) (v : EuclideanSpace ℝ (Fin 4)) :
    ‖mulJet a R v y‖ ^ 2 ≤ 2 * (R ^ 2 * kAmp a y ^ 2 + R ^ 2 * kAmp a y ^ 4) * ‖v‖ ^ 2 := by
  have hn : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hk2 : kAmp a y ^ 2 * ‖y - a‖ ^ 2 = 1 :=
    MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D.kAmp_sq_mul_norm_sq hy
  have hu : ∑ j : Fin 3, ((y - a) j) ^ 2 = ‖y - a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hv : ‖v‖ ^ 2 = v 0 ^ 2 + ∑ i : Fin 3, v i.succ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp
  have hp : ‖mulJet a R v y‖ ^ 2 = (kel a R y * v 0) ^ 2 + ∑ j : Fin 3,
      (kel a R y * v j.succ + v 0 * gradVec (kel a R) y j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [mulJet, mul_pow, sq_abs]
  have hterm : ∀ j : Fin 3, (kel a R y * v j.succ + v 0 * gradVec (kel a R) y j) ^ 2 ≤
      2 * (R ^ 2 * kAmp a y ^ 2) * v j.succ ^ 2 +
        2 * (R ^ 2 * kAmp a y ^ 6) * v 0 ^ 2 * ((y - a) j) ^ 2 := fun j => by
    rw [gradVec_kel hy, kel]
    nlinarith [sq_nonneg (R * kAmp a y * v j.succ - v 0 * (-R * kAmp a y ^ 3 * (y - a) j))]
  rw [hp, hv]
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu] at hs
  have h6 : R ^ 2 * kAmp a y ^ 6 * ‖y - a‖ ^ 2 = R ^ 2 * kAmp a y ^ 4 := by
    have : kAmp a y ^ 6 * ‖y - a‖ ^ 2 = kAmp a y ^ 4 * (kAmp a y ^ 2 * ‖y - a‖ ^ 2) := by ring
    rw [mul_assoc, this, hk2, mul_one]
  have hk0 : (kel a R y * v 0) ^ 2 = R ^ 2 * kAmp a y ^ 2 * v 0 ^ 2 := by rw [kel]; ring
  have h0 : 0 ≤ ∑ i : Fin 3, v i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0 ≤ R ^ 2 * kAmp a y ^ 2 := by positivity
  have hB : 0 ≤ R ^ 2 * kAmp a y ^ 4 := by positivity
  nlinarith [sq_nonneg (v 0)]

/-- `⟪mulJet v y, ibp φ⟫ = ⟪v, ibp (k φ)⟫` (product rule), off `a`. -/
theorem inner_mulJet_ibpTestVec {y : E3} (hy : y ≠ a) {φ : E3 → ℝ}
    (hφ : DifferentiableAt ℝ φ y) (v : EuclideanSpace ℝ (Fin 4)) (j : Fin 3) :
    ⟪mulJet a R v y, ibpTestVec φ j y⟫ =
      ⟪v, ibpTestVec (fun z => kel a R z * φ z) j y⟫ := by
  have hk : DifferentiableAt ℝ (kel a R) y :=
    (contDiffAt_kel (n := 1) hy).differentiableAt one_ne_zero
  have hprod : gradVec (fun z => kel a R z * φ z) y j =
      kel a R y * gradVec φ y j + φ y * gradVec (kel a R) y j := by
    change fderiv ℝ (fun z => kel a R z * φ z) y _ = _
    rw [(hk.hasFDerivAt.fun_mul hφ.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    simp only [gradVec]
  simp only [mulJet, ibpTestVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_zero, hprod]
  fin_cases j <;> simp <;> ring

end Mul

/-! ## Section 10 — Multiplication by `k` on `H1Dom`, and the transport `T` -/

section MulH1

variable {a : E3} {R : ℝ} {S : Set E3}

theorem norm_mulJet_le_of_mem (h : KelvinDom a R S) :
    ∃ Cm, 0 ≤ Cm ∧ ∀ y ∈ S, ∀ v, ‖mulJet a R v y‖ ≤ Cm * ‖v‖ := by
  obtain ⟨d, D, hd, hdS, -⟩ := h.bdd
  set Cm : ℝ := 1 + 2 * (R ^ 2 * (1 / d) ^ 2 + R ^ 2 * (1 / d) ^ 4)
  have hC1 : 1 ≤ Cm := by
    simp only [Cm]
    nlinarith [sq_nonneg R, sq_nonneg (1 / d), sq_nonneg ((1 / d) ^ 2),
      mul_nonneg (sq_nonneg R) (sq_nonneg ((1 / d) ^ 2))]
  refine ⟨Cm, by linarith, fun y hy v => ?_⟩
  have hya := h.ne_of_mem hy
  have hk : kAmp a y ≤ 1 / d := by
    simp only [kAmp]; rw [one_div]; exact inv_anti₀ hd (hdS y hy)
  have hk0 : 0 ≤ kAmp a y := inv_nonneg.2 (norm_nonneg _)
  have h1 := norm_mulJet_le (R := R) hya v
  have h2 : 2 * (R ^ 2 * kAmp a y ^ 2 + R ^ 2 * kAmp a y ^ 4) ≤ Cm := by
    have e2 : kAmp a y ^ 2 ≤ (1 / d) ^ 2 := pow_le_pow_left₀ hk0 hk 2
    have e4 : kAmp a y ^ 4 ≤ (1 / d) ^ 4 := pow_le_pow_left₀ hk0 hk 4
    simp only [Cm]; nlinarith [sq_nonneg R]
  have h3 : ‖mulJet a R v y‖ ^ 2 ≤ (Cm * ‖v‖) ^ 2 := by
    calc ‖mulJet a R v y‖ ^ 2 ≤ Cm * ‖v‖ ^ 2 :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
      _ ≤ Cm ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = (Cm * ‖v‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3

theorem memLp_mulFun (h : KelvinDom a R S) (V : H1DomAmbient S) :
    MemLp (fun y => mulJet a R (V y) y) 2 (μDom S) := by
  obtain ⟨C, hC, hb⟩ := norm_mulJet_le_of_mem h
  refine ((Lp.memLp V).const_smul C).of_le
    (measurable_mulJet.comp_aemeasurable ((Lp.aestronglyMeasurable V).aemeasurable.prodMk
      aemeasurable_id)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem h.hΩ] with y hy
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
  exact hb y hy _

/-- Multiplication by `k` on jet fields over `S`. -/
def mulAmb (h : KelvinDom a R S) (V : H1DomAmbient S) : H1DomAmbient S :=
  (memLp_mulFun h V).toLp _

theorem mulAmb_coeFn (h : KelvinDom a R S) (V : H1DomAmbient S) :
    mulAmb h V =ᵐ[μDom S] fun y => mulJet a R (V y) y :=
  (memLp_mulFun h V).coeFn_toLp

/-- `k φ` is a test on `S` when `φ` is. -/
theorem isDomTest_kel_mul (h : KelvinDom a R S) {φ : E3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hT : IsDomTest S φ) :
    ContDiff ℝ 2 (fun z => kel a R z * φ z) ∧ IsDomTest S (fun z => kel a R z * φ z) := by
  have haφ : a ∉ tsupport φ := fun ha => h.notMem (hT.2 ha)
  refine ⟨contDiff_of_eventually_zero (fun x hx => (contDiffAt_kel hx).mul hφ.contDiffAt) ?_,
    hT.1.mul_left, (tsupport_mul_subset_right (f := kel a R)).trans hT.2⟩
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 haφ] with y hy
  simp only [Pi.zero_apply] at hy
  rw [hy, mul_zero]

theorem ibpTestLpDom_coeFn_ae (S : Set E3) {φ : E3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (j : Fin 3) :
    ibpTestLpDom S φ hφ hc j =ᵐ[μDom S] ibpTestVec φ j := by
  unfold ibpTestLpDom; exact MemLp.coeFn_toLp _

theorem mulAmb_mem_H1Dom (h : KelvinDom a R S) {V : H1DomAmbient S} (hV : V ∈ H1Dom S) :
    mulAmb h V ∈ H1Dom S := by
  intro φ hφ hT j
  obtain ⟨hψ, hTψ⟩ := isDomTest_kel_mul h hφ hT
  rw [← hV _ hψ hTψ j, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulAmb_coeFn h V,
    ibpTestLpDom_coeFn_ae S (hφ.of_le (by norm_num)) hT.1 j,
    ibpTestLpDom_coeFn_ae S (hψ.of_le (by norm_num)) hTψ.1 j,
    ae_restrict_mem h.hΩ] with y h1 h2 h3 hy
  rw [h1, h2, h3]
  exact inner_mulJet_ibpTestVec (h.ne_of_mem hy) ((hφ.differentiable (by norm_num)) y) _ j

theorem mulAmb_add (h : KelvinDom a R S) (U V : H1DomAmbient S) :
    mulAmb h (U + V) = mulAmb h U + mulAmb h V := by
  apply Lp.ext
  filter_upwards [mulAmb_coeFn h (U + V), mulAmb_coeFn h U, mulAmb_coeFn h V,
    Lp.coeFn_add (mulAmb h U) (mulAmb h V), Lp.coeFn_add U V] with y h1 h2 h3 h4 h5
  rw [h4, Pi.add_apply, h1, h2, h3, h5, Pi.add_apply, mulJet_add]

theorem mulAmb_smul (h : KelvinDom a R S) (c : ℝ) (V : H1DomAmbient S) :
    mulAmb h (c • V) = c • mulAmb h V := by
  apply Lp.ext
  filter_upwards [mulAmb_coeFn h (c • V), mulAmb_coeFn h V,
    Lp.coeFn_smul c (mulAmb h V), Lp.coeFn_smul c V] with y h1 h2 h3 h4
  rw [h3, Pi.smul_apply, h1, h2, h4, Pi.smul_apply, mulJet_smul]

theorem norm_mulAmb_le (h : KelvinDom a R S) :
    ∃ C, ∀ V : H1DomAmbient S, ‖mulAmb h V‖ ≤ C * ‖V‖ := by
  obtain ⟨C, -, hb⟩ := norm_mulJet_le_of_mem h
  refine ⟨C, fun V => Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [mulAmb_coeFn h V, ae_restrict_mem h.hΩ] with y h1 hy
  rw [h1]; exact hb y hy _

/-- Multiplication by `k` as a continuous linear map on `L²(S; ℝ⁴)`. -/
def mulCLM (h : KelvinDom a R S) : H1DomAmbient S →L[ℝ] H1DomAmbient S :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := mulAmb h
      map_add' := mulAmb_add h
      map_smul' := mulAmb_smul h }
    (norm_mulAmb_le h)

/-- Multiplication by `k` as a continuous linear map on `H1Dom S`. -/
def mulH1 (h : KelvinDom a R S) : H1Dom S →L[ℝ] H1Dom S :=
  ((mulCLM h).comp (H1Dom S).subtypeL).codRestrict (H1Dom S) fun V => mulAmb_mem_H1Dom h V.2

theorem mulH1_val (h : KelvinDom a R S) (V : H1Dom S) : (mulH1 h V).1 = mulAmb h V.1 := rfl

end MulH1

section Transport

variable {a : E3} {R : ℝ} {Ω : Set E3}

/-- **The Kelvin transport** `T u = k · (u ∘ I)` on weak `H¹`, with gradient
`k DIᵀ (∇u ∘ I) + (u ∘ I) ∇k`. -/
def kelvinH1 (h : KelvinDom a R Ω) : H1Dom Ω →L[ℝ] H1Dom (kelvin a R ⁻¹' Ω) :=
  (mulH1 h.preimage).comp (compH1 h)

/-- Pointwise form of `T`: a.e. on `I⁻¹ Ω`,
`(T U)(y) = mulJet (pullJet (U (I y)) y) y`. -/
theorem kelvinH1_coeFn (h : KelvinDom a R Ω) (U : H1Dom Ω) :
    (kelvinH1 h U).1 =ᵐ[μDom (kelvin a R ⁻¹' Ω)]
      fun y => mulJet a R (pullJet a R (U.1 (kelvin a R y)) y) y := by
  change mulAmb h.preimage (compAmb h U.1) =ᵐ[_] _
  filter_upwards [mulAmb_coeFn h.preimage (compAmb h U.1), compAmb_coeFn h U.1] with y h1 h2
  rw [h1, h2]; rfl

end Transport

/-! ## Section 11 — `T ∘ T = id`, pointwise -/

section InvolutionPw

variable {a : E3} {R : ℝ}

/-- `k(I y) k(y) = 1` off the centre. -/
theorem kel_kelvin_mul_kel (hR : R ≠ 0) {y : E3} (hy : y ≠ a) :
    kel a R (kelvin a R y) * kel a R y = 1 := by
  have hn : 0 < ‖y - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  simp only [kel, kAmp, norm_kelvin_sub hy]
  field_simp

/-- `DI(I y) ∘ DI(y) = id` (chain rule for `I ∘ I = id` near `y`). -/
theorem kelvinD_kelvinD (hR : R ≠ 0) {y : E3} (hy : y ≠ a) (h : E3) :
    kelvinD a R (kelvin a R y) (kelvinD a R y h) = h := by
  have hK : ∀ z : E3, z ≠ a → DifferentiableAt ℝ (kelvin a R) z := fun z hz =>
    (contDiffAt_kelvin (n := 1) R hz).differentiableAt one_ne_zero
  have hy' := kelvin_ne hR hy
  have hev : (kelvin a R ∘ kelvin a R) =ᶠ[𝓝 y] id :=
    Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds hy) fun z hz =>
      kelvin_kelvin hR hz
  have h1 := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y (hK _ hy') (hK y hy), fderiv_id] at h1
  have h2 := congrArg (fun L : E3 →L[ℝ] E3 => L h) h1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
  rwa [fderiv_kelvin_apply R hy, fderiv_kelvin_apply R hy'] at h2

/-- Coordinates of `DI(I y) ∘ DI(y) = id`. -/
theorem sum_kelvinD_kelvinD (hR : R ≠ 0) {y : E3} (hy : y ≠ a) (j l : Fin 3) :
    ∑ i : Fin 3, (kelvinD a R (kelvin a R y) (EuclideanSpace.single i 1)) l *
      (kelvinD a R y (EuclideanSpace.single j 1)) i =
        (EuclideanSpace.single j (1 : ℝ) : E3) l := by
  have hy' := kelvin_ne hR hy
  have hL : ∀ h : E3, fderiv ℝ (kelvin a R) (kelvin a R y) h = kelvinD a R (kelvin a R y) h :=
    fun h => fderiv_kelvin_apply R hy' h
  have e := kelvinD_kelvinD hR hy (EuclideanSpace.single j 1)
  rw [← hL] at e
  have e2 : fderiv ℝ (kelvin a R) (kelvin a R y) (kelvinD a R y (EuclideanSpace.single j 1)) =
      ∑ i : Fin 3, (kelvinD a R y (EuclideanSpace.single j 1)) i •
        fderiv ℝ (kelvin a R) (kelvin a R y) (EuclideanSpace.single i 1) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr
      (kelvinD a R y (EuclideanSpace.single j 1))]
    simp [map_sum, map_smul]
  rw [e2] at e
  have e3 := congrArg (fun w : E3 => w l) e
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hL] at e3
  rw [← e3]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Differentiating `k(I z) k(z) = 1`: `k(y) DI(y)ᵀ ∇k(I y) + k(I y) ∇k(y) = 0`. -/
theorem kel_grad_cancel (hR : R ≠ 0) {y : E3} (hy : y ≠ a) (j : Fin 3) :
    kel a R y * ∑ i : Fin 3, gradVec (kel a R) (kelvin a R y) i *
        (kelvinD a R y (EuclideanSpace.single j 1)) i +
      kel a R (kelvin a R y) * gradVec (kel a R) y j = 0 := by
  have hy' := kelvin_ne hR hy
  have hk1 : DifferentiableAt ℝ (kel a R) y :=
    (contDiffAt_kel (n := 1) hy).differentiableAt one_ne_zero
  have hk2 : DifferentiableAt ℝ (kel a R) (kelvin a R y) :=
    (contDiffAt_kel (n := 1) hy').differentiableAt one_ne_zero
  have hK : DifferentiableAt ℝ (kelvin a R) y :=
    (contDiffAt_kelvin (n := 1) R hy).differentiableAt one_ne_zero
  have hc := hk2.hasFDerivAt.comp y hK.hasFDerivAt
  have hp := hc.fun_mul hk1.hasFDerivAt
  have hev : (fun z => (kel a R ∘ kelvin a R) z * kel a R z) =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
    Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds hy) fun z hz =>
      kel_kelvin_mul_kel hR hz
  have h0 := hp.fderiv
  rw [hev.fderiv_eq (𝕜 := ℝ), fderiv_const_apply] at h0
  have h3 := congrArg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) h0
  simp only [zero_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp_apply] at h3
  rw [fderiv_kelvin_apply R hy, clm_apply_eq_sum (fderiv ℝ (kel a R) (kelvin a R y))] at h3
  have hs : ∑ i : Fin 3, gradVec (kel a R) (kelvin a R y) i *
      (kelvinD a R y (EuclideanSpace.single j 1)) i =
      ∑ i : Fin 3, (kelvinD a R y (EuclideanSpace.single j 1)) i *
        fderiv ℝ (kel a R) (kelvin a R y) (EuclideanSpace.single i 1) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  simp only [gradVec]
  linarith

/-- **The jet map is an involution:** `G_y ∘ G_{I y} = id`, `G_y v = mulJet (pullJet v y) y`. -/
theorem mulJet_pullJet_involutive (hR : R ≠ 0) {y : E3} (hy : y ≠ a)
    (v : EuclideanSpace ℝ (Fin 4)) :
    mulJet a R (pullJet a R (mulJet a R (pullJet a R v (kelvin a R y)) (kelvin a R y)) y) y =
      v := by
  have hkk := kel_kelvin_mul_kel hR hy
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [mulJet, pullJet, PiLp.toLp_apply, Fin.cases_zero]
    linear_combination v 0 * hkk
  · have k0 := sum_kelvinD_kelvinD hR hy j 0
    have k1 := sum_kelvinD_kelvinD hR hy j 1
    have k2 := sum_kelvinD_kelvinD hR hy j 2
    have hc := kel_grad_cancel hR hy j
    have hδ : ∑ l : Fin 3, v l.succ * (EuclideanSpace.single j (1 : ℝ) : E3) l = v j.succ := by
      simp [PiLp.single_apply]
    simp only [mulJet, pullJet, PiLp.toLp_apply, Fin.cases_zero, Fin.cases_succ]
    simp only [Fin.sum_univ_three] at k0 k1 k2 hc hδ ⊢
    linear_combination kel a R y * kel a R (kelvin a R y) *
      (v (Fin.succ 0) * k0 + v (Fin.succ 1) * k1 + v (Fin.succ 2) * k2) +
      kel a R y * kel a R (kelvin a R y) * hδ + v j.succ * hkk + v 0 * hc

end InvolutionPw

/-! ## Section 12 — `T ∘ T = id` on `H1Dom` -/

section Involution

variable {a : E3} {R : ℝ} {Ω : Set E3}

/-- **`T` is an involution.** Transporting `U ∈ H1Dom Ω` to `I⁻¹ Ω` and back (by the same
formula, on `I⁻¹ (I⁻¹ Ω) = Ω`) returns `U`, a.e. on `Ω`, in all four jet components. -/
theorem kelvinH1_kelvinH1 (h : KelvinDom a R Ω) (U : H1Dom Ω) :
    ∀ᵐ y ∂(μDom Ω), (kelvinH1 h.preimage (kelvinH1 h U)).1 y = U.1 y := by
  have hset := kelvin_preimage_preimage h.hR h.notMem
  have hae : ae (μDom (kelvin a R ⁻¹' (kelvin a R ⁻¹' Ω))) = ae (μDom Ω) := by rw [hset]
  have h1 := kelvinH1_coeFn h.preimage (kelvinH1 h U)
  have h2 := (quasiMeasurePreserving_kelvin (a := a) h.hR h.measurableSet_preimage).ae
    (kelvinH1_coeFn h U)
  have h3 : ∀ᵐ y ∂(μDom (kelvin a R ⁻¹' (kelvin a R ⁻¹' Ω))), y ∈ Ω := by
    rw [hset]; exact ae_restrict_mem h.hΩ
  have : ∀ᵐ y ∂(μDom (kelvin a R ⁻¹' (kelvin a R ⁻¹' Ω))),
      (kelvinH1 h.preimage (kelvinH1 h U)).1 y = U.1 y := by
    filter_upwards [h1, h2, h3] with y e1 e2 e3
    have hy := h.ne_of_mem e3
    rw [e1, e2, kelvin_kelvin h.hR hy, mulJet_pullJet_involutive h.hR hy]
  rwa [hae] at this

/-- Transport of `H1Dom` along an equality of sets. -/
def castH1 {S S' : Set E3} (e : S = S') : H1Dom S →L[ℝ] H1Dom S' := by
  subst e; exact ContinuousLinearMap.id ℝ _

theorem castH1_coeFn {S S' : Set E3} (e : S = S') (U : H1Dom S) :
    ∀ᵐ y ∂(μDom S), (castH1 e U).1 y = U.1 y := by
  subst e; exact Filter.Eventually.of_forall fun _ => rfl

/-- The inverse of `T`: the same formula from `I⁻¹ Ω` back to `I⁻¹ (I⁻¹ Ω) = Ω`. -/
def kelvinH1Inv (h : KelvinDom a R Ω) : H1Dom (kelvin a R ⁻¹' Ω) →L[ℝ] H1Dom Ω :=
  (castH1 (kelvin_preimage_preimage h.hR h.notMem)).comp (kelvinH1 h.preimage)

theorem kelvinH1Inv_kelvinH1 (h : KelvinDom a R Ω) (U : H1Dom Ω) :
    kelvinH1Inv h (kelvinH1 h U) = U := by
  have hset := kelvin_preimage_preimage h.hR h.notMem
  have hae : ae (μDom (kelvin a R ⁻¹' (kelvin a R ⁻¹' Ω))) = ae (μDom Ω) := by rw [hset]
  have c := castH1_coeFn hset (kelvinH1 h.preimage (kelvinH1 h U))
  rw [hae] at c
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [c, kelvinH1_kelvinH1 h U] with y e1 e2
  exact e1.trans e2

theorem kelvinH1_kelvinH1Inv (h : KelvinDom a R Ω) (W : H1Dom (kelvin a R ⁻¹' Ω)) :
    kelvinH1 h (kelvinH1Inv h W) = W := by
  have hset := kelvin_preimage_preimage h.hR h.notMem
  have hae : ae (μDom (kelvin a R ⁻¹' (kelvin a R ⁻¹' Ω))) = ae (μDom Ω) := by rw [hset]
  have q := quasiMeasurePreserving_kelvin (a := a) h.hR h.hΩ
  have c := castH1_coeFn hset (kelvinH1 h.preimage W)
  rw [hae] at c
  have d := kelvinH1_coeFn h.preimage W
  rw [Filter.EventuallyEq, hae] at d
  have e := kelvinH1_coeFn h (kelvinH1Inv h W)
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [e, q.ae c, q.ae d, ae_restrict_mem h.measurableSet_preimage] with y e1 e2 e3 e4
  have hy := h.preimage.ne_of_mem e4
  change (kelvinH1Inv h W).1 (kelvin a R y) = _ at e2
  rw [e1]
  change mulJet a R (pullJet a R ((kelvinH1Inv h W).1 (kelvin a R y)) y) y = W.1 y
  rw [e2, e3, kelvin_kelvin h.hR hy, mulJet_pullJet_involutive h.hR hy]

/-- **The transport is a continuous linear isomorphism** `H1Dom Ω ≃L H1Dom (I⁻¹ Ω)`. -/
def kelvinH1Equiv (h : KelvinDom a R Ω) : H1Dom Ω ≃L[ℝ] H1Dom (kelvin a R ⁻¹' Ω) :=
  ContinuousLinearEquiv.equivOfInverse (kelvinH1 h) (kelvinH1Inv h)
    (kelvinH1Inv_kelvinH1 h) (kelvinH1_kelvinH1Inv h)

theorem kelvinH1Equiv_apply (h : KelvinDom a R Ω) (U : H1Dom Ω) :
    kelvinH1Equiv h U = kelvinH1 h U := rfl

end Involution

end MathlibExt.Analysis.Scattering.SphericalKelvinH1Transport3D
