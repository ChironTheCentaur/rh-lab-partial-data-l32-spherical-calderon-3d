/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalKelvinLCW3D
public import MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# AH80 step 5: Carleman estimate for the Kelvin-linear weight (ℝ³)

`ψ_e(x) = ⟨x - p, e⟩ / ‖x - p‖²` (`kelvinLinWeight p e`) is a limiting Carleman weight off the pole
`p` (step 4). Here we prove its `L²` Carleman estimate for compactly supported functions in an
annulus `r₁ ≤ ‖x - p‖ ≤ r₂`, by **transfer** of the flat Bukhgeim–Uhlmann estimate through the
Kelvin transform at `p`, radius `1` (no new divergence identity):

* `laplacian_comp_linearIsometryEquiv`: `Δ(f ∘ A) = (Δf) ∘ A` for a linear isometry `A`.
* `flat_carleman_compact`: the Bukhgeim–Uhlmann estimate
  (`bukhgeim_uhlmann_carleman_estimate_3D_complex`) for **every** unit `ω` (not only the positive
  octant) and every `C²` function vanishing outside a ball, faces gone (Householder reflection
  `ω ↦ e₀`).
* `flat_linear_carleman`: the same for the plain linear weight `⟨x - p, e⟩`, convexification
  dropped: `∫ |v|² ≤ (4 e^{ρ²} / τ²) ∫ |e^{τℓ} Δ(e^{-τℓ} v)|²`.
* `laplacian_kelvin_complex`: `Δ(‖x - p‖⁻¹ W ∘ K) = ‖x - p‖⁻⁵ (ΔW) ∘ K`, complex-valued `W`.
* `integral_kelvin`: change of variables `∫ g = ∫ ‖y - p‖⁻⁶ g(K y)` for the unit inversion `K`.
* `kelvinLin_carleman_estimate_free`, **`kelvinLin_carleman_estimate`**: for every unit `e`,
  `0 < r₁`, potential `q` with `‖q‖ ≤ M` on the annulus, `τ ≥ 3√3 (‖p‖ + 1/r₁)` and
  `4 C M² ≤ τ²` (`C = sphCarlemanConst p r₁ r₂ = 4 r₂⁸ e^{(‖p‖ + 1/r₁)²}`), and every `C²`
  function `v` vanishing off the annulus,
  `∫ |v|² ≤ (4 C / τ²) ∫ |e^{τψ_e} (-Δ + q)(e^{-τψ_e} v)|²`.
  The opposite sign is the same theorem with `-e` (`kelvinLinWeight_neg`).

Not here: CGO remainders (rung 6) and the uniqueness theorem (rung 7).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D

open MeasureTheory Filter Topology Real Laplacian
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
open MathlibExt.Analysis.Scattering.SphericalKelvinNonStationaryPhase3D
open MathlibExt.Analysis.Scattering.SphericalKelvinLCW3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
  (e3 buPhi bukhgeim_uhlmann_carleman_estimate_3D_complex VanishesOnBoxBdry3D)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN (boxPoint dirDeriv boxCube)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND (boxSetND)

/-! ## Section 1 — Laplacian and integral helpers -/

section Helpers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Laplacian commutes with a linear isometry on the right. -/
theorem laplacian_comp_linearIsometryEquiv (A : R3 ≃ₗᵢ[ℝ] R3) {f : R3 → F}
    (hf : ContDiff ℝ 2 f) (x : R3) :
    laplacian (fun y => f (A y)) x = laplacian f (A x) := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map A)]
  have h := (A.toContinuousLinearEquiv : R3 →L[ℝ] R3).iteratedFDeriv_comp_right hf x
    (i := 2) le_rfl
  change ∑ i, iteratedFDeriv ℝ 2 (f ∘ (A.toContinuousLinearEquiv : R3 →L[ℝ] R3)) x
    ![b i, b i] = _
  simp only [h, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    OrthonormalBasis.map_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext j
  fin_cases j <;> rfl

theorem continuous_laplacian {f : R3 → F} (hf : ContDiff ℝ 2 f) : Continuous (laplacian f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  exact continuous_finsetSum _ fun i _ =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R3) F _).continuous.comp
      (hf.continuous_iteratedFDeriv le_rfl)

theorem laplacian_eq_zero_of_eventuallyEq {f : R3 → F} {x : R3} (h : f =ᶠ[𝓝 x] fun _ => 0) :
    laplacian f x = 0 := by
  rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp

omit [NormedSpace ℝ F] in
/-- A function vanishing on `{ρ < ‖x - c‖}` vanishes near each point of that open set. -/
theorem eventuallyEq_zero_of_vanish {f : R3 → F} {c x : R3} {ρ : ℝ}
    (h : ∀ y, ρ < ‖y - c‖ → f y = 0) (hx : ρ < ‖x - c‖) : f =ᶠ[𝓝 x] fun _ => 0 := by
  have ho : IsOpen {y : R3 | ρ < ‖y - c‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  filter_upwards [ho.mem_nhds hx] with y hy using h y hy

theorem integrable_of_vanish {g : R3 → ℝ} (hg : Continuous g) {c : R3} {ρ : ℝ}
    (h : ∀ x, ρ < ‖x - c‖ → g x = 0) : Integrable g :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall c ρ)
    fun x hx => h x (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx))

end Helpers

/-! ## Section 2 — The flat estimate for every unit direction -/

lemma norm_e3 (j : Fin 3) : ‖e3 j‖ = 1 := e3.orthonormal.1 j

/-- Points of the faces of `Q_{3ρ}` lie outside the ball of radius `ρ`. -/
lemma lt_norm_of_abs_inner {ρ : ℝ} (hρ : 0 < ρ) {x : R3} {j : Fin 3}
    (h : 3 * ρ / 2 ≤ |⟪e3 j, x⟫|) : ρ < ‖x‖ := by
  have := abs_real_inner_le_norm (e3 j) x
  rw [norm_e3, one_mul] at this
  linarith

lemma inner_boxPoint (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) : ⟪e3 j, boxPoint e3 j t y⟫ = t := by
  unfold boxPoint
  rw [MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN.boxCoordEquiv_inner,
    Fin.insertNth_apply_same]

/-- **Flat compact-support Bukhgeim–Uhlmann estimate, every unit direction.** For `‖ω‖ = 1`,
`ρ > 0`, `τ ≥ 3√3 ρ` and every `C²` function `u` vanishing outside the ball of radius `ρ`, with
`φ = buPhi ω (1/τ)` (i.e. `ω · x + (ω · x)² / (2τ)`):
`(1/2) τ² ∫ e^{2τφ} |u|² ≤ 2 ∫ e^{2τφ} |Δu|²`. -/
theorem flat_carleman_compact {ω : R3} (hω : ‖ω‖ = 1) {ρ τ : ℝ} (hρ : 0 < ρ)
    (hτ : 3 * Real.sqrt 3 * ρ ≤ τ) {u : R3 → ℂ} (hu : ContDiff ℝ 2 u)
    (hout : ∀ x, ρ < ‖x‖ → u x = 0) :
    (1 / 2) * τ ^ 2 * ∫ x, Real.exp (2 * τ * buPhi ω (1 / τ) x) * ‖u x‖ ^ 2 ≤
      2 * ∫ x, Real.exp (2 * τ * buPhi ω (1 / τ) x) * ‖-laplacian u x‖ ^ 2 := by
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  set e0 : R3 := e3 0 with he0_def
  have he0 : ‖e0‖ = 1 := norm_e3 0
  set A : R3 ≃ₗᵢ[ℝ] R3 := (ℝ ∙ (ω - e0))ᗮ.reflection
  have hAω : A ω = e0 := Submodule.reflection_sub (by rw [hω, he0])
  have hAA : ∀ x, A (A x) = x := fun x => Submodule.reflection_reflection _ x
  have hinner : ∀ x, ⟪e0, x⟫ = ⟪ω, A x⟫ := fun x => by
    rw [← hAω]; conv_lhs => rw [← hAA x]
    exact A.inner_map_map ω (A x)
  have hphi : ∀ x, buPhi e0 (1 / τ) x = buPhi ω (1 / τ) (A x) := fun x => by
    simp only [buPhi, hinner]
  have hnA : ∀ x, ‖A x‖ = ‖x‖ := A.norm_map
  set ut : R3 → ℂ := fun x => u (A x) with hut
  have hut_cd : ContDiff ℝ 2 ut := hu.comp A.contDiff
  have hut_out : ∀ x, ρ < ‖x‖ → ut x = 0 := fun x hx => hout (A x) (by rw [hnA]; exact hx)
  have hut_out' : ∀ x, ρ < ‖x - 0‖ → ut x = 0 := fun x hx => hut_out x (by simpa using hx)
  set L : ℝ := 3 * ρ
  have hL : 0 < L := by positivity
  have hface : ∀ (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ), (t = L / 2 ∨ t = -L / 2) →
      ρ < ‖boxPoint e3 j t y‖ := fun j t y ht => by
    refine lt_norm_of_abs_inner hρ (j := j) ?_
    rw [inner_boxPoint]
    rcases ht with rfl | rfl
    · rw [abs_of_pos (by positivity)]
    · rw [abs_of_neg (by linarith), neg_div, neg_neg]
  have hbdry : VanishesOnBoxBdry3D L ut := fun j y _ =>
    ⟨hut_out _ (hface j _ y (Or.inl rfl)), hut_out _ (hface j _ y (Or.inr rfl))⟩
  have hdir : ∀ (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ), (t = L / 2 ∨ t = -L / 2) →
      dirDeriv e3 j ut (boxPoint e3 j t y) = 0 := fun j t y ht => by
    unfold dirDeriv
    rw [(eventuallyEq_zero_of_vanish hut_out' (by simpa using hface j t y ht)).fderiv_eq]
    simp
  have hnn : ∀ j : Fin 3, 0 ≤ e0 j := fun j => by
    fin_cases j <;> simp [he0_def, e3, EuclideanSpace.basisFun_apply]
  have hBU := bukhgeim_uhlmann_carleman_estimate_3D_complex (L := L) (c := 1) (M := 0)
    hL one_pos le_rfl hτ0 (by nlinarith [Real.sqrt_nonneg 3]) (by nlinarith [sq_nonneg τ]) he0 hnn
    (q := 0) continuous_const (fun _ _ => by simp) hut_cd hbdry
  dsimp only at hBU
  simp only [hdir _ _ _ (Or.inl rfl), hdir _ _ _ (Or.inr rfl), norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, integral_zero,
    Finset.sum_const_zero, add_zero, Pi.zero_apply, zero_mul] at hBU
  -- the box integrals are full integrals
  have hout_box : ∀ x, x ∉ boxSetND e3 L → ρ < ‖x‖ := fun x hx => by
    simp only [boxSetND, Set.mem_ofPred_eq, not_forall, Set.mem_Ioc, not_and_or, not_lt,
      not_le] at hx
    obtain ⟨j, hj⟩ := hx
    refine lt_norm_of_abs_inner hρ (j := j) ?_
    rcases hj with hj | hj
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hlap0 : ∀ x, ρ < ‖x‖ → laplacian ut x = 0 := fun x hx =>
    laplacian_eq_zero_of_eventuallyEq (eventuallyEq_zero_of_vanish hut_out' (by simpa using hx))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [hut_out x (hout_box x hx), norm_zero]; simp),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [hlap0 x (hout_box x hx)]; simp)] at hBU
  -- change variables `x ↦ A x`
  have hmp := A.measurePreserving
  have hme := A.toHomeomorph.measurableEmbedding
  have h1 : ∫ x, Real.exp (2 * τ * buPhi e0 (1 / τ) x) * ‖ut x‖ ^ 2 =
      ∫ x, Real.exp (2 * τ * buPhi ω (1 / τ) x) * ‖u x‖ ^ 2 := by
    have h := hmp.integral_comp hme
      (fun y => Real.exp (2 * τ * buPhi ω (1 / τ) y) * ‖u y‖ ^ 2)
    simp only [← hphi] at h
    exact h
  have h2 : ∫ x, Real.exp (2 * τ * buPhi e0 (1 / τ) x) * ‖-laplacian ut x‖ ^ 2 =
      ∫ x, Real.exp (2 * τ * buPhi ω (1 / τ) x) * ‖-laplacian u x‖ ^ 2 := by
    have h := hmp.integral_comp hme
      (fun y => Real.exp (2 * τ * buPhi ω (1 / τ) y) * ‖-laplacian u y‖ ^ 2)
    simp only [← hphi, ← laplacian_comp_linearIsometryEquiv A hu] at h
    exact h
  rw [h1, h2] at hBU
  simpa using hBU

/-! ## Section 3 — Flat estimate for the linear weight, convexification dropped -/

lemma norm_ofReal_exp (a : ℝ) : ‖((Real.exp a : ℝ) : ℂ)‖ = Real.exp a := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos a).le]

lemma contDiff_expWeight (τ : ℝ) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 fun z => ((Real.exp (τ * g z) : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (ContDiff.comp Real.contDiff_exp (contDiff_const.mul hg))

lemma contDiff_inner_sub (p e : R3) : ContDiff ℝ 2 fun z : R3 => ⟪z - p, e⟫ :=
  (contDiff_id.sub contDiff_const).inner ℝ contDiff_const

/-- **Flat Carleman estimate for the linear weight `ℓ(x) = ⟨x - p, e⟩`.** For `‖e‖ = 1`, `ρ > 0`,
`τ ≥ 3√3 ρ` and every `C²` function `v` vanishing outside the ball of radius `ρ`:
`∫ |v|² ≤ (4 e^{ρ²} / τ²) ∫ |e^{τℓ} (-Δ)(e^{-τℓ} v)|²`. -/
theorem flat_linear_carleman {p e : R3} (he : ‖e‖ = 1) {ρ τ : ℝ} (hρ : 0 < ρ)
    (hτ : 3 * Real.sqrt 3 * ρ ≤ τ) {v : R3 → ℂ} (hv : ContDiff ℝ 2 v)
    (hout : ∀ x, ρ < ‖x‖ → v x = 0) :
    ∫ x, ‖v x‖ ^ 2 ≤ (4 * Real.exp (ρ ^ 2) / τ ^ 2) *
      ∫ x, ‖((Real.exp (τ * ⟪x - p, e⟫) : ℝ) : ℂ) *
        -laplacian (fun z => ((Real.exp (-τ * ⟪z - p, e⟫) : ℝ) : ℂ) * v z) x‖ ^ 2 := by
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  set u : R3 → ℂ := fun z => ((Real.exp (-τ * ⟪z - p, e⟫) : ℝ) : ℂ) * v z with hu_def
  have hu : ContDiff ℝ 2 u := (contDiff_expWeight (-τ) (contDiff_inner_sub p e)).mul hv
  have hu_out : ∀ x, ρ < ‖x‖ → u x = 0 := fun x hx => by simp [hu_def, hout x hx]
  have hu_out' : ∀ x, ρ < ‖x - 0‖ → u x = 0 := fun x hx => hu_out x (by simpa using hx)
  have hv_out' : ∀ x, ρ < ‖x - 0‖ → v x = 0 := fun x hx => hout x (by simpa using hx)
  have H := flat_carleman_compact he hρ hτ hu hu_out
  set E : ℝ := Real.exp (2 * τ * ⟪p, e⟫)
  have hE : 0 < E := Real.exp_pos _
  set g : R3 → ℝ := fun x => Real.exp (⟪e, x⟫ ^ 2)
  set P : R3 → ℂ := fun x => ((Real.exp (τ * ⟪x - p, e⟫) : ℝ) : ℂ) * -laplacian u x
  have hexp : ∀ x, 2 * τ * buPhi e (1 / τ) x = 2 * τ * ⟪p, e⟫ + ⟪e, x⟫ ^ 2 + 2 * τ * ⟪x - p, e⟫ :=
    fun x => by
      unfold buPhi
      rw [inner_sub_left, real_inner_comm x e]
      field_simp
      ring
  have hk : ∀ x, Real.exp (2 * τ * buPhi e (1 / τ) x) * Real.exp (-τ * ⟪x - p, e⟫) ^ 2 =
      E * g x := fun x => by
    rw [hexp, ← Real.exp_nat_mul, ← Real.exp_add]; simp only [E, g]
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hk' : ∀ x, Real.exp (2 * τ * buPhi e (1 / τ) x) =
      E * g x * Real.exp (τ * ⟪x - p, e⟫) ^ 2 := fun x => by
    rw [hexp, ← Real.exp_nat_mul]; simp only [E, g]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have hP1 : ∀ x, Real.exp (2 * τ * buPhi e (1 / τ) x) * ‖u x‖ ^ 2 = E * (g x * ‖v x‖ ^ 2) :=
    fun x => by
      rw [hu_def]; dsimp only
      rw [norm_mul, norm_ofReal_exp, mul_pow, ← mul_assoc, hk, mul_assoc]
  have hP2 : ∀ x, Real.exp (2 * τ * buPhi e (1 / τ) x) * ‖-laplacian u x‖ ^ 2 =
      E * (g x * ‖P x‖ ^ 2) := fun x => by
    simp only [P]; rw [norm_mul, norm_ofReal_exp, mul_pow, hk']; ring
  simp only [hP1, hP2, integral_const_mul] at H
  have hlap0 : ∀ x, ρ < ‖x‖ → laplacian u x = 0 := fun x hx =>
    laplacian_eq_zero_of_eventuallyEq (eventuallyEq_zero_of_vanish hu_out' (by simpa using hx))
  have hcP : Continuous P := (contDiff_expWeight τ (contDiff_inner_sub p e)).continuous.mul
    (continuous_laplacian hu).neg
  have hP0 : ∀ x, ρ < ‖x - 0‖ → P x = 0 := fun x hx => by
    simp [P, hlap0 x (by simpa using hx)]
  have hg1 : ∀ x, 1 ≤ g x := fun x => Real.one_le_exp (sq_nonneg _)
  have hgρ : ∀ x, ‖x‖ ≤ ρ → g x ≤ Real.exp (ρ ^ 2) := fun x hx => by
    refine Real.exp_le_exp.2 ?_
    have h1 := abs_real_inner_le_norm e x
    rw [he, one_mul] at h1
    have h2 : |⟪e, x⟫| ≤ ρ := h1.trans hx
    nlinarith [abs_nonneg ⟪e, x⟫, sq_abs ⟪e, x⟫]
  have hcg : Continuous g := Real.continuous_exp.comp
    ((continuous_const.inner continuous_id).pow 2)
  have hI1 : Integrable fun x => g x * ‖v x‖ ^ 2 :=
    integrable_of_vanish (c := 0) (ρ := ρ) (hcg.mul (hv.continuous.norm.pow 2)) fun x hx => by
      simp [hv_out' x hx]
  have hI2 : Integrable fun x => ‖P x‖ ^ 2 :=
    integrable_of_vanish (c := 0) (ρ := ρ) (hcP.norm.pow 2) fun x hx => by simp [hP0 x hx]
  have hI0 : Integrable fun x => ‖v x‖ ^ 2 :=
    integrable_of_vanish (c := 0) (ρ := ρ) (hv.continuous.norm.pow 2) fun x hx => by
      simp [hv_out' x hx]
  have hA : ∫ x, ‖v x‖ ^ 2 ≤ ∫ x, g x * ‖v x‖ ^ 2 :=
    integral_mono hI0 hI1 fun x => le_mul_of_one_le_left (sq_nonneg _) (hg1 x)
  have hB : ∫ x, g x * ‖P x‖ ^ 2 ≤ ∫ x, Real.exp (ρ ^ 2) * ‖P x‖ ^ 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      (hI2.const_mul _) (Eventually.of_forall fun x => ?_)
    by_cases hx : ‖x‖ ≤ ρ
    · exact mul_le_mul_of_nonneg_right (hgρ x hx) (sq_nonneg _)
    · change g x * ‖P x‖ ^ 2 ≤ Real.exp (ρ ^ 2) * ‖P x‖ ^ 2
      rw [hP0 x (by simpa using lt_of_not_ge hx)]; simp
  rw [integral_const_mul] at hB
  have hkey : τ ^ 2 * ∫ x, g x * ‖v x‖ ^ 2 ≤ 4 * ∫ x, g x * ‖P x‖ ^ 2 := by
    have : E * (τ ^ 2 * ∫ x, g x * ‖v x‖ ^ 2) ≤ E * (4 * ∫ x, g x * ‖P x‖ ^ 2) := by linarith
    exact le_of_mul_le_mul_left this hE
  have hτ2 : 0 < τ ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hτ2]
  nlinarith [Real.exp_pos (ρ ^ 2)]

/-! ## Section 4 — The Kelvin transform at `p`, radius `1` -/

lemma kelvin_one_eq_inversion (p : R3) : kelvin p 1 = EuclideanGeometry.inversion p 1 := by
  funext x
  simp [EuclideanGeometry.inversion, kelvin, dist_eq_norm, add_comm]

lemma norm_kelvin_one {p y : R3} (hy : y ≠ p) : ‖kelvin p 1 y - p‖ = ‖y - p‖⁻¹ := by
  rw [norm_kelvin_sub hy, one_pow, one_div]

lemma kAmp_kelvin_one {p y : R3} (hy : y ≠ p) : kAmp p (kelvin p 1 y) = ‖y - p‖ := by
  rw [kAmp, norm_kelvin_one hy, inv_inv]

lemma kelvinLinWeight_kelvin_one {p e y : R3} (hy : y ≠ p) :
    kelvinLinWeight p e (kelvin p 1 y) = ⟪y - p, e⟫ := by
  rw [kelvinLinWeight_eq_inner_inversion, ← kelvin_one_eq_inversion, kelvin_kelvin one_ne_zero hy]

/-- Complex-valued Kelvin covariance of the Laplacian (radius `1`):
`Δ(‖x - x₀‖⁻¹ W ∘ K)(x) = ‖x - x₀‖⁻⁵ (ΔW)(K x)`. -/
theorem laplacian_kelvin_complex {x₀ x : R3} (hx : x ≠ x₀) {W : R3 → ℂ}
    (hW : ContDiffAt ℝ 2 W (kelvin x₀ 1 x)) :
    laplacian (fun y => ((kAmp x₀ y : ℝ) : ℂ) * W (kelvin x₀ 1 y)) x =
      ((kAmp x₀ x ^ 5 : ℝ) : ℂ) * laplacian W (kelvin x₀ 1 x) := by
  set f : R3 → ℂ := fun y => ((kAmp x₀ y : ℝ) : ℂ) * W (kelvin x₀ 1 y) with hf_def
  have hf : ContDiffAt ℝ 2 f x :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_kAmp hx)).mul
      (hW.comp x (contDiffAt_kelvin 1 hx))
  have key : ∀ l : ℂ →L[ℝ] ℝ, (∀ (a : ℝ) (z : ℂ), l ((a : ℂ) * z) = a * l z) →
      l (laplacian f x) = kAmp x₀ x ^ 5 * l (laplacian W (kelvin x₀ 1 x)) := by
    intro l hl
    have h1 := hf.laplacian_CLM_comp_left (l := l)
    have h2 := hW.laplacian_CLM_comp_left (l := l)
    simp only [Function.comp_def] at h1 h2
    have hcomp : (fun y => l (f y)) =
        fun y => kAmp x₀ y * (fun z => l (W z)) (kelvin x₀ 1 y) :=
      funext fun y => hl _ _
    rw [← h1, hcomp, laplacian_kelvin (u := fun z => l (W z)) 1 hx
      (l.contDiff.contDiffAt.comp _ hW), h2, one_pow,
      one_mul]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]; exact key Complex.reCLM fun a z => by simp
  · rw [Complex.im_ofReal_mul]; exact key Complex.imCLM fun a z => by simp

lemma abs_det_inversion_fderiv {p y : R3} (hy : y ≠ p) :
    |((1 / dist y p) ^ 2 • ((ℝ ∙ (y - p))ᗮ.reflection : R3 →L[ℝ] R3)).det| =
      (‖y - p‖ ^ 6)⁻¹ := by
  have h1 : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin]
  erw [Submodule.det_reflection]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, dist_eq_norm]
  rw [abs_of_nonneg (by positivity)]
  field_simp

/-- **Change of variables through the unit inversion at `p`:**
`∫ g = ∫ ‖y - p‖⁻⁶ g(K y)`, `K = kelvin p 1`. -/
theorem integral_kelvin (p : R3) (g : R3 → ℝ) :
    ∫ x, g x = ∫ y, (‖y - p‖ ^ 6)⁻¹ * g (kelvin p 1 y) := by
  set inv := EuclideanGeometry.inversion p (1 : ℝ)
  set D : R3 → R3 →L[ℝ] R3 := fun x =>
    (1 / dist x p) ^ 2 • ((ℝ ∙ (x - p))ᗮ.reflection : R3 →L[ℝ] R3)
  have hD : ∀ x ∈ ({p}ᶜ : Set R3), HasFDerivWithinAt inv (D x) {p}ᶜ x := fun x hx =>
    (EuclideanGeometry.hasFDerivAt_inversion (R := (1 : ℝ)) hx).hasFDerivWithinAt
  have hinj : Set.InjOn inv {p}ᶜ :=
    (EuclideanGeometry.inversion_involutive p one_ne_zero).injective.injOn
  have hcompl : ∀ f : R3 → ℝ, ∫ x in ({p}ᶜ : Set R3), f x = ∫ x, f x := fun f => by
    have h : ({p}ᶜ : Set R3) =ᵐ[volume] (Set.univ : Set R3) :=
      ae_eq_univ.2 (by rw [compl_compl]; exact measure_singleton p)
    rw [setIntegral_congr_set h, setIntegral_univ]
  rw [← hcompl, ← inversion_image_compl p,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_singleton p).compl
      hD hinj, ← hcompl]
  refine setIntegral_congr_fun (measurableSet_singleton p).compl fun y hy => ?_
  simp only [D, smul_eq_mul, kelvin_one_eq_inversion, inv]
  rw [abs_det_inversion_fderiv hy]

/-! ## Section 5 — The spherical Carleman estimate -/

/-- The constant of the spherical Carleman estimate: `4 r₂⁸ e^{(‖p‖ + 1/r₁)²}`. -/
def sphCarlemanConst (p : R3) (r₁ r₂ : ℝ) : ℝ := 4 * r₂ ^ 8 * Real.exp ((‖p‖ + 1 / r₁) ^ 2)

lemma sphCarlemanConst_nonneg (p : R3) (r₁ r₂ : ℝ) : 0 ≤ sphCarlemanConst p r₁ r₂ := by
  unfold sphCarlemanConst; positivity

lemma eventuallyEq_zero_of_vanish_lt {F : Type*} [Zero F] {f : R3 → F} {c x : R3} {ρ : ℝ}
    (h : ∀ y, ‖y - c‖ < ρ → f y = 0) (hx : ‖x - c‖ < ρ) : f =ᶠ[𝓝 x] fun _ => 0 := by
  have ho : IsOpen {y : R3 | ‖y - c‖ < ρ} :=
    isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  filter_upwards [ho.mem_nhds hx] with y hy using h y hy

lemma ae_ne (p : R3) : ∀ᵐ y ∂(volume : Measure R3), y ≠ p := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton p)] with y hy
  simpa using hy

/-- **Spherical Carleman estimate, no potential.** For `‖e‖ = 1`, `0 < r₁`, `0 < r₂`,
`τ ≥ 3√3 (‖p‖ + 1/r₁)` and every `C²` function `v` vanishing off the annulus
`r₁ ≤ ‖x - p‖ ≤ r₂`: `∫ |v|² ≤ (C / τ²) ∫ |e^{τψ_e} Δ(e^{-τψ_e} v)|²`,
`C = sphCarlemanConst p r₁ r₂`. -/
theorem kelvinLin_carleman_estimate_free {p e : R3} (he : ‖e‖ = 1) {r₁ r₂ τ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hτ : 3 * Real.sqrt 3 * (‖p‖ + 1 / r₁) ≤ τ)
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v)
    (hv_in : ∀ x, ‖x - p‖ < r₁ → v x = 0) (hv_out : ∀ x, r₂ < ‖x - p‖ → v x = 0) :
    ∫ x, ‖v x‖ ^ 2 ≤ (sphCarlemanConst p r₁ r₂ / τ ^ 2) *
      ∫ x, ‖((Real.exp (τ * kelvinLinWeight p e x) : ℝ) : ℂ) *
        -laplacian (fun z => ((Real.exp (-τ * kelvinLinWeight p e z) : ℝ) : ℂ) * v z) x‖ ^ 2 := by
  set ρ : ℝ := ‖p‖ + 1 / r₁ with hρ_def
  have hρ : 0 < ρ := by positivity
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  set V : R3 → ℂ := fun z => ((Real.exp (-τ * kelvinLinWeight p e z) : ℝ) : ℂ) * v z with hV
  set w : R3 → ℂ := fun y => ((kAmp p y : ℝ) : ℂ) * v (kelvin p 1 y) with hw
  set W : R3 → ℂ := fun z => ((Real.exp (-τ * ⟪z - p, e⟫) : ℝ) : ℂ) * w z with hW
  have hne : ∀ y, y ≠ p → 0 < ‖y - p‖ := fun y hy => norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hw_near : ∀ y, ‖y - p‖ < 1 / r₂ → w y = 0 := fun y hy => by
    by_cases hyp : y = p
    · simp [hw, hyp, kAmp]
    · have h1 := hne y hyp
      have : r₂ < ‖kelvin p 1 y - p‖ := by
        rw [norm_kelvin_one hyp, lt_inv_comm₀ hr₂ h1]
        simpa [one_div] using hy
      simp [hw, hv_out _ this]
  have hw_far : ∀ y, ρ < ‖y‖ → w y = 0 := fun y hy => by
    have h0 : 0 < 1 / r₁ := by positivity
    have h2 : 1 / r₁ < ‖y - p‖ := by have := norm_sub_norm_le y p; linarith
    have hyp : y ≠ p := by rintro rfl; simp at h2; linarith
    have h1 := hne y hyp
    have : ‖kelvin p 1 y - p‖ < r₁ := by
      rw [norm_kelvin_one hyp, inv_lt_comm₀ h1 hr₁]
      simpa [one_div] using h2
    simp [hw, hv_in _ this]
  have hw_cd : ContDiff ℝ 2 w := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyp : y = p
    · refine contDiffAt_const.congr_of_eventuallyEq (eventuallyEq_zero_of_vanish_lt hw_near ?_)
      rw [hyp, sub_self, norm_zero]; positivity
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_kAmp hyp)).mul
        (hv.contDiffAt.comp y (contDiffAt_kelvin 1 hyp))
  have hW_cd : ContDiff ℝ 2 W := (contDiff_expWeight (-τ) (contDiff_inner_sub p e)).mul hw_cd
  have hW_near : ∀ y, ‖y - p‖ < 1 / r₂ → W y = 0 := fun y hy => by simp [hW, hw_near y hy]
  have hW_far : ∀ y, ρ < ‖y - 0‖ → W y = 0 := fun y hy => by
    simp [hW, hw_far y (by simpa using hy)]
  have hF : ∫ y, ‖w y‖ ^ 2 ≤ (4 * Real.exp (ρ ^ 2) / τ ^ 2) *
      ∫ y, ‖((Real.exp (τ * ⟪y - p, e⟫) : ℝ) : ℂ) * -laplacian W y‖ ^ 2 :=
    flat_linear_carleman he hρ hτ hw_cd hw_far
  set Q : R3 → ℂ := fun y => ((Real.exp (τ * ⟪y - p, e⟫) : ℝ) : ℂ) * -laplacian W y with hQ
  -- the Laplacian of `V` in terms of that of `W`
  have hlapV : ∀ x, x ≠ p →
      laplacian V x = ((kAmp p x ^ 5 : ℝ) : ℂ) * laplacian W (kelvin p 1 x) := fun x hx => by
    have hev : V =ᶠ[𝓝 x] fun x' => ((kAmp p x' : ℝ) : ℂ) * W (kelvin p 1 x') := by
      filter_upwards [isOpen_ne.mem_nhds hx] with x' hx'
      have h1 := hne x' hx'
      have hk : ((kAmp p x' : ℝ) : ℂ) * ((‖x' - p‖ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, kAmp, inv_mul_cancel₀ h1.ne', Complex.ofReal_one]
      simp only [hV, hW, hw, kAmp_kelvin_one hx', kelvin_kelvin one_ne_zero hx']
      rw [kelvinLinWeight_eq_inner_inversion, ← kelvin_one_eq_inversion]
      linear_combination
        (-(((Real.exp (-τ * ⟪kelvin p 1 x' - p, e⟫) : ℝ) : ℂ) * v x')) * hk
    rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
    exact laplacian_kelvin_complex hx hW_cd.contDiffAt
  -- left side
  have hLHS : ∫ x, ‖v x‖ ^ 2 = ∫ y, (‖y - p‖ ^ 4)⁻¹ * ‖w y‖ ^ 2 := by
    rw [integral_kelvin p]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne p] with y hyp
    have h1 := hne y hyp
    simp only [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, kAmp, abs_inv, abs_norm]
    field_simp
  have hI_w : Integrable fun y => ‖w y‖ ^ 2 :=
    integrable_of_vanish (c := 0) (ρ := ρ) (hw_cd.continuous.norm.pow 2) fun y hy => by
      simp [hw_far y (by simpa using hy)]
  have hL1 : ∫ y, (‖y - p‖ ^ 4)⁻¹ * ‖w y‖ ^ 2 ≤ ∫ y, r₂ ^ 4 * ‖w y‖ ^ 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity)
      (hI_w.const_mul _) (Eventually.of_forall fun y => ?_)
    by_cases hwy : w y = 0
    · simp [hwy]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hd : 1 / r₂ ≤ ‖y - p‖ := not_lt.1 fun h => hwy (hw_near y h)
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (inv_le_of_inv_le₀ hr₂ (by simpa [one_div] using hd)) 4
  -- right side
  have hRHS : ∫ x, ‖((Real.exp (τ * kelvinLinWeight p e x) : ℝ) : ℂ) * -laplacian V x‖ ^ 2 =
      ∫ y, ‖y - p‖ ^ 4 * ‖Q y‖ ^ 2 := by
    rw [integral_kelvin p]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne p] with y hyp
    have hKy : kelvin p 1 y ≠ p := kelvin_ne one_ne_zero hyp
    have h1 := hne y hyp
    rw [hlapV _ hKy, kelvin_kelvin one_ne_zero hyp, kelvinLinWeight_kelvin_one hyp,
      kAmp_kelvin_one hyp]
    simp only [hQ, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_norm]
    field_simp
  have hlapW0 : ∀ y, ρ < ‖y - 0‖ → laplacian W y = 0 := fun y hy =>
    laplacian_eq_zero_of_eventuallyEq (eventuallyEq_zero_of_vanish hW_far hy)
  have hcQ : Continuous Q := (contDiff_expWeight τ (contDiff_inner_sub p e)).continuous.mul
    (continuous_laplacian hW_cd).neg
  have hQ_near : ∀ y, ‖y - p‖ < 1 / r₂ → Q y = 0 := fun y hy => by
    simp [hQ, laplacian_eq_zero_of_eventuallyEq (eventuallyEq_zero_of_vanish_lt hW_near hy)]
  have hI_Q : Integrable fun y => ‖y - p‖ ^ 4 * ‖Q y‖ ^ 2 :=
    integrable_of_vanish (c := 0) (ρ := ρ)
      (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 4).mul (hcQ.norm.pow 2))
      fun y hy => by simp [hQ, hlapW0 y hy]
  have hR1 : ∫ y, ‖Q y‖ ^ 2 ≤ ∫ y, r₂ ^ 4 * (‖y - p‖ ^ 4 * ‖Q y‖ ^ 2) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity)
      (hI_Q.const_mul _) (Eventually.of_forall fun y => ?_)
    by_cases hQy : Q y = 0
    · simp [hQy]
    · have hd : 1 / r₂ ≤ ‖y - p‖ := not_lt.1 fun h => hQy (hQ_near y h)
      have h1 : 1 ≤ r₂ * ‖y - p‖ := by
        rw [div_le_iff₀ hr₂] at hd; linarith [mul_comm ‖y - p‖ r₂]
      have h2 : 1 ≤ (r₂ * ‖y - p‖) ^ 4 := one_le_pow₀ h1
      calc ‖Q y‖ ^ 2 = 1 * ‖Q y‖ ^ 2 := (one_mul _).symm
        _ ≤ (r₂ * ‖y - p‖) ^ 4 * ‖Q y‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = _ := by ring
  rw [integral_const_mul] at hR1
  rw [hLHS, hRHS]
  calc ∫ y, (‖y - p‖ ^ 4)⁻¹ * ‖w y‖ ^ 2 ≤ ∫ y, r₂ ^ 4 * ‖w y‖ ^ 2 := hL1
    _ = r₂ ^ 4 * ∫ y, ‖w y‖ ^ 2 := integral_const_mul _ _
    _ ≤ r₂ ^ 4 * ((4 * Real.exp (ρ ^ 2) / τ ^ 2) * ∫ y, ‖Q y‖ ^ 2) := by gcongr
    _ ≤ r₂ ^ 4 * ((4 * Real.exp (ρ ^ 2) / τ ^ 2) *
          (r₂ ^ 4 * ∫ y, ‖y - p‖ ^ 4 * ‖Q y‖ ^ 2)) := by gcongr
    _ = (sphCarlemanConst p r₁ r₂ / τ ^ 2) * ∫ y, ‖y - p‖ ^ 4 * ‖Q y‖ ^ 2 := by
      unfold sphCarlemanConst; ring

/-- **AH80 rung 5: Carleman estimate for the spherical (Kelvin-linear) weight.** For every unit
`e`, `0 < r₁`, `0 ≤ M`, `τ ≥ 3√3 (‖p‖ + 1/r₁)` with `4 C M² ≤ τ²`
(`C = sphCarlemanConst p r₁ r₂`), every measurable `q` with `‖q‖ ≤ M` on the annulus
`r₁ ≤ ‖x - p‖ ≤ r₂`, and every `C²` function `v` vanishing off that annulus:
`∫ |v|² ≤ (4 C / τ²) ∫ |e^{τψ_e} (-Δ + q)(e^{-τψ_e} v)|²`, `ψ_e = kelvinLinWeight p e`.
For the weight `-ψ_e` apply it to `-e` (`kelvinLinWeight_neg`). -/
theorem kelvinLin_carleman_estimate {p e : R3} (he : ‖e‖ = 1) {r₁ r₂ M τ : ℝ}
    (hr₁ : 0 < r₁) (_hM : 0 ≤ M)
    (hτ : 3 * Real.sqrt 3 * (‖p‖ + 1 / r₁) ≤ τ)
    (hτq : 4 * sphCarlemanConst p r₁ r₂ * M ^ 2 ≤ τ ^ 2)
    {q v : R3 → ℂ} (hq_meas : AEStronglyMeasurable q)
    (hq_bd : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q x‖ ≤ M)
    (hv : ContDiff ℝ 2 v)
    (hv_in : ∀ x, ‖x - p‖ < r₁ → v x = 0) (hv_out : ∀ x, r₂ < ‖x - p‖ → v x = 0) :
    ∫ x, ‖v x‖ ^ 2 ≤ (4 * sphCarlemanConst p r₁ r₂ / τ ^ 2) *
      ∫ x, ‖((Real.exp (τ * kelvinLinWeight p e x) : ℝ) : ℂ) *
        (-laplacian (fun z => ((Real.exp (-τ * kelvinLinWeight p e z) : ℝ) : ℂ) * v z) x +
          q x * (((Real.exp (-τ * kelvinLinWeight p e x) : ℝ) : ℂ) * v x))‖ ^ 2 := by
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  set C := sphCarlemanConst p r₁ r₂ with hC_def
  have hC : 0 ≤ C := sphCarlemanConst_nonneg p r₁ r₂
  by_cases hr₂ : r₂ ≤ 0
  · have hv0 : ∀ x, v x = 0 := fun x => by
      by_cases hx : x = p
      · exact hv_in x (by rw [hx, sub_self, norm_zero]; exact hr₁)
      · exact hv_out x (lt_of_le_of_lt hr₂ (norm_pos_iff.2 (sub_ne_zero.2 hx)))
    rw [show (fun x => ‖v x‖ ^ 2) = fun _ => (0 : ℝ) from funext fun x => by simp [hv0 x],
      integral_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  push Not at hr₂
  set V : R3 → ℂ := fun z => ((Real.exp (-τ * kelvinLinWeight p e z) : ℝ) : ℂ) * v z with hV
  set P0 : R3 → ℂ := fun x => ((Real.exp (τ * kelvinLinWeight p e x) : ℝ) : ℂ) * -laplacian V x
    with hP0
  have hfree : ∫ x, ‖v x‖ ^ 2 ≤ (C / τ ^ 2) * ∫ x, ‖P0 x‖ ^ 2 :=
    kelvinLin_carleman_estimate_free he hr₁ hr₂ hτ hv hv_in hv_out
  have hsplit : ∀ x, ((Real.exp (τ * kelvinLinWeight p e x) : ℝ) : ℂ) *
      (-laplacian V x + q x * (((Real.exp (-τ * kelvinLinWeight p e x) : ℝ) : ℂ) * v x)) =
        P0 x + q x * v x := fun x => by
    have h0 : τ * kelvinLinWeight p e x + -τ * kelvinLinWeight p e x = 0 := by ring
    have h1 : ((Real.exp (τ * kelvinLinWeight p e x) : ℝ) : ℂ) *
        ((Real.exp (-τ * kelvinLinWeight p e x) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, h0, Real.exp_zero, Complex.ofReal_one]
    simp only [hP0]
    linear_combination (q x * v x) * h1
  -- `V` is `C²`: it vanishes near the pole
  have hV_cd : ContDiff ℝ 2 V := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = p
    · refine contDiffAt_const.congr_of_eventuallyEq
        (eventuallyEq_zero_of_vanish_lt (c := p) (ρ := r₁) (fun z hz => by simp [hV, hv_in z hz])
          (by rw [hx, sub_self, norm_zero]; exact hr₁))
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((Real.contDiff_exp (n := 2)).contDiffAt.comp x
          (contDiffAt_const.mul (contDiffAt_kelvinLinWeight hx)))).mul hv.contDiffAt
  have hV_far : ∀ x, r₂ < ‖x - p‖ → V x = 0 := fun x hx => by simp [hV, hv_out x hx]
  have hP0_far : ∀ x, r₂ < ‖x - p‖ → P0 x = 0 := fun x hx => by
    simp [hP0, laplacian_eq_zero_of_eventuallyEq (eventuallyEq_zero_of_vanish hV_far hx)]
  have hP0_near : ∀ x, ‖x - p‖ < r₁ → P0 x = 0 := fun x hx => by
    simp [hP0, laplacian_eq_zero_of_eventuallyEq (eventuallyEq_zero_of_vanish_lt (f := V)
      (c := p) (ρ := r₁) (fun z hz => by simp [hV, hv_in z hz]) hx)]
  have hcP0 : Continuous P0 := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = p
    · refine continuousAt_const.congr (eventuallyEq_zero_of_vanish_lt (c := p) (ρ := r₁)
        hP0_near (by rw [hx, sub_self, norm_zero]; exact hr₁)).symm
    · exact ((Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.comp
        ((continuousAt_const.mul
          (differentiableAt_kelvinLinWeight hx).continuousAt))).mul
        (continuous_laplacian hV_cd).neg.continuousAt
  have hI_v : Integrable fun x => ‖v x‖ ^ 2 :=
    integrable_of_vanish (c := p) (ρ := r₂) (hv.continuous.norm.pow 2) fun x hx => by
      simp [hv_out x hx]
  have hI_P0 : Integrable fun x => ‖P0 x‖ ^ 2 :=
    integrable_of_vanish (c := p) (ρ := r₂) (hcP0.norm.pow 2) fun x hx => by
      simp [hP0_far x hx]
  have hqv : ∀ x, ‖q x * v x‖ ≤ M * ‖v x‖ := fun x => by
    by_cases hvx : v x = 0
    · simp [hvx]
    · have h1 : r₁ ≤ ‖x - p‖ := not_lt.1 fun h => hvx (hv_in x h)
      have h2 : ‖x - p‖ ≤ r₂ := not_lt.1 fun h => hvx (hv_out x h)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hq_bd x h1 h2) (norm_nonneg _)
  have hqv2 : ∀ x, ‖q x * v x‖ ^ 2 ≤ M ^ 2 * ‖v x‖ ^ 2 := fun x => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hqv x) 2
  have hm_qv : AEStronglyMeasurable fun x => q x * v x :=
    hq_meas.mul hv.continuous.aestronglyMeasurable
  have hI_qv : Integrable fun x => ‖q x * v x‖ ^ 2 :=
    (hI_v.const_mul (M ^ 2)).mono' (hm_qv.norm.pow 2) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hqv2 x)
  have hsq : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    have := norm_add_le a b
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]
  have hI_Pq : Integrable fun x => ‖P0 x + q x * v x‖ ^ 2 :=
    ((hI_P0.const_mul 2).add (hI_qv.const_mul 2)).mono'
      ((hcP0.aestronglyMeasurable.add hm_qv).norm.pow 2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hsq _ _)
  have hpt : ∀ x, ‖P0 x‖ ^ 2 ≤ 2 * ‖P0 x + q x * v x‖ ^ 2 + 2 * M ^ 2 * ‖v x‖ ^ 2 := fun x => by
    have h := hsq (P0 x + q x * v x) (-(q x * v x))
    rw [add_neg_cancel_right, norm_neg] at h
    nlinarith [hqv2 x]
  have hI_g : Integrable fun x => 2 * ‖P0 x + q x * v x‖ ^ 2 + 2 * M ^ 2 * ‖v x‖ ^ 2 :=
    (hI_Pq.const_mul 2).add (hI_v.const_mul (2 * M ^ 2))
  have hA : ∫ x, ‖P0 x‖ ^ 2 ≤
      2 * (∫ x, ‖P0 x + q x * v x‖ ^ 2) + 2 * M ^ 2 * ∫ x, ‖v x‖ ^ 2 := by
    have h := integral_mono hI_P0 hI_g hpt
    rw [integral_add (hI_Pq.const_mul 2) (hI_v.const_mul _), integral_const_mul,
      integral_const_mul] at h
    exact h
  have hB : ∫ x, ‖((Real.exp (τ * kelvinLinWeight p e x) : ℝ) : ℂ) *
      (-laplacian V x + q x * (((Real.exp (-τ * kelvinLinWeight p e x) : ℝ) : ℂ) * v x))‖ ^ 2 =
        ∫ x, ‖P0 x + q x * v x‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only [hsplit x])
  rw [hB]
  set X := ∫ x, ‖v x‖ ^ 2
  set A := ∫ x, ‖P0 x‖ ^ 2
  set B := ∫ x, ‖P0 x + q x * v x‖ ^ 2
  have hX0 : 0 ≤ X := integral_nonneg fun _ => by positivity
  have hτ2 : 0 < τ ^ 2 := by positivity
  have h1 : X * τ ^ 2 ≤ C * A := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hτ2] at hfree; exact hfree
  rw [div_mul_eq_mul_div, le_div_iff₀ hτ2]
  have h2 := mul_le_mul_of_nonneg_left hA hC
  have h3 := mul_le_mul_of_nonneg_right hτq hX0
  linear_combination 2 * h1 + 2 * h2 + h3

end MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D
