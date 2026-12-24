/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D
public import MathlibExt.Analysis.Scattering.CutoffTestIdentity3D
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Half-space solutions tested against every function vanishing on the face (AH105a, part 1)

`FlatFaceLpReflection3D.IsHalfSol L q u` tests `u` only against functions that are *odd* under the
reflection in the face `{⟪x, e₀⟫ = -L/2}`. Here the test class is enlarged to every smooth compactly
supported function that merely *vanishes* on the face (`IsHalfSol.integral_eq_zero`), the usual very
weak form of the zero Dirichlet condition. This is the class that a change of variables preserves.

## Proof

Split `ψ = ψ_odd + ψ_even` under the reflection. The odd part is an admissible test. The even part
`η` vanishes on the face to second order: `|∂₀η| ≤ K |t|` and `|η| ≤ K t²`, `t` the signed distance
(`exists_even_bound`). With `g` a smooth odd step (`oddStep`, `0` on `[-1, 1]`,
`±1` off `[-2, 2]`), `g(n t) η` is an odd test, and
`Δ(g(nt) η) = g(nt) Δη + 2n g'(nt) ∂₀η + n² g''(nt) η` stays bounded uniformly in `n` because
`|nt| ≤ 2` wherever the last two terms are nonzero. Dominated convergence on the half-space.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal Laplacian InnerProductSpace
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
open MathlibExt.Analysis.Scattering.LpPotentialCalderon3D
open MathlibExt.Analysis.Scattering.LpPotentialCalderonUniqueness3D
open MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D

namespace MathlibExt.Analysis.Scattering.HalfSpaceVanishingTest3D

/-! ### A smooth odd step -/

section Step

/-- A smooth odd step: `0` on `[-1, 1]`, `1` on `[2, ∞)`, `-1` on `(-∞, -2]`. -/
def oddStep (s : ℝ) : ℝ := smoothTransition (s - 1) - smoothTransition (-s - 1)

theorem oddStep_neg (s : ℝ) : oddStep (-s) = -oddStep s := by
  simp only [oddStep, neg_neg]; ring

theorem contDiff_oddStep {n : ℕ∞} : ContDiff ℝ n oddStep :=
  (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).sub
    (smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const))

theorem oddStep_of_two_le {s : ℝ} (hs : 2 ≤ s) : oddStep s = 1 := by
  rw [oddStep, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem abs_oddStep_le (s : ℝ) : |oddStep s| ≤ 1 := by
  have h1 := smoothTransition.nonneg (s - 1)
  have h2 := smoothTransition.le_one (s - 1)
  have h3 := smoothTransition.nonneg (-s - 1)
  have h4 := smoothTransition.le_one (-s - 1)
  rw [oddStep, abs_le]; constructor <;> linarith

theorem deriv_oddStep_neg (s : ℝ) : deriv oddStep (-s) = deriv oddStep s := by
  have h : (fun x => oddStep (-x)) = fun x => -oddStep x := funext oddStep_neg
  have h1 := deriv_comp_neg oddStep s
  rw [h, deriv.fun_neg] at h1
  linarith

theorem deriv_oddStep_of_lt {s : ℝ} (hs : 2 < s) : deriv oddStep s = 0 := by
  have h : oddStep =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hs] with y hy using oddStep_of_two_le hy.le
  rw [h.deriv_eq, deriv_const]

theorem deriv_oddStep_of_abs {s : ℝ} (hs : 2 < |s|) : deriv oddStep s = 0 := by
  rcases lt_abs.1 hs with h | h
  · exact deriv_oddStep_of_lt h
  · rw [← deriv_oddStep_neg]; exact deriv_oddStep_of_lt h

theorem deriv2_oddStep_of_abs {s : ℝ} (hs : 2 < |s|) : deriv (deriv oddStep) s = 0 := by
  have h : deriv oddStep =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hs)] with y hy
    exact deriv_oddStep_of_abs hy
  rw [h.deriv_eq, deriv_const]

theorem contDiff_deriv_oddStep {n : ℕ∞} : ContDiff ℝ n (deriv oddStep) :=
  ((contDiff_infty_iff_deriv.1 (contDiff_oddStep (n := ⊤))).2).of_le
    (WithTop.coe_le_coe.2 le_top)

theorem contDiff_deriv2_oddStep {n : ℕ∞} : ContDiff ℝ n (deriv (deriv oddStep)) :=
  ((contDiff_infty_iff_deriv.1 (contDiff_deriv_oddStep (n := ⊤))).2).of_le
    (WithTop.coe_le_coe.2 le_top)

theorem exists_bound_of_abs {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ s, 2 < |s| → f s = 0) :
    ∃ C, 0 ≤ C ∧ ∀ s, |f s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : 2 < |s|
  · rw [h0 s hs, abs_zero]; exact le_max_right _ _
  · exact (hC s (abs_le.1 (not_lt.1 hs))).trans (le_max_left _ _)

end Step

/-! ### Functions of the signed distance to the face -/

section Distance

variable (L : ℝ)

/-- Signed distance to the face, positive on the accessible side `H L`. -/
def sdist (x : R3) : ℝ := ⟪x, e0⟫_ℝ + L / 2

theorem mem_H_iff_sdist {x : R3} : x ∈ H L ↔ 0 < sdist L x := by
  simp only [H, sdist, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

theorem sdist_refl (x : R3) : sdist L (refl L x) = -sdist L x := by
  rw [sdist, inner_refl, sdist]; ring

theorem refl_eq_sub (x : R3) : refl L x = x - (2 * sdist L x) • e0 := by
  rw [refl_apply, sdist]; congr 2; ring

/-- The profile `h ∘ sdist`, complex valued. -/
def prof (h : ℝ → ℝ) (x : R3) : ℂ := ((h (sdist L x) : ℝ) : ℂ)

theorem contDiff_sdist {n : WithTop ℕ∞} : ContDiff ℝ n (sdist L) :=
  (contDiff_id.inner ℝ contDiff_const).add contDiff_const

theorem contDiff_prof {h : ℝ → ℝ} {n : WithTop ℕ∞} (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (prof L h) :=
  Complex.ofRealCLM.contDiff.comp (hh.comp (contDiff_sdist L))

theorem fderiv_prof {h : ℝ → ℝ} (hh : Differentiable ℝ h) (x v : R3) :
    fderiv ℝ (prof L h) x v = prof L (deriv h) x * ((⟪v, e0⟫_ℝ : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (sdist L) (innerSL ℝ e0) x := by
    have := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_const e0 x)).add_const (L / 2)
    exact this.congr_fderiv (by ext k; simp [fderivInnerCLM_apply, real_inner_comm])
  have h2 : HasFDerivAt (fun y => h (sdist L y)) (deriv h (sdist L x) • innerSL ℝ e0) x :=
    (hh (sdist L x)).hasDerivAt.comp_hasFDerivAt x h1
  have h3 := (Complex.ofRealCLM.hasFDerivAt (x := h (sdist L x))).comp x h2
  change fderiv ℝ (Complex.ofRealCLM ∘ fun y => h (sdist L y)) x v = _
  rw [h3.fderiv]
  simp [prof, real_inner_comm]

theorem inner_e3_e0 (i : Fin 3) : ⟪e3 i, e0⟫_ℝ = if i = 0 then 1 else 0 :=
  orthonormal_iff_ite.1 e3.orthonormal i 0

theorem laplacian_prof {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (x : R3) :
    Δ (prof L h) x = prof L (deriv (deriv h)) x := by
  have h11 : ContDiff ℝ (1 + 1) h := hh
  have hh' : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv.1 h11).2.2
  rw [CutoffTestIdentity3D.laplacian_eq_sum_fderiv_apply (contDiff_prof L hh)]
  have hi : ∀ i, (fun y => fderiv ℝ (prof L h) y (e3 i)) =
      fun y => prof L (deriv h) y * ((⟪e3 i, e0⟫_ℝ : ℝ) : ℂ) := fun i =>
    funext fun y => fderiv_prof L (hh.differentiable (by norm_num)) y _
  have hd : DifferentiableAt ℝ (prof L (deriv h)) x :=
    (contDiff_prof L hh').differentiable one_ne_zero x
  simp only [hi, fderiv_mul_const hd, smul_apply,
    fderiv_prof L (hh'.differentiable one_ne_zero), inner_e3_e0, Fin.sum_univ_three]
  simp

/-- Laplacian of a profile times a function. -/
theorem laplacian_prof_mul {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {η : R3 → ℂ} (hη : ContDiff ℝ 2 η)
    (x : R3) :
    Δ (fun y => prof L h y * η y) x = prof L h x * Δ η x +
      2 * (prof L (deriv h) x * fderiv ℝ η x e0) + η x * prof L (deriv (deriv h)) x := by
  rw [CutoffTestIdentity3D.laplacian_mul (contDiff_prof L hh) hη, laplacian_prof L hh]
  congr 3
  simp only [fderiv_prof L (hh.differentiable (by norm_num)), inner_e3_e0, Fin.sum_univ_three]
  simp

end Distance

/-! ### Even functions vanishing on the face vanish to second order -/

section Even

variable (L : ℝ) {η : R3 → ℂ}

theorem fderiv_even (hη : ContDiff ℝ 2 η) (hev : ∀ x, η (refl L x) = η x) (x : R3) :
    fderiv ℝ η (refl L x) e0 = -fderiv ℝ η x e0 := by
  have hd : Differentiable ℝ η := hη.differentiable (by norm_num)
  have h1 : HasFDerivAt (refl L) (reflLin.toContinuousLinearEquiv : R3 →L[ℝ] R3) x :=
    (reflLin.toContinuousLinearEquiv : R3 →L[ℝ] R3).hasFDerivAt.add_const _
  have h2 := (hd (refl L x)).hasFDerivAt.comp x h1
  have h3 : η ∘ refl L = η := funext hev
  rw [h3] at h2
  rw [h2.fderiv]
  have : (reflLin.toContinuousLinearEquiv : R3 →L[ℝ] R3) e0 = -e0 := reflLin_e0
  rw [ContinuousLinearMap.comp_apply, this, map_neg, neg_neg]

/-- `|∂₀η| ≤ K |t|` and `|η| ≤ K t²` for even `η ∈ C²_c` vanishing on the face. -/
theorem exists_even_bound (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (hev : ∀ x, η (refl L x) = η x) (h0 : ∀ x, sdist L x = 0 → η x = 0) :
    ∃ K, 0 ≤ K ∧ (∀ x, ‖fderiv ℝ η x e0‖ ≤ K * |sdist L x|) ∧
      ∀ x, ‖η x‖ ≤ K * sdist L x ^ 2 := by
  have hη' : ContDiff ℝ (1 + 1) η := hη
  have hD : ContDiff ℝ 1 (fun y => fderiv ℝ η y e0) :=
    CutoffTestIdentity3D.contDiff_fderiv_apply hη' e0
  have hDc : HasCompactSupport (fun y => fderiv ℝ η y e0) := hc.fderiv_apply (𝕜 := ℝ) e0
  obtain ⟨K, hK⟩ := hD.lipschitzWith_of_hasCompactSupport hDc one_ne_zero
  have b1 : ∀ x, ‖fderiv ℝ η x e0‖ ≤ K * |sdist L x| := fun x => by
    have h := hK.dist_le_mul x (refl L x)
    rw [dist_eq_norm, dist_eq_norm, fderiv_even L hη hev, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
      refl_eq_sub, sub_sub_cancel, norm_smul, norm_e0, mul_one, norm_mul] at h
    simp only [Real.norm_eq_abs, Nat.abs_ofNat] at h
    linarith
  refine ⟨K, K.2, b1, fun x => ?_⟩
  set t := sdist L x
  set γ : ℝ → R3 := fun s => x + (s - t) • e0
  have hγt : ∀ s, sdist L (γ s) = s := fun s => by
    simp only [γ, sdist, inner_add_left, real_inner_smul_left, inner_e0_e0]
    simp only [t, sdist]; ring
  have hγ : ∀ s, HasDerivAt γ e0 s := fun s => by
    exact ((((hasDerivAt_id s).sub_const t).smul_const e0).const_add x).congr_deriv
      (one_smul ℝ e0)
  have hd : ∀ s, HasDerivAt (fun s => η (γ s)) (fderiv ℝ η (γ s) e0) s := fun s =>
    ((hη.differentiable (by norm_num)) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
  have hb : ∀ s ∈ uIcc 0 t, ‖fderiv ℝ η (γ s) e0‖ ≤ K * |t| := fun s hs => by
    refine (b1 (γ s)).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    rw [hγt]
    have := abs_sub_left_of_mem_uIcc hs
    simpa using this
  have h := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  have e1 : η (γ 0) = 0 := h0 _ (hγt 0)
  have e2 : γ t = x := by simp [γ]
  rw [e1, e2, sub_zero, sub_zero, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self] at h
  rw [sq]; exact h

end Even

/-! ### The even part -/

section EvenPart

variable (L : ℝ)

theorem deriv_scale (n : ℝ) :
    deriv (fun s => oddStep (n * s)) = fun s => n * deriv oddStep (n * s) :=
  funext fun s => by rw [deriv_comp_mul_left, smul_eq_mul]

theorem deriv2_scale (n : ℝ) : deriv (deriv (fun s => oddStep (n * s))) =
    fun s => n * (n * deriv (deriv oddStep) (n * s)) := by
  rw [deriv_scale]
  funext s
  rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]

theorem contDiff_scale (n : ℝ) {m : ℕ∞} : ContDiff ℝ m (fun s => oddStep (n * s)) :=
  contDiff_oddStep.comp (contDiff_const.mul contDiff_id)

/-- `g(n t) η`. -/
def cutEven (η : R3 → ℂ) (n : ℕ) (x : R3) : ℂ := prof L (fun s => oddStep (n * s)) x * η x

theorem isOddTest_cutEven {η : R3 → ℂ} (hη : IsTest η) (hev : ∀ x, η (refl L x) = η x) (n : ℕ) :
    IsOddTest L (cutEven L η n) := by
  refine ⟨⟨(contDiff_prof L (contDiff_scale n)).mul hη.1, hη.2.mul_left⟩, fun x => ?_⟩
  simp only [cutEven, prof, hev, sdist_refl, mul_neg, oddStep_neg]
  push_cast; ring

theorem norm_cutEven_le (η : R3 → ℂ) (n : ℕ) (x : R3) : ‖cutEven L η n x‖ ≤ ‖η x‖ := by
  rw [cutEven, norm_mul, prof, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_oddStep_le _)

/-- The Laplacians of the cut-off even part stay bounded, uniformly in `n`. -/
theorem exists_laplacian_cutEven_bound {η : R3 → ℂ} (hη : IsTest η)
    (hev : ∀ x, η (refl L x) = η x) (h0 : ∀ x, sdist L x = 0 → η x = 0) :
    ∃ M r : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) x,
      ‖Δ (cutEven L η n) x‖ ≤
        ‖Δ η x‖ + (Metric.closedBall (0 : R3) r).indicator (fun _ => M) x := by
  have hη2 : ContDiff ℝ 2 η := hη.1.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨K, hK0, hK1, hK2⟩ := exists_even_bound L hη2 hη.2 hev h0
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_bound_of_abs
    (contDiff_deriv_oddStep (n := 0)).continuous fun s => deriv_oddStep_of_abs
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_bound_of_abs
    (contDiff_deriv2_oddStep (n := 0)).continuous fun s => deriv2_oddStep_of_abs
  obtain ⟨r, hr⟩ := hη.2.isCompact.isBounded.subset_closedBall (0 : R3)
  refine ⟨2 * (2 * C₁ * K) + 4 * C₂ * K, r, by positivity, fun n x => ?_⟩
  have hform := laplacian_prof_mul L (contDiff_scale n (m := 2)) hη2 x
  rw [deriv2_scale, deriv_scale] at hform
  change ‖Δ (fun y => prof L (fun s => oddStep (n * s)) y * η y) x‖ ≤ _
  rw [hform]
  set t := sdist L x with ht
  have n1 : ‖prof L (fun s => oddStep (n * s)) x * Δ η x‖ ≤ ‖Δ η x‖ := by
    rw [norm_mul, prof, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_oddStep_le _)
  by_cases hx : x ∈ Metric.closedBall (0 : R3) r
  · rw [indicator_of_mem hx]
    have n2 : ‖prof L (fun s => n * deriv oddStep (n * s)) x * fderiv ℝ η x e0‖ ≤ 2 * C₁ * K := by
      rw [norm_mul, prof, Complex.norm_real, Real.norm_eq_abs, ← ht, abs_mul, Nat.abs_cast]
      by_cases hs : 2 < |n * t|
      · rw [deriv_oddStep_of_abs hs, abs_zero, mul_zero, zero_mul]; positivity
      · rw [not_lt, abs_mul, Nat.abs_cast] at hs
        calc (n : ℝ) * |deriv oddStep (n * t)| * ‖fderiv ℝ η x e0‖
            ≤ n * C₁ * (K * |t|) := by gcongr; exacts [hb₁ _, hK1 x]
          _ = (n * |t|) * (C₁ * K) := by ring
          _ ≤ 2 * (C₁ * K) := by gcongr
          _ = 2 * C₁ * K := by ring
    have n3 : ‖η x * prof L (fun s => n * (n * deriv (deriv oddStep) (n * s))) x‖ ≤
        4 * C₂ * K := by
      rw [norm_mul, prof, Complex.norm_real, Real.norm_eq_abs, ← ht, abs_mul, abs_mul,
        Nat.abs_cast]
      by_cases hs : 2 < |n * t|
      · rw [deriv2_oddStep_of_abs hs, abs_zero, mul_zero, mul_zero, mul_zero]; positivity
      · rw [not_lt, abs_mul, Nat.abs_cast] at hs
        calc ‖η x‖ * ((n : ℝ) * (n * |deriv (deriv oddStep) (n * t)|))
            ≤ (K * t ^ 2) * (n * (n * C₂)) := by gcongr; exacts [hK2 x, hb₂ _]
          _ = (n * |t|) ^ 2 * (C₂ * K) := by rw [mul_pow, sq_abs]; ring
          _ ≤ 2 ^ 2 * (C₂ * K) := by gcongr
          _ = 4 * C₂ * K := by ring
    refine (norm_add_le _ _).trans ?_
    have h12 := norm_add_le (prof L (fun s => oddStep (n * s)) x * Δ η x)
      (2 * (prof L (fun s => n * deriv oddStep (n * s)) x * fderiv ℝ η x e0))
    have h2 : ‖(2 : ℂ) * (prof L (fun s => n * deriv oddStep (n * s)) x * fderiv ℝ η x e0)‖ ≤
        2 * (2 * C₁ * K) := by
      rw [norm_mul, Complex.norm_two]; gcongr
    linarith
  · have hxs : x ∉ tsupport η := fun h => hx (hr h)
    have z1 : η x = 0 := image_eq_zero_of_notMem_tsupport hxs
    have z2 : fderiv ℝ η x = 0 := by
      by_contra h
      exact hxs (support_fderiv_subset ℝ h)
    rw [indicator_of_notMem hx, z1, z2]
    simpa using n1

theorem tendsto_cutEven {η : R3 → ℂ} (hη : IsTest η) {x : R3} (hx : 0 < sdist L x) :
    ∀ᶠ n : ℕ in atTop, cutEven L η n x = η x ∧ Δ (cutEven L η n) x = Δ η x := by
  have hη2 : ContDiff ℝ 2 η := hη.1.of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / sdist L x)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h2 : 2 < n * sdist L x := by
    rw [div_lt_iff₀ hx] at hN
    exact hN.trans_le (by gcongr)
  have h2' : 2 < |n * sdist L x| := h2.trans_le (le_abs_self _)
  refine ⟨by rw [cutEven, prof, oddStep_of_two_le h2.le]; simp, ?_⟩
  have hform := laplacian_prof_mul L (contDiff_scale n (m := 2)) hη2 x
  rw [deriv2_scale, deriv_scale] at hform
  change Δ (fun y => prof L (fun s => oddStep (n * s)) y * η y) x = _
  rw [hform]
  simp only [prof]
  rw [oddStep_of_two_le h2.le, deriv_oddStep_of_abs h2', deriv2_oddStep_of_abs h2']
  simp

end EvenPart

/-! ### The enlarged test class -/

section Main

variable (L : ℝ)

theorem setIntegral_H_eq (u T : R3 → ℂ) :
    ∫ x in H L, u x * T x = ∫ x, (H L).indicator u x * T x := by
  rw [← integral_indicator (measurableSet_H L)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ H L
  · simp only [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx, zero_mul]

/-- Even tests vanishing on the face are admissible. -/
theorem integral_even_eq_zero {q u η : R3 → ℂ} (hq : MemLp q (3 / 2) volume)
    (hu : IsHalfSol L q u) (hη : IsTest η) (hev : ∀ x, η (refl L x) = η x)
    (h0 : ∀ x, sdist L x = 0 → η x = 0) :
    ∫ x in H L, u x * (-Δ η x + q x * η x) = 0 := by
  have hI : LocL6 ((H L).indicator u) := locL6_indicator_H L hu.1
  obtain ⟨M, r, hM, hb⟩ := exists_laplacian_cutEven_bound L hη hev h0
  have i1 : Integrable (fun x => (H L).indicator u x * Δ η x) volume :=
    hI.integrable_mul hη.laplacian.1 hη.laplacian.2
  have i2 : Integrable (fun x => (H L).indicator u x * (q x * η x)) volume :=
    hI.integrable_mul_pot hq hη.1.continuous hη.2
  have i3 : Integrable (fun x => (Metric.closedBall (0 : R3) r).indicator
      (fun x => ‖(H L).indicator u x‖ * M) x) volume := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : R3) r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    exact ((hI r).integrable (by norm_num)).norm.mul_const M
  have hlim : Tendsto (fun n : ℕ => ∫ x, (H L).indicator u x *
      (-Δ (cutEven L η n) x + q x * cutEven L η n x)) atTop
      (𝓝 (∫ x, (H L).indicator u x * (-Δ η x + q x * η x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖(H L).indicator u x * Δ η x‖ +
      (Metric.closedBall (0 : R3) r).indicator (fun x => ‖(H L).indicator u x‖ * M) x +
      ‖(H L).indicator u x * (q x * η x)‖) (fun n => ?_) ((i1.norm.add i3).add i2.norm)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact (IsTest.integrable_sol hq hI (isOddTest_cutEven L hη hev n).1).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul, norm_mul]
      have e : (Metric.closedBall (0 : R3) r).indicator (fun x => ‖(H L).indicator u x‖ * M) x =
          ‖(H L).indicator u x‖ * (Metric.closedBall (0 : R3) r).indicator (fun _ => M) x := by
        by_cases hx : x ∈ Metric.closedBall (0 : R3) r
        · simp only [indicator_of_mem hx]
        · simp only [indicator_of_notMem hx, mul_zero]
      rw [e, ← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_neg, norm_mul]
      gcongr
      exacts [hb n x, norm_cutEven_le L η n x]
    · by_cases hx : x ∈ H L
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_cutEven L hη ((mem_H_iff_sdist L).1 hx)] with n hn
        rw [hn.1, hn.2]
      · simp only [indicator_of_notMem hx, zero_mul]; exact tendsto_const_nhds
  have hz : ∀ n : ℕ, ∫ x, (H L).indicator u x *
      (-Δ (cutEven L η n) x + q x * cutEven L η n x) = 0 := fun n => by
    have := hu.2 _ (isOddTest_cutEven L hη hev n)
    rwa [setIntegral_H_eq L u (fun x => -Δ (cutEven L η n) x + q x * cutEven L η n x)] at this
  simp only [hz] at hlim
  rw [setIntegral_H_eq L u (fun x => -Δ η x + q x * η x)]
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Half-space solutions may be tested against every smooth compactly supported function that
vanishes on the face**, not only against odd ones. -/
theorem IsHalfSol.integral_eq_zero {q u ψ : R3 → ℂ} (hq : MemLp q (3 / 2) volume)
    (hu : IsHalfSol L q u) (hψ : IsTest ψ) (h0 : ∀ x, sdist L x = 0 → ψ x = 0) :
    ∫ x in H L, u x * (-Δ ψ x + q x * ψ x) = 0 := by
  have hI : LocL6 ((H L).indicator u) := locL6_indicator_H L hu.1
  have hψr : IsTest (fun y => ψ (refl L y)) := IsTest.comp_refl L hψ
  have c2 : ∀ {φ : R3 → ℂ}, IsTest φ → ContDiff ℝ 2 φ := fun h =>
    h.1.of_le (WithTop.coe_le_coe.2 le_top)
  set a : R3 → ℂ := fun x => ψ x - ψ (refl L x) with ha
  set b : R3 → ℂ := fun x => ψ x + ψ (refl L x) with hb
  have haT : IsTest a := ⟨hψ.1.sub hψr.1, hψ.2.sub hψr.2⟩
  have hbT : IsTest b := ⟨hψ.1.add hψr.1, hψ.2.add hψr.2⟩
  have ho := hu.2 a ⟨haT, fun x => by simp only [ha, refl_refl]; ring⟩
  have he := integral_even_eq_zero L hq hu hbT (fun x => by simp only [hb, refl_refl]; ring)
    (fun x hx => by
      have hx' : sdist L (refl L x) = 0 := by rw [sdist_refl, hx, neg_zero]
      simp only [hb, h0 x hx, h0 _ hx', add_zero])
  rw [setIntegral_H_eq L u (fun x => -Δ a x + q x * a x)] at ho
  rw [setIntegral_H_eq L u (fun x => -Δ b x + q x * b x)] at he
  rw [setIntegral_H_eq L u (fun x => -Δ ψ x + q x * ψ x)]
  have hs := integral_add (IsTest.integrable_sol hq hI haT) (IsTest.integrable_sol hq hI hbT)
  rw [ho, he, add_zero] at hs
  have h2 : ∫ x, (2 : ℂ) * ((H L).indicator u x * (-Δ ψ x + q x * ψ x)) = 0 := by
    rw [← hs]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have d1 : Δ a x = Δ ψ x - Δ (fun y => ψ (refl L y)) x :=
      ContDiffAt.laplacian_sub (c2 hψ).contDiffAt (c2 hψr).contDiffAt
    have d2 : Δ b x = Δ ψ x + Δ (fun y => ψ (refl L y)) x :=
      ContDiffAt.laplacian_add (c2 hψ).contDiffAt (c2 hψr).contDiffAt
    simp only [d1, d2]
    simp only [ha, hb]; ring
  rw [integral_const_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

end Main

end MathlibExt.Analysis.Scattering.HalfSpaceVanishingTest3D

end
