/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LimitedApertureFarField3D
public import MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND

/-!
# Reconstruction from limited-aperture far-field data only (3D)

`LimitedApertureFarField3D` shows that far-field data `A(ω; θ)` known for `ω` in an open cap
`C₁ = B(p₁, ε₁) ∩ S²` and `θ` in an open cap `C₂ = B(p₂, ε₂) ∩ S²` determine the contrast. This
file turns that uniqueness into a **map that reads `A` only on `C₁ × C₂`** and returns
`𝓕(1_X η)(ξ₀/2π)`.

The map has two stages.

1. **Continuation along great circles** (`capExtend`). Every unit `q` lies on a great circle
   `t ↦ cos t • p + sin t • w` through `p` (`gcVec`, `gcAngle`, chosen by `exists_greatCircle`).
   Along it the far field is the restriction to `ℝ` of an entire function of `t`
   (`LimitedApertureFarField3D.circleFun`). Its value at `t = α` is the Taylor series at `0`,
   `taylorExt g α = Σₙ g⁽ⁿ⁾(0) αⁿ / n!`, whose coefficients are real derivatives at `0` of
   `g(t) = A(cos t • p + sin t • w, θ)`; they read `A` only for `t` near `0`, i.e. in the cap.
   This is done first in `ω` (`obsExt`), for `θ ∈ C₂`, then in `θ` (`incExt`).
2. **Full-aperture reconstruction**: `capReconstruction = dataReconstruction ∘ capExtend`, with
   `NovikovDataOnlyReconstruction3D.dataReconstruction` (already a function of the data on
   `S² × S²` alone).

## Main results

* `taylorExt_eq`: if `g` agrees near `0` with `t ↦ F t` for an entire `F`, then
  `taylorExt g α = F α` for every real `α`.
* `capExtend_eq`: abstract form: if `F` is, in each variable, a continuous linear functional of
  the plane wave in that variable (through `-ω` in the first), and `A = F` on `C₁ × C₂`, then
  `capExtend p₁ p₂ A = F` on `S² × S²`.
* `capExtend_congr`, `capReconstruction_congr`: the maps read `A` only on `C₁ × C₂`.
* `farFieldData_capExtend`: for a non-resonant bounded `η`, `capExtend` of any `A` agreeing with
  `A_η` on `C₁ × C₂` is `A_η` on `S² × S²`.
* `limitedAperture_dataOnly_reconstruction_3D`: **for passive `η ∈ L^∞(X)`, `X ⊆ B̄(0, R)`, and
  every `A : ℝ³ → ℝ³ → ℂ` that agrees with the far field of `η` on `C₁ × C₂`,
  `capReconstruction … A ξ₀ = 𝓕(1_X η)(ξ₀/2π)`**, and the map depends only on `A|_{C₁ × C₂}`.
* `norm_circleFun_le_of_arc`: the great-circle function is `2π`-periodic (`circleFun_add_two_pi`)
  and bounded on strips (`norm_circleFun_le_strip`), so the Hadamard tool
  `LimitedApertureRealSphereContinuationND.hadamard_periodic_patch_to_real_line` applies: a bound
  `δ` on an arc gives `δ^{2^{-N}} M^{1-2^{-N}}` on the whole circle. This is the quantitative
  version of one continuation step, at the level of `circleFun`; it is not yet carried through
  to far-field data or to the reconstruction.

## Scope

Known mathematics (the far field is real-analytic on `S²` in each variable: Colton–Kress); no
novelty is claimed. The map is a definite function of the data but not an algorithm: it uses
infinitely many derivatives at a point (the Taylor coefficients), `limUnder` and choice (inside
`dataReconstruction`, and the great circle through two points). It is exact for exact data and
says nothing about noise: Taylor continuation from a point is exponentially unstable. The class is
passive `L^∞` contrasts in a known ball, one fixed `k > 0`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D
open MathlibExt.Analysis.Scattering.LimitedApertureFarField3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND

/-! ### Section 1: Taylor continuation of a function on `ℝ` from its germ at `0` -/

section Taylor

/-- `Σₙ g⁽ⁿ⁾(0) αⁿ / n!`: the Taylor series at `0` of `g : ℝ → ℂ`, evaluated at `α`. It depends
only on the germ of `g` at `0`. -/
def taylorExt (g : ℝ → ℂ) (α : ℝ) : ℂ :=
  ∑' n : ℕ, ((Nat.factorial n : ℂ))⁻¹ * iteratedDeriv n g 0 * (α : ℂ) ^ n

/-- Real iterated derivatives of the restriction of an entire function to `ℝ`. -/
theorem iteratedDeriv_comp_ofReal {F : ℂ → ℂ} (hF : Differentiable ℂ F) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => F t) = fun t : ℝ => iteratedDeriv n F (t : ℂ) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext t
    have hd : Differentiable ℂ (iteratedDeriv n F) :=
      (hF.contDiff (n := ⊤)).differentiable_iteratedDeriv n (WithTop.coe_lt_top _)
    exact ((hd (t : ℂ)).hasDerivAt.comp_ofReal).deriv

theorem taylorExt_congr {g g' : ℝ → ℂ} (h : g =ᶠ[𝓝 0] g') (α : ℝ) :
    taylorExt g α = taylorExt g' α := by
  unfold taylorExt
  congr 1
  funext n
  rw [h.iteratedDeriv_eq n]

/-- **Taylor continuation is exact for restrictions of entire functions:** if `g = F ∘ ofReal`
near `0` with `F` entire, then `taylorExt g α = F α` for every real `α`. -/
theorem taylorExt_eq {F : ℂ → ℂ} (hF : Differentiable ℂ F) {g : ℝ → ℂ}
    (hg : g =ᶠ[𝓝 0] fun t : ℝ => F t) (α : ℝ) : taylorExt g α = F α := by
  rw [taylorExt_congr hg α, taylorExt]
  have h := Complex.taylorSeries_eq_of_entire' (c := 0) (z := (α : ℂ)) hF
  rw [sub_zero] at h
  rw [← h]
  simp_rw [iteratedDeriv_comp_ofReal hF, Complex.ofReal_zero]

end Taylor

/-! ### Section 2: great-circle coordinates -/

section GreatCircleCoord

/-- The point `cos t • p + sin t • w` of the great circle through `p` with tangent `w`. -/
def circlePt (p w : R3) (t : ℝ) : R3 := Real.cos t • p + Real.sin t • w

open Classical in
/-- A unit tangent `w ⟂ p` of a great circle through `p` and `q` (chosen; `0` if none). -/
def gcVec (p q : R3) : R3 :=
  if h : ∃ w : R3, ‖w‖ = 1 ∧ ⟪p, w⟫ = 0 ∧ ∃ α : ℝ, q = Real.cos α • p + Real.sin α • w then
    h.choose else 0

open Classical in
/-- The angle `α` with `q = circlePt p (gcVec p q) α` (chosen; `0` if none). -/
def gcAngle (p q : R3) : ℝ :=
  if h : ∃ w : R3, ‖w‖ = 1 ∧ ⟪p, w⟫ = 0 ∧ ∃ α : ℝ, q = Real.cos α • p + Real.sin α • w then
    h.choose_spec.2.2.choose else 0

theorem gc_spec {p q : R3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖gcVec p q‖ = 1 ∧ ⟪p, gcVec p q⟫ = 0 ∧ q = circlePt p (gcVec p q) (gcAngle p q) := by
  have h := exists_greatCircle hp hq
  simp only [gcVec, gcAngle, dite_eq_left_of_eq_true (eq_true h), circlePt]
  exact ⟨h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.choose_spec⟩

theorem neg_circlePt (p w : R3) (t : ℝ) : -circlePt p w t = circlePt (-p) (-w) t := by
  simp only [circlePt, smul_neg, neg_add]

/-- Near `t = 0` the great circle stays on the sphere and in the cap `B(p, ε)`. -/
theorem eventually_circlePt_cap {p w : R3} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (hpw : ⟪p, w⟫ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ‖circlePt p w t‖ = 1 ∧ dist (circlePt p w t) p < ε := by
  have hγc : Continuous (circlePt p w) := by unfold circlePt; fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), dist (circlePt p w t) p < ε := by
    have := hγc.tendsto 0
    simp only [circlePt, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at this
    exact this (ball_mem_nhds p hε)
  filter_upwards [hev] with t ht
  exact ⟨norm_cos_smul_add_sin_smul hp hw hpw t, ht⟩

end GreatCircleCoord

/-! ### Section 3: plane-wave functionals along a great circle are entire -/

section Entire

variable {X : Set R3}

/-- **`t ↦ Λ(e^{ik⟨·, cos t • p + sin t • w⟩})` is the restriction of an entire function.** -/
theorem exists_entire_clm_planeWave (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (Λ : L2X X →L[ℂ] ℂ) (k : ℝ) {p w : R3}
    (hp : ‖p‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      ∀ t : ℝ, Φ (t : ℂ) = Λ (planeWaveL2 k (circlePt p w t) hXsub) := by
  set φ : L2X X := (InnerProductSpace.toDual ℂ (L2X X)).symm Λ
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := by
    rw [isFiniteMeasure_restrict]
    exact ne_of_lt ((measure_mono hXsub).trans_lt measure_closedBall_lt_top)
  have hg : Integrable (fun y => conj (φ y)) ((volume : Measure R3).restrict X) :=
    (Lp.memLp φ).star.integrable (by norm_num)
  have hsupp : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖y‖ ≤ R := by
    filter_upwards [ae_restrict_mem hX] with y hy
    simpa using hXsub hy
  refine ⟨circleFun ((volume : Measure R3).restrict X) (fun y => conj (φ y)) k p w,
    differentiable_circleFun hg hR hsupp k hp hw, fun t => ?_⟩
  rw [circleFun_ofReal, clm_planeWaveL2_eq_integral hXsub Λ k]
  rfl

/-- The great-circle function is `2π`-periodic on all of `ℂ`. -/
theorem circleFun_add_two_pi (μ : Measure R3) (g : R3 → ℂ) (c : ℝ) (p w : R3) (z : ℂ) :
    circleFun μ g c p w (z + ((2 * Real.pi : ℝ) : ℂ)) = circleFun μ g c p w z := by
  unfold circleFun circleKernel
  have hc : Complex.cos (z + ((2 * Real.pi : ℝ) : ℂ)) = Complex.cos z := by
    push_cast; exact Complex.cos_add_two_pi z
  have hs : Complex.sin (z + ((2 * Real.pi : ℝ) : ℂ)) = Complex.sin z := by
    push_cast; exact Complex.sin_add_two_pi z
  rw [hc, hs]

theorem norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h2 : Complex.cos z = (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2 := by
    rw [← Complex.two_cos]; ring
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
    exact neg_le_abs _
  have h1' : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_sub, neg_neg]
    exact le_abs_self _
  rw [h2, norm_div, Complex.norm_two]
  have := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  linarith

theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h2 : Complex.sin z =
      (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2 := by
    rw [← Complex.two_sin]; ring
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
    exact neg_le_abs _
  have h1' : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_sub, neg_neg]
    exact le_abs_self _
  rw [h2, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  linarith

/-- On the strip `|Im z| ≤ H` the kernel is bounded uniformly in `Re z`. -/
theorem norm_circleKernel_le_strip (c a b : ℝ) {H : ℝ} {z : ℂ} (hz : |z.im| ≤ H) :
    ‖circleKernel c a b z‖ ≤ Real.exp (|c| * ((|a| + |b|) * Real.exp H)) := by
  refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hE := Real.exp_le_exp.mpr hz
  have h1 := mul_le_mul_of_nonneg_right ((norm_cos_le_exp_abs_im z).trans hE) (abs_nonneg a)
  have h2 := mul_le_mul_of_nonneg_right ((norm_sin_le_exp_abs_im z).trans hE) (abs_nonneg b)
  nlinarith

/-- **Strip bound for the great-circle function:**
`‖circleFun z‖ ≤ ‖g‖_{L¹} · exp(|c| · 2R · e^H)` for `|Im z| ≤ H`. -/
theorem norm_circleFun_le_strip {μ : Measure R3} {g : R3 → ℂ} (hg : Integrable g μ) {R : ℝ}
    (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (c : ℝ) {p w : R3} (hp : ‖p‖ ≤ 1) (hw : ‖w‖ ≤ 1) {H : ℝ}
    {z : ℂ} (hz : |z.im| ≤ H) :
    ‖circleFun μ g c p w z‖ ≤
      (∫ y, ‖g y‖ ∂μ) * Real.exp (|c| * ((R + R) * Real.exp H)) := by
  unfold circleFun
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hg.norm.mul_const _) ?_
  filter_upwards [hsupp] with y hy
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_circleKernel_le_strip c _ _ hz).trans ?_)
    (norm_nonneg _)
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c))
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (Real.exp_pos _).le
  · exact (abs_real_inner_le_norm y p).trans (by nlinarith [norm_nonneg y, norm_nonneg p])
  · exact (abs_real_inner_le_norm y w).trans (by nlinarith [norm_nonneg y, norm_nonneg w])

/-- **Quantitative continuation along a great circle** (Hadamard three-lines tool of
`LimitedApertureRealSphereContinuationND`): if the great-circle function is at most `δ` on an arc
`[a, b]` and `δ ≤ M` (the strip bound at height `H`), then at every real `t` it is at most
`δ^{2^{-N}} M^{1 - 2^{-N}}` with `N = patchStepCount a b H`. -/
theorem norm_circleFun_le_of_arc {μ : Measure R3} {g : R3 → ℂ} (hg : Integrable g μ) {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (c : ℝ) {p w : R3} (hp : ‖p‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {H δ a b : ℝ} (hH : 0 < H) (hδ : 0 ≤ δ)
    (hδM : δ ≤ (∫ y, ‖g y‖ ∂μ) * Real.exp (|c| * ((R + R) * Real.exp H))) (hab : a < b)
    (harc : ∀ t ∈ Icc a b, ‖circleFun μ g c p w (t : ℂ)‖ ≤ δ) (t : ℝ) :
    ‖circleFun μ g c p w (t : ℂ)‖ ≤
      δ ^ ((1 / (2 : ℝ)) ^ patchStepCount a b H) *
        ((∫ y, ‖g y‖ ∂μ) * Real.exp (|c| * ((R + R) * Real.exp H))) ^
          (1 - (1 / (2 : ℝ)) ^ patchStepCount a b H) :=
  hadamard_periodic_patch_to_real_line (differentiable_circleFun hg hR hsupp c hp hw)
    (circleFun_add_two_pi μ g c p w) hH hδ hδM hab harc
    (fun _ hz => norm_circleFun_le_strip hg hsupp c hp hw hz) t

end Entire

/-! ### Section 4: continuation from caps along great circles -/

section CapExtend

variable {X : Set R3}

/-- **Continuation in the observation direction.** `obsExt p₁ A ω θ` is the Taylor continuation,
along the great circle from `p₁` to `ω`, of `t ↦ A(cos t • p₁ + sin t • w, θ)` from `t = 0`. -/
def obsExt (p₁ : R3) (A : R3 → R3 → ℂ) (ω θ : R3) : ℂ :=
  taylorExt (fun t => A (circlePt p₁ (gcVec p₁ ω) t) θ) (gcAngle p₁ ω)

/-- **Continuation in the incident direction**, along the great circle from `p₂` to `θ`. -/
def incExt (p₂ : R3) (B : R3 → R3 → ℂ) (ω θ : R3) : ℂ :=
  taylorExt (fun t => B ω (circlePt p₂ (gcVec p₂ θ) t)) (gcAngle p₂ θ)

/-- **The cap-to-sphere continuation of the data:** first in `ω` from the cap around `p₁`, then
in `θ` from the cap around `p₂`. -/
def capExtend (p₁ p₂ : R3) (A : R3 → R3 → ℂ) : R3 → R3 → ℂ :=
  incExt p₂ (obsExt p₁ A)

/-- One step in `ω`: if `F(-v, θ) = Λ(e^{ik⟨·,v⟩})` for a continuous linear `Λ`, and `A(·, θ)`
agrees with `F(·, θ)` on the cap around `p₁`, then `obsExt p₁ A ω θ = F ω θ` for unit `ω`. -/
theorem obsExt_eq (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) (F A : R3 → R3 → ℂ) (θ : R3)
    (hF : ∃ Λ : L2X X →L[ℂ] ℂ, ∀ v : R3, F (-v) θ = Λ (planeWaveL2 k v hXsub))
    {p₁ : R3} (hp₁ : ‖p₁‖ = 1) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hA : ∀ ω' : R3, ‖ω'‖ = 1 → dist ω' p₁ < ε₁ → A ω' θ = F ω' θ)
    (ω : R3) (hω : ‖ω‖ = 1) : obsExt p₁ A ω θ = F ω θ := by
  obtain ⟨hw, hpw, hωeq⟩ := gc_spec hp₁ hω
  obtain ⟨Λ, hΛ⟩ := hF
  have hp' : ‖-p₁‖ ≤ 1 := by rw [norm_neg, hp₁]
  have hw' : ‖-gcVec p₁ ω‖ ≤ 1 := by rw [norm_neg, hw]
  obtain ⟨Φ, hΦ, hΦt⟩ := exists_entire_clm_planeWave hX hR hXsub Λ k hp' hw'
  have hFt : ∀ t : ℝ, F (circlePt p₁ (gcVec p₁ ω) t) θ = Φ (t : ℂ) := by
    intro t
    rw [hΦt, ← neg_circlePt, ← hΛ, neg_neg]
  have hg : (fun t => A (circlePt p₁ (gcVec p₁ ω) t) θ) =ᶠ[𝓝 0] fun t : ℝ => Φ t := by
    filter_upwards [eventually_circlePt_cap hp₁ hw hpw hε₁] with t ht
    rw [hA _ ht.1 ht.2, hFt]
  unfold obsExt
  rw [taylorExt_eq hΦ hg, ← hFt, ← hωeq]

/-- One step in `θ`: if `F(ω, v) = Λ(e^{ik⟨·,v⟩})` for a continuous linear `Λ`, and `B(ω, ·)`
agrees with `F(ω, ·)` on the cap around `p₂`, then `incExt p₂ B ω θ = F ω θ` for unit `θ`. -/
theorem incExt_eq (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) (F B : R3 → R3 → ℂ) (ω : R3)
    (hF : ∃ Λ : L2X X →L[ℂ] ℂ, ∀ v : R3, F ω v = Λ (planeWaveL2 k v hXsub))
    {p₂ : R3} (hp₂ : ‖p₂‖ = 1) {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    (hB : ∀ θ' : R3, ‖θ'‖ = 1 → dist θ' p₂ < ε₂ → B ω θ' = F ω θ')
    (θ : R3) (hθ : ‖θ‖ = 1) : incExt p₂ B ω θ = F ω θ := by
  obtain ⟨hw, hpw, hθeq⟩ := gc_spec hp₂ hθ
  obtain ⟨Λ, hΛ⟩ := hF
  obtain ⟨Φ, hΦ, hΦt⟩ := exists_entire_clm_planeWave hX hR hXsub Λ k hp₂.le hw.le
  have hFt : ∀ t : ℝ, F ω (circlePt p₂ (gcVec p₂ θ) t) = Φ (t : ℂ) := by
    intro t
    rw [hΦt, hΛ]
  have hg : (fun t => B ω (circlePt p₂ (gcVec p₂ θ) t)) =ᶠ[𝓝 0] fun t : ℝ => Φ t := by
    filter_upwards [eventually_circlePt_cap hp₂ hw hpw hε₂] with t ht
    rw [hB _ ht.1 ht.2, hFt]
  unfold incExt
  rw [taylorExt_eq hΦ hg, ← hFt, ← hθeq]

/-- **Cap data determine the data on `S² × S²` through `capExtend` (abstract form).** -/
theorem capExtend_eq (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) (F A : R3 → R3 → ℂ)
    (hobs : ∀ θ : R3, ∃ Λ : L2X X →L[ℂ] ℂ, ∀ v : R3, F (-v) θ = Λ (planeWaveL2 k v hXsub))
    (hinc : ∀ ω : R3, ∃ Λ : L2X X →L[ℂ] ℂ, ∀ v : R3, F ω v = Λ (planeWaveL2 k v hXsub))
    {p₁ p₂ : R3} (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      A ω θ = F ω θ)
    (ω θ : R3) (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) : capExtend p₁ p₂ A ω θ = F ω θ :=
  incExt_eq hX hR hXsub k F (obsExt p₁ A) ω (hinc ω) hp₂ hε₂
    (fun θ' hθ' hθ'c => obsExt_eq hX hR hXsub k F A θ' (hobs θ') hp₁ hε₁
      (fun ω' hω' hω'c => hdata ω' θ' hω' hθ' hω'c hθ'c) ω hω) θ hθ

/-- `obsExt` reads `A(·, θ)` only on the cap around `p₁` (for unit `ω`). -/
theorem obsExt_congr {p₁ : R3} (hp₁ : ‖p₁‖ = 1) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    {A A' : R3 → R3 → ℂ} (θ : R3)
    (hA : ∀ ω' : R3, ‖ω'‖ = 1 → dist ω' p₁ < ε₁ → A ω' θ = A' ω' θ)
    (ω : R3) (hω : ‖ω‖ = 1) : obsExt p₁ A ω θ = obsExt p₁ A' ω θ := by
  obtain ⟨hw, hpw, -⟩ := gc_spec hp₁ hω
  unfold obsExt
  refine taylorExt_congr ?_ _
  filter_upwards [eventually_circlePt_cap hp₁ hw hpw hε₁] with t ht
  exact hA _ ht.1 ht.2

/-- `incExt` reads `B(ω, ·)` only on the cap around `p₂` (for unit `θ`). -/
theorem incExt_congr {p₂ : R3} (hp₂ : ‖p₂‖ = 1) {ε₂ : ℝ} (hε₂ : 0 < ε₂)
    {B B' : R3 → R3 → ℂ} (ω : R3)
    (hB : ∀ θ' : R3, ‖θ'‖ = 1 → dist θ' p₂ < ε₂ → B ω θ' = B' ω θ')
    (θ : R3) (hθ : ‖θ‖ = 1) : incExt p₂ B ω θ = incExt p₂ B' ω θ := by
  obtain ⟨hw, hpw, -⟩ := gc_spec hp₂ hθ
  unfold incExt
  refine taylorExt_congr ?_ _
  filter_upwards [eventually_circlePt_cap hp₂ hw hpw hε₂] with t ht
  exact hB _ ht.1 ht.2

/-- **`capExtend` reads `A` only on `C₁ × C₂`:** two data that agree on the caps have the same
continuation at every pair of unit vectors. -/
theorem capExtend_congr {p₁ p₂ : R3} (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) {A A' : R3 → R3 → ℂ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      A ω θ = A' ω θ)
    (ω θ : R3) (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) :
    capExtend p₁ p₂ A ω θ = capExtend p₁ p₂ A' ω θ :=
  incExt_congr hp₂ hε₂ ω (fun θ' hθ' hθ'c => obsExt_congr hp₁ hε₁ θ'
    (fun ω' hω' hω'c => hA ω' θ' hω' hθ' hω'c hθ'c) ω hω) θ hθ

end CapExtend

/-! ### Section 5: the far-field pattern; the limited-aperture reconstruction map -/

section Reconstruction

variable {X : Set R3}

theorem exists_obsFunctional_single (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (θ : R3) : ∃ Λ : L2X X →L[ℂ] ℂ, ∀ v : R3,
      farFieldData k hX hR hXsub η (-v) θ = Λ (planeWaveL2 k v hXsub) := by
  refine ⟨((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) •
      (pairCLM η).flip (physTotalCLM k hX hR hXsub η hunit (planeWaveL2 k θ hXsub)),
    fun v => ?_⟩
  rw [farFieldData_eq_obsFunctional k hX hR hXsub η hunit, neg_neg]
  rfl

theorem exists_incFunctional_single (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ω : R3) : ∃ Λ : L2X X →L[ℂ] ℂ, ∀ v : R3,
      farFieldData k hX hR hXsub η ω v = Λ (planeWaveL2 k v hXsub) := by
  refine ⟨((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) •
      (pairCLM η (planeWaveL2 k (-ω) hXsub)).comp (physTotalCLM k hX hR hXsub η hunit),
    fun v => ?_⟩
  rw [farFieldData_eq_incFunctional k hX hR hXsub η hunit]
  rfl

/-- **The continuation of cap data is the far field on `S² × S²`** (non-resonant `η ∈ L^∞(X)`). -/
theorem farFieldData_capExtend {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {p₁ p₂ : R3} (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (A : R3 → R3 → ℂ)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      A ω θ = farFieldData k hX hR hXsub η ω θ)
    (ω θ : R3) (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) :
    capExtend p₁ p₂ A ω θ = farFieldData k hX hR hXsub η ω θ :=
  capExtend_eq hX hR.le hXsub k _ A (exists_obsFunctional_single k hX hR hXsub η hunit)
    (exists_incFunctional_single k hX hR hXsub η hunit) hp₁ hp₂ hε₁ hε₂ hA ω θ hω hθ

/-- **The limited-aperture reconstruction map:** continue the cap data to `S² × S²` along great
circles, then apply the full-aperture data-only reconstruction. Its inputs are the parameters
`(k, R, L, a, χ)`, the cap centres `p₁, p₂`, the data `A` and `ξ₀`; no contrast, no domain. -/
def capReconstruction (k R : ℝ) {L : ℝ} (hL : 0 < L) (a : ℝ) (χ : R3 → ℂ) (p₁ p₂ : R3)
    (A : R3 → R3 → ℂ) (ξ₀ : R3) : ℂ :=
  dataReconstruction k R hL a χ (capExtend p₁ p₂ A) ξ₀

/-- **`capReconstruction` reads the data only on `C₁ × C₂`.** -/
theorem capReconstruction_congr {k R : ℝ} (hk : 0 < k) {L : ℝ} (hL : 0 < L) (a : ℝ)
    (χ : R3 → ℂ) {p₁ p₂ : R3} (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) {A A' : R3 → R3 → ℂ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      A ω θ = A' ω θ) (ξ₀ : R3) :
    capReconstruction k R hL a χ p₁ p₂ A ξ₀ = capReconstruction k R hL a χ p₁ p₂ A' ξ₀ :=
  dataReconstruction_congr hk hL a χ
    (fun ω θ hω hθ => capExtend_congr hp₁ hp₂ hε₁ hε₂ hA ω θ hω hθ) ξ₀

/-- **Reconstruction from limited-aperture data only (3D, passive media).** For a passive
`η ∈ L^∞(X)`, `X ⊆ B̄(0, R)`, and **every** `A : ℝ³ → ℝ³ → ℂ` that agrees with the far field of
`η` at one `k > 0` for `ω` in the open cap `B(p₁, ε₁) ∩ S²` and `θ` in the open cap
`B(p₂, ε₂) ∩ S²` (no other value of `A` is used):
1. the great-circle continuation of `A` is the far field of `η` on `S² × S²`;
2. `capReconstruction k R hL a χ p₁ p₂ A ξ₀ = 𝓕(1_X η)(ξ₀/2π)` for every `ξ₀`;
3. any `A'` agreeing with `A` on the caps has the same reconstruction.
The parameters `(L, a, r, χ)` satisfy the conditions of
`physical_diffraction_tomography_dataOnly_3D` and are fixed before `η`. -/
theorem limitedAperture_dataOnly_reconstruction_3D {R k : ℝ} (hk : 0 < k) (hR : 0 < R)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hpas : IsPassive η) {p₁ p₂ : R3} (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (A : R3 → R3 → ℂ)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      A ω θ = farFieldData k hX hR hXsub η ω θ) :
    (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
        capExtend p₁ p₂ A ω θ = farFieldData k hX hR hXsub η ω θ) ∧
      (∀ ξ₀ : R3, capReconstruction k R hL a χ p₁ p₂ A ξ₀ =
        FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)) ∧
      (∀ A' : R3 → R3 → ℂ, (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ →
          dist θ p₂ < ε₂ → A' ω θ = A ω θ) →
        ∀ ξ₀ : R3, capReconstruction k R hL a χ p₁ p₂ A' ξ₀ =
          capReconstruction k R hL a χ p₁ p₂ A ξ₀) := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hpas
  have hext := farFieldData_capExtend hX hR hXsub η hunit hp₁ hp₂ hε₁ hε₂ A hA
  refine ⟨hext, fun ξ₀ => ?_, fun A' hA' ξ₀ =>
    capReconstruction_congr hk hL a χ hp₁ hp₂ hε₁ hε₂ hA' ξ₀⟩
  exact physical_diffraction_tomography_dataOnly_sphere_3D hk hR hL hRL hr hrL hχ hχc hχs hχa
    hRa hX hXsub η hpas (capExtend p₁ p₂ A) hext ξ₀

end Reconstruction

end MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D
