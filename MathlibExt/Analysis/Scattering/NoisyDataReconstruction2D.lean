/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability

/-!
# 2D data-only noisy reconstruction without choice of a solution (Track AF, rung AF4b)

Measured 2D far-field data `A(θ; θ')` within `δ` of the far field of an unknown contrast `η` (in
the a-priori class of `NoisyPlaneWaveExplicitConstant2D`, #854) are turned into a contrast
`recon2D δ A : ℂ → ℂ` on `D_ρ`, by an explicit rule that reads only `δ` and `A`, with the error
bound `∫ |recon2D δ A - η|² ≤ C · (log (1 / (3δ)))^{-1/22} → 0`. The same holds for data on
two open arcs of `S¹` (`recon2DArcs`), via the limited-aperture rate of #861. It is the 2D
counterpart of the 3D data-only reconstruction `NoisyReconstructionRate3D` (#849).

## The reconstruction rule

The rule is a discrepancy (quasi-solution) estimator over an **explicit countable family** of
candidate contrasts. A code `c : List (ℤ × ℤ × ℤ) × List (ℤ × ℤ × ℤ)` lists grid points
`p = (-ρ₀ + h i, -ρ₀ + h j)` with values `e n`; its candidate is the McShane interpolant
`z ↦ min_p (v_p + L |z - p|)` for the real and the imaginary part, clamped to
`[-m(z), m(z)]` and `[0, m(z)]`, `m(z) = min M (L · max 0 (ρ₀ - |z|))` (`candidate`). Codes are
enumerated by `Encodable.decode` (`candOfNat`), and `recon2D δ A` is the candidate of the **first
index `n`** whose far field is within `2δ` of the data on `S¹ × S¹` (`Nat.find`). The grid width
`h` and value step `e` are fixed closed forms in `δ` (`netStep`).

* every candidate is in the class with constants `(2L, 2M)`: `2L`-Lipschitz, `|·| ≤ 2M`,
  passive, zero outside `closedBall 0 ρ₀` (`isLipc_candidate`, ...);
* every contrast of the class (`L`, `M`, support in `D_{ρ₀}`) has a code within
  `2(e + 4Lh)` in sup norm (`exists_code_norm_candidate_sub_le`);
* the far field is Lipschitz in the contrast: `|A_{η₁} - A_{η₂}| ≤ K ‖η₁ - η₂‖_{L²}` for
  passive `|ηⱼ| ≤ M` (`norm_ffData_sub_le_fwd`), from the resolvent identity, the
  Hilbert–Schmidt bound of `V_k` and the explicit resolvent bound `Λ` of #850;
* so some code fits the noisy data within `2δ`, the first fitting code is within `3δ` of the
  true far field, and #854's stability (class `(2L, 2M)`) gives the rate.

## Main results

* `integral_norm_sq_recon2D_sub_le`: **2D data-only noisy reconstruction.** For `0 < ρ₀ < ρ`,
  `η` Lipschitz `L`, `|η| ≤ M`, passive, compactly supported in `D_{ρ₀}`, `0 < δ`,
  `3δ ≤ explicitNoiseLevel2D (2M)` and data `A` within `δ` of the far field of `η` on
  `S¹ × S¹`: `∫ |recon2D δ A - η|² ≤ explicitStabilityConst2D (2L) (2M) (log (3δ)⁻¹)^{-1/22}`.
* `integral_norm_sq_recon2DArcs_sub_le`: the same from data on two open arcs only, with
  `arcStabilityConst2D` and `3δ ≤ arcNoiseLevel2D`.
* `norm_contrastLp_recon2D_sub_sq_le`: the error in `L²(D_ρ)` (`contrastLp`).
* `tendsto_reconRate`: the rate tends to `0` as `δ → 0⁺`.

## Scope

Known mathematics (quasi-solution / discrepancy estimators on a compact a-priori class, plus
the stability estimates already on main); no novelty is claimed. "Choice-free" means: the map
`(δ, A) ↦ recon2D δ A` makes no `Classical.choose` / `Exists.choose` selection; it is a
first-index search (`Nat.find`) over an explicitly enumerated family, whose decidability
instance is the classical one, and the misfit uses the forward solve `Ring.inverse`, a
unique-valued object. The axioms are the standard three. The search is not claimed to be
efficient (the family is enumerated, not optimised). The class needs a support margin
`ρ₀ < ρ` (the candidates' closed support must lie in the open disc `D_ρ`). The rate exponent
`1/22` and the constants are those of #854 / #861 at `(2L, 2M)`; the forward constant `K`
contains `greenL2Mass k ρ` (a finite lintegral of `|Φ_k|²`), but it only fixes the grid width and
does not enter the rate. AF4a's elementary constants can be substituted without changing this
file's statements.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D
open MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability

/-! ### Section 1: real Lipschitz functions on `ℂ` -/

section LipR

/-- `f : ℂ → ℝ` is `L`-Lipschitz, as an inequality. -/
def LipR (L : ℝ) (f : ℂ → ℝ) : Prop := ∀ z w, |f z - f w| ≤ L * ‖z - w‖

theorem lipR_const {L : ℝ} (hL : 0 ≤ L) (c : ℝ) : LipR L fun _ => c := fun z w => by
  simp only [sub_self, abs_zero]; positivity

theorem LipR.min {L : ℝ} {f g : ℂ → ℝ} (hf : LipR L f) (hg : LipR L g) :
    LipR L fun z => min (f z) (g z) := fun z w =>
  (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hf z w) (hg z w))

theorem LipR.max {L : ℝ} {f g : ℂ → ℝ} (hf : LipR L f) (hg : LipR L g) :
    LipR L fun z => max (f z) (g z) := fun z w =>
  (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hf z w) (hg z w))

theorem LipR.neg {L : ℝ} {f : ℂ → ℝ} (hf : LipR L f) : LipR L fun z => -f z := fun z w => by
  rw [show -f z - -f w = -(f z - f w) by ring, abs_neg]; exact hf z w

theorem LipR.const_add {L : ℝ} {f : ℂ → ℝ} (hf : LipR L f) (c : ℝ) :
    LipR L fun z => c + f z := fun z w => by
  rw [show c + f z - (c + f w) = f z - f w by ring]; exact hf z w

theorem LipR.const_mul {L : ℝ} {f : ℂ → ℝ} (hf : LipR L f) {c : ℝ} (hc : 0 ≤ c) :
    LipR (c * L) fun z => c * f z := fun z w => by
  rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf z w) hc

theorem lipR_norm_sub (p : ℂ) : LipR 1 fun z => ‖z - p‖ := fun z w => by
  rw [one_mul, show z - w = (z - p) - (w - p) by ring]
  exact abs_norm_sub_norm_le _ _

theorem lipR_re_comp {L : ℝ≥0} {η : ℂ → ℂ} (h : LipschitzWith L η) :
    LipR L fun z => (η z).re := fun z w => by
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact h.dist_le_mul z w

theorem lipR_im_comp {L : ℝ≥0} {η : ℂ → ℂ} (h : LipschitzWith L η) :
    LipR L fun z => (η z).im := fun z w => by
  rw [← Complex.sub_im]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact h.dist_le_mul z w

/-- Two `L`-Lipschitz real parts give a `2L`-Lipschitz complex function. -/
theorem lipschitzWith_mk {L : ℝ≥0} {f g : ℂ → ℝ} (hf : LipR L f) (hg : LipR L g) :
    LipschitzWith (2 * L) fun z => (⟨f z, g z⟩ : ℂ) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im]
  have h1 := hf z w
  have h2 := hg z w
  push_cast
  linarith

end LipR

/-! ### Section 2: the McShane grid interpolant and the clamps -/

section McShane

/-- **McShane interpolant** of the data `(pᵢ, vᵢ)`: `z ↦ min (B, minᵢ (vᵢ + L |z - pᵢ|))`. -/
def mcMin (L B : ℝ) (pts : List (ℂ × ℝ)) (z : ℂ) : ℝ :=
  pts.foldr (fun pv acc => min (pv.2 + L * ‖z - pv.1‖) acc) B

theorem mcMin_nil (L B : ℝ) (z : ℂ) : mcMin L B [] z = B := rfl

theorem mcMin_cons (L B : ℝ) (pv : ℂ × ℝ) (t : List (ℂ × ℝ)) (z : ℂ) :
    mcMin L B (pv :: t) z = min (pv.2 + L * ‖z - pv.1‖) (mcMin L B t z) := rfl

theorem lipR_mcMin {L : ℝ} (hL : 0 ≤ L) (B : ℝ) (pts : List (ℂ × ℝ)) : LipR L (mcMin L B pts) := by
  induction pts with
  | nil => exact lipR_const hL B
  | cons pv t ih =>
    have h1 : LipR L fun z => pv.2 + L * ‖z - pv.1‖ := by
      have := ((lipR_norm_sub pv.1).const_mul hL).const_add pv.2
      rwa [mul_one] at this
    exact h1.min ih

/-- The interpolant is below each node's cone. -/
theorem mcMin_le_of_mem {L B : ℝ} {pts : List (ℂ × ℝ)} {pv : ℂ × ℝ} (h : pv ∈ pts) (z : ℂ) :
    mcMin L B pts z ≤ pv.2 + L * ‖z - pv.1‖ := by
  induction pts with
  | nil => simp at h
  | cons q t ih =>
    rw [mcMin_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

/-- The interpolant is above `r - e` when every node value is above `r(p) - e`. -/
theorem le_mcMin {L B e : ℝ} {r : ℂ → ℝ} (hr : LipR L r) {pts : List (ℂ × ℝ)}
    (hv : ∀ pv ∈ pts, r pv.1 - e ≤ pv.2) {z : ℂ} (hB : r z - e ≤ B) :
    r z - e ≤ mcMin L B pts z := by
  induction pts with
  | nil => exact hB
  | cons q t ih =>
    rw [mcMin_cons]
    refine le_min ?_ (ih fun pv hpv => hv pv (List.mem_cons_of_mem _ hpv))
    have h1 := hv q (List.mem_cons_self)
    have h2 := (abs_le.mp (hr z q.1)).2
    linarith

/-- The symmetric clamp `x ↦ max (-m) (min m x)` moves `x` towards any `y ∈ [-m, m]`. -/
theorem abs_clampS_sub_le {m x y : ℝ} (h1 : -m ≤ y) (h2 : y ≤ m) :
    |max (-m) (min m x) - y| ≤ |x - y| := by
  have a1 := le_abs_self (x - y)
  have a2 := neg_abs_le (x - y)
  rw [abs_le]
  rcases le_total m x with hx | hx
  · rw [min_eq_left hx, max_eq_right (by linarith)]; constructor <;> linarith
  · rw [min_eq_right hx]
    rcases le_total (-m) x with hx' | hx'
    · rw [max_eq_right hx']; constructor <;> linarith
    · rw [max_eq_left hx']; constructor <;> linarith

/-- The one-sided clamp `x ↦ max 0 (min m x)` moves `x` towards any `y ∈ [0, m]`. -/
theorem abs_clampP_sub_le {m x y : ℝ} (h1 : 0 ≤ y) (h2 : y ≤ m) :
    |max 0 (min m x) - y| ≤ |x - y| := by
  have a1 := le_abs_self (x - y)
  have a2 := neg_abs_le (x - y)
  rw [abs_le]
  rcases le_total m x with hx | hx
  · rw [min_eq_left hx, max_eq_right (by linarith)]; constructor <;> linarith
  · rw [min_eq_right hx]
    rcases le_total 0 x with hx' | hx'
    · rw [max_eq_right hx']; constructor <;> linarith
    · rw [max_eq_left hx']; constructor <;> linarith

end McShane

/-! ### Section 3: the explicit candidate family -/

section Candidates

/-- A **code**: grid nodes `(i, j, n)` for the real part and for the imaginary part. -/
abbrev Code : Type := List (ℤ × ℤ × ℤ) × List (ℤ × ℤ × ℤ)

/-- The grid point `(-ρ₀ + h i, -ρ₀ + h j)`. -/
def gridPt (ρ₀ h : ℝ) (i j : ℤ) : ℂ := ⟨-ρ₀ + h * i, -ρ₀ + h * j⟩

/-- The nodes `(gridPt i j, e n)` of a node list. -/
def toPts (ρ₀ h e : ℝ) (l : List (ℤ × ℤ × ℤ)) : List (ℂ × ℝ) :=
  l.map fun t => (gridPt ρ₀ h t.1 t.2.1, e * t.2.2)

/-- The cap `m(z) = min M (L · max 0 (ρ₀ - |z|))`. -/
def capM (L M ρ₀ : ℝ) (z : ℂ) : ℝ := min M (L * max 0 (ρ₀ - ‖z‖))

/-- The real part of a candidate. -/
def candRe (L M ρ₀ h e : ℝ) (l : List (ℤ × ℤ × ℤ)) (z : ℂ) : ℝ :=
  max (-capM L M ρ₀ z) (min (capM L M ρ₀ z) (mcMin L M (toPts ρ₀ h e l) z))

/-- The imaginary part of a candidate. -/
def candIm (L M ρ₀ h e : ℝ) (l : List (ℤ × ℤ × ℤ)) (z : ℂ) : ℝ :=
  max 0 (min (capM L M ρ₀ z) (mcMin L M (toPts ρ₀ h e l) z))

/-- **The candidate contrast** of a code. -/
def candidate (L M ρ₀ h e : ℝ) (c : Code) (z : ℂ) : ℂ :=
  ⟨candRe L M ρ₀ h e c.1 z, candIm L M ρ₀ h e c.2 z⟩

/-- **The enumerated family:** the candidate of the `n`-th code (`0` for a non-code). -/
def candOfNat (L M ρ₀ h e : ℝ) (n : ℕ) : ℂ → ℂ :=
  match Encodable.decode (α := Code) n with
  | some c => candidate L M ρ₀ h e c
  | none => fun _ => 0

theorem candOfNat_encode (L M ρ₀ h e : ℝ) (c : Code) :
    candOfNat L M ρ₀ h e (Encodable.encode c) = candidate L M ρ₀ h e c := by
  rw [candOfNat, Encodable.encodek]

variable {L M ρ₀ h e : ℝ}

theorem capM_nonneg (hL : 0 ≤ L) (hM : 0 ≤ M) (z : ℂ) : 0 ≤ capM L M ρ₀ z :=
  le_min hM (mul_nonneg hL (le_max_left _ _))

theorem capM_le (z : ℂ) : capM L M ρ₀ z ≤ M := min_le_left _ _

theorem capM_eq_zero (hM : 0 ≤ M) {z : ℂ} (hz : ρ₀ ≤ ‖z‖) : capM L M ρ₀ z = 0 := by
  rw [capM, max_eq_left (by linarith), mul_zero, min_eq_right hM]

theorem lipR_capM (hL : 0 ≤ L) : LipR L (capM L M ρ₀) := by
  have h1 : LipR L fun z => L * max 0 (ρ₀ - ‖z‖) := by
    have h0 : LipR 1 fun z => max 0 (ρ₀ - ‖z‖) := by
      have := ((lipR_norm_sub 0).neg.const_add ρ₀)
      simp only [sub_zero, ← sub_eq_add_neg] at this
      exact (lipR_const zero_le_one 0).max this
    have := h0.const_mul hL
    rwa [mul_one] at this
  exact (lipR_const hL M).min h1

theorem lipR_candRe (hL : 0 ≤ L) (l : List (ℤ × ℤ × ℤ)) : LipR L (candRe L M ρ₀ h e l) :=
  (lipR_capM hL).neg.max ((lipR_capM hL).min (lipR_mcMin hL M _))

theorem lipR_candIm (hL : 0 ≤ L) (l : List (ℤ × ℤ × ℤ)) : LipR L (candIm L M ρ₀ h e l) :=
  (lipR_const hL 0).max ((lipR_capM hL).min (lipR_mcMin hL M _))

theorem abs_candRe_le (hL : 0 ≤ L) (hM : 0 ≤ M) (l : List (ℤ × ℤ × ℤ)) (z : ℂ) :
    |candRe L M ρ₀ h e l z| ≤ capM L M ρ₀ z := by
  have h0 := capM_nonneg (ρ₀ := ρ₀) hL hM z
  rw [abs_le, candRe]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem candIm_nonneg (l : List (ℤ × ℤ × ℤ)) (z : ℂ) : 0 ≤ candIm L M ρ₀ h e l z :=
  le_max_left _ _

theorem candIm_le (hL : 0 ≤ L) (hM : 0 ≤ M) (l : List (ℤ × ℤ × ℤ)) (z : ℂ) :
    candIm L M ρ₀ h e l z ≤ capM L M ρ₀ z :=
  max_le (capM_nonneg hL hM z) (min_le_left _ _)

theorem candidate_eq_zero (hL : 0 ≤ L) (hM : 0 ≤ M) (c : Code) {z : ℂ} (hz : ρ₀ ≤ ‖z‖) :
    candidate L M ρ₀ h e c z = 0 := by
  have h0 := capM_eq_zero (L := L) hM hz
  have h1 := abs_candRe_le (ρ₀ := ρ₀) (h := h) (e := e) hL hM c.1 z
  have h2 := candIm_le (ρ₀ := ρ₀) (h := h) (e := e) hL hM c.2 z
  have h3 := candIm_nonneg (L := L) (M := M) (ρ₀ := ρ₀) (h := h) (e := e) c.2 z
  rw [h0] at h1 h2
  apply Complex.ext
  · simp only [candidate, Complex.zero_re]; exact abs_nonpos_iff.mp h1
  · simp only [candidate, Complex.zero_im]; linarith

theorem norm_candidate_le (hL : 0 ≤ L) (hM : 0 ≤ M) (c : Code) (z : ℂ) :
    ‖candidate L M ρ₀ h e c z‖ ≤ 2 * M := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := (abs_candRe_le (ρ₀ := ρ₀) (h := h) (e := e) hL hM c.1 z).trans (capM_le z)
  have h2 := (candIm_le (ρ₀ := ρ₀) (h := h) (e := e) hL hM c.2 z).trans (capM_le z)
  simp only [candidate]
  rw [abs_of_nonneg (candIm_nonneg c.2 z)]
  linarith

theorem candidate_im_nonneg (c : Code) (z : ℂ) : 0 ≤ (candidate L M ρ₀ h e c z).im :=
  candIm_nonneg c.2 z

theorem lipschitzWith_candidate {L : ℝ≥0} (c : Code) :
    LipschitzWith (2 * L) (candidate L M ρ₀ h e c) :=
  lipschitzWith_mk (lipR_candRe L.coe_nonneg c.1) (lipR_candIm L.coe_nonneg c.2)

/-- **Every candidate is in the class** `Lip_c(D_ρ)` as soon as `ρ₀ < ρ`. -/
theorem isLipc_candidate {L : ℝ≥0} (hM : 0 ≤ M) {ρ : ℝ} (hρ : ρ₀ < ρ) (c : Code) :
    IsLipc ρ (candidate L M ρ₀ h e c) := by
  have hz : ∀ z, z ∉ closedBall (0 : ℂ) ρ₀ → candidate L M ρ₀ h e c z = 0 := fun z hz =>
    candidate_eq_zero L.coe_nonneg hM c (by simpa using (not_le.mp (by simpa using hz)).le)
  have hsupp : Function.support (candidate L M ρ₀ h e c) ⊆ closedBall (0 : ℂ) ρ₀ :=
    fun z hz' => by_contra fun hn => hz' (hz z hn)
  refine ⟨⟨2 * L, lipschitzWith_candidate c⟩, ?_, ?_⟩
  · exact HasCompactSupport.intro (isCompact_closedBall 0 ρ₀) hz
  · exact (closure_minimal hsupp isClosed_closedBall).trans (closedBall_subset_ball hρ)

end Candidates

/-! ### Section 4: every contrast of the class has a close code -/

section Approx

variable {ρ₀ : ℝ}

/-- A contrast vanishing off `D_{ρ₀}` with Lipschitz constant `L` is below `L (ρ₀ - |z|)⁺`. -/
theorem norm_le_of_isLipc {L : ℝ≥0} {η : ℂ → ℂ} (h : IsLipc ρ₀ η) (hL : LipschitzWith L η)
    (z : ℂ) : ‖η z‖ ≤ L * max 0 (ρ₀ - ‖z‖) := by
  rcases le_or_gt ρ₀ ‖z‖ with hz | hz
  · rw [h.eq_zero_of_notMem (by simpa using hz), norm_zero]; positivity
  · have hρ₀ : 0 < ρ₀ := lt_of_le_of_lt (norm_nonneg z) hz
    set w : ℂ := if z = 0 then (ρ₀ : ℂ) else z * ((ρ₀ / ‖z‖ : ℝ) : ℂ) with hw
    have hwn : ‖w‖ = ρ₀ ∧ ‖z - w‖ = ρ₀ - ‖z‖ := by
      by_cases hz0 : z = 0
      · simp [hw, hz0, abs_of_pos hρ₀]
      · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        simp only [hw, hz0, ↓reduceIte]
        constructor
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          field_simp
        · rw [show z - z * ((ρ₀ / ‖z‖ : ℝ) : ℂ) = z * ((1 - ρ₀ / ‖z‖ : ℝ) : ℂ) by
            push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (by rw [sub_nonpos, le_div_iff₀ hn]; linarith)]
          field_simp
          ring
    have hw0 : η w = 0 := h.eq_zero_of_notMem (by simp [hwn.1])
    have := hL.dist_le_mul z w
    rw [dist_eq_norm, dist_eq_norm, hw0, sub_zero, hwn.2] at this
    rwa [max_eq_right (by linarith)]

/-- The node list sampling `r` on the grid `[0, N]²` with value step `e`. -/
def sampleList (ρ₀ h e : ℝ) (N : ℕ) (r : ℂ → ℝ) : List (ℤ × ℤ × ℤ) :=
  ((List.range (N + 1)).product (List.range (N + 1))).map fun ij =>
    ((ij.1 : ℤ), (ij.2 : ℤ), ⌊r (gridPt ρ₀ h ij.1 ij.2) / e⌋)

theorem mem_toPts_sampleList {h e : ℝ} (he : 0 < e) {N : ℕ} {r : ℂ → ℝ} {pv : ℂ × ℝ}
    (hpv : pv ∈ toPts ρ₀ h e (sampleList ρ₀ h e N r)) :
    r pv.1 - e ≤ pv.2 ∧ pv.2 ≤ r pv.1 := by
  simp only [toPts, sampleList, List.map_map, List.mem_map] at hpv
  obtain ⟨ij, -, rfl⟩ := hpv
  simp only [Function.comp_apply]
  set q := r (gridPt ρ₀ h ij.1 ij.2) / e
  have h1 := Int.floor_le q
  have h2 := Int.lt_floor_add_one q
  have hq : r (gridPt ρ₀ h ij.1 ij.2) = e * q := by simp only [q]; field_simp
  constructor
  · rw [hq]; nlinarith
  · rw [hq]; nlinarith

/-- The node at the grid cell of `z`. -/
theorem exists_mem_toPts_sampleList {h e : ℝ} (hh : 0 < h) {r : ℂ → ℝ} {z : ℂ}
    (hz : ‖z‖ < ρ₀) :
    ∃ pv ∈ toPts ρ₀ h e (sampleList ρ₀ h e ⌈2 * ρ₀ / h⌉₊ r), ‖z - pv.1‖ ≤ 2 * h := by
  have hre := Complex.abs_re_le_norm z
  have him := Complex.abs_im_le_norm z
  rw [abs_le] at hre him
  set N := ⌈2 * ρ₀ / h⌉₊
  have hcell : ∀ x : ℝ, -ρ₀ < x → x < ρ₀ → ∃ i : ℕ, i < N + 1 ∧
      |x - (-ρ₀ + h * (i : ℤ))| ≤ h := by
    intro x h1 h2
    have hx : 0 ≤ (x + ρ₀) / h := div_nonneg (by linarith) hh.le
    refine ⟨⌊(x + ρ₀) / h⌋₊, ?_, ?_⟩
    · have : ⌊(x + ρ₀) / h⌋₊ ≤ N := by
        refine Nat.floor_le_of_le ((div_le_div_of_nonneg_right (by linarith : x + ρ₀ ≤ 2 * ρ₀)
          hh.le).trans ?_)
        exact Nat.le_ceil _
      omega
    · have f1 := Nat.floor_le hx
      have f2 := Nat.lt_floor_add_one ((x + ρ₀) / h)
      have e1 : h * ((x + ρ₀) / h) = x + ρ₀ := by field_simp
      push_cast
      rw [abs_le]
      constructor <;> nlinarith
  obtain ⟨i, hi, hi'⟩ := hcell z.re (by linarith) (by linarith)
  obtain ⟨j, hj, hj'⟩ := hcell z.im (by linarith) (by linarith)
  refine ⟨(gridPt ρ₀ h i j, e * (⌊r (gridPt ρ₀ h i j) / e⌋ : ℤ)), ?_, ?_⟩
  · simp only [toPts, sampleList, List.map_map, List.mem_map]
    refine ⟨(i, j), List.mem_product.mpr ⟨List.mem_range.mpr hi, List.mem_range.mpr hj⟩, ?_⟩
    rfl
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, gridPt]
    linarith

/-- **Sup-norm approximation of a real part:** for `r` `L`-Lipschitz with `|r| ≤ m ≤ M`, the
clamped interpolant of the samples is within `e + 4 L h` of `r` at every point of `D_{ρ₀}`. -/
theorem abs_mcMin_sub_le {L M h e : ℝ} (hh : 0 < h) (he : 0 < e) (hL : 0 ≤ L) {r : ℂ → ℝ}
    (hr : LipR L r) (hrM : ∀ z, |r z| ≤ M) {z : ℂ} (hz : ‖z‖ < ρ₀) :
    |mcMin L M (toPts ρ₀ h e (sampleList ρ₀ h e ⌈2 * ρ₀ / h⌉₊ r)) z - r z| ≤ e + 4 * L * h := by
  obtain ⟨pv, hpv, hd⟩ := exists_mem_toPts_sampleList (e := e) (r := r) hh hz
  have hv := mem_toPts_sampleList he hpv
  have hup := mcMin_le_of_mem (L := L) (B := M) hpv z
  have hlo := le_mcMin (B := M) (pts := toPts ρ₀ h e (sampleList ρ₀ h e ⌈2 * ρ₀ / h⌉₊ r)) hr
    (fun q hq => (mem_toPts_sampleList he hq).1)
    (by have := (abs_le.mp (hrM z)).2; linarith : r z - e ≤ M)
  have hrz := (abs_le.mp (hr pv.1 z)).2
  rw [norm_sub_rev] at hrz
  have hLd : L * ‖z - pv.1‖ ≤ L * (2 * h) := mul_le_mul_of_nonneg_left hd hL
  rw [abs_le]
  constructor <;> nlinarith

/-- **Every contrast of the class has a code within `2 (e + 4 L h)` in sup norm.** -/
theorem exists_code_norm_candidate_sub_le {L : ℝ≥0} {M : ℝ≥0} {h e : ℝ} (hh : 0 < h)
    (he : 0 < e) {η : ℂ → ℂ} (hη : IsLipc ρ₀ η) (hL : LipschitzWith L η)
    (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) :
    ∃ c : Code, ∀ z, ‖candidate L M ρ₀ h e c z - η z‖ ≤ 2 * (e + 4 * L * h) := by
  set N := ⌈2 * ρ₀ / h⌉₊
  refine ⟨(sampleList ρ₀ h e N fun z => (η z).re, sampleList ρ₀ h e N fun z => (η z).im),
    fun z => ?_⟩
  have hcap : ‖η z‖ ≤ capM L M ρ₀ z := le_min (hM z) (norm_le_of_isLipc hη hL z)
  have hre : |(η z).re| ≤ capM L M ρ₀ z := (Complex.abs_re_le_norm _).trans hcap
  have him : (η z).im ≤ capM L M ρ₀ z :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hcap)
  rcases le_or_gt ρ₀ ‖z‖ with hz | hz
  · rw [candidate_eq_zero L.coe_nonneg M.coe_nonneg _ hz,
      hη.eq_zero_of_notMem (by simpa using hz), sub_zero,
      norm_zero]
    positivity
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, candidate]
  have hrM : ∀ w, |(η w).re| ≤ (M : ℝ) := fun w => (Complex.abs_re_le_norm _).trans (hM w)
  have hiM : ∀ w, |(η w).im| ≤ (M : ℝ) := fun w => (Complex.abs_im_le_norm _).trans (hM w)
  have e1 : |candRe L M ρ₀ h e (sampleList ρ₀ h e N fun z => (η z).re) z - (η z).re| ≤
      e + 4 * L * h :=
    (abs_clampS_sub_le (abs_le.mp hre).1 (abs_le.mp hre).2).trans
      (abs_mcMin_sub_le hh he L.coe_nonneg (lipR_re_comp hL) hrM hz)
  have e2 : |candIm L M ρ₀ h e (sampleList ρ₀ h e N fun z => (η z).im) z - (η z).im| ≤
      e + 4 * L * h :=
    (abs_clampP_sub_le (hp z) him).trans
      (abs_mcMin_sub_le hh he L.coe_nonneg (lipR_im_comp hL) hiM hz)
  linarith

end Approx


/-! ### Section 5: the far field is Lipschitz in the contrast -/

section Forward

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ closedBall (0 : R2) R)

/-- `V_k` is additive in the contrast (kernel level). -/
theorem lsKernel2D_sub (η₁ η₂ : Lp ℂ 2 (volX X)) :
    lsKernel2D hk hX hXsub (η₁ - η₂) = lsKernel2D hk hX hXsub η₁ - lsKernel2D hk hX hXsub η₂ := by
  apply Lp.ext
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := volX X) (ν := volX X)).ae
    (Lp.coeFn_sub η₁ η₂)
  filter_upwards [(memLp_lsKernelFun hk hX hXsub (η₁ - η₂)).coeFn_toLp,
    Lp.coeFn_sub (lsKernel2D hk hX hXsub η₁) (lsKernel2D hk hX hXsub η₂),
    (memLp_lsKernelFun hk hX hXsub η₁).coeFn_toLp,
    (memLp_lsKernelFun hk hX hXsub η₂).coeFn_toLp, hsnd] with p h1 h2 h3 h4 h5
  change ((memLp_lsKernelFun hk hX hXsub (η₁ - η₂)).toLp _ : R2 × R2 → ℂ) p = _
  rw [h1, h2, Pi.sub_apply]
  change _ = ((memLp_lsKernelFun hk hX hXsub η₁).toLp _ : R2 × R2 → ℂ) p -
    ((memLp_lsKernelFun hk hX hXsub η₂).toLp _ : R2 × R2 → ℂ) p
  rw [h3, h4]
  simp only [lsKernelFun, h5, Pi.sub_apply]
  ring

/-- `V_k (η₁ - η₂) = V_k η₁ - V_k η₂`. -/
theorem lsOp2D_sub (η₁ η₂ : Lp ℂ 2 (volX X)) :
    lsOp2D hk hX hXsub (η₁ - η₂) = lsOp2D hk hX hXsub η₁ - lsOp2D hk hX hXsub η₂ := by
  rw [lsOp2D, lsKernel2D_sub, map_sub, lsOp2D, lsOp2D]

/-- `‖f‖² = (∫⁻ ‖f‖ₑ²).toReal` on `L²`. -/
theorem norm_sq_eq_toReal_lintegral {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (f : Lp ℂ 2 ν) : ‖f‖ ^ 2 = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ν).toReal := by
  rw [← LippmannSchwingerFredholm2D.eLpNorm_two_rpow_eq (Lp.aestronglyMeasurable f), Lp.norm_def,
    ENNReal.rpow_two, ENNReal.toReal_pow]

/-- The squared Hilbert–Schmidt constant `k⁴ · sup_{|y| ≤ R} ∫_X |Φ_k(x - y)|² dx`. -/
def opSqConst (k R : ℝ) : ℝ := (‖((k ^ 2 : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) * greenL2Mass k R).toReal

theorem opSqConst_nonneg (k R : ℝ) : 0 ≤ opSqConst k R := ENNReal.toReal_nonneg

include hk in
/-- **Hilbert–Schmidt bound for the contrast:** `‖V_k ζ‖ ≤ √(opSqConst) ‖ζ‖`. -/
theorem norm_lsOp2D_le_sqrt (ζ : Lp ℂ 2 (volX X)) :
    ‖lsOp2D hk hX hXsub ζ‖ ≤ Real.sqrt (opSqConst k R) * ‖ζ‖ := by
  refine (norm_lsOp2D_le hk hX hXsub ζ).trans ?_
  have hfin : ‖((k ^ 2 : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) * greenL2Mass k R ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)
      (greenL2Mass_lt_top hk R).ne
  have hsq : ‖lsKernel2D hk hX hXsub ζ‖ ^ 2 ≤ opSqConst k R * ‖ζ‖ ^ 2 := by
    rw [norm_sq_eq_toReal_lintegral, norm_sq_eq_toReal_lintegral, opSqConst,
      ← ENNReal.toReal_mul]
    have hcongr : ∫⁻ p, ‖(lsKernel2D hk hX hXsub ζ : R2 × R2 → ℂ) p‖ₑ ^ (2 : ℝ)
        ∂(volX X).prod (volX X) =
        ∫⁻ p, ‖lsKernelFun k ζ p‖ₑ ^ (2 : ℝ) ∂(volX X).prod (volX X) :=
      lintegral_congr_ae ((memLp_lsKernelFun hk hX hXsub ζ).coeFn_toLp.mono fun p hp => by
        simp only; rw [show (lsKernel2D hk hX hXsub ζ : R2 × R2 → ℂ) p = _ from hp])
    rw [hcongr]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ?_) (lintegral_lsKernelFun_le hk hX hXsub ζ)
    rw [← LippmannSchwingerFredholm2D.eLpNorm_two_rpow_eq (Lp.aestronglyMeasurable ζ)]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (Lp.eLpNorm_ne_top ζ)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (opSqConst_nonneg k R),
    Real.sqrt_sq (norm_nonneg _)] at h

/-- `‖ψ_{θ'}(η₁) - ψ_{θ'}(η₂)‖ ≤ |c_k| k² ‖η₁ - η₂‖`. -/
theorem norm_obsVec_sub_le (η₁ η₂ : Lp ℂ 2 (volX X)) (θ' : R2) :
    ‖obsVec k η₁ θ' - obsVec k η₂ θ'‖ ≤ ‖farFieldCoeff2D k‖ * k ^ 2 * ‖η₁ - η₂‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (obsVec k η₁ θ') (obsVec k η₂ θ'),
    (memLp_obsVec k η₁ θ').coeFn_toLp, (memLp_obsVec k η₂ θ').coeFn_toLp,
    Lp.coeFn_sub η₁ η₂] with y h1 h2 h3 h4
  rw [h1, Pi.sub_apply]
  change ‖((memLp_obsVec k η₁ θ').toLp _ : R2 → ℂ) y -
    ((memLp_obsVec k η₂ θ').toLp _ : R2 → ℂ) y‖ ≤ _
  rw [h2, h3, h4, Pi.sub_apply, ← mul_sub, ← map_sub, norm_mul, RCLike.norm_conj,
    RCLike.norm_conj, norm_obsWeight]

/-- The forward constant `|c_k| k² (Λ V) (1 + V M Λ √(opSqConst))`, `V = |X|^{1/2}`,
`Λ = explicitResolventBound2D k hR M`. -/
def fwdConst (k : ℝ) {R : ℝ} (hR : 0 < R) (X : Set R2) (M : ℝ) : ℝ :=
  ‖farFieldCoeff2D k‖ * k ^ 2 *
    (explicitResolventBound2D k hR M * (volume X).toReal ^ (1 / 2 : ℝ)) *
    (1 + (volume X).toReal ^ (1 / 2 : ℝ) * M * explicitResolventBound2D k hR M *
      Real.sqrt (opSqConst k R))

include hk in
theorem fwdConst_nonneg (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) : 0 ≤ fwdConst k hR X M := by
  have hΛ := (explicitResolventBound2D_pos hR hk hM).le
  have hV := Real.rpow_nonneg (ENNReal.toReal_nonneg (a := volume X)) (1 / 2 : ℝ)
  unfold fwdConst
  have : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) * M * explicitResolventBound2D k hR M *
      Real.sqrt (opSqConst k R) := by positivity
  positivity

include hk hX hXsub in
/-- **The far field is Lipschitz in the contrast.** For passive `η₁, η₂ ∈ L²(X)` with
`|ηⱼ| ≤ M` a.e., `|A_{η₁}(θ; θ') - A_{η₂}(θ; θ')| ≤ fwdConst · ‖η₁ - η₂‖_{L²(X)}` for every
`θ, θ'` (resolvent identity `u₁ - u₂ = (1 - V₁)⁻¹ (V₁ - V₂) u₂`). -/
theorem norm_ffData_sub_le_fwd (hR : 0 < R) (η₁ η₂ : Lp ℂ 2 (volX X)) {M : ℝ} (hM : 0 ≤ M)
    (hB₁ : ∀ᵐ y ∂volX X, ‖(η₁ : R2 → ℂ) y‖ ≤ M) (hB₂ : ∀ᵐ y ∂volX X, ‖(η₂ : R2 → ℂ) y‖ ≤ M)
    (hp₁ : ∀ᵐ y ∂volX X, 0 ≤ ((η₁ : R2 → ℂ) y).im)
    (hp₂ : ∀ᵐ y ∂volX X, 0 ≤ ((η₂ : R2 → ℂ) y).im) (θ θ' : R2) :
    ‖ffData hk hX hXsub η₁ θ θ' - ffData hk hX hXsub η₂ θ θ'‖ ≤
      fwdConst k hR X M * ‖η₁ - η₂‖ := by
  set u₀ := incidentPlaneWave2D hXsub k θ with hu₀def
  set T₁ := lsOp2D hk hX hXsub η₁ with hT₁
  set T₂ := lsOp2D hk hX hXsub η₂ with hT₂
  set u₁ := totalField2D hk hX hXsub η₁ u₀ with hu₁def
  set u₂ := totalField2D hk hX hXsub η₂ u₀ with hu₂def
  set Λ := explicitResolventBound2D k hR M with hΛdef
  set V := (volume X).toReal ^ (1 / 2 : ℝ) with hVdef
  set c := ‖farFieldCoeff2D k‖ * k ^ 2 with hcdef
  set S := Real.sqrt (opSqConst k R) with hSdef
  have hΛ0 : 0 ≤ Λ := (explicitResolventBound2D_pos hR hk hM).le
  have hV0 : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hc0 : 0 ≤ c := by positivity
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hU₁ := PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive hk hX hXsub hR.le η₁ hB₁ hp₁
  have hU₂ := PassiveNonResonance2D.isUnit_one_sub_lsOp2D_of_passive hk hX hXsub hR.le η₂ hB₂ hp₂
  have hR₁ : ‖Ring.inverse (1 - T₁)‖ ≤ Λ :=
    norm_lsResolvent2D_le_explicit hk hX hXsub hR η₁ hM hB₁ hp₁
  have hR₂ : ‖Ring.inverse (1 - T₂)‖ ≤ Λ :=
    norm_lsResolvent2D_le_explicit hk hX hXsub hR η₂ hM hB₂ hp₂
  have hu₀ : ‖u₀‖ ≤ V := norm_incidentPlaneWave2D_le hXsub θ
  have hu₁ : ‖u₁‖ ≤ Λ * V :=
    (norm_totalField2D_le hk hX hXsub η₁ u₀).trans (mul_le_mul hR₁ hu₀ (norm_nonneg _) hΛ0)
  have hu₂ : ‖u₂‖ ≤ Λ * V :=
    (norm_totalField2D_le hk hX hXsub η₂ u₀).trans (mul_le_mul hR₂ hu₀ (norm_nonneg _) hΛ0)
  -- the resolvent identity
  have a₁ : u₁ - T₁ u₁ = u₀ := sub_eq_of_eq_add (totalField2D_eq hk hX hXsub η₁ hU₁ u₀)
  have a₂ : u₂ - T₂ u₂ = u₀ := sub_eq_of_eq_add (totalField2D_eq hk hX hXsub η₂ hU₂ u₀)
  have hd : (1 - T₁) (u₁ - u₂) = (T₁ - T₂) u₂ := by
    change (u₁ - u₂) - T₁ (u₁ - u₂) = T₁ u₂ - T₂ u₂
    rw [map_sub]
    calc u₁ - u₂ - (T₁ u₁ - T₁ u₂) = (u₁ - T₁ u₁) - (u₂ - T₂ u₂) + (T₁ u₂ - T₂ u₂) := by abel
      _ = T₁ u₂ - T₂ u₂ := by rw [a₁, a₂]; abel
  have hdiff : u₁ - u₂ = Ring.inverse (1 - T₁) ((T₁ - T₂) u₂) := by
    rw [← hd]
    have h := congrArg (fun F : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X) => F (u₁ - u₂))
      (Ring.inverse_mul_cancel _ hU₁)
    simpa only [mul_apply_eq_comp, one_apply_eq_self, ContinuousLinearMap.comp_apply] using h.symm
  have hTd : ‖(T₁ - T₂) u₂‖ ≤ S * ‖η₁ - η₂‖ * ‖u₂‖ := by
    rw [hT₁, hT₂, ← lsOp2D_sub]
    exact ((lsOp2D hk hX hXsub (η₁ - η₂)).le_opNorm u₂).trans
      (mul_le_mul_of_nonneg_right (norm_lsOp2D_le_sqrt hk hX hXsub _) (norm_nonneg _))
  have hud : ‖u₁ - u₂‖ ≤ Λ * (S * ‖η₁ - η₂‖ * (Λ * V)) := by
    rw [hdiff]
    refine ((Ring.inverse (1 - T₁)).le_opNorm _).trans (mul_le_mul hR₁ ?_ (norm_nonneg _) hΛ0)
    exact hTd.trans (mul_le_mul_of_nonneg_left hu₂ (by positivity))
  -- the far fields as pairings
  have hψ : ‖obsVec k η₁ θ' - obsVec k η₂ θ'‖ ≤ c * ‖η₁ - η₂‖ := norm_obsVec_sub_le η₁ η₂ θ'
  have hη₂ : ‖η₂‖ ≤ V * M := norm_le_of_ae_bound_volX' hXsub hM hB₂
  have hψ₂ : ‖obsVec k η₂ θ'‖ ≤ c * (V * M) :=
    (norm_obsVec_le k η₂ θ').trans (mul_le_mul_of_nonneg_left hη₂ hc0)
  have hsplit : ffData hk hX hXsub η₁ θ θ' - ffData hk hX hXsub η₂ θ θ' =
      inner ℂ (obsVec k η₁ θ' - obsVec k η₂ θ') u₁ + inner ℂ (obsVec k η₂ θ') (u₁ - u₂) := by
    rw [ffData, ffData, lsFarField2D_eq_inner hX, lsFarField2D_eq_inner hX, inner_sub_left,
      inner_sub_right]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖inner ℂ (obsVec k η₁ θ' - obsVec k η₂ θ') u₁‖ ≤ c * ‖η₁ - η₂‖ * (Λ * V) :=
    (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul hψ hu₁ (norm_nonneg _) (by positivity))
  have t2 : ‖inner ℂ (obsVec k η₂ θ') (u₁ - u₂)‖ ≤
      c * (V * M) * (Λ * (S * ‖η₁ - η₂‖ * (Λ * V))) :=
    (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul hψ₂ hud (norm_nonneg _) (by positivity))
  refine (add_le_add t1 t2).trans (le_of_eq ?_)
  rw [fwdConst]
  ring

end Forward

/-! ### Section 6: the forward bound for contrasts on `ℂ` -/

section ForwardC

variable {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)

/-- `‖η₁ - η₂‖_{L²(D_ρ)} ≤ |D_ρ|^{1/2} sup |η₁ - η₂|`. -/
theorem norm_contrastLp_sub_le {η₁ η₂ : ℂ → ℂ} (h₁ : IsBddc ρ η₁) (h₂ : IsBddc ρ η₂) {D : ℝ}
    (hD : 0 ≤ D) (hd : ∀ z, ‖η₁ z - η₂ z‖ ≤ D) :
    ‖contrastLp ρ η₁ - contrastLp ρ η₂‖ ≤ (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) * D := by
  refine norm_le_of_ae_bound_volX' (ballX_subset ρ) hD ?_
  filter_upwards [Lp.coeFn_sub (contrastLp ρ η₁) (contrastLp ρ η₂),
    contrastLp_ae_eq_of_isBddc h₁, contrastLp_ae_eq_of_isBddc h₂] with y a b c
  rw [a, Pi.sub_apply, b, c]
  exact hd _

include hk in
/-- **Forward bound for contrasts on `ℂ`:** for bounded passive `η₁, η₂` with `|ηⱼ| ≤ M` and
`|η₁ - η₂| ≤ D`, the far fields differ by at most `fwdConst · |D_ρ|^{1/2} D` on `ℝ² × ℝ²`. -/
theorem norm_ffData2D_sub_le_fwd {η₁ η₂ : ℂ → ℂ} (h₁ : IsBddc ρ η₁) (h₂ : IsBddc ρ η₂)
    (M : ℝ≥0) (hM₁ : ∀ z, ‖η₁ z‖ ≤ M) (hM₂ : ∀ z, ‖η₂ z‖ ≤ M) (hp₁ : ∀ z, 0 ≤ (η₁ z).im)
    (hp₂ : ∀ z, 0 ≤ (η₂ z).im) {D : ℝ} (hD : 0 ≤ D) (hd : ∀ z, ‖η₁ z - η₂ z‖ ≤ D)
    (θ θ' : R2) :
    ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤
      fwdConst k hρ (ballX ρ) M * ((volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) * D) :=
  (norm_ffData_sub_le_fwd hk (measurableSet_ballX ρ) (ballX_subset ρ) hρ _ _ M.2
    (contrastLp_bdd_of_isBddc h₁ hM₁) (contrastLp_bdd_of_isBddc h₂ hM₂)
    (contrastLp_passive_of_isBddc h₁ hp₁) (contrastLp_passive_of_isBddc h₂ hp₂) θ θ').trans
    (mul_le_mul_of_nonneg_left (norm_contrastLp_sub_le h₁ h₂ hD hd)
      (fwdConst_nonneg hk hρ M.2))

end ForwardC

/-! ### Section 7: the enumerated family stays in the class -/

section Family

variable {ρ ρ₀ h e : ℝ} {L M : ℝ≥0}

theorem isLipc_zero (ρ : ℝ) : IsLipc ρ fun _ : ℂ => (0 : ℂ) :=
  ⟨⟨0, LipschitzWith.const 0⟩, HasCompactSupport.zero, by simp [tsupport]⟩

theorem isLipc_candOfNat (hρ : ρ₀ < ρ) (n : ℕ) : IsLipc ρ (candOfNat L M ρ₀ h e n) := by
  rw [candOfNat]
  cases Encodable.decode (α := Code) n with
  | none => exact isLipc_zero ρ
  | some c => exact isLipc_candidate M.coe_nonneg hρ c

theorem lipschitzWith_candOfNat (n : ℕ) :
    LipschitzWith (2 * L) (candOfNat L M ρ₀ h e n) := by
  rw [candOfNat]
  cases Encodable.decode (α := Code) n with
  | none => exact LipschitzWith.const' (0 : ℂ)
  | some c => exact lipschitzWith_candidate c

theorem norm_candOfNat_le (n : ℕ) (z : ℂ) :
    ‖candOfNat L M ρ₀ h e n z‖ ≤ ((2 * M : ℝ≥0) : ℝ) := by
  push_cast
  rw [candOfNat]
  cases Encodable.decode (α := Code) n with
  | none => simp only [norm_zero]; positivity
  | some c => exact norm_candidate_le L.coe_nonneg M.coe_nonneg c z

theorem candOfNat_im_nonneg (n : ℕ) (z : ℂ) : 0 ≤ (candOfNat L M ρ₀ h e n z).im := by
  rw [candOfNat]
  cases Encodable.decode (α := Code) n with
  | none => simp
  | some c => exact candidate_im_nonneg c z

end Family

/-! ### Section 8: the reconstruction map and its rate -/

section Recon

variable {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)

/-- The sup-norm forward constant at bound `2M`: `fwdConst · |D_ρ|^{1/2}`. -/
def fwdSup (M : ℝ≥0) : ℝ :=
  fwdConst k hρ (ballX ρ) ((2 * M : ℝ≥0) : ℝ) * (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ)

/-- The net step `s(δ) = δ / (4 (fwdSup + 1))`. -/
def netStep (M : ℝ≥0) (δ : ℝ) : ℝ := δ / (4 * (fwdSup hρ (k := k) M + 1))

/-- The grid width `h(δ) = s(δ) / (4 (L + 1))`. -/
def netH (L M : ℝ≥0) (δ : ℝ) : ℝ := netStep hρ (k := k) M δ / (4 * (L + 1))

/-- `A` fits the far field of `f` within `τ` on `S¹ × S¹`. -/
def FitsAll (ρ : ℝ) (A : R2 → R2 → ℂ) (τ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → ‖ffData2D hk ρ f θ θ' - A θ θ'‖ ≤ τ

/-- `A` fits the far field of `f` within `τ` on the arcs `{|θ - p| < ε} × {|θ' - p'| < ε'}`. -/
def FitsArcs (ρ : ℝ) (p p' : R2) (ε ε' : ℝ) (A : R2 → R2 → ℂ) (τ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
    ‖ffData2D hk ρ f θ θ' - A θ θ'‖ ≤ τ

/-- The candidate family at noise level `δ`. -/
def netCand (ρ₀ : ℝ) (L M : ℝ≥0) (δ : ℝ) (n : ℕ) : ℂ → ℂ :=
  candOfNat L M ρ₀ (netH hρ (k := k) L M δ) (netStep hρ (k := k) M δ) n

open Classical in
/-- **The 2D data-only reconstruction** from full-aperture data `A` at noise level `δ`: the
candidate of the first index whose far field is within `2δ` of `A` on `S¹ × S¹` (`0` if none). -/
def recon2D (ρ₀ : ℝ) (L M : ℝ≥0) (δ : ℝ) (A : R2 → R2 → ℂ) : ℂ → ℂ :=
  if hex : ∃ n, FitsAll hk ρ A (2 * δ) (netCand (k := k) hρ ρ₀ L M δ n) then
    netCand (k := k) hρ ρ₀ L M δ (Nat.find hex) else fun _ => 0

open Classical in
/-- **The 2D data-only reconstruction from two open arcs** `{|θ - p| < ε} × {|θ' - p'| < ε'}`. -/
def recon2DArcs (ρ₀ : ℝ) (L M : ℝ≥0) (p p' : R2) (ε ε' δ : ℝ) (A : R2 → R2 → ℂ) : ℂ → ℂ :=
  if hex : ∃ n, FitsArcs hk ρ p p' ε ε' A (2 * δ) (netCand (k := k) hρ ρ₀ L M δ n) then
    netCand (k := k) hρ ρ₀ L M δ (Nat.find hex) else fun _ => 0

include hk in
theorem fwdSup_nonneg (M : ℝ≥0) : 0 ≤ fwdSup hρ (k := k) M := by
  have := fwdConst_nonneg hk hρ (X := ballX ρ) (M := ((2 * M : ℝ≥0) : ℝ)) (by positivity)
  unfold fwdSup; positivity

include hk in
theorem netStep_pos (M : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) : 0 < netStep hρ (k := k) M δ := by
  have := fwdSup_nonneg hk hρ M
  unfold netStep; positivity

include hk in
theorem netH_pos (L M : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) : 0 < netH hρ (k := k) L M δ := by
  have := netStep_pos hk hρ M hδ
  unfold netH; positivity

include hk in
/-- The net error `2 (s + 4 L h)` is at most `4 s`. -/
theorem net_err_le (L M : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    2 * (netStep hρ (k := k) M δ + 4 * L * netH hρ (k := k) L M δ) ≤
      4 * netStep hρ (k := k) M δ := by
  have hs := netStep_pos hk hρ M hδ
  have hL := L.2
  have h1 : 4 * (L : ℝ) * netH hρ (k := k) L M δ ≤ netStep hρ (k := k) M δ := by
    rw [netH, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

include hk in
/-- `fwdSup · 4 s(δ) ≤ δ`. -/
theorem fwdSup_mul_netStep_le (M : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    fwdSup hρ (k := k) M * (4 * netStep hρ (k := k) M δ) ≤ δ := by
  have hf := fwdSup_nonneg hk hρ M
  rw [netStep, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

variable {ρ₀ : ℝ}

/-- **Some index fits:** for `η` in the class, data within `δ` of its far field on a set `P` of
direction pairs are within `2δ` of the far field of one enumerated candidate on `P`. -/
theorem exists_netCand_fits (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {η : ℂ → ℂ} (hη : IsLipc ρ₀ η)
    (hL : LipschitzWith L η) (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) {δ : ℝ}
    (hδ : 0 < δ) (P : R2 → R2 → Prop) {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ', P θ θ' → ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ∃ n, ∀ θ θ', P θ θ' →
      ‖ffData2D hk ρ (netCand (k := k) hρ ρ₀ L M δ n) θ θ' - A θ θ'‖ ≤ 2 * δ := by
  set s := netStep hρ (k := k) M δ
  set hh := netH hρ (k := k) L M δ
  obtain ⟨c, hc⟩ := exists_code_norm_candidate_sub_le (netH_pos hk hρ L M hδ)
    (netStep_pos hk hρ M hδ) hη hL hM hp
  refine ⟨Encodable.encode c, fun θ θ' hP => ?_⟩
  have hηρ : IsLipc ρ η :=
    ⟨hη.lipschitz, hη.hasCompactSupport, hη.tsupport_subset.trans (ball_subset_ball hρ₀.le)⟩
  have hcand : netCand (k := k) hρ ρ₀ L M δ (Encodable.encode c) =
      candidate L M ρ₀ hh s c := candOfNat_encode _ _ _ _ _ c
  have hM2 : ∀ z, ‖η z‖ ≤ ((2 * M : ℝ≥0) : ℝ) := fun z => by
    have := hM z; push_cast; linarith [M.2]
  have hfwd := norm_ffData2D_sub_le_fwd hk hρ
    (isBddc_of_isLipc (isLipc_candOfNat (L := L) (M := M) (h := hh) (e := s) hρ₀
      (Encodable.encode c)))
    (isBddc_of_isLipc hηρ) (2 * M) (norm_candOfNat_le _) hM2 (candOfNat_im_nonneg _) hp
    (by have := netStep_pos hk hρ M hδ; linarith : (0 : ℝ) ≤ 4 * s)
    (fun z => by
      rw [candOfNat_encode]
      exact (hc z).trans (net_err_le hk hρ L M hδ)) θ θ'
  have h2 : fwdConst k hρ (ballX ρ) ((2 * M : ℝ≥0) : ℝ) *
      ((volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) * (4 * s)) ≤ δ := by
    have := fwdSup_mul_netStep_le hk hρ M hδ
    rw [fwdSup] at this
    linarith
  have h3 := hA θ θ' hP
  calc ‖ffData2D hk ρ (netCand (k := k) hρ ρ₀ L M δ (Encodable.encode c)) θ θ' - A θ θ'‖
      ≤ ‖ffData2D hk ρ (netCand (k := k) hρ ρ₀ L M δ (Encodable.encode c)) θ θ' -
          ffData2D hk ρ η θ θ'‖ + ‖A θ θ' - ffData2D hk ρ η θ θ'‖ := by
        rw [norm_sub_rev (A θ θ')]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ + δ := add_le_add (hfwd.trans h2) h3
    _ = 2 * δ := by ring

/-- The reconstruction is one of the enumerated candidates (or `0`), whose far field is within
`2δ` of the data whenever some candidate is. -/
theorem recon2D_spec (L M : ℝ≥0) (δ : ℝ) (A : R2 → R2 → ℂ)
    (hex : ∃ n, FitsAll hk ρ A (2 * δ) (netCand (k := k) hρ ρ₀ L M δ n)) :
    ∃ n, recon2D hk hρ ρ₀ L M δ A = netCand (k := k) hρ ρ₀ L M δ n ∧
      FitsAll hk ρ A (2 * δ) (netCand (k := k) hρ ρ₀ L M δ n) := by
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  unfold recon2D
  simp only [hex, ↓reduceDIte]

theorem recon2DArcs_spec (L M : ℝ≥0) (p p' : R2) (ε ε' δ : ℝ) (A : R2 → R2 → ℂ)
    (hex : ∃ n, FitsArcs hk ρ p p' ε ε' A (2 * δ) (netCand (k := k) hρ ρ₀ L M δ n)) :
    ∃ n, recon2DArcs hk hρ ρ₀ L M p p' ε ε' δ A = netCand (k := k) hρ ρ₀ L M δ n ∧
      FitsArcs hk ρ p p' ε ε' A (2 * δ) (netCand (k := k) hρ ρ₀ L M δ n) := by
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  unfold recon2DArcs
  simp only [hex, ↓reduceDIte]

/-- **2D data-only noisy reconstruction (full aperture), headline.** Let `0 < ρ₀ < ρ`, and let
`η` be Lipschitz `L`, `|η| ≤ M`, passive, compactly supported in `D_{ρ₀}`. If the measured data
`A` are within `δ > 0` of the far field of `η` on `S¹ × S¹` and `3δ ≤ explicitNoiseLevel2D (2M)`,
then `∫ |recon2D δ A - η|² ≤ explicitStabilityConst2D (2L) (2M) · (log (1/(3δ)))^{-1/22}`. -/
theorem integral_norm_sq_recon2D_sub_le (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {η : ℂ → ℂ}
    (hη : IsLipc ρ₀ η) (hL : LipschitzWith L η) (hM : ∀ z, ‖η z‖ ≤ M)
    (hp : ∀ z, 0 ≤ (η z).im) {δ : ℝ} (hδ : 0 < δ)
    (hlevel : 3 * δ ≤ explicitNoiseLevel2D hk hρ (2 * M)) {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ∫ z, ‖recon2D hk hρ ρ₀ L M δ A z - η z‖ ^ 2 ≤
      explicitStabilityConst2D hk hρ (2 * L) (2 * M) * (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := exists_netCand_fits hk hρ hρ₀ L M hη hL hM hp hδ
    (fun θ θ' => ‖θ‖ = 1 ∧ ‖θ'‖ = 1) (A := A) fun θ θ' hP => hA θ θ' hP.1 hP.2
  obtain ⟨n, hrec, hfit⟩ := recon2D_spec hk hρ (ρ₀ := ρ₀) L M δ A
    ⟨n₀, fun θ θ' hθ hθ' => hn₀ θ θ' ⟨hθ, hθ'⟩⟩
  have hηρ : IsLipc ρ η :=
    ⟨hη.lipschitz, hη.hasCompactSupport, hη.tsupport_subset.trans (ball_subset_ball hρ₀.le)⟩
  have hM2 : ∀ z, ‖η z‖ ≤ ((2 * M : ℝ≥0) : ℝ) := fun z => by
    have := hM z; push_cast; linarith [M.2]
  rw [hrec]
  refine integral_norm_sq_sub_le_log_rate_explicit_const hk hρ (2 * L) (2 * M) _ η
    (isLipc_candOfNat hρ₀ n) hηρ (lipschitzWith_candOfNat n)
    (hL.weaken (by have := L.2; exact le_mul_of_one_le_left this (by norm_num)))
    (norm_candOfNat_le n) hM2 (candOfNat_im_nonneg n) hp (3 * δ) (by positivity) hlevel
    fun θ θ' hθ hθ' => ?_
  change ‖ffData2D hk ρ (netCand (k := k) hρ ρ₀ L M δ n) θ θ' - ffData2D hk ρ η θ θ'‖ ≤ 3 * δ
  calc ‖ffData2D hk ρ (netCand (k := k) hρ ρ₀ L M δ n) θ θ' - ffData2D hk ρ η θ θ'‖
      ≤ ‖ffData2D hk ρ (netCand (k := k) hρ ρ₀ L M δ n) θ θ' - A θ θ'‖ +
          ‖A θ θ' - ffData2D hk ρ η θ θ'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * δ + δ := add_le_add (hfit θ θ' hθ hθ') (hA θ θ' hθ hθ')
    _ = 3 * δ := by ring

/-- **2D data-only noisy reconstruction from two open arcs, headline.** As
`integral_norm_sq_recon2D_sub_le`, with data known only for `θ` in `{|θ - p| < ε}` and `θ'` in
`{|θ' - p'| < ε'}`, `3δ ≤ arcNoiseLevel2D (2M) ε ε'`, and constant `arcStabilityConst2D`. -/
theorem integral_norm_sq_recon2DArcs_sub_le (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {η : ℂ → ℂ}
    (hη : IsLipc ρ₀ η) (hL : LipschitzWith L η) (hM : ∀ z, ‖η z‖ ≤ M)
    (hp : ∀ z, 0 ≤ (η z).im) {p p' : R2} (hpn : ‖p‖ = 1) (hpn' : ‖p'‖ = 1) {ε ε' δ : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ)
    (hlevel : 3 * δ ≤ arcNoiseLevel2D hk hρ (2 * M) ε ε') {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ∫ z, ‖recon2DArcs hk hρ ρ₀ L M p p' ε ε' δ A z - η z‖ ^ 2 ≤
      arcStabilityConst2D hk hρ (2 * L) (2 * M) ε ε' * (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  obtain ⟨n₀, hn₀⟩ := exists_netCand_fits hk hρ hρ₀ L M hη hL hM hp hδ
    (fun θ θ' => ‖θ‖ = 1 ∧ ‖θ'‖ = 1 ∧ dist θ p < ε ∧ dist θ' p' < ε') (A := A)
    fun θ θ' hP => hA θ θ' hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  obtain ⟨n, hrec, hfit⟩ := recon2DArcs_spec hk hρ (ρ₀ := ρ₀) L M p p' ε ε' δ A
    ⟨n₀, fun θ θ' hθ hθ' h1 h2 => hn₀ θ θ' ⟨hθ, hθ', h1, h2⟩⟩
  have hηρ : IsLipc ρ η :=
    ⟨hη.lipschitz, hη.hasCompactSupport, hη.tsupport_subset.trans (ball_subset_ball hρ₀.le)⟩
  have hM2 : ∀ z, ‖η z‖ ≤ ((2 * M : ℝ≥0) : ℝ) := fun z => by
    have := hM z; push_cast; linarith [M.2]
  rw [hrec]
  refine integral_norm_sq_sub_le_log_of_arcs hk hρ (2 * L) (2 * M)
    (isLipc_candOfNat hρ₀ n) hηρ (lipschitzWith_candOfNat n)
    (hL.weaken (by have := L.2; exact le_mul_of_one_le_left this (by norm_num)))
    (norm_candOfNat_le n) hM2 (candOfNat_im_nonneg n) hp hpn hpn' hε hε' (by positivity) hlevel
    fun θ θ' hθ hθ' h1 h2 => ?_
  change ‖ffData2D hk ρ (netCand (k := k) hρ ρ₀ L M δ n) θ θ' - ffData2D hk ρ η θ θ'‖ ≤ 3 * δ
  calc ‖ffData2D hk ρ (netCand (k := k) hρ ρ₀ L M δ n) θ θ' - ffData2D hk ρ η θ θ'‖
      ≤ ‖ffData2D hk ρ (netCand (k := k) hρ ρ₀ L M δ n) θ θ' - A θ θ'‖ +
          ‖A θ θ' - ffData2D hk ρ η θ θ'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * δ + δ := add_le_add (hfit θ θ' hθ hθ' h1 h2) (hA θ θ' hθ hθ' h1 h2)
    _ = 3 * δ := by ring

end Recon

/-! ### Section 9: the rate tends to zero; the error in `L²(D_ρ)` -/

section Rate

/-- **The rate tends to `0`:** `C (log (1/(3δ)))^{-1/22} → 0` as `δ → 0⁺`. -/
theorem tendsto_reconRate (C : ℝ) :
    Tendsto (fun δ : ℝ => C * (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun δ : ℝ => (3 * δ)⁻¹) (𝓝[>] 0) atTop := by
    have := tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 3⁻¹)
    refine this.congr fun δ => ?_
    rw [mul_inv]
  have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 22)).comp
    (Real.tendsto_log_atTop.comp h1)
  simpa using h2.const_mul C

variable {ρ : ℝ}

/-- **The error in `L²(D_ρ)`:** for bounded contrasts on `D_ρ`, the `L²(D_ρ)` distance of their
`contrastLp` classes is the integral over `ℂ`. -/
theorem norm_contrastLp_sub_sq_eq {η₁ η₂ : ℂ → ℂ} (h₁ : IsBddc ρ η₁) (h₂ : IsBddc ρ η₂) :
    ‖contrastLp ρ η₁ - contrastLp ρ η₂‖ ^ 2 = ∫ z, ‖η₁ z - η₂ z‖ ^ 2 := by
  rw [ResolventSourceEstimate2D.norm_sq_eq_integral]
  have hae : (fun x => ‖((contrastLp ρ η₁ - contrastLp ρ η₂ : Lp ℂ 2 (volX (ballX ρ))) :
      R2 → ℂ) x‖ ^ 2) =ᵐ[volX (ballX ρ)]
      fun x => ‖η₁ (toR2.symm x) - η₂ (toR2.symm x)‖ ^ 2 := by
    filter_upwards [Lp.coeFn_sub (contrastLp ρ η₁) (contrastLp ρ η₂),
      contrastLp_ae_eq_of_isBddc h₁, contrastLp_ae_eq_of_isBddc h₂] with y a b c
    rw [a, Pi.sub_apply, b, c]; rfl
  rw [integral_congr_ae hae, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have h := measurePreserving_toR2.integral_comp toR2.toHomeomorph.measurableEmbedding
      (fun x => ‖η₁ (toR2.symm x) - η₂ (toR2.symm x)‖ ^ 2)
    simp only [LinearIsometryEquiv.symm_apply_apply] at h
    exact h.symm
  · intro x hx
    have hz : toR2.symm x ∉ disc ρ := by
      intro hd
      apply hx
      have : ‖toR2.symm x‖ < ρ := by simpa using hd
      rw [norm_toR2_symm] at this
      simpa using this.le
    rw [h₁.eq_zero _ hz, h₂.eq_zero _ hz, sub_zero, norm_zero]
    simp

end Rate

end MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D
