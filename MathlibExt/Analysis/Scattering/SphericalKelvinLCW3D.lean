/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalKelvinNonStationaryPhase3D

/-!
# AH80 step 4: the Kelvin-linear weight is a limiting Carleman weight (ℝ³)

`ψ_v(x) = ⟨x - p, v⟩ / ‖x - p‖²` (`kelvinLinWeight p v`), pole `p`. With `y = x - p`,
`s = ‖y‖²`:

* `hasFDerivAt_kelvinLinWeight`: `∇ψ_v(x) = (s v - 2⟨y, v⟩ y) / s²` (`kelvinLinGrad`).
* `inner_kelvinLinGrad`: `⟨∇ψ_v, ∇ψ_w⟩ = ⟨v, w⟩ / s²` (the inversion is conformal), so
  `‖∇ψ_v‖ = ‖v‖ / s` and the gradient never vanishes for `v ≠ 0`.
* `kelvinLin_eikonal`: for `‖e‖ = ‖w‖`, `e ⊥ w`, the complex weight `ρ = ψ_e + i ψ_w` solves the
  eikonal equation `∇ρ · ∇ρ = 0` (bilinear, no conjugation), the condition the CGO phase needs.
* `d2_kelvinLinWeight`: the diagonal Hessian
  `D²ψ_v(x)[h, h] = -(4⟨h, v⟩⟨y, h⟩ + 2⟨y, v⟩‖h‖²) / s² + 8⟨y, v⟩⟨y, h⟩² / s³`
  (`d2` is the second directional derivative of `SphericalKelvinReflectionKSU3D`).
* `isLimitingCarlemanWeightAt_kelvinLinWeight`: **the KSU limiting-Carleman-weight condition**
  (Kenig–Sjöstrand–Uhlmann 2007, eq. (1.4) in the Euclidean case): `∇ψ_v ≠ 0` and
  `D²ψ_v[∇ψ_v, ∇ψ_v] + D²ψ_v[ξ, ξ] = 0` for every `ξ ⊥ ∇ψ_v` with `‖ξ‖ = ‖∇ψ_v‖`, at every
  `x ≠ p`, for every `v ≠ 0`. Also `ψ_v` is `C^∞` off `p` (`contDiffAt_kelvinLinWeight`).

Not here: the Carleman estimate for this weight, the CGO remainders, the uniqueness theorem.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalKelvinLCW3D

open Real Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D

/-! ## Section 1 — Directional derivatives along lines -/

lemma hasDerivAt_line (y h : R3) : HasDerivAt (fun t : ℝ => y + t • h) h 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add y

lemma fderiv_apply_eq_deriv_line {g : R3 → ℝ} {y : R3} (hg : DifferentiableAt ℝ g y) (h : R3) :
    fderiv ℝ g y h = deriv (fun t : ℝ => g (y + t • h)) 0 := by
  have := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line y h) (by simp)
  exact this.deriv.symm

lemma line_inner (y p h v : R3) (t : ℝ) : ⟪y + t • h - p, v⟫ = ⟪y - p, v⟫ + t * ⟪h, v⟫ := by
  rw [show y + t • h - p = (y - p) + t • h by abel, inner_add_left, real_inner_smul_left]

lemma line_normSq (y p h : R3) (t : ℝ) :
    ‖y + t • h - p‖ ^ 2 = ‖y - p‖ ^ 2 + 2 * t * ⟪y - p, h⟫ + t ^ 2 * ⟪h, h⟫ := by
  rw [show y + t • h - p = (y - p) + t • h by abel, norm_add_sq_real, norm_smul,
    real_inner_smul_right, real_inner_self_eq_norm_sq, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma hasDerivAt_quad (s c n : ℝ) :
    HasDerivAt (fun t : ℝ => s + 2 * t * c + t ^ 2 * n) (2 * c) 0 := by
  have := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * c)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const n)).const_add s
  convert this using 1
  · funext t; simp only [id, Pi.add_apply]; ring
  · simp

lemma deriv_div_eq {f g : ℝ → ℝ} {f' g' : ℝ} (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0)
    (h0 : g 0 ≠ 0) : deriv (fun t => f t / g t) 0 = (f' * g 0 - f 0 * g') / g 0 ^ 2 :=
  (hf.div hg h0).deriv

/-! ## Section 2 — Gradient, conformality and the eikonal equation -/

/-- The gradient of `ψ_v`: `(s v - 2⟨y, v⟩ y) / s²`, `y = x - p`, `s = ‖y‖²`. -/
def kelvinLinGrad (p v x : R3) : R3 :=
  ((‖x - p‖ ^ 2) ^ 2)⁻¹ • (‖x - p‖ ^ 2 • v - (2 * ⟪x - p, v⟫) • (x - p))

lemma contDiffAt_kelvinLinWeight {p v x : R3} (hx : x ≠ p) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (kelvinLinWeight p v) x := by
  have hs : ‖x - p‖ ^ 2 ≠ 0 := by
    have : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx); positivity
  change ContDiffAt ℝ n (fun y => ⟪y - p, v⟫ / ‖y - p‖ ^ 2) x
  have h1 : ContDiffAt ℝ n (fun y : R3 => ⟪y - p, v⟫) x :=
    (contDiffAt_id.sub contDiffAt_const).inner ℝ contDiffAt_const
  have h2 : ContDiffAt ℝ n (fun y : R3 => ‖y - p‖ ^ 2) x :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  exact ContDiffAt.div h1 h2 (by exact hs)

lemma differentiableAt_kelvinLinWeight {p v x : R3} (hx : x ≠ p) :
    DifferentiableAt ℝ (kelvinLinWeight p v) x :=
  (contDiffAt_kelvinLinWeight hx (n := 1)).differentiableAt (by norm_num)

/-- The directional derivative of `ψ_v` at `y ≠ p` in direction `h`. -/
lemma fderiv_kelvinLinWeight_apply {p v y : R3} (hy : y ≠ p) (h : R3) :
    fderiv ℝ (kelvinLinWeight p v) y h =
      (⟪h, v⟫ * ‖y - p‖ ^ 2 - 2 * ⟪y - p, v⟫ * ⟪y - p, h⟫) / (‖y - p‖ ^ 2) ^ 2 := by
  have hs : ‖y - p‖ ^ 2 ≠ 0 := by
    have : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hy); positivity
  rw [fderiv_apply_eq_deriv_line (differentiableAt_kelvinLinWeight hy)]
  have hline : (fun t : ℝ => kelvinLinWeight p v (y + t • h)) = fun t =>
      (⟪y - p, v⟫ + t * ⟪h, v⟫) /
        (‖y - p‖ ^ 2 + 2 * t * ⟪y - p, h⟫ + t ^ 2 * ⟪h, h⟫) := by
    funext t; rw [kelvinLinWeight, line_inner, line_normSq]
  have hA : HasDerivAt (fun t : ℝ => ⟪y - p, v⟫ + t * ⟪h, v⟫) ⟪h, v⟫ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪h, v⟫).const_add ⟪y - p, v⟫
  rw [hline, deriv_div_eq hA (hasDerivAt_quad _ _ _) (by simpa using hs)]
  simp only [zero_mul, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  ring

theorem hasFDerivAt_kelvinLinWeight {p v x : R3} (hx : x ≠ p) :
    HasFDerivAt (kelvinLinWeight p v) (innerSL ℝ (kelvinLinGrad p v x)) x := by
  refine (differentiableAt_kelvinLinWeight (v := v) hx).hasFDerivAt.congr_fderiv ?_
  ext h
  rw [fderiv_kelvinLinWeight_apply hx, innerSL_apply_apply]
  unfold kelvinLinGrad
  generalize x - p = y
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm v h]
  ring

/-- **Conformality**: `⟨∇ψ_v, ∇ψ_w⟩ = ⟨v, w⟩ / s²`. -/
theorem inner_kelvinLinGrad {p x : R3} (hx : x ≠ p) (v w : R3) :
    ⟪kelvinLinGrad p v x, kelvinLinGrad p w x⟫ = ⟪v, w⟫ / (‖x - p‖ ^ 2) ^ 2 := by
  have hs : ‖x - p‖ ^ 2 ≠ 0 := by
    have : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx); positivity
  unfold kelvinLinGrad
  generalize x - p = y at hs ⊢
  have hy0 : ‖y‖ ≠ 0 := fun h => hs (by simp [h])
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm v y, real_inner_comm w y]
  field_simp
  ring

theorem norm_kelvinLinGrad {p x : R3} (hx : x ≠ p) (v : R3) :
    ‖kelvinLinGrad p v x‖ = ‖v‖ / ‖x - p‖ ^ 2 := by
  have h := inner_kelvinLinGrad hx v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have hs : 0 < ‖x - p‖ ^ 2 := by
    have : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx); positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), h, div_pow]

theorem kelvinLinGrad_ne_zero {p v x : R3} (hx : x ≠ p) (hv : v ≠ 0) :
    kelvinLinGrad p v x ≠ 0 := by
  have hs : 0 < ‖x - p‖ ^ 2 := by
    have : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx); positivity
  rw [← norm_pos_iff, norm_kelvinLinGrad hx]
  exact div_pos (norm_pos_iff.2 hv) hs

/-- **Eikonal equation** for the complex weight `ρ = ψ_e + i ψ_w` (`‖e‖ = ‖w‖`, `e ⊥ w`):
`∇ρ · ∇ρ = ‖∇ψ_e‖² - ‖∇ψ_w‖² + 2 i ⟨∇ψ_e, ∇ψ_w⟩ = 0`. -/
theorem kelvinLin_eikonal {p e w x : R3} (hx : x ≠ p) (hn : ‖e‖ = ‖w‖) (ho : ⟪e, w⟫ = 0) :
    (‖kelvinLinGrad p e x‖ ^ 2 - ‖kelvinLinGrad p w x‖ ^ 2 : ℂ) +
      2 * Complex.I * ⟪kelvinLinGrad p e x, kelvinLinGrad p w x⟫ = 0 := by
  rw [inner_kelvinLinGrad hx, ho, norm_kelvinLinGrad hx, norm_kelvinLinGrad hx, hn]
  simp

/-! ## Section 3 — The diagonal Hessian and the limiting Carleman weight condition -/

/-- The directional derivative field `y ↦ Dψ_v(y)[h]` as an explicit function. -/
def kelvinLinDh (p v h y : R3) : ℝ :=
  (⟪h, v⟫ * ‖y - p‖ ^ 2 - 2 * ⟪y - p, v⟫ * ⟪y - p, h⟫) / (‖y - p‖ ^ 2) ^ 2

lemma differentiableAt_kelvinLinDh {p v h x : R3} (hx : x ≠ p) :
    DifferentiableAt ℝ (kelvinLinDh p v h) x := by
  have hs : (‖x - p‖ ^ 2) ^ 2 ≠ 0 := by
    have : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx); positivity
  have hy : ContDiffAt ℝ 1 (fun y : R3 => y - p) x := contDiffAt_id.sub contDiffAt_const
  have hN : ContDiffAt ℝ 1
      (fun y : R3 => ⟪h, v⟫ * ‖y - p‖ ^ 2 - 2 * ⟪y - p, v⟫ * ⟪y - p, h⟫) x :=
    (contDiffAt_const.mul (hy.norm_sq ℝ)).sub
      ((contDiffAt_const.mul (hy.inner ℝ contDiffAt_const)).mul (hy.inner ℝ contDiffAt_const))
  have hD : ContDiffAt ℝ 1 (fun y : R3 => (‖y - p‖ ^ 2) ^ 2) x := (hy.norm_sq ℝ).pow 2
  exact (ContDiffAt.div hN hD (by exact hs)).differentiableAt (by norm_num)

/-- **Diagonal Hessian of `ψ_v`** at `x ≠ p`. -/
theorem d2_kelvinLinWeight {p v x : R3} (hx : x ≠ p) (h : R3) :
    d2 (kelvinLinWeight p v) x h =
      -(4 * ⟪h, v⟫ * ⟪x - p, h⟫ + 2 * ⟪x - p, v⟫ * ‖h‖ ^ 2) / (‖x - p‖ ^ 2) ^ 2 +
        8 * ⟪x - p, v⟫ * ⟪x - p, h⟫ ^ 2 / (‖x - p‖ ^ 2) ^ 3 := by
  have hs : ‖x - p‖ ^ 2 ≠ 0 := by
    have : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx); positivity
  have hev : (fun y => fderiv ℝ (kelvinLinWeight p v) y h) =ᶠ[𝓝 x] kelvinLinDh p v h := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact fderiv_kelvinLinWeight_apply hy h
  unfold d2
  rw [hev.fderiv_eq, fderiv_apply_eq_deriv_line (differentiableAt_kelvinLinDh hx)]
  set a := ⟪x - p, v⟫
  set b := ⟪h, v⟫
  set c := ⟪x - p, h⟫
  set n := ⟪h, h⟫
  set s := ‖x - p‖ ^ 2
  have hline : (fun t : ℝ => kelvinLinDh p v h (x + t • h)) = fun t =>
      (b * (s + 2 * t * c + t ^ 2 * n) - 2 * (a + t * b) * (c + t * n)) /
        (s + 2 * t * c + t ^ 2 * n) ^ 2 := by
    funext t
    rw [kelvinLinDh, line_normSq, line_inner, line_inner]
  have hS := hasDerivAt_quad s c n
  have hA : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hC : HasDerivAt (fun t : ℝ => c + t * n) n 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const n).const_add c
  have hN : HasDerivAt
      (fun t : ℝ => b * (s + 2 * t * c + t ^ 2 * n) - 2 * (a + t * b) * (c + t * n))
      (b * (2 * c) - (2 * b * (c + 0 * n) + 2 * (a + 0 * b) * n)) 0 :=
    (hS.const_mul b).sub ((hA.const_mul 2).mul hC)
  have hD : HasDerivAt (fun t : ℝ => (s + 2 * t * c + t ^ 2 * n) ^ 2)
      (↑2 * (s + 2 * 0 * c + 0 ^ 2 * n) ^ (2 - 1) * (2 * c)) 0 := hS.pow 2
  have hD0 : (fun t : ℝ => s + 2 * t * c + t ^ 2 * n) 0 ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 hs
  rw [hline]
  rw [deriv_div_eq hN hD (by simpa using hD0)]
  have hn : n = ‖h‖ ^ 2 := real_inner_self_eq_norm_sq h
  rw [← hn]
  simp only [zero_mul, add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  field_simp
  ring

/-- **The Kenig–Sjöstrand–Uhlmann limiting Carleman weight condition** at a point, for a
weight `φ` on `ℝ³` (Euclidean metric): `∇φ(x) ≠ 0` and
`D²φ[∇φ, ∇φ] + D²φ[ξ, ξ] = 0` whenever `ξ ⊥ ∇φ` and `‖ξ‖ = ‖∇φ‖`. -/
def IsLimitingCarlemanWeightAt (φ : R3 → ℝ) (x : R3) : Prop :=
  ∃ G : R3, HasFDerivAt φ (innerSL ℝ G) x ∧ G ≠ 0 ∧
    ∀ ξ : R3, ⟪ξ, G⟫ = 0 → ‖ξ‖ = ‖G‖ → d2 φ x G + d2 φ x ξ = 0

/-- **`ψ_v` is a limiting Carleman weight** at every `x ≠ p`, for every `v ≠ 0`. -/
theorem isLimitingCarlemanWeightAt_kelvinLinWeight {p v x : R3} (hx : x ≠ p) (hv : v ≠ 0) :
    IsLimitingCarlemanWeightAt (kelvinLinWeight p v) x := by
  refine ⟨kelvinLinGrad p v x, hasFDerivAt_kelvinLinWeight hx, kelvinLinGrad_ne_zero hx hv,
    fun ξ hξ hξn => ?_⟩
  have hs : ‖x - p‖ ^ 2 ≠ 0 := by
    have : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx); positivity
  rw [d2_kelvinLinWeight hx, d2_kelvinLinWeight hx, hξn, norm_kelvinLinGrad hx]
  set G := kelvinLinGrad p v x
  have hGv : ⟪G, v⟫ = (‖x - p‖ ^ 2 * ‖v‖ ^ 2 - 2 * ⟪x - p, v⟫ ^ 2) / (‖x - p‖ ^ 2) ^ 2 := by
    simp only [G]
    rw [kelvinLinGrad, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hyG : ⟪x - p, G⟫ = -⟪x - p, v⟫ / ‖x - p‖ ^ 2 := by
    simp only [G]
    rw [kelvinLinGrad, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  -- `ξ ⊥ G` gives `s ⟨ξ, v⟩ = 2 ⟨y, v⟩ ⟨y, ξ⟩`
  have hξv : ⟪ξ, v⟫ * ‖x - p‖ ^ 2 = 2 * ⟪x - p, v⟫ * ⟪x - p, ξ⟫ := by
    have h0 := hξ
    simp only [G] at h0
    rw [kelvinLinGrad, real_inner_smul_right, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 (inv_ne_zero (pow_ne_zero 2 hs))
    · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (x - p) ξ] at h0
      linarith
  rw [hGv, hyG]
  have hξv' : ⟪ξ, v⟫ = 2 * ⟪x - p, v⟫ * ⟪x - p, ξ⟫ / ‖x - p‖ ^ 2 := by
    rw [eq_div_iff hs, hξv]
  rw [hξv']
  field_simp
  ring

end MathlibExt.Analysis.Scattering.SphericalKelvinLCW3D
