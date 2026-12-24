/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Spherical Kelvin-Transform Reflection & KSU Log-Weight Symmetry in 3D (AH80)

Kelvin inversion `K(x) = x₀ + R² (x - x₀) / ‖x - x₀‖²` across a sphere `∂B_R(x₀) ⊂ ℝ³`, the
exact transformation of the Laplacian, the Schrödinger operator and the
Kenig–Sjöstrand–Uhlmann logarithmic Carleman weight under `K`, and the gluing conditions for the
even and odd Kelvin reflections across the sphere (Kenig–Salo 2013, spherical case of the
Isakov reflection).

## Corrections to the AH80 brief (both proved here)

1. **Covariance.** The brief's `-Δ(r⁻¹ (u ∘ K)) = (R / r)⁴ ((-Δ + q)u ∘ K)` (`r = ‖x - x₀‖`)
   is missing a factor `r⁻¹`. The correct identity is
   `Δ(r⁻¹ (u ∘ K)) = (R / r)⁴ · r⁻¹ · (Δu ∘ K)` (`laplacian_kelvin_norm`), with Schrödinger form
   `(-Δ + q̃)(r⁻¹ u∘K) = R⁴ r⁻⁵ ((-Δ + q) u) ∘ K`, `q̃ = (R/r)⁴ (q ∘ K)`
   (`schrodinger_kelvin`). The brief's form is refuted (`brief_kelvin_covariance_false`).
2. **Weight.** `log ‖K x - x_*‖ = log ‖x - K x_*‖ - log ‖x - x₀‖ + log ‖x_* - x₀‖`
   (`log_norm_kelvin_sub_pole`): the reflected weight is a TWO-pole (bipolar) log weight, not a
   log weight with a moved pole; no constant shift fixes this on any open set
   (`not_exists_const_log_weight_moved_pole`). The extra term costs the Carleman factor the
   `τ`-dependent power `‖x - x₀‖^{-τ}` (`exp_mul_log_norm_kelvin_sub_pole`), which the
   `τ`-independent Kelvin amplitude `r⁻¹` cannot absorb. The reflection argument therefore takes
   the pole at the sphere's centre, where the weight is antisymmetric, `φ ∘ K = 2 log R - φ`
   (`log_norm_kelvin_sub_center`), and the convexified KSU weight maps to a convexified KSU
   weight with linear coefficient `-σ - 2 α log R` (`ksuWeight_kelvin_center`).
3. **Which weight reflects.** The centre-pole log weight is `K`-invariant only on the sphere
   (`log_center_kelvin_invariant_iff`), so the flat-face reflection argument, which needs the
   weight unchanged by the reflection, does not transfer to it. The weight that does is the
   Kelvin transform of a linear weight, `⟨x - p, e⟩ / ‖x - p‖²` with pole `p` on the sphere and
   `e` tangent there (Isakov 2007; Kenig–Salo 2013, §3.4): it is exactly `K`-invariant
   (`kelvinLinWeight_kelvin`) and its radial derivative vanishes on the sphere
   (`kelvinLinWeight_radial_deriv_eq_zero`).
4. **Gluing.** The Kelvin-EVEN reflection `(R/t) f(R²/t)` glues `C¹` across the sphere iff the
   Robin condition `f'(R) = -f(R)/(2R)` holds (`kelvinEven_hasDerivAt_iff`), not the Neumann
   condition; the Kelvin-ODD reflection glues `C¹` under the Dirichlet condition alone
   (`kelvinOdd_hasDerivAt`). At SECOND order the odd reflection glues iff
   `f''(R) + (2/R) f'(R) = 0` (`kelvinOddDeriv_hasDerivAt_iff`, with
   `kelvinOddProfile_hasDerivAt_near` identifying the derivative), i.e. iff the radial part of
   the 3D Laplacian vanishes on the sphere; for a solution of `Δu = q u` with `u = 0` on the
   sphere this is the PDE itself, as in the flat case. Stated along rays (radial profiles).
5. **3D link.** If `u` is `C²` at a point `x` of the sphere and vanishes on the sphere, then
   `R² Δu(x) = D²u(x)(w, w) + 2 Du(x) w` with `w = x - x₀` (`laplacian_of_vanish_on_sphere`,
   via the radial projection onto the sphere), i.e. `Δu = f'' + (2/R) f'` for the ray profile
   (`laplacian_eq_radial_of_vanish_on_sphere`). Hence `Δu = q u` alone gives second-order
   gluing of the odd Kelvin reflection along every ray (`kelvinOdd_secondOrder_of_pde`).
6. **Full `C²` gluing.** If `u` is `C²` on `ℝ³ \ {c}`, vanishes on the sphere and satisfies
   `Δu = q u` there, the odd Kelvin reflection (`u` inside, `-(R/‖y - c‖) u(K y)` outside) is
   `C²` on `ℝ³ \ {c}` (`contDiffAt_kelvinOddGlue`). The Hessians of the two sides differ on the
   sphere by exactly `-2 Δu ν ⊗ ν` (`d2_oddKelvin_of_vanish`), so the PDE is what closes the gap.

## Honest scope

Proved: Kelvin map algebra (involution, fixes exactly the sphere, swaps inside/outside, distance
identity), the three corrections above, exact pointwise Laplacian covariance for any `u` that is
`C²` at `K x` (`x ≠ x₀`, any `R`). Full `C²` gluing of the odd reflection in `ℝ³`
(item 6; it assumes `u` is `C²` across the sphere, as the flat AH67 gluing lemma does).
NOT proved: the limiting-Carleman-weight property of the bipolar weight, a Carleman estimate or
uniqueness theorem for mixed flat/spherical partial data, and the non-stationary phase setup.
Mathlib-only; no dependency on the AH70 files.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D

open Real Filter Topology
open scoped RealInnerProductSpace

/-- Euclidean `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-! ## Section 1 — The Kelvin inversion -/


/-- Kelvin inversion across `∂B_R(x₀)`. -/
def kelvin (x₀ : R3) (R : ℝ) (x : R3) : R3 := x₀ + (R ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀)

lemma kelvin_sub (x₀ : R3) (R : ℝ) (x : R3) :
    kelvin x₀ R x - x₀ = (R ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀) := by
  simp [kelvin]

lemma norm_kelvin_sub {x₀ x : R3} {R : ℝ} (hx : x ≠ x₀) :
    ‖kelvin x₀ R x - x₀‖ = R ^ 2 / ‖x - x₀‖ := by
  have h : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  rw [kelvin_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

lemma kelvin_ne {x₀ x : R3} {R : ℝ} (hR : R ≠ 0) (hx : x ≠ x₀) : kelvin x₀ R x ≠ x₀ := by
  intro h
  have := norm_kelvin_sub (R := R) hx
  rw [h, sub_self, norm_zero] at this
  have h' : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have : R ^ 2 / ‖x - x₀‖ ≠ 0 := by positivity
  simp_all

lemma kelvin_kelvin {x₀ x : R3} {R : ℝ} (hR : R ≠ 0) (hx : x ≠ x₀) :
    kelvin x₀ R (kelvin x₀ R x) = x := by
  have h : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hn := norm_kelvin_sub (R := R) hx
  rw [kelvin, hn, kelvin_sub, smul_smul]
  have : R ^ 2 / (R ^ 2 / ‖x - x₀‖) ^ 2 * (R ^ 2 / ‖x - x₀‖ ^ 2) = 1 := by
    field_simp
  rw [this, one_smul]; abel

lemma kelvin_eq_self_iff {x₀ x : R3} {R : ℝ} (hR : 0 < R) (hx : x ≠ x₀) :
    kelvin x₀ R x = x ↔ ‖x - x₀‖ = R := by
  have h : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hne : x - x₀ ≠ 0 := sub_ne_zero.2 hx
  constructor
  · intro hk
    have : (R ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀) = (1 : ℝ) • (x - x₀) := by
      rw [← kelvin_sub, hk, one_smul]
    have h1 : R ^ 2 / ‖x - x₀‖ ^ 2 = 1 := smul_left_injective ℝ hne this
    rw [div_eq_one_iff_eq (by positivity)] at h1
    nlinarith [sq_nonneg (R - ‖x - x₀‖), sq_nonneg (R + ‖x - x₀‖)]
  · intro hr
    rw [kelvin, hr, div_self (by positivity), one_smul]; abel

lemma norm_smul_sub_smul_aux {a b : R3} (R : ℝ) (ha : 0 < ‖a‖) (hb : 0 < ‖b‖) :
    ‖(R ^ 2 / ‖a‖ ^ 2) • a - (R ^ 2 / ‖b‖ ^ 2) • b‖ = R ^ 2 * ‖a - b‖ / (‖a‖ * ‖b‖) := by
  have hsq : ‖(R ^ 2 / ‖a‖ ^ 2) • a - (R ^ 2 / ‖b‖ ^ 2) • b‖ ^ 2 =
      (R ^ 2 * ‖a - b‖ / (‖a‖ * ‖b‖)) ^ 2 := by
    rw [div_pow, mul_pow, @norm_sub_sq_real, norm_sub_sq_real (x := a) (y := b), norm_smul,
      norm_smul,
      real_inner_smul_left, real_inner_smul_right]
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    field_simp
    ring
  have h0 : 0 ≤ R ^ 2 * ‖a - b‖ / (‖a‖ * ‖b‖) := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq h0]

/-- The fundamental distance identity of the Kelvin inversion. -/
lemma norm_kelvin_sub_kelvin {x₀ x y : R3} {R : ℝ} (hx : x ≠ x₀) (hy : y ≠ x₀) :
    ‖kelvin x₀ R x - kelvin x₀ R y‖ = R ^ 2 * ‖x - y‖ / (‖x - x₀‖ * ‖y - x₀‖) := by
  have ha : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hb : 0 < ‖y - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hk : kelvin x₀ R x - kelvin x₀ R y =
      (R ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀) - (R ^ 2 / ‖y - x₀‖ ^ 2) • (y - x₀) := by
    simp only [kelvin]; abel
  rw [hk, norm_smul_sub_smul_aux R ha hb, sub_sub_sub_cancel_right]

/-- `K` swaps the open ball and the exterior. -/
lemma norm_kelvin_sub_lt_of_lt {x₀ x : R3} {R : ℝ} (hR : 0 < R) (hx : x ≠ x₀)
    (h : R < ‖x - x₀‖) : ‖kelvin x₀ R x - x₀‖ < R := by
  rw [norm_kelvin_sub hx, div_lt_iff₀ (by linarith)]; nlinarith

lemma lt_norm_kelvin_sub_of_lt {x₀ x : R3} {R : ℝ} (hR : 0 < R) (hx : x ≠ x₀)
    (h : ‖x - x₀‖ < R) : R < ‖kelvin x₀ R x - x₀‖ := by
  have h0 : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  rw [norm_kelvin_sub hx, lt_div_iff₀ h0]; nlinarith

/-! ## Section 2 — The KSU logarithmic weight under `K` -/

/-- **Corrected weight transformation.** Under `K`, the KSU log weight with pole `x_*` becomes the
log weight with the inverted pole `K x_*`, MINUS the log weight with pole at the centre `x₀`,
plus the constant `log ‖x_* - x₀‖`.  (`R` cancels.) -/
theorem log_norm_kelvin_sub_pole {x₀ xs x : R3} {R : ℝ} (hR : R ≠ 0) (hx : x ≠ x₀)
    (hxs : xs ≠ x₀) (hxK : x ≠ kelvin x₀ R xs) :
    Real.log ‖kelvin x₀ R x - xs‖ =
      Real.log ‖x - kelvin x₀ R xs‖ - Real.log ‖x - x₀‖ + Real.log ‖xs - x₀‖ := by
  have hKs : kelvin x₀ R xs ≠ x₀ := kelvin_ne hR hxs
  have ha : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hb : 0 < ‖xs - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxs)
  have hc : 0 < ‖x - kelvin x₀ R xs‖ := norm_pos_iff.2 (sub_ne_zero.2 hxK)
  have hd := norm_kelvin_sub_kelvin (R := R) hx hKs
  rw [kelvin_kelvin hR hxs, norm_kelvin_sub hxs] at hd
  have hR2 : 0 < R ^ 2 := by positivity
  have he : ‖kelvin x₀ R x - xs‖ = ‖x - kelvin x₀ R xs‖ * ‖xs - x₀‖ / ‖x - x₀‖ := by
    rw [hd]; field_simp
  rw [he, Real.log_div (by positivity) ha.ne', Real.log_mul hc.ne' hb.ne']
  ring

/-- Pole at the centre: the weight is reflection-ANTIsymmetric, `φ ∘ K = 2 log R - φ`. -/
theorem log_norm_kelvin_sub_center {x₀ x : R3} {R : ℝ} (hR : 0 < R) (hx : x ≠ x₀) :
    Real.log ‖kelvin x₀ R x - x₀‖ = 2 * Real.log R - Real.log ‖x - x₀‖ := by
  have ha : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  rw [norm_kelvin_sub hx, Real.log_div (by positivity) ha.ne', Real.log_pow]
  push_cast; ring

/-- The convexified KSU weight `σ log r + (α/2)(log r)²`, `r = ‖x - p‖`. -/
def ksuWeight (σ α : ℝ) (p x : R3) : ℝ :=
  σ * Real.log ‖x - p‖ + α / 2 * Real.log ‖x - p‖ ^ 2

/-- With the pole at the centre, `K` maps the convexified KSU weight to a convexified KSU weight
with the same `α` and new linear coefficient `-σ - 2 α log R` (exactly `-σ` when `R = 1`). -/
theorem ksuWeight_kelvin_center {x₀ x : R3} {R : ℝ} (hR : 0 < R) (hx : x ≠ x₀) (σ α : ℝ) :
    ksuWeight σ α x₀ (kelvin x₀ R x) =
      ksuWeight (-σ - 2 * α * Real.log R) α x₀ x +
        (2 * σ * Real.log R + 2 * α * Real.log R ^ 2) := by
  simp only [ksuWeight, log_norm_kelvin_sub_center hR hx]; ring

/-- The Carleman factor picks up the `τ`-DEPENDENT power `‖x - x₀‖^{-τ}`, which cannot be absorbed
in the (`τ`-independent) Kelvin amplitude `‖x - x₀‖⁻¹`. -/
theorem exp_mul_log_norm_kelvin_sub_pole {x₀ xs x : R3} {R : ℝ} (hR : R ≠ 0) (hx : x ≠ x₀)
    (hxs : xs ≠ x₀) (hxK : x ≠ kelvin x₀ R xs) (τ : ℝ) :
    Real.exp (τ * Real.log ‖kelvin x₀ R x - xs‖) =
      ‖x - kelvin x₀ R xs‖ ^ τ * ‖xs - x₀‖ ^ τ * ‖x - x₀‖ ^ (-τ) := by
  have ha : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hb : 0 < ‖xs - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxs)
  have hc : 0 < ‖x - kelvin x₀ R xs‖ := norm_pos_iff.2 (sub_ne_zero.2 hxK)
  rw [log_norm_kelvin_sub_pole hR hx hxs hxK, Real.rpow_def_of_pos hc, Real.rpow_def_of_pos hb,
    Real.rpow_def_of_pos ha, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- **The brief's form is false.** For an off-centre pole there is NO constant `c` with
`log ‖K x - x_*‖ = log ‖x - K x_*‖ + c` on any nonempty open set (avoiding `x₀`, `K x_*`). -/
theorem not_exists_const_log_weight_moved_pole {x₀ xs : R3} {R : ℝ} (hR : R ≠ 0) (hxs : xs ≠ x₀)
    {U : Set R3} (hU : IsOpen U) (hne : U.Nonempty)
    (hav : ∀ x ∈ U, x ≠ x₀ ∧ x ≠ kelvin x₀ R xs) :
    ¬ ∃ c : ℝ, ∀ x ∈ U,
      Real.log ‖kelvin x₀ R x - xs‖ = Real.log ‖x - kelvin x₀ R xs‖ + c := by
  rintro ⟨c, hc⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p hp
  have hp0 : 0 < ‖p - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 (hav p hp).1)
  set t := ε / (2 * ‖p - x₀‖) with ht
  have htpos : 0 < t := by positivity
  set q := p + t • (p - x₀) with hq
  have hqU : q ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, hq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos htpos, ht]
    field_simp; linarith
  have key : ∀ x ∈ U, Real.log ‖x - x₀‖ = Real.log ‖xs - x₀‖ - c := by
    intro x hx
    have h1 := hc x hx
    rw [log_norm_kelvin_sub_pole hR (hav x hx).1 hxs (hav x hx).2] at h1
    linarith
  have hqn : ‖q - x₀‖ = (1 + t) * ‖p - x₀‖ := by
    have : q - x₀ = (1 + t) • (p - x₀) := by rw [hq, add_smul, one_smul]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h2 := (key q hqU).trans (key p hp).symm
  rw [hqn, Real.log_mul (by linarith) hp0.ne'] at h2
  have : Real.log (1 + t) = 0 := by linarith
  have h3 : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
  linarith


/-! ## Section 2b — Which weight survives the spherical reflection

With the pole at the centre the weight flips sign (`φ ∘ K = 2 log R - φ`), so it is invariant
under `K` at no point off the sphere: a CGO growing like `e^{τφ}` reflects to one decaying like
`e^{-τφ}`, and the flat-face reflection argument (which needs `φ ∘ S = φ`) does not transfer.
The weight that does transfer is the Kelvin transform of a linear weight, as in Isakov (2007)
and Kenig–Salo (2013, §3.4): `ψ(x) = ⟨x - p, e⟩ / ‖x - p‖²` with pole `p` ON the sphere and `e`
tangent to the sphere at `p`. It is exactly `K`-invariant, and its radial derivative vanishes on
the sphere. -/

/-- The centre-pole log weight is `K`-invariant exactly on the sphere. -/
theorem log_center_kelvin_invariant_iff {x₀ x : R3} {R : ℝ} (hR : 0 < R) (hx : x ≠ x₀) :
    Real.log ‖kelvin x₀ R x - x₀‖ = Real.log ‖x - x₀‖ ↔ ‖x - x₀‖ = R := by
  have ha : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  rw [log_norm_kelvin_sub_center hR hx]
  constructor
  · intro h
    have h2 : Real.log ‖x - x₀‖ = Real.log R := by linarith
    exact Real.log_injOn_pos (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 hR) h2
  · intro h; rw [h]; ring

/-- The Kelvin transform of a linear weight: pole `p`, direction `e`. -/
def kelvinLinWeight (p e x : R3) : ℝ := ⟪x - p, e⟫ / ‖x - p‖ ^ 2

lemma kelvinLinWeight_aux {a c e : R3} {R : ℝ} (hR : 0 < R) (hc : ‖c‖ = R) (he : ⟪c, e⟫ = 0)
    (ha : 0 < ‖a‖) (hac : 0 < ‖a - c‖) :
    ⟪(R ^ 2 / ‖a‖ ^ 2) • a - c, e⟫ / ‖(R ^ 2 / ‖a‖ ^ 2) • a - c‖ ^ 2 =
      ⟪a - c, e⟫ / ‖a - c‖ ^ 2 := by
  have hnum : ⟪(R ^ 2 / ‖a‖ ^ 2) • a - c, e⟫ = R ^ 2 / ‖a‖ ^ 2 * ⟪a, e⟫ := by
    rw [inner_sub_left, real_inner_smul_left, he, sub_zero]
  have hden : ‖(R ^ 2 / ‖a‖ ^ 2) • a - c‖ ^ 2 = R ^ 2 / ‖a‖ ^ 2 * ‖a - c‖ ^ 2 := by
    rw [@norm_sub_sq_real, norm_sub_sq_real (x := a) (y := c), norm_smul, real_inner_smul_left,
      hc]
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    field_simp
    ring
  rw [hnum, hden, inner_sub_left, he, sub_zero]
  field_simp

/-- **`K`-invariance of the Kelvin-linear weight** with pole on the sphere and tangent
direction. -/
theorem kelvinLinWeight_kelvin {x₀ p e x : R3} {R : ℝ} (hR : 0 < R) (hp : ‖p - x₀‖ = R)
    (he : ⟪p - x₀, e⟫ = 0) (hx : x ≠ x₀) (hxp : x ≠ p) :
    kelvinLinWeight p e (kelvin x₀ R x) = kelvinLinWeight p e x := by
  have ha : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hxp' : x - p = (x - x₀) - (p - x₀) := by abel
  have hac : 0 < ‖(x - x₀) - (p - x₀)‖ := by
    rw [← hxp']; exact norm_pos_iff.2 (sub_ne_zero.2 hxp)
  have hK : kelvin x₀ R x - p = (R ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀) - (p - x₀) := by
    simp only [kelvin]; abel
  unfold kelvinLinWeight
  rw [hK, kelvinLinWeight_aux hR hp he ha hac, hxp']

/-! ## Section 3 — Radial reflection along rays: normal-derivative flip and gluing -/

/-- `K` acts on the ray `x₀ + t ν` (`‖ν‖ = 1`, `t > 0`) as `t ↦ R² / t`. -/
lemma kelvin_ray {x₀ ν : R3} (hν : ‖ν‖ = 1) (R : ℝ) {t : ℝ} (ht : 0 < t) :
    kelvin x₀ R (x₀ + t • ν) = x₀ + (R ^ 2 / t) • ν := by
  rw [kelvin, add_sub_cancel_left, norm_smul, hν, Real.norm_eq_abs, abs_of_pos ht, smul_smul]
  congr 2; field_simp

/-- Plain reflection `f(R²/t)` reverses the radial derivative at the sphere `t = R`. -/
lemma hasDerivAt_comp_inv_sq {f : ℝ → ℝ} {d R : ℝ} (hR : 0 < R) (hf : HasDerivAt f d R) :
    HasDerivAt (fun t => f (R ^ 2 / t)) (-d) R := by
  have h1 : HasDerivAt (fun t : ℝ => R ^ 2 / t) (-1) R := by
    have := (hasDerivAt_inv hR.ne').const_mul (R ^ 2)
    convert this using 1
    · funext t; rw [div_eq_mul_inv]
    · field_simp
  have hRR : R ^ 2 / R = R := by field_simp
  have h2 : HasDerivAt f d (R ^ 2 / R) := by rwa [hRR]
  have := h2.comp R h1
  rw [mul_neg_one] at this
  exact this

/-- Kelvin (even) reflection `(R/t) f(R²/t)` has radial derivative `-f(R)/R - d` at `t = R`. -/
lemma hasDerivAt_kelvinEven {f : ℝ → ℝ} {d R : ℝ} (hR : 0 < R) (hf : HasDerivAt f d R) :
    HasDerivAt (fun t => R / t * f (R ^ 2 / t)) (-f R / R - d) R := by
  have h1 : HasDerivAt (fun t : ℝ => R / t) (-(R) / R ^ 2) R := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hR.ne').const_mul R
  have h2 := hasDerivAt_comp_inv_sq hR hf
  have hRR : R ^ 2 / R = R := by field_simp
  convert h1.mul h2 using 1
  rw [hRR]; field_simp; ring

/-- Radial profile of the Kelvin-even reflection of `f` across `t = R`. -/
def kelvinEvenProfile (R : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ R then f t else R / t * f (R ^ 2 / t)

/-- Radial profile of the Kelvin-odd reflection of `f` across `t = R`. -/
def kelvinOddProfile (R : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ R then f t else -(R / t * f (R ^ 2 / t))

/-- **Gluing for the Kelvin-even reflection.** The glued profile is differentiable at the sphere
iff the ROBIN condition `f'(R) = -f(R)/(2R)` holds (not the Neumann condition `f'(R) = 0`). -/
theorem kelvinEven_hasDerivAt_iff {f : ℝ → ℝ} {d R : ℝ} (hR : 0 < R) (hf : HasDerivAt f d R) :
    (∃ D, HasDerivAt (kelvinEvenProfile R f) D R) ↔ d = -f R / (2 * R) := by
  have hR2 : R ^ 2 / R = R := by field_simp
  have hleft : HasDerivWithinAt (kelvinEvenProfile R f) d (Set.Iic R) R := by
    apply hf.hasDerivWithinAt.congr
    · intro t ht; simp [kelvinEvenProfile, Set.mem_Iic.1 ht]
    · simp [kelvinEvenProfile]
  have hright : HasDerivWithinAt (kelvinEvenProfile R f) (-f R / R - d) (Set.Ici R) R := by
    apply (hasDerivAt_kelvinEven hR hf).hasDerivWithinAt.congr
    · intro t ht
      rcases eq_or_lt_of_le (Set.mem_Ici.1 ht) with h | h
      · subst h; simp [kelvinEvenProfile, hR2, div_self hR.ne']
      · simp [kelvinEvenProfile, not_le.2 h]
    · simp [kelvinEvenProfile, hR2, div_self hR.ne']
  constructor
  · rintro ⟨D, hD⟩
    have e1 : d = D :=
      (uniqueDiffWithinAt_Iic R).eq_deriv _ hleft hD.hasDerivWithinAt
    have e2 : -f R / R - d = D :=
      (uniqueDiffWithinAt_Ici R).eq_deriv _ hright hD.hasDerivWithinAt
    have h3 : 2 * d = -f R / R := by linarith
    rw [eq_div_iff (by positivity)]
    rw [eq_div_iff hR.ne'] at h3
    linarith
  · intro hd
    refine ⟨d, ?_⟩
    have hright' : HasDerivWithinAt (kelvinEvenProfile R f) d (Set.Ici R) R := by
      convert hright using 1; rw [hd]; field_simp; ring
    have := hleft.union hright'
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- **Gluing for the Kelvin-odd reflection.** Under the Dirichlet condition `f(R) = 0` the glued
profile is differentiable at the sphere with the SAME derivative `d`, with no further
condition. -/
theorem kelvinOdd_hasDerivAt {f : ℝ → ℝ} {d R : ℝ} (hR : 0 < R) (hf : HasDerivAt f d R)
    (h0 : f R = 0) : HasDerivAt (kelvinOddProfile R f) d R := by
  have hR2 : R ^ 2 / R = R := by field_simp
  have hleft : HasDerivWithinAt (kelvinOddProfile R f) d (Set.Iic R) R := by
    apply hf.hasDerivWithinAt.congr
    · intro t ht; simp [kelvinOddProfile, Set.mem_Iic.1 ht]
    · simp [kelvinOddProfile]
  have hright : HasDerivWithinAt (kelvinOddProfile R f) d (Set.Ici R) R := by
    have := (hasDerivAt_kelvinEven hR hf).neg.hasDerivWithinAt (s := Set.Ici R)
    rw [h0] at this
    apply (this.congr_deriv (by ring)).congr
    · intro t ht
      rcases eq_or_lt_of_le (Set.mem_Ici.1 ht) with h | h
      · subst h; simp [kelvinOddProfile, hR2, h0]
      · simp [kelvinOddProfile, not_le.2 h]
    · simp [kelvinOddProfile, hR2, h0]
  have := hleft.union hright
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this


/-- Derivative of the exterior branch `-(R/t) f(R²/t)`. -/
noncomputable def kelvinOddDeriv (R : ℝ) (f f' : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ R then f' t else R / t ^ 2 * f (R ^ 2 / t) + R ^ 3 / t ^ 3 * f' (R ^ 2 / t)

lemma hasDerivAt_sq_div {R t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ => R ^ 2 / s) (-(R ^ 2 / t ^ 2)) t := by
  have := (hasDerivAt_inv ht).const_mul (R ^ 2)
  convert this using 1
  · funext s; rw [div_eq_mul_inv]
  · field_simp

lemma hasDerivAt_kelvinOdd_ext {f f' : ℝ → ℝ} {R t : ℝ} (ht : t ≠ 0)
    (hf : HasDerivAt f (f' (R ^ 2 / t)) (R ^ 2 / t)) :
    HasDerivAt (fun s => -(R / s * f (R ^ 2 / s)))
      (R / t ^ 2 * f (R ^ 2 / t) + R ^ 3 / t ^ 3 * f' (R ^ 2 / t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => R / s) (-(R / t ^ 2)) t := by
    have := (hasDerivAt_inv ht).const_mul R
    convert this using 1
    · funext s; rw [div_eq_mul_inv]
    · field_simp
  have h2 := hf.comp t (hasDerivAt_sq_div (R := R) ht)
  convert (h1.mul h2).neg using 1
  · funext s; simp [Function.comp_def]
  · simp only [Function.comp_def]; field_simp; ring

lemma hasDerivAt_kelvinOddDeriv_ext {f f' : ℝ → ℝ} {e R : ℝ} (hR : 0 < R)
    (hf' : ∀ᶠ t in 𝓝 R, HasDerivAt f (f' t) t) (he : HasDerivAt f' e R) (h0 : f R = 0) :
    HasDerivAt (fun t => R / t ^ 2 * f (R ^ 2 / t) + R ^ 3 / t ^ 3 * f' (R ^ 2 / t))
      (-e - 4 * f' R / R) R := by
  have hRR : R ^ 2 / R = R := by field_simp
  have hs := hasDerivAt_sq_div (R := R) hR.ne'
  rw [show R ^ 2 / R ^ 2 = (1 : ℝ) by field_simp] at hs
  have hfR : HasDerivAt f (f' (R ^ 2 / R)) (R ^ 2 / R) := by rw [hRR]; exact hf'.self_of_nhds
  have heR : HasDerivAt f' e (R ^ 2 / R) := by rw [hRR]; exact he
  have hA : HasDerivAt (fun t : ℝ => R / t ^ 2) (-(2 * R / R ^ 3)) R := by
    have := ((hasDerivAt_pow 2 R).inv (by positivity)).const_mul R
    convert this using 1
    · funext s; simp [div_eq_mul_inv]
    · field_simp; ring_nf
  have hB : HasDerivAt (fun t : ℝ => R ^ 3 / t ^ 3) (-(3 * R ^ 3 / R ^ 4)) R := by
    have := ((hasDerivAt_pow 3 R).inv (by positivity)).const_mul (R ^ 3)
    convert this using 1
    · funext s; simp [div_eq_mul_inv]
    · field_simp; ring_nf
  have hF := hfR.comp R hs
  have hG := heR.comp R hs
  convert (hA.mul hF).add (hB.mul hG) using 1
  · funext s; simp [Function.comp_def]
  · simp only [Function.comp_def]; rw [hRR, h0]; field_simp; ring

/-- **Second-order gluing of the Kelvin-odd reflection (radial).** Under Dirichlet `f(R) = 0`,
the derivative of the glued profile is differentiable at the sphere iff
`f''(R) + (2/R) f'(R) = 0`, i.e. iff the radial part of the 3D Laplacian vanishes there. -/
theorem kelvinOddDeriv_hasDerivAt_iff {f f' : ℝ → ℝ} {e R : ℝ} (hR : 0 < R)
    (hf' : ∀ᶠ t in 𝓝 R, HasDerivAt f (f' t) t) (he : HasDerivAt f' e R) (h0 : f R = 0) :
    (∃ E, HasDerivAt (kelvinOddDeriv R f f') E R) ↔ e + 2 * f' R / R = 0 := by
  have hRR : R ^ 2 / R = R := by field_simp
  have hleft : HasDerivWithinAt (kelvinOddDeriv R f f') e (Set.Iic R) R := by
    apply he.hasDerivWithinAt.congr
    · intro t ht; simp [kelvinOddDeriv, Set.mem_Iic.1 ht]
    · simp [kelvinOddDeriv]
  have hval : R / R ^ 2 * f (R ^ 2 / R) + R ^ 3 / R ^ 3 * f' (R ^ 2 / R) = f' R := by
    rw [hRR, h0]; field_simp; simp
  have hright : HasDerivWithinAt (kelvinOddDeriv R f f') (-e - 4 * f' R / R) (Set.Ici R) R := by
    apply (hasDerivAt_kelvinOddDeriv_ext hR hf' he h0).hasDerivWithinAt.congr
    · intro t ht
      rcases eq_or_lt_of_le (Set.mem_Ici.1 ht) with h | h
      · subst h; simp only [kelvinOddDeriv, le_refl, ite_true]; exact hval.symm
      · simp [kelvinOddDeriv, not_le.2 h]
    · simp only [kelvinOddDeriv, le_refl, ite_true]; exact hval.symm
  constructor
  · rintro ⟨E, hE⟩
    have e1 := (uniqueDiffWithinAt_Iic R).eq_deriv _ hleft hE.hasDerivWithinAt
    have e2 := (uniqueDiffWithinAt_Ici R).eq_deriv _ hright hE.hasDerivWithinAt
    have h4 : 4 * f' R / R = 2 * (2 * f' R / R) := by ring
    linarith
  · intro hc
    refine ⟨e, ?_⟩
    have hright' : HasDerivWithinAt (kelvinOddDeriv R f f') e (Set.Ici R) R := by
      convert hright using 1
      have h4 : 4 * f' R / R = 2 * (2 * f' R / R) := by ring
      linarith
    have := hleft.union hright'
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- `kelvinOddDeriv` IS the derivative of the glued profile near the sphere. -/
theorem kelvinOddProfile_hasDerivAt_near {f f' : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf' : ∀ᶠ t in 𝓝 R, HasDerivAt f (f' t) t) (h0 : f R = 0) :
    ∀ᶠ t in 𝓝 R, HasDerivAt (kelvinOddProfile R f) (kelvinOddDeriv R f f' t) t := by
  have hc : ContinuousAt (fun t : ℝ => R ^ 2 / t) R :=
    continuousAt_const.div continuousAt_id hR.ne'
  have hRR : R ^ 2 / R = R := by field_simp
  have hf2 : ∀ᶠ t in 𝓝 R, HasDerivAt f (f' (R ^ 2 / t)) (R ^ 2 / t) := by
    have hf'' : ∀ᶠ y in 𝓝 (R ^ 2 / R), HasDerivAt f (f' y) y := by rw [hRR]; exact hf'
    exact hc.eventually hf''
  filter_upwards [hf', hf2, lt_mem_nhds (half_lt_self hR)] with t h1 h2 ht
  have htpos : 0 < t := lt_trans (half_pos hR) ht
  rcases lt_trichotomy t R with h | h | h
  · have : kelvinOddProfile R f =ᶠ[𝓝 t] f := by
      filter_upwards [Iio_mem_nhds h] with s hs
      simp [kelvinOddProfile, le_of_lt (Set.mem_Iio.1 hs)]
    rw [show kelvinOddDeriv R f f' t = f' t by simp [kelvinOddDeriv, h.le]]
    exact h1.congr_of_eventuallyEq this
  · subst h
    simp only [kelvinOddDeriv, le_refl, ite_true]
    exact kelvinOdd_hasDerivAt hR h1 h0
  · have : kelvinOddProfile R f =ᶠ[𝓝 t] fun s => -(R / s * f (R ^ 2 / s)) := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      simp [kelvinOddProfile, not_le.2 (Set.mem_Ioi.1 hs)]
    rw [show kelvinOddDeriv R f f' t =
        R / t ^ 2 * f (R ^ 2 / t) + R ^ 3 / t ^ 3 * f' (R ^ 2 / t) by
      simp [kelvinOddDeriv, not_le.2 h]]
    exact (hasDerivAt_kelvinOdd_ext htpos.ne' h2).congr_of_eventuallyEq this


/-- A radial profile that is invariant under `t ↦ R²/t` has zero derivative at the sphere. -/
theorem deriv_eq_zero_of_inv_sq_invariant {f : ℝ → ℝ} {d R : ℝ} (hR : 0 < R)
    (hf : HasDerivAt f d R) (hinv : ∀ t, 0 < t → f (R ^ 2 / t) = f t) : d = 0 := by
  have h1 := hasDerivAt_comp_inv_sq hR hf
  have hev : (fun t => f (R ^ 2 / t)) =ᶠ[𝓝 R] f := by
    filter_upwards [Ioi_mem_nhds (half_lt_self hR)] with t ht
    exact hinv t (lt_trans (half_pos hR) ht)
  have h2 := h1.congr_of_eventuallyEq hev.symm
  have := h2.unique hf
  linarith


/-- **Neumann property of the invariant weight.** Along any ray from the centre that misses the
pole, the radial derivative of the Kelvin-linear weight vanishes on the sphere. -/
theorem kelvinLinWeight_radial_deriv_eq_zero {x₀ p e ν : R3} {R d : ℝ} (hR : 0 < R)
    (hp : ‖p - x₀‖ = R) (he : ⟪p - x₀, e⟫ = 0) (hν : ‖ν‖ = 1)
    (hray : ∀ t : ℝ, 0 < t → x₀ + t • ν ≠ p)
    (hf : HasDerivAt (fun t => kelvinLinWeight p e (x₀ + t • ν)) d R) : d = 0 := by
  refine deriv_eq_zero_of_inv_sq_invariant hR hf fun t ht => ?_
  have hne : x₀ + t • ν ≠ x₀ := by
    intro h
    have : t • ν = 0 := by simpa using h
    rcases smul_eq_zero.1 this with h1 | h1
    · linarith
    · simp [h1] at hν
  rw [← kelvin_ray hν R ht, kelvinLinWeight_kelvin hR hp he hne (hray t ht)]

/-! ## Section 4 — Exact Laplacian / Schrödinger covariance of the Kelvin transform -/

section Covariance
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Second derivative of `f` at `x` in the direction `h`, twice. -/
def d2 (f : R3 → F) (x h : R3) : F := fderiv ℝ (fun y => fderiv ℝ f y h) x h

lemma differentiableAt_fderiv_apply {f : R3 → F} {x : R3} (hf : ContDiffAt ℝ 2 f x) (h : R3) :
    DifferentiableAt ℝ (fun y => fderiv ℝ f y h) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const h)

lemma iteratedFDeriv_two_diag {f : R3 → F} {x : R3} (hf : ContDiffAt ℝ 2 f x) (h : R3) :
    iteratedFDeriv ℝ 2 f x ![h, h] = d2 f x h := by
  rw [iteratedFDeriv_two_apply, d2]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply hd (differentiableAt_const h)]
  simp

lemma eventually_differentiableAt {f : R3 → F} {x : R3} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)

lemma d2_mul {f g : R3 → ℝ} {x : R3} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (h : R3) :
    d2 (fun y => f y * g y) x h =
      d2 f x h * g x + 2 * (fderiv ℝ f x h * fderiv ℝ g x h) + f x * d2 g x h := by
  have hev : (fun y => fderiv ℝ (fun y => f y * g y) y h) =ᶠ[𝓝 x]
      fun y => f y * fderiv ℝ g y h + g y * fderiv ℝ f y h := by
    filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hg] with y hfy hgy
    rw [fderiv_fun_mul hfy hgy]; simp
  rw [d2, hev.fderiv_eq]
  have h1 := differentiableAt_fderiv_apply hf h
  have h2 := differentiableAt_fderiv_apply hg h
  have hf1 : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have H : HasFDerivAt (fun y => f y * fderiv ℝ g y h + g y * fderiv ℝ f y h) _ x :=
    (hf1.hasFDerivAt.mul h2.hasFDerivAt).add (hg1.hasFDerivAt.mul h1.hasFDerivAt)
  rw [H.fderiv]
  simp [d2]; ring

lemma d2_comp {u : R3 → ℝ} {K : R3 → R3} {x : R3} (hu : ContDiffAt ℝ 2 u (K x))
    (hK : ContDiffAt ℝ 2 K x) (h : R3) :
    d2 (fun y => u (K y)) x h =
      fderiv ℝ (fderiv ℝ u) (K x) (fderiv ℝ K x h) (fderiv ℝ K x h) +
        fderiv ℝ u (K x) (d2 K x h) := by
  have hKc : ContinuousAt K x := hK.continuousAt
  have hu' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u (K y) :=
    hKc.eventually (eventually_differentiableAt hu)
  have hev : (fun y => fderiv ℝ (fun y => u (K y)) y h) =ᶠ[𝓝 x]
      fun y => fderiv ℝ u (K y) (fderiv ℝ K y h) := by
    filter_upwards [hu', eventually_differentiableAt hK] with y huy hKy
    rw [show (fun y => u (K y)) = u ∘ K from rfl, fderiv_comp y huy hKy]; rfl
  rw [d2, hev.fderiv_eq]
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) (K x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hK1 : DifferentiableAt ℝ K x := hK.differentiableAt (by norm_num)
  have hc : DifferentiableAt ℝ (fun y => fderiv ℝ u (K y)) x := hdu.comp x hK1
  rw [fderiv_clm_apply hc (differentiableAt_fderiv_apply hK h)]
  rw [show (fun y => fderiv ℝ u (K y)) = fderiv ℝ u ∘ K from rfl, fderiv_comp x hdu hK1]
  simp [d2]; ring


/-- The Kelvin amplitude `ρ(x) = ‖x - x₀‖⁻¹`. -/
def kAmp (x₀ : R3) (y : R3) : ℝ := ‖y - x₀‖⁻¹

lemma kelvin_eq (x₀ : R3) (R : ℝ) :
    kelvin x₀ R = fun y => x₀ + (R ^ 2 * kAmp x₀ y ^ 2) • (y - x₀) := by
  funext y; simp [kelvin, kAmp, div_eq_mul_inv, inv_pow]

lemma contDiffAt_kAmp {x₀ x : R3} (hx : x ≠ x₀) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (kAmp x₀) x := by
  have h0 : x - x₀ ≠ 0 := sub_ne_zero.2 hx
  have h1 : ContDiffAt ℝ n (fun y : R3 => ‖y - x₀‖) x :=
    (contDiffAt_norm ℝ h0).comp x (contDiffAt_id.sub contDiffAt_const)
  exact h1.inv (norm_ne_zero_iff.2 h0)

lemma contDiffAt_kelvin {x₀ x : R3} (R : ℝ) (hx : x ≠ x₀) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (kelvin x₀ R) x := by
  rw [kelvin_eq]
  exact contDiffAt_const.add
    ((contDiffAt_const.mul ((contDiffAt_kAmp hx).pow 2)).smul (contDiffAt_id.sub contDiffAt_const))

lemma hasFDerivAt_inner_sub (x₀ x h : R3) :
    HasFDerivAt (fun y : R3 => ⟪y - x₀, h⟫) (innerSL ℝ h) x := by
  have := ((hasFDerivAt_id x).sub_const x₀).inner ℝ (hasFDerivAt_const h x)
  exact this.congr_fderiv (by ext k; simp [fderivInnerCLM_apply, real_inner_comm])

lemma hasFDerivAt_kAmp {x₀ x : R3} (hx : x ≠ x₀) :
    HasFDerivAt (kAmp x₀) ((-kAmp x₀ x ^ 3) • innerSL ℝ (x - x₀)) x := by
  have h0 : x - x₀ ≠ 0 := sub_ne_zero.2 hx
  have hn : 0 < ‖x - x₀‖ := norm_pos_iff.2 h0
  have h1 := ((hasFDerivAt_id x).sub_const x₀).norm_sq
  have hs := h1.sqrt (by simpa using h0)
  have hne : Real.sqrt (‖id x - x₀‖ ^ 2) ≠ 0 := by simpa using h0
  have h2 := (hasDerivAt_inv hne).comp_hasFDerivAt x hs
  have hf : kAmp x₀ = (fun t : ℝ => t⁻¹) ∘ fun y => Real.sqrt (‖id y - x₀‖ ^ 2) := by
    funext y; simp [kAmp, Real.sqrt_sq (norm_nonneg _)]
  rw [hf]
  refine h2.congr_fderiv ?_
  ext k
  simp [Real.sqrt_sq (norm_nonneg _)]
  field_simp

lemma fderiv_kAmp_apply {x₀ x : R3} (hx : x ≠ x₀) (h : R3) :
    fderiv ℝ (kAmp x₀) x h = -kAmp x₀ x ^ 3 * ⟪x - x₀, h⟫ := by
  rw [(hasFDerivAt_kAmp hx).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]

lemma kAmp_sq_mul_norm_sq {x₀ x : R3} (hx : x ≠ x₀) : kAmp x₀ x ^ 2 * ‖x - x₀‖ ^ 2 = 1 := by
  have hn : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  simp [kAmp]; field_simp

lemma d2_kAmp {x₀ x : R3} (hx : x ≠ x₀) (h : R3) :
    d2 (kAmp x₀) x h = -‖h‖ ^ 2 * kAmp x₀ x ^ 3 + 3 * ⟪x - x₀, h⟫ ^ 2 * kAmp x₀ x ^ 5 := by
  have hopen : IsOpen {y : R3 | y ≠ x₀} := isOpen_ne
  have hev : (fun y => fderiv ℝ (kAmp x₀) y h) =ᶠ[𝓝 x]
      fun y => -kAmp x₀ y ^ 3 * ⟪y - x₀, h⟫ := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact fderiv_kAmp_apply hy h
  rw [d2, hev.fderiv_eq]
  have H : HasFDerivAt (fun y => -kAmp x₀ y ^ 3 * ⟪y - x₀, h⟫) _ x :=
    (((hasFDerivAt_kAmp hx).pow 3).neg).mul (hasFDerivAt_inner_sub x₀ x h)
  rw [H.fderiv]
  simp
  simp only [inner_sub_right, real_inner_comm h]
  ring

/-- `DK(x) h = R² ρ² h - 2 R² ρ⁴ ⟨x - x₀, h⟩ (x - x₀)`. -/
def kelvinD (x₀ : R3) (R : ℝ) (y h : R3) : R3 :=
  (R ^ 2 * kAmp x₀ y ^ 2) • h - (2 * R ^ 2 * kAmp x₀ y ^ 4 * ⟪y - x₀, h⟫) • (y - x₀)

lemma fderiv_kelvin_apply {x₀ x : R3} (R : ℝ) (hx : x ≠ x₀) (h : R3) :
    fderiv ℝ (kelvin x₀ R) x h = kelvinD x₀ R x h := by
  rw [kelvin_eq]
  have H : HasFDerivAt (fun y => x₀ + (R ^ 2 * kAmp x₀ y ^ 2) • (y - x₀)) _ x :=
    (((hasFDerivAt_kAmp hx).pow 2).const_mul (R ^ 2)).smul ((hasFDerivAt_id x).sub_const x₀)
      |>.const_add x₀
  rw [H.fderiv]
  simp [kelvinD]
  simp only [inner_sub_right, real_inner_comm h]
  module

lemma d2_kelvin {x₀ x : R3} (R : ℝ) (hx : x ≠ x₀) (h : R3) :
    d2 (kelvin x₀ R) x h =
      (-4 * R ^ 2 * kAmp x₀ x ^ 4 * ⟪x - x₀, h⟫) • h +
        (-2 * R ^ 2 * kAmp x₀ x ^ 4 * ‖h‖ ^ 2 + 8 * R ^ 2 * kAmp x₀ x ^ 6 * ⟪x - x₀, h⟫ ^ 2) •
          (x - x₀) := by
  have hopen : IsOpen {y : R3 | y ≠ x₀} := isOpen_ne
  have hev : (fun y => fderiv ℝ (kelvin x₀ R) y h) =ᶠ[𝓝 x] fun y => kelvinD x₀ R y h := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact fderiv_kelvin_apply R hy h
  rw [d2, hev.fderiv_eq]
  have hA := hasFDerivAt_kAmp hx
  have H : HasFDerivAt (fun y => kelvinD x₀ R y h) _ x :=
    (((hA.pow 2).const_mul (R ^ 2)).smul_const h).sub
      ((((hA.pow 4).const_mul (2 * R ^ 2)).mul (hasFDerivAt_inner_sub x₀ x h)).smul
        ((hasFDerivAt_id x).sub_const x₀))
  rw [H.fderiv]
  simp
  simp only [inner_sub_right, real_inner_comm h]
  module

end Covariance

section Sums
variable (b : OrthonormalBasis (Fin 3) ℝ R3) (y : R3)

lemma sum_inner_smul_basis : ∑ i, ⟪y, b i⟫ • b i = y := by
  conv_rhs => rw [← b.sum_repr' y]
  simp [real_inner_comm]

lemma sum_inner_sq_basis : ∑ i, ⟪y, b i⟫ ^ 2 = ‖y‖ ^ 2 := by
  have := b.sum_inner_mul_inner y y
  rw [real_inner_self_eq_norm_sq] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (b i) y]; ring

lemma sum_norm_sq_basis : ∑ i, ‖b i‖ ^ 2 = 3 := by
  simp [b.orthonormal.1]

lemma sum_bilin_kelvinD (B : R3 →L[ℝ] R3 →L[ℝ] ℝ) (c1 c2 : ℝ) :
    ∑ i, B (c1 • b i - (c2 * ⟪y, b i⟫) • y) (c1 • b i - (c2 * ⟪y, b i⟫) • y) =
      c1 ^ 2 * ∑ i, B (b i) (b i) - 2 * c1 * c2 * B y y + c2 ^ 2 * ‖y‖ ^ 2 * B y y := by
  have hB1 : ∑ i, ⟪y, b i⟫ * B (b i) y = B y y := by
    have := congrArg (fun z => B z y) (sum_inner_smul_basis b y)
    simpa [map_sum] using this
  have hB2 : ∑ i, ⟪y, b i⟫ * B y (b i) = B y y := by
    have := congrArg (fun z => B y z) (sum_inner_smul_basis b y)
    simpa [map_sum] using this
  have hterm : ∀ i, B (c1 • b i - (c2 * ⟪y, b i⟫) • y) (c1 • b i - (c2 * ⟪y, b i⟫) • y) =
      c1 ^ 2 * B (b i) (b i) - c1 * c2 * (⟪y, b i⟫ * B (b i) y) -
        c1 * c2 * (⟪y, b i⟫ * B y (b i)) + c2 ^ 2 * ⟪y, b i⟫ ^ 2 * B y y := by
    intro i
    simp only [map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hB1, hB2, sum_inner_sq_basis]
  ring

end Sums

/-- **Exact conformal covariance of the Laplacian under the Kelvin inversion (3D).**
`Δ(‖x - x₀‖⁻¹ · u ∘ K)(x) = R⁴ ‖x - x₀‖⁻⁵ (Δu)(K x)`, i.e.
`Δ(‖x - x₀‖⁻¹ (u ∘ K)) = (R / ‖x - x₀‖)⁴ · ‖x - x₀‖⁻¹ · (Δu ∘ K)`. -/
theorem laplacian_kelvin {x₀ x : R3} (R : ℝ) (hx : x ≠ x₀) {u : R3 → ℝ}
    (hu : ContDiffAt ℝ 2 u (kelvin x₀ R x)) :
    Laplacian.laplacian (fun y => kAmp x₀ y * u (kelvin x₀ R y)) x =
      R ^ 4 * kAmp x₀ x ^ 5 * Laplacian.laplacian u (kelvin x₀ R x) := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hK : ContDiffAt ℝ 2 (kelvin x₀ R) x := contDiffAt_kelvin R hx
  have hA : ContDiffAt ℝ 2 (kAmp x₀) x := contDiffAt_kAmp hx
  have huK : ContDiffAt ℝ 2 (fun y => u (kelvin x₀ R y)) x := hu.comp x hK
  have hv : ContDiffAt ℝ 2 (fun y => kAmp x₀ y * u (kelvin x₀ R y)) x := hA.mul huK
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_diag hv, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hu1 : DifferentiableAt ℝ u (kelvin x₀ R x) := hu.differentiableAt (by norm_num)
  have hK1 : DifferentiableAt ℝ (kelvin x₀ R) x := hK.differentiableAt (by norm_num)
  have hDuK : ∀ h, fderiv ℝ (fun y => u (kelvin x₀ R y)) x h =
      fderiv ℝ u (kelvin x₀ R x) (kelvinD x₀ R x h) := by
    intro h
    rw [show (fun y => u (kelvin x₀ R y)) = u ∘ kelvin x₀ R from rfl, fderiv_comp x hu1 hK1]
    simp [fderiv_kelvin_apply R hx]
  set ρ := kAmp x₀ x
  set yv := x - x₀
  set G := fderiv ℝ u (kelvin x₀ R x)
  set B := fderiv ℝ (fderiv ℝ u) (kelvin x₀ R x)
  set U := u (kelvin x₀ R x)
  have hρy : ρ ^ 2 * ‖yv‖ ^ 2 = 1 := kAmp_sq_mul_norm_sq hx
  have hterm : ∀ i, d2 (fun y => kAmp x₀ y * u (kelvin x₀ R y)) x (b i) =
      U * d2 (kAmp x₀) x (b i) +
        G ((2 * fderiv ℝ (kAmp x₀) x (b i)) • kelvinD x₀ R x (b i) + ρ • d2 (kelvin x₀ R) x (b i)) +
        ρ * B (kelvinD x₀ R x (b i)) (kelvinD x₀ R x (b i)) := by
    intro i
    rw [d2_mul hA huK, d2_comp hu hK, hDuK, fderiv_kelvin_apply R hx]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  -- scalar part
  have hS : ∑ i, d2 (kAmp x₀) x (b i) = 0 := by
    simp only [d2_kAmp hx, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_neg_distrib, sum_norm_sq_basis, sum_inner_sq_basis]
    have : ρ ^ 5 * ‖yv‖ ^ 2 = ρ ^ 3 := by
      calc ρ ^ 5 * ‖yv‖ ^ 2 = ρ ^ 3 * (ρ ^ 2 * ‖yv‖ ^ 2) := by ring
        _ = ρ ^ 3 := by rw [hρy, mul_one]
    linear_combination (3 : ℝ) * this
  -- vector part
  have hV : ∑ i, ((2 * fderiv ℝ (kAmp x₀) x (b i)) • kelvinD x₀ R x (b i) +
      ρ • d2 (kelvin x₀ R) x (b i)) = 0 := by
    have hnorm : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
    have hexp : ∀ i, (2 * fderiv ℝ (kAmp x₀) x (b i)) • kelvinD x₀ R x (b i) +
        ρ • d2 (kelvin x₀ R) x (b i) =
        ((-2 * R ^ 2 * ρ ^ 5 - 4 * R ^ 2 * ρ ^ 5) * ⟪yv, b i⟫) • b i +
          ((4 * R ^ 2 * ρ ^ 7 + 8 * R ^ 2 * ρ ^ 7) * ⟪yv, b i⟫ ^ 2 - 2 * R ^ 2 * ρ ^ 5) • yv := by
      intro i
      rw [fderiv_kAmp_apply hx, d2_kelvin R hx, kelvinD, hnorm i]
      module
    rw [Finset.sum_congr rfl (fun i _ => hexp i), Finset.sum_add_distrib, ← Finset.sum_smul]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, sum_inner_smul_basis, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_inner_sq_basis]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← add_smul]
    have : (-2 * R ^ 2 * ρ ^ 5 - 4 * R ^ 2 * ρ ^ 5) +
        ((4 * R ^ 2 * ρ ^ 7 + 8 * R ^ 2 * ρ ^ 7) * ‖yv‖ ^ 2 -
          (3 : ℕ) * (2 * R ^ 2 * ρ ^ 5)) = 0 := by
      have h7 : ρ ^ 7 * ‖yv‖ ^ 2 = ρ ^ 5 := by
        calc ρ ^ 7 * ‖yv‖ ^ 2 = ρ ^ 5 * (ρ ^ 2 * ‖yv‖ ^ 2) := by ring
          _ = ρ ^ 5 := by rw [hρy, mul_one]
      push_cast
      linear_combination (12 * R ^ 2) * h7
    rw [this, zero_smul]
  -- bilinear part
  have hK2 : ∀ i, kelvinD x₀ R x (b i) =
      (R ^ 2 * ρ ^ 2) • b i - (2 * R ^ 2 * ρ ^ 4 * ⟪yv, b i⟫) • yv := fun i => rfl
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← map_sum, ← Finset.mul_sum, ← Finset.mul_sum, hS, hV, map_zero, mul_zero, zero_add, zero_add]
  simp only [hK2]
  rw [sum_bilin_kelvinD b yv B]
  have h8 : ρ ^ 8 * ‖yv‖ ^ 2 = ρ ^ 6 := by
    calc ρ ^ 8 * ‖yv‖ ^ 2 = ρ ^ 6 * (ρ ^ 2 * ‖yv‖ ^ 2) := by ring
      _ = ρ ^ 6 := by rw [hρy, mul_one]
  linear_combination (4 * R ^ 4 * ρ * B yv yv) * h8

/-- **Schrödinger covariance.** With the transformed potential `q̃ = R⁴ ρ⁴ (q ∘ K)`,
`(-Δ + q̃)(ρ · u ∘ K) = R⁴ ρ⁵ ((-Δ + q) u) ∘ K`, `ρ = ‖x - x₀‖⁻¹`. -/
theorem schrodinger_kelvin {x₀ x : R3} (R : ℝ) (hx : x ≠ x₀) {u : R3 → ℝ} (q : R3 → ℝ)
    (hu : ContDiffAt ℝ 2 u (kelvin x₀ R x)) :
    -Laplacian.laplacian (fun y => kAmp x₀ y * u (kelvin x₀ R y)) x +
        (R ^ 4 * kAmp x₀ x ^ 4 * q (kelvin x₀ R x)) * (kAmp x₀ x * u (kelvin x₀ R x)) =
      R ^ 4 * kAmp x₀ x ^ 5 *
        (-Laplacian.laplacian u (kelvin x₀ R x) + q (kelvin x₀ R x) * u (kelvin x₀ R x)) := by
  rw [laplacian_kelvin R hx hu]; ring

/-- The same covariance written with the norm: `Δ(r⁻¹ u∘K) = (R/r)⁴ · r⁻¹ · (Δu)∘K`. -/
theorem laplacian_kelvin_norm {x₀ x : R3} (R : ℝ) (hx : x ≠ x₀) {u : R3 → ℝ}
    (hu : ContDiffAt ℝ 2 u (kelvin x₀ R x)) :
    Laplacian.laplacian (fun y => ‖y - x₀‖⁻¹ * u (kelvin x₀ R y)) x =
      (R / ‖x - x₀‖) ^ 4 * ‖x - x₀‖⁻¹ * Laplacian.laplacian u (kelvin x₀ R x) := by
  have := laplacian_kelvin R hx hu
  simp only [kAmp] at this
  rw [this]; ring

lemma d2_clm (L : R3 →L[ℝ] ℝ) (x h : R3) : d2 (fun y => L y) x h = 0 := by
  have : (fun y => fderiv ℝ (fun y => L y) y h) = fun _ => L h := by
    funext y; rw [show (fun y => L y) = ⇑L from rfl, L.fderiv]
  rw [d2, this, fderiv_const_apply]; rfl

/-- `Δ (z₀²) = 2`. -/
lemma laplacian_coord_sq (z : R3) :
    Laplacian.laplacian (fun w : R3 => w 0 * w 0) z = 2 := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  set L : R3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have hL : ContDiffAt ℝ 2 (fun w : R3 => L w) z := L.contDiff.contDiffAt
  have hf : (fun w : R3 => w 0 * w 0) = fun w => L w * L w := rfl
  have hc : ContDiffAt ℝ 2 (fun w : R3 => L w * L w) z := hL.mul hL
  rw [hf, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_diag hc, d2_mul hL hL, d2_clm, L.fderiv]
  simp [b, L]

/-- **The brief's covariance is false**: `-Δ(r⁻¹ u∘K) = (R/r)⁴ ((-Δ u) ∘ K)` fails already for
`x₀ = 0`, `R = 1`, `u(z) = z₀²` at `x = (2, 0, 0)` (left side `-1/16`, right side `-1/8`). -/
theorem brief_kelvin_covariance_false :
    ¬ ∀ (x₀ x : R3) (R : ℝ) (u : R3 → ℝ), x ≠ x₀ → ContDiff ℝ 2 u →
      -Laplacian.laplacian (fun y => ‖y - x₀‖⁻¹ * u (kelvin x₀ R y)) x =
        (R / ‖x - x₀‖) ^ 4 * (-Laplacian.laplacian u (kelvin x₀ R x)) := by
  intro H
  set x : R3 := EuclideanSpace.single 0 2
  have hx : x ≠ 0 := by
    intro h; have := congrArg (fun v : R3 => v 0) h; simp [x] at this
  have hu : ContDiff ℝ 2 (fun w : R3 => w 0 * w 0) :=
    ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).mul
      ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff)
  have h1 := H 0 x 1 _ hx hu
  rw [laplacian_kelvin_norm 1 hx hu.contDiffAt, laplacian_coord_sq] at h1
  have hn : ‖x - 0‖ = 2 := by simp [x]
  rw [hn] at h1
  norm_num at h1

/-! ## Section 5 — The 3D link: vanishing on the sphere and the radial gluing condition -/

/-- Radial projection onto the sphere `‖y - x₀‖ = R`. -/
noncomputable def sphProj (x₀ : R3) (R : ℝ) (y : R3) : R3 := x₀ + (R * kAmp x₀ y) • (y - x₀)

lemma contDiffAt_sphProj {x₀ x : R3} (R : ℝ) (hx : x ≠ x₀) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (sphProj x₀ R) x :=
  contDiffAt_const.add
    ((contDiffAt_const.mul (contDiffAt_kAmp hx)).smul (contDiffAt_id.sub contDiffAt_const))

lemma norm_sphProj_sub {x₀ y : R3} {R : ℝ} (hR : 0 < R) (hy : y ≠ x₀) :
    ‖sphProj x₀ R y - x₀‖ = R := by
  have hn : 0 < ‖y - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  rw [sphProj, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, kAmp,
    abs_of_pos (by positivity)]
  field_simp

lemma sphProj_of_norm {x₀ x : R3} {R : ℝ} (hx : ‖x - x₀‖ = R) (hR : 0 < R) :
    sphProj x₀ R x = x := by
  rw [sphProj, kAmp, hx, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]

/-- `DP(y) h = R ρ h - R ρ³ ⟨y - x₀, h⟩ (y - x₀)`. -/
noncomputable def sphProjD (x₀ : R3) (R : ℝ) (y h : R3) : R3 :=
  (R * kAmp x₀ y) • h - (R * kAmp x₀ y ^ 3 * ⟪y - x₀, h⟫) • (y - x₀)

lemma fderiv_sphProj_apply {x₀ x : R3} (R : ℝ) (hx : x ≠ x₀) (h : R3) :
    fderiv ℝ (sphProj x₀ R) x h = sphProjD x₀ R x h := by
  have H : HasFDerivAt (fun y => x₀ + (R * kAmp x₀ y) • (y - x₀)) _ x :=
    (((hasFDerivAt_kAmp hx).const_mul R).smul ((hasFDerivAt_id x).sub_const x₀)).const_add x₀
  rw [show sphProj x₀ R = fun y => x₀ + (R * kAmp x₀ y) • (y - x₀) from rfl, H.fderiv]
  simp [sphProjD]
  simp only [inner_sub_right, real_inner_comm h]
  module

lemma d2_sphProj {x₀ x : R3} (R : ℝ) (hx : x ≠ x₀) (h : R3) :
    d2 (sphProj x₀ R) x h =
      (-2 * R * kAmp x₀ x ^ 3 * ⟪x - x₀, h⟫) • h +
        (3 * R * kAmp x₀ x ^ 5 * ⟪x - x₀, h⟫ ^ 2 - R * kAmp x₀ x ^ 3 * ‖h‖ ^ 2) • (x - x₀) := by
  have hopen : IsOpen {y : R3 | y ≠ x₀} := isOpen_ne
  have hev : (fun y => fderiv ℝ (sphProj x₀ R) y h) =ᶠ[𝓝 x] fun y => sphProjD x₀ R y h := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact fderiv_sphProj_apply R hy h
  rw [d2, hev.fderiv_eq]
  have hA := hasFDerivAt_kAmp hx
  have H : HasFDerivAt (fun y => sphProjD x₀ R y h) _ x :=
    ((hA.const_mul R).smul_const h).sub
      ((((hA.pow 3).const_mul R).mul (hasFDerivAt_inner_sub x₀ x h)).smul
        ((hasFDerivAt_id x).sub_const x₀))
  rw [H.fderiv]
  simp
  simp only [inner_sub_right, real_inner_comm h]
  module

/-- A function vanishing on the sphere has zero second derivative after radial projection. -/
lemma d2_comp_sphProj_eq_zero {x₀ x : R3} {R : ℝ} (hR : 0 < R) (hx : x ≠ x₀) {u : R3 → ℝ}
    (h0 : ∀ y, ‖y - x₀‖ = R → u y = 0) (h : R3) :
    d2 (fun y => u (sphProj x₀ R y)) x h = 0 := by
  have hopen : IsOpen {y : R3 | y ≠ x₀} := isOpen_ne
  have hz : ∀ y, y ≠ x₀ → (fun y => u (sphProj x₀ R y)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    intro y hy
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact h0 _ (norm_sphProj_sub hR hz)
  have hev : (fun y => fderiv ℝ (fun y => u (sphProj x₀ R y)) y h) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [(hz y hy).fderiv_eq]; simp
  rw [d2, hev.fderiv_eq]; simp

/-- **Laplacian on the sphere of a function vanishing there.** If `u` is `C²` at a point `x` of
the sphere `‖x - x₀‖ = R` and `u = 0` on the sphere, then with `w = x - x₀`,
`R² Δu(x) = D²u(x)(w, w) + 2 Du(x) w`: the tangential second derivatives are fixed by the
normal first derivative. -/
theorem laplacian_of_vanish_on_sphere {x₀ x : R3} {R : ℝ} (hR : 0 < R) (hx : ‖x - x₀‖ = R)
    {u : R3 → ℝ} (hu : ContDiffAt ℝ 2 u x) (h0 : ∀ y, ‖y - x₀‖ = R → u y = 0) :
    R ^ 2 * Laplacian.laplacian u x =
      fderiv ℝ (fderiv ℝ u) x (x - x₀) (x - x₀) + 2 * fderiv ℝ u x (x - x₀) := by
  have hxne : x ≠ x₀ := by
    intro h; rw [h, sub_self, norm_zero] at hx; exact hR.ne' hx.symm
  have hR0 : R ≠ 0 := hR.ne'
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hPx : sphProj x₀ R x = x := sphProj_of_norm hx hR
  have hu' : ContDiffAt ℝ 2 u (sphProj x₀ R x) := by rw [hPx]; exact hu
  have hP : ContDiffAt ℝ 2 (sphProj x₀ R) x := contDiffAt_sphProj R hxne
  have hk : kAmp x₀ x = R⁻¹ := by simp [kAmp, hx]
  have hnorm : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hterm : ∀ i, fderiv ℝ (fderiv ℝ u) x (sphProjD x₀ R x (b i)) (sphProjD x₀ R x (b i)) +
      fderiv ℝ u x (d2 (sphProj x₀ R) x (b i)) = 0 := by
    intro i
    have := d2_comp_sphProj_eq_zero hR hxne h0 (b i)
    rw [d2_comp hu' hP, fderiv_sphProj_apply R hxne, hPx] at this
    exact this
  have hD : ∀ i, sphProjD x₀ R x (b i) =
      (1 : ℝ) • b i - (R⁻¹ ^ 2 * ⟪x - x₀, b i⟫) • (x - x₀) := by
    intro i
    rw [sphProjD, hk]
    congr 2
    · field_simp
    · field_simp
  have hexp : ∀ i, d2 (sphProj x₀ R) x (b i) =
      ((-2 * R⁻¹ ^ 2) * ⟪x - x₀, b i⟫) • b i +
        ((3 * R⁻¹ ^ 4) * ⟪x - x₀, b i⟫ ^ 2 - R⁻¹ ^ 2) • (x - x₀) := by
    intro i
    rw [d2_sphProj R hxne, hk, hnorm i]
    congr 2
    · field_simp
    · field_simp
  have hV : ∑ i, d2 (sphProj x₀ R) x (b i) = (-2 * R⁻¹ ^ 2) • (x - x₀) := by
    rw [Finset.sum_congr rfl (fun i _ => hexp i), Finset.sum_add_distrib, ← Finset.sum_smul]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, ← Finset.smul_sum, sum_inner_smul_basis, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_inner_sq_basis]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hc : 3 * R⁻¹ ^ 4 * R ^ 2 - ((3 : ℕ) : ℝ) * R⁻¹ ^ 2 = 0 := by
      push_cast; field_simp; ring
    rw [hx, hc, zero_smul, add_zero, smul_smul]
  have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [Finset.sum_add_distrib, Finset.sum_const_zero] at hsum
  simp only [hD] at hsum
  rw [sum_bilin_kelvinD b (x - x₀) (fderiv ℝ (fderiv ℝ u) x), ← map_sum, hV, map_smul,
    smul_eq_mul, hx] at hsum
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp at hsum
  linear_combination hsum

lemma hasDerivAt_line (x₀ ν : R3) (t : ℝ) : HasDerivAt (fun s : ℝ => x₀ + s • ν) ν t := by
  simpa using ((hasDerivAt_id t).smul_const ν).const_add x₀

/-- **The 3D link (radial form).** For `u` vanishing on the sphere and `C²` at the point
`x₀ + R ν` (`‖ν‖ = 1`), the Laplacian there equals the radial operator `f''(R) + (2/R) f'(R)`
of the ray profile `f(t) = u(x₀ + t ν)`, whose derivative is `f'(t) = Du(x₀ + t ν) ν`. -/
theorem laplacian_eq_radial_of_vanish_on_sphere {x₀ ν : R3} {R : ℝ} (hR : 0 < R) (hν : ‖ν‖ = 1)
    {u : R3 → ℝ} (hu : ContDiffAt ℝ 2 u (x₀ + R • ν)) (h0 : ∀ y, ‖y - x₀‖ = R → u y = 0) :
    (∀ᶠ t in 𝓝 R, HasDerivAt (fun t => u (x₀ + t • ν)) (fderiv ℝ u (x₀ + t • ν) ν) t) ∧
      HasDerivAt (fun t => fderiv ℝ u (x₀ + t • ν) ν)
        (fderiv ℝ (fderiv ℝ u) (x₀ + R • ν) ν ν) R ∧
      Laplacian.laplacian u (x₀ + R • ν) =
        fderiv ℝ (fderiv ℝ u) (x₀ + R • ν) ν ν + 2 * fderiv ℝ u (x₀ + R • ν) ν / R := by
  have hc : ContinuousAt (fun s : ℝ => x₀ + s • ν) R := (hasDerivAt_line x₀ ν R).continuousAt
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hc.eventually (eventually_differentiableAt hu)] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line x₀ ν t)
  · have hd : DifferentiableAt ℝ (fderiv ℝ u) (x₀ + R • ν) :=
      (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have H1 : HasDerivAt (fun t : ℝ => fderiv ℝ u (x₀ + t • ν))
        (fderiv ℝ (fderiv ℝ u) (x₀ + R • ν) ν) R :=
      hd.hasFDerivAt.comp_hasDerivAt (x := R) (hasDerivAt_line x₀ ν R)
    have H2 := H1.clm_apply (hasDerivAt_const R ν)
    simpa using H2
  · have hx : ‖x₀ + R • ν - x₀‖ = R := by
      rw [add_sub_cancel_left, norm_smul, hν, Real.norm_eq_abs, abs_of_pos hR, mul_one]
    have := laplacian_of_vanish_on_sphere hR hx hu h0
    rw [add_sub_cancel_left, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_apply, smul_eq_mul] at this
    have hR0 : R ≠ 0 := hR.ne'
    calc Laplacian.laplacian u (x₀ + R • ν)
        = R⁻¹ ^ 2 * (R ^ 2 * Laplacian.laplacian u (x₀ + R • ν)) := by field_simp
      _ = _ := by rw [this]; field_simp

/-- **Second-order gluing of the odd Kelvin reflection from the PDE.** Let `u` vanish on the
sphere, be `C²` at `x₀ + R ν`, and satisfy `Δu = q u` there. Then along the ray, the derivative
of the odd Kelvin-reflected profile is differentiable at the sphere (and it IS the derivative
of the glued profile near the sphere). -/
theorem kelvinOdd_secondOrder_of_pde {x₀ ν : R3} {R : ℝ} (hR : 0 < R) (hν : ‖ν‖ = 1)
    {u q : R3 → ℝ} (hu : ContDiffAt ℝ 2 u (x₀ + R • ν)) (h0 : ∀ y, ‖y - x₀‖ = R → u y = 0)
    (hpde : Laplacian.laplacian u (x₀ + R • ν) = q (x₀ + R • ν) * u (x₀ + R • ν)) :
    (∀ᶠ t in 𝓝 R, HasDerivAt (kelvinOddProfile R fun t => u (x₀ + t • ν))
        (kelvinOddDeriv R (fun t => u (x₀ + t • ν)) (fun t => fderiv ℝ u (x₀ + t • ν) ν) t) t) ∧
      ∃ E, HasDerivAt
        (kelvinOddDeriv R (fun t => u (x₀ + t • ν)) (fun t => fderiv ℝ u (x₀ + t • ν) ν)) E R := by
  obtain ⟨hf', he, hΔ⟩ := laplacian_eq_radial_of_vanish_on_sphere hR hν hu h0
  have hx : ‖x₀ + R • ν - x₀‖ = R := by
    rw [add_sub_cancel_left, norm_smul, hν, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have hf0 : (fun t => u (x₀ + t • ν)) R = 0 := h0 _ hx
  refine ⟨kelvinOddProfile_hasDerivAt_near hR hf' hf0, ?_⟩
  refine (kelvinOddDeriv_hasDerivAt_iff hR hf' he hf0).2 ?_
  have hz : u (x₀ + R • ν) = 0 := hf0
  rw [hz, mul_zero] at hpde
  rw [hpde] at hΔ
  linarith

/-! ## Section 6 — Full `C²` gluing of the odd Kelvin reflection in `ℝ³` -/

section Glue
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gluing across the sphere `‖y - c‖ = R`: `f₁` on the closed ball, `f₂` outside. -/
noncomputable def sphGlue (c : R3) (R : ℝ) (f₁ f₂ : R3 → E) (y : R3) : E :=
  if ‖y - c‖ ≤ R then f₁ y else f₂ y

lemma continuous_norm_sub (c : R3) : Continuous fun y : R3 => ‖y - c‖ :=
  (continuous_id.sub continuous_const).norm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma sphGlue_eventuallyEq_inner {c x : R3} {R : ℝ} (f₁ f₂ : R3 → E) (hx : ‖x - c‖ < R) :
    sphGlue c R f₁ f₂ =ᶠ[𝓝 x] f₁ := by
  filter_upwards [(continuous_norm_sub c).continuousAt.eventually (gt_mem_nhds hx)] with y hy
  simp [sphGlue, hy.le]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma sphGlue_eventuallyEq_outer {c x : R3} {R : ℝ} (f₁ f₂ : R3 → E) (hx : R < ‖x - c‖) :
    sphGlue c R f₁ f₂ =ᶠ[𝓝 x] f₂ := by
  filter_upwards [(continuous_norm_sub c).continuousAt.eventually (lt_mem_nhds hx)] with y hy
  simp [sphGlue, not_le.2 hy]

/-- Differentiability of a glued function when the two germs share a derivative. -/
lemma hasFDerivAt_sphGlue {c x : R3} {R : ℝ} {f₁ f₂ : R3 → E} {D : R3 →L[ℝ] E}
    (h1 : ‖x - c‖ ≤ R → HasFDerivAt f₁ D x) (h2 : R ≤ ‖x - c‖ → HasFDerivAt f₂ D x)
    (heq : ‖x - c‖ = R → f₁ x = f₂ x) : HasFDerivAt (sphGlue c R f₁ f₂) D x := by
  rcases lt_trichotomy ‖x - c‖ R with h | h | h
  · exact (h1 h.le).congr_of_eventuallyEq (sphGlue_eventuallyEq_inner f₁ f₂ h)
  · have hd1 := h1 h.le
    have hd2 := h2 h.ge
    have hFx : sphGlue c R f₁ f₂ x = f₁ x := by simp [sphGlue, h]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd1 hd2 ⊢
    rw [Asymptotics.isLittleO_iff] at hd1 hd2 ⊢
    intro ε hε
    filter_upwards [hd1 hε, hd2 hε] with k hk1 hk2
    by_cases hle : ‖x + k - c‖ ≤ R
    · rw [show sphGlue c R f₁ f₂ (x + k) = f₁ (x + k) by simp [sphGlue, hle], hFx]; exact hk1
    · rw [show sphGlue c R f₁ f₂ (x + k) = f₂ (x + k) by simp [sphGlue, hle], hFx, heq h]
      exact hk2
  · exact (h2 h.le).congr_of_eventuallyEq (sphGlue_eventuallyEq_outer f₁ f₂ h)

omit [NormedSpace ℝ E] in
lemma continuousAt_sphGlue {c x : R3} {R : ℝ} {f₁ f₂ : R3 → E}
    (h1 : ‖x - c‖ ≤ R → ContinuousAt f₁ x) (h2 : R ≤ ‖x - c‖ → ContinuousAt f₂ x)
    (heq : ‖x - c‖ = R → f₁ x = f₂ x) : ContinuousAt (sphGlue c R f₁ f₂) x := by
  rcases lt_trichotomy ‖x - c‖ R with h | h | h
  · exact (h1 h.le).congr (sphGlue_eventuallyEq_inner f₁ f₂ h).symm
  · have hc1 := h1 h.le
    have hc2 := h2 h.ge
    have hFx : sphGlue c R f₁ f₂ x = f₁ x := by simp [sphGlue, h]
    rw [Metric.continuousAt_iff'] at hc1 hc2 ⊢
    intro ε hε
    filter_upwards [hc1 ε hε, hc2 ε hε] with y hy1 hy2
    rw [hFx]
    by_cases hle : ‖y - c‖ ≤ R
    · rw [show sphGlue c R f₁ f₂ y = f₁ y by simp [sphGlue, hle]]; exact hy1
    · rw [show sphGlue c R f₁ f₂ y = f₂ y by simp [sphGlue, hle], heq h]; exact hy2
  · exact (h2 h.le).congr (sphGlue_eventuallyEq_outer f₁ f₂ h).symm

end Glue

/-- **`C²` gluing across a sphere.** If `f₁, f₂` are `C²` on an open set `U` and agree on the
sphere `‖y - c‖ = R` inside `U` to second order (values, first and second derivatives), the
glued function is `C²` at every point of `U`. -/
theorem contDiffAt_sphGlue {c : R3} {R : ℝ} {U : Set R3} (hU : IsOpen U) {f₁ f₂ : R3 → ℝ}
    (hf₁ : ∀ y ∈ U, ContDiffAt ℝ 2 f₁ y) (hf₂ : ∀ y ∈ U, ContDiffAt ℝ 2 f₂ y)
    (h0 : ∀ y ∈ U, ‖y - c‖ = R → f₁ y = f₂ y)
    (h1 : ∀ y ∈ U, ‖y - c‖ = R → fderiv ℝ f₁ y = fderiv ℝ f₂ y)
    (h2 : ∀ y ∈ U, ‖y - c‖ = R → fderiv ℝ (fderiv ℝ f₁) y = fderiv ℝ (fderiv ℝ f₂) y) :
    ∀ x ∈ U, ContDiffAt ℝ 2 (sphGlue c R f₁ f₂) x := by
  have hd1 : ∀ y ∈ U, ∀ f : R3 → ℝ, ContDiffAt ℝ 2 f y → HasFDerivAt f (fderiv ℝ f y) y :=
    fun y _ f hf => (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hd2 : ∀ y ∈ U, ∀ f : R3 → ℝ, ContDiffAt ℝ 2 f y →
      HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
    fun y _ f hf => ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hc2 : ∀ y ∈ U, ∀ f : R3 → ℝ, ContDiffAt ℝ 2 f y →
      ContinuousAt (fderiv ℝ (fderiv ℝ f)) y :=
    fun y _ f hf => ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt
  set F' := sphGlue c R (fderiv ℝ f₁) (fderiv ℝ f₂)
  set F'' := sphGlue c R (fderiv ℝ (fderiv ℝ f₁)) (fderiv ℝ (fderiv ℝ f₂))
  have hF : ∀ y ∈ U, HasFDerivAt (sphGlue c R f₁ f₂) (F' y) y := by
    intro y hy
    apply hasFDerivAt_sphGlue
    · intro hle; rw [show F' y = fderiv ℝ f₁ y by simp [F', sphGlue, hle]]
      exact hd1 y hy f₁ (hf₁ y hy)
    · intro hge
      rcases eq_or_lt_of_le hge with he | hlt
      · rw [show F' y = fderiv ℝ f₁ y by simp [F', sphGlue, he.symm.le], h1 y hy he.symm]
        exact hd1 y hy f₂ (hf₂ y hy)
      · rw [show F' y = fderiv ℝ f₂ y by simp [F', sphGlue, not_le.2 hlt]]
        exact hd1 y hy f₂ (hf₂ y hy)
    · exact h0 y hy
  have hF' : ∀ y ∈ U, HasFDerivAt F' (F'' y) y := by
    intro y hy
    apply hasFDerivAt_sphGlue
    · intro hle; rw [show F'' y = fderiv ℝ (fderiv ℝ f₁) y by simp [F'', sphGlue, hle]]
      exact hd2 y hy f₁ (hf₁ y hy)
    · intro hge
      rcases eq_or_lt_of_le hge with he | hlt
      · rw [show F'' y = fderiv ℝ (fderiv ℝ f₁) y by simp [F'', sphGlue, he.symm.le],
          h2 y hy he.symm]
        exact hd2 y hy f₂ (hf₂ y hy)
      · rw [show F'' y = fderiv ℝ (fderiv ℝ f₂) y by simp [F'', sphGlue, not_le.2 hlt]]
        exact hd2 y hy f₂ (hf₂ y hy)
    · exact h1 y hy
  have hF'' : ContinuousOn F'' U := by
    intro y hy
    exact (continuousAt_sphGlue (fun _ => hc2 y hy f₁ (hf₁ y hy))
      (fun _ => hc2 y hy f₂ (hf₂ y hy)) (h2 y hy)).continuousWithinAt
  intro x hx
  have hUx : U ∈ 𝓝 x := hU.mem_nhds hx
  have key : ContDiffAt ℝ ((1 : ℕ) + 1) (sphGlue c R f₁ f₂) x := by
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨F', ⟨U, hUx, hF⟩, ?_⟩
    have : ContDiffAt ℝ ((0 : ℕ) + 1) F' x := by
      rw [contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨F'', ⟨U, hUx, hF'⟩, ?_⟩
      rw [Nat.cast_zero, contDiffAt_zero]
      exact ⟨U, hUx, hF''⟩
    simpa using this
  simpa [one_add_one_eq_two] using key

/-- The odd Kelvin image `-(R/‖y - c‖) u(K y)`. -/
noncomputable def oddKelvin (c : R3) (R : ℝ) (u : R3 → ℝ) (y : R3) : ℝ :=
  -R * (kAmp c y * u (kelvin c R y))

lemma ne_of_norm_eq {c x : R3} {R : ℝ} (hR : 0 < R) (hx : ‖x - c‖ = R) : x ≠ c := by
  intro h; rw [h, sub_self, norm_zero] at hx; exact hR.ne' hx.symm

/-- On the sphere, `Du(x) h = ⟨x - c, h⟩ / R² · Du(x)(x - c)` for `u` vanishing on the sphere. -/
lemma fderiv_of_vanish_on_sphere {c x : R3} {R : ℝ} (hR : 0 < R) (hx : ‖x - c‖ = R)
    {u : R3 → ℝ} (hu : DifferentiableAt ℝ u x) (h0 : ∀ y, ‖y - c‖ = R → u y = 0) (h : R3) :
    fderiv ℝ u x h = R⁻¹ ^ 2 * ⟪x - c, h⟫ * fderiv ℝ u x (x - c) := by
  have hxne := ne_of_norm_eq hR hx
  have hPx : sphProj c R x = x := sphProj_of_norm hx hR
  have hopen : IsOpen {y : R3 | y ≠ c} := isOpen_ne
  have hz : (fun y => u (sphProj c R y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hxne] with z hz
    exact h0 _ (norm_sphProj_sub hR hz)
  have hP1 : DifferentiableAt ℝ (sphProj c R) x :=
    (contDiffAt_sphProj (n := 1) R hxne).differentiableAt (by norm_num)
  have hu' : DifferentiableAt ℝ u (sphProj c R x) := by rw [hPx]; exact hu
  have hd : fderiv ℝ (fun y => u (sphProj c R y)) x h = 0 := by rw [hz.fderiv_eq]; simp
  rw [show (fun y => u (sphProj c R y)) = u ∘ sphProj c R from rfl, fderiv_comp x hu' hP1,
    ContinuousLinearMap.comp_apply, fderiv_sphProj_apply R hxne, hPx, sphProjD] at hd
  have hk : kAmp c x = R⁻¹ := by simp [kAmp, hx]
  rw [hk, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hd
  have hR0 : R ≠ 0 := hR.ne'
  have : R * R⁻¹ = 1 := mul_inv_cancel₀ hR0
  rw [this, one_mul] at hd
  have e : R * R⁻¹ ^ 3 = R⁻¹ ^ 2 := by field_simp
  rw [e] at hd
  linear_combination hd

lemma d2_const_mul {f : R3 → ℝ} {x : R3} (a : ℝ) (hf : ContDiffAt ℝ 2 f x) (h : R3) :
    d2 (fun y => a * f y) x h = a * d2 f x h := by
  have hev : (fun y => fderiv ℝ (fun y => a * f y) y h) =ᶠ[𝓝 x]
      fun y => a * fderiv ℝ f y h := by
    filter_upwards [eventually_differentiableAt hf] with y hy
    rw [fderiv_const_mul hy]; simp
  rw [d2, hev.fderiv_eq, fderiv_const_mul (differentiableAt_fderiv_apply hf h)]
  simp [d2]

lemma d2_eq_fderiv_fderiv {f : R3 → ℝ} {x : R3} (hf : ContDiffAt ℝ 2 f x) (h : R3) :
    d2 f x h = fderiv ℝ (fderiv ℝ f) x h h := by
  rw [← iteratedFDeriv_two_diag hf, iteratedFDeriv_two_apply]; simp

lemma contDiffAt_oddKelvin {c y : R3} (R : ℝ) (hy : y ≠ c) {u : R3 → ℝ}
    (hu : ContDiffAt ℝ 2 u (kelvin c R y)) : ContDiffAt ℝ 2 (oddKelvin c R u) y :=
  contDiffAt_const.mul ((contDiffAt_kAmp hy).mul (hu.comp y (contDiffAt_kelvin R hy)))

/-- **First-order matching on the sphere.** -/
theorem fderiv_oddKelvin_of_vanish {c x : R3} {R : ℝ} (hR : 0 < R) (hx : ‖x - c‖ = R)
    {u : R3 → ℝ} (hu : ContDiffAt ℝ 2 u x) (h0 : ∀ y, ‖y - c‖ = R → u y = 0) :
    fderiv ℝ (oddKelvin c R u) x = fderiv ℝ u x := by
  have hxne := ne_of_norm_eq hR hx
  have hKx : kelvin c R x = x := (kelvin_eq_self_iff hR hxne).2 hx
  have hu' : ContDiffAt ℝ 2 u (kelvin c R x) := by rw [hKx]; exact hu
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hK1 : DifferentiableAt ℝ (kelvin c R) x :=
    (contDiffAt_kelvin (n := 1) R hxne).differentiableAt (by norm_num)
  have hA1 : DifferentiableAt ℝ (kAmp c) x :=
    (contDiffAt_kAmp (n := 1) hxne).differentiableAt (by norm_num)
  have huK : DifferentiableAt ℝ (fun y => u (kelvin c R y)) x := by
    have : DifferentiableAt ℝ u (kelvin c R x) := by rw [hKx]; exact hu1
    exact this.comp x hK1
  have hk : kAmp c x = R⁻¹ := by simp [kAmp, hx]
  have hux : u x = 0 := h0 x hx
  ext h
  have hDuK : fderiv ℝ (fun y => u (kelvin c R y)) x h = fderiv ℝ u x (kelvinD c R x h) := by
    rw [show (fun y => u (kelvin c R y)) = u ∘ kelvin c R from rfl,
      fderiv_comp x (by rw [hKx]; exact hu1) hK1, ContinuousLinearMap.comp_apply,
      fderiv_kelvin_apply R hxne, hKx]
  have H : HasFDerivAt (fun y => -R * (kAmp c y * u (kelvin c R y))) _ x :=
    (hA1.hasFDerivAt.mul huK.hasFDerivAt).const_mul (-R)
  rw [show oddKelvin c R u = fun y => -R * (kAmp c y * u (kelvin c R y)) from rfl, H.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, hDuK, hKx, hux]
  rw [kelvinD, hk, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    fderiv_of_vanish_on_sphere hR hx hu1 h0 h,
    fderiv_of_vanish_on_sphere hR hx hu1 h0 (x - c), real_inner_self_eq_norm_sq, hx]
  have hR0 : R ≠ 0 := hR.ne'
  field_simp
  ring

/-- **Second-order matching on the sphere.** For `u` `C²` at a sphere point and vanishing on
the sphere, `D²(odd Kelvin image)(h, h) = D²u(h, h) - 2 Δu ⟨x - c, h⟩² / R²`. -/
theorem d2_oddKelvin_of_vanish {c x : R3} {R : ℝ} (hR : 0 < R) (hx : ‖x - c‖ = R)
    {u : R3 → ℝ} (hu : ContDiffAt ℝ 2 u x) (h0 : ∀ y, ‖y - c‖ = R → u y = 0) (h : R3) :
    d2 (oddKelvin c R u) x h =
      d2 u x h - 2 * Laplacian.laplacian u x * ⟪x - c, h⟫ ^ 2 / R ^ 2 := by
  have hxne := ne_of_norm_eq hR hx
  have hR0 : R ≠ 0 := hR.ne'
  have hKx : kelvin c R x = x := (kelvin_eq_self_iff hR hxne).2 hx
  have hu' : ContDiffAt ℝ 2 u (kelvin c R x) := by rw [hKx]; exact hu
  have hK : ContDiffAt ℝ 2 (kelvin c R) x := contDiffAt_kelvin R hxne
  have hA : ContDiffAt ℝ 2 (kAmp c) x := contDiffAt_kAmp hxne
  have huK : ContDiffAt ℝ 2 (fun y => u (kelvin c R y)) x := hu'.comp x hK
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hk : kAmp c x = R⁻¹ := by simp [kAmp, hx]
  have hux : u x = 0 := h0 x hx
  have hDuK : ∀ k, fderiv ℝ (fun y => u (kelvin c R y)) x k =
      fderiv ℝ u x (kelvinD c R x k) := by
    intro k
    rw [show (fun y => u (kelvin c R y)) = u ∘ kelvin c R from rfl,
      fderiv_comp x (by rw [hKx]; exact hu1) (hK.differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply,
      fderiv_kelvin_apply R hxne, hKx]
  -- the sphProj identity at `x`
  have hP : ContDiffAt ℝ 2 (sphProj c R) x := contDiffAt_sphProj R hxne
  have hPx : sphProj c R x = x := sphProj_of_norm hx hR
  have hProj := d2_comp_sphProj_eq_zero hR hxne h0 h
  rw [d2_comp (by rw [hPx]; exact hu) hP, fderiv_sphProj_apply R hxne, hPx,
    d2_sphProj R hxne] at hProj
  have hlap := laplacian_of_vanish_on_sphere hR hx hu h0
  have hG : ∀ z, fderiv ℝ u x z = R⁻¹ ^ 2 * ⟪x - c, z⟫ * fderiv ℝ u x (x - c) :=
    fun z => fderiv_of_vanish_on_sphere hR hx hu1 h0 z
  rw [show oddKelvin c R u = fun y => -R * (kAmp c y * u (kelvin c R y)) from rfl,
    d2_const_mul _ (hA.mul huK), d2_mul hA huK, d2_comp hu' hK, hDuK, hKx, hux,
    d2_eq_fderiv_fderiv hu, fderiv_kAmp_apply hxne, d2_kelvin R hxne, fderiv_kelvin_apply R hxne,
    hk]
  simp only [kelvinD, sphProjD, hk] at hProj ⊢
  generalize hL : Laplacian.laplacian u x = L at hlap ⊢
  generalize hB : fderiv ℝ (fderiv ℝ u) x = B at hlap hProj ⊢
  generalize hw : x - c = w at hx hlap hProj hG ⊢
  generalize hg : fderiv ℝ u x w = g at hlap hG
  have hww : ⟪w, w⟫ = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hx]
  simp only [map_sub, map_smul, smul_eq_mul,
    sub_apply, smul_apply, hG, inner_add_right, inner_sub_right, inner_smul_right, hww,
    mul_zero, zero_add] at hProj ⊢
  linear_combination (norm := skip) (-2 : ℝ) * hProj + (-2 * ⟪w, h⟫ ^ 2 * R⁻¹ ^ 4) * hlap
  field_simp
  linear_combination (4 * ⟪w, h⟫ ^ 2) * hlap

/-- Polarization: symmetric bilinear maps agreeing on the diagonal are equal. -/
lemma bilin_ext_of_diag {B₁ B₂ : R3 →L[ℝ] R3 →L[ℝ] ℝ} (hs₁ : ∀ h k, B₁ h k = B₁ k h)
    (hs₂ : ∀ h k, B₂ h k = B₂ k h) (hd : ∀ h, B₁ h h = B₂ h h) : B₁ = B₂ := by
  ext h k
  have e := hd (h + k)
  simp only [map_add, add_apply] at e
  have := hd h
  have := hd k
  have := hs₁ h k
  have := hs₂ h k
  linarith

/-- The odd Kelvin reflection of `u` across `‖y - c‖ = R`: `u` on the closed ball, the odd
Kelvin image `-(R/‖y - c‖) u(K y)` outside. -/
noncomputable def kelvinOddGlue (c : R3) (R : ℝ) (u : R3 → ℝ) : R3 → ℝ :=
  sphGlue c R u (oddKelvin c R u)

/-- **Full `C²` gluing of the odd Kelvin reflection in `ℝ³`.** Let `u` be `C²` on `ℝ³ \ {c}`,
vanish on the sphere `‖y - c‖ = R`, and satisfy `Δu = q u` on the sphere. Then the odd Kelvin
reflection `kelvinOddGlue c R u` is `C²` at every point other than `c`. Off the sphere it solves
the Schrödinger equation with the Kelvin-transformed potential (`schrodinger_kelvin`). -/
theorem contDiffAt_kelvinOddGlue {c : R3} {R : ℝ} (hR : 0 < R) {u q : R3 → ℝ}
    (hu : ∀ y, y ≠ c → ContDiffAt ℝ 2 u y) (h0 : ∀ y, ‖y - c‖ = R → u y = 0)
    (hpde : ∀ y, ‖y - c‖ = R → Laplacian.laplacian u y = q y * u y) :
    ∀ x, x ≠ c → ContDiffAt ℝ 2 (kelvinOddGlue c R u) x := by
  have hsm : minSmoothness ℝ 2 ≤ 2 := by simp [minSmoothness_of_isRCLikeNormedField]
  have hf₂ : ∀ y ∈ {y : R3 | y ≠ c}, ContDiffAt ℝ 2 (oddKelvin c R u) y := fun y hy =>
    contDiffAt_oddKelvin R hy (hu _ (kelvin_ne hR.ne' hy))
  intro x hx
  refine contDiffAt_sphGlue isOpen_ne (fun y hy => hu y hy) hf₂ ?_ ?_ ?_ x hx
  · intro y hy hs
    have hk : kAmp c y = R⁻¹ := by simp [kAmp, hs]
    have hKy : kelvin c R y = y := (kelvin_eq_self_iff hR hy).2 hs
    simp [oddKelvin, hk, hKy, h0 y hs]
  · intro y hy hs
    exact (fderiv_oddKelvin_of_vanish hR hs (hu y hy) h0).symm
  · intro y hy hs
    have hΔ : Laplacian.laplacian u y = 0 := by rw [hpde y hs, h0 y hs, mul_zero]
    refine bilin_ext_of_diag (ContDiffAt.isSymmSndFDerivAt (hu y hy) hsm)
      (ContDiffAt.isSymmSndFDerivAt (hf₂ y hy) hsm) fun h => ?_
    rw [← d2_eq_fderiv_fderiv (hu y hy), ← d2_eq_fderiv_fderiv (hf₂ y hy),
      d2_oddKelvin_of_vanish hR hs (hu y hy) h0 h, hΔ]
    ring

/-- The Newtonian kernel `‖x - x₀‖⁻¹` is harmonic away from `x₀`. -/
theorem laplacian_kAmp {x₀ x : R3} (hx : x ≠ x₀) : Laplacian.laplacian (kAmp x₀) x = 0 := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hA : ContDiffAt ℝ 2 (kAmp x₀) x := contDiffAt_kAmp hx
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_diag hA, d2_kAmp hx, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_neg_distrib, sum_norm_sq_basis, sum_inner_sq_basis]
  have hρy := kAmp_sq_mul_norm_sq hx
  have : kAmp x₀ x ^ 5 * ‖x - x₀‖ ^ 2 = kAmp x₀ x ^ 3 := by
    calc kAmp x₀ x ^ 5 * ‖x - x₀‖ ^ 2 = kAmp x₀ x ^ 3 * (kAmp x₀ x ^ 2 * ‖x - x₀‖ ^ 2) := by
          ring
      _ = kAmp x₀ x ^ 3 := by rw [hρy, mul_one]
  linear_combination (3 : ℝ) * this

end MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
