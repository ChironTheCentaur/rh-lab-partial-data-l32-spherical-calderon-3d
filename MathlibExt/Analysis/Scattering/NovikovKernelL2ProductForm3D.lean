/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D

/-!
# The free-wave product form of the Novikov kernel for `L²` sources (NB-3c, part 1)

Rung NB-3b (`NovikovKernelFaceDensity3D`) proves, for the Novikov kernel `q = G_ζ - Φ_k` and for
`T` continuous, `S ∈ C^∞`, both supported in `B̄(0, R₀)`, `2R₀ < a`,
`∫ T(x) ∫ q(x - y) S(y) dy dx =
   Σ_{i < 6} ∫_{ℝ²} faceDensity k a i q χ ξ · (∫ T e^{ℓᵢ,ξ}) · (∫ S e^{-ℓᵢ,ξ}) dξ`.

This file removes the smoothness: the identity holds for every measurable `T, S ∈ L²(ℝ³)` that
vanish off `B̄(0, R₀)` (`0 < R₀`, `2R₀ < a`). That is the form needed for `S = η U₀ V`, the induced
source of Novikov's volume equation, and `T` an arbitrary `L²` probe.

## Main results

* `norm_faceKer_le`, `norm_facePhase_le`, `norm_faceDensity_le`: the density decays like the Weyl
  factor, `‖K_i(ξ)‖ ≤ (A + B |ξ|) · e^{-a t(ξ)} / (2 |t(ξ)|)`.
* `integrable_norm_faceDensity_mul_exp`: `ξ ↦ ‖K_i(ξ)‖ e^{2R₁ t(ξ)}` is integrable for `2R₁ < a`.
* `norm_integral_mul_le_of_bound`: `‖∫ g w‖ ≤ M ∫ |g|` for `g` vanishing off `B̄(0, R)` and
  `|w| ≤ M` there; with `norm_faceWave_le` this bounds the free-wave pairings by `e^{R t(ξ)} ∫ |g|`.
* `lintegral_kernel_le`: the Schur bound
  `∫∫ |q(x - y)| |A(x)| |B(y)| ≤ ‖q‖_{L¹(B̄(0, 2R))} ‖A‖₂ ‖B‖₂`.
* `exists_smooth_approx`: smooth approximation in `L²` with support in a slightly larger ball.
* `kernel_product_form_L2_of_free`, `novikovKernel_product_form_L2`: the product form for `L²`
  sources.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D

open MeasureTheory Filter Topology Set _root_.Complex
open scoped Laplacian Convolution RealInnerProductSpace ENNReal

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D
open MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D
open MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D

/-! ### Section 1: decay of the face densities -/

section Decay

theorem norm_rate0_le (k : ℝ) (ξ : R2) : ‖rate0 k ξ‖ ≤ 2 * Real.pi * ‖ξ‖ + |k| := by
  have h1 : Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) ≤ 2 * Real.pi * ‖ξ‖ := by
    rw [show 2 * Real.pi * ‖ξ‖ = Real.sqrt ((2 * Real.pi * ‖ξ‖) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k])
  have h2 : Real.sqrt (k ^ 2 - 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ≤ |k| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.pi * ‖ξ‖)])
  unfold rate0
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact add_le_add h1 h2

theorem norm_horiz_le (z : R3) : ‖horiz z‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [horiz, Fin.sum_univ_two, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    le_add_iff_nonneg_right]
  positivity

theorem norm_facePhase_le (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) (v : R3) :
    ‖facePhase k σ ξ v‖ ≤ (4 * Real.pi * ‖ξ‖ + |k|) * ‖v‖ := by
  rw [facePhase_apply]
  have hσ : ‖σ v‖ = ‖v‖ := σ.norm_map v
  have h1 : ‖-(((2 * Real.pi * ⟪ξ, horiz (σ v)⟫ : ℝ) : ℂ) * I)‖ ≤ 2 * Real.pi * ‖ξ‖ * ‖v‖ := by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), mul_assoc]
    have hh1 := abs_real_inner_le_norm ξ (horiz (σ v))
    have hh2 := norm_horiz_le (σ v)
    rw [hσ] at hh2
    have hh3 : ‖ξ‖ * ‖horiz (σ v)‖ ≤ ‖ξ‖ * ‖v‖ := mul_le_mul_of_nonneg_left hh2 (norm_nonneg _)
    nlinarith [Real.pi_pos]
  have h2 : ‖((σ v 2 : ℝ) : ℂ) * rate0 k ξ‖ ≤ ‖v‖ * (2 * Real.pi * ‖ξ‖ + |k|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hσ]
    exact mul_le_mul (abs_apply_le_norm _ 2) (norm_rate0_le k ξ) (norm_nonneg _) (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  nlinarith [norm_nonneg v, norm_nonneg ξ, abs_nonneg k, Real.pi_pos]

theorem norm_e3 (j : Fin 3) : ‖(e3 j : R3)‖ = 1 := e3.orthonormal.1 j

/-- The face density of `f` decays like the Weyl factor at height `a`. -/
theorem norm_faceKer_le {k a : ℝ} (ha : 0 ≤ a) (i : Fin 6) {f : R3 → ℂ}
    (hf : IntegrableOn f (facePiece a i)) (ξ : R2) :
    ‖faceKer k a i f ξ‖ ≤ (∫ y in facePiece a i, ‖f y‖) * helmholtzBoundRadial k a ‖ξ‖ := by
  have hb : ∀ᵐ y ∂(volume.restrict (facePiece a i)),
      ‖f y * weylOut k (faceIso i) y ξ‖ ≤ ‖f y‖ * helmholtzBoundRadial k a ‖ξ‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_facePiece a i)] with y hy
    have h2 := faceIso_apply_two_ge hy
    rw [norm_mul, norm_weylOut _ (ha.trans h2)]
    exact mul_le_mul_of_nonneg_left
      (helmholtzBoundRadial_le_of_le ha (h2.trans (le_abs_self _)) _) (norm_nonneg _)
  calc ‖faceKer k a i f ξ‖ ≤ ∫ y in facePiece a i, ‖f y‖ * helmholtzBoundRadial k a ‖ξ‖ :=
        norm_integral_le_of_norm_le (hf.norm.mul_const _) hb
    _ = _ := integral_mul_const _ _

theorem helmholtzBoundRadial_nonneg (k x₃ r : ℝ) : 0 ≤ helmholtzBoundRadial k x₃ r := by
  unfold helmholtzBoundRadial; positivity

/-- **Decay of the face density:** `‖K_i(ξ)‖ ≤ (A + B|ξ|) · e^{-a t(ξ)}/(2|t(ξ)|)`. -/
theorem norm_faceDensity_le {k a : ℝ} (ha : 0 ≤ a) (i : Fin 6) {q χ : R3 → ℂ}
    (h0 : IntegrableOn (fun y => q y * Δ χ y) (facePiece a i))
    (hj : ∀ j : Fin 3, IntegrableOn (fun y => q y * dirDeriv e3 j χ y) (facePiece a i))
    (ξ : R2) :
    ‖faceDensity k a i q χ ξ‖ ≤
      ((∫ y in facePiece a i, ‖q y * Δ χ y‖) + 2 * (4 * Real.pi * ‖ξ‖ + |k|) *
        ∑ j : Fin 3, ∫ y in facePiece a i, ‖q y * dirDeriv e3 j χ y‖) *
        helmholtzBoundRadial k a ‖ξ‖ := by
  have hB := helmholtzBoundRadial_nonneg k a ‖ξ‖
  have hP : ∀ j : Fin 3, ‖facePhase k (faceIso i) ξ (e3 j)‖ ≤ 4 * Real.pi * ‖ξ‖ + |k| := by
    intro j
    have := norm_facePhase_le k (faceIso i) ξ (e3 j)
    rwa [norm_e3, mul_one] at this
  have hsum : ‖2 * ∑ j : Fin 3, facePhase k (faceIso i) ξ (e3 j) *
      faceKer k a i (fun y => q y * dirDeriv e3 j χ y) ξ‖ ≤
      2 * (4 * Real.pi * ‖ξ‖ + |k|) *
        ∑ j : Fin 3, (∫ y in facePiece a i, ‖q y * dirDeriv e3 j χ y‖) *
          helmholtzBoundRadial k a ‖ξ‖ := by
    rw [norm_mul, Complex.norm_ofNat, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      (by norm_num)
    rw [norm_mul]
    exact mul_le_mul (hP j) (norm_faceKer_le ha i (hj j) ξ) (norm_nonneg _) (by positivity)
  unfold faceDensity
  refine (norm_sub_le _ _).trans ?_
  have hk0 := norm_faceKer_le (k := k) ha i h0 ξ
  rw [← Finset.sum_mul] at hsum
  nlinarith [hsum, hk0]

/-- `r · e^{-d t}/(2|t|) ≤ C_d · e^{-(d/2) t}/(2|t|)`: the linear factor costs half the decay. -/
theorem mul_helmholtzBoundRadial_le {k d : ℝ} (hk : 0 < k) (hd : 0 < d) {r : ℝ} :
    r * helmholtzBoundRadial k d r ≤
      ((2 / d + k) / (2 * Real.pi)) * helmholtzBoundRadial k (d / 2) r := by
  set s := Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 ≤ s ^ 2 := by
    by_cases h : 0 ≤ 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2
    · rw [hs, Real.sq_sqrt h]
    · nlinarith [sq_nonneg s]
  have hr2 : 2 * Real.pi * r ≤ s + k := by nlinarith [Real.pi_pos]
  have hx : d / 2 * s ≤ Real.exp (d / 2 * s) := by
    have := Real.add_one_le_exp (d / 2 * s); linarith
  have he : Real.exp (-(d / 2 * s)) * Real.exp (d / 2 * s) = 1 := by
    rw [← Real.exp_add]; simp
  have hsE : s * Real.exp (-(d / 2 * s)) ≤ 2 / d := by
    have hE := Real.exp_pos (-(d / 2 * s))
    have : d / 2 * s * Real.exp (-(d / 2 * s)) ≤ 1 := by
      calc d / 2 * s * Real.exp (-(d / 2 * s))
          ≤ Real.exp (d / 2 * s) * Real.exp (-(d / 2 * s)) :=
            mul_le_mul_of_nonneg_right hx hE.le
        _ = 1 := by rw [mul_comm]; exact he
    rw [le_div_iff₀ hd]
    nlinarith
  have hE1 : Real.exp (-(d / 2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hsplit : Real.exp (-|d| * s) = Real.exp (-(d / 2 * s)) * Real.exp (-(d / 2 * s)) := by
    rw [← Real.exp_add, abs_of_pos hd]; ring_nf
  have hsplit2 : Real.exp (-|d / 2| * s) = Real.exp (-(d / 2 * s)) := by
    rw [abs_of_pos (by positivity : 0 < d / 2)]; ring_nf
  unfold helmholtzBoundRadial
  rw [← hs, hsplit, hsplit2]
  set D := 2 * Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2|
  have hD : 0 ≤ D := by positivity
  rw [mul_div_assoc', mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hD
  have hE := (Real.exp_pos (-(d / 2 * s))).le
  have hrle : r ≤ (s + k) / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hkey : (s + k) * Real.exp (-(d / 2 * s)) ≤ 2 / d + k := by nlinarith
  calc r * (Real.exp (-(d / 2 * s)) * Real.exp (-(d / 2 * s)))
      ≤ (s + k) / (2 * Real.pi) * (Real.exp (-(d / 2 * s)) * Real.exp (-(d / 2 * s))) :=
        mul_le_mul_of_nonneg_right hrle (by positivity)
    _ = ((s + k) * Real.exp (-(d / 2 * s))) / (2 * Real.pi) * Real.exp (-(d / 2 * s)) := by ring
    _ ≤ (2 / d + k) / (2 * Real.pi) * Real.exp (-(d / 2 * s)) := by
        gcongr

end Decay

/-! ### Section 2: the free-wave pairings of `L¹` functions -/

section Pairing

theorem re_facePhase (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) (v : R3) :
    (facePhase k σ ξ v).re = σ v 2 * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) := by
  rw [facePhase_apply]
  simp [Complex.mul_re, rate0_re, rate0_im]

/-- `|e^{ℓ(x)}| ≤ e^{R t(ξ)}` on `B̄(0, R)`. -/
theorem norm_faceWave_le (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) {x : R3} {R : ℝ} (hx : ‖x‖ ≤ R) :
    ‖faceWave k σ ξ x‖ ≤ Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) := by
  rw [faceWave, Complex.norm_exp, re_facePhase]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have := apply_two_le_norm (σ x)
  rw [σ.norm_map] at this
  linarith

theorem norm_faceWave_neg_le (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) {x : R3} {R : ℝ}
    (hx : ‖x‖ ≤ R) :
    ‖faceWave k σ ξ (-x)‖ ≤ Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) :=
  norm_faceWave_le k σ ξ (by rwa [norm_neg])

theorem integrable_mul_of_bound {g w : R3 → ℂ} (hg : Integrable g) (hw : Continuous w) {R M : ℝ}
    (hz : ∀ x : R3, R < ‖x‖ → g x = 0) (hM : ∀ x : R3, ‖x‖ ≤ R → ‖w x‖ ≤ M) :
    Integrable (fun x => g x * w x) := by
  refine (hg.norm.mul_const M).mono' (hg.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  by_cases hx : ‖x‖ ≤ R
  · exact mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)
  · rw [hz x (not_le.mp hx)]; simp

theorem norm_integral_mul_le_of_bound {g w : R3 → ℂ} (hg : Integrable g) {R M : ℝ}
    (hz : ∀ x : R3, R < ‖x‖ → g x = 0) (hM : ∀ x : R3, ‖x‖ ≤ R → ‖w x‖ ≤ M) :
    ‖∫ x, g x * w x‖ ≤ M * ∫ x, ‖g x‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul M) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, mul_comm]
  by_cases hx : ‖x‖ ≤ R
  · exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
  · rw [hz x (not_le.mp hx)]; simp

theorem continuous_faceWave_uncurry (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (c : ℝ) :
    Continuous (fun p : R2 × R3 => faceWave k σ p.1 (c • p.2)) := by
  simp only [faceWave, facePhase_apply]
  unfold horiz rate0
  fun_prop

theorem aestronglyMeasurable_wavePairing (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) {g : R3 → ℂ}
    (hg : AEStronglyMeasurable g volume) (c : ℝ) :
    AEStronglyMeasurable (fun ξ : R2 => ∫ x, g x * faceWave k σ ξ (c • x)) volume :=
  ((hg.comp_snd (μ := (volume : Measure R2))).mul
    (continuous_faceWave_uncurry k σ c).aestronglyMeasurable).integral_prod_right'

end Pairing

/-! ### Section 3: the right-hand side of the product form -/

section RHS

/-- The right-hand side of the product form:
`Σ_{i < 6} ∫ K_i(ξ) (∫ T e^{ℓᵢ,ξ}) (∫ S e^{-ℓᵢ,ξ}) dξ`. -/
def rhsForm (k a : ℝ) (q χ T S : R3 → ℂ) : ℂ :=
  ∑ i : Fin 6, ∫ ξ : R2, faceDensity k a i q χ ξ *
    ((∫ x, T x * faceWave k (faceIso i) ξ x) * ∫ y, S y * faceWave k (faceIso i) ξ (-y))

theorem aestronglyMeasurable_wavePairing_pos (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) {g : R3 → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun ξ : R2 => ∫ x, g x * faceWave k σ ξ x) volume := by
  simpa using aestronglyMeasurable_wavePairing k σ hg 1

theorem aestronglyMeasurable_wavePairing_neg (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) {g : R3 → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun ξ : R2 => ∫ x, g x * faceWave k σ ξ (-x)) volume := by
  simpa using aestronglyMeasurable_wavePairing k σ hg (-1)

/-- One face term: integrable, with `‖∫ K P N‖ ≤ (∫ ‖K‖ e^{2R t}) ∫|T| ∫|S|`. -/
theorem integrable_face_term {k R : ℝ} (σ : R3 ≃ₗᵢ[ℝ] R3) {K : R2 → ℂ}
    (hKm : AEStronglyMeasurable K volume)
    (hKi : Integrable (fun ξ : R2 =>
      ‖K ξ‖ * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))))
    {T S : R3 → ℂ} (hT : Integrable T) (hS : Integrable S)
    (hTz : ∀ x : R3, R < ‖x‖ → T x = 0) (hSz : ∀ x : R3, R < ‖x‖ → S x = 0) :
    Integrable (fun ξ : R2 => K ξ *
      ((∫ x, T x * faceWave k σ ξ x) * ∫ y, S y * faceWave k σ ξ (-y))) ∧
    ‖∫ ξ : R2, K ξ * ((∫ x, T x * faceWave k σ ξ x) * ∫ y, S y * faceWave k σ ξ (-y))‖ ≤
      (∫ ξ : R2, ‖K ξ‖ * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
        ((∫ x, ‖T x‖) * ∫ x, ‖S x‖) := by
  have hb : ∀ ξ : R2, ‖K ξ *
      ((∫ x, T x * faceWave k σ ξ x) * ∫ y, S y * faceWave k σ ξ (-y))‖ ≤
      ‖K ξ‖ * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) *
        ((∫ x, ‖T x‖) * ∫ x, ‖S x‖) := fun ξ => by
    set E := Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))
    have hE2 : Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) = E * E := by
      rw [← Real.exp_add]; ring_nf
    have h1 := norm_integral_mul_le_of_bound hT hTz fun x hx => norm_faceWave_le k σ ξ hx
    have h2 := norm_integral_mul_le_of_bound hS hSz fun x hx => norm_faceWave_neg_le k σ ξ hx
    rw [norm_mul, norm_mul, hE2]
    have := norm_nonneg (K ξ)
    calc ‖K ξ‖ * (‖∫ x, T x * faceWave k σ ξ x‖ * ‖∫ y, S y * faceWave k σ ξ (-y)‖)
        ≤ ‖K ξ‖ * ((E * ∫ x, ‖T x‖) * (E * ∫ x, ‖S x‖)) := by
          gcongr
      _ = _ := by ring
  have hmeas : AEStronglyMeasurable (fun ξ : R2 => K ξ *
      ((∫ x, T x * faceWave k σ ξ x) * ∫ y, S y * faceWave k σ ξ (-y))) volume :=
    hKm.mul ((aestronglyMeasurable_wavePairing_pos k σ hT.aestronglyMeasurable).mul
      (aestronglyMeasurable_wavePairing_neg k σ hS.aestronglyMeasurable))
  refine ⟨(hKi.mul_const _).mono' hmeas (Eventually.of_forall hb), ?_⟩
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hKi.mul_const _) (Eventually.of_forall hb)

end RHS

/-! ### Section 4: the Schur bound for the kernel side -/

section Schur

/-- **Schur bound.** `∫∫ |K(x - y)| |A(x)| |B(y)| ≤ ‖K‖₁ ‖A‖₂ ‖B‖₂`. -/
theorem lintegral_kernel_le {K A B : R3 → ℂ} (hK : AEStronglyMeasurable K volume)
    (hA : Measurable A) (hB : Measurable B) :
    ∫⁻ p : R3 × R3, ‖K (p.1 - p.2)‖ₑ * (‖A p.1‖ₑ * ‖B p.2‖ₑ) ∂(volume.prod volume) ≤
      (∫⁻ z, ‖K z‖ₑ) * (eLpNorm A 2 volume * eLpNorm B 2 volume) := by
  have hKs : AEStronglyMeasurable (fun p : R3 × R3 => K (p.1 - p.2)) (volume.prod volume) :=
    (hK.comp_fst (ν := (volume : Measure R3))).comp_quasiMeasurePreserving
      (measurePreserving_sub_prod (volume : Measure R3) volume).quasiMeasurePreserving
  have hmeas : AEMeasurable (fun p : R3 × R3 => ‖K (p.1 - p.2)‖ₑ * (‖A p.1‖ₑ * ‖B p.2‖ₑ))
      (volume.prod volume) :=
    hKs.eNorm.mul ((hA.comp measurable_fst).eNorm.mul (hB.comp measurable_snd).eNorm).aemeasurable
  rw [lintegral_prod _ hmeas]
  -- inner substitution `y = x - z`
  have hin : ∀ x : R3, ∫⁻ y, ‖K (x - y)‖ₑ * (‖A x‖ₑ * ‖B y‖ₑ) =
      ∫⁻ z, ‖K z‖ₑ * (‖A x‖ₑ * ‖B (x - z)‖ₑ) := fun x => by
    have := lintegral_sub_left_eq_self (μ := (volume : Measure R3))
      (fun z => ‖K z‖ₑ * (‖A x‖ₑ * ‖B (x - z)‖ₑ)) x
    simp only [sub_sub_cancel] at this
    exact this
  simp only [hin]
  have hmeas2 : AEMeasurable (Function.uncurry fun (x z : R3) =>
      ‖K z‖ₑ * (‖A x‖ₑ * ‖B (x - z)‖ₑ)) (volume.prod volume) :=
    (hK.comp_snd (μ := (volume : Measure R3))).eNorm.mul
      ((hA.comp measurable_fst).eNorm.mul
        (hB.comp (measurable_fst.sub measurable_snd)).eNorm).aemeasurable
  rw [lintegral_lintegral_swap hmeas2]
  have hfac : ∀ z : R3, ∫⁻ x, ‖K z‖ₑ * (‖A x‖ₑ * ‖B (x - z)‖ₑ) =
      ‖K z‖ₑ * ∫⁻ x, ‖A x‖ₑ * ‖B (x - z)‖ₑ := fun z =>
    lintegral_const_mul' _ _ eNorm_ne_top
  simp only [hfac]
  have hH : ∀ z : R3, ∫⁻ x, ‖A x‖ₑ * ‖B (x - z)‖ₑ ≤
      eLpNorm A 2 volume * eLpNorm B 2 volume := fun z => by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure R3)
      Real.HolderConjugate.two_two (f := fun x => ‖A x‖ₑ) (g := fun x => ‖B (x - z)‖ₑ)
      hA.eNorm.aemeasurable (hB.comp (measurable_id.sub_const z)).eNorm.aemeasurable
    have hsh := lintegral_sub_right_eq_self (μ := (volume : Measure R3))
      (fun x => ‖B x‖ₑ ^ (2 : ℝ)) z
    simp only [Pi.mul_apply] at h
    rw [hsh] at h
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hA.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hB.aestronglyMeasurable]
    simpa using h
  calc ∫⁻ z, ‖K z‖ₑ * ∫⁻ x, ‖A x‖ₑ * ‖B (x - z)‖ₑ
      ≤ ∫⁻ z, ‖K z‖ₑ * (eLpNorm A 2 volume * eLpNorm B 2 volume) :=
        lintegral_mono fun z => by gcongr; exact hH z
    _ = _ := lintegral_mul_const'' _ hK.eNorm

/-- The kernel side of the product form. -/
def lhsForm (q T S : R3 → ℂ) : ℂ := ∫ x, T x * ∫ y, q (x - y) * S y

theorem mul_mul_ne_top {a b c : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) :
    a * (b * c) ≠ ⊤ :=
  ENNReal.mul_ne_top ha (ENNReal.mul_ne_top hb hc)

/-- **The kernel side for `L²` sources.** For `q` integrable on `B̄(0, 2R)` and `A, B ∈ L²`
measurable, vanishing off `B̄(0, R)`: the product integrand is integrable, `lhsForm` is its
integral, and `‖lhsForm q A B‖ ≤ ‖q‖_{L¹(B̄(0,2R))} ‖A‖₂ ‖B‖₂`. -/
theorem lhsForm_spec {q : R3 → ℂ} {R : ℝ} (hq : IntegrableOn q (Metric.closedBall 0 (2 * R)))
    {A B : R3 → ℂ} (hA : Measurable A) (hB : Measurable B) (hA2 : MemLp A 2 volume)
    (hB2 : MemLp B 2 volume) (hAz : ∀ x : R3, R < ‖x‖ → A x = 0)
    (hBz : ∀ x : R3, R < ‖x‖ → B x = 0) :
    Integrable (fun p : R3 × R3 => q (p.1 - p.2) * (A p.1 * B p.2)) (volume.prod volume) ∧
    lhsForm q A B = ∫ p : R3 × R3, q (p.1 - p.2) * (A p.1 * B p.2) ∂(volume.prod volume) ∧
    ‖lhsForm q A B‖ ≤ (∫ z in Metric.closedBall (0 : R3) (2 * R), ‖q z‖) *
      ((eLpNorm A 2 volume).toReal * (eLpNorm B 2 volume).toReal) := by
  obtain ⟨qB, hqB⟩ : ∃ qB : R3 → ℂ, qB = (Metric.closedBall (0 : R3) (2 * R)).indicator q :=
    ⟨_, rfl⟩
  have hqBi : Integrable qB := by
    rw [hqB]; exact (integrable_indicator_iff measurableSet_closedBall).mpr hq
  have hrepl : ∀ p : R3 × R3, q (p.1 - p.2) * (A p.1 * B p.2) =
      qB (p.1 - p.2) * (A p.1 * B p.2) := fun p => by
    by_cases h1 : ‖p.1‖ ≤ R
    · by_cases h2 : ‖p.2‖ ≤ R
      · have : p.1 - p.2 ∈ Metric.closedBall (0 : R3) (2 * R) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
            _ ≤ 2 * R := by linarith
        rw [hqB, indicator_of_mem this]
      · simp [hBz _ (not_le.mp h2)]
    · simp [hAz _ (not_le.mp h1)]
  have hKs : AEStronglyMeasurable (fun p : R3 × R3 => qB (p.1 - p.2)) (volume.prod volume) :=
    (hqBi.aestronglyMeasurable.comp_fst (ν := (volume : Measure R3))).comp_quasiMeasurePreserving
      (measurePreserving_sub_prod (volume : Measure R3) volume).quasiMeasurePreserving
  have hL := lintegral_kernel_le hqBi.aestronglyMeasurable hA hB
  have hfin : (∫⁻ z, ‖qB z‖ₑ) * (eLpNorm A 2 volume * eLpNorm B 2 volume) ≠ ⊤ :=
    mul_mul_ne_top hqBi.hasFiniteIntegral.ne hA2.eLpNorm_ne_top hB2.eLpNorm_ne_top
  have hint : Integrable (fun p : R3 × R3 => qB (p.1 - p.2) * (A p.1 * B p.2))
      (volume.prod volume) := by
    refine ⟨hKs.mul ((hA.comp measurable_fst).aestronglyMeasurable.mul
      (hB.comp measurable_snd).aestronglyMeasurable), ?_⟩
    unfold HasFiniteIntegral
    simp only [eNorm_mul]
    exact hL.trans_lt hfin.lt_top
  have hint' : Integrable (fun p : R3 × R3 => q (p.1 - p.2) * (A p.1 * B p.2))
      (volume.prod volume) := by
    simp only [hrepl]; exact hint
  have heq : lhsForm q A B =
      ∫ p : R3 × R3, q (p.1 - p.2) * (A p.1 * B p.2) ∂(volume.prod volume) := by
    rw [integral_prod _ hint', lhsForm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_const_mul]
    congr 1; funext y; ring
  refine ⟨hint', heq, ?_⟩
  rw [heq]
  simp only [hrepl]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  simp only [ofReal_norm, eNorm_mul]
  have hqn : (∫⁻ z, ‖qB z‖ₑ).toReal = ∫ z in Metric.closedBall (0 : R3) (2 * R), ‖q z‖ := by
    rw [← integral_norm_eq_lintegral_eNorm hqBi.aestronglyMeasurable, hqB,
      ← integral_indicator measurableSet_closedBall]
    congr 1; funext z
    by_cases hz : z ∈ Metric.closedBall (0 : R3) (2 * R)
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz]
  rw [← hqn, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hfin hL

end Schur

/-! ### Section 5: smooth approximation and `L¹ ≤ L²` on a ball -/

section Approx

/-- `∫ |A| ≤ |B̄(0,R)|^{1/2} ‖A‖₂` for `A` vanishing off `B̄(0, R)`. -/
theorem integral_norm_le_eLpNorm_two {A : R3 → ℂ} (hA : Measurable A) (hA2 : MemLp A 2 volume)
    {R : ℝ} (hz : ∀ x : R3, R < ‖x‖ → A x = 0) :
    ∫ x, ‖A x‖ ≤ (volume (Metric.closedBall (0 : R3) R)).toReal ^ (1 / 2 : ℝ) *
      (eLpNorm A 2 volume).toReal := by
  set I : R3 → ℝ≥0∞ := (Metric.closedBall (0 : R3) R).indicator 1 with hI
  have hrw : ∀ x, ‖A x‖ₑ = ‖A x‖ₑ * I x := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · simp [hI, indicator_of_mem hx]
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      simp [hz x hx]
  have hImeas : Measurable I := measurable_one.indicator measurableSet_closedBall
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure R3)
    Real.HolderConjugate.two_two (f := fun x => ‖A x‖ₑ) (g := I)
    hA.eNorm.aemeasurable hImeas.aemeasurable
  have hI2 : ∫⁻ x, I x ^ (2 : ℝ) = volume (Metric.closedBall (0 : R3) R) := by
    rw [← lintegral_indicator_one measurableSet_closedBall]
    congr 1; funext x
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · simp [hI, indicator_of_mem hx]
    · simp [hI, indicator_of_notMem hx]
  have hBfin : volume (Metric.closedBall (0 : R3) R) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [hI2] at h
  simp only [Pi.mul_apply, ← hrw] at h
  rw [integral_norm_eq_lintegral_eNorm hA.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hA.aestronglyMeasurable]
  have hfin2 : (∫⁻ x, ‖A x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≠ ⊤ := by
    have := hA2.eLpNorm_ne_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hA.aestronglyMeasurable] at this
    simpa using this
  have hfinB : volume (Metric.closedBall (0 : R3) R) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBfin
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin2 hfinB) h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow (volume (Metric.closedBall (0 : R3) R))] at this
  simp only [ENNReal.toReal_ofNat]
  rw [mul_comm]
  exact this

theorem integrable_of_memLp_two_of_ball {A : R3 → ℂ} (hA2 : MemLp A 2 volume) {R : ℝ}
    (hz : ∀ x : R3, R < ‖x‖ → A x = 0) : Integrable A := by
  have : IsFiniteMeasure ((volume : Measure R3).restrict (Metric.closedBall 0 R)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hsupp : Function.support A ⊆ Metric.closedBall 0 R := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    exact hx (hz x (not_le.mp h))
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
    ((hA2.restrict _).integrable (by norm_num))

/-- **Smooth approximation in `L²` with controlled support.** -/
theorem exists_smooth_approx {T : R3 → ℂ} (hT2 : MemLp T 2 volume) {R₀ R₁ : ℝ} (hR₀ : 0 < R₀)
    (hR₀₁ : R₀ < R₁) (hz : ∀ x : R3, R₀ < ‖x‖ → T x = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T' : R3 → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) T' ∧ tsupport T' ⊆ Metric.closedBall 0 R₁ ∧
      eLpNorm (T - T') 2 volume ≤ ENNReal.ofReal δ := by
  obtain ⟨g, -, hg, hgT⟩ := hT2.exist_eLpNorm_sub_le (p := 2) ENNReal.ofNat_ne_top
    (by norm_num) hδ
  let φ : ContDiffBump (0 : R3) := ⟨R₀, R₁, hR₀, hR₀₁⟩
  set θ : R3 → ℂ := fun x => ((φ x : ℝ) : ℂ) with hθ
  have hθc : ContDiff ℝ (↑(⊤ : ℕ∞)) θ :=
    Complex.ofRealCLM.contDiff.comp (φ.contDiff (n := (↑(⊤ : ℕ∞))))
  refine ⟨fun x => θ x * g x, hθc.mul hg, ?_, ?_⟩
  · refine (tsupport_mul_subset_left).trans ?_
    have hs : Function.support θ ⊆ Metric.ball 0 R₁ := fun x hx => by
      have : φ x ≠ 0 := fun h0 => hx (by simp [hθ, h0])
      have hx' : x ∈ Function.support φ := this
      rwa [φ.support_eq] at hx'
    exact closure_minimal (hs.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  · refine (eLpNorm_mono (hT2.aestronglyMeasurable.sub
      (hθc.continuous.mul hg.continuous).aestronglyMeasurable) fun x => ?_).trans hgT
    have hφ0 := φ.nonneg (x := x)
    have hφ1 := φ.le_one (x := x)
    by_cases hx : ‖x‖ ≤ R₀
    · have h1 : φ x = 1 := φ.one_of_mem_closedBall (by simpa using hx)
      simp [hθ, h1]
    · have hTx := hz x (not_le.mp hx)
      change ‖T x - θ x * g x‖ ≤ ‖T x - g x‖
      rw [hTx, zero_sub, zero_sub, norm_neg, norm_neg, norm_mul]
      have hθx : ‖θ x‖ ≤ 1 := by
        rw [hθ]
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hφ0]
        exact hφ1
      exact mul_le_of_le_one_left (norm_nonneg _) hθx

end Approx

/-! ### Section 6: measurability and integrability of the densities -/

section Density

theorem measurable_weylOut_swap (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) :
    Measurable (fun p : R2 × R3 => weylOut k σ p.2 p.1) := by
  have hσ : Measurable (fun p : R2 × R3 => σ p.2) := σ.continuous.measurable.comp measurable_snd
  have h2 : Measurable (fun p : R2 × R3 => σ p.2 2) :=
    (continuous_apply 2).measurable.comp ((PiLp.continuous_ofLp 2 _).measurable.comp hσ)
  have hh : Measurable (fun p : R2 × R3 => horiz (σ p.2)) :=
    continuous_horiz.measurable.comp hσ
  have hin : Measurable (fun p : R2 × R3 => ⟪p.1, horiz (σ p.2)⟫) :=
    measurable_fst.inner hh
  have hr : Measurable (fun p : R2 × R3 => rate0 k p.1) := by
    unfold rate0; fun_prop
  unfold weylOut
  exact (((measurable_const.mul hin).complex_ofReal.mul_const I).cexp).mul
    (((h2.complex_ofReal.neg.mul hr).cexp).div (measurable_const.mul hr))

theorem aestronglyMeasurable_faceKer (k a : ℝ) (i : Fin 6) {f : R3 → ℂ}
    (hf : IntegrableOn f (facePiece a i)) :
    AEStronglyMeasurable (faceKer k a i f) volume := by
  have hW : Measurable (fun p : R2 × R3 => weylOut k (faceIso i) p.2 p.1) :=
    measurable_weylOut_swap k (faceIso i)
  have hF : AEStronglyMeasurable (fun p : R2 × R3 => f p.2 * weylOut k (faceIso i) p.2 p.1)
      ((volume : Measure R2).prod (volume.restrict (facePiece a i))) :=
    (hf.aestronglyMeasurable.comp_snd).mul hW.aestronglyMeasurable
  exact hF.integral_prod_right'

theorem continuous_facePhase_apply (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (v : R3) :
    Continuous (fun ξ : R2 => facePhase k σ ξ v) := by
  simp only [facePhase_apply]
  unfold rate0
  fun_prop

theorem aestronglyMeasurable_faceDensity (k a : ℝ) (i : Fin 6) {q χ : R3 → ℂ}
    (h0 : IntegrableOn (fun y => q y * Δ χ y) (facePiece a i))
    (hj : ∀ j : Fin 3, IntegrableOn (fun y => q y * dirDeriv e3 j χ y) (facePiece a i)) :
    AEStronglyMeasurable (faceDensity k a i q χ) volume := by
  have h : faceDensity k a i q χ = fun ξ => faceKer k a i (fun y => q y * Δ χ y) ξ -
      2 * ∑ j : Fin 3, facePhase k (faceIso i) ξ (e3 j) *
        faceKer k a i (fun y => q y * dirDeriv e3 j χ y) ξ := rfl
  rw [h]
  refine (aestronglyMeasurable_faceKer k a i h0).sub
    (aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_))
  exact (continuous_facePhase_apply k (faceIso i) (e3 j)).aestronglyMeasurable.mul
    (aestronglyMeasurable_faceKer k a i (hj j))

/-- **The weighted density is integrable:** `ξ ↦ ‖K_i(ξ)‖ e^{2R₁ t(ξ)}` for `2R₁ < a`. -/
theorem integrable_norm_faceDensity_mul_exp {k : ℝ} (hk : 0 < k) {a R₁ : ℝ} (hR₁ : 0 ≤ R₁)
    (h2 : 2 * R₁ < a) (i : Fin 6) {q χ : R3 → ℂ}
    (h0 : IntegrableOn (fun y => q y * Δ χ y) (facePiece a i))
    (hj : ∀ j : Fin 3, IntegrableOn (fun y => q y * dirDeriv e3 j χ y) (facePiece a i)) :
    Integrable (fun ξ : R2 => ‖faceDensity k a i q χ ξ‖ *
      Real.exp (2 * R₁ * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) := by
  have ha : 0 ≤ a := by linarith
  set d := a - 2 * R₁ with hd
  have hd0 : 0 < d := by linarith
  set C0 := ∫ y in facePiece a i, ‖q y * Δ χ y‖
  set Cs := ∑ j : Fin 3, ∫ y in facePiece a i, ‖q y * dirDeriv e3 j χ y‖
  have hC0 : 0 ≤ C0 := integral_nonneg fun _ => norm_nonneg _
  have hCs : 0 ≤ Cs := Finset.sum_nonneg fun j _ => integral_nonneg fun _ => norm_nonneg _
  set Cd := (2 / d + k) / (2 * Real.pi)
  have hg : Integrable (fun ξ : R2 => (C0 + 2 * |k| * Cs) * helmholtzBoundRadial k d ‖ξ‖ +
      8 * Real.pi * Cs * Cd * helmholtzBoundRadial k (d / 2) ‖ξ‖) :=
    ((integrable_helmholtzBound hk hd0.ne').const_mul _).add
      ((integrable_helmholtzBound hk (by positivity : d / 2 ≠ 0)).const_mul _)
  have hmeas : AEStronglyMeasurable (fun ξ : R2 => ‖faceDensity k a i q χ ξ‖ *
      Real.exp (2 * R₁ * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) volume :=
    (aestronglyMeasurable_faceDensity k a i h0 hj).norm.mul
      (by fun_prop : Continuous fun ξ : R2 =>
        Real.exp (2 * R₁ * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))).aestronglyMeasurable
  refine hg.mono' hmeas (Eventually.of_forall fun ξ => ?_)
  have hE := (Real.exp_pos (2 * R₁ * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))).le
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hE)]
  have hD := norm_faceDensity_le (k := k) ha i h0 hj ξ
  have hX := helmholtzBoundRadial_mul_exp_le (k := k) (by positivity : 0 ≤ 2 * R₁) hd0
    (show 2 * R₁ + d ≤ a by linarith) ‖ξ‖
  have hY := mul_helmholtzBoundRadial_le (r := ‖ξ‖) hk hd0
  have hB0 := helmholtzBoundRadial_nonneg k a ‖ξ‖
  have hBd := helmholtzBoundRadial_nonneg k d ‖ξ‖
  have hn := norm_nonneg ξ
  have hpi := Real.pi_pos
  have hk' : |k| = k := abs_of_pos hk
  set A := C0 + 2 * (4 * Real.pi * ‖ξ‖ + |k|) * Cs
  have hA : 0 ≤ A := by positivity
  calc ‖faceDensity k a i q χ ξ‖ *
        Real.exp (2 * R₁ * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))
      ≤ A * helmholtzBoundRadial k a ‖ξ‖ *
          Real.exp (2 * R₁ * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) :=
        mul_le_mul_of_nonneg_right hD hE
    _ = A * (helmholtzBoundRadial k a ‖ξ‖ *
          Real.exp (2 * R₁ * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) := by ring
    _ ≤ A * helmholtzBoundRadial k d ‖ξ‖ := mul_le_mul_of_nonneg_left hX hA
    _ = (C0 + 2 * |k| * Cs) * helmholtzBoundRadial k d ‖ξ‖ +
          8 * Real.pi * Cs * (‖ξ‖ * helmholtzBoundRadial k d ‖ξ‖) := by ring
    _ ≤ _ := by
        have : 0 ≤ 8 * Real.pi * Cs := by positivity
        have := mul_le_mul_of_nonneg_left hY this
        linarith

end Density

/-! ### Section 7: the product form for `L²` sources -/

section ProductL2

/-- Difference bound for the right-hand side. -/
theorem rhsForm_sub_le {k a R : ℝ} {q χ : R3 → ℂ} {CR : ℝ}
    (hW : ∀ i : Fin 6, AEStronglyMeasurable (faceDensity k a i q χ) volume ∧
      Integrable (fun ξ : R2 => ‖faceDensity k a i q χ ξ‖ *
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))))
    (hCR : CR = ∑ i : Fin 6, ∫ ξ : R2, ‖faceDensity k a i q χ ξ‖ *
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)))
    {A B A' B' : R3 → ℂ} (hA : Integrable A) (hB : Integrable B) (hA' : Integrable A')
    (hB' : Integrable B') (hAz : ∀ x : R3, R < ‖x‖ → A x = 0)
    (hBz : ∀ x : R3, R < ‖x‖ → B x = 0) (hA'z : ∀ x : R3, R < ‖x‖ → A' x = 0)
    (hB'z : ∀ x : R3, R < ‖x‖ → B' x = 0) :
    ‖rhsForm k a q χ A B - rhsForm k a q χ A' B'‖ ≤
      CR * ((∫ x, ‖(A - A') x‖) * (∫ x, ‖B x‖) + (∫ x, ‖A' x‖) * ∫ x, ‖(B - B') x‖) := by
  have hdA : Integrable (A - A') := hA.sub hA'
  have hdB : Integrable (B - B') := hB.sub hB'
  have hdAz : ∀ x : R3, R < ‖x‖ → (A - A') x = 0 := fun x hx => by
    simp [hAz x hx, hA'z x hx]
  have hdBz : ∀ x : R3, R < ‖x‖ → (B - B') x = 0 := fun x hx => by
    simp [hBz x hx, hB'z x hx]
  have hface : ∀ i : Fin 6,
      ‖(∫ ξ : R2, faceDensity k a i q χ ξ *
          ((∫ x, A x * faceWave k (faceIso i) ξ x) * ∫ y, B y * faceWave k (faceIso i) ξ (-y))) -
        ∫ ξ : R2, faceDensity k a i q χ ξ *
          ((∫ x, A' x * faceWave k (faceIso i) ξ x) * ∫ y, B' y * faceWave k (faceIso i) ξ (-y))‖ ≤
      (∫ ξ : R2, ‖faceDensity k a i q χ ξ‖ *
          Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
        ((∫ x, ‖(A - A') x‖) * (∫ x, ‖B x‖) + (∫ x, ‖A' x‖) * ∫ x, ‖(B - B') x‖) := by
    intro i
    obtain ⟨hKm, hKi⟩ := hW i
    set σ := faceIso i
    have t1 := integrable_face_term σ hKm hKi hdA hB hdAz hBz
    have t2 := integrable_face_term σ hKm hKi hA' hdB hA'z hdBz
    have t3 := integrable_face_term σ hKm hKi hA hB hAz hBz
    have t4 := integrable_face_term σ hKm hKi hA' hB' hA'z hB'z
    have hP : ∀ ξ : R2, ∫ x, (A - A') x * faceWave k σ ξ x =
        (∫ x, A x * faceWave k σ ξ x) - ∫ x, A' x * faceWave k σ ξ x := fun ξ => by
      rw [← integral_sub (integrable_mul_of_bound hA (continuous_faceWave k σ ξ) hAz
          fun x hx => norm_faceWave_le k σ ξ hx)
        (integrable_mul_of_bound hA' (continuous_faceWave k σ ξ) hA'z
          fun x hx => norm_faceWave_le k σ ξ hx)]
      congr 1; funext x; simp only [Pi.sub_apply]; ring
    have hcN : ∀ ξ : R2, Continuous (fun y : R3 => faceWave k σ ξ (-y)) := fun ξ =>
      (continuous_faceWave k σ ξ).comp continuous_neg
    have hN : ∀ ξ : R2, ∫ y, (B - B') y * faceWave k σ ξ (-y) =
        (∫ y, B y * faceWave k σ ξ (-y)) - ∫ y, B' y * faceWave k σ ξ (-y) := fun ξ => by
      rw [← integral_sub (integrable_mul_of_bound hB (hcN ξ) hBz
          fun x hx => norm_faceWave_neg_le k σ ξ hx)
        (integrable_mul_of_bound hB' (hcN ξ) hB'z fun x hx => norm_faceWave_neg_le k σ ξ hx)]
      congr 1; funext x; simp only [Pi.sub_apply]; ring
    have hsplit : (∫ ξ : R2, faceDensity k a i q χ ξ *
          ((∫ x, A x * faceWave k σ ξ x) * ∫ y, B y * faceWave k σ ξ (-y))) -
        ∫ ξ : R2, faceDensity k a i q χ ξ *
          ((∫ x, A' x * faceWave k σ ξ x) * ∫ y, B' y * faceWave k σ ξ (-y)) =
        (∫ ξ : R2, faceDensity k a i q χ ξ *
          ((∫ x, (A - A') x * faceWave k σ ξ x) * ∫ y, B y * faceWave k σ ξ (-y))) +
        ∫ ξ : R2, faceDensity k a i q χ ξ *
          ((∫ x, A' x * faceWave k σ ξ x) * ∫ y, (B - B') y * faceWave k σ ξ (-y)) := by
      rw [← integral_sub t3.1 t4.1, ← integral_add t1.1 t2.1]
      congr 1; funext ξ
      rw [hP ξ, hN ξ]; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have := add_le_add t1.2 t2.2
    linarith
  calc ‖rhsForm k a q χ A B - rhsForm k a q χ A' B'‖
      = ‖∑ i : Fin 6, ((∫ ξ : R2, faceDensity k a i q χ ξ *
          ((∫ x, A x * faceWave k (faceIso i) ξ x) * ∫ y, B y * faceWave k (faceIso i) ξ (-y))) -
        ∫ ξ : R2, faceDensity k a i q χ ξ *
          ((∫ x, A' x * faceWave k (faceIso i) ξ x) *
            ∫ y, B' y * faceWave k (faceIso i) ξ (-y)))‖ := by
        rw [rhsForm, rhsForm, ← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin 6, (∫ ξ : R2, ‖faceDensity k a i q χ ξ‖ *
          Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
        ((∫ x, ‖(A - A') x‖) * (∫ x, ‖B x‖) + (∫ x, ‖A' x‖) * ∫ x, ‖(B - B') x‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hface i)
    _ = _ := by rw [hCR, Finset.sum_mul]

/-- Difference bound for the kernel side. -/
theorem lhsForm_sub_le {q : R3 → ℂ} {R : ℝ} (hq : IntegrableOn q (Metric.closedBall 0 (2 * R)))
    {A B A' B' : R3 → ℂ} (hA : Measurable A) (hB : Measurable B) (hA' : Measurable A')
    (hB' : Measurable B') (hA2 : MemLp A 2 volume) (hB2 : MemLp B 2 volume)
    (hA'2 : MemLp A' 2 volume) (hB'2 : MemLp B' 2 volume)
    (hAz : ∀ x : R3, R < ‖x‖ → A x = 0) (hBz : ∀ x : R3, R < ‖x‖ → B x = 0)
    (hA'z : ∀ x : R3, R < ‖x‖ → A' x = 0) (hB'z : ∀ x : R3, R < ‖x‖ → B' x = 0) :
    ‖lhsForm q A B - lhsForm q A' B'‖ ≤
      (∫ z in Metric.closedBall (0 : R3) (2 * R), ‖q z‖) *
        ((eLpNorm (A - A') 2 volume).toReal * (eLpNorm B 2 volume).toReal +
          (eLpNorm A' 2 volume).toReal * (eLpNorm (B - B') 2 volume).toReal) := by
  have hdAz : ∀ x : R3, R < ‖x‖ → (A - A') x = 0 := fun x hx => by
    simp [hAz x hx, hA'z x hx]
  have hdBz : ∀ x : R3, R < ‖x‖ → (B - B') x = 0 := fun x hx => by
    simp [hBz x hx, hB'z x hx]
  have s1 := lhsForm_spec hq (hA.sub hA') hB (hA2.sub hA'2) hB2 hdAz hBz
  have s2 := lhsForm_spec hq hA' (hB.sub hB') hA'2 (hB2.sub hB'2) hA'z hdBz
  have s3 := lhsForm_spec hq hA hB hA2 hB2 hAz hBz
  have s4 := lhsForm_spec hq hA' hB' hA'2 hB'2 hA'z hB'z
  have hsplit : lhsForm q A B - lhsForm q A' B' = lhsForm q (A - A') B + lhsForm q A' (B - B') := by
    rw [s1.2.1, s2.2.1, s3.2.1, s4.2.1, ← integral_sub s3.1 s4.1, ← integral_add s1.1 s2.1]
    congr 1; funext p; simp only [Pi.sub_apply]; ring
  rw [hsplit, mul_add]
  exact (norm_add_le _ _).trans (add_le_add s1.2.2 s2.2.2)

theorem eLpNorm_toReal_le_add {A B : R3 → ℂ} (hA : MemLp A 2 volume) (hB : MemLp B 2 volume) :
    (eLpNorm B 2 volume).toReal ≤
      (eLpNorm A 2 volume).toReal + (eLpNorm (A - B) 2 volume).toReal := by
  have h : eLpNorm B 2 volume ≤ eLpNorm A 2 volume + eLpNorm (A - B) 2 volume := by
    calc eLpNorm B 2 volume = eLpNorm (A - (A - B)) 2 volume := by congr 1; abel
      _ ≤ eLpNorm A 2 volume + eLpNorm (A - B) 2 volume :=
        eLpNorm_sub_le (by norm_num)
  rw [← ENNReal.toReal_add hA.eLpNorm_ne_top (hA.sub hB).eLpNorm_ne_top]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hA.eLpNorm_ne_top, (hA.sub hB).eLpNorm_ne_top⟩) h

/-- The `ε`-bookkeeping of the density argument, as pure real arithmetic. -/
theorem eps_arith {Kq CR cB nT nS nT' dT dS δ j1 j2 j3 j4 ε L R : ℝ} (hKq0 : 0 ≤ Kq)
    (hCR0 : 0 ≤ CR) (hcB0 : 0 ≤ cB) (hnS0 : 0 ≤ nS) (hdT0 : 0 ≤ dT) (hdS0 : 0 ≤ dS)
    (hT'0 : 0 ≤ nT') (j20 : 0 ≤ j2) (j40 : 0 ≤ j4) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδε : δ * ((Kq + CR * cB ^ 2 + 1) * (nT + nS + 1)) ≤ ε)
    (ndT : dT ≤ δ) (ndS : dS ≤ δ) (nT'le : nT' ≤ nT + δ)
    (i1 : j1 ≤ cB * dT) (i2 : j2 ≤ cB * nS) (i3 : j3 ≤ cB * nT') (i4 : j4 ≤ cB * dS)
    (hL : L ≤ Kq * (dT * nS + nT' * dS)) (hR : R ≤ CR * (j1 * j2 + j3 * j4)) :
    L + R ≤ ε := by
  have e1 : dT * nS ≤ δ * nS := mul_le_mul_of_nonneg_right ndT hnS0
  have e2 : nT' * dS ≤ (nT + δ) * δ := mul_le_mul nT'le ndS hdS0 (hT'0.trans nT'le)
  have e3 : δ * δ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ0.le
  have hB1 : dT * nS + nT' * dS ≤ δ * (nT + nS + 1) := by
    have h : (nT + δ) * δ = δ * nT + δ * δ := by ring
    have h' : δ * (nT + nS + 1) = δ * nT + δ * nS + δ * 1 := by ring
    linarith
  have f1 : j1 * j2 ≤ (cB * dT) * (cB * nS) :=
    mul_le_mul i1 i2 j20 (mul_nonneg hcB0 hdT0)
  have f2 : j3 * j4 ≤ (cB * nT') * (cB * dS) :=
    mul_le_mul i3 i4 j40 (mul_nonneg hcB0 hT'0)
  have hB2 : j1 * j2 + j3 * j4 ≤ cB ^ 2 * (δ * (nT + nS + 1)) := by
    have h : (cB * dT) * (cB * nS) + (cB * nT') * (cB * dS) =
        cB ^ 2 * (dT * nS + nT' * dS) := by ring
    have := mul_le_mul_of_nonneg_left hB1 (sq_nonneg cB)
    linarith
  have hL' := hL.trans (mul_le_mul_of_nonneg_left hB1 hKq0)
  have hR' := hR.trans (mul_le_mul_of_nonneg_left hB2 hCR0)
  have h : Kq * (δ * (nT + nS + 1)) + CR * (cB ^ 2 * (δ * (nT + nS + 1))) + δ * (nT + nS + 1) =
      δ * ((Kq + CR * cB ^ 2 + 1) * (nT + nS + 1)) := by ring
  have hpos : 0 ≤ δ * (nT + nS + 1) := by
    have : (0:ℝ) ≤ nT + nS + 1 := by
      have := hT'0.trans nT'le
      linarith
    exact mul_nonneg hδ0.le this
  linarith

/-- **NB-3c (part 1): the product form for `L²` sources.** Let `q` be integrable and
Helmholtz-free on `B(0, r)`, `χ` a cutoff supported in `B(0, r)` equal to `1` on `(-a, a)³`, and
`T, S ∈ L²(ℝ³)` measurable, vanishing off `B̄(0, R₀)`, `0 < R₀`, `2R₀ < a`. Then
`∫ T(x) ∫ q(x - y) S(y) dy dx =
   Σ_{i < 6} ∫_{ℝ²} faceDensity k a i q χ ξ · (∫ T e^{ℓᵢ,ξ}) · (∫ S e^{-ℓᵢ,ξ}) dξ`,
every `ξ` integral absolutely convergent. -/
theorem kernel_product_form_L2_of_free {k : ℝ} (hk : 0 < k) {q : R3 → ℂ} {r : ℝ}
    (hq : IntegrableOn q (Metric.ball 0 r))
    (hfree : ∀ φ : R3 → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 r → ∫ z, q z * (Δ φ z + (k : ℂ) ^ 2 * φ z) = 0)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1)
    {T S : R3 → ℂ} (hTm : Measurable T) (hSm : Measurable S) (hT2 : MemLp T 2 volume)
    (hS2 : MemLp S 2 volume) {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀a : 2 * R₀ < a)
    (hTz : ∀ x : R3, R₀ < ‖x‖ → T x = 0) (hSz : ∀ x : R3, R₀ < ‖x‖ → S x = 0) :
    ∫ x, T x * ∫ y, q (x - y) * S y = ∑ i : Fin 6, ∫ ξ : R2, faceDensity k a i q χ ξ *
      ((∫ x, T x * faceWave k (faceIso i) ξ x) * ∫ y, S y * faceWave k (faceIso i) ξ (-y)) := by
  change lhsForm q T S = rhsForm k a q χ T S
  -- the intermediate radius
  obtain ⟨R₁, hR₁def⟩ : ∃ R₁ : ℝ, R₁ = (R₀ + a / 2) / 2 := ⟨_, rfl⟩
  have hR₀₁ : R₀ < R₁ := by rw [hR₁def]; linarith
  have hR₁a : 2 * R₁ < a := by rw [hR₁def]; linarith
  have hR₁0 : 0 < R₁ := hR₀.trans hR₀₁
  have hTz1 : ∀ x : R3, R₁ < ‖x‖ → T x = 0 := fun x hx => hTz x (hR₀₁.trans hx)
  have hSz1 : ∀ x : R3, R₁ < ‖x‖ → S x = 0 := fun x hx => hSz x (hR₀₁.trans hx)
  -- the kernel near the origin
  have hqB : IntegrableOn q (Metric.closedBall 0 (2 * R₁)) :=
    hq.mono_set ((closedBall_subset_openCube hR₁a).trans (openCube_subset_ball hχs hχa))
  -- the densities
  have hχ2 : ContDiff ℝ 2 χ := contDiff_two_of_top hχ
  have h0 : ∀ i : Fin 6, IntegrableOn (fun y => q y * Δ χ y) (facePiece a i) := fun i =>
    (integrable_mul_of_integrableOn_ball hq (continuous_laplacian hχ2)
      (hχc.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset χ)))
      ((tsupport_laplacian_subset χ).trans hχs)).integrableOn
  have hj : ∀ i : Fin 6, ∀ j : Fin 3,
      IntegrableOn (fun y => q y * dirDeriv e3 j χ y) (facePiece a i) := fun i j =>
    (integrable_mul_of_integrableOn_ball hq (continuous_dirDeriv e3 j hχ2)
      (hasCompactSupport_dirDeriv e3 j hχc) ((tsupport_dirDeriv_subset j χ).trans hχs)).integrableOn
  have hW : ∀ i : Fin 6, AEStronglyMeasurable (faceDensity k a i q χ) volume ∧
      Integrable (fun ξ : R2 => ‖faceDensity k a i q χ ξ‖ *
        Real.exp (2 * R₁ * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) := fun i =>
    ⟨aestronglyMeasurable_faceDensity k a i (h0 i) (hj i),
      integrable_norm_faceDensity_mul_exp hk hR₁0.le hR₁a i (h0 i) (hj i)⟩
  obtain ⟨CR, hCR⟩ : ∃ CR : ℝ, CR = ∑ i : Fin 6, ∫ ξ : R2, ‖faceDensity k a i q χ ξ‖ *
      Real.exp (2 * R₁ * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) := ⟨_, rfl⟩
  have hCR0 : 0 ≤ CR := by
    rw [hCR]
    exact Finset.sum_nonneg fun i _ =>
      integral_nonneg fun ξ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨Kq, hKq⟩ : ∃ Kq : ℝ, Kq = ∫ z in Metric.closedBall (0 : R3) (2 * R₁), ‖q z‖ :=
    ⟨_, rfl⟩
  have hKq0 : 0 ≤ Kq := by rw [hKq]; exact integral_nonneg fun _ => norm_nonneg _
  obtain ⟨cB, hcB⟩ : ∃ cB : ℝ,
      cB = (volume (Metric.closedBall (0 : R3) R₁)).toReal ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hcB0 : 0 ≤ cB := by rw [hcB]; exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  obtain ⟨nT, hnT⟩ : ∃ n : ℝ, n = (eLpNorm T 2 volume).toReal := ⟨_, rfl⟩
  obtain ⟨nS, hnS⟩ : ∃ n : ℝ, n = (eLpNorm S 2 volume).toReal := ⟨_, rfl⟩
  have hnT0 : 0 ≤ nT := by rw [hnT]; exact ENNReal.toReal_nonneg
  have hnS0 : 0 ≤ nS := by rw [hnS]; exact ENNReal.toReal_nonneg
  obtain ⟨Ct, hCt⟩ : ∃ Ct : ℝ, Ct = Kq + CR * cB ^ 2 + 1 := ⟨_, rfl⟩
  have hCt0 : 0 < Ct := by rw [hCt]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = nT + nS + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  -- `‖L - R‖ ≤ ε` for every `ε > 0`
  have key : ∀ ε : ℝ, 0 < ε → ‖lhsForm q T S - rhsForm k a q χ T S‖ ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min 1 (ε / (Ct * M)) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min one_pos (by positivity)
    have hδ1 : δ ≤ 1 := by rw [hδdef]; exact min_le_left _ _
    have hδε : δ * (Ct * M) ≤ ε := by
      have h1 : δ ≤ ε / (Ct * M) := by rw [hδdef]; exact min_le_right _ _
      calc δ * (Ct * M) ≤ ε / (Ct * M) * (Ct * M) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
    obtain ⟨T', hT', hT's, hTT'⟩ := exists_smooth_approx hT2 hR₀ hR₀₁ hTz hδ0
    obtain ⟨S', hS', hS's, hSS'⟩ := exists_smooth_approx hS2 hR₀ hR₀₁ hSz hδ0
    have hT'c : HasCompactSupport T' :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₁)
        ((subset_tsupport _).trans hT's)
    have hS'c : HasCompactSupport S' :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₁)
        ((subset_tsupport _).trans hS's)
    have hT'm : Measurable T' := hT'.continuous.measurable
    have hS'm : Measurable S' := hS'.continuous.measurable
    have hT'2 : MemLp T' 2 volume := hT'.continuous.memLp_of_hasCompactSupport hT'c
    have hS'2 : MemLp S' 2 volume := hS'.continuous.memLp_of_hasCompactSupport hS'c
    have hT'z := eq_zero_of_tsupport hT's
    have hS'z := eq_zero_of_tsupport hS's
    -- the smooth identity
    have hsm : lhsForm q T' S' = rhsForm k a q χ T' S' :=
      kernel_product_form_of_free hk hq hfree hχ hχc hχs hχa hT'.continuous hS' hR₁0.le hR₁a
        hT's hS's
    -- the two difference bounds
    have hL := lhsForm_sub_le hqB hTm hSm hT'm hS'm hT2 hS2 hT'2 hS'2 hTz1 hSz1 hT'z hS'z
    rw [← hKq, ← hnS] at hL
    have hR := rhsForm_sub_le hW hCR (integrable_of_memLp_two_of_ball hT2 hTz1)
      (integrable_of_memLp_two_of_ball hS2 hSz1) (integrable_of_memLp_two_of_ball hT'2 hT'z)
      (integrable_of_memLp_two_of_ball hS'2 hS'z) hTz1 hSz1 hT'z hS'z
    -- the norms
    obtain ⟨dT, hdT⟩ : ∃ d : ℝ, d = (eLpNorm (T - T') 2 volume).toReal := ⟨_, rfl⟩
    obtain ⟨dS, hdS⟩ : ∃ d : ℝ, d = (eLpNorm (S - S') 2 volume).toReal := ⟨_, rfl⟩
    obtain ⟨nT', hnT'⟩ : ∃ d : ℝ, d = (eLpNorm T' 2 volume).toReal := ⟨_, rfl⟩
    rw [← hdT, ← hdS, ← hnT'] at hL
    have ndT : dT ≤ δ := by rw [hdT]; exact ENNReal.toReal_le_of_le_ofReal hδ0.le hTT'
    have ndS : dS ≤ δ := by rw [hdS]; exact ENNReal.toReal_le_of_le_ofReal hδ0.le hSS'
    have nT'le : nT' ≤ nT + δ := by
      have := eLpNorm_toReal_le_add hT2 hT'2
      rw [← hnT, ← hnT', ← hdT] at this
      linarith
    have i1 := integral_norm_le_eLpNorm_two (R := R₁) (hTm.sub hT'm) (hT2.sub hT'2) fun x hx => by
      simp [hTz1 x hx, hT'z x hx]
    have i2 := integral_norm_le_eLpNorm_two hSm hS2 hSz1
    have i3 := integral_norm_le_eLpNorm_two hT'm hT'2 hT'z
    have i4 := integral_norm_le_eLpNorm_two (R := R₁) (hSm.sub hS'm) (hS2.sub hS'2) fun x hx => by
      simp [hSz1 x hx, hS'z x hx]
    rw [← hcB, ← hdT] at i1
    rw [← hcB, ← hnS] at i2
    rw [← hcB, ← hnT'] at i3
    rw [← hcB, ← hdS] at i4
    have hdT0 : 0 ≤ dT := by rw [hdT]; exact ENNReal.toReal_nonneg
    have hdS0 : 0 ≤ dS := by rw [hdS]; exact ENNReal.toReal_nonneg
    have hT'0 : 0 ≤ nT' := by rw [hnT']; exact ENNReal.toReal_nonneg
    rw [hCt, hM] at hδε
    have hsplit : lhsForm q T S - rhsForm k a q χ T S =
        (lhsForm q T S - lhsForm q T' S') - (rhsForm k a q χ T S - rhsForm k a q χ T' S') := by
      rw [hsm]; ring
    rw [hsplit]
    exact (norm_sub_le _ _).trans (eps_arith hKq0 hCR0 hcB0 hnS0 hdT0 hdS0 hT'0
      (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
      hδ0 hδ1 hδε ndT ndS nT'le i1 i2 i3 i4 hL hR)
  have h0 : ‖lhsForm q T S - rhsForm k a q χ T S‖ ≤ 0 :=
    le_of_forall_pos_le_add fun ε hε => by rw [zero_add]; exact key ε hε
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end ProductL2

section NovikovKernel

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- **NB-3c (part 1) for the Novikov kernel.** For `ζ · ζ = k²`, `k > 0`, `q = G_ζ - Φ_k`, a
cutoff `χ` supported in `B(0, r)`, `r < L/2`, equal to `1` on `(-a, a)³`, and measurable
`T, S ∈ L²(ℝ³)` vanishing off `B̄(0, R₀)`, `0 < R₀`, `2R₀ < a`: the product form holds. -/
theorem novikovKernel_product_form_L2 {k : ℝ} (hk : 0 < k)
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) {r : ℝ}
    (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1)
    {T S : R3 → ℂ} (hTm : Measurable T) (hSm : Measurable S) (hT2 : MemLp T 2 volume)
    (hS2 : MemLp S 2 volume) {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀a : 2 * R₀ < a)
    (hTz : ∀ x : R3, R₀ < ‖x‖ → T x = 0) (hSz : ∀ x : R3, R₀ < ‖x‖ → S x = 0) :
    ∫ x, T x * ∫ y, (faddeevKernelR h hL (x - y) - helmholtzGreen3D k (x - y)) * S y =
      ∑ i : Fin 6, ∫ ξ : R2,
        faceDensity k a i (fun y => faddeevKernelR h hL y - helmholtzGreen3D k y) χ ξ *
          ((∫ x, T x * faceWave k (faceIso i) ξ x) *
            ∫ y, S y * faceWave k (faceIso i) ξ (-y)) :=
  kernel_product_form_L2_of_free hk (integrableOn_novikovKernel_ball h hL hr hrL.le)
    (fun _ hφ hφc hφs =>
      faddeevKernelR_sub_green_helmholtz_free hk.ne' hζ h hL hr.le hrL hφ hφc hφs)
    hχ hχc hχs hχa hTm hSm hT2 hS2 hR₀ hR₀a hTz hSz

end NovikovKernel

end MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D
