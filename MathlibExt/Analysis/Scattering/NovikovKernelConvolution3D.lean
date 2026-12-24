/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D

/-!
# The kernel of the periodic Faddeev resolvent (NB-1)

Hähner's periodic Faddeev resolvent `G_{ζ,b}` on `L²(𝕋³)` (`faddeevTorusOpG`) is the Fourier
multiplier with symbol `λ_n(ζ, b)⁻¹`. This file shows that the symbol is square summable, so the
resolvent is convolution with an explicit kernel, and that the kernel minus the outgoing
Helmholtz kernel is a free Helmholtz solution near the origin:

* `torusConv`, `mFourierCoeff_torusConv`: convolution on the 3-torus multiplies Fourier
  coefficients;
* `memℓp_faddeevKernelSeq`: `n ↦ λ_n⁻¹` is in `ℓ²(ℤ³)` (`‖λ_n‖ ≥ δ (1 + |ν_n|²)`);
* `faddeevKernelTorus`, `faddeevTorusOpG_ae_eq_torusConv`: `G_{ζ,b} f = g ∗ f` a.e.;
* `faddeevKernelR`, `faddeevPot_ae_eq_kernel`: on `ℝ³` the periodic Faddeev potential is
  `∫_X G_ζ(x - y) k² η(y) F(y) dy` for the explicit kernel `G_ζ`;
* `faddeevKernelR_sub_green_helmholtz_free`: `(Δ + k²)(G_ζ - Φ_k) = 0` in distributions on
  `B(0, L/2)`, for `ζ · ζ = k²`, `k ≠ 0`.

This is rung NB-1 of the data-only Novikov route: with it, `Q_ζ = G_ζ - G₀` has a pointwise
kernel `q(x - y)` that is Helmholtz-free on `B(0, L/2)`, which NB-2 expands in free complex
plane waves.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D

/-! ### Section 1: convolution on the 3-torus -/

section TorusConvolution

/-- Pointwise character identity `e_n(x + y) = e_n(x) e_n(y)` on the circle. -/
theorem fourier_add_pt (m : ℤ) (x y : UnitAddCircle) :
    fourier m (x + y) = fourier m x * fourier m y := by
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add]
  rfl

/-- Pointwise character identity `e_n(x + y) = e_n(x) e_n(y)` on the 3-torus. -/
theorem mFourier_add_pt (n : Fin 3 → ℤ) (x y : UnitAddTorus (Fin 3)) :
    UnitAddTorus.mFourier n (x + y) =
      UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  change ∏ i : Fin 3, fourier (n i) ((x + y) i) =
    (∏ i : Fin 3, fourier (n i) (x i)) * ∏ i : Fin 3, fourier (n i) (y i)
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => fourier_add_pt (n i) (x i) (y i)

/-- Convolution on the 3-torus: `(g ∗ f)(τ) = ∫ g(τ - σ) f(σ) dσ`. -/
def torusConv (g f : UnitAddTorus (Fin 3) → ℂ) (τ : UnitAddTorus (Fin 3)) : ℂ :=
  ∫ σ, g (τ - σ) * f σ ∂torusMeasure3

theorem integrable_conv_prod {g f : UnitAddTorus (Fin 3) → ℂ} (hg : Integrable g torusMeasure3)
    (hf : Integrable f torusMeasure3) :
    Integrable (fun p : UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3) => g (p.1 - p.2) * f p.2)
      (torusMeasure3.prod torusMeasure3) :=
  (measurePreserving_sub_prod torusMeasure3 torusMeasure3).integrable_comp_of_integrable
    (hg.mul_prod hf)

/-- The shear `(τ, σ) ↦ (τ - σ, σ)` as a measurable equivalence. -/
def shearSub : (UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3)) ≃ᵐ
    (UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3)) where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3) => (p.1 - p.2, p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3) => (p.1 + p.2, p.2))
    fun_prop

/-- Fourier coefficients as `torusMeasure3` integrals. -/
theorem mFourierCoeff_eq_torus (F : UnitAddTorus (Fin 3) → ℂ) (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff F n =
      ∫ τ, UnitAddTorus.mFourier (-n) τ * F τ ∂torusMeasure3 := by
  unfold UnitAddTorus.mFourierCoeff
  refine integral_congr_ae ?_
  exact Filter.Eventually.of_forall fun τ => smul_eq_mul _ _

/-- **Convolution theorem on the 3-torus:** `(g ∗ f)^(n) = ĝ(n) f̂(n)` for integrable `g, f`. -/
theorem mFourierCoeff_torusConv {g f : UnitAddTorus (Fin 3) → ℂ}
    (hg : Integrable g torusMeasure3) (hf : Integrable f torusMeasure3) (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (torusConv g f) n =
      UnitAddTorus.mFourierCoeff g n * UnitAddTorus.mFourierCoeff f n := by
  obtain ⟨e, he⟩ : ∃ e : UnitAddTorus (Fin 3) → ℂ,
      e = fun τ => UnitAddTorus.mFourier (-n) τ := ⟨_, rfl⟩
  have he1 : ∀ τ, UnitAddTorus.mFourier (-n) τ = e τ := fun τ => by rw [he]
  have hint := integrable_conv_prod hg hf
  have hint' : Integrable (fun p : UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3) =>
      e p.1 * (g (p.1 - p.2) * f p.2)) (torusMeasure3.prod torusMeasure3) := by
    refine hint.bdd_mul (c := 1) ?_ ?_
    · rw [he]
      exact ((UnitAddTorus.mFourier (-n)).continuous.comp continuous_fst).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p => ?_
      have := (UnitAddTorus.mFourier (-n)).norm_coe_le_norm p.1
      rw [UnitAddTorus.mFourier_norm, he1] at this
      exact this
  have hchar : ∀ p : UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3),
      e p.1 = e (p.1 - p.2) * e p.2 := by
    intro p
    rw [← he1, ← he1, ← he1, ← mFourier_add_pt, sub_add_cancel]
  rw [mFourierCoeff_eq_torus, mFourierCoeff_eq_torus, mFourierCoeff_eq_torus]
  simp only [he1]
  have s1 : ∫ τ, e τ * torusConv g f τ ∂torusMeasure3 =
      ∫ τ, ∫ σ, e τ * (g (τ - σ) * f σ) ∂torusMeasure3 ∂torusMeasure3 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    exact (integral_const_mul _ _).symm
  have s2 : ∫ τ, ∫ σ, e τ * (g (τ - σ) * f σ) ∂torusMeasure3 ∂torusMeasure3 =
      ∫ p, e p.1 * (g (p.1 - p.2) * f p.2) ∂(torusMeasure3.prod torusMeasure3) :=
    (integral_prod _ hint').symm
  have s3 : ∫ p, e p.1 * (g (p.1 - p.2) * f p.2) ∂(torusMeasure3.prod torusMeasure3) =
      ∫ p, (e (p.1 - p.2) * g (p.1 - p.2)) * (e p.2 * f p.2)
        ∂(torusMeasure3.prod torusMeasure3) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [hchar p]
    ring
  have s4 : ∫ p, (e (p.1 - p.2) * g (p.1 - p.2)) * (e p.2 * f p.2)
        ∂(torusMeasure3.prod torusMeasure3) =
      ∫ p, (e p.1 * g p.1) * (e p.2 * f p.2) ∂(torusMeasure3.prod torusMeasure3) :=
    (measurePreserving_sub_prod torusMeasure3 torusMeasure3).integral_comp
      shearSub.measurableEmbedding
      (fun q : UnitAddTorus (Fin 3) × UnitAddTorus (Fin 3) => (e q.1 * g q.1) * (e q.2 * f q.2))
  have s5 : ∫ p, (e p.1 * g p.1) * (e p.2 * f p.2) ∂(torusMeasure3.prod torusMeasure3) =
      (∫ τ, e τ * g τ ∂torusMeasure3) * ∫ τ, e τ * f τ ∂torusMeasure3 :=
    integral_prod_mul (μ := torusMeasure3) (ν := torusMeasure3)
      (fun τ => e τ * g τ) (fun τ => e τ * f τ)
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

end TorusConvolution

/-! ### Section 2: the Faddeev symbol is square summable -/

section SymbolL2

/-- `m ↦ (1 + m²)^(-2/3)` is summable over `ℤ`. -/
theorem summable_one_add_sq_rpow :
    Summable (fun m : ℤ => (1 + (m : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))) := by
  have hb := Real.summable_abs_int_rpow (b := 4 / 3) (by norm_num)
  refine Summable.of_norm_bounded_eventually hb ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).eventually_cofinite_notMem] with m hm
  simp only [Set.mem_singleton_iff] at hm
  have hpos : 0 < (1 + (m : ℝ) ^ 2) := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  have h1 : |(m : ℝ)| ^ (2 : ℝ) ≤ 1 + (m : ℝ) ^ 2 := by
    rw [show |(m : ℝ)| ^ (2 : ℝ) = (m : ℝ) ^ 2 by rw [Real.rpow_two, sq_abs]]
    linarith
  have hm' : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
  calc (1 + (m : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))
      ≤ (|(m : ℝ)| ^ (2 : ℝ)) ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    _ = |(m : ℝ)| ^ (-(4 / 3 : ℝ)) := by
        rw [← Real.rpow_mul (abs_nonneg _)]; norm_num

/-- `n ↦ (1 + Σ_j n_j²)⁻²` is summable over `ℤ³`. -/
theorem summable_one_add_normSq_inv_sq :
    Summable (fun n : Fin 3 → ℤ => ((1 + ∑ j, ((n j : ℝ)) ^ 2) ^ 2)⁻¹) := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ → ℝ, u = fun m : ℤ => (1 + (m : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) :=
    ⟨_, rfl⟩
  have hu0 : ∀ m, 0 ≤ u m := fun m => by rw [hu]; exact Real.rpow_nonneg (by positivity) _
  have hsu : Summable u := hu ▸ summable_one_add_sq_rpow
  have hnu : Summable (fun m => ‖u m‖) := hsu.congr fun m => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu0 m)]
  have h2 : Summable (fun p : ℤ × ℤ => u p.1 * u p.2) :=
    summable_mul_of_summable_norm (f := u) (g := u) hnu hnu
  have h3 : Summable (fun p : ℤ × (ℤ × ℤ) => u p.1 * (u p.2.1 * u p.2.2)) :=
    summable_mul_of_summable_norm (f := u) (g := fun q : ℤ × ℤ => u q.1 * u q.2) hnu
      (h2.congr fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu0 _) (hu0 _))])
  let E : (Fin 3 → ℤ) ≃ ℤ × (ℤ × ℤ) :=
    { toFun := fun n => (n 0, (n 1, n 2))
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun n => by ext j; fin_cases j <;> rfl
      right_inv := fun p => rfl }
  have h3' : Summable (fun n : Fin 3 → ℤ => u (n 0) * (u (n 1) * u (n 2))) :=
    (E.summable_iff (f := fun p : ℤ × (ℤ × ℤ) => u p.1 * (u p.2.1 * u p.2.2))).mpr h3
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h3'
  obtain ⟨a, ha'⟩ : ∃ a : ℝ, a = (n 0 : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : ℝ, b = (n 1 : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, c = (n 2 : ℝ) ^ 2 := ⟨_, rfl⟩
  have ha : 0 ≤ a := ha' ▸ sq_nonneg _
  have hb : 0 ≤ b := hb' ▸ sq_nonneg _
  have hc : 0 ≤ c := hc' ▸ sq_nonneg _
  have hS : ∑ j, ((n j : ℤ) : ℝ) ^ 2 = a + b + c := by
    simp [Fin.sum_univ_three, ha', hb', hc']
  rw [hS]
  have hSpos : 0 < 1 + (a + b + c) := by positivity
  have hprod : u (n 0) * (u (n 1) * u (n 2)) =
      ((1 + a) * (1 + b) * (1 + c)) ^ (-(2 / 3 : ℝ)) := by
    rw [hu, ha', hb', hc']
    dsimp only
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    ring
  rw [hprod]
  have hle : (1 + a) * (1 + b) * (1 + c) ≤ (1 + (a + b + c)) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : 1 + a ≤ 1 + (a + b + c) := by linarith
    have h2 : 1 + b ≤ 1 + (a + b + c) := by linarith
    have h3 : 1 + c ≤ 1 + (a + b + c) := by linarith
    have := mul_le_mul (mul_le_mul h1 h2 (by positivity) hSpos.le) h3 (by positivity)
      (by positivity)
    nlinarith
  calc ((1 + (a + b + c)) ^ 2)⁻¹ = ((1 + (a + b + c)) ^ (3 : ℝ)) ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_mul hSpos.le, show (3 : ℝ) * (-(2 / 3)) = -(2 : ℝ) by norm_num,
          Real.rpow_neg hSpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    _ ≤ ((1 + a) * (1 + b) * (1 + c)) ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)

/-- `ν_L(n)_j² ≥ (π/L)² n_j²` (the half shift in the third coordinate costs a factor 4). -/
theorem shiftedFreq_sq_ge (L : ℝ) (n : Fin 3 → ℤ) (j : Fin 3) :
    (Real.pi / L) ^ 2 * ((n j : ℝ)) ^ 2 ≤ shiftedFreq L n j ^ 2 := by
  unfold shiftedFreq
  have hfac : (2 * Real.pi / L) ^ 2 = 4 * (Real.pi / L) ^ 2 := by ring
  have hp : 0 ≤ (Real.pi / L) ^ 2 := sq_nonneg _
  rw [mul_pow, hfac]
  have key : ((n j : ℝ)) ^ 2 ≤ 4 * (((n j : ℝ)) + if j = 2 then (1 / 2 : ℝ) else 0) ^ 2 := by
    split_ifs
    · rcases le_or_gt 0 (n j) with h | h
      · have : (0 : ℝ) ≤ n j := by exact_mod_cast h
        nlinarith
      · have : (n j : ℝ) ≤ -1 := by exact_mod_cast (show n j ≤ -1 by omega)
        nlinarith
    · nlinarith [sq_nonneg ((n j : ℝ))]
  nlinarith

/-- Real part of the symbol: `Re λ_n ≥ |ν_n|²/2 - 2 ‖Re ζ‖²`. -/
theorem faddeevEigG_re_ge (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (n : Fin 3 → ℤ) :
    (∑ j, shiftedFreq L n j ^ 2) / 2 - 2 * ‖ζ.re‖ ^ 2 ≤ (faddeevEigG ζ b L n).re := by
  have hterm : ∀ j : Fin 3,
      ((((shiftedFreq L n j : ℝ) : ℂ) ^ 2 +
        2 * evalR ζ (b j) * ((shiftedFreq L n j : ℝ) : ℂ))).re =
        shiftedFreq L n j ^ 2 + 2 * ⟪ζ.re, b j⟫ * shiftedFreq L n j := by
    intro j
    simp [evalR, Complex.mul_re, sq]
  have hpars : ∑ j : Fin 3, ⟪ζ.re, b j⟫ ^ 2 = ‖ζ.re‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner ζ.re ζ.re]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (b j) ζ.re, sq]
  unfold faddeevEigG
  rw [Complex.re_sum]
  simp_rw [hterm]
  rw [← hpars, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (shiftedFreq L n j + 2 * ⟪ζ.re, b j⟫)]

end SymbolL2

/-! ### Section 3: the kernel of `G_{ζ,b}` -/

section Kernel

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- Explicit constant in the lower bound `‖λ_n‖ ≥ δ (1 + Σ n_j²)`. -/
def kernelDelta (ζ : ComplexVec3) (c L : ℝ) : ℝ :=
  min ((2 * Real.pi * c / L) / (2 * (2 * Real.pi * c / L + 2 * ‖ζ.re‖ ^ 2)) *
      (Real.pi / L) ^ 2 / 2) ((2 * Real.pi * c / L) / 2)

theorem kernelDelta_pos (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) :
    0 < kernelDelta ζ c L := by
  have hc := h.pos
  unfold kernelDelta
  have h0 : 0 < 2 * Real.pi * c / L := by positivity
  refine lt_min ?_ (by positivity)
  have : 0 < 2 * (2 * Real.pi * c / L + 2 * ‖ζ.re‖ ^ 2) := by positivity
  have : 0 < (Real.pi / L) ^ 2 := by positivity
  positivity

/-- **Quadratic lower bound of the Faddeev symbol:** `‖λ_n‖ ≥ δ (1 + Σ_j n_j²)`. -/
theorem norm_faddeevEigG_ge_quadratic (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    (n : Fin 3 → ℤ) :
    kernelDelta ζ c L * (1 + ∑ j, ((n j : ℝ)) ^ 2) ≤ ‖faddeevEigG ζ b L n‖ := by
  have hc := h.pos
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = 2 * Real.pi * c / L := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ‖ζ.re‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (Real.pi / L) ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ j, ((n j : ℝ)) ^ 2 := ⟨_, rfl⟩
  have hc0pos : 0 < c0 := by rw [hc0]; positivity
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hlam1 : c0 ≤ ‖faddeevEigG ζ b L n‖ := hc0 ▸ norm_faddeevEigG_ge h hL n
  have hre := faddeevEigG_re_ge ζ b L n
  have hν : p * N ≤ ∑ j, shiftedFreq L n j ^ 2 := by
    rw [hp, hN, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => shiftedFreq_sq_ge L n j
  have hlam2 : p * N / 2 - 2 * A ≤ ‖faddeevEigG ζ b L n‖ := by
    have := Complex.re_le_norm (faddeevEigG ζ b L n)
    rw [hA]; linarith
  obtain ⟨t, ht⟩ : ∃ t, t = c0 / (2 * (c0 + 2 * A)) := ⟨_, rfl⟩
  have hden : 0 < 2 * (c0 + 2 * A) := by positivity
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hden]; linarith
  have htA : (1 - t) * c0 - 2 * t * A = c0 / 2 := by
    rw [ht]; field_simp; ring
  have hδ : kernelDelta ζ c L = min (t * p / 2) (c0 / 2) := by
    unfold kernelDelta; rw [← hc0, ← hA, ← hp, ← ht]
  rw [hδ, ← hN]
  have hcomb : t * (p * N / 2 - 2 * A) + (1 - t) * c0 ≤ ‖faddeevEigG ζ b L n‖ := by
    nlinarith
  have hm1 : min (t * p / 2) (c0 / 2) * N ≤ t * p / 2 * N :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hN0
  have hm2 : min (t * p / 2) (c0 / 2) ≤ c0 / 2 := min_le_right _ _
  nlinarith

/-- The Faddeev kernel sequence `n ↦ λ_n(ζ, b)⁻¹`. -/
def faddeevKernelSeq (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (n : Fin 3 → ℤ) : ℂ := (faddeevEigG ζ b L n)⁻¹

/-- **The Faddeev symbol is square summable:** `n ↦ λ_n⁻¹ ∈ ℓ²(ℤ³)`. -/
theorem memℓp_faddeevKernelSeq (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) :
    Memℓp (faddeevKernelSeq ζ b L) 2 := by
  have hδ := kernelDelta_pos h hL
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_one_add_normSq_inv_sq.mul_left ((kernelDelta ζ c L) ^ 2)⁻¹)
  have hq := norm_faddeevEigG_ge_quadratic h hL n
  obtain ⟨N, hN⟩ : ∃ N, N = ∑ j, ((n j : ℝ)) ^ 2 := ⟨_, rfl⟩
  rw [← hN] at hq ⊢
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hpos : 0 < kernelDelta ζ c L * (1 + N) := by positivity
  have hlampos : 0 < ‖faddeevEigG ζ b L n‖ := hpos.trans_le hq
  unfold faddeevKernelSeq
  rw [norm_inv, show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    inv_pow]
  calc (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ ≤ ((kernelDelta ζ c L * (1 + N)) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hq 2)
    _ = ((kernelDelta ζ c L) ^ 2)⁻¹ * ((1 + N) ^ 2)⁻¹ := by rw [mul_pow, mul_inv]

/-- **The kernel of Hähner's periodic Faddeev resolvent** `g = Σ_n λ_n⁻¹ e_n ∈ L²(𝕋³)`. -/
def faddeevKernelTorus (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) : L2Torus3 :=
  (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm ⟨_, memℓp_faddeevKernelSeq h hL⟩

theorem mFourierCoeff_faddeevKernelTorus (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (faddeevKernelTorus h hL : UnitAddTorus (Fin 3) → ℂ) n =
      (faddeevEigG ζ b L n)⁻¹ := by
  rw [← UnitAddTorus.mFourierBasis_repr, faddeevKernelTorus, LinearIsometryEquiv.apply_symm_apply]
  rfl

end Kernel

/-! ### Section 4: the resolvent is convolution with its kernel -/

section ResolventConvolution

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

theorem torusMeasure3_isNegInvariant : torusMeasure3.IsNegInvariant := by
  have : (AddCircle.haarAddCircle (T := 1)).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  exact Measure.pi.isNegInvariant _

theorem integrable_of_L2Torus3 (g : L2Torus3) :
    Integrable (g : UnitAddTorus (Fin 3) → ℂ) torusMeasure3 :=
  (Lp.memLp g).integrable (by norm_num)

/-- `σ ↦ g(τ - σ)` is in `L²` with the same norm integral. -/
theorem memLp_sub_left (g : L2Torus3) (τ : UnitAddTorus (Fin 3)) :
    MemLp (fun σ => (g : UnitAddTorus (Fin 3) → ℂ) (τ - σ)) 2 torusMeasure3 := by
  have := torusMeasure3_isNegInvariant
  exact (Lp.memLp g).comp_measurePreserving (Measure.measurePreserving_sub_left torusMeasure3 τ)

theorem integral_norm_sq_sub_left (g : L2Torus3) (τ : UnitAddTorus (Fin 3)) :
    ∫ σ, ‖(g : UnitAddTorus (Fin 3) → ℂ) (τ - σ)‖ ^ (2 : ℝ) ∂torusMeasure3 =
      ∫ σ, ‖(g : UnitAddTorus (Fin 3) → ℂ) σ‖ ^ (2 : ℝ) ∂torusMeasure3 := by
  have := torusMeasure3_isNegInvariant
  exact (Measure.measurePreserving_sub_left torusMeasure3 τ).integral_comp
    (MeasurableEquiv.subLeft τ).measurableEmbedding
    (fun σ => ‖(g : UnitAddTorus (Fin 3) → ℂ) σ‖ ^ (2 : ℝ))

/-- Pointwise Cauchy–Schwarz bound for the torus convolution of two `L²` functions. -/
theorem norm_torusConv_le (g f : L2Torus3) (τ : UnitAddTorus (Fin 3)) :
    ‖torusConv g f τ‖ ≤
      (∫ σ, ‖(g : UnitAddTorus (Fin 3) → ℂ) σ‖ ^ (2 : ℝ) ∂torusMeasure3) ^ (1 / (2 : ℝ)) *
      (∫ σ, ‖(f : UnitAddTorus (Fin 3) → ℂ) σ‖ ^ (2 : ℝ) ∂torusMeasure3) ^ (1 / (2 : ℝ)) := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hg2 : MemLp (fun σ => (g : UnitAddTorus (Fin 3) → ℂ) (τ - σ)) (ENNReal.ofReal 2)
      torusMeasure3 := by rw [h2]; exact memLp_sub_left g τ
  have hf2 : MemLp (f : UnitAddTorus (Fin 3) → ℂ) (ENNReal.ofReal 2) torusMeasure3 := by
    rw [h2]; exact Lp.memLp f
  have hH := integral_mul_norm_le_Lp_mul_Lq (μ := torusMeasure3) Real.HolderConjugate.two_two
    hg2 hf2
  rw [integral_norm_sq_sub_left g τ] at hH
  refine le_trans ?_ hH
  unfold torusConv
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  exact norm_mul _ _

theorem aestronglyMeasurable_torusConv (g f : L2Torus3) :
    AEStronglyMeasurable (torusConv g f) torusMeasure3 :=
  (integrable_conv_prod (integrable_of_L2Torus3 g)
    (integrable_of_L2Torus3 f)).aestronglyMeasurable.integral_prod_right'

theorem memLp_torusConv (g f : L2Torus3) : MemLp (torusConv g f) 2 torusMeasure3 :=
  MemLp.of_bound (aestronglyMeasurable_torusConv g f) _
    (Filter.Eventually.of_forall (norm_torusConv_le g f))

/-- **Hähner's periodic Faddeev resolvent is convolution with its kernel:**
`G_{ζ,b} f = g ∗ f` a.e., `g = faddeevKernelTorus`. -/
theorem faddeevTorusOpG_ae_eq_torusConv (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    (f : L2Torus3) :
    (faddeevTorusOpG ζ b h hL f : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      torusConv (faddeevKernelTorus h hL) f := by
  have hm := memLp_torusConv (faddeevKernelTorus h hL) f
  suffices hEq : faddeevTorusOpG ζ b h hL f = hm.toLp _ by
    rw [hEq]; exact hm.coeFn_toLp
  apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
  ext n
  rw [faddeevTorusOpG_repr, UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr]
  have hcoef : UnitAddTorus.mFourierCoeff (hm.toLp _ : UnitAddTorus (Fin 3) → ℂ) n =
      UnitAddTorus.mFourierCoeff (torusConv (faddeevKernelTorus h hL) f) n := by
    rw [mFourierCoeff_eq_torus, mFourierCoeff_eq_torus]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with τ hτ
    rw [hτ]
  rw [hcoef, mFourierCoeff_torusConv (integrable_of_L2Torus3 _) (integrable_of_L2Torus3 _),
    mFourierCoeff_faddeevKernelTorus]

end ResolventConvolution

/-! ### Section 5: the kernel of the periodic Faddeev potential on `ℝ³` -/

section KernelR3

open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ} {X : Set R3}

/-- **Kernel of the periodic Faddeev potential** on `ℝ³`:
`G_ζ(z) = L⁻³ e^{iζ·z} e^{iπ⟨b₂,z⟩/L} g(Q_L⁻¹ z)`, `g = faddeevKernelTorus`. -/
def faddeevKernelR (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (z : R3) : ℂ :=
  (((L ^ 3)⁻¹ : ℝ) : ℂ) * cgoPlaneWave ζ z * halfPhase b L z *
    (faddeevKernelTorus h hL : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L z)

theorem boxToTorus_sub (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (x y : R3) :
    boxToTorus b L x - boxToTorus b L y = boxToTorus b L (x - y) := by
  funext j
  simp only [boxToTorus, Pi.sub_apply, inner_sub_right, sub_div]
  rfl

theorem halfPhase_mul_conj_eq (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (x y : R3) :
    halfPhase b L x * conj (halfPhase b L y) = halfPhase b L (x - y) := by
  unfold halfPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, inner_sub_right]
  push_cast
  ring

theorem cgoPlaneWave_mul_negVec (ζ : ComplexVec3) (x y : R3) :
    cgoPlaneWave ζ x * cgoPlaneWave (negVec ζ) y = cgoPlaneWave ζ (x - y) := by
  unfold cgoPlaneWave
  rw [evalR_negVec, ← Complex.exp_add]
  congr 1
  simp only [evalR, inner_sub_right]
  push_cast
  ring

/-- **Kernel form of the periodic Faddeev potential:** for a.e. `x` in the box,
`G_ζ(η F)(x) = ∫_X G_ζ(x - y) k² η(y) F(y) dy`. -/
theorem faddeevPot_ae_eq_kernel (k : ℝ) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    ∀ᵐ x ∂((volume : Measure R3).restrict (boxSet b L)),
      faddeevPot k X η ζ b h hL F x =
        ∫ y in X, faddeevKernelR h hL (x - y) * (((k ^ 2 : ℝ) : ℂ) * (η y * F y)) := by
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  set g := faddeevKernelTorus h hL
  have hconv := faddeevTorusOpG_ae_eq_torusConv h hL (faddeevSrc k X η ζ b L F)
  have hx := (quasiMeasurePreserving_boxToTorus (b := b) (L := L) hL).ae hconv
  filter_upwards [hx] with x hx
  unfold faddeevPot
  rw [hx]
  -- the convolution, with the source written on the box
  have h1 : torusConv g (faddeevSrc k X η ζ b L F) (boxToTorus b L x) =
      ∫ σ, (fun y => (g : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L x - boxToTorus b L y) *
        faddeevSrcFun k X η ζ b L F y) (torusToBox b L σ) ∂torusMeasure3 := by
    unfold torusConv
    refine integral_congr_ae ?_
    filter_upwards [faddeevSrc_coeFn k hX hXsub η ζ b hL hF] with σ hσ
    rw [hσ, boxToTorus_torusToBox hL]
  have hmeas : AEStronglyMeasurable (fun y => (g : UnitAddTorus (Fin 3) → ℂ)
      (boxToTorus b L x - boxToTorus b L y) * faddeevSrcFun k X η ζ b L F y)
      ((volume : Measure R3).restrict (boxSet b L)) := by
    have := torusMeasure3_isNegInvariant
    have hq : QuasiMeasurePreserving (fun y => boxToTorus b L x - boxToTorus b L y)
        ((volume : Measure R3).restrict (boxSet b L)) torusMeasure3 :=
      (Measure.measurePreserving_sub_left torusMeasure3 (boxToTorus b L x)
        ).quasiMeasurePreserving.comp (quasiMeasurePreserving_boxToTorus (b := b) (L := L) hL)
    exact ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving hq).mul
      ((memLp_faddeevSrcFun k hX hXsub η ζ b L hF).aestronglyMeasurable.restrict)
  rw [h1, integral_torusToBox b hL hmeas]
  -- restrict from the box to `X`
  have h2 : ∫ y in boxSet b L, (g : UnitAddTorus (Fin 3) → ℂ)
      (boxToTorus b L x - boxToTorus b L y) * faddeevSrcFun k X η ζ b L F y =
      ∫ y in X, (g : UnitAddTorus (Fin 3) → ℂ)
      (boxToTorus b L x - boxToTorus b L y) * faddeevSrcFun k X η ζ b L F y := by
    rw [← integral_indicator (measurableSet_boxSet b L),
      ← integral_indicator hX]
    congr 1
    funext y
    by_cases hy : y ∈ X
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hXbox hy)]
    · rw [Set.indicator_of_notMem hy]
      by_cases hyb : y ∈ boxSet b L
      · rw [Set.indicator_of_mem hyb]
        simp [faddeevSrcFun, Set.indicator_of_notMem hy]
      · rw [Set.indicator_of_notMem hyb]
  rw [h2, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun hX fun y hy => ?_
  simp only [faddeevSrcFun, Set.indicator_of_mem hy, faddeevKernelR]
  rw [boxToTorus_sub, ← halfPhase_mul_conj_eq b L x y, ← cgoPlaneWave_mul_negVec ζ x y]
  ring

end KernelR3

/-! ### Section 6: the kernel `q = G_ζ - Φ` is a free Helmholtz solution -/

section KernelFree

open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- Product integrability behind `integral_kernel_swap`. -/
theorem integrable_kernel_prod {K : R3 → ℂ} {ρ : ℝ} (hK : IntegrableOn K (Metric.ball 0 ρ))
    {X : Set R3} (hX : MeasurableSet X) {R₀ : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R₀)
    {S : R3 → ℂ} (hS : IntegrableOn S X) {ψ : R3 → ℂ} (hψc : Continuous ψ)
    (hψcs : HasCompactSupport ψ) {r : ℝ} (hψs : tsupport ψ ⊆ Metric.ball 0 r) (hρ : r + R₀ ≤ ρ) :
    Integrable (fun p : R3 × R3 => K (p.1 - p.2) * S p.2 * ψ p.1)
      ((volume : Measure R3).prod ((volume : Measure R3).restrict X)) := by
  obtain ⟨M, hM⟩ := hψc.bounded_above_of_compact_support hψcs
  set KB : R3 → ℂ := (Metric.ball (0 : R3) ρ).indicator K
  have hKB : Integrable KB := (integrable_indicator_iff measurableSet_ball).mpr hK
  have htr : ∀ x y, y ∈ X → K (x - y) * S y * ψ x = KB (x - y) * S y * ψ x := by
    intro x y hy
    by_cases hx : x ∈ tsupport ψ
    · have hxr := hψs hx
      have hyR := hXsub hy
      rw [Metric.mem_ball, dist_zero_right] at hxr
      rw [Metric.mem_closedBall, dist_zero_right] at hyR
      have : x - y ∈ Metric.ball (0 : R3) ρ := by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
          _ < r + R₀ := by linarith
          _ ≤ ρ := hρ
      simp only [KB, Set.indicator_of_mem this]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  set μX := (volume : Measure R3).restrict X
  have hprod : Integrable (fun p : R3 × R3 => KB (p.1 - p.2) * S p.2)
      ((volume : Measure R3).prod μX) :=
    (measurePreserving_sub_prod (volume : Measure R3) μX).integrable_comp_of_integrable
      (hKB.mul_prod hS)
  have h1 : Integrable (fun p : R3 × R3 => KB (p.1 - p.2) * S p.2 * ψ p.1)
      ((volume : Measure R3).prod μX) := by
    refine (hprod.bdd_mul (c := M) (hψc.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hM p.1)).congr ?_
    exact Filter.Eventually.of_forall fun p => by simp only [Function.comp_apply]; ring
  refine h1.congr ?_
  have hX' : ∀ᵐ p ∂((volume : Measure R3).prod μX), p.2 ∈ X :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure R3)) (ν := μX)).ae
      (ae_restrict_mem hX)
  filter_upwards [hX'] with p hp
  exact (htr p.1 p.2 hp).symm

/-- **Fubini for a convolution kernel against a test function.** If `K` is integrable on
`B(0, ρ)`, `X ⊆ closedBall 0 R₀`, `S ∈ L¹(X)` and `ψ` is continuous with support in `B(0, r)`,
`r + R₀ ≤ ρ`, then `∫ (∫_X K(x-y) S(y) dy) ψ(x) dx = ∫_X S(y) ∫ K(x-y) ψ(x) dx dy`. -/
theorem integral_kernel_swap {K : R3 → ℂ} {ρ : ℝ} (hK : IntegrableOn K (Metric.ball 0 ρ))
    {X : Set R3} (hX : MeasurableSet X) {R₀ : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R₀)
    {S : R3 → ℂ} (hS : IntegrableOn S X) {ψ : R3 → ℂ} (hψc : Continuous ψ)
    (hψcs : HasCompactSupport ψ) {r : ℝ} (hψs : tsupport ψ ⊆ Metric.ball 0 r) (hρ : r + R₀ ≤ ρ) :
    ∫ x, (∫ y in X, K (x - y) * S y) * ψ x =
      ∫ y in X, S y * ∫ x, K (x - y) * ψ x := by
  have hprod' := integrable_kernel_prod hK hX hXsub hS hψc hψcs hψs hρ
  calc ∫ x, (∫ y in X, K (x - y) * S y) * ψ x
      = ∫ x, ∫ y in X, K (x - y) * S y * ψ x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ y in X, ∫ x, K (x - y) * S y * ψ x := integral_integral_swap hprod'
    _ = ∫ y in X, S y * ∫ x, K (x - y) * ψ x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        ring

/-- The kernel pairing `y ↦ ∫ K(x - y) ψ(x) dx` is integrable on `X`. -/
theorem integrableOn_kernel_pairing {K : R3 → ℂ} {ρ : ℝ} (hK : IntegrableOn K (Metric.ball 0 ρ))
    {X : Set R3} (hX : MeasurableSet X) {R₀ : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R₀)
    (hXfin : volume X ≠ ⊤) {ψ : R3 → ℂ} (hψc : Continuous ψ)
    (hψcs : HasCompactSupport ψ) {r : ℝ} (hψs : tsupport ψ ⊆ Metric.ball 0 r) (hρ : r + R₀ ≤ ρ) :
    IntegrableOn (fun y => ∫ x, K (x - y) * ψ x) X := by
  have hS : IntegrableOn (fun _ : R3 => (1 : ℂ)) X := integrableOn_const hXfin
  have := (integrable_kernel_prod hK hX hXsub hS hψc hψcs hψs hρ).integral_prod_right
  change Integrable _ ((volume : Measure R3).restrict X)
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [mul_one]

end KernelFree

section KernelFree2

open scoped Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims

open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- The outgoing Helmholtz kernel is integrable on every ball about the origin. -/
theorem integrableOn_helmholtzGreen3D_ball (k : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (helmholtzGreen3D k) (Metric.ball (0 : R3) ρ) := by
  have hfin : volume (Metric.ball (0 : R3) ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict (Metric.ball (0 : R3) ρ)) :=
    isFiniteMeasure_restrict.mpr hfin
  have h2 : MemLp (helmholtzGreen3D k) 2 ((volume : Measure R3).restrict (Metric.ball 0 ρ)) := by
    rw [memLp_iff]
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)]
    · simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
      rw [lintegral_eNorm_sq_helmholtzGreen3D_ball k hρ]
      exact ENNReal.ofReal_lt_top
    · exact (measurable_helmholtzGreen3D k).aestronglyMeasurable
  exact h2.integrable (by norm_num)

/-- The periodic Faddeev kernel on `ℝ³` is integrable on `B(0, ρ)` for `ρ ≤ L/2`. -/
theorem integrableOn_faddeevKernelR_ball (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    {ρ : ℝ} (hρL : ρ ≤ L / 2) :
    IntegrableOn (faddeevKernelR h hL) (Metric.ball (0 : R3) ρ) := by
  have hsub : Metric.ball (0 : R3) ρ ⊆ boxSet b L :=
    (Metric.ball_subset_ball hρL).trans (ball_subset_boxSet b L)
  have hfin : volume (Metric.ball (0 : R3) ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict (Metric.ball (0 : R3) ρ)) :=
    isFiniteMeasure_restrict.mpr hfin
  have hg2 : MemLp (fun z => (faddeevKernelTorus h hL : UnitAddTorus (Fin 3) → ℂ)
      (boxToTorus b L z)) 2 ((volume : Measure R3).restrict (Metric.ball 0 ρ)) :=
    (memLp_comp_boxToTorus hL (Lp.memLp _)).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hg1 := hg2.integrable (by norm_num)
  have hb : ∀ z ∈ Metric.ball (0 : R3) ρ,
      ‖(((L ^ 3)⁻¹ : ℝ) : ℂ) * cgoPlaneWave ζ z * halfPhase b L z‖ ≤
        |(L ^ 3)⁻¹| * Real.exp (‖ζ.im‖ * ρ) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_mul, norm_mul, norm_halfPhase, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (norm_cgoPlaneWave_le ζ z).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)))
  have hmeas : AEStronglyMeasurable
      (fun z => (((L ^ 3)⁻¹ : ℝ) : ℂ) * cgoPlaneWave ζ z * halfPhase b L z)
      ((volume : Measure R3).restrict (Metric.ball 0 ρ)) :=
    ((continuous_const.mul (continuous_cgoPlaneWave ζ)).measurable.mul
      (measurable_halfPhase b L)).aestronglyMeasurable
  have := hg1.bdd_mul (c := |(L ^ 3)⁻¹| * Real.exp (‖ζ.im‖ * ρ)) hmeas
    ((ae_restrict_iff' measurableSet_ball).mpr (Filter.Eventually.of_forall hb))
  exact this.congr (Filter.Eventually.of_forall fun z => by simp only [faddeevKernelR])


/-- A kernel integrable on `B(0, ρ)`, shifted by `y`, times a test function supported in `B(0, r)`
is integrable when `r + ‖y‖ ≤ ρ`. -/
theorem integrable_kernel_shift_mul {K : R3 → ℂ} {ρ : ℝ} (hK : IntegrableOn K (Metric.ball 0 ρ))
    {ψ : R3 → ℂ} (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ) {r : ℝ}
    (hψs : tsupport ψ ⊆ Metric.ball 0 r) {y : R3} (hy : r + ‖y‖ ≤ ρ) :
    Integrable (fun x => K (x - y) * ψ x) := by
  obtain ⟨M, hM⟩ := hψc.bounded_above_of_compact_support hψcs
  set KB : R3 → ℂ := (Metric.ball (0 : R3) ρ).indicator K
  have hKB : Integrable KB := (integrable_indicator_iff measurableSet_ball).mpr hK
  have h1 : Integrable (fun x => KB (x - y) * ψ x) := by
    refine ((hKB.comp_sub_right y).bdd_mul (c := M) hψc.aestronglyMeasurable
      (Filter.Eventually.of_forall hM)).congr ?_
    exact Filter.Eventually.of_forall fun x => by simp only; ring
  refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  by_cases hx : x ∈ tsupport ψ
  · have hxr := hψs hx
    rw [Metric.mem_ball, dist_zero_right] at hxr
    have : x - y ∈ Metric.ball (0 : R3) ρ := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        _ < r + ‖y‖ := by linarith
        _ ≤ ρ := hy
    simp only [KB, Set.indicator_of_mem this]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

/-- The weighted kernel pairing `y ↦ S(y) ∫ K(x - y) ψ(x) dx` is integrable on `X`. -/
theorem integrableOn_kernel_pairing_mul {K : R3 → ℂ} {ρ : ℝ}
    (hK : IntegrableOn K (Metric.ball 0 ρ)) {X : Set R3} (hX : MeasurableSet X) {R₀ : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R₀) {S : R3 → ℂ} (hS : IntegrableOn S X)
    {ψ : R3 → ℂ} (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ) {r : ℝ}
    (hψs : tsupport ψ ⊆ Metric.ball 0 r) (hρ : r + R₀ ≤ ρ) :
    IntegrableOn (fun y => S y * ∫ x, K (x - y) * ψ x) X := by
  have := (integrable_kernel_prod hK hX hXsub hS hψc hψcs hψs hρ).integral_prod_right
  change Integrable _ ((volume : Measure R3).restrict X)
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  ring

/-- The kernel pairing `y ↦ ∫ K(x - y) ψ(x) dx` is continuous at `0` when `K` is integrable on
`B(0, ρ)` and `ψ` is continuous with support in `B(0, r)`, `r < ρ`. -/
theorem continuousAt_kernel_pairing {K : R3 → ℂ} {ρ : ℝ} (hK : IntegrableOn K (Metric.ball 0 ρ))
    {ψ : R3 → ℂ} (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ) {r : ℝ}
    (hψs : tsupport ψ ⊆ Metric.ball 0 r) (hρ : r < ρ) :
    ContinuousAt (fun y => ∫ x, K (x - y) * ψ x) 0 := by
  obtain ⟨M, hM⟩ := hψc.bounded_above_of_compact_support hψcs
  set KB : R3 → ℂ := (Metric.ball (0 : R3) ρ).indicator K
  have hKB : Integrable KB := (integrable_indicator_iff measurableSet_ball).mpr hK
  have hδ : 0 < ρ - r := sub_pos.mpr hρ
  have hloc : ∀ y ∈ Metric.ball (0 : R3) (ρ - r),
      ∫ x, K (x - y) * ψ x = ∫ z, KB z * ψ (z + y) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hsh := integral_add_right_eq_self (μ := (volume : Measure R3))
      (fun x => K (x - y) * ψ x) y
    simp only [add_sub_cancel_right] at hsh
    rw [← hsh]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    by_cases hz : z + y ∈ tsupport ψ
    · have hzr := hψs hz
      rw [Metric.mem_ball, dist_zero_right] at hzr
      have : z ∈ Metric.ball (0 : R3) ρ := by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖z‖ = ‖(z + y) - y‖ := by rw [add_sub_cancel_right]
          _ ≤ ‖z + y‖ + ‖y‖ := norm_sub_le _ _
          _ < ρ := by linarith
      simp only [KB, Set.indicator_of_mem this]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  have hev : (fun y => ∫ z, KB z * ψ (z + y)) =ᶠ[𝓝 (0 : R3)]
      fun y => ∫ x, K (x - y) * ψ x :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun y hy => (hloc y hy).symm
  refine ContinuousAt.congr ?_ hev
  refine continuousAt_of_dominated (bound := fun z => ‖KB z‖ * M) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun y =>
      hKB.aestronglyMeasurable.mul
        (hψc.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => Filter.Eventually.of_forall fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  · exact hKB.norm.mul_const M
  · exact Filter.Eventually.of_forall fun z =>
      (continuous_const.mul (hψc.comp (continuous_const.add continuous_id))).continuousAt

/-- A function continuous at `0` that vanishes a.e. on `closedBall 0 R₀` (`R₀ > 0`) vanishes
at `0`. -/
theorem eq_zero_of_continuousAt_of_ae {P : R3 → ℂ} (hP : ContinuousAt P 0) {R₀ : ℝ}
    (hR₀ : 0 < R₀)
    (hae : ∀ᵐ y ∂((volume : Measure R3).restrict (Metric.closedBall 0 R₀)), P y = 0) :
    P 0 = 0 := by
  by_contra hne
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hP.eventually_ne hne)
  have hε' : 0 < min ε R₀ := lt_min hε hR₀
  have hsub : Metric.ball (0 : R3) (min ε R₀) ⊆ Metric.closedBall 0 R₀ :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans Metric.ball_subset_closedBall
  have hae' : ∀ᵐ y ∂((volume : Measure R3).restrict (Metric.ball 0 (min ε R₀))), P y = 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub hae
  have hfalse : ∀ᵐ _y ∂((volume : Measure R3).restrict (Metric.ball 0 (min ε R₀))), False := by
    filter_upwards [hae', ae_restrict_mem measurableSet_ball] with y hy hyb
    exact hball y (Metric.ball_subset_ball (min_le_left _ _) hyb) hy
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hfalse
  exact (Metric.measure_ball_pos volume (0 : R3) hε').ne' hfalse


/-- **NB-1: the Novikov kernel is Helmholtz-free near the origin.** For `ζ · ζ = k²`, `k ≠ 0`,
the difference `q = G_ζ - Φ_k` of the periodic Faddeev kernel (on the box of side `L`) and the
outgoing Helmholtz kernel satisfies `(Δ + k²) q = 0` in the sense of distributions on
`B(0, L/2)`: `∫ q (Δφ + k²φ) = 0` for every smooth `φ` supported in `B(0, r)`, `r < L/2`. -/
theorem faddeevKernelR_sub_green_helmholtz_free {k : ℝ} (hk : k ≠ 0)
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) {r : ℝ}
    (hr : 0 ≤ r) (hrL : r < L / 2) {φ : R3 → ℂ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Metric.ball 0 r) :
    ∫ z, (faddeevKernelR h hL z - helmholtzGreen3D k z) * (Δ φ z + (k : ℂ) ^ 2 * φ z) = 0 := by
  have hφ2 := contDiff_two_of_top hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : R3 → ℂ, ψ = fun x => Δ φ x + (k : ℂ) ^ 2 * φ x := ⟨_, rfl⟩
  have hψc : Continuous ψ := by
    rw [hψ]; exact (continuous_laplacian hφ2).add (continuous_const.mul hφ.continuous)
  have hψcs : HasCompactSupport ψ := by
    rw [hψ]
    exact (hasCompactSupport_laplacian hφc).add (hφc.mul_left (f := fun _ => (k : ℂ) ^ 2))
  have hψsub : tsupport ψ ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
    by_contra h'
    apply hx
    simp only [hψ]
    rw [laplacian_eq_zero_of_notMem_tsupport h', image_eq_zero_of_notMem_tsupport h']
    ring
  have hψs : tsupport ψ ⊆ Metric.ball 0 r := hψsub.trans hφs
  have hφb : tsupport φ ⊆ boxSet b L :=
    hφs.trans ((Metric.ball_subset_ball hrL.le).trans (ball_subset_boxSet b L))
  have hψb : tsupport ψ ⊆ boxSet b L := hψsub.trans hφb
  set R₀ : ℝ := (L / 2 - r) / 2 with hR₀
  have hR₀pos : 0 < R₀ := by rw [hR₀]; linarith
  have hRL : 2 * R₀ < L := by rw [hR₀]; linarith
  have hρ : r + R₀ ≤ L / 2 := by rw [hR₀]; linarith
  have hL2 : 0 < L / 2 := by linarith
  set X : Set R3 := Metric.closedBall (0 : R3) R₀ with hXdef
  have hX : MeasurableSet X := Metric.isClosed_closedBall.measurableSet
  have hXsub : X ⊆ Metric.closedBall (0 : R3) R₀ := subset_rfl
  have hXfin : volume X ≠ ⊤ := measure_closedBall_lt_top.ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := isFiniteMeasure_restrict.mpr hXfin
  have hKf := integrableOn_faddeevKernelR_ball h hL (ρ := L / 2) le_rfl
  have hKΦ := integrableOn_helmholtzGreen3D_ball k hL2
  have hKq : IntegrableOn (fun z => faddeevKernelR h hL z - helmholtzGreen3D k z)
      (Metric.ball 0 (L / 2)) := hKf.sub hKΦ
  have hsplit : ∀ y ∈ X, (∫ x, (faddeevKernelR h hL (x - y) - helmholtzGreen3D k (x - y)) * ψ x)
      = (∫ x, faddeevKernelR h hL (x - y) * ψ x) - ∫ x, helmholtzGreen3D k (x - y) * ψ x := by
    intro y hy
    have hy' : r + ‖y‖ ≤ L / 2 := by
      rw [hXdef, Metric.mem_closedBall, dist_zero_right] at hy; linarith
    simp only [sub_mul]
    exact integral_sub (integrable_kernel_shift_mul hKf hψc hψcs hψs hy')
      (integrable_kernel_shift_mul hKΦ hψc hψcs hψs hy')
  have hkey : ∀ s, MeasurableSet s →
      ∫ y in s, (∫ x, (faddeevKernelR h hL (x - y) - helmholtzGreen3D k (x - y)) * ψ x)
        ∂((volume : Measure R3).restrict X) = 0 := by
    intro s hs
    have hF : MemLp (s.indicator fun _ => (1 : ℂ)) 2 ((volume : Measure R3).restrict X) :=
      (memLp_const (1 : ℂ)).indicator hs.nullMeasurableSet
    have hS : IntegrableOn
        (fun y => ((k ^ 2 : ℝ) : ℂ) * (oneX X y * s.indicator (fun _ => (1 : ℂ)) y)) X :=
      ((memLp_eta_mul (oneX X) hF).integrable (by norm_num)).const_mul _
    have hfd := faddeevPot_distributional hX hXsub (oneX X) hζ h hL hRL hF hφ2 hφc hφb
    have hpd := physPot_distributional k hX hR₀pos hXsub (oneX X) hF hφ hφc
    replace hfd : ∫ x, faddeevPot k X (oneX X) ζ b h hL (s.indicator fun _ => (1 : ℂ)) x * ψ x =
        -((k : ℂ) ^ 2) * ∫ y in X, oneX X y * s.indicator (fun _ => (1 : ℂ)) y * φ y := by
      rw [hψ]; exact hfd
    replace hpd : ∫ x, physPot k (oneX X) (s.indicator fun _ => (1 : ℂ)) x * ψ x =
        -((k : ℂ) ^ 2) * ∫ y in X, oneX X y * s.indicator (fun _ => (1 : ℂ)) y * φ y := by
      rw [hψ]; exact hpd
    have hf1 : ∫ x, faddeevPot k X (oneX X) ζ b h hL (s.indicator fun _ => (1 : ℂ)) x * ψ x =
        ∫ y in X, ((k ^ 2 : ℝ) : ℂ) * (oneX X y * s.indicator (fun _ => (1 : ℂ)) y) *
          ∫ x, faddeevKernelR h hL (x - y) * ψ x := by
      refine Eq.trans ?_ (integral_kernel_swap hKf hX hXsub hS hψc hψcs hψs hρ)
      have hk := faddeevPot_ae_eq_kernel k hX hXsub (oneX X) h hL hRL hF
      rw [ae_restrict_iff' (measurableSet_boxSet b L)] at hk
      refine integral_congr_ae ?_
      filter_upwards [hk] with x hx
      by_cases hxb : x ∈ boxSet b L
      · rw [hx hxb]
      · have : x ∉ tsupport ψ := fun h' => hxb (hψb h')
        rw [image_eq_zero_of_notMem_tsupport this, mul_zero, mul_zero]
    have hp1 : ∫ x, physPot k (oneX X) (s.indicator fun _ => (1 : ℂ)) x * ψ x =
        ∫ y in X, ((k ^ 2 : ℝ) : ℂ) * (oneX X y * s.indicator (fun _ => (1 : ℂ)) y) *
          ∫ x, helmholtzGreen3D k (x - y) * ψ x := by
      refine Eq.trans ?_ (integral_kernel_swap hKΦ hX hXsub hS hψc hψcs hψs hρ)
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [physPot]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only
      ring
    have heq := hf1.symm.trans (hfd.trans (hpd.symm.trans hp1))
    have hIf := integrableOn_kernel_pairing_mul hKf hX hXsub hS hψc hψcs hψs hρ
    have hIΦ := integrableOn_kernel_pairing_mul hKΦ hX hXsub hS hψc hψcs hψs hρ
    have h0 : ∫ y in X, ((k ^ 2 : ℝ) : ℂ) * (oneX X y * s.indicator (fun _ => (1 : ℂ)) y) *
        ∫ x, (faddeevKernelR h hL (x - y) - helmholtzGreen3D k (x - y)) * ψ x = 0 := by
      have hc : Set.EqOn
          (fun y => ((k ^ 2 : ℝ) : ℂ) * (oneX X y * s.indicator (fun _ => (1 : ℂ)) y) *
          ∫ x, (faddeevKernelR h hL (x - y) - helmholtzGreen3D k (x - y)) * ψ x)
          (fun y => ((k ^ 2 : ℝ) : ℂ) * (oneX X y * s.indicator (fun _ => (1 : ℂ)) y) *
            (∫ x, faddeevKernelR h hL (x - y) * ψ x) -
            ((k ^ 2 : ℝ) : ℂ) * (oneX X y * s.indicator (fun _ => (1 : ℂ)) y) *
            ∫ x, helmholtzGreen3D k (x - y) * ψ x) X := fun y hy => by
        simp only; rw [hsplit y hy, mul_sub]
      rw [setIntegral_congr_fun hX hc, integral_sub hIf hIΦ, heq, sub_self]
    have hSe : ∀ᵐ y ∂((volume : Measure R3).restrict X),
        ((k ^ 2 : ℝ) : ℂ) * (oneX X y * s.indicator (fun _ => (1 : ℂ)) y) *
          (∫ x, (faddeevKernelR h hL (x - y) - helmholtzGreen3D k (x - y)) * ψ x) =
        ((k ^ 2 : ℝ) : ℂ) * s.indicator
          (fun y => ∫ x, (faddeevKernelR h hL (x - y) - helmholtzGreen3D k (x - y)) * ψ x) y := by
      filter_upwards [oneX_coeFn X] with y hy
      rw [hy]
      by_cases hys : y ∈ s
      · simp [Set.indicator_of_mem hys]
      · simp [Set.indicator_of_notMem hys]
    rw [integral_congr_ae hSe, integral_const_mul, integral_indicator hs] at h0
    have hk2 : ((k ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hk
    exact (mul_eq_zero.mp h0).resolve_left hk2
  have hPint : Integrable
      (fun y => ∫ x, (faddeevKernelR h hL (x - y) - helmholtzGreen3D k (x - y)) * ψ x)
      ((volume : Measure R3).restrict X) :=
    integrableOn_kernel_pairing hKq hX hXsub hXfin hψc hψcs hψs hρ
  have hae := hPint.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs _ => hkey s hs)
  have hcont := continuousAt_kernel_pairing hKq hψc hψcs hψs hrL
  have h00 := eq_zero_of_continuousAt_of_ae hcont hR₀pos hae
  simp only [sub_zero] at h00
  rw [hψ] at h00
  exact h00

end KernelFree2

end MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D
