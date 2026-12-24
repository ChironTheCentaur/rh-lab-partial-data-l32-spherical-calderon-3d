/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
public import Mathlib.Analysis.Complex.Hadamard

/-!
# Quantitative analytic continuation of the far field to complex angles (3D)

`ScatteringAmplitudeToCGO3D` continues the far field `A_∞(ω)`, `ω ∈ S²`, to the entire
complex-angle far field `A_∞^ℂ(z)` (`farFieldComplexExt3D`), proves the Paley–Wiener growth
`‖A_∞^ℂ(z)‖ ≤ C exp(|k| R ‖Im z‖)` and parametrises the complex sphere `{z · z = 1}` by the entire
chart `sphereComplexMap b φ θ`. Its uniqueness statements are qualitative: equal far fields on a
patch give equal continuations. This file makes the continuation **quantitative**: a far field of
size at most `ε` on the real sphere has size at most

  `ε ^ κ * M ^ (1 - κ)`,   `κ = (1 - |Im θ| / τ) * (1 - |Im φ| / τ)`,

at every complex angle pair `(φ, θ)` with `|Im φ|, |Im θ| ≤ τ`, where `M = C exp(3 |k| R e^{2τ})`
bounds the continuation on the bi-strip. This is the first step (R2a) of the far-to-near-field
estimate in the noisy plane-wave stability line: it needs no spherical harmonics.

## Main results

* `norm_le_of_real_line_of_strip`: Hadamard three-lines on the strip `|Im t| ≤ τ` for an entire
  function that is `≤ ε` on `ℝ` and `≤ M` on the strip: `‖f t‖ ≤ ε^(1-|Im t|/τ) M^(|Im t|/τ)`.
* `norm_im_sphereComplexMap_le`: `‖Im Ψ_b(φ, θ)‖ ≤ 3 exp(|Im φ| + |Im θ|)`.
* `norm_le_of_sphere_of_paleyWiener`: the two-angle continuation bound for any `F : ℂ³ → ℂ`
  that is holomorphic in each chart angle, of exponential type and `≤ ε` on the real sphere.
* `norm_farFieldComplexExt3D_sphereComplexMap_le`: the bound for the physical complex-angle far
  field, from `ε`-smallness of `farFieldAmplitude3D` on `S²`.
* `norm_farFieldComplexExt3D_sub_sphereComplexMap_le`: the same for the difference of two far
  fields (the noisy-data form).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D

open MeasureTheory Complex.HadamardThreeLines
open scoped RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D

/-! ### Three lines on a horizontal strip -/

section ThreeLines

private theorem norm_le_of_real_line_of_strip_upper {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ε M τ : ℝ} (hτ : 0 < τ) (hreal : ∀ x : ℝ, ‖f x‖ ≤ ε)
    (hstrip : ∀ t : ℂ, |t.im| ≤ τ → ‖f t‖ ≤ M) {t : ℂ} (h0 : 0 ≤ t.im) (h1 : t.im ≤ τ) :
    ‖f t‖ ≤ ε ^ (1 - t.im / τ) * M ^ (t.im / τ) := by
  have hg : Differentiable ℂ (fun w : ℂ => f (Complex.I * w)) :=
    hf.comp (differentiable_id.const_mul _)
  have hz : (-Complex.I * t) ∈ verticalClosedStrip 0 τ := by
    change (-Complex.I * t).re ∈ Set.Icc 0 τ
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, zero_sub, neg_neg]
    exact ⟨h0, h1⟩
  have key := norm_le_interp_of_mem_verticalClosedStrip' (f := fun w : ℂ => f (Complex.I * w))
    (a := ε) (b := M) hτ hz hg.diffContOnCl ?_ ?_ ?_
  · have hval : Complex.I * (-Complex.I * t) = t := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    have hre : (-Complex.I * t).re = t.im := by
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
        one_mul, zero_sub, neg_neg]
    simp only [hval, hre, sub_zero] at key
    exact key
  · refine ⟨M, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    change w.re ∈ Set.Icc 0 τ at hw
    apply hstrip
    have him : (Complex.I * w).im = w.re := by simp
    rw [him, abs_of_nonneg hw.1]
    exact hw.2
  · intro w hw
    change w.re = 0 at hw
    have hreal_pt : Complex.I * w = ((-w.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hw]
    change ‖f (Complex.I * w)‖ ≤ ε
    rw [hreal_pt]
    exact hreal _
  · intro w hw
    change w.re = τ at hw
    apply hstrip
    have him : (Complex.I * w).im = w.re := by simp
    rw [him, hw, abs_of_pos hτ]

/-- **Three lines on the strip `|Im t| ≤ τ`.** An entire function with `‖f x‖ ≤ ε` on the real
line and `‖f‖ ≤ M` on the closed strip `|Im t| ≤ τ` satisfies
`‖f t‖ ≤ ε ^ (1 - |Im t| / τ) * M ^ (|Im t| / τ)` on that strip. -/
theorem norm_le_of_real_line_of_strip {f : ℂ → ℂ} (hf : Differentiable ℂ f) {ε M τ : ℝ}
    (hτ : 0 < τ) (hreal : ∀ x : ℝ, ‖f x‖ ≤ ε) (hstrip : ∀ t : ℂ, |t.im| ≤ τ → ‖f t‖ ≤ M)
    {t : ℂ} (ht : |t.im| ≤ τ) :
    ‖f t‖ ≤ ε ^ (1 - |t.im| / τ) * M ^ (|t.im| / τ) := by
  rcases le_or_gt 0 t.im with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    exact norm_le_of_real_line_of_strip_upper hf hτ hreal hstrip h0 ht
  · rw [abs_of_neg h0] at ht ⊢
    have hg : Differentiable ℂ (fun w : ℂ => f (-w)) := hf.comp differentiable_neg
    have hreal' : ∀ x : ℝ, ‖f (-(x : ℂ))‖ ≤ ε := fun x => by
      rw [← Complex.ofReal_neg]; exact hreal (-x)
    have hstrip' : ∀ w : ℂ, |w.im| ≤ τ → ‖f (-w)‖ ≤ M := fun w hw =>
      hstrip (-w) (by rw [Complex.neg_im, abs_neg]; exact hw)
    have key := norm_le_of_real_line_of_strip_upper hg hτ hreal' hstrip'
      (t := -t) (by rw [Complex.neg_im]; linarith) (by rw [Complex.neg_im]; exact ht)
    rw [neg_neg, Complex.neg_im] at key
    exact key

end ThreeLines

/-! ### Imaginary part of the complex sphere chart -/

section ChartGrowth

theorem norm_cexp_mul_I_le (w : ℂ) : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
  exact neg_le_abs _

theorem norm_cexp_neg_mul_I_le (w : ℂ) : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
  have h := norm_cexp_mul_I_le (-w)
  rwa [Complex.neg_im, abs_neg] at h

/-- `‖sin w‖ ≤ exp |Im w|`. -/
theorem norm_csin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  rw [Complex.sin]
  rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have h := norm_sub_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))
  have h1 := norm_cexp_neg_mul_I_le w
  have h2 := norm_cexp_mul_I_le w
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- `‖cos w‖ ≤ exp |Im w|`. -/
theorem norm_ccos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos]
  rw [norm_div, Complex.norm_ofNat]
  have h := norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))
  have h1 := norm_cexp_neg_mul_I_le w
  have h2 := norm_cexp_mul_I_le w
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- The imaginary part of the chart point grows at most like `3 exp(|Im φ| + |Im θ|)`. -/
theorem norm_im_sphereComplexMap_le (b : OrthonormalBasis (Fin 3) ℝ R3) (φ θ : ℂ) :
    ‖(sphereComplexMap b φ θ).im‖ ≤ 3 * Real.exp (|φ.im| + |θ.im|) := by
  unfold sphereComplexMap complexVecOfCoords
  dsimp only
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hb : ∀ j : Fin 3, ‖b j‖ = 1 := fun j => b.orthonormal.1 j
  have hterm : ∀ (c : ℂ) (j : Fin 3), ‖c.im • b j‖ ≤ ‖c‖ := fun c j => by
    rw [norm_smul, hb j, mul_one, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm c
  have hE : 0 < Real.exp (|φ.im| + |θ.im|) := Real.exp_pos _
  have hsθ := norm_csin_le_exp_abs_im θ
  have hcθ := norm_ccos_le_exp_abs_im θ
  have hsφ := norm_csin_le_exp_abs_im φ
  have hcφ := norm_ccos_le_exp_abs_im φ
  have hsum : Real.exp |θ.im| * Real.exp |φ.im| = Real.exp (|φ.im| + |θ.im|) := by
    rw [← Real.exp_add, add_comm]
  have hθle : Real.exp |θ.im| ≤ Real.exp (|φ.im| + |θ.im|) :=
    Real.exp_le_exp.mpr (by linarith [abs_nonneg φ.im])
  have hp1 : ‖Complex.sin θ * Complex.cos φ‖ ≤ Real.exp (|φ.im| + |θ.im|) := by
    rw [norm_mul, ← hsum]
    exact mul_le_mul hsθ hcφ (norm_nonneg _) (Real.exp_pos _).le
  have hp3 : ‖Complex.sin θ * Complex.sin φ‖ ≤ Real.exp (|φ.im| + |θ.im|) := by
    rw [norm_mul, ← hsum]
    exact mul_le_mul hsθ hsφ (norm_nonneg _) (Real.exp_pos _).le
  calc ‖(Complex.sin θ * Complex.cos φ).im • b 0 + (Complex.cos θ).im • b 1 +
        (Complex.sin θ * Complex.sin φ).im • b 2‖
      ≤ ‖(Complex.sin θ * Complex.cos φ).im • b 0‖ + ‖(Complex.cos θ).im • b 1‖ +
          ‖(Complex.sin θ * Complex.sin φ).im • b 2‖ := norm_add₃_le
    _ ≤ ‖Complex.sin θ * Complex.cos φ‖ + ‖Complex.cos θ‖ + ‖Complex.sin θ * Complex.sin φ‖ :=
        add_le_add (add_le_add (hterm _ _) (hterm _ _)) (hterm _ _)
    _ ≤ 3 * Real.exp (|φ.im| + |θ.im|) := by linarith

/-- The chart is entire in the polar angle `θ` for each azimuth `φ`. -/
theorem differentiable_sphereCoords_snd (φ : ℂ) (j : Fin 3) :
    Differentiable ℂ (fun θ : ℂ =>
      (![Complex.sin θ * Complex.cos φ, Complex.cos θ, Complex.sin θ * Complex.sin φ] : Fin 3 → ℂ)
        j) := by
  fin_cases j <;> simp

/-- The chart is entire in the azimuth `φ` for each polar angle `θ`. -/
theorem differentiable_sphereCoords_fst (θ : ℂ) (j : Fin 3) :
    Differentiable ℂ (fun φ : ℂ =>
      (![Complex.sin θ * Complex.cos φ, Complex.cos θ, Complex.sin θ * Complex.sin φ] : Fin 3 → ℂ)
        j) := by
  fin_cases j <;> simp

end ChartGrowth

/-! ### Two-angle quantitative continuation -/

section Continuation

/-- **Quantitative continuation from the real sphere to complex angles.** Let `F : ℂ³ → ℂ` be
holomorphic in each angle of the chart `Ψ_b(φ, θ)`, of exponential type
`‖F z‖ ≤ C exp(κ ‖Im z‖)`, and at most `ε` on the real unit sphere. Then on the bi-strip
`|Im φ|, |Im θ| ≤ τ`,
`‖F (Ψ_b(φ, θ))‖ ≤ ε ^ q * (C exp(3 κ e^{2τ})) ^ (1 - q)`,
`q = (1 - |Im θ| / τ) (1 - |Im φ| / τ)`. -/
theorem norm_le_of_sphere_of_paleyWiener (b : OrthonormalBasis (Fin 3) ℝ R3)
    {F : ComplexVec3 → ℂ}
    (hdθ : ∀ φ : ℂ, Differentiable ℂ (fun θ : ℂ => F (sphereComplexMap b φ θ)))
    (hdφ : ∀ θ : ℂ, Differentiable ℂ (fun φ : ℂ => F (sphereComplexMap b φ θ)))
    {C κ ε τ : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hgrowth : ∀ z : ComplexVec3, ‖F z‖ ≤ C * Real.exp (κ * ‖z.im‖))
    (hreal : ∀ ω : R3, ‖ω‖ = 1 → ‖F (realComplexVec3 ω)‖ ≤ ε)
    {φ θ : ℂ} (hφ : |φ.im| ≤ τ) (hθ : |θ.im| ≤ τ) :
    ‖F (sphereComplexMap b φ θ)‖ ≤
      ε ^ ((1 - |θ.im| / τ) * (1 - |φ.im| / τ)) *
        (C * Real.exp (κ * (3 * Real.exp (2 * τ)))) ^
          (1 - (1 - |θ.im| / τ) * (1 - |φ.im| / τ)) := by
  set M := C * Real.exp (κ * (3 * Real.exp (2 * τ))) with hMdef
  have hM0 : 0 ≤ M := mul_nonneg hC (Real.exp_pos _).le
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hreal (b 0) (b.orthonormal.1 0))
  -- the bound `M` on the bi-strip
  have hbound : ∀ φ' θ' : ℂ, |φ'.im| ≤ τ → |θ'.im| ≤ τ →
      ‖F (sphereComplexMap b φ' θ')‖ ≤ M := by
    intro φ' θ' h1 h2
    refine (hgrowth _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
    refine mul_le_mul_of_nonneg_left ((norm_im_sphereComplexMap_le b φ' θ').trans ?_) hκ
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    linarith
  -- real chart points lie on the real unit sphere
  have honsphere : ∀ p x : ℝ, ‖F (sphereComplexMap b (p : ℂ) (x : ℂ))‖ ≤ ε := fun p x => by
    rw [sphereComplexMap_ofReal]
    exact hreal _ (norm_sphereRealPoint b p x)
  -- step 1: real azimuth, complex polar angle
  have hstep1 : ∀ (p : ℝ) (θ' : ℂ), |θ'.im| ≤ τ →
      ‖F (sphereComplexMap b (p : ℂ) θ')‖ ≤ ε ^ (1 - |θ'.im| / τ) * M ^ (|θ'.im| / τ) := by
    intro p θ' hθ'
    refine norm_le_of_real_line_of_strip (f := fun t => F (sphereComplexMap b (p : ℂ) t))
      (hdθ _) hτ (fun x => honsphere p x) (fun t ht => hbound _ _ ?_ ht) hθ'
    simp [hτ.le]
  -- step 2: complex azimuth at fixed complex polar angle
  have hstep2 := norm_le_of_real_line_of_strip (f := fun t => F (sphereComplexMap b t θ))
    (hdφ θ) hτ (fun x => hstep1 x θ hθ) (fun t ht => hbound _ _ ht hθ) hφ
  refine hstep2.trans (le_of_eq ?_)
  -- algebra of exponents
  set a := |θ.im| / τ
  set c := |φ.im| / τ
  have ha0 : 0 ≤ a := div_nonneg (abs_nonneg _) hτ.le
  have ha1 : a ≤ 1 := (div_le_one hτ).mpr hθ
  have hc0 : 0 ≤ c := div_nonneg (abs_nonneg _) hτ.le
  have hc1 : c ≤ 1 := (div_le_one hτ).mpr hφ
  rw [Real.mul_rpow (Real.rpow_nonneg hε0 _) (Real.rpow_nonneg hM0 _), ← Real.rpow_mul hε0,
    ← Real.rpow_mul hM0, mul_assoc, ← Real.rpow_add_of_nonneg hM0
      (mul_nonneg ha0 (by linarith)) hc0]
  congr 2
  ring

end Continuation

/-! ### The physical complex-angle far field -/

section FarField

/-- **Quantitative continuation of the physical far field.** If the far field of `(η, u)` has
modulus at most `ε` at every real direction `ω ∈ S²`, then its complex-angle continuation
satisfies, for `|Im φ|, |Im θ| ≤ τ`, `q = (1 - |Im θ|/τ)(1 - |Im φ|/τ)`:
`‖A_∞^ℂ(Ψ_b(φ, θ))‖ ≤ ε ^ q * (C_PW exp(3 |k| R e^{2τ})) ^ (1 - q)`,
`C_PW = (k²/4π) √(4π R³/3) ‖η‖₂ ‖u‖_∞` (the Paley–Wiener constant). -/
theorem norm_farFieldComplexExt3D_sphereComplexMap_le (k : ℝ) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) (b : OrthonormalBasis (Fin 3) ℝ R3)
    {ε τ : ℝ} (hτ : 0 < τ)
    (hfar : ∀ ω : R3, ‖ω‖ = 1 → ‖farFieldAmplitude3D k η u ω‖ ≤ ε)
    {φ θ : ℂ} (hφ : |φ.im| ≤ τ) (hθ : |θ.im| ≤ τ) :
    ‖farFieldComplexExt3D k η u (sphereComplexMap b φ θ)‖ ≤
      ε ^ ((1 - |θ.im| / τ) * (1 - |φ.im| / τ)) *
        ((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
            ‖(η : L2R 3)‖ * ‖u‖ * Real.exp (|k| * R * (3 * Real.exp (2 * τ)))) ^
          (1 - (1 - |θ.im| / τ) * (1 - |φ.im| / τ)) := by
  have h := norm_le_of_sphere_of_paleyWiener b (F := farFieldComplexExt3D k η u)
    (fun φ' => differentiable_farFieldComplexExt3D_comp k hR hXsub η u b _
      (differentiable_sphereCoords_snd φ'))
    (fun θ' => differentiable_farFieldComplexExt3D_comp k hR hXsub η u b _
      (differentiable_sphereCoords_fst θ'))
    (C := (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖(η : L2R 3)‖ * ‖u‖)
    (κ := |k| * R) (by positivity) (by positivity) hτ
    (fun z => norm_farFieldComplexExt3D_le k hR hXsub η u z)
    (fun ω hω => by rw [farFieldComplexExt3D_real]; exact hfar ω hω) hφ hθ
  exact h

/-- **Noisy form.** If two far fields `(η₁, u₁)` and `(η₂, u₂)` differ by at most `ε` at every
real direction, their complex-angle continuations differ by at most
`ε ^ q * ((C₁ + C₂) exp(3 |k| R e^{2τ})) ^ (1 - q)` on the bi-strip `|Im φ|, |Im θ| ≤ τ`,
`Cⱼ = (k²/4π) √(4π R³/3) ‖ηⱼ‖₂ ‖uⱼ‖_∞`. -/
theorem norm_farFieldComplexExt3D_sub_sphereComplexMap_le (k : ℝ) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) (b : OrthonormalBasis (Fin 3) ℝ R3)
    {ε τ : ℝ} (hτ : 0 < τ)
    (hfar : ∀ ω : R3, ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω‖ ≤ ε)
    {φ θ : ℂ} (hφ : |φ.im| ≤ τ) (hθ : |θ.im| ≤ τ) :
    ‖farFieldComplexExt3D k η₁ u₁ (sphereComplexMap b φ θ) -
        farFieldComplexExt3D k η₂ u₂ (sphereComplexMap b φ θ)‖ ≤
      ε ^ ((1 - |θ.im| / τ) * (1 - |φ.im| / τ)) *
        (((k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
            ‖(η₁ : L2R 3)‖ * ‖u₁‖ +
          (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
            ‖(η₂ : L2R 3)‖ * ‖u₂‖) * Real.exp (|k| * R * (3 * Real.exp (2 * τ)))) ^
          (1 - (1 - |θ.im| / τ) * (1 - |φ.im| / τ)) := by
  set C₁ := (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
    ‖(η₁ : L2R 3)‖ * ‖u₁‖
  set C₂ := (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
    ‖(η₂ : L2R 3)‖ * ‖u₂‖
  have h := norm_le_of_sphere_of_paleyWiener b
    (F := fun z => farFieldComplexExt3D k η₁ u₁ z - farFieldComplexExt3D k η₂ u₂ z)
    (fun φ' => (differentiable_farFieldComplexExt3D_comp k hR hXsub η₁ u₁ b _
      (differentiable_sphereCoords_snd φ')).sub
      (differentiable_farFieldComplexExt3D_comp k hR hXsub η₂ u₂ b _
      (differentiable_sphereCoords_snd φ')))
    (fun θ' => (differentiable_farFieldComplexExt3D_comp k hR hXsub η₁ u₁ b _
      (differentiable_sphereCoords_fst θ')).sub
      (differentiable_farFieldComplexExt3D_comp k hR hXsub η₂ u₂ b _
      (differentiable_sphereCoords_fst θ')))
    (C := C₁ + C₂) (κ := |k| * R) (by positivity) (by positivity) hτ
    (fun z => by
      have h1 := norm_farFieldComplexExt3D_le k hR hXsub η₁ u₁ z
      have h2 := norm_farFieldComplexExt3D_le k hR hXsub η₂ u₂ z
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ C₁ * Real.exp (|k| * R * ‖z.im‖) + C₂ * Real.exp (|k| * R * ‖z.im‖) :=
            add_le_add h1 h2
        _ = (C₁ + C₂) * Real.exp (|k| * R * ‖z.im‖) := by ring)
    (fun ω hω => by
      simp only [farFieldComplexExt3D_real]
      exact hfar ω hω) hφ hθ
  exact h

end FarField

end MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D
