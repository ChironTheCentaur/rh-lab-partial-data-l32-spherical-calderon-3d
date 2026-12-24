/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D
public import MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D
public import MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D

/-!
# Explicit quantitative corner scattering in 2D and 3D (AH21)

Upgrades the qualitative corner non-scattering theorem of `IsakovFlatFaceReflection3D` (AH15)
to explicit closed-form positive lower bounds (no Lambert `W` function):

1. **`QuadrantCornerCGO2D`:**
   - Exact 2D quadrant CGO Laplace integral
     `∫_{quadrant2D} cornerCgoWave2D k τ = 1 / (τ² + k²/2)`, `Ω(τ⁻²)` lower bound,
     `O(τ⁻³)` linear moment and exterior tail bounds, and explicit `‖q₀‖ / (3 τ²)` corner
     integral lower bound at `τ ≥ cornerTau0_2D`.
2. **`TranslatedRotatedCorner3D`:**
   - Translated and orthogonally rotated corner CGO waves
     `shiftedCornerCgoWave x₀ U k τ x = cornerCgoWave k τ (U.symm (x - x₀))`, exact Helmholtz
     invariance `(Δ + k²) w = 0`, and exact `‖q₀‖ / (2 τ³)` lower bound on `x₀ + U(octant3D)`.
3. **`ExplicitCornerTraceLB3D`:**
   - Explicit box-face bounds on `‖cornerCgoWave k τ‖` and `‖dirDeriv e3 j (cornerCgoWave k τ)‖`,
     box-boundary flux upper bound `6 L² (1 + τ + |k|) exp(√3 L τ / 2) B_∂`, and explicit
     positive closed-form lower bound `explicitCornerTraceLB k L δ c₀ L_lip M ≤ B_∂` on the
     boundary `C¹` trace (plus the elementary `y^5 / 120 ≤ exp y` bound avoiding Lambert `W`).
4. **`ExplicitCornerFarFieldLB3D`:**
   - Exact evaluation of `farFieldComplexExt3D` at the complex-sphere angle
     `θ = -π/2 - i arsinh(τ / k)` in the rotated orthonormal frame `cornerBasis3D.map U`,
     combined with `norm_farFieldComplexExt3D_sphereComplexMap_le`
     to yield an explicit closed-form positive lower bound
     `explicitCornerFarFieldLB ≤ sup_{ω ∈ S²} ‖farFieldAmplitude3D k η u ω‖`.
5. **Capstone:** `explicit_corner_scattering_3D_capstone`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D

open MeasureTheory Filter Topology Metric Set Real
open scoped ComplexConjugate ENNReal RealInnerProductSpace Laplacian

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence (L2R SupportedL2)
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
  (ComplexVec3 evalR)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D
open MathlibExt.Analysis.Scattering.CutoffTestIdentity3D (e3 laplacian_eq_sum_fderiv_apply)
open MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D

/-! ## Section 1: 2D quadrant corner CGO Laplace transform and `Ω(τ⁻²)` lower bound -/

section QuadrantCornerCGO2D

/-- 2D Euclidean space `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Open positive quadrant `{x ∈ ℝ² | 0 < x₀ ∧ 0 < x₁}`. -/
def quadrant2D : Set R2 := {x : R2 | ∀ j : Fin 2, 0 < x j}

/-- Open corner square `{x ∈ ℝ² | ∀ j, 0 < x j ∧ x j < δ}`. -/
def cornerSquare2D (δ : ℝ) : Set R2 := {x : R2 | ∀ j : Fin 2, 0 < x j ∧ x j < δ}

theorem measurableSet_quadrant2D : MeasurableSet quadrant2D := by
  have heq : quadrant2D = ⋂ j : Fin 2, {x : R2 | 0 < x j} := by
    ext x; simp [quadrant2D]
  rw [heq]
  exact MeasurableSet.iInter fun j =>
    (isOpen_lt continuous_const (EuclideanSpace.proj j).continuous).measurableSet

theorem measurableSet_cornerSquare2D (δ : ℝ) : MeasurableSet (cornerSquare2D δ) := by
  have heq : cornerSquare2D δ = ⋂ j : Fin 2, {x : R2 | 0 < x j} ∩ {x : R2 | x j < δ} := by
    ext x; simp [cornerSquare2D]
  rw [heq]
  refine MeasurableSet.iInter fun j => ?_
  exact (isOpen_lt continuous_const (EuclideanSpace.proj j).continuous).measurableSet.inter
    (isOpen_lt (EuclideanSpace.proj j).continuous continuous_const).measurableSet

theorem cornerSquare2D_subset_quadrant2D (δ : ℝ) : cornerSquare2D δ ⊆ quadrant2D :=
  fun _ hx j => (hx j).1

/-- Unit direction `(1/√2, 1/√2)` pointing into the positive quadrant. -/
def cornerMu2D : R2 := WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]

/-- Unit direction `(1/√2, -1/√2)` orthogonal to `cornerMu2D`. -/
def cornerNu2D : R2 := WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]

/-- 2D corner CGO plane wave `exp(i √(τ² + k²) (ν·x) - τ (μ·x))`. -/
def cornerCgoWave2D (k τ : ℝ) (x : R2) : ℂ :=
  Complex.exp (Complex.I *
    (((Real.sqrt (τ ^ 2 + k ^ 2) * ⟪cornerNu2D, x⟫ : ℝ) : ℂ) +
      Complex.I * ((τ * ⟪cornerMu2D, x⟫ : ℝ) : ℂ)))

theorem continuous_cornerCgoWave2D (k τ : ℝ) : Continuous (cornerCgoWave2D k τ) := by
  unfold cornerCgoWave2D
  refine Complex.continuous_exp.comp (continuous_const.mul ?_)
  have h1 : Continuous (fun x : R2 => ((Real.sqrt (τ ^ 2 + k ^ 2) * ⟪cornerNu2D, x⟫ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.inner continuous_id))
  have h2 : Continuous (fun x : R2 => ((τ * ⟪cornerMu2D, x⟫ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.inner continuous_id))
  exact h1.add (continuous_const.mul h2)

theorem cornerCgoWave2D_eq_prod (k τ : ℝ) (x : R2) :
    cornerCgoWave2D k τ x =
      ∏ j : Fin 2, Complex.exp
        ((![-(τ / Real.sqrt 2 : ℂ) + Complex.I * (Real.sqrt (τ ^ 2 + k ^ 2) / Real.sqrt 2 : ℂ),
            -(τ / Real.sqrt 2 : ℂ) - Complex.I * (Real.sqrt (τ ^ 2 + k ^ 2) / Real.sqrt 2 : ℂ)] j)
          * (x j : ℂ)) := by
  unfold cornerCgoWave2D
  rw [Fin.prod_univ_two, ← Complex.exp_add]
  congr 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    EuclideanSpace.inner_eq_star_dotProduct]
  change Complex.I *
      (((Real.sqrt (τ ^ 2 + k ^ 2) * ∑ i : Fin 2, x i * cornerNu2D i : ℝ) : ℂ) +
        Complex.I * ((τ * ∑ i : Fin 2, x i * cornerMu2D i : ℝ) : ℂ)) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [cornerMu2D, cornerNu2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem norm_cornerCgoWave2D (k τ : ℝ) (x : R2) :
    ‖cornerCgoWave2D k τ x‖ = Real.exp (-(τ / Real.sqrt 2) * (x 0 + x 1)) := by
  unfold cornerCgoWave2D
  rw [Complex.norm_exp]
  congr 1
  have hre : (Complex.I * (((Real.sqrt (τ ^ 2 + k ^ 2) * ⟪cornerNu2D, x⟫ : ℝ) : ℂ) +
      Complex.I * ((τ * ⟪cornerMu2D, x⟫ : ℝ) : ℂ))).re = -(τ * ⟪cornerMu2D, x⟫) := by
    simp [mul_add, mul_left_comm Complex.I]
  rw [hre, EuclideanSpace.inner_eq_star_dotProduct]
  change -(τ * ∑ i : Fin 2, x i * cornerMu2D i) = _
  rw [Fin.sum_univ_two]
  simp only [cornerMu2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private def posQuadPi : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 => Ioi (0 : ℝ)

private theorem preimage_toLp_quadrant2D :
    (WithLp.toLp 2 : (Fin 2 → ℝ) → R2) ⁻¹' quadrant2D = posQuadPi := by
  ext c; simp [quadrant2D, posQuadPi]

private theorem restrict_posQuadPi_eq_pi :
    (volume : Measure (Fin 2 → ℝ)).restrict posQuadPi =
      Measure.pi fun _ : Fin 2 => (volume : Measure ℝ).restrict (Ioi 0) :=
  Measure.restrict_pi_pi (μ := fun _ : Fin 2 => (volume : Measure ℝ)) (fun _ => Ioi 0)

theorem integral_quadrant2D_prod (f : Fin 2 → ℝ → ℂ) :
    ∫ x in quadrant2D, ∏ j : Fin 2, f j (x j) = ∏ j : Fin 2, ∫ t : ℝ in Ioi 0, f j t := by
  have hmp := (PiLp.volume_preserving_toLp (Fin 2)).restrict_preimage measurableSet_quadrant2D
  rw [preimage_toLp_quadrant2D] at hmp
  let e := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have hmp' : MeasurePreserving e
      ((volume : Measure (Fin 2 → ℝ)).restrict posQuadPi) (volume.restrict quadrant2D) := hmp
  have h1 := (hmp'.integral_comp' (fun x : R2 => ∏ j : Fin 2, f j (x j))).symm
  rw [h1, restrict_posQuadPi_eq_pi]
  exact integral_fintype_prod_eq_prod f

theorem integral_quadrant2D_prod_real (f : Fin 2 → ℝ → ℝ) :
    ∫ x in quadrant2D, ∏ j : Fin 2, f j (x j) = ∏ j : Fin 2, ∫ t : ℝ in Ioi 0, f j t := by
  have hmp := (PiLp.volume_preserving_toLp (Fin 2)).restrict_preimage measurableSet_quadrant2D
  rw [preimage_toLp_quadrant2D] at hmp
  let e := MeasurableEquiv.toLp 2 (Fin 2 → ℝ)
  have hmp' : MeasurePreserving e
      ((volume : Measure (Fin 2 → ℝ)).restrict posQuadPi) (volume.restrict quadrant2D) := hmp
  have h1 := (hmp'.integral_comp' (fun x : R2 => ∏ j : Fin 2, f j (x j))).symm
  rw [h1, restrict_posQuadPi_eq_pi]
  exact integral_fintype_prod_eq_prod f

private theorem integrableOn_quadrant2D_prod_real {f : Fin 2 → ℝ → ℝ}
    (hf : ∀ j : Fin 2, IntegrableOn (f j) (Ioi 0) volume) :
    IntegrableOn (fun x : R2 => ∏ j : Fin 2, f j (x j)) quadrant2D volume := by
  have hmp := (PiLp.volume_preserving_toLp (Fin 2)).restrict_preimage measurableSet_quadrant2D
  rw [preimage_toLp_quadrant2D] at hmp
  refine (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding).mp ?_
  change Integrable (fun c : Fin 2 → ℝ => ∏ j : Fin 2, f j (c j))
    ((volume : Measure (Fin 2 → ℝ)).restrict posQuadPi)
  rw [restrict_posQuadPi_eq_pi]
  exact Integrable.fintype_prod hf

private theorem integrableOn_quadrant2D_norm_cornerCgoWave2D (k : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun x : R2 => ‖cornerCgoWave2D k τ x‖) quadrant2D volume := by
  obtain ⟨β, hβdef⟩ : ∃ x : ℝ, x = τ / Real.sqrt 2 := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; positivity
  have hfun : (fun x : R2 => ‖cornerCgoWave2D k τ x‖) =
      fun x : R2 => ∏ j : Fin 2, Real.exp (-β * x j) := by
    ext x
    rw [norm_cornerCgoWave2D, Fin.prod_univ_two, ← Real.exp_add, hβdef]
    congr 1; ring
  rw [hfun]
  exact integrableOn_quadrant2D_prod_real fun _ => integrableOn_exp_mul_Ioi (by linarith) 0

private theorem integrableOn_quadrant2D_cornerCgoWave2D (k : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (cornerCgoWave2D k τ) quadrant2D volume :=
  (integrable_norm_iff (continuous_cornerCgoWave2D k τ).aestronglyMeasurable).mp
    (integrableOn_quadrant2D_norm_cornerCgoWave2D k hτ)

/-- **Exact 2D quadrant CGO Laplace integral:**
`∫_{quadrant2D} cornerCgoWave2D k τ x dx = 1 / (τ² + k²/2)` for every `τ > 0`. -/
theorem integral_quadrant2D_cornerCgoWave2D (k : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ x in quadrant2D, cornerCgoWave2D k τ x = ((1 / (τ ^ 2 + k ^ 2 / 2) : ℝ) : ℂ) := by
  obtain ⟨β, hβdef⟩ : ∃ x : ℝ, x = τ / Real.sqrt 2 := ⟨_, rfl⟩
  obtain ⟨α, hαdef⟩ : ∃ x : ℝ, x = Real.sqrt (τ ^ 2 + k ^ 2) / Real.sqrt 2 := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; positivity
  let a : Fin 2 → ℂ := ![-(β : ℂ) + Complex.I * (α : ℂ), -(β : ℂ) - Complex.I * (α : ℂ)]
  have hint_eq : ∫ x in quadrant2D, cornerCgoWave2D k τ x =
      ∫ x in quadrant2D, ∏ j : Fin 2, Complex.exp (a j * (x j : ℂ)) :=
    setIntegral_congr_fun measurableSet_quadrant2D fun x _ => by
      rw [cornerCgoWave2D_eq_prod k τ x]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 2
      fin_cases j <;> simp [a, hβdef, hαdef]
  rw [hint_eq, integral_quadrant2D_prod (fun j t => Complex.exp (a j * (t : ℂ))),
    Fin.prod_univ_two]
  have h0 : ∫ t : ℝ in Ioi 0, Complex.exp (a 0 * (t : ℂ)) =
      1 / ((β : ℂ) - Complex.I * (α : ℂ)) := by
    have := integral_Ioi_cexp_neg_mul (a := (β : ℂ) - Complex.I * (α : ℂ)) (by simpa using hβ)
    simpa [a, sub_eq_add_neg, neg_add, neg_mul, add_comm] using this
  have h1 : ∫ t : ℝ in Ioi 0, Complex.exp (a 1 * (t : ℂ)) =
      1 / ((β : ℂ) + Complex.I * (α : ℂ)) := by
    have := integral_Ioi_cexp_neg_mul (a := (β : ℂ) + Complex.I * (α : ℂ)) (by simpa using hβ)
    simpa [a, sub_eq_add_neg, neg_add, neg_mul, add_comm] using this
  rw [h0, h1]
  have hβsq : β ^ 2 = τ ^ 2 / 2 := by
    rw [hβdef, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hαsq : α ^ 2 = (τ ^ 2 + k ^ 2) / 2 := by
    rw [hαdef, div_pow, Real.sq_sqrt (by positivity : 0 ≤ τ ^ 2 + k ^ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum : β ^ 2 + α ^ 2 = τ ^ 2 + k ^ 2 / 2 := by rw [hβsq, hαsq]; ring
  have hden0 : ((β : ℂ) - Complex.I * (α : ℂ)) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hden1 : ((β : ℂ) + Complex.I * (α : ℂ)) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hprod : ((β : ℂ) - Complex.I * (α : ℂ)) * ((β : ℂ) + Complex.I * (α : ℂ)) =
      ((τ ^ 2 + k ^ 2 / 2 : ℝ) : ℂ) := by
    rw [← hsum]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  rw [one_div_mul_one_div, hprod]; push_cast; rfl

/-- Lower bound `2 / (3 τ²) ≤ ‖∫_{quadrant2D} cornerCgoWave2D k τ‖` for `|k| ≤ τ`, `τ > 0`. -/
theorem norm_integral_quadrant2D_cornerCgoWave2D_ge {k τ : ℝ} (hτ : 0 < τ) (hkτ : |k| ≤ τ) :
    2 / (3 * τ ^ 2) ≤ ‖∫ x in quadrant2D, cornerCgoWave2D k τ x‖ := by
  rw [integral_quadrant2D_cornerCgoWave2D k hτ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hksq : k ^ 2 ≤ τ ^ 2 := by have h := abs_le.mp hkτ; nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private theorem integrableOn_quadrant2D_norm_linear_cornerCgoWave2D (k : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun x : R2 => ‖x‖ * ‖cornerCgoWave2D k τ x‖) quadrant2D volume := by
  obtain ⟨β, hβdef⟩ : ∃ x : ℝ, x = τ / Real.sqrt 2 := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; positivity
  let ffac : Fin 2 → Fin 2 → ℝ → ℝ := fun i j t =>
    if j = i then t * Real.exp (-β * t) else Real.exp (-β * t)
  let term : Fin 2 → R2 → ℝ := fun i x => ∏ j : Fin 2, ffac i j (x j)
  have hterm_eq : ∀ (i : Fin 2) (x : R2), term i x = x i * ‖cornerCgoWave2D k τ x‖ := by
    intro i x; rw [norm_cornerCgoWave2D]
    fin_cases i <;>
      simp only [term, ffac, Fin.prod_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        one_ne_zero, zero_ne_one, ↓reduceIte]
    · calc x 0 * Real.exp (-β * x 0) * Real.exp (-β * x 1)
          = x 0 * (Real.exp (-β * x 0) * Real.exp (-β * x 1)) := by ring
        _ = x 0 * Real.exp (-(τ / Real.sqrt 2) * (x 0 + x 1)) := by
            rw [← Real.exp_add, hβdef]; congr 2; ring
    · calc Real.exp (-β * x 0) * (x 1 * Real.exp (-β * x 1))
          = x 1 * (Real.exp (-β * x 0) * Real.exp (-β * x 1)) := by ring
        _ = x 1 * Real.exp (-(τ / Real.sqrt 2) * (x 0 + x 1)) := by
            rw [← Real.exp_add, hβdef]; congr 2; ring
  have hterm_int : ∀ i : Fin 2, IntegrableOn (term i) quadrant2D volume := fun i =>
    integrableOn_quadrant2D_prod_real (f := ffac i) fun j => by
      dsimp only [ffac]; split_ifs
      · exact integrableOn_Ioi_mul_exp_neg_mul hβ
      · exact integrableOn_exp_mul_Ioi (by linarith) 0
  have hsum_int : IntegrableOn (fun x : R2 => ∑ i : Fin 2, term i x) quadrant2D volume :=
    integrable_finsetSum _ fun i _ => hterm_int i
  refine hsum_int.mono'
    (continuous_norm.mul (continuous_cornerCgoWave2D k τ).norm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_quadrant2D] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg _))]
  have hnorm_le : ‖x‖ ≤ x 0 + x 1 := by
    have h0 : 0 ≤ x 0 := (hx 0).le
    have h1 : 0 ≤ x 1 := (hx 1).le
    have hsq : ‖x‖ ^ 2 ≤ (x 0 + x 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; nlinarith
    nlinarith [norm_nonneg x]
  rw [Fin.sum_univ_two, hterm_eq 0 x, hterm_eq 1 x]
  nlinarith [norm_nonneg (cornerCgoWave2D k τ x)]

/-- Linear-moment bound `∫_{quadrant2D} ‖x‖ · ‖cornerCgoWave2D k τ x‖ ≤ 6 / τ³`. -/
theorem integral_quadrant2D_norm_linear_cornerCgoWave2D (k : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ x in quadrant2D, ‖x‖ * ‖cornerCgoWave2D k τ x‖ ≤ 6 / τ ^ 3 := by
  obtain ⟨β, hβdef⟩ : ∃ x : ℝ, x = τ / Real.sqrt 2 := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; positivity
  let ffac : Fin 2 → Fin 2 → ℝ → ℝ := fun i j t =>
    if j = i then t * Real.exp (-β * t) else Real.exp (-β * t)
  let term : Fin 2 → R2 → ℝ := fun i x => ∏ j : Fin 2, ffac i j (x j)
  have hterm_eq : ∀ (i : Fin 2) (x : R2), term i x = x i * ‖cornerCgoWave2D k τ x‖ := by
    intro i x; rw [norm_cornerCgoWave2D]
    fin_cases i <;>
      simp only [term, ffac, Fin.prod_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        one_ne_zero, zero_ne_one, ↓reduceIte]
    · calc x 0 * Real.exp (-β * x 0) * Real.exp (-β * x 1)
          = x 0 * (Real.exp (-β * x 0) * Real.exp (-β * x 1)) := by ring
        _ = x 0 * Real.exp (-(τ / Real.sqrt 2) * (x 0 + x 1)) := by
            rw [← Real.exp_add, hβdef]; congr 2; ring
    · calc Real.exp (-β * x 0) * (x 1 * Real.exp (-β * x 1))
          = x 1 * (Real.exp (-β * x 0) * Real.exp (-β * x 1)) := by ring
        _ = x 1 * Real.exp (-(τ / Real.sqrt 2) * (x 0 + x 1)) := by
            rw [← Real.exp_add, hβdef]; congr 2; ring
  have hterm_int : ∀ i : Fin 2, IntegrableOn (term i) quadrant2D volume := fun i =>
    integrableOn_quadrant2D_prod_real (f := ffac i) fun j => by
      dsimp only [ffac]; split_ifs
      · exact integrableOn_Ioi_mul_exp_neg_mul hβ
      · exact integrableOn_exp_mul_Ioi (by linarith) 0
  have hsum_int : IntegrableOn (fun x : R2 => ∑ i : Fin 2, term i x) quadrant2D volume :=
    integrable_finsetSum _ fun i _ => hterm_int i
  have hle : ∀ x ∈ quadrant2D, ‖x‖ * ‖cornerCgoWave2D k τ x‖ ≤ ∑ i : Fin 2, term i x := by
    intro x hx
    have h0 : 0 ≤ x 0 := (hx 0).le
    have h1 : 0 ≤ x 1 := (hx 1).le
    have hnorm_le : ‖x‖ ≤ x 0 + x 1 := by
      have hsq : ‖x‖ ^ 2 ≤ (x 0 + x 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith
      nlinarith [norm_nonneg x]
    rw [Fin.sum_univ_two, hterm_eq 0 x, hterm_eq 1 x]
    nlinarith [norm_nonneg (cornerCgoWave2D k τ x)]
  have hterm_val : ∀ i : Fin 2, ∫ x in quadrant2D, term i x = 1 / β ^ 3 := fun i => by
    dsimp only [term]; rw [integral_quadrant2D_prod_real]
    fin_cases i <;>
      simp only [ffac, Fin.prod_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        one_ne_zero, zero_ne_one, ↓reduceIte,
        integral_Ioi_mul_exp_neg_mul hβ, integral_Ioi_exp_neg_mul hβ] <;>
      field_simp [hβ.ne']
  have h4s2 : 4 * Real.sqrt 2 ≤ 6 := by
    have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hs2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc ∫ x in quadrant2D, ‖x‖ * ‖cornerCgoWave2D k τ x‖
      ≤ ∫ x in quadrant2D, ∑ i : Fin 2, term i x :=
        setIntegral_mono_on (integrableOn_quadrant2D_norm_linear_cornerCgoWave2D k hτ)
          hsum_int measurableSet_quadrant2D hle
    _ = ∑ i : Fin 2, ∫ x in quadrant2D, term i x := integral_finsetSum _ fun i _ => hterm_int i
    _ = 2 / β ^ 3 := by simp_rw [hterm_val, Fin.sum_univ_two]; ring
    _ = 4 * Real.sqrt 2 / τ ^ 3 := by
        rw [hβdef, div_pow, hs2]; field_simp [hτ.ne']; ring
    _ ≤ 6 / τ ^ 3 := div_le_div_of_nonneg_right h4s2 (by positivity)

/-- Exterior corner-square tail bound `∫_{quadrant2D \ cornerSquare2D δ} ‖w‖ ≤ 6 / (δ τ³)`. -/
theorem integral_quadrant2D_diff_cornerSquare2D_norm_le (k : ℝ) {τ δ : ℝ}
    (hτ : 0 < τ) (hδ : 0 < δ) :
    ∫ x in quadrant2D \ cornerSquare2D δ, ‖cornerCgoWave2D k τ x‖ ≤ 6 / (δ * τ ^ 3) := by
  have hmeas_diff : MeasurableSet (quadrant2D \ cornerSquare2D δ) :=
    measurableSet_quadrant2D.diff (measurableSet_cornerSquare2D δ)
  have hsub : quadrant2D \ cornerSquare2D δ ⊆ quadrant2D := Set.sdiff_subset
  have hlin_int : IntegrableOn (fun x : R2 => (1 / δ) * (‖x‖ * ‖cornerCgoWave2D k τ x‖))
      (quadrant2D \ cornerSquare2D δ) volume :=
    ((integrableOn_quadrant2D_norm_linear_cornerCgoWave2D k hτ).mono_set hsub).const_mul (1 / δ)
  have hw_int := (integrableOn_quadrant2D_norm_cornerCgoWave2D k hτ).mono_set hsub
  have hpt : ∀ x ∈ quadrant2D \ cornerSquare2D δ,
      ‖cornerCgoWave2D k τ x‖ ≤ (1 / δ) * (‖x‖ * ‖cornerCgoWave2D k τ x‖) := by
    intro x hx
    have hnot : ¬ ∀ j : Fin 2, 0 < x j ∧ x j < δ := hx.2
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    have hxj : δ ≤ x j := hj (hx.1 j)
    have hnorm : δ ≤ ‖x‖ :=
      calc δ ≤ x j := hxj
        _ ≤ |x j| := le_abs_self _
        _ = ‖x j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ := PiLp.norm_apply_le x j
    have h1 : 1 ≤ (1 / δ) * ‖x‖ := by rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
    nlinarith [norm_nonneg (cornerCgoWave2D k τ x)]
  calc ∫ x in quadrant2D \ cornerSquare2D δ, ‖cornerCgoWave2D k τ x‖
      ≤ ∫ x in quadrant2D \ cornerSquare2D δ, (1 / δ) * (‖x‖ * ‖cornerCgoWave2D k τ x‖) :=
        setIntegral_mono_on hw_int hlin_int hmeas_diff hpt
    _ = (1 / δ) * ∫ x in quadrant2D \ cornerSquare2D δ, ‖x‖ * ‖cornerCgoWave2D k τ x‖ :=
        integral_const_mul _ _
    _ ≤ (1 / δ) * ∫ x in quadrant2D, ‖x‖ * ‖cornerCgoWave2D k τ x‖ :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_set (integrableOn_quadrant2D_norm_linear_cornerCgoWave2D k hτ)
            (ae_of_all _ fun x => mul_nonneg (norm_nonneg x) (norm_nonneg _))
            (Eventually.of_forall hsub)) (by positivity)
    _ ≤ (1 / δ) * (6 / τ ^ 3) :=
        mul_le_mul_of_nonneg_left (integral_quadrant2D_norm_linear_cornerCgoWave2D k hτ)
          (by positivity)
    _ = 6 / (δ * τ ^ 3) := by ring

/-- Explicit 2D CGO frequency threshold ensuring corner dominance over Lipschitz and tail errors. -/
def cornerTau0_2D (k δ c₀ L_lip M : ℝ) : ℝ :=
  max (max |k| 1) (18 * (L_lip + (M + c₀) / δ) / c₀)

theorem cornerTau0_2D_ge_one (k δ c₀ L_lip M : ℝ) : 1 ≤ cornerTau0_2D k δ c₀ L_lip M :=
  le_trans (le_max_right |k| 1) (le_max_left _ _)

/-- **Quantitative 2D corner CGO integral lower bound:**
`‖q₀‖ / (3 τ²) ≤ ‖∫_{quadrant2D} f · cornerCgoWave2D k τ‖` for all `τ ≥ cornerTau0_2D`. -/
theorem norm_integral_corner_cgo_lower_bound_2D {k δ c₀ L_lip M τ : ℝ} {q₀ : ℂ} {f : R2 → ℂ}
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖) (hL : 0 ≤ L_lip) (hM : 0 ≤ M)
    (hmeas : AEStronglyMeasurable f volume)
    (hlip : ∀ x ∈ cornerSquare2D δ, ‖f x - q₀‖ ≤ L_lip * ‖x‖)
    (hbdd : ∀ x ∈ quadrant2D, ‖f x‖ ≤ M)
    (hτ : cornerTau0_2D k δ c₀ L_lip M ≤ τ) :
    ‖q₀‖ / (3 * τ ^ 2) ≤ ‖∫ x in quadrant2D, f x * cornerCgoWave2D k τ x‖ := by
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by norm_num) (le_trans (cornerTau0_2D_ge_one ..) hτ)
  have hkτ : |k| ≤ τ := le_trans (le_trans (le_max_left |k| 1) (le_max_left _ _)) hτ
  have hτ_dom : 18 * (L_lip + (M + c₀) / δ) / c₀ ≤ τ := le_trans (le_max_right _ _) hτ
  set w := cornerCgoWave2D k τ
  have hw_int := integrableOn_quadrant2D_cornerCgoWave2D k hτ_pos
  have hnw_int := integrableOn_quadrant2D_norm_cornerCgoWave2D k hτ_pos
  have hq0w_int := hw_int.const_mul q₀
  have hfw_int : IntegrableOn (fun x => f x * w x) quadrant2D volume := by
    refine (hnw_int.const_mul M).mono'
      (hmeas.restrict.mul (continuous_cornerCgoWave2D k τ).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_quadrant2D] with x hx
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbdd x hx) (norm_nonneg _)
  have hdiff_int : IntegrableOn (fun x => (f x - q₀) * w x) quadrant2D volume := by
    have : (fun x => (f x - q₀) * w x) = fun x => f x * w x - q₀ * w x := by ext x; ring
    rw [this]; exact hfw_int.sub hq0w_int
  have hsplit : ∫ x in quadrant2D, f x * w x =
      (q₀ * ∫ x in quadrant2D, w x) + ∫ x in quadrant2D, (f x - q₀) * w x := by
    calc ∫ x in quadrant2D, f x * w x
        = ∫ x in quadrant2D, (q₀ * w x + (f x - q₀) * w x) :=
          setIntegral_congr_fun measurableSet_quadrant2D fun x _ => by ring
      _ = (∫ x in quadrant2D, q₀ * w x) + ∫ x in quadrant2D, (f x - q₀) * w x :=
          integral_add hq0w_int hdiff_int
      _ = (q₀ * ∫ x in quadrant2D, w x) + ∫ x in quadrant2D, (f x - q₀) * w x := by
          rw [integral_const_mul]
  have herr_split : ∫ x in quadrant2D, ‖(f x - q₀) * w x‖ =
      (∫ x in cornerSquare2D δ, ‖(f x - q₀) * w x‖) +
        ∫ x in quadrant2D \ cornerSquare2D δ, ‖(f x - q₀) * w x‖ := by
    have hdiff_norm : IntegrableOn (fun x => ‖(f x - q₀) * w x‖) quadrant2D volume :=
      hdiff_int.norm
    have hu := setIntegral_union (μ := volume) (f := fun x => ‖(f x - q₀) * w x‖)
      disjoint_sdiff_self_right (measurableSet_quadrant2D.diff (measurableSet_cornerSquare2D δ))
      (hdiff_norm.mono_set (cornerSquare2D_subset_quadrant2D δ))
      (hdiff_norm.mono_set Set.sdiff_subset)
    rwa [Set.union_sdiff_cancel (cornerSquare2D_subset_quadrant2D δ)] at hu
  have hdiff_norm : IntegrableOn (fun x => ‖(f x - q₀) * w x‖) quadrant2D volume :=
    hdiff_int.norm
  have hlin_int := integrableOn_quadrant2D_norm_linear_cornerCgoWave2D k hτ_pos
  have hcube_err : ∫ x in cornerSquare2D δ, ‖(f x - q₀) * w x‖ ≤ 6 * L_lip / τ ^ 3 :=
    calc ∫ x in cornerSquare2D δ, ‖(f x - q₀) * w x‖
        ≤ ∫ x in cornerSquare2D δ, L_lip * (‖x‖ * ‖w x‖) := by
          refine setIntegral_mono_on (hdiff_norm.mono_set (cornerSquare2D_subset_quadrant2D δ))
            ((hlin_int.mono_set (cornerSquare2D_subset_quadrant2D δ)).const_mul L_lip)
            (measurableSet_cornerSquare2D δ) fun x hx => ?_
          rw [norm_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hlip x hx) (norm_nonneg _)
      _ = L_lip * ∫ x in cornerSquare2D δ, ‖x‖ * ‖w x‖ := integral_const_mul _ _
      _ ≤ L_lip * ∫ x in quadrant2D, ‖x‖ * ‖w x‖ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hlin_int
              (ae_of_all _ fun x => mul_nonneg (norm_nonneg x) (norm_nonneg _))
              (Eventually.of_forall (cornerSquare2D_subset_quadrant2D δ))) hL
      _ ≤ L_lip * (6 / τ ^ 3) :=
          mul_le_mul_of_nonneg_left (integral_quadrant2D_norm_linear_cornerCgoWave2D k hτ_pos) hL
      _ = 6 * L_lip / τ ^ 3 := by ring
  have htail_err :
      ∫ x in quadrant2D \ cornerSquare2D δ, ‖(f x - q₀) * w x‖ ≤ 6 * (M + ‖q₀‖) / (δ * τ ^ 3) :=
    calc ∫ x in quadrant2D \ cornerSquare2D δ, ‖(f x - q₀) * w x‖
        ≤ ∫ x in quadrant2D \ cornerSquare2D δ, (M + ‖q₀‖) * ‖w x‖ := by
          refine setIntegral_mono_on (hdiff_norm.mono_set Set.sdiff_subset)
            ((hnw_int.mono_set Set.sdiff_subset).const_mul (M + ‖q₀‖))
            (measurableSet_quadrant2D.diff (measurableSet_cornerSquare2D δ)) fun x hx => ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          linarith [norm_sub_le (f x) q₀, hbdd x hx.1]
      _ = (M + ‖q₀‖) * ∫ x in quadrant2D \ cornerSquare2D δ, ‖w x‖ := integral_const_mul _ _
      _ ≤ (M + ‖q₀‖) * (6 / (δ * τ ^ 3)) :=
          mul_le_mul_of_nonneg_left
            (integral_quadrant2D_diff_cornerSquare2D_norm_le k hτ_pos hδ) (by positivity)
      _ = 6 * (M + ‖q₀‖) / (δ * τ ^ 3) := by ring
  have hq_pos : 0 < ‖q₀‖ := lt_of_lt_of_le hc₀ hq₀
  have hratio : (L_lip + (M + ‖q₀‖) / δ) / ‖q₀‖ ≤ (L_lip + (M + c₀) / δ) / c₀ := by
    rw [div_le_div_iff₀ hq_pos hc₀]
    have h1 : L_lip * c₀ ≤ L_lip * ‖q₀‖ := mul_le_mul_of_nonneg_left hq₀ hL
    have h2 : M / δ * c₀ ≤ M / δ * ‖q₀‖ := mul_le_mul_of_nonneg_left hq₀ (by positivity)
    have h3 : (M + ‖q₀‖) / δ * c₀ = M / δ * c₀ + c₀ * ‖q₀‖ / δ := by ring
    have h4 : (M + c₀) / δ * ‖q₀‖ = M / δ * ‖q₀‖ + c₀ * ‖q₀‖ / δ := by ring
    linarith
  have herr_le : ‖∫ x in quadrant2D, (f x - q₀) * w x‖ ≤ ‖q₀‖ / (3 * τ ^ 2) := by
    have h1 := norm_integral_le_integral_norm (fun x => (f x - q₀) * w x)
      (μ := volume.restrict quadrant2D)
    have hdom' : 18 * (L_lip + (M + ‖q₀‖) / δ) ≤ τ * ‖q₀‖ :=
      (div_le_iff₀ hq_pos).mp <|
        calc 18 * (L_lip + (M + ‖q₀‖) / δ) / ‖q₀‖
            = 18 * ((L_lip + (M + ‖q₀‖) / δ) / ‖q₀‖) := by ring
          _ ≤ 18 * ((L_lip + (M + c₀) / δ) / c₀) := mul_le_mul_of_nonneg_left hratio (by norm_num)
          _ = 18 * (L_lip + (M + c₀) / δ) / c₀ := by ring
          _ ≤ τ := hτ_dom
    have h2 : 6 * (L_lip + (M + ‖q₀‖) / δ) / τ ^ 3 ≤ ‖q₀‖ / (3 * τ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hτ_pos 2]
    calc ‖∫ x in quadrant2D, (f x - q₀) * w x‖
        ≤ 6 * L_lip / τ ^ 3 + 6 * (M + ‖q₀‖) / (δ * τ ^ 3) := by
          linarith [h1, herr_split, hcube_err, htail_err]
      _ = 6 * (L_lip + (M + ‖q₀‖) / δ) / τ ^ 3 := by field_simp [hδ.ne', hτ_pos.ne']
      _ ≤ ‖q₀‖ / (3 * τ ^ 2) := h2
  have hmain_ge : 2 * ‖q₀‖ / (3 * τ ^ 2) ≤ ‖q₀ * ∫ x in quadrant2D, w x‖ := by
    rw [norm_mul]
    calc 2 * ‖q₀‖ / (3 * τ ^ 2) = ‖q₀‖ * (2 / (3 * τ ^ 2)) := by ring
      _ ≤ ‖q₀‖ * ‖∫ x in quadrant2D, w x‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_quadrant2D_cornerCgoWave2D_ge hτ_pos hkτ)
            (norm_nonneg q₀)
  have hrev := norm_sub_norm_le (q₀ * ∫ x in quadrant2D, w x)
    (-(∫ x in quadrant2D, (f x - q₀) * w x))
  rw [sub_neg_eq_add, norm_neg] at hrev
  have hhalf : 2 * ‖q₀‖ / (3 * τ ^ 2) - ‖q₀‖ / (3 * τ ^ 2) = ‖q₀‖ / (3 * τ ^ 2) := by ring
  rw [hsplit]
  linarith

end QuadrantCornerCGO2D

/-! ## Section 2: Translated and orthogonally rotated 3D corner CGO wave -/

section TranslatedRotatedCorner3D

/-- Translated positive octant `x₀ + U(octant3D)`. -/
def shiftedOctant3D (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) : Set R3 :=
  {x : R3 | U.symm (x - x₀) ∈ octant3D}

/-- Translated corner cube `x₀ + U(cornerCube δ)`. -/
def shiftedCornerCube (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (δ : ℝ) : Set R3 :=
  {x : R3 | U.symm (x - x₀) ∈ cornerCube δ}

/-- Translated and rotated corner CGO wave `w_{x₀, U, k, τ}(x) = cornerCgoWave k τ (U⁻¹(x - x₀))`.
-/
def shiftedCornerCgoWave (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (k τ : ℝ) (x : R3) : ℂ :=
  cornerCgoWave k τ (U.symm (x - x₀))

/-- Rotate a `ComplexVec 3` by an orthogonal isometry `U : R3 ≃ₗᵢ[ℝ] R3`. -/
def mapComplexVec3D (U : R3 ≃ₗᵢ[ℝ] R3) (ζ : ComplexVec 3) : ComplexVec 3 where
  re := U ζ.re
  im := U ζ.im

theorem cdotND_mapComplexVec3D_self (U : R3 ≃ₗᵢ[ℝ] R3) (ζ : ComplexVec 3) :
    cdotND (mapComplexVec3D U ζ) (mapComplexVec3D U ζ) = cdotND ζ ζ := by
  rw [cdotND_self, cdotND_self]
  simp [mapComplexVec3D, U.norm_map, U.inner_map_map]

theorem shiftedCornerCgoWave_eq_mul_cgoPlaneWave (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (k τ : ℝ) (x : R3) :
    shiftedCornerCgoWave x₀ U k τ x =
      Complex.exp (-Complex.I * evalRND (mapComplexVec3D U (cornerCgoVec k τ)) x₀) *
        cgoPlaneWaveND (mapComplexVec3D U (cornerCgoVec k τ)) x := by
  unfold shiftedCornerCgoWave cornerCgoWave cgoPlaneWaveND evalRND mapComplexVec3D
  rw [← Complex.exp_add]
  congr 1
  have h1 : ⟪(cornerCgoVec k τ).re, U.symm (x - x₀)⟫ =
      ⟪U (cornerCgoVec k τ).re, x⟫ - ⟪U (cornerCgoVec k τ).re, x₀⟫ := by
    rw [← U.inner_map_map, U.apply_symm_apply, inner_sub_right]
  have h2 : ⟪(cornerCgoVec k τ).im, U.symm (x - x₀)⟫ =
      ⟪U (cornerCgoVec k τ).im, x⟫ - ⟪U (cornerCgoVec k τ).im, x₀⟫ := by
    rw [← U.inner_map_map, U.apply_symm_apply, inner_sub_right]
  rw [h1, h2]; push_cast; ring

theorem contDiff_shiftedCornerCgoWave (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (k τ : ℝ) :
    ContDiff ℝ 2 (shiftedCornerCgoWave x₀ U k τ) := by
  have heq : shiftedCornerCgoWave x₀ U k τ =
      fun x : R3 => cornerCgoWave k τ (U.symm (x - x₀)) := rfl
  rw [heq]
  exact (contDiff_cornerCgoWave k τ).comp
    (U.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const))

theorem helmholtz_shiftedCornerCgoWave (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (k τ : ℝ) (x : R3) :
    Δ (shiftedCornerCgoWave x₀ U k τ) x + (k : ℂ) ^ 2 * shiftedCornerCgoWave x₀ U k τ x = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ,
      c = Complex.exp (-Complex.I * evalRND (mapComplexVec3D U (cornerCgoVec k τ)) x₀) := ⟨_, rfl⟩
  have heq : shiftedCornerCgoWave x₀ U k τ =
      fun y => c * cgoPlaneWaveND (mapComplexVec3D U (cornerCgoVec k τ)) y :=
    funext fun y => by rw [hc, shiftedCornerCgoWave_eq_mul_cgoPlaneWave]
  rw [heq]
  have hpw_cd : ContDiff ℝ 2 (cgoPlaneWaveND (mapComplexVec3D U (cornerCgoVec k τ))) := by
    have : cgoPlaneWaveND (mapComplexVec3D U (cornerCgoVec k τ)) =
        fun y => Complex.exp (Complex.I * evalRCLMND (mapComplexVec3D U (cornerCgoVec k τ)) y) :=
      funext fun y => by simp [cgoPlaneWaveND]
    rw [this]
    exact Complex.contDiff_exp.comp
      (contDiff_const.mul (evalRCLMND _).contDiff)
  have hlap_mul : Δ (fun y => c * cgoPlaneWaveND (mapComplexVec3D U (cornerCgoVec k τ)) y) x =
      c * Δ (cgoPlaneWaveND (mapComplexVec3D U (cornerCgoVec k τ))) x := by
    rw [laplacian_eq_sum_fderiv_apply (contDiff_const.mul hpw_cd) x,
      laplacian_eq_sum_fderiv_apply hpw_cd x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf1 : (fun y => fderiv ℝ
        (fun z => c * cgoPlaneWaveND (mapComplexVec3D U (cornerCgoVec k τ)) z) y (e3 i)) =
        fun y => c * fderiv ℝ (cgoPlaneWaveND (mapComplexVec3D U (cornerCgoVec k τ))) y (e3 i) :=
      funext fun y => by
        rw [fderiv_const_mul (hpw_cd.differentiable (by norm_num) y)]; rfl
    rw [hf1, fderiv_const_mul]
    · rfl
    · exact ((hpw_cd.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).clm_apply
        (differentiableAt_const _)
  rw [hlap_mul]
  have hpw := laplacian_cgoPlaneWaveND (mapComplexVec3D U (cornerCgoVec k τ)) x
  rw [cdotND_mapComplexVec3D_self, cdotND_cornerCgoVec_self] at hpw
  linear_combination c * hpw

/-- Exact measure-preserving change of variables from `shiftedOctant3D x₀ U` to `octant3D`. -/
theorem norm_integral_shiftedCorner_cgo_lower_bound (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3)
    {k δ c₀ L_lip M τ : ℝ} {q₀ : ℂ} {f : R3 → ℂ}
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖) (hL : 0 ≤ L_lip) (hM : 0 ≤ M)
    (hmeas : AEStronglyMeasurable f volume)
    (hlip : ∀ x ∈ shiftedCornerCube x₀ U δ, ‖f x - q₀‖ ≤ L_lip * ‖x - x₀‖)
    (hbdd : ∀ x ∈ shiftedOctant3D x₀ U, ‖f x‖ ≤ M)
    (hτ : cornerTau0 k δ c₀ L_lip M ≤ τ) :
    ‖q₀‖ / (2 * τ ^ 3) ≤
      ‖∫ x in shiftedOctant3D x₀ U, f x * shiftedCornerCgoWave x₀ U k τ x‖ := by
  let T : R3 ≃ᵐ R3 := (MeasurableEquiv.addRight x₀).trans U.toHomeomorph.toMeasurableEquiv
  let e : R3 → R3 := fun y => x₀ + U y
  have hmp_aff : MeasurePreserving e volume volume :=
    (measurePreserving_add_left volume x₀).comp U.measurePreserving
  have hpre : e ⁻¹' shiftedOctant3D x₀ U = octant3D := by
    ext y; simp [e, shiftedOctant3D]
  have hmeas_so : MeasurableSet (shiftedOctant3D x₀ U) := by
    have : shiftedOctant3D x₀ U = (fun x => U.symm (x - x₀)) ⁻¹' octant3D := rfl
    rw [this]
    exact measurableSet_octant3D.preimage
      (U.symm.continuous.comp (continuous_id.sub continuous_const)).measurable
  have hmp_rest : MeasurePreserving e (volume.restrict octant3D)
      (volume.restrict (shiftedOctant3D x₀ U)) := by
    have := hmp_aff.restrict_preimage hmeas_so
    rwa [hpre] at this
  have hhe : MeasurableEmbedding e :=
    (Homeomorph.addLeft x₀ |>.trans U.toHomeomorph |>.symm).symm.measurableEmbedding
      |> fun _ =>
        ((MeasurableEquiv.addLeft x₀).measurableEmbedding.comp
          U.toHomeomorph.measurableEmbedding)
  have hint_eq :
      ∫ x in shiftedOctant3D x₀ U, f x * shiftedCornerCgoWave x₀ U k τ x =
        ∫ y in octant3D, f (e y) * cornerCgoWave k τ y := by
    have h1 := hmp_rest.integral_comp hhe (fun x => f x * shiftedCornerCgoWave x₀ U k τ x)
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_octant3D fun y _ => ?_
    simp [e, shiftedCornerCgoWave]
  rw [hint_eq]
  have hmeas_comp : AEStronglyMeasurable (fun y => f (e y)) volume :=
    hmeas.comp_quasiMeasurePreserving hmp_aff.quasiMeasurePreserving
  exact norm_integral_corner_cgo_lower_bound hδ hc₀ hq₀ hL hM hmeas_comp
    (fun y hy => by
      have hmem : e y ∈ shiftedCornerCube x₀ U δ := by simp [e, shiftedCornerCube, hy]
      have hsub : e y - x₀ = U y := by simp [e]
      simpa [hsub, U.norm_map] using hlip (e y) hmem)
    (fun y hy => hbdd (e y) (by simp [e, shiftedOctant3D, hy]))
    hτ

end TranslatedRotatedCorner3D

/-! ## Section 3: Explicit box-boundary `C¹` trace lower bound (no Lambert `W`) -/

section ExplicitCornerTraceLB3D

/-- Pointwise bound on `cornerCgoWave k τ` over `Q_L(e3)`. -/
theorem norm_cornerCgoWave_le_on_box {k τ L : ℝ} (hτ : 0 ≤ τ) (_hL : 0 ≤ L)
    {x : R3} (hx : ∀ j : Fin 3, |x j| ≤ L / 2) :
    ‖cornerCgoWave k τ x‖ ≤ Real.exp (Real.sqrt 3 * L * τ / 2) := by
  rw [norm_cornerCgoWave]
  refine Real.exp_le_exp.mpr ?_
  have h0 := (abs_le.mp (hx 0)).1
  have h1 := (abs_le.mp (hx 1)).1
  have h2 := (abs_le.mp (hx 2)).1
  have hsum : -(3 * L / 2) ≤ x 0 + x 1 + x 2 := by linarith
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hcoeff : 0 ≤ τ / Real.sqrt 3 := div_nonneg hτ hs3.le
  have hmul : -(τ / Real.sqrt 3) * (x 0 + x 1 + x 2) ≤ (τ / Real.sqrt 3) * (3 * L / 2) := by
    nlinarith
  have heq : (τ / Real.sqrt 3) * (3 * L / 2) = Real.sqrt 3 * L * τ / 2 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hs3.ne']
    rw [hsq]
  linarith

/-- Pointwise gradient bound `‖∂_j (cornerCgoWave k τ) x‖ ≤ (τ + |k|) exp(√3 L τ / 2)` on `Q_L`.
-/
theorem norm_dirDeriv_cornerCgoWave_le_on_box {k τ L : ℝ} (hτ : 0 ≤ τ) (hL : 0 ≤ L)
    (j : Fin 3) {x : R3} (hx : ∀ i : Fin 3, |x i| ≤ L / 2) :
    ‖dirDeriv e3 j (cornerCgoWave k τ) x‖ ≤
      (τ + |k|) * Real.exp (Real.sqrt 3 * L * τ / 2) := by
  have hd : dirDeriv e3 j (cornerCgoWave k τ) x =
      (Complex.I * evalRND (cornerCgoVec k τ) (e3 j)) * cornerCgoWave k τ x := by
    have hfun : cornerCgoWave k τ =
        fun y => Complex.exp (Complex.I * evalRCLMND (cornerCgoVec k τ) y) :=
      funext fun y => by simp [cornerCgoWave, cgoPlaneWaveND]
    rw [hfun]
    have hline : HasDerivAt (fun t : ℝ => x + t • e3 j) (e3 j) 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (e3 j)).const_add x
    have hf : DifferentiableAt ℝ
        (fun y => Complex.exp (Complex.I * evalRCLMND (cornerCgoVec k τ) y)) x :=
      ((Complex.contDiff_exp (n := 1)).comp
        (contDiff_const.mul (evalRCLMND _).contDiff)).differentiable (by norm_num) x
    have hfx : HasFDerivAt
        (fun y => Complex.exp (Complex.I * evalRCLMND (cornerCgoVec k τ) y))
        (fderiv ℝ (fun y => Complex.exp (Complex.I * evalRCLMND (cornerCgoVec k τ) y)) x)
        (x + (0 : ℝ) • e3 j) := by simpa only [zero_smul, add_zero] using hf.hasFDerivAt
    have hcomp := hfx.comp_hasDerivAt 0 hline
    change HasDerivAt
      (fun t : ℝ => Complex.exp (Complex.I * evalRCLMND (cornerCgoVec k τ) (x + t • e3 j)))
      (dirDeriv e3 j (fun y => Complex.exp (Complex.I * evalRCLMND (cornerCgoVec k τ) y)) x) 0
      at hcomp
    have hlin : HasDerivAt
        (fun t : ℝ => Complex.I * evalRCLMND (cornerCgoVec k τ) (x + t • e3 j))
        (Complex.I * evalRND (cornerCgoVec k τ) (e3 j)) 0 := by
      have hg : (fun t : ℝ => Complex.I * evalRCLMND (cornerCgoVec k τ) (x + t • e3 j)) =
          fun t : ℝ => Complex.I * evalRND (cornerCgoVec k τ) x +
            (Complex.I * evalRND (cornerCgoVec k τ) (e3 j)) * (t : ℂ) := by
        ext t; simp [evalRCLMND_apply, evalRND, inner_add_right, inner_smul_right]; ring
      rw [hg]
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      simpa [mul_one] using
        (hof.const_mul (Complex.I * evalRND (cornerCgoVec k τ) (e3 j))).const_add
          (Complex.I * evalRND (cornerCgoVec k τ) x)
    have hexp := hlin.cexp
    simpa [zero_smul, add_zero, evalRCLMND_apply, mul_comm] using hcomp.unique hexp
  rw [hd, norm_mul, norm_mul, Complex.norm_I, one_mul]
  have hev : ‖evalRND (cornerCgoVec k τ) (e3 j)‖ ≤ τ + |k| := by
    unfold evalRND cornerCgoVec
    have hre : ‖(⟪Real.sqrt (τ ^ 2 + k ^ 2) • cornerNu, e3 j⟫ : ℂ)‖ ≤
        Real.sqrt (τ ^ 2 + k ^ 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |⟪Real.sqrt (τ ^ 2 + k ^ 2) • cornerNu, e3 j⟫|
          ≤ ‖Real.sqrt (τ ^ 2 + k ^ 2) • cornerNu‖ * ‖e3 j‖ := abs_real_inner_le_norm _ _
        _ = Real.sqrt (τ ^ 2 + k ^ 2) := by
            rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_cornerNu,
              e3.orthonormal.1 j, mul_one, mul_one]
    have him : ‖Complex.I * (⟪τ • cornerMu, e3 j⟫ : ℂ)‖ ≤ τ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |⟪τ • cornerMu, e3 j⟫|
          ≤ ‖τ • cornerMu‖ * ‖e3 j‖ := abs_real_inner_le_norm _ _
        _ = τ := by
            rw [norm_smul, Real.norm_of_nonneg hτ, norm_cornerMu, e3.orthonormal.1 j,
              mul_one, mul_one]
    have hsq : ‖((⟪Real.sqrt (τ ^ 2 + k ^ 2) • cornerNu, e3 j⟫ : ℝ) : ℂ) +
        Complex.I * ((⟪τ • cornerMu, e3 j⟫ : ℝ) : ℂ)‖ ^ 2 =
        ⟪Real.sqrt (τ ^ 2 + k ^ 2) • cornerNu, e3 j⟫ ^ 2 +
        ⟪τ • cornerMu, e3 j⟫ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have h1 : ⟪Real.sqrt (τ ^ 2 + k ^ 2) • cornerNu, e3 j⟫ ^ 2 ≤
        (τ ^ 2 + k ^ 2) * (cornerNu j) ^ 2 := by
      rw [real_inner_smul_left, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ τ ^ 2 + k ^ 2)]
      have : ⟪cornerNu, e3 j⟫ = cornerNu j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e3, EuclideanSpace.basisFun_apply]
      rw [this]
    have h2 : ⟪τ • cornerMu, e3 j⟫ ^ 2 = τ ^ 2 * (cornerMu j) ^ 2 := by
      rw [real_inner_smul_left, mul_pow]
      have : ⟪cornerMu, e3 j⟫ = cornerMu j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e3, EuclideanSpace.basisFun_apply]
      rw [this]
    have hsum_le : ⟪Real.sqrt (τ ^ 2 + k ^ 2) • cornerNu, e3 j⟫ ^ 2 +
        ⟪τ • cornerMu, e3 j⟫ ^ 2 ≤ (τ + |k|) ^ 2 := by
      rw [h2]
      have hbd_nu : (cornerNu j) ^ 2 ≤ 1 / 2 := by
        fin_cases j <;> simp [cornerNu, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hbd_mu : (cornerMu j) ^ 2 = 1 / 3 := by
        fin_cases j <;> simp [cornerMu, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [hbd_mu]
      have hksq : |k| ^ 2 = k ^ 2 := sq_abs k
      nlinarith [sq_nonneg τ, sq_nonneg |k|, abs_nonneg k,
        mul_le_mul_of_nonneg_left hbd_nu (by positivity : 0 ≤ τ ^ 2 + k ^ 2)]
    have hsq_le : ‖((⟪Real.sqrt (τ ^ 2 + k ^ 2) • cornerNu, e3 j⟫ : ℝ) : ℂ) +
        Complex.I * ((⟪τ • cornerMu, e3 j⟫ : ℝ) : ℂ)‖ ^ 2 ≤ (τ + |k|) ^ 2 := by
      rw [hsq]; exact hsum_le
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  exact mul_le_mul hev (norm_cornerCgoWave_le_on_box hτ hL hx) (norm_nonneg _) (by positivity)

/-- Explicit upper bound on `‖boxBoundaryFluxND e3 L u_s (cornerCgoWave k τ)‖` in terms of the
boundary `C¹` trace norm `B_∂`. -/
theorem norm_boxBoundaryFluxND_cornerCgoWave_le {k τ L B_bdry : ℝ} {u_s : R3 → ℂ}
    (hτ : 0 ≤ τ) (hL : 0 < L) (_hB : 0 ≤ B_bdry)
    (hu_s : ContDiff ℝ 2 u_s)
    (htrace : ∀ (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ), |s| = L / 2 → y ∈ boxCube 2 L →
      ‖u_s (boxPoint e3 j s y)‖ + ‖dirDeriv e3 j u_s (boxPoint e3 j s y)‖ ≤ B_bdry) :
    ‖boxBoundaryFluxND e3 L u_s (cornerCgoWave k τ)‖ ≤
      6 * L ^ 2 * (1 + τ + |k|) * Real.exp (Real.sqrt 3 * L * τ / 2) * B_bdry := by
  have hface_pt : ∀ (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ), |s| = L / 2 → y ∈ boxCube 2 L →
      ‖u_s (boxPoint e3 j s y) * dirDeriv e3 j (cornerCgoWave k τ) (boxPoint e3 j s y) -
        dirDeriv e3 j u_s (boxPoint e3 j s y) * cornerCgoWave k τ (boxPoint e3 j s y)‖ ≤
      (1 + τ + |k|) * Real.exp (Real.sqrt 3 * L * τ / 2) * B_bdry := by
    intro j s y hs hy
    have hcoord : ∀ i : Fin 3, |boxPoint e3 j s y i| ≤ L / 2 := fun i => by
      have hi : ⟪e3 i, boxPoint e3 j s y⟫ = boxPoint e3 j s y i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e3, EuclideanSpace.basisFun_apply]
      rw [← hi]
      by_cases hij : i = j
      · subst hij; rw [boxPoint_inner_same, hs]
      · obtain ⟨m, hm⟩ : ∃ m : Fin 2, j.succAbove m = i := Fin.exists_succAbove_eq hij
        rw [← hm, boxPoint_inner_succAbove]
        have hm' : y m ∈ Set.Ioc (-L / 2) (L / 2) := hy m (Set.mem_univ m)
        exact abs_le.mpr ⟨by linarith [hm'.1], by linarith [hm'.2]⟩
    have hw := norm_cornerCgoWave_le_on_box (k := k) hτ hL.le hcoord
    have hdw := norm_dirDeriv_cornerCgoWave_le_on_box (k := k) hτ hL.le j hcoord
    have htr := htrace j s y hs hy
    have hE : 0 ≤ Real.exp (Real.sqrt 3 * L * τ / 2) := (Real.exp_pos _).le
    have h1 := norm_sub_le
      (u_s (boxPoint e3 j s y) * dirDeriv e3 j (cornerCgoWave k τ) (boxPoint e3 j s y))
      (dirDeriv e3 j u_s (boxPoint e3 j s y) * cornerCgoWave k τ (boxPoint e3 j s y))
    rw [norm_mul, norm_mul] at h1
    have h2 : ‖u_s (boxPoint e3 j s y)‖ * ‖dirDeriv e3 j (cornerCgoWave k τ) (boxPoint e3 j s y)‖ ≤
        ‖u_s (boxPoint e3 j s y)‖ * ((1 + τ + |k|) * Real.exp (Real.sqrt 3 * L * τ / 2)) :=
      mul_le_mul_of_nonneg_left (hdw.trans (by nlinarith)) (norm_nonneg _)
    have h3 : ‖dirDeriv e3 j u_s (boxPoint e3 j s y)‖ * ‖cornerCgoWave k τ (boxPoint e3 j s y)‖ ≤
        ‖dirDeriv e3 j u_s (boxPoint e3 j s y)‖ *
          ((1 + τ + |k|) * Real.exp (Real.sqrt 3 * L * τ / 2)) :=
      mul_le_mul_of_nonneg_left (hw.trans (by nlinarith [abs_nonneg k])) (norm_nonneg _)
    have hfac := mul_le_mul_of_nonneg_right htr
      (mul_nonneg (by positivity : 0 ≤ 1 + τ + |k|) hE)
    linarith
  have hvol_cube : volume.real (boxCube 2 L) = L ^ 2 := by
    have heq : boxCube 2 L = Set.univ.pi fun _ : Fin 2 => Set.Ioc (-L / 2) (L / 2) := by
      ext y; simp [boxCube]
    rw [heq, Measure.real, volume_pi_pi]
    simp only [Real.volume_Ioc, Fin.prod_univ_two]
    rw [← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (by nlinarith)]
    ring
  have hfin_cube : volume (boxCube 2 L) ≠ ⊤ := by
    have heq : boxCube 2 L = Set.univ.pi fun _ : Fin 2 => Set.Ioc (-L / 2) (L / 2) := by
      ext y; simp [boxCube]
    rw [heq, volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => by simp [Real.volume_Ioc]
  unfold boxBoundaryFluxND
  calc ‖∑ j : Fin 3, ∫ y in boxCube 2 L, boxFaceWronskian e3 L u_s (cornerCgoWave k τ) j y‖
      ≤ ∑ j : Fin 3, ‖∫ y in boxCube 2 L, boxFaceWronskian e3 L u_s (cornerCgoWave k τ) j y‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, ∫ y in boxCube 2 L, ‖boxFaceWronskian e3 L u_s (cornerCgoWave k τ) j y‖ :=
        Finset.sum_le_sum fun j _ => norm_integral_le_integral_norm _
    _ ≤ ∑ _j : Fin 3, ∫ _y in boxCube 2 L,
          2 * (1 + τ + |k|) * Real.exp (Real.sqrt 3 * L * τ / 2) * B_bdry := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hcont_j : Continuous (boxFaceWronskian e3 L u_s (cornerCgoWave k τ) j) := by
          have hp : ∀ s : ℝ, Continuous (boxPoint e3 j s) := fun s => continuous_boxPoint e3 j s
          have hdu := (continuous_dirDeriv e3 j hu_s)
          have hdw := (continuous_dirDeriv e3 j (contDiff_cornerCgoWave k τ))
          unfold boxFaceWronskian
          exact (((hu_s.continuous.comp (hp _)).mul (hdw.comp (hp _))).sub
            ((hdu.comp (hp _)).mul ((contDiff_cornerCgoWave k τ).continuous.comp (hp _)))).sub
            (((hu_s.continuous.comp (hp _)).mul (hdw.comp (hp _))).sub
            ((hdu.comp (hp _)).mul ((contDiff_cornerCgoWave k τ).continuous.comp (hp _))))
        have hint_lhs : IntegrableOn
            (fun y => ‖boxFaceWronskian e3 L u_s (cornerCgoWave k τ) j y‖)
            (boxCube 2 L) volume :=
          (hcont_j.norm.continuousOn.integrableOn_compact
            (isCompact_univ_pi fun _ : Fin 2 => isCompact_Icc (a := -L / 2) (b := L / 2))).mono_set
            (fun y hy i _ => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i)))
        have hint_rhs : IntegrableOn
            (fun _ : Fin 2 → ℝ =>
              2 * (1 + τ + |k|) * Real.exp (Real.sqrt 3 * L * τ / 2) * B_bdry)
            (boxCube 2 L) volume :=
          integrableOn_const (hs := hfin_cube)
        refine setIntegral_mono_on hint_lhs hint_rhs (measurableSet_boxCube 2 L) fun y hy => ?_
        unfold boxFaceWronskian
        have hp1 := hface_pt j (L / 2) y (abs_of_pos (half_pos hL)) hy
        have hp2 := hface_pt j (-L / 2) y
          (by rw [show -L / 2 = -(L / 2) by ring, abs_neg, abs_of_pos (half_pos hL)]) hy
        linarith [norm_sub_le
          (u_s (boxPoint e3 j (L / 2) y) *
              dirDeriv e3 j (cornerCgoWave k τ) (boxPoint e3 j (L / 2) y) -
            dirDeriv e3 j u_s (boxPoint e3 j (L / 2) y) *
              cornerCgoWave k τ (boxPoint e3 j (L / 2) y))
          (u_s (boxPoint e3 j (-L / 2) y) *
              dirDeriv e3 j (cornerCgoWave k τ) (boxPoint e3 j (-L / 2) y) -
            dirDeriv e3 j u_s (boxPoint e3 j (-L / 2) y) *
              cornerCgoWave k τ (boxPoint e3 j (-L / 2) y))]
    _ = 6 * L ^ 2 * (1 + τ + |k|) * Real.exp (Real.sqrt 3 * L * τ / 2) * B_bdry := by
        simp_rw [setIntegral_const, smul_eq_mul, hvol_cube, Fin.sum_univ_three]
        ring

/-- Explicit positive closed-form lower bound on the box-boundary `C¹` trace norm `B_∂` of any
3D corner scatterer (no Lambert `W`). -/
def explicitCornerTraceLB (k L δ c₀ L_lip M : ℝ) : ℝ :=
  let τ := cornerTau0 k δ c₀ L_lip M
  c₀ / (12 * L ^ 2 * τ ^ 3 * (1 + τ + |k|) * Real.exp (Real.sqrt 3 * L * τ / 2))

theorem explicitCornerTraceLB_pos {k L δ c₀ L_lip M : ℝ} (hL : 0 < L) (hc₀ : 0 < c₀) :
    0 < explicitCornerTraceLB k L δ c₀ L_lip M := by
  unfold explicitCornerTraceLB
  have hτ : 0 < cornerTau0 k δ c₀ L_lip M :=
    lt_of_lt_of_le (by norm_num) (cornerTau0_ge_one k δ c₀ L_lip M)
  positivity

/-- **Quantitative 3D corner boundary-trace lower bound:** combines
`corner_boxBoundaryFlux_lower_bound_3D` (AH15) with `norm_boxBoundaryFluxND_cornerCgoWave_le` to
prove `explicitCornerTraceLB k L δ c₀ L_lip M ≤ B_∂`. -/
theorem corner_boundary_trace_lower_bound_3D {k L δ c₀ L_lip M B_bdry : ℝ} {q₀ : ℂ}
    {f u_s : R3 → ℂ} (hL : 0 < L) (hδ : 0 < δ) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖)
    (hL_lip : 0 ≤ L_lip) (hM : 0 ≤ M) (hB : 0 ≤ B_bdry)
    (hu_s : ContDiff ℝ 2 u_s) (hmeas : AEStronglyMeasurable f volume)
    (hpde : ∀ x ∈ boxSetND e3 L, Δ u_s x + (k : ℂ) ^ 2 * u_s x = -f x)
    (hsupp_oct : ∀ x ∈ boxSetND e3 L, x ∉ octant3D → f x = 0)
    (hsupp_box : ∀ x ∈ octant3D, x ∉ boxSetND e3 L → f x = 0)
    (hlip : ∀ x ∈ cornerCube δ, ‖f x - q₀‖ ≤ L_lip * ‖x‖)
    (hbdd : ∀ x ∈ octant3D, ‖f x‖ ≤ M)
    (htrace : ∀ (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ), |s| = L / 2 → y ∈ boxCube 2 L →
      ‖u_s (boxPoint e3 j s y)‖ + ‖dirDeriv e3 j u_s (boxPoint e3 j s y)‖ ≤ B_bdry) :
    explicitCornerTraceLB k L δ c₀ L_lip M ≤ B_bdry := by
  obtain ⟨τ, hτdef⟩ : ∃ x : ℝ, x = cornerTau0 k δ c₀ L_lip M := ⟨_, rfl⟩
  have hτ_pos : 0 < τ := by
    rw [hτdef]; exact lt_of_lt_of_le (by norm_num) (cornerTau0_ge_one k δ c₀ L_lip M)
  have hlb := corner_boxBoundaryFlux_lower_bound_3D hL hδ hc₀ hq₀ hL_lip hM hu_s hmeas hpde
    hsupp_oct hsupp_box hlip hbdd hτdef.symm.le
  have hub := norm_boxBoundaryFluxND_cornerCgoWave_le (k := k) hτ_pos.le hL hB hu_s htrace
  have hcomb : c₀ / (2 * τ ^ 3) ≤
      6 * L ^ 2 * (1 + τ + |k|) * Real.exp (Real.sqrt 3 * L * τ / 2) * B_bdry :=
    (div_le_div_of_nonneg_right hq₀ (by positivity)).trans (hlb.trans hub)
  unfold explicitCornerTraceLB
  dsimp only
  rw [← hτdef, div_le_iff₀ (by positivity)]
  have hcomb' := (div_le_iff₀ (by positivity : 0 < 2 * τ ^ 3)).mp hcomb
  linarith

/-- Elementary polynomial domination `y^5 / 120 ≤ exp y` for `y ≥ 0` (used to invert
exponential-polynomial corner bounds without Lambert `W`). -/
theorem pow_five_div_120_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 5 / 120 ≤ Real.exp y := by
  have h := Real.pow_div_factorial_le_exp y hy 5
  norm_num [Nat.factorial] at h
  exact h

end ExplicitCornerTraceLB3D

/-! ## Section 4: Explicit closed-form 3D corner far-field lower bound (upgrading AH15) -/

section ExplicitCornerFarFieldLB3D

/-- Third unit vector `(1/√6, 1/√6, -2/√6)` completing `(cornerNu, cornerMu)` to a basis. -/
def cornerPerp3D : R3 :=
  WithLp.toLp 2 ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -(2 / Real.sqrt 6)]

private theorem norm_cornerPerp3D : ‖cornerPerp3D‖ = 1 := by
  have hsq : ‖cornerPerp3D‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [cornerPerp3D, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_sq, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  nlinarith [norm_nonneg cornerPerp3D]

theorem cornerBasis3D_orthonormal :
    Orthonormal ℝ (![cornerNu, cornerMu, cornerPerp3D] : Fin 3 → R3) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [↓reduceIte]
  · change ⟪cornerNu, cornerNu⟫ = 1
    rw [real_inner_self_eq_norm_sq, norm_cornerNu, one_pow]
  · change ⟪cornerNu, cornerMu⟫ = 0
    rw [real_inner_comm]; exact inner_cornerMu_cornerNu
  · change ⟪cornerNu, cornerPerp3D⟫ = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ m : Fin 3, cornerPerp3D m * cornerNu m = 0
    rw [Fin.sum_univ_three]; simp [cornerPerp3D, cornerNu]
  · change ⟪cornerMu, cornerNu⟫ = 0
    exact inner_cornerMu_cornerNu
  · change ⟪cornerMu, cornerMu⟫ = 1
    rw [real_inner_self_eq_norm_sq, norm_cornerMu, one_pow]
  · change ⟪cornerMu, cornerPerp3D⟫ = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ m : Fin 3, cornerPerp3D m * cornerMu m = 0
    rw [Fin.sum_univ_three]; simp [cornerPerp3D, cornerMu]; ring
  · change ⟪cornerPerp3D, cornerNu⟫ = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ m : Fin 3, cornerNu m * cornerPerp3D m = 0
    rw [Fin.sum_univ_three]; simp [cornerPerp3D, cornerNu]
  · change ⟪cornerPerp3D, cornerMu⟫ = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ m : Fin 3, cornerMu m * cornerPerp3D m = 0
    rw [Fin.sum_univ_three]; simp [cornerPerp3D, cornerMu]; ring
  · change ⟪cornerPerp3D, cornerPerp3D⟫ = 1
    rw [real_inner_self_eq_norm_sq, norm_cornerPerp3D, one_pow]

/-- Explicit orthonormal basis `(cornerNu, cornerMu, cornerPerp3D)` of `ℝ³`. -/
def cornerBasis3D : OrthonormalBasis (Fin 3) ℝ R3 :=
  OrthonormalBasis.mk cornerBasis3D_orthonormal
    (by
      have hcard : Fintype.card (Fin 3) = Module.finrank ℝ R3 := by simp
      exact (cornerBasis3D_orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge)

/-- Exact evaluation of the complex-angle far field at the corner CGO direction
`θ = -π/2 - i arsinh(τ / k)` in the rotated frame `cornerBasis3D.map U`. -/
theorem farFieldComplexExt3D_at_cornerCgo {k τ : ℝ} (hk : 0 < k)
    (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    farFieldComplexExt3D k η u
      (sphereComplexMap (cornerBasis3D.map U) 0
        (-(Real.pi / 2 : ℂ) - Complex.I * (Real.arsinh (τ / k) : ℂ))) =
      ((1 / (4 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (Complex.I * evalRND (mapComplexVec3D U (cornerCgoVec k τ)) x₀) *
        ∫ y in X, ((k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) *
          shiftedCornerCgoWave x₀ U k τ y := by
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = Real.arsinh (τ / k) := ⟨_, rfl⟩
  let θ : ℂ := -(Real.pi / 2 : ℂ) - Complex.I * (t : ℂ)
  have hsin : Complex.sin θ = ((-(Real.sqrt (τ ^ 2 + k ^ 2) / k) : ℝ) : ℂ) := by
    have h1 : Complex.sin θ = -Complex.cos (-(Complex.I * (t : ℂ))) := by
      dsimp only [θ]; rw [sub_eq_add_neg, Complex.sin_add]
      have hs : Complex.sin (-(Real.pi / 2 : ℂ)) = -1 := by
        rw [Complex.sin_neg, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_sin, Real.sin_pi_div_two]
        simp
      have hc : Complex.cos (-(Real.pi / 2 : ℂ)) = 0 := by
        rw [Complex.cos_neg, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cos, Real.cos_pi_div_two]
        simp
      rw [hs, hc]; ring
    rw [h1, Complex.cos_neg, mul_comm Complex.I, Complex.cos_mul_I, ← Complex.ofReal_cosh, htdef]
    have hcosh : Real.cosh (Real.arsinh (τ / k)) = Real.sqrt (τ ^ 2 + k ^ 2) / k := by
      have hsq : Real.cosh (Real.arsinh (τ / k)) ^ 2 = (τ ^ 2 + k ^ 2) / k ^ 2 := by
        have := Real.cosh_sq_sub_sinh_sq (Real.arsinh (τ / k))
        rw [Real.sinh_arsinh] at this
        have h1' : Real.cosh (Real.arsinh (τ / k)) ^ 2 = 1 + (τ / k) ^ 2 := by linarith
        rw [h1']; field_simp [hk.ne']; ring
      have hpos : 0 < Real.cosh (Real.arsinh (τ / k)) := Real.cosh_pos _
      have hrhs : 0 < Real.sqrt (τ ^ 2 + k ^ 2) / k := by positivity
      have hrhs_sq : (Real.sqrt (τ ^ 2 + k ^ 2) / k) ^ 2 = (τ ^ 2 + k ^ 2) / k ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ τ ^ 2 + k ^ 2)]
      nlinarith
    rw [hcosh]; push_cast; ring
  have hcos : Complex.cos θ = -Complex.I * ((τ / k : ℝ) : ℂ) := by
    have h1 : Complex.cos θ = Complex.sin (-(Complex.I * (t : ℂ))) := by
      dsimp only [θ]; rw [sub_eq_add_neg, Complex.cos_add]
      have hs : Complex.sin (-(Real.pi / 2 : ℂ)) = -1 := by
        rw [Complex.sin_neg, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_sin, Real.sin_pi_div_two]
        simp
      have hc : Complex.cos (-(Real.pi / 2 : ℂ)) = 0 := by
        rw [Complex.cos_neg, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cos, Real.cos_pi_div_two]
        simp
      rw [hs, hc]; ring
    rw [h1, Complex.sin_neg, mul_comm Complex.I, Complex.sin_mul_I, ← Complex.ofReal_sinh, htdef,
      Real.sinh_arsinh]
    ring
  have hkz : ∀ y : R3,
      -Complex.I * (k : ℂ) *
        evalR (sphereComplexMap (cornerBasis3D.map U) 0 θ) y =
        Complex.I * evalRND (mapComplexVec3D U (cornerCgoVec k τ)) y := by
    intro y
    unfold evalR sphereComplexMap complexVecOfCoords evalRND mapComplexVec3D cornerCgoVec
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.cos_zero, Complex.sin_zero, mul_one, mul_zero, Complex.zero_re, Complex.zero_im,
      hsin, hcos]
    have hb0 : (cornerBasis3D.map U) 0 = U cornerNu := by simp [cornerBasis3D]
    have hb1 : (cornerBasis3D.map U) 1 = U cornerMu := by simp [cornerBasis3D]
    rw [hb0, hb1]
    have hre_pt : ((-(Real.sqrt (τ ^ 2 + k ^ 2) / k) : ℝ) : ℂ).re =
        -(Real.sqrt (τ ^ 2 + k ^ 2) / k) := Complex.ofReal_re _
    have him_pt : ((-(Real.sqrt (τ ^ 2 + k ^ 2) / k) : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
    have hcre : (-Complex.I * ((τ / k : ℝ) : ℂ)).re = 0 := by simp
    have hcim : (-Complex.I * ((τ / k : ℝ) : ℂ)).im = -(τ / k) := by simp
    simp only [hre_pt, him_pt, hcre, hcim, zero_smul, add_zero, zero_add]
    rw [show U (Real.sqrt (τ ^ 2 + k ^ 2) • cornerNu) =
        Real.sqrt (τ ^ 2 + k ^ 2) • U cornerNu from U.map_smul _ _,
      show U (τ • cornerMu) = τ • U cornerMu from U.map_smul _ _,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    push_cast
    field_simp [hkc]
    ring
  rw [← htdef]
  unfold farFieldComplexExt3D
  rw [show ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) =
      ((1 / (4 * Real.pi) : ℝ) : ℂ) * (k : ℂ) ^ 2 by push_cast; ring, mul_assoc, mul_assoc]
  refine congrArg (((1 / (4 * Real.pi) : ℝ) : ℂ) * ·) ?_
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun hX fun y _ => ?_
  rw [hkz y, shiftedCornerCgoWave_eq_mul_cgoPlaneWave, cgoPlaneWaveND]
  have hcancel :
      Complex.exp (Complex.I * evalRND (mapComplexVec3D U (cornerCgoVec k τ)) x₀) *
        Complex.exp (-Complex.I * evalRND (mapComplexVec3D U (cornerCgoVec k τ)) x₀) = 1 := by
    rw [← Complex.exp_add]
    have : Complex.I * evalRND (mapComplexVec3D U (cornerCgoVec k τ)) x₀ +
        -Complex.I * evalRND (mapComplexVec3D U (cornerCgoVec k τ)) x₀ = 0 := by ring
    rw [this, Complex.exp_zero]
  linear_combination
    -(k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y *
      Complex.exp (Complex.I * evalRND (mapComplexVec3D U (cornerCgoVec k τ)) y) * hcancel

/-- Explicit positive closed-form lower bound on `sup_{ω ∈ S²} ‖farFieldAmplitude3D k η u ω‖`
for a 3D scatterer with a Lipschitz corner (upgrading AH15's qualitative `≠ 0`). -/
def explicitCornerFarFieldLB (k R δ c₀ L_lip M : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (x₀ : R3) : ℝ :=
  let τ := cornerTau0 k δ c₀ L_lip M
  let C_PW := (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
    ‖(η : L2R 3)‖ * ‖u‖
  (c₀ / (8 * Real.pi * τ ^ 3 * Real.exp (τ * ‖x₀‖))) ^ 2 /
    (C_PW * Real.exp (k * R * (3 * (1 + 2 * τ / k) ^ 4)))

theorem explicitCornerFarFieldLB_pos {k R δ c₀ L_lip M : ℝ} {X : Set R3} {hX : MeasurableSet X}
    (hk : 0 < k) (hR : 0 < R) (hc₀ : 0 < c₀) (η : SupportedL2 X hX) (u : LInfR3 X) (x₀ : R3)
    (hη : 0 < ‖(η : L2R 3)‖) (hu : 0 < ‖u‖) :
    0 < explicitCornerFarFieldLB k R δ c₀ L_lip M η u x₀ := by
  unfold explicitCornerFarFieldLB
  have hτ : 0 < cornerTau0 k δ c₀ L_lip M :=
    lt_of_lt_of_le (by norm_num) (cornerTau0_ge_one k δ c₀ L_lip M)
  positivity

/-- **Quantitative 3D corner far-field lower bound (zero extra `u_s` extension hypothesis):**
for any scatterer `X ⊆ shiftedOctant3D x₀ U ∩ closedBall 0 R` with Lipschitz corner value `q₀`
(`‖q₀‖ ≥ c₀ > 0`) on `shiftedCornerCube x₀ U δ`, any uniform far-field bound `ε` on `S²` must
satisfy `explicitCornerFarFieldLB k R δ c₀ L_lip M η u x₀ ≤ ε`. -/
theorem explicit_corner_farField_lower_bound_3D {k R δ c₀ L_lip M ε : ℝ} {q₀ : ℂ}
    {X : Set R3} {hX : MeasurableSet X} (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3)
    (hk : 0 < k) (hR : 0 < R) (hXsub : X ⊆ shiftedOctant3D x₀ U ∩ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X)
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖) (hL_lip : 0 ≤ L_lip) (hM : 0 ≤ M)
    (hη : 0 < ‖(η : L2R 3)‖) (hu : 0 < ‖u‖)
    (hlip : ∀ x ∈ shiftedCornerCube x₀ U δ,
      ‖X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) x - q₀‖ ≤
        L_lip * ‖x - x₀‖)
    (hbdd : ∀ x ∈ shiftedOctant3D x₀ U,
      ‖X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) x‖ ≤ M)
    (hfar : ∀ ω : R3, ‖ω‖ = 1 → ‖farFieldAmplitude3D k η u ω‖ ≤ ε) :
    explicitCornerFarFieldLB k R δ c₀ L_lip M η u x₀ ≤ ε := by
  have hε0 : 0 ≤ ε :=
    (norm_nonneg _).trans (hfar (e3 0) (e3.orthonormal.1 0))
  obtain ⟨τ, hτdef⟩ : ∃ x : ℝ, x = cornerTau0 k δ c₀ L_lip M := ⟨_, rfl⟩
  have hτ_pos : 0 < τ := by
    rw [hτdef]; exact lt_of_lt_of_le (by norm_num) (cornerTau0_ge_one k δ c₀ L_lip M)
  obtain ⟨t, htdef⟩ : ∃ x : ℝ, x = Real.arsinh (τ / k) := ⟨_, rfl⟩
  have ht_pos : 0 < t := by
    rw [htdef]; exact Real.arsinh_pos_iff.mpr (div_pos hτ_pos hk)
  obtain ⟨s, hsdef⟩ : ∃ x : ℝ, x = 2 * t := ⟨_, rfl⟩
  have hs_pos : 0 < s := by rw [hsdef]; linarith
  have hXball : X ⊆ Metric.closedBall (0 : R3) R := fun x hx => (hXsub hx).2
  set θ : ℂ := -(Real.pi / 2 : ℂ) - Complex.I * (t : ℂ)
  have hθ_im : |θ.im| = t := by
    have : θ.im = -t := by simp [θ]
    rw [this, abs_neg, abs_of_pos ht_pos]
  have hcont := norm_farFieldComplexExt3D_sphereComplexMap_le k hR hXball η u
    (cornerBasis3D.map U) hs_pos hfar (φ := 0) (θ := θ)
    (by simp [hs_pos.le]) (by rw [hθ_im, hsdef]; linarith)
  have hq_exp : (1 - |θ.im| / s) * (1 - |(0 : ℂ).im| / s) = 1 / 2 := by
    rw [hθ_im, hsdef]; simp; field_simp [ht_pos.ne']; ring
  rw [hq_exp, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcont
  have hexp_s : Real.exp (2 * s) ≤ (1 + 2 * τ / k) ^ 4 := by
    have h1 : Real.exp t ≤ 1 + 2 * τ / k := by
      rw [htdef, Real.exp_arsinh]
      have hsq : Real.sqrt (1 + (τ / k) ^ 2) ≤ 1 + τ / k :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [div_nonneg hτ_pos.le hk.le]⟩
      have h2tk : 2 * τ / k = τ / k + τ / k := by ring
      linarith
    have h2 : Real.exp (2 * s) = Real.exp t ^ 4 := by
      rw [hsdef, show 2 * (2 * t) = (4 : ℕ) * t by push_cast; ring, Real.exp_nat_mul]
    rw [h2]; exact pow_le_pow_left₀ (Real.exp_pos t).le h1 4
  obtain ⟨C_PW, hCPW⟩ : ∃ x : ℝ,
      x = (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        ‖(η : L2R 3)‖ * ‖u‖ := ⟨_, rfl⟩
  have hCPW_pos : 0 < C_PW := by rw [hCPW]; positivity
  obtain ⟨M_PW, hMPW⟩ : ∃ x : ℝ,
      x = C_PW * Real.exp (k * R * (3 * (1 + 2 * τ / k) ^ 4)) := ⟨_, rfl⟩
  have hMPW_pos : 0 < M_PW := by rw [hMPW]; positivity
  have hcont' : ‖farFieldComplexExt3D k η u
      (sphereComplexMap (cornerBasis3D.map U) 0 θ)‖ ≤ ε ^ (1 / 2 : ℝ) * M_PW ^ (1 / 2 : ℝ) := by
    refine hcont.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε0 _))
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [hMPW, ← hCPW, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hk.le hR.le])) hCPW_pos.le
  have heval := farFieldComplexExt3D_at_cornerCgo hk x₀ U η u (τ := τ)
  rw [← htdef] at heval
  have heval' : ‖farFieldComplexExt3D k η u (sphereComplexMap (cornerBasis3D.map U) 0 θ)‖ =
      (1 / (4 * Real.pi)) *
        ‖Complex.exp (Complex.I * evalRND (mapComplexVec3D U (cornerCgoVec k τ)) x₀)‖ *
        ‖∫ y in X, ((k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) *
          shiftedCornerCgoWave x₀ U k τ y‖ := by
    rw [heval, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hexp_x0 : Real.exp (-(τ * ‖x₀‖)) ≤
      ‖Complex.exp (Complex.I * evalRND (mapComplexVec3D U (cornerCgoVec k τ)) x₀)‖ := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (Complex.I * evalRND (mapComplexVec3D U (cornerCgoVec k τ)) x₀).re =
        -⟪U (τ • cornerMu), x₀⟫ := by
      unfold evalRND mapComplexVec3D cornerCgoVec
      simp [mul_add, mul_left_comm Complex.I]
    rw [hre]
    have hcs : |⟪U (τ • cornerMu), x₀⟫| ≤ τ * ‖x₀‖ := by
      calc |⟪U (τ • cornerMu), x₀⟫|
          ≤ ‖U (τ • cornerMu)‖ * ‖x₀‖ := abs_real_inner_le_norm _ _
        _ = τ * ‖x₀‖ := by rw [U.norm_map, norm_smul, Real.norm_of_nonneg hτ_pos.le,
            norm_cornerMu, mul_one]
    linarith [(abs_le.mp hcs).2]
  set f : R3 → ℂ := X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y)
  have hint_eq : ∫ y in X, ((k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) *
        shiftedCornerCgoWave x₀ U k τ y =
      ∫ y in shiftedOctant3D x₀ U, f y * shiftedCornerCgoWave x₀ U k τ y := by
    have h1 : ∫ y in X, ((k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) *
          shiftedCornerCgoWave x₀ U k τ y =
        ∫ y in X, f y * shiftedCornerCgoWave x₀ U k τ y :=
      setIntegral_congr_fun hX fun y hy => by simp [f, Set.indicator_of_mem hy]
    rw [h1]
    have hmeas_so : MeasurableSet (shiftedOctant3D x₀ U) :=
      measurableSet_octant3D.preimage
        (U.symm.continuous.comp (continuous_id.sub continuous_const)).measurable
    exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hmeas_so.nullMeasurableSet
      (fun x hx => (hXsub hx).1)
      (ae_of_all _ fun x hx => by
        simp [f, Set.indicator_of_notMem hx.2])).symm
  have hmeas_f : AEStronglyMeasurable f volume := by
    change AEStronglyMeasurable
      (X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y)) volume
    rw [aestronglyMeasurable_indicator_iff hX]
    exact (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable (η : L2R 3)).restrict).mul
      (Lp.aestronglyMeasurable u)
  have hlb := norm_integral_shiftedCorner_cgo_lower_bound x₀ U hδ hc₀ hq₀ hL_lip hM hmeas_f
    hlip hbdd hτdef.symm.le
  rw [← hint_eq] at hlb
  have hmain : c₀ / (8 * Real.pi * τ ^ 3 * Real.exp (τ * ‖x₀‖)) ≤
      ε ^ (1 / 2 : ℝ) * M_PW ^ (1 / 2 : ℝ) := by
    calc c₀ / (8 * Real.pi * τ ^ 3 * Real.exp (τ * ‖x₀‖))
        = (1 / (4 * Real.pi)) * Real.exp (-(τ * ‖x₀‖)) * (c₀ / (2 * τ ^ 3)) := by
          rw [Real.exp_neg]
          field_simp [Real.pi_pos.ne', hτ_pos.ne', (Real.exp_pos _).ne']; ring
      _ ≤ (1 / (4 * Real.pi)) *
            ‖Complex.exp (Complex.I * evalRND (mapComplexVec3D U (cornerCgoVec k τ)) x₀)‖ *
            ‖∫ y in X, ((k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) *
              shiftedCornerCgoWave x₀ U k τ y‖ := by
          refine mul_le_mul ?_
            ((div_le_div_of_nonneg_right hq₀ (by positivity)).trans hlb)
            (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hexp_x0 (by positivity)
      _ = ‖farFieldComplexExt3D k η u (sphereComplexMap (cornerBasis3D.map U) 0 θ)‖ := heval'.symm
      _ ≤ ε ^ (1 / 2 : ℝ) * M_PW ^ (1 / 2 : ℝ) := hcont'
  have hsq := pow_le_pow_left₀ (by positivity) hmain 2
  have hrhs_sq : (ε ^ (1 / 2 : ℝ) * M_PW ^ (1 / 2 : ℝ)) ^ 2 = ε * M_PW := by
    rw [mul_pow, ← Real.rpow_natCast (ε ^ _), ← Real.rpow_natCast (M_PW ^ _),
      ← Real.rpow_mul hε0, ← Real.rpow_mul hMPW_pos.le]
    norm_num
  rw [hrhs_sq] at hsq
  unfold explicitCornerFarFieldLB
  dsimp only
  rw [← hτdef, ← hCPW, ← hMPW, div_le_iff₀ hMPW_pos]
  exact hsq

/-- **Quantitative upgrade of AH15 (`corner_farField_ne_zero_3D`):** there exists a real
observation direction `ω ∈ S²` attaining at least half of `explicitCornerFarFieldLB > 0`. -/
theorem exists_dir_farField_ge_half_explicitCornerFarFieldLB
    {k R δ c₀ L_lip M : ℝ} {q₀ : ℂ}
    {X : Set R3} {hX : MeasurableSet X} (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3)
    (hk : 0 < k) (hR : 0 < R) (hXsub : X ⊆ shiftedOctant3D x₀ U ∩ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X)
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hq₀ : c₀ ≤ ‖q₀‖) (hL_lip : 0 ≤ L_lip) (hM : 0 ≤ M)
    (hη : 0 < ‖(η : L2R 3)‖) (hu : 0 < ‖u‖)
    (hlip : ∀ x ∈ shiftedCornerCube x₀ U δ,
      ‖X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) x - q₀‖ ≤
        L_lip * ‖x - x₀‖)
    (hbdd : ∀ x ∈ shiftedOctant3D x₀ U,
      ‖X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) x‖ ≤ M) :
    ∃ ω : R3, ‖ω‖ = 1 ∧
      explicitCornerFarFieldLB k R δ c₀ L_lip M η u x₀ / 2 ≤ ‖farFieldAmplitude3D k η u ω‖ := by
  by_contra hcontra
  push Not at hcontra
  have hle := explicit_corner_farField_lower_bound_3D x₀ U hk hR hXsub η u hδ hc₀ hq₀ hL_lip hM
    hη hu hlip hbdd (fun ω hω => (hcontra ω hω).le)
  have hpos := explicitCornerFarFieldLB_pos hk hR hc₀ η u x₀ hη hu
    (δ := δ) (L_lip := L_lip) (M := M)
  linarith

end ExplicitCornerFarFieldLB3D

/-! ## Section 5: AH21 Capstone -/

/-- **AH21 Capstone (`explicit_corner_scattering_3D_capstone`):**
1. Exact 2D quadrant CGO Laplace integral `1 / (τ² + k²/2)` and `‖q₀‖ / (3 τ²)` lower bound.
2. Translated/rotated 3D corner CGO Helmholtz equation and `‖q₀‖ / (2 τ³)` lower bound.
3. Explicit closed-form positive box-boundary `C¹` trace lower bound `explicitCornerTraceLB ≤ B_∂`
   (no Lambert `W`).
4. Explicit closed-form positive far-field lower bound
   `∃ ω ∈ S², explicitCornerFarFieldLB / 2 ≤ ‖farFieldAmplitude3D k η u ω‖`, upgrading AH15's
   qualitative non-scattering result. -/
theorem explicit_corner_scattering_3D_capstone :
    (∀ (k : ℝ) {τ : ℝ}, 0 < τ →
      ∫ x in quadrant2D, cornerCgoWave2D k τ x = ((1 / (τ ^ 2 + k ^ 2 / 2) : ℝ) : ℂ)) ∧
    (∀ {k δ c₀ L_lip M τ : ℝ} {q₀ : ℂ} {f : R2 → ℂ},
      0 < δ → 0 < c₀ → c₀ ≤ ‖q₀‖ → 0 ≤ L_lip → 0 ≤ M → AEStronglyMeasurable f volume →
      (∀ x ∈ cornerSquare2D δ, ‖f x - q₀‖ ≤ L_lip * ‖x‖) →
      (∀ x ∈ quadrant2D, ‖f x‖ ≤ M) →
      cornerTau0_2D k δ c₀ L_lip M ≤ τ →
      ‖q₀‖ / (3 * τ ^ 2) ≤ ‖∫ x in quadrant2D, f x * cornerCgoWave2D k τ x‖) ∧
    (∀ (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3) (k τ : ℝ) (x : R3),
      Δ (shiftedCornerCgoWave x₀ U k τ) x + (k : ℂ) ^ 2 * shiftedCornerCgoWave x₀ U k τ x = 0) ∧
    (∀ {k L δ c₀ L_lip M B_bdry : ℝ} {q₀ : ℂ} {f u_s : R3 → ℂ},
      0 < L → 0 < δ → 0 < c₀ → c₀ ≤ ‖q₀‖ → 0 ≤ L_lip → 0 ≤ M → 0 ≤ B_bdry →
      ContDiff ℝ 2 u_s → AEStronglyMeasurable f volume →
      (∀ x ∈ boxSetND e3 L, Δ u_s x + (k : ℂ) ^ 2 * u_s x = -f x) →
      (∀ x ∈ boxSetND e3 L, x ∉ octant3D → f x = 0) →
      (∀ x ∈ octant3D, x ∉ boxSetND e3 L → f x = 0) →
      (∀ x ∈ cornerCube δ, ‖f x - q₀‖ ≤ L_lip * ‖x‖) →
      (∀ x ∈ octant3D, ‖f x‖ ≤ M) →
      (∀ (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ), |s| = L / 2 → y ∈ boxCube 2 L →
        ‖u_s (boxPoint e3 j s y)‖ + ‖dirDeriv e3 j u_s (boxPoint e3 j s y)‖ ≤ B_bdry) →
      explicitCornerTraceLB k L δ c₀ L_lip M ≤ B_bdry) ∧
    (∀ {k R δ c₀ L_lip M : ℝ} {q₀ : ℂ} {X : Set R3} {hX : MeasurableSet X}
      (x₀ : R3) (U : R3 ≃ₗᵢ[ℝ] R3),
      0 < k → 0 < R → X ⊆ shiftedOctant3D x₀ U ∩ Metric.closedBall (0 : R3) R →
      ∀ (η : SupportedL2 X hX) (u : LInfR3 X),
      0 < δ → 0 < c₀ → c₀ ≤ ‖q₀‖ → 0 ≤ L_lip → 0 ≤ M →
      0 < ‖(η : L2R 3)‖ → 0 < ‖u‖ →
      (∀ x ∈ shiftedCornerCube x₀ U δ,
        ‖X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) x - q₀‖ ≤
          L_lip * ‖x - x₀‖) →
      (∀ x ∈ shiftedOctant3D x₀ U,
        ‖X.indicator (fun y => (k : ℂ) ^ 2 * (η : L2R 3) y * (u : R3 → ℂ) y) x‖ ≤ M) →
      ∃ ω : R3, ‖ω‖ = 1 ∧
        explicitCornerFarFieldLB k R δ c₀ L_lip M η u x₀ / 2 ≤ ‖farFieldAmplitude3D k η u ω‖) :=
  ⟨fun k _ hτ => integral_quadrant2D_cornerCgoWave2D k hτ,
   fun hδ hc₀ hq₀ hL hM hm hlip hbdd hτ =>
     norm_integral_corner_cgo_lower_bound_2D hδ hc₀ hq₀ hL hM hm hlip hbdd hτ,
   helmholtz_shiftedCornerCgoWave,
   fun hL hδ hc₀ hq₀ hLl hM hB hu hm hpde ho hb hlip hbdd htr =>
     corner_boundary_trace_lower_bound_3D hL hδ hc₀ hq₀ hLl hM hB hu hm hpde ho hb hlip hbdd htr,
   fun x₀ U hk hR hXs η u hδ hc₀ hq₀ hLl hM hη hu hlip hbdd =>
     exists_dir_farField_ge_half_explicitCornerFarFieldLB x₀ U hk hR hXs η u hδ hc₀ hq₀ hLl hM
       hη hu hlip hbdd⟩

end MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D
