/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
public import MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
public import MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-!
# Explicit Closed-Form Stability Rates for 3D Anisotropic Calderón (AH37)

Provides **100% explicit closed-form quantitative stability estimates** (zero existential constants)
across all three provable regimes of the 3D anisotropic Calderón inverse conductivity problem:

> **Honest Mathematical Scope:** General smooth (or rough `C^{0,α}` / Lipschitz) 3D anisotropic
> Calderón uniqueness and stability up to boundary-fixing diffeomorphism *without* real-analyticity
> or CTA/product geometric structure remains an open problem. This module establishes explicit
> closed-form stability rates across the three provable regimes:

1. **Rough `C^{0,α}` 3D Anisotropic Boundary Stability in Boundary Normal Gauge (`Section 1`):**
   - Exact entrywise uniform ellipticity bound `abs_entry_le_of_isAnisoElliptic` (`|A| ≤ C_max`)
     and explicit matrix inversion stability `aniso_bdry_normal_gauge_inversion_stability_3D` with
     closed-form constant `anisoBdryInvConst c_min C_max = (4 C_max c_min + 6 C_max⁴) / c_min²`.
   - **Zero-smoothness `H^{1/2} → H^{-1/2}` Lipschitz boundary stability**
     `rough_holder_aniso_bdry_lipschitz_stability_3D` (`|A₁(p₀)_{ij} - A₂(p₀)_{ij}| ≤ C · ε`).
   - **Zero-smoothness `H¹(∂Q_L)`-scaled Hölder boundary stability**
     `rough_holder_aniso_bdry_holder_stability_3D` (`O(ε^{α / (α + 2)})`, uniform `A`-independent
     closed-form constant `roughBdryUniformC`).
2. **Real-Analytic 3D Anisotropic Interior Hölder Stability (`Section 2`):**
   - Propagates boundary-collar error `δ` across `[-L/2, L/2]` along normal lines via
     `hadamard_interval_expand_iter` (`real_analytic_aniso_line_holder_stability_3D`) and integrates
     to global `L²` interior Hölder stability `real_analytic_aniso_interior_L2_holder_stability_3D`
     with explicit exponent `(1 / 2) ^ ⌈4 L / r⌉`.
3. **Curved-Manifold DKSU Double-Logarithmic Stability (`Section 3`, Caro–Dos Santos Ferreira–Ruiz
   2016):**
   - Quantitative 2D curved Pestov stability under `K ≤ 0` and `λ² D² ≤ 1/2`
     (`pestov_attenuated_xray_stability_2D`: `2π ‖f‖_{L²_μ}² ≤ 3 ‖r‖_μ² + (15/2) ‖V r‖_μ²`).
   - Complexified partial Fourier transform `partialFourierX0C`, entire analyticity
     `partialFourierX0C_differentiable`, horizontal strip bound `norm_partialFourierX0C_strip_le`.
   - Exact 1D Plancherel + `C¹` tail split `intervalIntegral_norm_sq_le_fourier_split_1D`
     and optimal Hadamard double-log balancing `dksu_double_log_potential_stability_3D`
     (`O((log log(M_s / δ))^{-1/2})`).
   - Curved 3D CTA elliptic potential-to-conformal-factor stability
     `cta_potential_to_conformal_L2_stability_3D`, full smooth curved DKSU double-logarithmic
     stability `dksu_curved_anisotropic_double_log_stability_3D`, and rough `C^{0,α}` curved CTA
     double-logarithmic stability `rough_cta_double_log_stability_3D`.
4. **Capstone (`Section 4`):** `explicit_anisotropic_calderon_stability_3D_capstone`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators FourierTransform RealInnerProductSpace ENNReal Matrix

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

/-! ## Section 1: Explicit `C^{0,α}` 3D anisotropic boundary stability (Lipschitz & Hölder) -/

section ExplicitRoughAnisoBdryStability

/-- Uniform ellipticity `(c_min, C_max)` implies `c_min ≤ C_max` and `|M i j| ≤ C_max` for every
symmetric `3×3` matrix `M` satisfying `c_min |v|² ≤ vᵀ M v ≤ C_max |v|²`. -/
theorem abs_entry_le_of_mat_elliptic {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hSym : M.IsSymm)
    (hEll : ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M.mulVec v) ∧
      dotProduct v (M.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2)) :
    c_min ≤ C_max ∧ ∀ i j : Fin 3, |M i j| ≤ C_max := by
  have hdiag : ∀ i : Fin 3, c_min ≤ M i i ∧ M i i ≤ C_max := fun i => by
    have hv := hEll (Pi.single i (1 : ℝ))
    have hsum : ∑ k : Fin 3, (Pi.single i (1 : ℝ) : Fin 3 → ℝ) k ^ 2 = 1 := by
      match i with
      | 0 => simp [Fin.sum_univ_three]
      | 1 => simp [Fin.sum_univ_three]
      | 2 => simp [Fin.sum_univ_three]
    have hq : dotProduct (Pi.single i (1 : ℝ)) (M.mulVec (Pi.single i (1 : ℝ))) = M i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hsum, mul_one, mul_one, hq] at hv
    exact hv
  have hle : c_min ≤ C_max := (hdiag 0).1.trans (hdiag 0).2
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min hle
  refine ⟨hle, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    exact abs_le.mpr ⟨by linarith [(hdiag i).1], (hdiag i).2⟩
  · let vp : Fin 3 → ℝ := Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)
    let vm : Fin 3 → ℝ := Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)
    have hsp : ∑ k : Fin 3, vp k ^ 2 = 2 := by
      dsimp only [vp]
      have hji : j ≠ i := Ne.symm hij
      match i, j with
      | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
        simp [Fin.sum_univ_three, Pi.single_apply]; norm_num
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
    have hsm : ∑ k : Fin 3, vm k ^ 2 = 2 := by
      dsimp only [vm]
      match i, j with
      | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
        simp [Fin.sum_univ_three, Pi.single_apply]; norm_num
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
    have hqp : dotProduct vp (M.mulVec vp) = M i i + M i j + M j i + M j j := by
      dsimp only [vp]
      match i, j with
      | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
    have hqm : dotProduct vm (M.mulVec vm) = M i i - M i j - M j i + M j j := by
      dsimp only [vm]
      match i, j with
      | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
    have hsym_ij : M j i = M i j := by
      have := congrFun (congrFun hSym i) j; simpa [Matrix.transpose_apply] using this
    have hp := hEll vp
    have hm := hEll vm
    rw [hsp, hqp, hsym_ij] at hp
    rw [hsm, hqm, hsym_ij] at hm
    exact abs_le.mpr ⟨by linarith [hp.1, hp.2, hm.1, hm.2, hc_min, hC_pos],
      by linarith [hp.1, hp.2, hm.1, hm.2, hc_min, hC_pos]⟩

/-- Uniform ellipticity `IsAnisoElliptic c_min C_max A` implies `c_min ≤ C_max` and
`|A x i j| ≤ C_max` everywhere. -/
theorem abs_entry_le_of_isAnisoElliptic {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsAnisoElliptic c_min C_max A) :
    c_min ≤ C_max ∧ ∀ x i j, |A x i j| ≤ C_max :=
  ⟨(abs_entry_le_of_mat_elliptic hc_min (hE 0).1 (hE 0).2).1,
    fun x => (abs_entry_le_of_mat_elliptic hc_min (hE x).1 (hE x).2).2⟩

/-- Explicit closed-form boundary normal-gauge matrix inversion stability constant
`(4 C_max c_min + 6 C_max⁴) / c_min²`. -/
noncomputable def anisoBdryInvConst (c_min C_max : ℝ) : ℝ :=
  (4 * C_max * c_min + 6 * C_max ^ 4) / c_min ^ 2

/-- **Explicit Boundary Normal-Gauge Matrix Inversion Stability:**
given two uniformly elliptic symmetric `3×3` matrices `M₁, M₂` in boundary normal gauge
(`M₀₂ = M₁₂ = 0`, `M₀₀ M₁₁ - M₀₁² = 1`), bounds `|√(M₁ 2 2 * Q₁(ξ)) - √(M₂ 2 2 * Q₂(ξ))| ≤ δ_Q`
on the three directions `ξ ∈ {e₂ 0, e₂ 1, e₂ 0 + e₂ 1}` explicitly bound EVERY matrix entry
`|M₁ i j - M₂ i j| ≤ anisoBdryInvConst c_min C_max * δ_Q`. -/
theorem aniso_bdry_normal_gauge_inversion_stability_3D {c_min C_max δ_Q : ℝ}
    (hc_min : 0 < c_min) (hδ : 0 ≤ δ_Q)
    {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hSym₁ : M₁.IsSymm) (hSym₂ : M₂.IsSymm)
    (hEll₁ : ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M₁.mulVec v) ∧
      dotProduct v (M₁.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    (hEll₂ : ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M₂.mulVec v) ∧
      dotProduct v (M₂.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    (hBNG₁ : M₁ 0 2 = 0 ∧ M₁ 1 2 = 0 ∧ M₁ 0 0 * M₁ 1 1 - M₁ 0 1 ^ 2 = 1)
    (hBNG₂ : M₂ 0 2 = 0 ∧ M₂ 1 2 = 0 ∧ M₂ 0 0 * M₂ 1 1 - M₂ 0 1 ^ 2 = 1)
    (h00 : |Real.sqrt (M₁ 2 2 * M₁ 0 0) - Real.sqrt (M₂ 2 2 * M₂ 0 0)| ≤ δ_Q)
    (h11 : |Real.sqrt (M₁ 2 2 * M₁ 1 1) - Real.sqrt (M₂ 2 2 * M₂ 1 1)| ≤ δ_Q)
    (h01 : |Real.sqrt (M₁ 2 2 * (M₁ 0 0 + 2 * M₁ 0 1 + M₁ 1 1)) -
        Real.sqrt (M₂ 2 2 * (M₂ 0 0 + 2 * M₂ 0 1 + M₂ 1 1))| ≤ δ_Q) :
    ∀ i j : Fin 3, |M₁ i j - M₂ i j| ≤ anisoBdryInvConst c_min C_max * δ_Q := by
  obtain ⟨hcC, hM₁_b⟩ := abs_entry_le_of_mat_elliptic hc_min hSym₁ hEll₁
  obtain ⟨_, hM₂_b⟩ := abs_entry_le_of_mat_elliptic hc_min hSym₂ hEll₂
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min hcC
  have hdiag : ∀ {M : Matrix (Fin 3) (Fin 3) ℝ},
      (∀ v : Fin 3 → ℝ, c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M.mulVec v) ∧
        dotProduct v (M.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2)) →
      ∀ k : Fin 3, c_min ≤ M k k ∧ M k k ≤ C_max := fun {M} hE k => by
    have hv := hE (Pi.single k (1 : ℝ))
    have hs : ∑ i : Fin 3, (Pi.single k (1 : ℝ) : Fin 3 → ℝ) i ^ 2 = 1 := by
      match k with
      | 0 => simp [Fin.sum_univ_three]
      | 1 => simp [Fin.sum_univ_three]
      | 2 => simp [Fin.sum_univ_three]
    have hq : dotProduct (Pi.single k (1 : ℝ)) (M.mulVec (Pi.single k (1 : ℝ))) = M k k := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hs, mul_one, mul_one, hq] at hv; exact hv
  have hM1_00 := hdiag hEll₁ 0; have hM1_11 := hdiag hEll₁ 1; have hM1_22 := hdiag hEll₁ 2
  have hM2_00 := hdiag hEll₂ 0; have hM2_11 := hdiag hEll₂ 1; have hM2_22 := hdiag hEll₂ 2
  have hQ01_bd : ∀ {M : Matrix (Fin 3) (Fin 3) ℝ}, M.IsSymm →
      (∀ v : Fin 3 → ℝ, c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M.mulVec v) ∧
        dotProduct v (M.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2)) →
      0 ≤ M 0 0 + 2 * M 0 1 + M 1 1 ∧ M 0 0 + 2 * M 0 1 + M 1 1 ≤ 2 * C_max := fun {M} hS hE => by
    have hs10 : M 1 0 = M 0 1 := by
      have := congrFun (congrFun hS 0) 1; simpa [Matrix.transpose_apply] using this
    have hv : c_min * 2 ≤ M 0 0 + M 0 1 + (M 0 1 + M 1 1) ∧
        M 0 0 + M 0 1 + (M 0 1 + M 1 1) ≤ C_max * 2 := by
      have h0 := hE ![1, 1, 0]
      have h1 : (∑ i : Fin 3, (![1, 1, 0] : Fin 3 → ℝ) i ^ 2) = 2 := by
        simp [Fin.sum_univ_three]; norm_num
      have h2 : dotProduct ![1, 1, 0] (M.mulVec ![1, 1, 0]) =
          M 0 0 + M 0 1 + (M 0 1 + M 1 1) := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hs10]
      rwa [h1, h2] at h0
    exact ⟨by linarith [hv.1, hc_min], by linarith [hv.2]⟩
  have hQ1_01 := hQ01_bd hSym₁ hEll₁
  have hQ2_01 := hQ01_bd hSym₂ hEll₂
  have hsq_diff : ∀ {a b B : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ B ^ 2 → b ≤ B ^ 2 → 0 ≤ B →
      |Real.sqrt a - Real.sqrt b| ≤ δ_Q → |a - b| ≤ 2 * B * δ_Q :=
    fun {a b B} ha hb haB hbB hB h => by
    have h1 : Real.sqrt a ≤ B := by
      calc Real.sqrt a ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt haB
        _ = B := Real.sqrt_sq hB
    have h2 : Real.sqrt b ≤ B := by
      calc Real.sqrt b ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hbB
        _ = B := Real.sqrt_sq hB
    have hrew : a - b = (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) := by
      nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb]
    rw [hrew, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    calc |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b)
        ≤ δ_Q * (2 * B) := mul_le_mul h (by linarith) (by positivity) hδ
      _ = 2 * B * δ_Q := by ring
  have hd00 : |M₁ 2 2 * M₁ 0 0 - M₂ 2 2 * M₂ 0 0| ≤ 2 * C_max * δ_Q :=
    hsq_diff (by nlinarith only [hM1_22.1, hM1_00.1, hc_min])
      (by nlinarith only [hM2_22.1, hM2_00.1, hc_min])
      (by nlinarith only [hM1_22.1, hM1_22.2, hM1_00.1, hM1_00.2, hc_min])
      (by nlinarith only [hM2_22.1, hM2_22.2, hM2_00.1, hM2_00.2, hc_min]) hC_pos.le h00
  have hd11 : |M₁ 2 2 * M₁ 1 1 - M₂ 2 2 * M₂ 1 1| ≤ 2 * C_max * δ_Q :=
    hsq_diff (by nlinarith only [hM1_22.1, hM1_11.1, hc_min])
      (by nlinarith only [hM2_22.1, hM2_11.1, hc_min])
      (by nlinarith only [hM1_22.1, hM1_22.2, hM1_11.1, hM1_11.2, hc_min])
      (by nlinarith only [hM2_22.1, hM2_22.2, hM2_11.1, hM2_11.2, hc_min]) hC_pos.le h11
  have hd_sum : |M₁ 2 2 * (M₁ 0 0 + 2 * M₁ 0 1 + M₁ 1 1) -
      M₂ 2 2 * (M₂ 0 0 + 2 * M₂ 0 1 + M₂ 1 1)| ≤ 4 * C_max * δ_Q := by
    have h4 := hsq_diff (mul_nonneg (by linarith [hM1_22.1]) hQ1_01.1)
      (mul_nonneg (by linarith [hM2_22.1]) hQ2_01.1)
      (by nlinarith only [hM1_22.1, hM1_22.2, hQ1_01.1, hQ1_01.2, hc_min, hC_pos])
      (by nlinarith only [hM2_22.1, hM2_22.2, hQ2_01.1, hQ2_01.2, hc_min, hC_pos])
      (by positivity : 0 ≤ 2 * C_max) h01
    linarith
  have hd01 : |M₁ 2 2 * M₁ 0 1 - M₂ 2 2 * M₂ 0 1| ≤ 4 * C_max * δ_Q := by
    have hrew : 2 * (M₁ 2 2 * M₁ 0 1 - M₂ 2 2 * M₂ 0 1) =
        (M₁ 2 2 * (M₁ 0 0 + 2 * M₁ 0 1 + M₁ 1 1) - M₂ 2 2 * (M₂ 0 0 + 2 * M₂ 0 1 + M₂ 1 1)) -
        (M₁ 2 2 * M₁ 0 0 - M₂ 2 2 * M₂ 0 0) - (M₁ 2 2 * M₁ 1 1 - M₂ 2 2 * M₂ 1 1) := by ring
    have h2 : |2 * (M₁ 2 2 * M₁ 0 1 - M₂ 2 2 * M₂ 0 1)| ≤ 8 * C_max * δ_Q := by
      rw [hrew]
      refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    linarith
  -- Step 2: |M₁ 2 2 - M₂ 2 2| ≤ (6 C_max³ / c_min) δ_Q via det = 1 identity
  have hd22_sq : |M₁ 2 2 ^ 2 - M₂ 2 2 ^ 2| ≤ 12 * C_max ^ 3 * δ_Q := by
    set p₁ := M₁ 2 2 * M₁ 0 0; set q₁ := M₁ 2 2 * M₁ 1 1; set r₁ := M₁ 2 2 * M₁ 0 1
    set p₂ := M₂ 2 2 * M₂ 0 0; set q₂ := M₂ 2 2 * M₂ 1 1; set r₂ := M₂ 2 2 * M₂ 0 1
    have hdet1 : M₁ 2 2 ^ 2 = p₁ * q₁ - r₁ ^ 2 := by
      dsimp only [p₁, q₁, r₁]
      linear_combination -(M₁ 2 2 ^ 2) * hBNG₁.2.2
    have hdet2 : M₂ 2 2 ^ 2 = p₂ * q₂ - r₂ ^ 2 := by
      dsimp only [p₂, q₂, r₂]
      linear_combination -(M₂ 2 2 ^ 2) * hBNG₂.2.2
    have hsplit : M₁ 2 2 ^ 2 - M₂ 2 2 ^ 2 =
        (p₁ - p₂) * q₁ + p₂ * (q₁ - q₂) - (r₁ - r₂) * (r₁ + r₂) := by
      rw [hdet1, hdet2]; ring
    have hq1_b : |q₁| ≤ C_max ^ 2 := by
      dsimp only [q₁]; rw [abs_mul]
      exact (mul_le_mul (hM₁_b 2 2) (hM₁_b 1 1) (abs_nonneg _) hC_pos.le).trans_eq (by ring)
    have hp2_b : |p₂| ≤ C_max ^ 2 := by
      dsimp only [p₂]; rw [abs_mul]
      exact (mul_le_mul (hM₂_b 2 2) (hM₂_b 0 0) (abs_nonneg _) hC_pos.le).trans_eq (by ring)
    have hr1_b : |r₁| ≤ C_max ^ 2 := by
      dsimp only [r₁]; rw [abs_mul]
      exact (mul_le_mul (hM₁_b 2 2) (hM₁_b 0 1) (abs_nonneg _) hC_pos.le).trans_eq (by ring)
    have hr2_b : |r₂| ≤ C_max ^ 2 := by
      dsimp only [r₂]; rw [abs_mul]
      exact (mul_le_mul (hM₂_b 2 2) (hM₂_b 0 1) (abs_nonneg _) hC_pos.le).trans_eq (by ring)
    have ht1 : |(p₁ - p₂) * q₁| ≤ 2 * C_max ^ 3 * δ_Q := by
      rw [abs_mul]
      exact (mul_le_mul hd00 hq1_b (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht2 : |p₂ * (q₁ - q₂)| ≤ 2 * C_max ^ 3 * δ_Q := by
      rw [abs_mul]
      exact (mul_le_mul hp2_b hd11 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have ht3 : |(r₁ - r₂) * (r₁ + r₂)| ≤ 8 * C_max ^ 3 * δ_Q := by
      rw [abs_mul]
      have hr12 : |r₁ + r₂| ≤ 2 * C_max ^ 2 :=
        (abs_add_le r₁ r₂).trans (by linarith)
      exact (mul_le_mul hd01 hr12 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rw [hsplit]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith
  have hd22 : |M₁ 2 2 - M₂ 2 2| ≤ (6 * C_max ^ 3 / c_min) * δ_Q := by
    have hfac : |M₁ 2 2 - M₂ 2 2| * (M₁ 2 2 + M₂ 2 2) = |M₁ 2 2 ^ 2 - M₂ 2 2 ^ 2| := by
      rw [← abs_of_pos (by linarith [hM1_22.1, hM2_22.1] : 0 < M₁ 2 2 + M₂ 2 2), ← abs_mul]
      congr 1; ring
    have h2cm : 2 * c_min * |M₁ 2 2 - M₂ 2 2| ≤ 12 * C_max ^ 3 * δ_Q := by
      calc 2 * c_min * |M₁ 2 2 - M₂ 2 2|
          ≤ (M₁ 2 2 + M₂ 2 2) * |M₁ 2 2 - M₂ 2 2| :=
            mul_le_mul_of_nonneg_right (by linarith [hM1_22.1, hM2_22.1]) (abs_nonneg _)
        _ = |M₁ 2 2 ^ 2 - M₂ 2 2 ^ 2| := by rw [mul_comm, hfac]
        _ ≤ 12 * C_max ^ 3 * δ_Q := hd22_sq
    rw [show (6 * C_max ^ 3 / c_min) * δ_Q = (12 * C_max ^ 3 * δ_Q) / (2 * c_min) by
      field_simp [hc_min.ne']; ring, le_div_iff₀ (by positivity)]
    linarith
  have htan : ∀ {a b : Fin 3}, |M₁ 2 2 * M₁ a b - M₂ 2 2 * M₂ a b| ≤ 4 * C_max * δ_Q →
      |M₁ a b - M₂ a b| ≤ anisoBdryInvConst c_min C_max * δ_Q := fun {a b} hab => by
    have hrew : M₁ 2 2 * (M₁ a b - M₂ a b) =
        (M₁ 2 2 * M₁ a b - M₂ 2 2 * M₂ a b) - (M₁ 2 2 - M₂ 2 2) * M₂ a b := by ring
    have h1 : c_min * |M₁ a b - M₂ a b| ≤
        4 * C_max * δ_Q + (6 * C_max ^ 3 / c_min) * δ_Q * C_max := by
      calc c_min * |M₁ a b - M₂ a b|
          ≤ M₁ 2 2 * |M₁ a b - M₂ a b| :=
            mul_le_mul_of_nonneg_right hM1_22.1 (abs_nonneg _)
        _ = |M₁ 2 2 * (M₁ a b - M₂ a b)| := by
            rw [abs_mul, abs_of_pos (lt_of_lt_of_le hc_min hM1_22.1)]
        _ ≤ |M₁ 2 2 * M₁ a b - M₂ 2 2 * M₂ a b| + |M₁ 2 2 - M₂ 2 2| * |M₂ a b| := by
            rw [hrew]; exact (abs_sub _ _).trans (by rw [abs_mul])
        _ ≤ 4 * C_max * δ_Q + (6 * C_max ^ 3 / c_min) * δ_Q * C_max :=
            add_le_add hab (mul_le_mul hd22 (hM₂_b a b) (abs_nonneg _) (by positivity))
    unfold anisoBdryInvConst
    have hrhs : (4 * C_max * c_min + 6 * C_max ^ 4) / c_min ^ 2 * δ_Q =
        (4 * C_max * δ_Q + (6 * C_max ^ 3 / c_min) * δ_Q * C_max) / c_min := by
      field_simp [hc_min.ne']
    rw [hrhs, le_div_iff₀ hc_min]; linarith
  have he00 := htan (hd00.trans (by nlinarith only [hC_pos, hδ]))
  have he11 := htan (hd11.trans (by nlinarith only [hC_pos, hδ]))
  have he01 := htan hd01
  have he22 : |M₁ 2 2 - M₂ 2 2| ≤ anisoBdryInvConst c_min C_max * δ_Q := by
    have hleC : 6 * C_max ^ 3 / c_min ≤ anisoBdryInvConst c_min C_max := by
      unfold anisoBdryInvConst
      rw [div_le_div_iff₀ hc_min (by positivity)]
      have h1 : 6 * C_max ^ 3 * c_min ^ 2 ≤ 6 * C_max ^ 4 * c_min := by
        have hC3 : 0 ≤ 6 * C_max ^ 3 * c_min := by positivity
        nlinarith only [hcC, hC3]
      have h2 : 0 ≤ 4 * C_max * c_min * c_min := by positivity
      linarith
    exact hd22.trans (mul_le_mul_of_nonneg_right hleC hδ)
  have hsym1 : ∀ i j : Fin 3, M₁ j i = M₁ i j := fun i j => by
    have := congrFun (congrFun hSym₁ i) j; simpa [Matrix.transpose_apply] using this
  have hsym2 : ∀ i j : Fin 3, M₂ j i = M₂ i j := fun i j => by
    have := congrFun (congrFun hSym₂ i) j; simpa [Matrix.transpose_apply] using this
  have hnn : 0 ≤ anisoBdryInvConst c_min C_max * δ_Q := by unfold anisoBdryInvConst; positivity
  intro i j
  match i, j with
  | 0, 0 => exact he00
  | 0, 1 => exact he01
  | 0, 2 => rw [hBNG₁.1, hBNG₂.1, sub_self, abs_zero]; exact hnn
  | 1, 0 => rw [hsym1 0 1, hsym2 0 1]; exact he01
  | 1, 1 => exact he11
  | 1, 2 => rw [hBNG₁.2.1, hBNG₂.2.1, sub_self, abs_zero]; exact hnn
  | 2, 0 => rw [hsym1 0 2, hsym2 0 2, hBNG₁.1, hBNG₂.1, sub_self, abs_zero]; exact hnn
  | 2, 1 => rw [hsym1 1 2, hsym2 1 2, hBNG₁.2.1, hBNG₂.2.1, sub_self, abs_zero]; exact hnn
  | 2, 2 => exact he22

/-- **Zero-Smoothness `C^{0,α}` 3D Anisotropic Lipschitz Boundary Stability (`H^{1/2} → H^{-1/2}`
DtN norm):**
for ANY two continuous uniformly elliptic `C^{0,α}` conductivities `A₁, A₂` in boundary normal
gauge at `p₀ = (x₀, -L/2)`, if the weak Dirichlet energy pair discrepancy on
`(roughWkbCosBdry, roughWkbSinBdry)` is at most `ε ≥ 0` across all small scales `s > 0` for the
three tangential directions `ξ ∈ {e₂ 0, e₂ 1, e₂ 0 + e₂ 1}`, then EVERY entry satisfies the sharp
explicit Lipschitz bound
`|A₁ p₀ i j - A₂ p₀ i j| ≤ (anisoBdryInvConst c_min C_max / roughTanMass) * ε`. -/
theorem rough_holder_aniso_bdry_lipschitz_stability_3D {L α c_min C_max L_A ε : ℝ}
    (hL : 0 < L) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc_min : 0 < c_min) (hLA : 0 ≤ L_A) (hε : 0 ≤ ε)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hBNG₁ : A₁ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₁ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₁ (pt3 x₀ (-L / 2)) 0 0 * A₁ (pt3 x₀ (-L / 2)) 1 1 -
        A₁ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hBNG₂ : A₂ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₂ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₂ (pt3 x₀ (-L / 2)) 0 0 * A₂ (pt3 x₀ (-L / 2)) 1 1 -
        A₂ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hA₁_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₁ x i j - A₁ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hA₂_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₂ x i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hDtN_eps : ∀ (ξ : R2) (s : ℝ), ξ ≠ 0 → 0 < s → s ≤ 1 →
      |x₀ 0| + s < L / 2 → |x₀ 1| + s < L / 2 →
      ∃ u₁c u₁s u₂c u₂s : R3 → ℝ,
        ContDiff ℝ 2 u₁c ∧ ContDiff ℝ 2 u₁s ∧ ContDiff ℝ 2 u₂c ∧ ContDiff ℝ 2 u₂s ∧
        IsWeakAnisoHarmonic L A₁ u₁c ∧ IsWeakAnisoHarmonic L A₁ u₁s ∧
        IsWeakAnisoHarmonic L A₂ u₂c ∧ IsWeakAnisoHarmonic L A₂ u₂s ∧
        HasSameBdryTraceR L u₁c (roughWkbCosBdry L (L / 2) x₀ ξ s) ∧
        HasSameBdryTraceR L u₁s (roughWkbSinBdry L (L / 2) x₀ ξ s) ∧
        HasSameBdryTraceR L u₂c (roughWkbCosBdry L (L / 2) x₀ ξ s) ∧
        HasSameBdryTraceR L u₂s (roughWkbSinBdry L (L / 2) x₀ ξ s) ∧
        |(anisoWeakBilin L A₁ u₁c u₁c + anisoWeakBilin L A₁ u₁s u₁s) -
          (anisoWeakBilin L A₂ u₂c u₂c + anisoWeakBilin L A₂ u₂s u₂s)| ≤ ε) :
    ∀ i j : Fin 3,
      |A₁ (pt3 x₀ (-L / 2)) i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤
        (anisoBdryInvConst c_min C_max / roughTanMass) * ε := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  have h22_pos : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A → 0 < A p₀ 2 2 := fun hE => by
    have h := ((hE p₀).2 ![0, 0, 1]).1
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h; linarith
  have hA1_22 : 0 < A₁ p₀ 2 2 := h22_pos hE₁
  have hA2_22 : 0 < A₂ p₀ 2 2 := h22_pos hE₂
  have hdir : ∀ ξ : R2, ξ ≠ 0 →
      let Q₁ := A₁ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₁ p₀ 0 1 * ξ 0 * ξ 1 + A₁ p₀ 1 1 * ξ 1 ^ 2
      let Q₂ := A₂ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₂ p₀ 0 1 * ξ 0 * ξ 1 + A₂ p₀ 1 1 * ξ 1 ^ 2
      |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| ≤ ε / roughTanMass := by
    intro ξ hξ Q₁ Q₂
    have hξ2_pos : 0 < ξ 0 ^ 2 + ξ 1 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : ξ 0 = 0 := by nlinarith only [hle, sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      have h1 : ξ 1 = 0 := by nlinarith only [hle, sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      exact hξ (by ext k; match k with | 0 => exact h0 | 1 => exact h1)
    have hQ_pos : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A →
        0 < A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 := fun {A} hE => by
      have hsym : A p₀ 1 0 = A p₀ 0 1 := by
        have := congrFun (congrFun (hE p₀).1 0) 1; simpa [Matrix.transpose_apply] using this
      have h : c_min * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤
          A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 := by
        have h0 := ((hE p₀).2 ![ξ 0, ξ 1, 0]).1
        have h1 : (∑ i : Fin 3, (![ξ 0, ξ 1, 0] : Fin 3 → ℝ) i ^ 2) = ξ 0 ^ 2 + ξ 1 ^ 2 := by
          simp [Fin.sum_univ_three]
        have h2 : dotProduct ![ξ 0, ξ 1, 0] ((A p₀).mulVec ![ξ 0, ξ 1, 0]) =
            A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hsym]; ring
        rwa [h1, h2] at h0
      have hcm : 0 < c_min * (ξ 0 ^ 2 + ξ 1 ^ 2) := mul_pos hc_min hξ2_pos
      linarith
    have hQ1 : 0 < Q₁ := hQ_pos hE₁
    have hQ2 : 0 < Q₂ := hQ_pos hE₂
    set r₀ : ℝ := L / 2
    have hr₀ : 0 < r₀ := by positivity
    have hr₀L : r₀ < L := by dsimp only [r₀]; linarith
    set ρ₁ : ℝ := Real.sqrt (Q₁ / A₁ p₀ 2 2)
    set ρ₂ : ℝ := Real.sqrt (Q₂ / A₂ p₀ 2 2)
    have hρ₁ : 0 < ρ₁ := Real.sqrt_pos.mpr (div_pos hQ1 hA1_22)
    have hρ₂ : 0 < ρ₂ := Real.sqrt_pos.mpr (div_pos hQ2 hA2_22)
    have heik₁ : A₁ p₀ 2 2 * ρ₁ ^ 2 = Q₁ := by
      dsimp only [ρ₁]; rw [Real.sq_sqrt (div_nonneg hQ1.le hA1_22.le), mul_div_cancel₀ _ hA1_22.ne']
    have heik₂ : A₂ p₀ 2 2 * ρ₂ ^ 2 = Q₂ := by
      dsimp only [ρ₂]; rw [Real.sq_sqrt (div_nonneg hQ2.le hA2_22.le), mul_div_cancel₀ _ hA2_22.ne']
    set s_max : ℝ := min 1 (min ((L / 2 - |x₀ 0|) / 2) ((L / 2 - |x₀ 1|) / 2))
    have hs_max : 0 < s_max := lt_min zero_lt_one (lt_min
      (by dsimp only [r₀] at hx0; linarith) (by dsimp only [r₀] at hx1; linarith))
    set C_tot : ℝ := roughBdryAsympC L r₀ c_min C_max L_A ρ₁ ‖ξ‖ +
      roughBdryAsympC L r₀ c_min C_max L_A ρ₂ ‖ξ‖
    have hdiff_le : ∀ s, 0 < s → s ≤ s_max →
        roughTanMass * |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| ≤
          ε + C_tot * (s ^ α + s) := fun s hs hsm => by
      have hs1 : s ≤ 1 := hsm.trans (min_le_left _ _)
      have hsx0 : |x₀ 0| + s < L / 2 := by
        have h1 : s ≤ (L / 2 - |x₀ 0|) / 2 := hsm.trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      have hsx1 : |x₀ 1| + s < L / 2 := by
        have h1 : s ≤ (L / 2 - |x₀ 1|) / 2 :=
          hsm.trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith
      obtain ⟨u₁c, u₁s, u₂c, u₂s, h1c, h1s, h2c, h2s, hh1c, hh1s, hh2c, hh2s,
        ht1c, ht1s, ht2c, ht2s, hdtn⟩ := hDtN_eps ξ s hξ hs hs1 hsx0 hsx1
      have ha1 := rough_holder_aniso_bdry_energy_asymp_3D hL hr₀ hr₀L hs hs1 hα0 hα1 hc_min hLA
        hA₁_cont hE₁ hsx0 hsx1 ⟨hBNG₁.1, hBNG₁.2.1⟩ hA₁_hol hρ₁ heik₁ h1c h1s hh1c hh1s ht1c ht1s
      have ha2 := rough_holder_aniso_bdry_energy_asymp_3D hL hr₀ hr₀L hs hs1 hα0 hα1 hc_min hLA
        hA₂_cont hE₂ hsx0 hsx1 ⟨hBNG₂.1, hBNG₂.2.1⟩ hA₂_hol hρ₂ heik₂ h2c h2s hh2c hh2s ht2c ht2s
      have hrew : roughTanMass * (Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)) =
          ((anisoWeakBilin L A₁ u₁c u₁c + anisoWeakBilin L A₁ u₁s u₁s) -
            (anisoWeakBilin L A₂ u₂c u₂c + anisoWeakBilin L A₂ u₂s u₂s)) -
          (anisoWeakBilin L A₁ u₁c u₁c + anisoWeakBilin L A₁ u₁s u₁s -
            roughTanMass * Real.sqrt (A₁ p₀ 2 2 * Q₁)) +
          (anisoWeakBilin L A₂ u₂c u₂c + anisoWeakBilin L A₂ u₂s u₂s -
            roughTanMass * Real.sqrt (A₂ p₀ 2 2 * Q₂)) := by ring
      rw [← abs_of_pos roughTanMass_pos, ← abs_mul, hrew]
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      dsimp only [C_tot]; linarith [ha1, ha2, hdtn]
    rw [le_div_iff₀ roughTanMass_pos, mul_comm]
    by_contra hgt; push Not at hgt
    set gap : ℝ := roughTanMass * |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| - ε
    have hgap : 0 < gap := sub_pos.mpr hgt
    set M_pos : ℝ := max C_tot 1
    have hM_pos : 0 < M_pos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set η : ℝ := gap / (4 * M_pos)
    have hη : 0 < η := by positivity
    set s : ℝ := min s_max (min η (η ^ (1 / α)))
    have hs : 0 < s := lt_min hs_max (lt_min hη (Real.rpow_pos_of_pos hη _))
    have hs_η : s ≤ η := (min_le_right _ _).trans (min_le_left _ _)
    have hs_α : s ^ α ≤ η := by
      have h1 : s ≤ η ^ (1 / α) := (min_le_right _ _).trans (min_le_right _ _)
      calc s ^ α ≤ (η ^ (1 / α)) ^ α := Real.rpow_le_rpow hs.le h1 hα0.le
        _ = η ^ ((1 / α) * α) := (Real.rpow_mul hη.le _ _).symm
        _ = η ^ (1 : ℝ) := by rw [one_div_mul_cancel hα0.ne']
        _ = η := Real.rpow_one η
    have hbd := hdiff_le s hs (min_le_left _ _)
    have hbad : C_tot * (s ^ α + s) ≤ M_pos * (2 * η) :=
      mul_le_mul (le_max_left _ _) (by linarith) (by positivity) hM_pos.le
    have h2η : M_pos * (2 * η) = gap / 2 := by dsimp only [η]; field_simp [hM_pos.ne']; ring
    linarith
  have he0_ne : e2 0 ≠ 0 := fun h => by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [e2] at this
  have he1_ne : e2 1 ≠ 0 := fun h => by
    have := congrFun (congrArg WithLp.ofLp h) 1; simp [e2] at this
  have he01_ne : e2 0 + e2 1 ≠ 0 := fun h => by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [e2] at this
  have h00 : |Real.sqrt (A₁ p₀ 2 2 * A₁ p₀ 0 0) - Real.sqrt (A₂ p₀ 2 2 * A₂ p₀ 0 0)| ≤
      ε / roughTanMass := by simpa [e2] using hdir (e2 0) he0_ne
  have h11 : |Real.sqrt (A₁ p₀ 2 2 * A₁ p₀ 1 1) - Real.sqrt (A₂ p₀ 2 2 * A₂ p₀ 1 1)| ≤
      ε / roughTanMass := by simpa [e2] using hdir (e2 1) he1_ne
  have h01 : |Real.sqrt (A₁ p₀ 2 2 * (A₁ p₀ 0 0 + 2 * A₁ p₀ 0 1 + A₁ p₀ 1 1)) -
      Real.sqrt (A₂ p₀ 2 2 * (A₂ p₀ 0 0 + 2 * A₂ p₀ 0 1 + A₂ p₀ 1 1))| ≤ ε / roughTanMass := by
    simpa [e2] using hdir (e2 0 + e2 1) he01_ne
  have hinv := aniso_bdry_normal_gauge_inversion_stability_3D hc_min
    (div_nonneg hε roughTanMass_pos.le) (hE₁ p₀).1 (hE₂ p₀).1 (hE₁ p₀).2 (hE₂ p₀).2
    hBNG₁ hBNG₂ h00 h11 h01
  intro i j
  calc |A₁ p₀ i j - A₂ p₀ i j| ≤ anisoBdryInvConst c_min C_max * (ε / roughTanMass) := hinv i j
    _ = (anisoBdryInvConst c_min C_max / roughTanMass) * ε := by ring

/-- Uniform `A`-independent upper bound on `roughBdryAsympC L r₀ c_min C_max L_A ρ ‖ξ‖` across
`ξ ∈ {e₂ 0, e₂ 1, e₂ 0 + e₂ 1}` and `ρ ∈ [√(c_min / C_max), √(2 C_max / c_min)]`. -/
noncomputable def roughBdryUniformC (L r₀ c_min C_max L_A : ℝ) : ℝ :=
  let ρ_lo := Real.sqrt (c_min / C_max)
  let ρ_hi := Real.sqrt (2 * C_max / c_min)
  let G := roughGradSupC r₀ ρ_hi (Real.sqrt 2)
  let C_const := roughTanMass * C_max / (2 * r₀) +
    4 * C_max * (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 / ρ_lo +
    192 * (35 / 32 : ℝ) ^ 4 * C_max * (20 / r₀ ^ 2 + 9 * ρ_hi / r₀ + 2 * ρ_hi ^ 2) /
      (ρ_lo ^ 4 * r₀ ^ 3)
  let C_he := 12 * G * (3 / ρ_lo + 1 / (2 * ρ_lo ^ 2))
  let C_hb := Real.sqrt (36 * G * (12 / ρ_lo + 1 / ρ_lo ^ 3))
  let C_pde := (Real.sqrt (2 / ρ_lo) / ρ_lo) * C_max * (150 + 60 * Real.sqrt 2) +
    (L / Real.sqrt 12) * (2 * Real.sqrt L) *
      (240 * C_max * (150 + 60 * Real.sqrt 2) / (ρ_lo ^ 4 * r₀ ^ 4) +
        96 * C_max * (105 / r₀ ^ 2 + 9 * ρ_hi / r₀) / (ρ_lo ^ 3 * r₀ ^ 3))
  C_const + C_he * L_A + (2 / c_min) * (C_hb * L_A + C_pde) ^ 2

private lemma roughBdryAsympC_le_uniform {L r₀ c_min C_max L_A ρ ξn : ℝ}
    (hL : 0 < L) (hr₀ : 0 < r₀) (hc_min : 0 < c_min) (hC : c_min ≤ C_max) (hLA : 0 ≤ L_A)
    (hξ0 : 0 ≤ ξn) (hξ : ξn ≤ Real.sqrt 2)
    (hρ_lo : Real.sqrt (c_min / C_max) ≤ ρ) (hρ_hi : ρ ≤ Real.sqrt (2 * C_max / c_min)) :
    roughBdryAsympC L r₀ c_min C_max L_A ρ ξn ≤ roughBdryUniformC L r₀ c_min C_max L_A := by
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min hC
  set ρ_lo := Real.sqrt (c_min / C_max)
  set ρ_hi := Real.sqrt (2 * C_max / c_min)
  have hρlo_pos : 0 < ρ_lo := Real.sqrt_pos.mpr (div_pos hc_min hC_pos)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hρlo_pos hρ_lo
  have hρhi_pos : 0 < ρ_hi := lt_of_lt_of_le hρ_pos hρ_hi
  have hG_le : roughGradSupC r₀ ρ ξn ≤ roughGradSupC r₀ ρ_hi (Real.sqrt 2) := by
    unfold roughGradSupC
    have h1 : ρ ^ 2 ≤ ρ_hi ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_hi 2
    have h2 : ξn ^ 2 ≤ (Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hξ0 hξ 2
    have h3 : 2 * (35 / (8 * r₀)) ^ 2 + 2 * ρ ^ 2 + ξn ^ 2 ≤
        2 * (35 / (8 * r₀)) ^ 2 + 2 * ρ_hi ^ 2 + (Real.sqrt 2) ^ 2 := by linarith
    have h4 : (105 / 16 : ℝ) ^ 2 * 2 + (35 / 32 : ℝ) ^ 2 *
        (2 * (35 / (8 * r₀)) ^ 2 + 2 * ρ ^ 2 + ξn ^ 2) ≤
        (105 / 16 : ℝ) ^ 2 * 2 + (35 / 32 : ℝ) ^ 2 *
        (2 * (35 / (8 * r₀)) ^ 2 + 2 * ρ_hi ^ 2 + (Real.sqrt 2) ^ 2) := by nlinarith only [h3]
    nlinarith only [h4]
  have hC_const : roughConstErrC r₀ C_max ρ ≤
      roughTanMass * C_max / (2 * r₀) +
        4 * C_max * (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 / ρ_lo +
        192 * (35 / 32 : ℝ) ^ 4 * C_max * (20 / r₀ ^ 2 + 9 * ρ_hi / r₀ + 2 * ρ_hi ^ 2) /
          (ρ_lo ^ 4 * r₀ ^ 3) := by
    unfold roughConstErrC
    have ht2 : 4 * C_max * (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 / ρ ≤
        4 * C_max * (105 / 16 : ℝ) ^ 2 * (35 / 32 : ℝ) ^ 2 / ρ_lo :=
      div_le_div_of_nonneg_left (by positivity) hρlo_pos hρ_lo
    have hnum : 20 / r₀ ^ 2 + 9 * ρ / r₀ + 2 * ρ ^ 2 ≤
        20 / r₀ ^ 2 + 9 * ρ_hi / r₀ + 2 * ρ_hi ^ 2 := by
      have h1 : 9 * ρ / r₀ ≤ 9 * ρ_hi / r₀ := div_le_div_of_nonneg_right (by linarith) hr₀.le
      have h2 : ρ ^ 2 ≤ ρ_hi ^ 2 := pow_le_pow_left₀ hρ_pos.le hρ_hi 2
      linarith
    have hden : ρ_lo ^ 4 * r₀ ^ 3 ≤ ρ ^ 4 * r₀ ^ 3 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρlo_pos.le hρ_lo 4) (by positivity)
    have ht3 : 192 * (35 / 32 : ℝ) ^ 4 * C_max * (20 / r₀ ^ 2 + 9 * ρ / r₀ + 2 * ρ ^ 2) /
          (ρ ^ 4 * r₀ ^ 3) ≤
        192 * (35 / 32 : ℝ) ^ 4 * C_max * (20 / r₀ ^ 2 + 9 * ρ_hi / r₀ + 2 * ρ_hi ^ 2) /
          (ρ_lo ^ 4 * r₀ ^ 3) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
        (by positivity) hden
    linarith
  have hC_he : roughHolderEnergyC r₀ ρ ξn ≤
      12 * roughGradSupC r₀ ρ_hi (Real.sqrt 2) * (3 / ρ_lo + 1 / (2 * ρ_lo ^ 2)) := by
    unfold roughHolderEnergyC
    have hf : 3 / ρ + 1 / (2 * ρ ^ 2) ≤ 3 / ρ_lo + 1 / (2 * ρ_lo ^ 2) :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) hρlo_pos hρ_lo)
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by have := pow_le_pow_left₀ hρlo_pos.le hρ_lo 2; linarith))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hG_le (by positivity)) hf (by positivity)
      (mul_nonneg (by positivity) (roughGradSupC_nonneg r₀ ρ_hi (Real.sqrt 2)))
  have hC_hb : roughHolderBilinC r₀ ρ ξn ≤
      Real.sqrt (36 * roughGradSupC r₀ ρ_hi (Real.sqrt 2) * (12 / ρ_lo + 1 / ρ_lo ^ 3)) := by
    unfold roughHolderBilinC
    apply Real.sqrt_le_sqrt
    have hf : 12 / ρ + 1 / ρ ^ 3 ≤ 12 / ρ_lo + 1 / ρ_lo ^ 3 :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) hρlo_pos hρ_lo)
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hρlo_pos.le hρ_lo 3))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hG_le (by positivity)) hf (by positivity)
      (mul_nonneg (by positivity) (roughGradSupC_nonneg r₀ ρ_hi (Real.sqrt 2)))
  have hC_pde : roughPdeHinvC L r₀ C_max ρ ξn ≤
      (Real.sqrt (2 / ρ_lo) / ρ_lo) * C_max * (150 + 60 * Real.sqrt 2) +
        (L / Real.sqrt 12) * (2 * Real.sqrt L) *
          (240 * C_max * (150 + 60 * Real.sqrt 2) / (ρ_lo ^ 4 * r₀ ^ 4) +
            96 * C_max * (105 / r₀ ^ 2 + 9 * ρ_hi / r₀) / (ρ_lo ^ 3 * r₀ ^ 3)) := by
    unfold roughPdeHinvC
    have hxi : 150 + 60 * ξn ≤ 150 + 60 * Real.sqrt 2 := by linarith
    have hs1 : Real.sqrt (2 / ρ) / ρ ≤ Real.sqrt (2 / ρ_lo) / ρ_lo :=
      div_le_div₀ (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hρlo_pos hρ_lo))
        hρlo_pos hρ_lo
    have ht1 : (Real.sqrt (2 / ρ) / ρ) * C_max * (150 + 60 * ξn) ≤
        (Real.sqrt (2 / ρ_lo) / ρ_lo) * C_max * (150 + 60 * Real.sqrt 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hs1 hC_pos.le) hxi (by positivity) (by positivity)
    have ht2a : 240 * C_max * (150 + 60 * ξn) / (ρ ^ 4 * r₀ ^ 4) ≤
        240 * C_max * (150 + 60 * Real.sqrt 2) / (ρ_lo ^ 4 * r₀ ^ 4) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hxi (by positivity)) (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρlo_pos.le hρ_lo 4) (by positivity))
    have ht2b : 96 * C_max * (105 / r₀ ^ 2 + 9 * ρ / r₀) / (ρ ^ 3 * r₀ ^ 3) ≤
        96 * C_max * (105 / r₀ ^ 2 + 9 * ρ_hi / r₀) / (ρ_lo ^ 3 * r₀ ^ 3) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hr₀.le)) (by positivity))
        (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρlo_pos.le hρ_lo 3) (by positivity))
    exact add_le_add ht1 (mul_le_mul_of_nonneg_left (add_le_add ht2a ht2b) (by positivity))
  unfold roughBdryAsympC roughBdryUniformC
  dsimp only
  have hsq : (roughHolderBilinC r₀ ρ ξn * L_A + roughPdeHinvC L r₀ C_max ρ ξn) ^ 2 ≤
      (Real.sqrt (36 * roughGradSupC r₀ ρ_hi (Real.sqrt 2) * (12 / ρ_lo + 1 / ρ_lo ^ 3)) * L_A +
        ((Real.sqrt (2 / ρ_lo) / ρ_lo) * C_max * (150 + 60 * Real.sqrt 2) +
          (L / Real.sqrt 12) * (2 * Real.sqrt L) *
            (240 * C_max * (150 + 60 * Real.sqrt 2) / (ρ_lo ^ 4 * r₀ ^ 4) +
              96 * C_max * (105 / r₀ ^ 2 + 9 * ρ_hi / r₀) / (ρ_lo ^ 3 * r₀ ^ 3)))) ^ 2 :=
    pow_le_pow_left₀
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hLA)
        (roughPdeHinvC_nonneg hL hr₀ hC_pos.le hρ_pos hξ0))
      (add_le_add (mul_le_mul_of_nonneg_right hC_hb hLA) hC_pde) 2
  exact add_le_add (add_le_add hC_const (mul_le_mul_of_nonneg_right hC_he hLA))
    (mul_le_mul_of_nonneg_left hsq (by positivity))

/-- **Zero-Smoothness `C^{0,α}` 3D Anisotropic Explicit Hölder Boundary Stability (`H¹(∂Q_L)`
DtN norm, `O(ε^{α / (α + 2)})`):**
when the boundary quadratic-form error scales with the `H¹(∂Q_L)` norm squared as `≤ ε / s²`
for `0 < s ≤ s_max` (`s_max := min 1 (min ((L/2 - |x₀ 0|)/2) ((L/2 - |x₀ 1|)/2))`), optimizing at
`s_opt := ε ^ (1 / (α + 2))` yields the explicit `A`-independent Hölder boundary stability bound:
`|A₁ p₀ i j - A₂ p₀ i j| ≤ (anisoBdryInvConst c_min C_max / roughTanMass) *
(1 + 4 * roughBdryUniformC L (L / 2) c_min C_max L_A) * ε ^ (α / (α + 2))`. -/
theorem rough_holder_aniso_bdry_holder_stability_3D {L α c_min C_max L_A ε : ℝ}
    (hL : 0 < L) (hα0 : 0 < α) (hα1 : α ≤ 1) (hc_min : 0 < c_min) (hLA : 0 ≤ L_A)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hε0 : 0 < ε)
    (hε_small : ε ≤ (min 1 (min ((L / 2 - |x₀ 0|) / 2) ((L / 2 - |x₀ 1|) / 2))) ^ (α + 2))
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hBNG₁ : A₁ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₁ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₁ (pt3 x₀ (-L / 2)) 0 0 * A₁ (pt3 x₀ (-L / 2)) 1 1 -
        A₁ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hBNG₂ : A₂ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₂ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
      A₂ (pt3 x₀ (-L / 2)) 0 0 * A₂ (pt3 x₀ (-L / 2)) 1 1 -
        A₂ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1)
    (hA₁_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₁ x i j - A₁ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hA₂_hol : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
      |A₂ x i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α)
    (hDtN_H1 : ∀ (ξ : R2) (s : ℝ), ξ ≠ 0 → 0 < s → s ≤ 1 →
      |x₀ 0| + s < L / 2 → |x₀ 1| + s < L / 2 →
      ∃ u₁c u₁s u₂c u₂s : R3 → ℝ,
        ContDiff ℝ 2 u₁c ∧ ContDiff ℝ 2 u₁s ∧ ContDiff ℝ 2 u₂c ∧ ContDiff ℝ 2 u₂s ∧
        IsWeakAnisoHarmonic L A₁ u₁c ∧ IsWeakAnisoHarmonic L A₁ u₁s ∧
        IsWeakAnisoHarmonic L A₂ u₂c ∧ IsWeakAnisoHarmonic L A₂ u₂s ∧
        HasSameBdryTraceR L u₁c (roughWkbCosBdry L (L / 2) x₀ ξ s) ∧
        HasSameBdryTraceR L u₁s (roughWkbSinBdry L (L / 2) x₀ ξ s) ∧
        HasSameBdryTraceR L u₂c (roughWkbCosBdry L (L / 2) x₀ ξ s) ∧
        HasSameBdryTraceR L u₂s (roughWkbSinBdry L (L / 2) x₀ ξ s) ∧
        |(anisoWeakBilin L A₁ u₁c u₁c + anisoWeakBilin L A₁ u₁s u₁s) -
          (anisoWeakBilin L A₂ u₂c u₂c + anisoWeakBilin L A₂ u₂s u₂s)| ≤ ε / s ^ 2) :
    ∀ i j : Fin 3,
      |A₁ (pt3 x₀ (-L / 2)) i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤
        (anisoBdryInvConst c_min C_max / roughTanMass) *
          (1 + 4 * roughBdryUniformC L (L / 2) c_min C_max L_A) * ε ^ (α / (α + 2)) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  have hcC : c_min ≤ C_max := (abs_entry_le_of_isAnisoElliptic hc_min hE₁).1
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min hcC
  set s_max : ℝ := min 1 (min ((L / 2 - |x₀ 0|) / 2) ((L / 2 - |x₀ 1|) / 2))
  have hs_max : 0 < s_max := lt_min zero_lt_one (lt_min (by linarith) (by linarith))
  set s : ℝ := ε ^ (1 / (α + 2))
  have ha2 : 0 < α + 2 := by linarith
  have hs : 0 < s := Real.rpow_pos_of_pos hε0 _
  have hsm : s ≤ s_max := by
    calc s = ε ^ (1 / (α + 2)) := rfl
      _ ≤ (s_max ^ (α + 2)) ^ (1 / (α + 2)) :=
          Real.rpow_le_rpow hε0.le hε_small (by positivity)
      _ = s_max ^ ((α + 2) * (1 / (α + 2))) := (Real.rpow_mul hs_max.le _ _).symm
      _ = s_max ^ (1 : ℝ) := by rw [mul_one_div_cancel ha2.ne']
      _ = s_max := Real.rpow_one _
  have hs1 : s ≤ 1 := hsm.trans (min_le_left _ _)
  have hsx0 : |x₀ 0| + s < L / 2 := by
    have := hsm.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hsx1 : |x₀ 1| + s < L / 2 := by
    have := hsm.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hs_α : s ^ α = ε ^ (α / (α + 2)) := by
    dsimp only [s]; rw [← Real.rpow_mul hε0.le]; congr 1; ring
  have hs_le_α : s ≤ s ^ α := by
    conv_lhs => rw [← Real.rpow_one s]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs1 hα1
  have hε_s2 : ε / s ^ 2 = ε ^ (α / (α + 2)) := by
    dsimp only [s]
    rw [← Real.rpow_natCast (ε ^ (1 / (α + 2))) 2, ← Real.rpow_mul hε0.le]
    conv_lhs => arg 1; rw [show (ε : ℝ) = ε ^ (1 : ℝ) from (Real.rpow_one ε).symm]
    rw [← Real.rpow_sub hε0]
    congr 1; push_cast; field_simp [ha2.ne']; ring
  set C_U : ℝ := roughBdryUniformC L (L / 2) c_min C_max L_A
  set δ_Q : ℝ := ((1 + 4 * C_U) * ε ^ (α / (α + 2))) / roughTanMass
  have h22_bd : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A →
      c_min ≤ A p₀ 2 2 ∧ A p₀ 2 2 ≤ C_max := fun hE => by
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using (hE p₀).2 ![0, 0, 1]
  have hdir : ∀ ξ : R2, 1 ≤ ‖ξ‖ → ‖ξ‖ ≤ Real.sqrt 2 →
      let Q₁ := A₁ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₁ p₀ 0 1 * ξ 0 * ξ 1 + A₁ p₀ 1 1 * ξ 1 ^ 2
      let Q₂ := A₂ p₀ 0 0 * ξ 0 ^ 2 + 2 * A₂ p₀ 0 1 * ξ 0 * ξ 1 + A₂ p₀ 1 1 * ξ 1 ^ 2
      |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| ≤ δ_Q := by
    intro ξ hξ1 hξ2 Q₁ Q₂
    have hξ : ξ ≠ 0 := fun h => by rw [h, norm_zero] at hξ1; linarith
    have hξsq : ξ 0 ^ 2 + ξ 1 ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hQ_bd : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c_min C_max A →
        c_min ≤ A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 ∧
        A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 ≤ 2 * C_max :=
      fun {A} hE => by
        have hsym : A p₀ 1 0 = A p₀ 0 1 := by
          have := congrFun (congrFun (hE p₀).1 0) 1; simpa [Matrix.transpose_apply] using this
        have h : c_min * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤
            A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 ∧
            A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 ≤
              C_max * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
          have h0 := (hE p₀).2 ![ξ 0, ξ 1, 0]
          have h1 : (∑ i : Fin 3, (![ξ 0, ξ 1, 0] : Fin 3 → ℝ) i ^ 2) = ξ 0 ^ 2 + ξ 1 ^ 2 := by
            simp [Fin.sum_univ_three]
          have h2 : dotProduct ![ξ 0, ξ 1, 0] ((A p₀).mulVec ![ξ 0, ξ 1, 0]) =
              A p₀ 0 0 * ξ 0 ^ 2 + 2 * A p₀ 0 1 * ξ 0 * ξ 1 + A p₀ 1 1 * ξ 1 ^ 2 := by
            simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hsym]; ring
          rwa [h1, h2] at h0
        have h1 : 1 ≤ ξ 0 ^ 2 + ξ 1 ^ 2 := by
          rw [hξsq]; exact (one_pow 2).symm.le.trans (pow_le_pow_left₀ zero_le_one hξ1 2)
        have h2 : ξ 0 ^ 2 + ξ 1 ^ 2 ≤ 2 := by
          rw [hξsq]
          exact (pow_le_pow_left₀ (norm_nonneg _) hξ2 2).trans_eq (Real.sq_sqrt (by norm_num))
        exact ⟨by nlinarith only [h.1, h1, hc_min], by nlinarith only [h.2, h2, hC_pos]⟩
    have hQ1 := hQ_bd hE₁; have hQ2 := hQ_bd hE₂
    have hA1_22 := h22_bd hE₁; have hA2_22 := h22_bd hE₂
    set ρ₁ := Real.sqrt (Q₁ / A₁ p₀ 2 2); set ρ₂ := Real.sqrt (Q₂ / A₂ p₀ 2 2)
    have hρ₁_lo : Real.sqrt (c_min / C_max) ≤ ρ₁ := Real.sqrt_le_sqrt
      (div_le_div₀ (hc_min.le.trans hQ1.1) hQ1.1 (lt_of_lt_of_le hc_min hA1_22.1) hA1_22.2)
    have hρ₁_hi : ρ₁ ≤ Real.sqrt (2 * C_max / c_min) := Real.sqrt_le_sqrt
      (div_le_div₀ (by positivity) hQ1.2 hc_min hA1_22.1)
    have hρ₂_lo : Real.sqrt (c_min / C_max) ≤ ρ₂ := Real.sqrt_le_sqrt
      (div_le_div₀ (hc_min.le.trans hQ2.1) hQ2.1 (lt_of_lt_of_le hc_min hA2_22.1) hA2_22.2)
    have hρ₂_hi : ρ₂ ≤ Real.sqrt (2 * C_max / c_min) := Real.sqrt_le_sqrt
      (div_le_div₀ (by positivity) hQ2.2 hc_min hA2_22.1)
    have hρ₁ : 0 < ρ₁ := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hc_min hC_pos)) hρ₁_lo
    have hρ₂ : 0 < ρ₂ := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hc_min hC_pos)) hρ₂_lo
    have heik₁ : A₁ p₀ 2 2 * ρ₁ ^ 2 = Q₁ := by
      dsimp only [ρ₁]
      rw [Real.sq_sqrt (div_nonneg (by linarith [hQ1.1]) (by linarith [hA1_22.1])),
        mul_div_cancel₀ _ (by linarith [hA1_22.1] : A₁ p₀ 2 2 ≠ 0)]
    have heik₂ : A₂ p₀ 2 2 * ρ₂ ^ 2 = Q₂ := by
      dsimp only [ρ₂]
      rw [Real.sq_sqrt (div_nonneg (by linarith [hQ2.1]) (by linarith [hA2_22.1])),
        mul_div_cancel₀ _ (by linarith [hA2_22.1] : A₂ p₀ 2 2 ≠ 0)]
    obtain ⟨u₁c, u₁s, u₂c, u₂s, h1c, h1s, h2c, h2s, hh1c, hh1s, hh2c, hh2s,
      ht1c, ht1s, ht2c, ht2s, hdtn⟩ := hDtN_H1 ξ s hξ hs hs1 hsx0 hsx1
    have ha1 := rough_holder_aniso_bdry_energy_asymp_3D hL (by positivity) (by linarith) hs hs1
      hα0 hα1 hc_min hLA hA₁_cont hE₁ hsx0 hsx1 ⟨hBNG₁.1, hBNG₁.2.1⟩ hA₁_hol hρ₁ heik₁
      h1c h1s hh1c hh1s ht1c ht1s
    have ha2 := rough_holder_aniso_bdry_energy_asymp_3D hL (by positivity) (by linarith) hs hs1
      hα0 hα1 hc_min hLA hA₂_cont hE₂ hsx0 hsx1 ⟨hBNG₂.1, hBNG₂.2.1⟩ hA₂_hol hρ₂ heik₂
      h2c h2s hh2c hh2s ht2c ht2s
    have hC1 : roughBdryAsympC L (L / 2) c_min C_max L_A ρ₁ ‖ξ‖ ≤ C_U :=
      roughBdryAsympC_le_uniform hL (by positivity) hc_min hcC hLA (norm_nonneg _) hξ2 hρ₁_lo hρ₁_hi
    have hC2 : roughBdryAsympC L (L / 2) c_min C_max L_A ρ₂ ‖ξ‖ ≤ C_U :=
      roughBdryAsympC_le_uniform hL (by positivity) hc_min hcC hLA (norm_nonneg _) hξ2 hρ₂_lo hρ₂_hi
    have hrew : roughTanMass * (Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)) =
        ((anisoWeakBilin L A₁ u₁c u₁c + anisoWeakBilin L A₁ u₁s u₁s) -
          (anisoWeakBilin L A₂ u₂c u₂c + anisoWeakBilin L A₂ u₂s u₂s)) -
        (anisoWeakBilin L A₁ u₁c u₁c + anisoWeakBilin L A₁ u₁s u₁s -
          roughTanMass * Real.sqrt (A₁ p₀ 2 2 * Q₁)) +
        (anisoWeakBilin L A₂ u₂c u₂c + anisoWeakBilin L A₂ u₂s u₂s -
          roughTanMass * Real.sqrt (A₂ p₀ 2 2 * Q₂)) := by ring
    have hmain : roughTanMass * |Real.sqrt (A₁ p₀ 2 2 * Q₁) - Real.sqrt (A₂ p₀ 2 2 * Q₂)| ≤
        (1 + 4 * C_U) * ε ^ (α / (α + 2)) := by
      rw [← abs_of_pos roughTanMass_pos, ← abs_mul, hrew]
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      have hss : s ^ α + s ≤ 2 * ε ^ (α / (α + 2)) := by linarith [hs_α, hs_le_α]
      have hCU_nn : 0 ≤ C_U :=
        (add_nonneg (add_nonneg (roughConstErrC_nonneg (by positivity) hC_pos.le hρ₁)
          (mul_nonneg (by
            unfold roughHolderEnergyC
            have := roughGradSupC_nonneg (L / 2) ρ₁ ‖ξ‖; positivity) hLA))
          (by positivity)).trans hC1
      have hsumC : (roughBdryAsympC L (L / 2) c_min C_max L_A ρ₁ ‖ξ‖ +
            roughBdryAsympC L (L / 2) c_min C_max L_A ρ₂ ‖ξ‖) * (s ^ α + s) ≤
          (2 * C_U) * (2 * ε ^ (α / (α + 2))) :=
        mul_le_mul (by linarith) hss (by positivity) (by positivity)
      rw [hε_s2] at hdtn
      linarith [ha1, ha2, hdtn, hsumC]
    dsimp only [δ_Q]
    rw [le_div_iff₀ roughTanMass_pos, mul_comm]; exact hmain
  have hne0 : ‖e2 0‖ = 1 := by simp [e2]
  have hne1 : ‖e2 1‖ = 1 := by simp [e2]
  have hne01 : ‖e2 0 + e2 1‖ = Real.sqrt 2 := by
    have hsq : ‖e2 0 + e2 1‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e2]; norm_num
    calc ‖e2 0 + e2 1‖ = Real.sqrt (‖e2 0 + e2 1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt 2 := by rw [hsq]
  have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  have h00 : |Real.sqrt (A₁ p₀ 2 2 * A₁ p₀ 0 0) - Real.sqrt (A₂ p₀ 2 2 * A₂ p₀ 0 0)| ≤ δ_Q := by
    simpa [e2] using hdir (e2 0) (by rw [hne0]) (by rw [hne0]; exact hsqrt2_ge1)
  have h11 : |Real.sqrt (A₁ p₀ 2 2 * A₁ p₀ 1 1) - Real.sqrt (A₂ p₀ 2 2 * A₂ p₀ 1 1)| ≤ δ_Q := by
    simpa [e2] using hdir (e2 1) (by rw [hne1]) (by rw [hne1]; exact hsqrt2_ge1)
  have h01 : |Real.sqrt (A₁ p₀ 2 2 * (A₁ p₀ 0 0 + 2 * A₁ p₀ 0 1 + A₁ p₀ 1 1)) -
      Real.sqrt (A₂ p₀ 2 2 * (A₂ p₀ 0 0 + 2 * A₂ p₀ 0 1 + A₂ p₀ 1 1))| ≤ δ_Q := by
    simpa [e2] using hdir (e2 0 + e2 1) (by rw [hne01]; exact hsqrt2_ge1) (by rw [hne01])
  have hδQ_nn : 0 ≤ δ_Q := (abs_nonneg _).trans h00
  have hinv := aniso_bdry_normal_gauge_inversion_stability_3D hc_min hδQ_nn
    (hE₁ p₀).1 (hE₂ p₀).1 (hE₁ p₀).2 (hE₂ p₀).2 hBNG₁ hBNG₂ h00 h11 h01
  intro i j
  calc |A₁ p₀ i j - A₂ p₀ i j| ≤ anisoBdryInvConst c_min C_max * δ_Q := hinv i j
    _ = (anisoBdryInvConst c_min C_max / roughTanMass) * (1 + 4 * C_U) * ε ^ (α / (α + 2)) := by
        dsimp only [δ_Q]; ring

end ExplicitRoughAnisoBdryStability

/-! ## Section 2: Explicit interior Hölder stability for real-analytic 3D anisotropic Calderón -/

section ExplicitRealAnalyticAnisoStability

/-- **Normal-Line Real-Analytic Anisotropic Interior Hölder Stability:**
propagates a boundary-collar error `‖F z‖ ≤ δ` on `z ∈ [-L/2, -L/2 + 2 r]` across the entire
domain `[-L/2, L/2]` via `N = ⌈4 L / r⌉` iterated Hadamard three-circle expansions, giving the
explicit Hölder stability rate `δ ^ ((1/2)^N) * (2 M) ^ (1 - (1/2)^N)`. -/
theorem real_analytic_aniso_line_holder_stability_3D {L H r M δ : ℝ}
    (hL : 0 < L) (hr : 0 < r) (h4r : 4 * r ≤ H) (hδ : 0 ≤ δ) (hδM : δ ≤ 2 * M)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hcollar : ∀ z ∈ Set.Icc (-L / 2) (-L / 2 + 2 * r), ‖F (z : ℂ)‖ ≤ δ)
    (hstrip : ∀ w : ℂ, |w.im| ≤ H → ‖F w‖ ≤ 2 * M) :
    let N : ℕ := Nat.ceil (4 * L / r)
    ∀ z ∈ Set.Icc (-L / 2) (L / 2),
      ‖F (z : ℂ)‖ ≤ δ ^ ((1 / 2 : ℝ) ^ N) * (2 * M) ^ (1 - (1 / 2 : ℝ) ^ N) := by
  intro N z hz
  have hH : 0 < H := by linarith
  have hba : 2 * r ≤ (-L / 2 + 2 * r) - (-L / 2) := by linarith
  have hN_ge : 4 * L / r ≤ (N : ℝ) := Nat.le_ceil _
  have hNr : L ≤ (N : ℝ) * (r / 4) := by
    have h1 : 4 * L ≤ (N : ℝ) * r := (div_le_iff₀ hr).mp hN_ge
    linarith
  have hz_mem : z ∈ Set.Icc (-L / 2 - (N : ℝ) * (r / 4))
      ((-L / 2 + 2 * r) + (N : ℝ) * (r / 4)) :=
    ⟨by linarith [hz.1, hNr, hL], by linarith [hz.2, hNr, hr]⟩
  exact hadamard_interval_expand_iter hF hH hδ hδM hr h4r hba hcollar hstrip N z hz_mem

/-- **Global `L²(Q_L)` Explicit Interior Hölder Stability for Real-Analytic 3D Anisotropic
Conductivities:**
if every matrix entry `z ↦ A₁ (pt3 x₀ z) i j - A₂ (pt3 x₀ z) i j` extends holomorphically to the
strip `|Im w| ≤ H` (`H ≥ 4 r`) with bound `2 M` and collar error `≤ δ` on `[-L/2, -L/2 + 2 r]`,
then with `N = ⌈4 L / r⌉`:
`‖A₁ - A₂‖_{L²(Q_L, Frob)} ≤ 3 L^{3/2} δ ^ ((1/2)^N) (2 M) ^ (1 - (1/2)^N)`. -/
theorem real_analytic_aniso_interior_L2_holder_stability_3D {L H r M δ : ℝ}
    (hL : 0 < L) (hr : 0 < r) (h4r : 4 * r ≤ H) (hδ : 0 ≤ δ) (hδM : δ ≤ 2 * M)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_c : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_c : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hext : ∀ (x₀ : R2) (i j : Fin 3), |x₀ 0| ≤ L / 2 → |x₀ 1| ≤ L / 2 →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ z ∈ Set.Icc (-L / 2) (L / 2),
          F (z : ℂ) = ((A₁ (pt3 x₀ z) i j - A₂ (pt3 x₀ z) i j : ℝ) : ℂ)) ∧
        (∀ z ∈ Set.Icc (-L / 2) (-L / 2 + 2 * r), ‖F (z : ℂ)‖ ≤ δ) ∧
        (∀ w : ℂ, |w.im| ≤ H → ‖F w‖ ≤ 2 * M)) :
    let N : ℕ := Nat.ceil (4 * L / r)
    Real.sqrt (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3, (A₁ x i j - A₂ x i j) ^ 2) ≤
      3 * L ^ (3 / 2 : ℝ) * δ ^ ((1 / 2 : ℝ) ^ N) * (2 * M) ^ (1 - (1 / 2 : ℝ) ^ N) := by
  intro N
  set E : ℝ := δ ^ ((1 / 2 : ℝ) ^ N) * (2 * M) ^ (1 - (1 / 2 : ℝ) ^ N)
  have hM : 0 ≤ 2 * M := hδ.trans hδM
  have hE_nn : 0 ≤ E := mul_nonneg (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM _)
  have hpt : ∀ x ∈ boxSetND b3 L,
      ∑ i : Fin 3, ∑ j : Fin 3, (A₁ x i j - A₂ x i j) ^ 2 ≤ 9 * E ^ 2 := fun x hx => by
    have hcx : ∀ k : Fin 3, |x k| ≤ L / 2 := fun k => by
      have hk := hx k
      have hi : ⟪b3 k, x⟫ = x k := by simp [b3, EuclideanSpace.inner_single_left]
      rw [hi] at hk; exact abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
    let x₀ : R2 := WithLp.toLp 2 ![x 0, x 1]
    have hx_eq : pt3 x₀ (x 2) = x := by
      ext k; match k with
      | 0 => simp [pt3, x₀, b3, EuclideanSpace.basisFun_apply]
      | 1 => simp [pt3, x₀, b3, EuclideanSpace.basisFun_apply]
      | 2 => simp [pt3, x₀, b3, EuclideanSpace.basisFun_apply]
    have hx2_icc : x 2 ∈ Set.Icc (-L / 2) (L / 2) :=
      ⟨by linarith [(abs_le.mp (hcx 2)).1], (abs_le.mp (hcx 2)).2⟩
    have hentry : ∀ i j : Fin 3, (A₁ x i j - A₂ x i j) ^ 2 ≤ E ^ 2 := fun i j => by
      obtain ⟨F, hF, hFeq, hcol, hstr⟩ := hext x₀ i j (hcx 0) (hcx 1)
      have hline := real_analytic_aniso_line_holder_stability_3D hL hr h4r hδ hδM hF hcol hstr
        (x 2) hx2_icc
      rw [hFeq (x 2) hx2_icc, hx_eq, Complex.norm_real, Real.norm_eq_abs] at hline
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hline 2
    calc ∑ i : Fin 3, ∑ j : Fin 3, (A₁ x i j - A₂ x i j) ^ 2
        ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, E ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = 9 * E ^ 2 := by simp; ring
  have hvol : (volume (boxSetND b3 L)).toReal = L ^ 3 := by
    let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
    have hpre : boxSetND b3 L = e '' boxCube 3 L := by
      ext x; constructor
      · intro hx; refine ⟨fun j => x j, fun j _ => ?_, rfl⟩
        have hxj := hx j
        simpa [b3, boxSetND, boxCube, EuclideanSpace.basisFun_apply,
          EuclideanSpace.inner_single_left] using hxj
      · rintro ⟨y, hy, rfl⟩ j
        have hyj := hy j (Set.mem_univ j)
        simpa [b3, boxSetND, boxCube, EuclideanSpace.basisFun_apply,
          EuclideanSpace.inner_single_left, e] using hyj
    rw [hpre, e.image_eq_preimage_symm,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_emb
        e.symm.measurableEmbedding]
    unfold boxCube
    rw [MeasureTheory.volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [Real.volume_Ioc, ENNReal.toReal_pow]
    rw [show L / 2 - -L / 2 = L by ring, ENNReal.toReal_ofReal hL.le]
  have hfin : volume (boxSetND b3 L) < ⊤ := by
    have hsub : boxSetND b3 L ⊆ Metric.closedBall (0 : R3) (2 * L) := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ (2 * L) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hc : ∀ k : Fin 3, |x k| ≤ L / 2 := fun k => by
          have hk := hx k
          have hi : ⟪b3 k, x⟫ = x k := by simp [b3, EuclideanSpace.inner_single_left]
          rw [hi] at hk; exact abs_le.mpr ⟨by linarith [hk.1], hk.2⟩
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have h0 := sq_le_sq' (abs_le.mp (hc 0)).1 (abs_le.mp (hc 0)).2
        have h1 := sq_le_sq' (abs_le.mp (hc 1)).1 (abs_le.mp (hc 1)).2
        have h2 := sq_le_sq' (abs_le.mp (hc 2)).1 (abs_le.mp (hc 2)).2
        nlinarith only [h0, h1, h2, hL]
      exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq
    exact (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have hfc : Continuous (fun x : R3 => ∑ i : Fin 3, ∑ j : Fin 3, (A₁ x i j - A₂ x i j) ^ 2) := by
    have h1 := hA₁_c; have h2 := hA₂_c; fun_prop
  have hint_lhs : IntegrableOn (fun x => ∑ i : Fin 3, ∑ j : Fin 3, (A₁ x i j - A₂ x i j) ^ 2)
      (boxSetND b3 L) volume :=
    Complex.reCLM.integrable_comp
      (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hfc))
  have hint_le : ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3, (A₁ x i j - A₂ x i j) ^ 2 ≤
      (3 * L ^ (3 / 2 : ℝ) * E) ^ 2 := by
    calc ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3, (A₁ x i j - A₂ x i j) ^ 2
        ≤ ∫ _x in boxSetND b3 L, 9 * E ^ 2 :=
          setIntegral_mono_on hint_lhs
            (integrableOn_const (hs := hfin.ne) (hC := by finiteness))
            (measurableSet_boxSetND b3 L) hpt
      _ = (volume (boxSetND b3 L)).toReal * (9 * E ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ = L ^ 3 * (9 * E ^ 2) := by rw [hvol]
      _ = (3 * L ^ (3 / 2 : ℝ) * E) ^ 2 := by
          have hL3 : (L ^ (3 / 2 : ℝ)) ^ 2 = L ^ 3 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL.le]
            norm_num
          conv_rhs => rw [mul_pow, mul_pow, hL3]
          ring
  calc Real.sqrt (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3, (A₁ x i j - A₂ x i j) ^ 2)
      ≤ Real.sqrt ((3 * L ^ (3 / 2 : ℝ) * E) ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = 3 * L ^ (3 / 2 : ℝ) * E := Real.sqrt_sq (by positivity)
    _ = 3 * L ^ (3 / 2 : ℝ) * δ ^ ((1 / 2 : ℝ) ^ N) * (2 * M) ^ (1 - (1 / 2 : ℝ) ^ N) := by
        dsimp only [E]; ring

end ExplicitRealAnalyticAnisoStability

/-! ## Section 3: Explicit Caro–Dos Santos Ferreira–Ruiz curved DKSU double-log stability -/

section ExplicitCurvedDKSUStability

/-! ### 3A. Quantitative 2D curved Pestov attenuated X-ray stability under `K ≤ 0` -/

private lemma smNormSq_nonneg' {L : ℝ} (hL : 0 < L) (μ : R2 → ℝ) (f : R3 → ℝ) :
    0 ≤ smNormSq L μ f := by
  unfold smNormSq smInner
  exact intervalIntegral.integral_nonneg (by linarith) fun x _ =>
    intervalIntegral.integral_nonneg (by linarith) fun y _ =>
      intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ =>
        mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le

private lemma smNormSq_le_two_sum {L : ℝ} (hL : 0 < L) {μ : R2 → ℝ} (hμ : Continuous μ)
    {f g h : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hpt : ∀ p : R3, f p = g p + h p) :
    smNormSq L μ f ≤ 2 * smNormSq L μ g + 2 * smNormSq L μ h := by
  have hmk : Continuous (fun q : (ℝ × ℝ) × ℝ => mk3 q.1.1 q.1.2 q.2) := by
    have heq : (fun q : (ℝ × ℝ) × ℝ => mk3 q.1.1 q.1.2 q.2) =
        fun q => q.1.1 • b3 0 + q.1.2 • b3 1 + q.2 • b3 2 := by
      funext q; ext j; match j with
      | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
      | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
      | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
    rw [heq]; fun_prop
  have hmk2 : Continuous (fun q : (ℝ × ℝ) × ℝ => mk2 q.1.1 q.1.2) := by
    have heq : (fun q : (ℝ × ℝ) × ℝ => mk2 q.1.1 q.1.2) =
        fun q => q.1.1 • e2 0 + q.1.2 • e2 1 := by
      funext q; ext j; match j with | 0 => simp [mk2, e2] | 1 => simp [mk2, e2]
    rw [heq]; fun_prop
  have hint_w : ∀ {φ : R3 → ℝ}, Continuous φ →
      Continuous (fun q : (ℝ × ℝ) × ℝ => φ (mk3 q.1.1 q.1.2 q.2) * φ (mk3 q.1.1 q.1.2 q.2) *
        Real.exp (2 * μ (mk2 q.1.1 q.1.2))) := fun {φ} hφ =>
    ((hφ.comp hmk).mul (hφ.comp hmk)).mul
      (Real.continuous_exp.comp (continuous_const.mul (hμ.comp hmk2)))
  have hi_θ : ∀ {φ : R3 → ℝ}, Continuous φ → ∀ x y : ℝ,
      IntervalIntegrable (fun θ => φ (mk3 x y θ) * φ (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))
        volume (-Real.pi) Real.pi := fun hφ x y =>
    ((hint_w hφ).comp
      ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
  have hc_y : ∀ {φ : R3 → ℝ}, Continuous φ →
      Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
        φ (mk3 p.1 p.2 θ) * φ (mk3 p.1 p.2 θ) * Real.exp (2 * μ (mk2 p.1 p.2))) := fun hφ =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hint_w hφ) _ _
  have hc_x : ∀ {φ : R3 → ℝ}, Continuous φ →
      Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        φ (mk3 x y θ) * φ (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := fun hφ =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc_y hφ) _ _
  have h1 : ∀ x y : ℝ,
      (∫ θ in (-Real.pi)..Real.pi, f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) ≤
      2 * (∫ θ in (-Real.pi)..Real.pi, g (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) +
      2 * (∫ θ in (-Real.pi)..Real.pi,
        h (mk3 x y θ) * h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) :=
    fun x y => by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hi_θ hg x y).const_mul 2) ((hi_θ hh x y).const_mul 2)]
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hi_θ hf x y)
        (((hi_θ hg x y).const_mul 2).add ((hi_θ hh x y).const_mul 2)) fun θ _ => ?_
      have he := (Real.exp_pos (2 * μ (mk2 x y))).le
      have hsq : f (mk3 x y θ) * f (mk3 x y θ) ≤
          2 * (g (mk3 x y θ) * g (mk3 x y θ)) + 2 * (h (mk3 x y θ) * h (mk3 x y θ)) := by
        rw [hpt]; nlinarith only [sq_nonneg (g (mk3 x y θ) - h (mk3 x y θ))]
      nlinarith only [hsq, he]
  have h2 : ∀ x : ℝ,
      (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) ≤
      2 * (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        g (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) +
      2 * (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        h (mk3 x y θ) * h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := fun x => by
    have hi_y : ∀ {φ : R3 → ℝ}, Continuous φ →
        IntervalIntegrable (fun y => ∫ θ in (-Real.pi)..Real.pi,
          φ (mk3 x y θ) * φ (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))
          volume (-L / 2) (L / 2) := fun hφ =>
      ((hc_y hφ).comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
    have ig := (hi_y hg).const_mul 2
    have ih := (hi_y hh).const_mul 2
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ig ih]
    exact intervalIntegral.integral_mono_on (by linarith) (hi_y hf) (ig.add ih) fun y _ => h1 x y
  unfold smNormSq smInner
  have igx := (hc_x hg).intervalIntegrable (μ := volume) (-L / 2) (L / 2)
  have ihx := (hc_x hh).intervalIntegrable (μ := volume) (-L / 2) (L / 2)
  have ifx := (hc_x hf).intervalIntegrable (μ := volume) (-L / 2) (L / 2)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (igx.const_mul 2) (ihx.const_mul 2)]
  exact intervalIntegral.integral_mono_on (by linarith) ifx
    ((igx.const_mul 2).add (ihx.const_mul 2))
    fun x _ => h2 x

private lemma smNormSq_le_three_sum {L : ℝ} (hL : 0 < L) {μ : R2 → ℝ} (hμ : Continuous μ)
    {f g h k : R3 → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hk : Continuous k) (hpt : ∀ p : R3, f p = g p + h p + k p) :
    smNormSq L μ f ≤ 3 * smNormSq L μ g + 3 * smNormSq L μ h + 3 * smNormSq L μ k := by
  -- Direct pointwise 3-term Cauchy-Schwarz (a + b + c)² ≤ 3(a² + b² + c²)
  have hmk : Continuous (fun q : (ℝ × ℝ) × ℝ => mk3 q.1.1 q.1.2 q.2) := by
    have heq : (fun q : (ℝ × ℝ) × ℝ => mk3 q.1.1 q.1.2 q.2) =
        fun q => q.1.1 • b3 0 + q.1.2 • b3 1 + q.2 • b3 2 := by
      funext q; ext j; match j with
      | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
      | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
      | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
    rw [heq]; fun_prop
  have hmk2 : Continuous (fun q : (ℝ × ℝ) × ℝ => mk2 q.1.1 q.1.2) := by
    have heq : (fun q : (ℝ × ℝ) × ℝ => mk2 q.1.1 q.1.2) =
        fun q => q.1.1 • e2 0 + q.1.2 • e2 1 := by
      funext q; ext j; match j with | 0 => simp [mk2, e2] | 1 => simp [mk2, e2]
    rw [heq]; fun_prop
  have hint_w : ∀ {φ : R3 → ℝ}, Continuous φ →
      Continuous (fun q : (ℝ × ℝ) × ℝ => φ (mk3 q.1.1 q.1.2 q.2) * φ (mk3 q.1.1 q.1.2 q.2) *
        Real.exp (2 * μ (mk2 q.1.1 q.1.2))) := fun {φ} hφ =>
    ((hφ.comp hmk).mul (hφ.comp hmk)).mul
      (Real.continuous_exp.comp (continuous_const.mul (hμ.comp hmk2)))
  have hi_θ : ∀ {φ : R3 → ℝ}, Continuous φ → ∀ x y : ℝ,
      IntervalIntegrable (fun θ => φ (mk3 x y θ) * φ (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))
        volume (-Real.pi) Real.pi := fun hφ x y =>
    ((hint_w hφ).comp
      ((continuous_const (y := (x, y))).prodMk continuous_id)).intervalIntegrable _ _
  have hc_y : ∀ {φ : R3 → ℝ}, Continuous φ →
      Continuous (fun p : ℝ × ℝ => ∫ θ in (-Real.pi)..Real.pi,
        φ (mk3 p.1 p.2 θ) * φ (mk3 p.1 p.2 θ) * Real.exp (2 * μ (mk2 p.1 p.2))) := fun hφ =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hint_w hφ) _ _
  have hc_x : ∀ {φ : R3 → ℝ}, Continuous φ →
      Continuous (fun x : ℝ => ∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        φ (mk3 x y θ) * φ (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := fun hφ =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc_y hφ) _ _
  have hθ : ∀ x y : ℝ,
      (∫ θ in (-Real.pi)..Real.pi, f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) ≤
      3 * (∫ θ in (-Real.pi)..Real.pi, g (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) +
      3 * (∫ θ in (-Real.pi)..Real.pi, h (mk3 x y θ) * h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) +
      3 * (∫ θ in (-Real.pi)..Real.pi,
        k (mk3 x y θ) * k (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) :=
    fun x y => by
      have ig := (hi_θ hg x y).const_mul 3
      have ih := (hi_θ hh x y).const_mul 3
      have ik := (hi_θ hk x y).const_mul 3
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ig ih, ← intervalIntegral.integral_add (ig.add ih) ik]
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hi_θ hf x y)
        ((ig.add ih).add ik) fun θ _ => ?_
      have he := (Real.exp_pos (2 * μ (mk2 x y))).le
      have hsq : f (mk3 x y θ) * f (mk3 x y θ) ≤
          3 * (g (mk3 x y θ) * g (mk3 x y θ)) + 3 * (h (mk3 x y θ) * h (mk3 x y θ)) +
          3 * (k (mk3 x y θ) * k (mk3 x y θ)) := by
        rw [hpt]
        nlinarith only [sq_nonneg (g (mk3 x y θ) - h (mk3 x y θ)),
          sq_nonneg (h (mk3 x y θ) - k (mk3 x y θ)), sq_nonneg (k (mk3 x y θ) - g (mk3 x y θ))]
      nlinarith only [hsq, he]
  have hy : ∀ x : ℝ,
      (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) ≤
      3 * (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        g (mk3 x y θ) * g (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) +
      3 * (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        h (mk3 x y θ) * h (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) +
      3 * (∫ y in (-L / 2)..(L / 2), ∫ θ in (-Real.pi)..Real.pi,
        k (mk3 x y θ) * k (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := fun x => by
    have hi_y : ∀ {φ : R3 → ℝ}, Continuous φ →
        IntervalIntegrable (fun y => ∫ θ in (-Real.pi)..Real.pi,
          φ (mk3 x y θ) * φ (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)))
          volume (-L / 2) (L / 2) := fun hφ =>
      ((hc_y hφ).comp ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
    have ig := (hi_y hg).const_mul 3
    have ih := (hi_y hh).const_mul 3
    have ik := (hi_y hk).const_mul 3
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ig ih, ← intervalIntegral.integral_add (ig.add ih) ik]
    exact intervalIntegral.integral_mono_on (by linarith) (hi_y hf) ((ig.add ih).add ik)
      fun y _ => hθ x y
  unfold smNormSq smInner
  have igx := ((hc_x hg).intervalIntegrable (μ := volume) (-L / 2) (L / 2)).const_mul 3
  have ihx := ((hc_x hh).intervalIntegrable (μ := volume) (-L / 2) (L / 2)).const_mul 3
  have ikx := ((hc_x hk).intervalIntegrable (μ := volume) (-L / 2) (L / 2)).const_mul 3
  have ifx := (hc_x hf).intervalIntegrable (μ := volume) (-L / 2) (L / 2)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add igx ihx, ← intervalIntegral.integral_add (igx.add ihx) ikx]
  exact intervalIntegral.integral_mono_on (by linarith) ifx ((igx.add ihx).add ikx)
    fun x _ => hy x

private lemma smNormSq_const_mul (L : ℝ) (μ : R2 → ℝ) (c : ℝ) (f : R3 → ℝ) :
    smNormSq L μ (fun p => c * f p) = c ^ 2 * smNormSq L μ f := by
  unfold smNormSq smInner
  have h1 : ∀ x y θ : ℝ,
      c * f (mk3 x y θ) * (c * f (mk3 x y θ)) * Real.exp (2 * μ (mk2 x y)) =
        c ^ 2 * (f (mk3 x y θ) * f (mk3 x y θ) * Real.exp (2 * μ (mk2 x y))) := fun _ _ _ => by ring
  simp_rw [h1, intervalIntegral.integral_const_mul]

/-- **Quantitative 2D Curved Pestov Attenuated X-Ray Stability Estimate (`K ≤ 0`, `λ² D² ≤ 1/2`):**
for ANY `C³` Pestov-admissible `u` solving the noisy attenuated transport equation
`X u + λ u = -f(x, y) + r(x, y, θ)` with `C¹` residual `r` on a non-positively curved conformal
surface `g₀ = e^{2μ} I₂`, the exact 2D Pestov identity yields the closed-form stability bound
`2 π ∫∫ f(x, y)² e^{2 μ(x, y)} dx dy ≤ 3 ‖r‖_μ² + (15 / 2) ‖V r‖_μ²`! -/
theorem pestov_attenuated_xray_stability_2D {L D lam : ℝ} (hL : 0 < L)
    (hsmall : lam ^ 2 * D ^ 2 ≤ 1 / 2)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 3 μ)
    (hK : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
      gaussCurv2D μ (mk2 x y) ≤ 0)
    {u : R3 → ℝ} (hu : ContDiff ℝ 3 u) (hadm : IsPestovAdmissible L u)
    (hpoinV : smNormSq L μ (vfV u) ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u)))
    (hpoinU : smNormSq L μ u ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ u))
    {f : R2 → ℝ} (hf : Continuous f)
    {r : R3 → ℝ} (hr : ContDiff ℝ 1 r)
    (htrans : ∀ p : R3, vfX μ u p + lam * u p = -f (xy2 p) + r p) :
    2 * Real.pi * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y)) ≤
      3 * smNormSq L μ r + (15 / 2) * smNormSq L μ (vfV r) := by
  have hpestov := pestov_identity_2D L hμ hu hadm
  have hxy2_c : Continuous xy2 := by
    have h : xy2 = fun p : R3 => p 0 • e2 0 + p 1 • e2 1 := by
      funext p; ext j; match j with | 0 => simp [xy2, mk2, e2] | 1 => simp [xy2, mk2, e2]
    rw [h]; fun_prop
  have hXu_c : Continuous (vfX μ u) := by
    unfold vfX
    have hμ1 := hμ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hu1 := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hd : ∀ j : Fin 3, Continuous (dR j u) := fun j =>
      (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hu1.continuous_fderiv one_ne_zero)
    have hd2 : ∀ j : Fin 2, Continuous (d2 j μ) := fun j =>
      (ContinuousLinearMap.apply ℝ ℝ (e2 j)).continuous.comp (hμ1.continuous_fderiv one_ne_zero)
    have hp2 : Continuous (fun p : R3 => p 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).continuous
    have hE := Real.continuous_exp.comp (hμ1.continuous.comp hxy2_c).neg
    exact hE.mul ((((Real.continuous_cos.comp hp2).mul (hd 0)).add
      ((Real.continuous_sin.comp hp2).mul (hd 1))).add
      (((((hd2 0).comp hxy2_c).neg.mul (Real.continuous_sin.comp hp2)).add
        (((hd2 1).comp hxy2_c).mul (Real.continuous_cos.comp hp2))).mul (hd 2)))
  have hVu_c : Continuous (vfV u) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 2)).continuous.comp
      ((hu.of_le (by norm_num)).continuous_fderiv one_ne_zero)
  have hVr_c : Continuous (vfV r) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 2)).continuous.comp (hr.continuous_fderiv one_ne_zero)
  -- Step 1: differentiate X u = -f(xy2 p) + r p - lam * u p along θ: V(X u) = V r - lam * V u
  have hVXu_eq : ∀ p : R3, vfV (vfX μ u) p = vfV r p + (-lam) * vfV u p := fun p => by
    have hfn : vfX μ u = fun z => (-f (xy2 z)) + (r z - lam * u z) := funext fun z => by
      linarith [htrans z]
    have hru_d : DifferentiableAt ℝ (fun z : R3 => r z - lam * u z) p :=
      (hr.differentiable one_ne_zero p).sub
        ((differentiableAt_const lam).mul (hu.differentiable (by norm_num) p))
    have hX_d : DifferentiableAt ℝ (vfX μ u) p := by
      have hμ2 := hμ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
      have hu2 := hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
      have hxy_cd : ContDiff ℝ 2 xy2 := by
        have h : xy2 = fun z : R3 => z 0 • e2 0 + z 1 • e2 1 := by
          funext z; ext j; match j with | 0 => simp [xy2, mk2, e2] | 1 => simp [xy2, mk2, e2]
        rw [h]
        exact ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.smul contDiff_const).add
          ((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.smul contDiff_const)
      have hd : ∀ j : Fin 3, ContDiff ℝ 1 (dR j u) := fun j =>
        ((contDiff_succ_iff_fderiv_apply (n := 1)).mp
          (show ContDiff ℝ (1 + 1) u from hu2)).2.2 (b3 j)
      have hm : ∀ j : Fin 2, ContDiff ℝ 1 (d2 j μ) := fun j =>
        ((contDiff_succ_iff_fderiv_apply (n := 1)).mp
          (show ContDiff ℝ (1 + 1) μ from hμ2)).2.2 (e2 j)
      have hp2 : ContDiff ℝ 1 (fun z : R3 => z 2) :=
        (EuclideanSpace.proj (2 : Fin 3) : R3 →L[ℝ] ℝ).contDiff.of_le le_top
      have hX_c1 : ContDiff ℝ 1 (vfX μ u) := by
        unfold vfX
        exact ((hμ2.of_le (by norm_num)).comp (hxy_cd.of_le (by norm_num))).neg.exp.mul
          ((((hp2.cos.mul (hd 0)).add (hp2.sin.mul (hd 1)))).add
            ((((((hm 0).comp (hxy_cd.of_le (by norm_num))).neg.mul hp2.sin).add
              (((hm 1).comp (hxy_cd.of_le (by norm_num))).mul hp2.cos)).mul (hd 2))))
      exact hX_c1.differentiable one_ne_zero p
    have hf_d : DifferentiableAt ℝ (fun z : R3 => -f (xy2 z)) p := by
      have heq : (fun z : R3 => -f (xy2 z)) = fun z => vfX μ u z - (r z - lam * u z) :=
        funext fun z => by linarith [htrans z]
      rw [heq]; exact hX_d.sub hru_d
    have hl : HasDerivAt (fun t : ℝ => p + t • b3 2) (b3 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 2)).const_add p
    have hline : ∀ {φ : R3 → ℝ}, DifferentiableAt ℝ φ p →
        HasDerivAt (fun t : ℝ => φ (p + t • b3 2)) (vfV φ p) 0 := fun {φ} hφ => by
      have hc : HasFDerivAt φ (fderiv ℝ φ p) (p + (0 : ℝ) • b3 2) := by
        rw [zero_smul, add_zero]; exact hφ.hasFDerivAt
      exact hc.comp_hasDerivAt 0 hl
    have hf0 : vfV (fun z : R3 => -f (xy2 z)) p = 0 := by
      have hconst : (fun t : ℝ => -f (xy2 (p + t • b3 2))) = fun _ => -f (xy2 p) := by
        funext t; congr 2; ext j; match j with
        | 0 => simp [xy2, mk2, b3, EuclideanSpace.basisFun_apply]
        | 1 => simp [xy2, mk2, b3, EuclideanSpace.basisFun_apply]
      have h2 : HasDerivAt (fun t : ℝ => -f (xy2 (p + t • b3 2))) 0 0 := by
        rw [hconst]; exact hasDerivAt_const 0 _
      exact (hline hf_d).unique h2
    have h1 := hline hX_d
    have h2 : HasDerivAt (fun t : ℝ => (-f (xy2 (p + t • b3 2))) +
        (r (p + t • b3 2) - lam * u (p + t • b3 2)))
        (vfV (fun z => -f (xy2 z)) p + (vfV r p - lam * vfV u p)) 0 :=
      (hline hf_d).add ((hline (hr.differentiable one_ne_zero p)).sub
        ((hline (hu.differentiable (by norm_num) p)).const_mul lam))
    have h1' : HasDerivAt (fun t : ℝ => (-f (xy2 (p + t • b3 2))) +
        (r (p + t • b3 2) - lam * u (p + t • b3 2))) (vfV (vfX μ u) p) 0 := by
      simpa only [hfn] using h1
    rw [h1'.unique h2, hf0]; ring
  have hVXu_c : Continuous (vfV (vfX μ u)) := by
    rw [show vfV (vfX μ u) = fun p => vfV r p + (-lam) * vfV u p from funext hVXu_eq]
    exact hVr_c.add (continuous_const.mul hVu_c)
  -- Step 2: ‖V(X u)‖_μ² ≤ 2 ‖V r‖_μ² + 2 lam² ‖V u‖_μ²
  have hVXu_bd : smNormSq L μ (vfV (vfX μ u)) ≤
      2 * smNormSq L μ (vfV r) + 2 * lam ^ 2 * smNormSq L μ (vfV u) := by
    have hc_lVu : Continuous (fun p => (-lam) * vfV u p) := continuous_const.mul hVu_c
    have h2 := smNormSq_le_two_sum hL hμ.continuous hVXu_c hVr_c hc_lVu hVXu_eq
    rw [smNormSq_const_mul] at h2
    have hsq : (-lam) ^ 2 = lam ^ 2 := by ring
    rw [hsq] at h2; linarith
  -- Step 3: K ≤ 0 ⇒ smWeightedSq K (V u) ≤ 0
  have hK_nonpos : smWeightedSq L μ (fun p => gaussCurv2D μ (xy2 p)) (vfV u) ≤ 0 := by
    unfold smWeightedSq smInner
    have hneg : ∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
          gaussCurv2D μ (xy2 (mk3 x y θ)) * vfV u (mk3 x y θ) * vfV u (mk3 x y θ) *
            Real.exp (2 * μ (mk2 x y)) ≤ 0 := fun x hx y hy θ _ => by
      have hkx : gaussCurv2D μ (mk2 x y) ≤ 0 := hK x hx y hy
      have hsq : 0 ≤ vfV u (mk3 x y θ) * vfV u (mk3 x y θ) * Real.exp (2 * μ (mk2 x y)) :=
        mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
      change gaussCurv2D μ (mk2 x y) * vfV u (mk3 x y θ) * vfV u (mk3 x y θ) *
          Real.exp (2 * μ (mk2 x y)) ≤ 0
      nlinarith only [hkx, hsq]
    have hi_np : ∀ {a b : ℝ} {φ : ℝ → ℝ}, a ≤ b → (∀ t ∈ Set.Icc a b, φ t ≤ 0) →
        ∫ t in a..b, φ t ≤ 0 := fun {a b φ} hab hle => by
      have h : 0 ≤ ∫ t in a..b, -φ t :=
        intervalIntegral.integral_nonneg hab fun t ht => neg_nonneg.mpr (hle t ht)
      rw [intervalIntegral.integral_neg] at h; linarith
    exact hi_np (by linarith) fun x hx => hi_np (by linarith) fun y hy =>
      hi_np (by linarith [Real.pi_pos]) fun θ hθ => hneg x hx y hy θ hθ
  -- Step 4: combine Pestov + Poincaré for V u + lam² D² ≤ 1/2 ⇒ ‖X u‖_μ² ≤ 2 ‖V r‖_μ²
  have hXVu_nn : 0 ≤ smNormSq L μ (vfX μ (vfV u)) := smNormSq_nonneg' hL μ _
  have hXu_nn : 0 ≤ smNormSq L μ (vfX μ u) := smNormSq_nonneg' hL μ _
  have hlamVu : 2 * lam ^ 2 * smNormSq L μ (vfV u) ≤ (1 / 2) * smNormSq L μ (vfX μ (vfV u)) := by
    calc 2 * lam ^ 2 * smNormSq L μ (vfV u)
        ≤ 2 * lam ^ 2 * ((D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u))) :=
          mul_le_mul_of_nonneg_left hpoinV (by positivity)
      _ = (lam ^ 2 * D ^ 2) * smNormSq L μ (vfX μ (vfV u)) := by ring
      _ ≤ (1 / 2) * smNormSq L μ (vfX μ (vfV u)) :=
          mul_le_mul_of_nonneg_right hsmall hXVu_nn
  have hXu_le : smNormSq L μ (vfX μ u) ≤ 2 * smNormSq L μ (vfV r) := by
    linarith [hpestov, hVXu_bd, hK_nonpos, hlamVu, hXVu_nn]
  -- Step 5: f(xy2 p) = r p + (-X u p) + (-lam * u p) ⇒ 2π ‖f‖_{L²_μ}² ≤ 3 ‖r‖_μ² + (15/2) ‖V r‖_μ²
  have hf_eq : ∀ p : R3, f (xy2 p) = r p + (-vfX μ u p) + (-lam * u p) := fun p => by
    linarith [htrans p]
  have hc_fxy : Continuous (fun p => f (xy2 p)) := hf.comp hxy2_c
  have hc_nX : Continuous (fun p => -vfX μ u p) := hXu_c.neg
  have hc_lu : Continuous (fun p => (-lam) * u p) := continuous_const.mul hu.continuous
  have hf_bd := smNormSq_le_three_sum hL hμ.continuous hc_fxy hr.continuous hc_nX hc_lu hf_eq
  have hnegX : smNormSq L μ (fun p => -vfX μ u p) = smNormSq L μ (vfX μ u) := by
    unfold smNormSq smInner
    exact intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
      intervalIntegral.integral_congr fun θ _ => by ring
  rw [hnegX, smNormSq_const_mul] at hf_bd
  have hlamU : 3 * (-lam) ^ 2 * smNormSq L μ u ≤ (3 / 4) * smNormSq L μ (vfX μ u) := by
    calc 3 * (-lam) ^ 2 * smNormSq L μ u = 3 * lam ^ 2 * smNormSq L μ u := by ring
      _ ≤ 3 * lam ^ 2 * ((D ^ 2 / 2) * smNormSq L μ (vfX μ u)) :=
          mul_le_mul_of_nonneg_left hpoinU (by positivity)
      _ = (3 / 2) * (lam ^ 2 * D ^ 2) * smNormSq L μ (vfX μ u) := by ring
      _ ≤ (3 / 2) * (1 / 2) * smNormSq L μ (vfX μ u) :=
          mul_le_mul_of_nonneg_right (by linarith) hXu_nn
      _ = (3 / 4) * smNormSq L μ (vfX μ u) := by ring
  have hsm_f : smNormSq L μ (fun p => f (xy2 p)) =
      2 * Real.pi * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
        f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y)) := by
    unfold smNormSq smInner
    have hsimp : ∀ x y θ : ℝ,
        f (xy2 (mk3 x y θ)) * f (xy2 (mk3 x y θ)) * Real.exp (2 * μ (mk2 x y)) =
          f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y)) := fun x y θ => by
      have hxy : xy2 (mk3 x y θ) = mk2 x y := rfl
      rw [hxy]; ring
    simp_rw [hsimp, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    have hpi : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [hpi]
  rw [← hsm_f]
  linarith [hf_bd, hlamU, hXu_le]

/-! ### 3B. Complexified partial Fourier transform `partialFourierX0C` & strip bound -/

/-- Complexified partial Fourier transform along `x₀ ∈ [-L/2, L/2]`:
`q̂₀(z, y) = ∫_{-L/2}^{L/2} exp(i z x₀) f(x₀, y₀, y₁) dx₀` for `z ∈ ℂ`. -/
noncomputable def partialFourierX0C (L : ℝ) (f : R3 → ℂ) (z : ℂ) (y : R2) : ℂ :=
  ∫ x₀ in (-L / 2)..(L / 2), Complex.exp (Complex.I * z * (x₀ : ℂ)) * f (mk3 x₀ (y 0) (y 1))

/-- On real frequencies `z = (lam : ℂ)`, `partialFourierX0C` equals `partialFourierX0`. -/
theorem partialFourierX0C_ofReal (L : ℝ) (f : R3 → ℂ) (lam : ℝ) (y : R2) :
    partialFourierX0C L f (lam : ℂ) y = partialFourierX0 L f lam y := by
  unfold partialFourierX0C partialFourierX0
  refine intervalIntegral.integral_congr fun x₀ _ => ?_
  congr 2; push_cast; ring

/-- **Entire Analyticity of `partialFourierX0C` in `z ∈ ℂ`:**
for continuous `f : R3 → ℂ` and fixed transversal `y : R2`, `z ↦ partialFourierX0C L f z y`
is complex-differentiable everywhere on `ℂ` (`Differentiable ℂ`). -/
theorem partialFourierX0C_differentiable {L : ℝ} (hL : 0 < L) {f : R3 → ℂ} (hf : Continuous f)
    (y : R2) :
    Differentiable ℂ (fun z : ℂ => partialFourierX0C L f z y) := by
  intro z₀
  have hf_line : Continuous (fun x₀ : ℝ => f (mk3 x₀ (y 0) (y 1))) :=
    hf.comp (contDiff_mk3 (n := 0) contDiff_id contDiff_const contDiff_const).continuous
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := -L / 2) (b := L / 2)).exists_bound_of_continuousOn hf_line.continuousOn
  set M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hfb : ∀ x₀ ∈ Set.Icc (-L / 2) (L / 2), ‖f (mk3 x₀ (y 0) (y 1))‖ ≤ M₀ := fun x₀ hx =>
    (hM x₀ hx).trans (le_max_left _ _)
  let F : ℂ → ℝ → ℂ := fun z x₀ =>
    Complex.exp (Complex.I * z * (x₀ : ℂ)) * f (mk3 x₀ (y 0) (y 1))
  let F' : ℂ → ℝ → ℂ := fun z x₀ =>
    Complex.I * (x₀ : ℂ) * Complex.exp (Complex.I * z * (x₀ : ℂ)) * f (mk3 x₀ (y 0) (y 1))
  set B : ℝ := (L / 2) * Real.exp ((|z₀.im| + 1) * (L / 2)) * M₀
  have hderiv : HasDerivAt (fun z => ∫ x₀ in Set.Ioc (-L / 2) (L / 2), F z x₀)
      (∫ x₀ in Set.Ioc (-L / 2) (L / 2), F' z₀ x₀) z₀ := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (-L / 2) (L / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (s := Metric.ball z₀ 1) (bound := fun _ => B)
      (Metric.ball_mem_nhds z₀ zero_lt_one) ?_ ?_ ?_ ?_ (integrable_const B) ?_).2
    · exact Eventually.of_forall fun z =>
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          hf_line).aestronglyMeasurable
    · exact (((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul
        hf_line).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    · exact (((continuous_const.mul Complex.continuous_ofReal).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
        hf_line).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x₀ hx₀ z hz
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have hxim : |z.im| ≤ |z₀.im| + 1 := by
        have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
          simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
        have h2 : |z.im| - |z₀.im| ≤ |z.im - z₀.im| := abs_sub_abs_le_abs_sub _ _
        linarith
      have hx_icc : x₀ ∈ Set.Icc (-L / 2) (L / 2) := ⟨hx₀.1.le, hx₀.2⟩
      have hx_abs : |x₀| ≤ L / 2 := abs_le.mpr ⟨by linarith [hx_icc.1], hx_icc.2⟩
      have hre : (Complex.I * z * (x₀ : ℂ)).re = -z.im * x₀ := by simp
      have hre_le : -z.im * x₀ ≤ (|z₀.im| + 1) * (L / 2) := by
        calc -z.im * x₀ ≤ |-z.im * x₀| := le_abs_self _
          _ = |z.im| * |x₀| := by rw [abs_mul, abs_neg]
          _ ≤ (|z₀.im| + 1) * (L / 2) :=
              mul_le_mul hxim hx_abs (abs_nonneg _) (by positivity)
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_exp, hre]
      exact mul_le_mul (mul_le_mul hx_abs (Real.exp_le_exp.mpr hre_le)
        (Real.exp_pos _).le (by positivity)) (hfb x₀ hx_icc) (norm_nonneg _) (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x₀ _ z _
      have hlin : HasDerivAt (fun w : ℂ => Complex.I * w * (x₀ : ℂ)) (Complex.I * (x₀ : ℂ)) z := by
        simpa [mul_comm, mul_assoc] using
          (((hasDerivAt_id z).const_mul Complex.I).mul_const (x₀ : ℂ))
      have hexp := hlin.cexp.mul_const (f (mk3 x₀ (y 0) (y 1)))
      exact hexp.congr_deriv (by dsimp only [F']; ring)
  have heq : (fun z : ℂ => partialFourierX0C L f z y) =
      fun z => ∫ x₀ in Set.Ioc (-L / 2) (L / 2), F z x₀ := funext fun z => by
    unfold partialFourierX0C
    rw [intervalIntegral.integral_of_le (by linarith)]
  rw [heq]
  exact hderiv.differentiableAt

/-- **Horizontal Strip Bound for `partialFourierX0C`:**
if `‖f (mk3 x₀ (y 0) (y 1))‖ ≤ M₀` on `[-L/2, L/2]`, then on every strip `|z.im| ≤ H`:
`‖partialFourierX0C L f z y‖ ≤ L * exp(H * L / 2) * M₀`. -/
theorem norm_partialFourierX0C_strip_le {L H M₀ : ℝ} (hL : 0 < L) (hH : 0 ≤ H) (_hM₀ : 0 ≤ M₀)
    {f : R3 → ℂ} {y : R2}
    (hb : ∀ x₀ ∈ Set.Icc (-L / 2) (L / 2), ‖f (mk3 x₀ (y 0) (y 1))‖ ≤ M₀)
    {z : ℂ} (hz : |z.im| ≤ H) :
    ‖partialFourierX0C L f z y‖ ≤ L * Real.exp (H * L / 2) * M₀ := by
  unfold partialFourierX0C
  have h1 : ‖∫ x₀ in (-L / 2)..(L / 2),
        Complex.exp (Complex.I * z * (x₀ : ℂ)) * f (mk3 x₀ (y 0) (y 1))‖ ≤
      (Real.exp (H * L / 2) * M₀) * |L / 2 - -L / 2| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x₀ hx => by
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hx_icc : x₀ ∈ Set.Icc (-L / 2) (L / 2) := ⟨hx.1.le, hx.2⟩
      have hx_abs : |x₀| ≤ L / 2 := abs_le.mpr ⟨by linarith [hx_icc.1], hx_icc.2⟩
      have hre : (Complex.I * z * (x₀ : ℂ)).re = -z.im * x₀ := by simp
      have hre_le : -z.im * x₀ ≤ H * L / 2 := by
        calc -z.im * x₀ ≤ |-z.im * x₀| := le_abs_self _
          _ = |z.im| * |x₀| := by rw [abs_mul, abs_neg]
          _ ≤ H * (L / 2) := mul_le_mul hz hx_abs (abs_nonneg _) hH
          _ = H * L / 2 := by ring
      rw [norm_mul, Complex.norm_exp, hre]
      exact mul_le_mul (Real.exp_le_exp.mpr hre_le) (hb x₀ hx_icc) (norm_nonneg _)
        (Real.exp_pos _).le
  have hlen : |L / 2 - -L / 2| = L := by rw [show L / 2 - -L / 2 = L by ring, abs_of_pos hL]
  rw [hlen] at h1
  linarith

/-! ### 3C. Exact 1D Plancherel + `C¹` high-frequency tail split & double-log balancing -/

private lemma integral_inv_sq_outside {A : ℝ} (hA : 0 < A) :
    ∫ ξ in {ξ : ℝ | A < |ξ|}, (1 / ξ ^ 2 : ℝ) = 2 / A := by
  have hsplit : {ξ : ℝ | A < |ξ|} = Set.Ioi A ∪ Set.Iio (-A) := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hdisj : Disjoint (Set.Ioi A) (Set.Iio (-A)) :=
    Set.disjoint_left.mpr fun ξ h1 h2 => by
      simp only [Set.mem_Ioi, Set.mem_Iio] at h1 h2; linarith
  have hi_pos : IntegrableOn (fun ξ : ℝ => (1 / ξ ^ 2 : ℝ)) (Set.Ioi A) volume := by
    have h := integrableOn_Ioi_rpow_of_lt (a := -2) (c := A) (by norm_num) hA
    refine h.congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
    have hξp : 0 < ξ := lt_trans hA hξ
    change ξ ^ (-2 : ℝ) = (1 / ξ ^ 2 : ℝ)
    rw [one_div, Real.rpow_neg hξp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
      Real.rpow_natCast]
  have hval_pos : ∫ ξ in Set.Ioi A, (1 / ξ ^ 2 : ℝ) = 1 / A := by
    have hcongr : ∫ ξ in Set.Ioi A, (1 / ξ ^ 2 : ℝ) = ∫ ξ in Set.Ioi A, ξ ^ (-2 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
      have hξp : 0 < ξ := lt_trans hA hξ
      rw [one_div, Real.rpow_neg hξp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
        Real.rpow_natCast]
    rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num) hA]
    have hexp : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]; ring
  have hpre : Set.Iio (-A) = Neg.neg ⁻¹' Set.Ioi A := by
    ext ξ; simp only [Set.mem_Iio, Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  have hneg_eq : ∫ ξ in Set.Iio (-A), (1 / ξ ^ 2 : ℝ) = ∫ ξ in Set.Ioi A, (1 / ξ ^ 2 : ℝ) := by
    rw [hpre]
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun ξ : ℝ => (1 / ξ ^ 2 : ℝ)) (Set.Ioi A)
    simpa only [neg_sq] using hmp
  have hi_neg : IntegrableOn (fun ξ : ℝ => (1 / ξ ^ 2 : ℝ)) (Set.Iio (-A)) volume := by
    rw [hpre]
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun ξ : ℝ => (1 / ξ ^ 2 : ℝ))
      (s := Set.Ioi A)
    simpa only [Function.comp_def, neg_sq] using h.mpr hi_pos
  rw [hsplit, setIntegral_union hdisj measurableSet_Iio hi_pos hi_neg, hneg_eq, hval_pos]; ring

/-- **Exact 1D Plancherel + `C¹` Integration-by-Parts High-Frequency Tail Bound:**
for any `C¹` complex function `g : ℝ → ℂ` bounded by `M₀` with `‖deriv g‖ ≤ M₁` on `[-L/2, L/2]`,
and any cutoff `R > 0`, if `‖∫_{-L/2}^{L/2} exp(i lam t) g(t) dt‖ ≤ ε_R` for all `|lam| ≤ R`, then
`∫_{-L/2}^{L/2} ‖g t‖² dt ≤ (R / π) * ε_R² + (2 M₀ + L M₁)² / (π R)`. -/
theorem intervalIntegral_norm_sq_le_fourier_split_1D {L M₀ M₁ R ε_R : ℝ}
    (hL : 0 < L) (_hM₀ : 0 ≤ M₀) (_hM₁ : 0 ≤ M₁) (hR : 0 < R) (_hε : 0 ≤ ε_R)
    {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hgb : ∀ t ∈ Set.Icc (-L / 2) (L / 2), ‖g t‖ ≤ M₀)
    (hdb : ∀ t ∈ Set.Icc (-L / 2) (L / 2), ‖deriv g t‖ ≤ M₁)
    (hlow : ∀ lam ∈ Set.Icc (-R) R,
      ‖∫ t in (-L / 2)..(L / 2), Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ)) * g t‖ ≤ ε_R) :
    ∫ t in (-L / 2)..(L / 2), ‖g t‖ ^ 2 ≤
      (R / Real.pi) * ε_R ^ 2 + (2 * M₀ + L * M₁) ^ 2 / (Real.pi * R) := by
  let g_ind : ℝ → ℂ := (Set.Ioc (-L / 2) (L / 2)).indicator g
  have hg_int : Integrable g_ind volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (hg.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hg_l2 : MemLp g_ind 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable]
    have hsq : (fun t : ℝ => ‖g_ind t‖ ^ 2) =
        (Set.Ioc (-L / 2) (L / 2)).indicator (fun t => ‖g t‖ ^ 2) := by
      funext t; dsimp only [g_ind]
      by_cases ht : t ∈ Set.Ioc (-L / 2) (L / 2) <;> simp [ht]
    rw [hsq, integrable_indicator_iff measurableSet_Ioc]
    exact ((hg.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hplanch := integral_norm_sq_fourier_eq hg_int hg_l2
  have hrhs_eq : ∫ t : ℝ, ‖g_ind t‖ ^ 2 = ∫ t in (-L / 2)..(L / 2), ‖g t‖ ^ 2 := by
    have hnorm : (fun t : ℝ => ‖g_ind t‖ ^ 2) =
        (Set.Ioc (-L / 2) (L / 2)).indicator (fun t => ‖g t‖ ^ 2) := by
      funext t; dsimp only [g_ind]
      by_cases ht : t ∈ Set.Ioc (-L / 2) (L / 2) <;> simp [ht]
    rw [hnorm, integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (by linarith)]
  -- Express 𝓕 g_ind ξ as the partial Fourier integral at lam = -2π ξ
  have hFg_eq : ∀ ξ : ℝ, 𝓕 g_ind ξ =
      ∫ t in (-L / 2)..(L / 2),
        Complex.exp (Complex.I * (((-2 * Real.pi * ξ) * t : ℝ) : ℂ)) * g t :=
    fun ξ => by
      rw [Real.fourier_real_eq_integral_exp_smul]
      have hind : (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • g_ind t) =
          (Set.Ioc (-L / 2) (L / 2)).indicator
            (fun t => Complex.exp (Complex.I * (((-2 * Real.pi * ξ) * t : ℝ) : ℂ)) * g t) := by
        funext t; dsimp only [g_ind]; rw [smul_eq_mul]
        by_cases ht : t ∈ Set.Ioc (-L / 2) (L / 2)
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]; congr 2; push_cast; ring
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]
      rw [hind, integral_indicator measurableSet_Ioc,
        intervalIntegral.integral_of_le (by linarith)]
  -- Integration by parts gives ‖𝓕 g_ind ξ‖ ≤ (2 M₀ + L M₁) / (2 π |ξ|) for ξ ≠ 0
  have hibp : ∀ ξ : ℝ, ξ ≠ 0 →
      ‖𝓕 g_ind ξ‖ ≤ (2 * M₀ + L * M₁) / (2 * Real.pi * |ξ|) := fun ξ hξ => by
    set lam : ℝ := -2 * Real.pi * ξ
    have hlam : lam ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hξ
    have hlamC : (Complex.I * (lam : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hlam)
    let E : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ))
    have hE_d : ∀ t : ℝ, HasDerivAt E (Complex.I * (lam : ℂ) * E t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * ((lam * s : ℝ) : ℂ))
          (Complex.I * (lam : ℂ)) t := by
        have hr : HasDerivAt (fun s : ℝ => lam * s) lam t := by
          simpa using (hasDerivAt_id t).const_mul lam
        have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr
        simpa using hc.const_mul Complex.I
      simpa [E, mul_comm] using h1.cexp
    have hprod_d : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s => E s * g s)
          (Complex.I * (lam : ℂ) * E t * g t + E t * deriv g t) t := fun t _ =>
      (hE_d t).mul (hg.differentiable one_ne_zero t).hasDerivAt
    have hdg_c : Continuous (deriv g) := hg.continuous_deriv le_rfl
    have hE_c : Continuous E := Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_d
      ((((continuous_const.mul hE_c).mul hg.continuous).add (hE_c.mul hdg_c)).intervalIntegrable
        (-L / 2) (L / 2))
    have hsplit_int : ∫ t in (-L / 2)..(L / 2),
          (Complex.I * (lam : ℂ) * E t * g t + E t * deriv g t) =
        Complex.I * (lam : ℂ) * (∫ t in (-L / 2)..(L / 2), E t * g t) +
          ∫ t in (-L / 2)..(L / 2), E t * deriv g t := by
      have hi1 : IntervalIntegrable (fun t => Complex.I * (lam : ℂ) * E t * g t)
          volume (-L / 2) (L / 2) :=
        ((continuous_const.mul hE_c).mul hg.continuous).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => E t * deriv g t) volume (-L / 2) (L / 2) :=
        (hE_c.mul hdg_c).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_const_mul]
      congr 1; refine intervalIntegral.integral_congr fun t _ => by ring
    have hval : Complex.I * (lam : ℂ) * 𝓕 g_ind ξ =
        E (L / 2) * g (L / 2) - E (-L / 2) * g (-L / 2) -
          ∫ t in (-L / 2)..(L / 2), E t * deriv g t := by
      rw [hFg_eq ξ]
      have hsub : Complex.I * (lam : ℂ) * (∫ t in (-L / 2)..(L / 2), E t * g t) =
          E (L / 2) * g (L / 2) - E (-L / 2) * g (-L / 2) -
            ∫ t in (-L / 2)..(L / 2), E t * deriv g t := by
        linear_combination hftc - hsplit_int
      exact hsub
    have hEnorm : ∀ t : ℝ, ‖E t‖ = 1 := fun t => by
      dsimp only [E]; rw [Complex.norm_exp]; simp
    have htail_int : ‖∫ t in (-L / 2)..(L / 2), E t * deriv g t‖ ≤ L * M₁ := by
      have h1 : ‖∫ t in (-L / 2)..(L / 2), E t * deriv g t‖ ≤ M₁ * |L / 2 - -L / 2| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
          rw [Set.uIoc_of_le (by linarith)] at ht
          rw [norm_mul, hEnorm, one_mul]
          exact hdb t ⟨ht.1.le, ht.2⟩
      have hlen : |L / 2 - -L / 2| = L := by rw [show L / 2 - -L / 2 = L by ring, abs_of_pos hL]
      rw [hlen] at h1; linarith
    have hbd1 : ‖E (L / 2) * g (L / 2)‖ ≤ M₀ := by
      rw [norm_mul, hEnorm, one_mul]; exact hgb (L / 2) ⟨by linarith, le_rfl⟩
    have hbd2 : ‖E (-L / 2) * g (-L / 2)‖ ≤ M₀ := by
      rw [norm_mul, hEnorm, one_mul]; exact hgb (-L / 2) ⟨le_rfl, by linarith⟩
    have hnorm_eq : ‖Complex.I * (lam : ℂ) * 𝓕 g_ind ξ‖ = (2 * Real.pi * |ξ|) * ‖𝓕 g_ind ξ‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      dsimp only [lam]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos]
    have hprod_le : (2 * Real.pi * |ξ|) * ‖𝓕 g_ind ξ‖ ≤ 2 * M₀ + L * M₁ := by
      rw [← hnorm_eq, hval]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
      linarith
    rw [le_div_iff₀ (by positivity)]; linarith
  -- Split Plancherel integral into S := {|ξ| ≤ A} and Sᶜ := {A < |ξ|} where A = R / (2π)
  set A : ℝ := R / (2 * Real.pi)
  have hA : 0 < A := by positivity
  let S : Set ℝ := Set.Icc (-A) A
  have hS_m : MeasurableSet S := measurableSet_Icc
  have hF_l2_int : Integrable (fun ξ : ℝ => ‖𝓕 g_ind ξ‖ ^ 2) volume :=
    (memLp_two_fourier hg_int hg_l2).integrable_norm_pow two_ne_zero
  rw [← hrhs_eq, ← hplanch, ← integral_add_compl hS_m hF_l2_int]
  have hlow_int : ∫ ξ in S, ‖𝓕 g_ind ξ‖ ^ 2 ≤ (R / Real.pi) * ε_R ^ 2 := by
    have hfinS : volume S < ⊤ := by simp [S, Real.volume_Icc]
    have hvolS : (volume S).toReal = R / Real.pi := by
      dsimp only [S]; rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      dsimp only [A]; field_simp [Real.pi_ne_zero]; ring
    calc ∫ ξ in S, ‖𝓕 g_ind ξ‖ ^ 2
        ≤ ∫ _ξ in S, ε_R ^ 2 :=
          setIntegral_mono_on hF_l2_int.integrableOn
            (integrableOn_const (hs := hfinS.ne) (hC := by finiteness)) hS_m fun ξ hξ => by
              rw [hFg_eq ξ]
              have hlam_icc : -2 * Real.pi * ξ ∈ Set.Icc (-R) R := by
                have h1 : |ξ| ≤ A := abs_le.mpr hξ
                have h2 : |-2 * Real.pi * ξ| ≤ R := by
                  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                    abs_of_pos Real.pi_pos]
                  have hA_mul : 2 * Real.pi * A = R := by
                    dsimp only [A]; field_simp [Real.pi_ne_zero]
                  calc 2 * Real.pi * |ξ| ≤ 2 * Real.pi * A :=
                        mul_le_mul_of_nonneg_left h1 (by positivity)
                    _ = R := hA_mul
                exact abs_le.mp h2
              exact pow_le_pow_left₀ (norm_nonneg _) (hlow (-2 * Real.pi * ξ) hlam_icc) 2
      _ = (volume S).toReal * ε_R ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ = (R / Real.pi) * ε_R ^ 2 := by rw [hvolS]
  have hhigh_int : ∫ ξ in Sᶜ, ‖𝓕 g_ind ξ‖ ^ 2 ≤ (2 * M₀ + L * M₁) ^ 2 / (Real.pi * R) := by
    have hSc_eq : Sᶜ = {ξ : ℝ | A < |ξ|} := by
      ext ξ; simp only [S, Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, not_and_or, not_le,
        lt_abs]
      constructor
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (by linarith)
    rw [hSc_eq]
    have hmeas_out : MeasurableSet {ξ : ℝ | A < |ξ|} := hSc_eq ▸ hS_m.compl
    have hi_inv : IntegrableOn (fun ξ : ℝ => ((2 * M₀ + L * M₁) / (2 * Real.pi)) ^ 2 * (1 / ξ ^ 2))
        {ξ : ℝ | A < |ξ|} volume := by
      have hsplit : {ξ : ℝ | A < |ξ|} = Set.Ioi A ∪ Set.Iio (-A) := by
        ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by linarith)
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by linarith)
      have hi_pos : IntegrableOn (fun ξ : ℝ => (1 / ξ ^ 2 : ℝ)) (Set.Ioi A) volume := by
        have h := integrableOn_Ioi_rpow_of_lt (a := -2) (c := A) (by norm_num) hA
        refine h.congr_fun (fun ξ hξ => ?_) measurableSet_Ioi
        have hξp : 0 < ξ := lt_trans hA hξ
        change ξ ^ (-2 : ℝ) = (1 / ξ ^ 2 : ℝ)
        rw [one_div, Real.rpow_neg hξp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
          Real.rpow_natCast]
      have hpre : Set.Iio (-A) = Neg.neg ⁻¹' Set.Ioi A := by
        ext ξ; simp only [Set.mem_Iio, Set.mem_preimage, Set.mem_Ioi]
        constructor <;> intro h <;> linarith
      have hi_neg : IntegrableOn (fun ξ : ℝ => (1 / ξ ^ 2 : ℝ)) (Set.Iio (-A)) volume := by
        rw [hpre]
        have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun ξ : ℝ => (1 / ξ ^ 2 : ℝ))
          (s := Set.Ioi A)
        simpa only [Function.comp_def, neg_sq] using h.mpr hi_pos
      rw [hsplit]
      exact (hi_pos.union hi_neg).const_mul _
    calc ∫ ξ in {ξ : ℝ | A < |ξ|}, ‖𝓕 g_ind ξ‖ ^ 2
        ≤ ∫ ξ in {ξ : ℝ | A < |ξ|}, ((2 * M₀ + L * M₁) / (2 * Real.pi)) ^ 2 * (1 / ξ ^ 2) :=
          setIntegral_mono_on hF_l2_int.integrableOn hi_inv hmeas_out fun ξ hξ => by
            have hξ_ne : ξ ≠ 0 := fun h => by
              simp only [Set.mem_ofPred_eq, h, abs_zero] at hξ; linarith
            have h1 := hibp ξ hξ_ne
            have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            have heq : ((2 * M₀ + L * M₁) / (2 * Real.pi * |ξ|)) ^ 2 =
                ((2 * M₀ + L * M₁) / (2 * Real.pi)) ^ 2 * (1 / ξ ^ 2) := by
              rw [div_pow, div_pow, mul_pow, sq_abs]; field_simp [Real.pi_ne_zero, hξ_ne]
            rwa [heq] at h2
      _ = ((2 * M₀ + L * M₁) / (2 * Real.pi)) ^ 2 * ∫ ξ in {ξ : ℝ | A < |ξ|}, (1 / ξ ^ 2 : ℝ) :=
          integral_const_mul _ _
      _ = ((2 * M₀ + L * M₁) / (2 * Real.pi)) ^ 2 * (2 / A) := by
          rw [integral_inv_sq_outside hA]
      _ = (2 * M₀ + L * M₁) ^ 2 / (Real.pi * R) := by
          dsimp only [A]; field_simp [Real.pi_ne_zero, hR.ne']
  exact add_le_add hlow_int hhigh_int

/-- Explicit closed-form double-logarithmic potential stability prefactor for curved 3D DKSU. -/
noncomputable def dksuDoubleLogPotentialC (L lam₀ M₀ M₁ : ℝ) : ℝ :=
  let M_s := L * Real.exp (2 * lam₀ * L) * M₀
  L * Real.sqrt ((lam₀ * M_s ^ 2 + 6 * (2 * M₀ + L * M₁) ^ 2 / lam₀) / Real.pi)

/-- **Explicit Closed-Form Caro–Dos Santos Ferreira–Ruiz (2016) Double-Logarithmic Stability for
`q₁ - q₂` from Small-Frequency Partial Fourier Data (`|λ| ≤ λ₀`):**
if `dq : R3 → ℂ` is `C¹`, bounded by `M₀` with `‖∂₀ dq‖ ≤ M₁` on `Q_L`, and
`‖partialFourierX0 L dq lam y‖ ≤ δ` for all `|lam| ≤ λ₀` and `y ∈ [-L/2, L/2]²` with
`0 < δ` and `exp(exp 4) * δ ≤ M_s` (`M_s := L exp(2 λ₀ L) M₀`), then
`‖dq‖_{L²(Q_L)} ≤ dksuDoubleLogPotentialC L λ₀ M₀ M₁ · (log log (M_s / δ))^{-1/2}`! -/
theorem dksu_double_log_potential_stability_3D {L lam₀ M₀ M₁ δ : ℝ}
    (hL : 0 < L) (hlam₀ : 0 < lam₀) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hδ : 0 < δ)
    (hδ_small : Real.exp (Real.exp 4) * δ ≤ L * Real.exp (2 * lam₀ * L) * M₀)
    {dq : R3 → ℂ} (hdq : ContDiff ℝ 1 dq)
    (hM₀_bd : ∀ x₀ ∈ Set.Icc (-L / 2) (L / 2), ∀ y₀ ∈ Set.Icc (-L / 2) (L / 2),
      ∀ y₁ ∈ Set.Icc (-L / 2) (L / 2), ‖dq (mk3 x₀ y₀ y₁)‖ ≤ M₀)
    (hM₁_bd : ∀ x₀ ∈ Set.Icc (-L / 2) (L / 2), ∀ y₀ ∈ Set.Icc (-L / 2) (L / 2),
      ∀ y₁ ∈ Set.Icc (-L / 2) (L / 2), ‖dirDeriv b3 0 dq (mk3 x₀ y₀ y₁)‖ ≤ M₁)
    (hdata : ∀ lam ∈ Set.Icc (-lam₀) lam₀,
      ∀ y₀ ∈ Set.Icc (-L / 2) (L / 2), ∀ y₁ ∈ Set.Icc (-L / 2) (L / 2),
        ‖partialFourierX0 L dq lam (mk2 y₀ y₁)‖ ≤ δ) :
    let M_s := L * Real.exp (2 * lam₀ * L) * M₀
    Real.sqrt (∫ x in boxSetND b3 L, ‖dq x‖ ^ 2) ≤
      dksuDoubleLogPotentialC L lam₀ M₀ M₁ * (Real.log (Real.log (M_s / δ))) ^ (-(1 / 2 : ℝ)) := by
  intro M_s
  have hMs_pos : 0 < M_s := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hδ) hδ_small
  have hratio_ge : Real.exp (Real.exp 4) ≤ M_s / δ := (le_div_iff₀ hδ).mpr hδ_small
  have hT_ge : Real.exp 4 ≤ Real.log (M_s / δ) := by
    calc Real.exp 4 = Real.log (Real.exp (Real.exp 4)) := (Real.log_exp _).symm
      _ ≤ Real.log (M_s / δ) := Real.log_le_log (Real.exp_pos _) hratio_ge
  set T : ℝ := Real.log (M_s / δ)
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 4) hT_ge
  set Φ : ℝ := Real.log T
  have hΦ_ge4 : 4 ≤ Φ := by
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 4) hT_ge
  have hΦ_pos : 0 < Φ := by linarith
  have hδMs : δ ≤ M_s := by
    have h1 : (1 : ℝ) ≤ Real.exp (Real.exp 4) := Real.one_le_exp (Real.exp_pos 4).le
    nlinarith only [hδ_small, h1, hδ]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < 3 / 4 := lt_trans Real.log_two_lt_d9 (by norm_num)
  -- Explicit optimal Hadamard iteration count n and frequency cutoff R
  set n : ℕ := Nat.floor (Φ / (2 * Real.log 2))
  set R : ℝ := lam₀ + (n : ℝ) * (lam₀ / 4)
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hn_le : (n : ℝ) ≤ Φ / (2 * Real.log 2) := Nat.floor_le (by positivity)
  have hn_gt : Φ / (2 * Real.log 2) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hR_le : R ≤ lam₀ * Φ := by
    have h1 : (n : ℝ) / 4 ≤ Φ / 4 := by
      have : Φ / (2 * Real.log 2) ≤ Φ :=
        div_le_self hΦ_pos.le (by linarith)
      linarith
    dsimp only [R]
    nlinarith only [h1, hΦ_ge4, hlam₀]
  have hR_ge : lam₀ * Φ / 6 ≤ R := by
    have h1 : Φ / (3 / 2) ≤ (n : ℝ) + 1 := by
      have : Φ / (3 / 2) ≤ Φ / (2 * Real.log 2) :=
        div_le_div_of_nonneg_left hΦ_pos.le (by positivity) (by linarith)
      linarith
    dsimp only [R]
    nlinarith only [h1, hlam₀]
  -- Bound ε_R := δ^{(1/2)^n} M_s^{1 - (1/2)^n} ≤ M_s * exp(-√T)
  set p : ℝ := (1 / 2 : ℝ) ^ n
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_ge : T ^ (-(1 / 2 : ℝ)) ≤ p := by
    have h2n_le : (2 : ℝ) ^ n ≤ Real.sqrt T := by
      have hlog : (n : ℝ) * Real.log 2 ≤ Φ / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hn_le
        linarith
      calc (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        _ ≤ Real.exp (Φ / 2) := Real.exp_le_exp.mpr hlog
        _ = Real.sqrt T := by
            rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hT_pos]; congr 1; dsimp only [Φ]; ring
    have hinv : (Real.sqrt T)⁻¹ ≤ ((2 : ℝ) ^ n)⁻¹ :=
      inv_anti₀ (by positivity) h2n_le
    have hp_eq : p = ((2 : ℝ) ^ n)⁻¹ := by dsimp only [p]; rw [one_div, inv_pow]
    have hT_eq : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
      rw [Real.rpow_neg hT_pos.le, ← Real.sqrt_eq_rpow]
    rw [hp_eq, hT_eq]; exact hinv
  set ε_R : ℝ := δ ^ p * M_s ^ (1 - p)
  have hεR_nn : 0 ≤ ε_R := mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hMs_pos.le _)
  have hεR_le : ε_R ≤ M_s * Real.exp (-Real.sqrt T) := by
    have heq : ε_R = M_s * Real.exp (-p * T) := by
      dsimp only [ε_R, T]
      rw [Real.rpow_def_of_pos hδ, Real.rpow_def_of_pos hMs_pos, Real.log_div hMs_pos.ne' hδ.ne']
      conv_rhs => arg 1; rw [← Real.exp_log hMs_pos]
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [heq]
    have hexp_le : -p * T ≤ -Real.sqrt T := by
      have h1 : Real.sqrt T ≤ p * T := by
        have hsqrt : Real.sqrt T = T ^ (-(1 / 2 : ℝ)) * T := by
          rw [Real.rpow_neg hT_pos.le, ← Real.sqrt_eq_rpow,
            inv_mul_eq_div, eq_div_iff (Real.sqrt_pos.mpr hT_pos).ne', Real.mul_self_sqrt hT_pos.le]
        rw [hsqrt]; exact mul_le_mul_of_nonneg_right hp_ge hT_pos.le
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hMs_pos.le
  -- Elementary bound: (R / π) * ε_R² ≤ (lam₀ * M_s² / π) * Φ⁻¹
  have hlow_term : (R / Real.pi) * ε_R ^ 2 ≤ (lam₀ * M_s ^ 2 / Real.pi) * Φ⁻¹ := by
    have hsq_exp : Real.exp (-Real.sqrt T) ^ 2 = Real.exp (-(2 * Real.sqrt T)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_ge_2T : 2 * T ≤ Real.exp (2 * Real.sqrt T) := by
      have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * Real.sqrt T by positivity)
      have hsq : (2 * Real.sqrt T) ^ 2 / 2 = 2 * T := by
        rw [mul_pow, Real.sq_sqrt hT_pos.le]; ring
      nlinarith only [h2, hsq, Real.sqrt_nonneg T]
    have h2T_ge_Φ2 : Φ ^ 2 ≤ 2 * T := by
      have h2 := Real.quadratic_le_exp_of_nonneg hΦ_pos.le
      have hT_eq : Real.exp Φ = T := Real.exp_log hT_pos
      nlinarith only [h2, hT_eq, hΦ_pos]
    have hexp_le_inv : Real.exp (-(2 * Real.sqrt T)) ≤ (Φ ^ 2)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (h2T_ge_Φ2.trans hexp_ge_2T)
    have hRε2 : R * ε_R ^ 2 ≤ lam₀ * M_s ^ 2 * Φ⁻¹ := by
      have h1 : ε_R ^ 2 ≤ M_s ^ 2 * (Φ ^ 2)⁻¹ := by
        calc ε_R ^ 2 ≤ (M_s * Real.exp (-Real.sqrt T)) ^ 2 := pow_le_pow_left₀ hεR_nn hεR_le 2
          _ = M_s ^ 2 * Real.exp (-(2 * Real.sqrt T)) := by rw [mul_pow, hsq_exp]
          _ ≤ M_s ^ 2 * (Φ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hexp_le_inv (sq_nonneg _)
      calc R * ε_R ^ 2 ≤ (lam₀ * Φ) * (M_s ^ 2 * (Φ ^ 2)⁻¹) :=
            mul_le_mul hR_le h1 (sq_nonneg _) (by positivity)
        _ = lam₀ * M_s ^ 2 * Φ⁻¹ := by field_simp [hΦ_pos.ne']
    have hdiv : (R * ε_R ^ 2) / Real.pi ≤ (lam₀ * M_s ^ 2 * Φ⁻¹) / Real.pi :=
      div_le_div_of_nonneg_right hRε2 Real.pi_pos.le
    calc (R / Real.pi) * ε_R ^ 2 = (R * ε_R ^ 2) / Real.pi := by ring
      _ ≤ (lam₀ * M_s ^ 2 * Φ⁻¹) / Real.pi := hdiv
      _ = (lam₀ * M_s ^ 2 / Real.pi) * Φ⁻¹ := by ring
  -- High-frequency tail bound: (2 M₀ + L M₁)² / (π R) ≤ (6 (2 M₀ + L M₁)² / (π lam₀)) * Φ⁻¹
  have hhigh_term : (2 * M₀ + L * M₁) ^ 2 / (Real.pi * R) ≤
      (6 * (2 * M₀ + L * M₁) ^ 2 / (Real.pi * lam₀)) * Φ⁻¹ := by
    have h1 : Real.pi * (lam₀ * Φ / 6) ≤ Real.pi * R :=
      mul_le_mul_of_nonneg_left hR_ge Real.pi_pos.le
    calc (2 * M₀ + L * M₁) ^ 2 / (Real.pi * R)
        ≤ (2 * M₀ + L * M₁) ^ 2 / (Real.pi * (lam₀ * Φ / 6)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h1
      _ = (6 * (2 * M₀ + L * M₁) ^ 2 / (Real.pi * lam₀)) * Φ⁻¹ := by
          field_simp [Real.pi_ne_zero, hlam₀.ne', hΦ_pos.ne']
  -- Apply Hadamard + 1D Plancherel on EVERY x₀-line (y₀, y₁) ∈ [-L/2, L/2]²!
  set B_line : ℝ := ((lam₀ * M_s ^ 2 + 6 * (2 * M₀ + L * M₁) ^ 2 / lam₀) / Real.pi) * Φ⁻¹
  have hline : ∀ y₀ ∈ Set.Icc (-L / 2) (L / 2), ∀ y₁ ∈ Set.Icc (-L / 2) (L / 2),
      ∫ x₀ in (-L / 2)..(L / 2), ‖dq (mk3 x₀ y₀ y₁)‖ ^ 2 ≤ B_line := fun y₀ hy₀ y₁ hy₁ => by
    let y : R2 := mk2 y₀ y₁
    have hdiffC : Differentiable ℂ (fun z => partialFourierX0C L dq z y) :=
      partialFourierX0C_differentiable hL hdq.continuous y
    have hstripC : ∀ z : ℂ, |z.im| ≤ 4 * lam₀ → ‖partialFourierX0C L dq z y‖ ≤ M_s := fun z hz => by
      have hs := norm_partialFourierX0C_strip_le (f := dq) (y := y) hL
        (by positivity : 0 ≤ 4 * lam₀) hM₀
        (fun x₀ hx₀ => by dsimp only [y]; exact hM₀_bd x₀ hx₀ y₀ hy₀ y₁ hy₁) hz
      have harg : 4 * lam₀ * L / 2 = 2 * lam₀ * L := by ring
      rwa [harg] at hs
    have hpatchC : ∀ t ∈ Set.Icc (-lam₀) lam₀,
        ‖partialFourierX0C L dq (t : ℂ) y‖ ≤ δ := fun t ht => by
      rw [partialFourierX0C_ofReal]
      exact hdata t ht y₀ hy₀ y₁ hy₁
    have hhad := hadamard_interval_expand_iter hdiffC (by positivity : 0 < 4 * lam₀) hδ.le hδMs
      hlam₀ le_rfl (by linarith) hpatchC hstripC n
    let g : ℝ → ℂ := fun x₀ => dq (mk3 x₀ y₀ y₁)
    have hg_c1 : ContDiff ℝ 1 g :=
      hdq.comp (contDiff_mk3 (n := 1) contDiff_id contDiff_const contDiff_const)
    have hdg_bd : ∀ x₀ ∈ Set.Icc (-L / 2) (L / 2), ‖deriv g x₀‖ ≤ M₁ := fun x₀ hx₀ => by
      have hline_d : HasDerivAt (fun t : ℝ => mk3 t y₀ y₁) (b3 0) x₀ := by
        have hfun : (fun t : ℝ => mk3 t y₀ y₁) = fun t => mk3 0 y₀ y₁ + t • b3 0 := by
          funext t; ext j; match j with
          | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
          | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
          | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
        rw [hfun]
        simpa using ((hasDerivAt_id x₀).smul_const (b3 0)).const_add (mk3 0 y₀ y₁)
      have hcomp := (hdq.differentiable one_ne_zero (mk3 x₀ y₀ y₁)).hasFDerivAt.comp_hasDerivAt x₀
        hline_d
      change ‖deriv (dq ∘ fun t => mk3 t y₀ y₁) x₀‖ ≤ M₁
      rw [hcomp.deriv]
      exact hM₁_bd x₀ hx₀ y₀ hy₀ y₁ hy₁
    have hlow_g : ∀ lam ∈ Set.Icc (-R) R,
        ‖∫ t in (-L / 2)..(L / 2), Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ)) * g t‖ ≤ ε_R :=
      fun lam hlam => by
        have hmem : lam ∈ Set.Icc (-lam₀ - (n : ℝ) * (lam₀ / 4)) (lam₀ + (n : ℝ) * (lam₀ / 4)) := by
          dsimp only [R] at hlam; exact ⟨by linarith [hlam.1], hlam.2⟩
        have h1 := hhad lam hmem
        rw [partialFourierX0C_ofReal] at h1
        exact h1
    have hsplit := intervalIntegral_norm_sq_le_fourier_split_1D hL hM₀ hM₁ hR_pos hεR_nn hg_c1
      (fun x₀ hx₀ => hM₀_bd x₀ hx₀ y₀ hy₀ y₁ hy₁) hdg_bd hlow_g
    calc ∫ x₀ in (-L / 2)..(L / 2), ‖g x₀‖ ^ 2
        ≤ (R / Real.pi) * ε_R ^ 2 + (2 * M₀ + L * M₁) ^ 2 / (Real.pi * R) := hsplit
      _ ≤ (lam₀ * M_s ^ 2 / Real.pi) * Φ⁻¹ +
          (6 * (2 * M₀ + L * M₁) ^ 2 / (Real.pi * lam₀)) * Φ⁻¹ :=
          add_le_add hlow_term hhigh_term
      _ = B_line := by dsimp only [B_line]; field_simp [Real.pi_ne_zero, hlam₀.ne']
  -- Integrate over Q_L via Fubini (integral_boxSetND_3D_real) and take sqrt!
  have hnorm_c : Continuous (fun x : R3 => ‖dq x‖ ^ 2) := (hdq.continuous.norm).pow 2
  have hbox_eq : ∫ x in boxSetND b3 L, ‖dq x‖ ^ 2 =
      ∫ y₀ in (-L / 2)..(L / 2), ∫ y₁ in (-L / 2)..(L / 2),
        ∫ x₀ in (-L / 2)..(L / 2), ‖dq (mk3 x₀ y₀ y₁)‖ ^ 2 := by
    have h3 := integral_boxSetND_3D_real hL hnorm_c
    -- Permute iterated box integral from (x₀, y₀, y₁) to (y₀, y₁, x₀) via MeasureTheory Fubini
    have hpt3_eq : ∀ u₀ u₁ z : ℝ, pt3 (u₀ • e2 0 + u₁ • e2 1) z = mk3 u₀ u₁ z := fun u₀ u₁ z => by
      ext j; match j with
      | 0 => simp [pt3, mk3, e2, b3, EuclideanSpace.basisFun_apply]
      | 1 => simp [pt3, mk3, e2, b3, EuclideanSpace.basisFun_apply]
      | 2 => simp [pt3, mk3, e2, b3, EuclideanSpace.basisFun_apply]
    simp_rw [hpt3_eq] at h3
    rw [h3]
    have hc3 : Continuous (fun p : (ℝ × ℝ) × ℝ => ‖dq (mk3 p.1.1 p.1.2 p.2)‖ ^ 2) := by
      have hmk : Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) := by
        have heq : (fun p : (ℝ × ℝ) × ℝ => mk3 p.1.1 p.1.2 p.2) =
            fun p => p.1.1 • b3 0 + p.1.2 • b3 1 + p.2 • b3 2 := by
          funext p; ext j; match j with
          | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
          | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
          | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
        rw [heq]; fun_prop
      exact hnorm_c.comp hmk
    have hc_z : Continuous (fun p : ℝ × ℝ => ∫ z in (-L / 2)..(L / 2), ‖dq (mk3 p.1 p.2 z)‖ ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc3 _ _
    let μI : Measure ℝ := volume.restrict (Set.Ioc (-L / 2) (L / 2))
    have hle_L : -L / 2 ≤ L / 2 := by linarith
    have hswap1 : ∫ x₀ in (-L / 2)..(L / 2), ∫ y₀ in (-L / 2)..(L / 2),
          ∫ y₁ in (-L / 2)..(L / 2), ‖dq (mk3 x₀ y₀ y₁)‖ ^ 2 =
        ∫ y₀ in (-L / 2)..(L / 2), ∫ x₀ in (-L / 2)..(L / 2),
          ∫ y₁ in (-L / 2)..(L / 2), ‖dq (mk3 x₀ y₀ y₁)‖ ^ 2 := by
      simp_rw [intervalIntegral.integral_of_le hle_L]
      have hμprod : μI.prod μI =
          volume.restrict (Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2)) := by
        dsimp only [μI]; rw [Measure.prod_restrict]; rfl
      have hint : Integrable (fun p : ℝ × ℝ => ∫ y₁ in Set.Ioc (-L / 2) (L / 2),
          ‖dq (mk3 p.1 p.2 y₁)‖ ^ 2) (μI.prod μI) := by
        have hcongr : (fun p : ℝ × ℝ => ∫ y₁ in Set.Ioc (-L / 2) (L / 2),
            ‖dq (mk3 p.1 p.2 y₁)‖ ^ 2) = fun p => ∫ z in (-L / 2)..(L / 2),
            ‖dq (mk3 p.1 p.2 z)‖ ^ 2 := funext fun p => (intervalIntegral.integral_of_le hle_L).symm
        rw [hcongr, hμprod]
        exact (hc_z.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      exact MeasureTheory.integral_integral_swap hint
    rw [hswap1]
    refine intervalIntegral.integral_congr fun y₀ _ => ?_
    simp_rw [intervalIntegral.integral_of_le hle_L]
    have hc_y0 : Continuous (fun p : ℝ × ℝ => ‖dq (mk3 p.1 y₀ p.2)‖ ^ 2) :=
      hc3.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
    have hint2 : Integrable (fun p : ℝ × ℝ => ‖dq (mk3 p.1 y₀ p.2)‖ ^ 2) (μI.prod μI) := by
      have hμprod : μI.prod μI =
          volume.restrict (Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2)) := by
        dsimp only [μI]; rw [Measure.prod_restrict]; rfl
      rw [hμprod]
      exact (hc_y0.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint2
  have hbox_le : ∫ x in boxSetND b3 L, ‖dq x‖ ^ 2 ≤ L ^ 2 * B_line := by
    rw [hbox_eq]
    have hc3' : Continuous (fun p : (ℝ × ℝ) × ℝ => ‖dq (mk3 p.2 p.1.1 p.1.2)‖ ^ 2) := by
      have hmk : Continuous (fun p : (ℝ × ℝ) × ℝ => mk3 p.2 p.1.1 p.1.2) := by
        have heq : (fun p : (ℝ × ℝ) × ℝ => mk3 p.2 p.1.1 p.1.2) =
            fun p => p.2 • b3 0 + p.1.1 • b3 1 + p.1.2 • b3 2 := by
          funext p; ext j; match j with
          | 0 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
          | 1 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
          | 2 => simp [mk3, b3, EuclideanSpace.basisFun_apply]
        rw [heq]; fun_prop
      exact hnorm_c.comp hmk
    have hc_y : Continuous (fun p : ℝ × ℝ =>
        ∫ x₀ in (-L / 2)..(L / 2), ‖dq (mk3 x₀ p.1 p.2)‖ ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc3' _ _
    have hc_y0 : Continuous (fun y₀ : ℝ => ∫ y₁ in (-L / 2)..(L / 2),
        ∫ x₀ in (-L / 2)..(L / 2), ‖dq (mk3 x₀ y₀ y₁)‖ ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_y _ _
    have hinner : ∀ y₀ ∈ Set.Icc (-L / 2) (L / 2),
        (∫ y₁ in (-L / 2)..(L / 2), ∫ x₀ in (-L / 2)..(L / 2), ‖dq (mk3 x₀ y₀ y₁)‖ ^ 2) ≤
          L * B_line := fun y₀ hy₀ => by
      calc ∫ y₁ in (-L / 2)..(L / 2), ∫ x₀ in (-L / 2)..(L / 2), ‖dq (mk3 x₀ y₀ y₁)‖ ^ 2
          ≤ ∫ _y₁ in (-L / 2)..(L / 2), B_line :=
            intervalIntegral.integral_mono_on (by linarith)
              ((hc_y.comp
                ((continuous_const (y := y₀)).prodMk continuous_id)).intervalIntegrable _ _)
              intervalIntegrable_const fun y₁ hy₁ => hline y₀ hy₀ y₁ hy₁
        _ = L * B_line := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    calc ∫ y₀ in (-L / 2)..(L / 2), ∫ y₁ in (-L / 2)..(L / 2),
            ∫ x₀ in (-L / 2)..(L / 2), ‖dq (mk3 x₀ y₀ y₁)‖ ^ 2
        ≤ ∫ _y₀ in (-L / 2)..(L / 2), L * B_line :=
          intervalIntegral.integral_mono_on (by linarith) (hc_y0.intervalIntegrable _ _)
            intervalIntegrable_const hinner
      _ = L ^ 2 * B_line := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc Real.sqrt (∫ x in boxSetND b3 L, ‖dq x‖ ^ 2)
      ≤ Real.sqrt (L ^ 2 * B_line) := Real.sqrt_le_sqrt hbox_le
    _ = dksuDoubleLogPotentialC L lam₀ M₀ M₁ * Φ ^ (-(1 / 2 : ℝ)) := by
        dsimp only [B_line, dksuDoubleLogPotentialC]
        rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le,
          Real.sqrt_mul (by
            positivity : 0 ≤ (lam₀ * M_s ^ 2 + 6 * (2 * M₀ + L * M₁) ^ 2 / lam₀) / Real.pi),
          Real.rpow_neg hΦ_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
        ring

/-! ### 3D. Curved 3D CTA elliptic potential-to-conformal-factor stability & DKSU master rate -/

/-- **Curved 3D CTA Elliptic Potential-to-Conformal-Factor `L²` Stability:**
if `c₁, c₂` are `C²` conformal factors (`0 < c_min ≤ c_k ≤ C_max`) agreeing on `∂Q_L`, and
`μ : R2 → ℝ` is `C²` with `μ_min ≤ μ ≤ μ_max`, then
`‖c₁ - c₂‖_{L²(Q_L)} ≤ (C_max² e^{2 μ_max} L² / (6 c_min min(e^{2 μ_min}, 1))) ·
‖ctaPotential μ c₁ - ctaPotential μ c₂‖_{L²(Q_L)}`! -/
theorem cta_potential_to_conformal_L2_stability_3D {L c_min C_max μ_min μ_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    (hμ_bd : ∀ y : R2, μ_min ≤ μ y ∧ μ y ≤ μ_max)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 2 c₁) (hc₂ : ContDiff ℝ 2 c₂)
    (hc₁_bd : ∀ x : R3, c_min ≤ c₁ x ∧ c₁ x ≤ C_max)
    (hc₂_bd : ∀ x : R3, c_min ≤ c₂ x ∧ c₂ x ≤ C_max)
    (hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      c₁ (boxPoint b3 j (L / 2) y) = c₂ (boxPoint b3 j (L / 2) y) ∧
      c₁ (boxPoint b3 j (-L / 2) y) = c₂ (boxPoint b3 j (-L / 2) y)) :
    Real.sqrt (∫ x in boxSetND b3 L, (c₁ x - c₂ x) ^ 2) ≤
      (C_max ^ 2 * Real.exp (2 * μ_max) * L ^ 2 /
          (6 * c_min * min (Real.exp (2 * μ_min)) 1)) *
        Real.sqrt (∫ x in boxSetND b3 L, ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖ ^ 2) := by
  have hc₁pos : ∀ x, 0 < c₁ x := fun x => lt_of_lt_of_le hc_min (hc₁_bd x).1
  have hc₂pos : ∀ x, 0 < c₂ x := fun x => lt_of_lt_of_le hc_min (hc₂_bd x).1
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hc₁_bd 0).1.trans (hc₁_bd 0).2)
  let s₁ := realCondSqrt c₁
  let s₂ := realCondSqrt c₂
  have hs₁ : ContDiff ℝ 2 s₁ := contDiff_realCondSqrt hc₁ hc₁pos
  have hs₂ : ContDiff ℝ 2 s₂ := contDiff_realCondSqrt hc₂ hc₂pos
  let r : R3 → ℝ := fun x => Real.sqrt (c₁ x) / Real.sqrt (c₂ x) - 1
  have hr_c2 : ContDiff ℝ 2 r :=
    ((hc₁.sqrt fun x => (hc₁pos x).ne').div (hc₂.sqrt fun x => (hc₂pos x).ne')
      fun x => (Real.sqrt_pos.mpr (hc₂pos x)).ne').sub contDiff_const
  have hrc : ContDiff ℝ 2 (fun x => (r x : ℂ)) := Complex.ofRealCLM.contDiff.comp hr_c2
  have hr_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      r (boxPoint b3 j (L / 2) y) = 0 ∧ r (boxPoint b3 j (-L / 2) y) = 0 := fun j y hy => by
    obtain ⟨hp, hn⟩ := hbdry j y hy
    exact ⟨by dsimp [r]; rw [hp, div_self (Real.sqrt_pos.mpr (hc₂pos _)).ne', sub_self],
      by dsimp [r]; rw [hn, div_self (Real.sqrt_pos.mpr (hc₂pos _)).ne', sub_self]⟩
  -- Step 1: Exact Liouville PDE for r = √c₁ / √c₂ - 1:
  -- div(ctaAnisoMat μ c₂ ∇r) = s₂ * e^{2μ} * (q₁ - q₂) * s₁
  have hpde : ∀ x : R3,
      divAnisoOpND b3 (ctaAnisoMat μ c₂) (fun y => (r y : ℂ)) x =
        s₂ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
          ((ctaPotential μ c₁ x - ctaPotential μ c₂ x) * s₁ x) := fun x => by
    have heq : (fun y : R3 => (r y : ℂ)) = fun y => s₁ y / s₂ y - 1 := by
      funext y; simp [r, s₁, s₂, realCondSqrt]
    rw [heq]
    have hdrop1 : divAnisoOpND b3 (ctaAnisoMat μ c₂) (fun y => s₁ y / s₂ y - 1) x =
        divAnisoOpND b3 (ctaAnisoMat μ c₂) (fun y => s₁ y / s₂ y) x := by
      unfold divAnisoOpND
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfn : (fun y : R3 => ∑ j : Fin 3, ctaAnisoMat μ c₂ y i j *
            dirDeriv b3 j (fun z => s₁ z / s₂ z - 1) y) =
          fun y => ∑ j : Fin 3, ctaAnisoMat μ c₂ y i j *
            dirDeriv b3 j (fun z => s₁ z / s₂ z) y := by
        funext y; refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hdd : DifferentiableAt ℝ (fun z => s₁ z / s₂ z) y := by
          have h1 : (fun z => s₁ z / s₂ z) = fun z => s₁ z * (s₂ z)⁻¹ :=
            funext fun _ => div_eq_mul_inv _ _
          rw [h1]
          exact (hs₁.differentiable (by norm_num) y).mul
            ((hs₂.differentiable (by norm_num) y).inv (realCondSqrt_ne_zero hc₂pos y))
        rw [dirDeriv_sub b3 j hdd (differentiableAt_const _)]
        have hc0 : dirDeriv b3 j (fun _ : R3 => (1 : ℂ)) y = 0 := by unfold dirDeriv; simp
        rw [hc0, sub_zero]
      rw [hfn]
    rw [hdrop1, cta_liouville_eq hμ hc₂ hc₂pos hs₁ x]
    unfold ctaPotential
    have hsn1 : s₁ x ≠ 0 := realCondSqrt_ne_zero hc₁pos x
    change s₂ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
        (ctaLaplacian μ s₁ x - ctaLaplacian μ s₂ x / s₂ x * s₁ x) =
      s₂ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
        ((ctaLaplacian μ s₁ x / s₁ x - ctaLaplacian μ s₂ x / s₂ x) * s₁ x)
    congr 1; field_simp [hsn1]
  -- Step 2: Green's first identity with zero boundary flux
  have hgreen := box_aniso_greens_first_identity_ND b3 hL (contDiff_ctaAnisoMat hμ hc₂) hrc hrc
  have hfl0 : boxAnisoOutwardFluxND b3 L (ctaAnisoMat μ c₂) (fun y => (r y : ℂ))
      (fun y => (r y : ℂ)) = 0 := by
    unfold boxAnisoOutwardFluxND
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [setIntegral_congr_fun (measurableSet_boxCube 2 L) (g := fun _ => (0 : ℂ)) fun y hy => by
      obtain ⟨hp, hn⟩ := hr_bdry j y hy; simp [hp, hn]]
    simp
  rw [hfl0] at hgreen
  have hdir_real : ∀ (j : Fin 3) (x : R3),
      dirDeriv b3 j (fun y => (r y : ℂ)) x = ((fderiv ℝ r x (b3 j) : ℝ) : ℂ) := fun j x => by
    unfold dirDeriv
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp x
      (hr_c2.differentiable (by norm_num) x).hasFDerivAt).fderiv
    change fderiv ℝ (Complex.ofRealCLM ∘ r) x (b3 j) = _
    rw [h1]; rfl
  have hdr_c : ∀ j : Fin 3, Continuous (fun x => fderiv ℝ r x (b3 j)) := fun j =>
    (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
      ((hr_c2.of_le (by norm_num)).continuous_fderiv one_ne_zero)
  have hint_r : ∀ {φ : R3 → ℝ}, Continuous φ → IntegrableOn φ (boxSetND b3 L) volume :=
    fun hφ => by
      simpa [Complex.ofReal_re] using
        (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hφ)).re
  have hreal_c : Continuous (fun x : R3 =>
      c₂ x * (Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
        (fderiv ℝ r x (b3 1)) ^ 2 + (fderiv ℝ r x (b3 2)) ^ 2)) :=
    hc₂.continuous.mul (((Real.continuous_exp.comp
      (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous))).mul
      ((hdr_c 0).pow 2)).add ((hdr_c 1).pow 2) |>.add ((hdr_c 2).pow 2))
  have hlhs_eq : ∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        ctaAnisoMat μ c₂ x i j * dirDeriv b3 i (fun y => (r y : ℂ)) x *
          dirDeriv b3 j (fun y => (r y : ℂ)) x =
      ((∫ x in boxSetND b3 L,
        c₂ x * (Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
          (fderiv ℝ r x (b3 1)) ^ 2 + (fderiv ℝ r x (b3 2)) ^ 2) : ℝ) : ℂ) := by
    change _ = Complex.ofRealCLM (∫ x in boxSetND b3 L,
      c₂ x * (Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
        (fderiv ℝ r x (b3 1)) ^ 2 + (fderiv ℝ r x (b3 2)) ^ 2))
    rw [← Complex.ofRealCLM.integral_comp_comm (hint_r hreal_c)]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    change _ = (((c₂ x * (Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
      (fderiv ℝ r x (b3 1)) ^ 2 + (fderiv ℝ r x (b3 2)) ^ 2)) : ℝ) : ℂ)
    simp only [Fin.sum_univ_three, ctaAnisoMat, anisoRealToC, ctaAnisoMatR, Matrix.of_apply,
      hdir_real, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_zero,
      Complex.ofReal_one]
    ring
  have hrhs_eq : ∫ x in boxSetND b3 L, (r x : ℂ) * divAnisoOpND b3 (ctaAnisoMat μ c₂)
        (fun y => (r y : ℂ)) x =
      -((∫ x in boxSetND b3 L,
        c₂ x * (Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
          (fderiv ℝ r x (b3 1)) ^ 2 + (fderiv ℝ r x (b3 2)) ^ 2) : ℝ) : ℂ) := by
    have hpot_c0 : ∀ {c : R3 → ℝ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) →
        Continuous (ctaPotential μ c) := fun {c} hc hcp => by
      have hs : ContDiff ℝ 2 (realCondSqrt c) :=
        Complex.ofRealCLM.contDiff.comp (hc.sqrt fun x => (hcp x).ne')
      have hd1 : ∀ j : Fin 3, ContDiff ℝ 1 (dirDeriv b3 j (realCondSqrt c)) := fun j =>
        ((contDiff_succ_iff_fderiv_apply (n := 1)).mp
          (show ContDiff ℝ (1 + 1) (realCondSqrt c) from hs)).2.2 (b3 j)
      have hd2 : ∀ j : Fin 3, Continuous (dirDeriv b3 j (dirDeriv b3 j (realCondSqrt c))) :=
        fun j => (ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp
          ((hd1 j).continuous_fderiv one_ne_zero)
      have hexp : Continuous (fun x : R3 => ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp
            (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous)))
      unfold ctaPotential ctaLaplacian
      exact ((hd2 0).add (hexp.mul ((hd2 1).add (hd2 2)))).div hs.continuous
        (realCondSqrt_ne_zero hcp)
    have hdiv_c : Continuous (fun x => (r x : ℂ) *
        divAnisoOpND b3 (ctaAnisoMat μ c₂) (fun y => (r y : ℂ)) x) := by
      have heq : (fun x => (r x : ℂ) * divAnisoOpND b3 (ctaAnisoMat μ c₂) (fun y => (r y : ℂ)) x) =
          fun x => (r x : ℂ) * (s₂ x * ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ) *
            ((ctaPotential μ c₁ x - ctaPotential μ c₂ x) * s₁ x)) :=
        funext fun x => by rw [hpde x]
      rw [heq]
      exact (Complex.continuous_ofReal.comp hr_c2.continuous).mul
        (((hs₂.continuous.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous))))).mul
          (((hpot_c0 hc₁ hc₁pos).sub (hpot_c0 hc₂ hc₂pos)).mul hs₁.continuous)))
    have hquad_c : Continuous (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
        ctaAnisoMat μ c₂ x i j * dirDeriv b3 i (fun y => (r y : ℂ)) x *
          dirDeriv b3 j (fun y => (r y : ℂ)) x) := by
      have heq : (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
          ctaAnisoMat μ c₂ x i j * dirDeriv b3 i (fun y => (r y : ℂ)) x *
            dirDeriv b3 j (fun y => (r y : ℂ)) x) =
          fun x => ((c₂ x * (Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
            (fderiv ℝ r x (b3 1)) ^ 2 + (fderiv ℝ r x (b3 2)) ^ 2) : ℝ) : ℂ) := funext fun x => by
        simp only [Fin.sum_univ_three, ctaAnisoMat, anisoRealToC, ctaAnisoMatR, Matrix.of_apply,
          hdir_real, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
          Complex.ofReal_zero, Complex.ofReal_one]
        ring
      rw [heq]; exact Complex.continuous_ofReal.comp hreal_c
    have hsplit : (∫ x in boxSetND b3 L, (r x : ℂ) *
          divAnisoOpND b3 (ctaAnisoMat μ c₂) (fun y => (r y : ℂ)) x) +
        (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
          ctaAnisoMat μ c₂ x i j * dirDeriv b3 i (fun y => (r y : ℂ)) x *
            dirDeriv b3 j (fun y => (r y : ℂ)) x) = 0 := by
      rw [← integral_add (integrableOn_boxSetND_of_continuous b3 L hdiv_c)
        (integrableOn_boxSetND_of_continuous b3 L hquad_c)]
      exact hgreen
    rw [← hlhs_eq]; linear_combination hsplit
  -- Step 3: Coercivity lower bound & Cauchy-Schwarz upper bound!
  set m_μ : ℝ := min (Real.exp (2 * μ_min)) 1
  have hmμ_pos : 0 < m_μ := lt_min (Real.exp_pos _) zero_lt_one
  set G2 : ℝ := ∫ x in boxSetND b3 L, ∑ j : Fin 3, (fderiv ℝ r x (b3 j)) ^ 2
  set R2_int : ℝ := ∫ x in boxSetND b3 L, (r x) ^ 2
  set Q2 : ℝ := ∫ x in boxSetND b3 L, ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖ ^ 2
  have hG2_nn : 0 ≤ G2 := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR2_nn : 0 ≤ R2_int :=
    setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hQ2_nn : 0 ≤ Q2 := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hcoer : c_min * m_μ * G2 ≤
      ∫ x in boxSetND b3 L, c₂ x * (Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
        (fderiv ℝ r x (b3 1)) ^ 2 + (fderiv ℝ r x (b3 2)) ^ 2) := by
    dsimp only [G2]
    rw [← integral_const_mul]
    have hc_l : Continuous (fun x : R3 =>
        c_min * m_μ * ∑ j : Fin 3, (fderiv ℝ r x (b3 j)) ^ 2) := by
      have h1 := hdr_c; fun_prop
    have hc_r : Continuous (fun x : R3 =>
        c₂ x * (Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
          (fderiv ℝ r x (b3 1)) ^ 2 + (fderiv ℝ r x (b3 2)) ^ 2)) := by
      have h1 := hdr_c
      have h2 : Continuous (fun x : R3 => Real.exp (2 * μ (yz2 x))) :=
        Real.continuous_exp.comp (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous))
      have h3 := hc₂.continuous; fun_prop
    refine setIntegral_mono_on (hint_r hc_l) (hint_r hc_r)
      (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [Fin.sum_univ_three]
    have he_ge : m_μ ≤ Real.exp (2 * μ (yz2 x)) :=
      (min_le_left _ _).trans (Real.exp_le_exp.mpr (by linarith [(hμ_bd (yz2 x)).1]))
    have h1_ge : m_μ ≤ 1 := min_le_right _ _
    have hc2_ge : c_min ≤ c₂ x := (hc₂_bd x).1
    have hsum_ge : m_μ * ((fderiv ℝ r x (b3 0)) ^ 2 + (fderiv ℝ r x (b3 1)) ^ 2 +
        (fderiv ℝ r x (b3 2)) ^ 2) ≤
        Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
          (fderiv ℝ r x (b3 1)) ^ 2 + (fderiv ℝ r x (b3 2)) ^ 2 := by
      nlinarith only [he_ge, h1_ge, sq_nonneg (fderiv ℝ r x (b3 0)),
        sq_nonneg (fderiv ℝ r x (b3 1)), sq_nonneg (fderiv ℝ r x (b3 2))]
    calc c_min * m_μ * ((fderiv ℝ r x (b3 0)) ^ 2 + (fderiv ℝ r x (b3 1)) ^ 2 +
            (fderiv ℝ r x (b3 2)) ^ 2)
        = c_min * (m_μ * ((fderiv ℝ r x (b3 0)) ^ 2 + (fderiv ℝ r x (b3 1)) ^ 2 +
            (fderiv ℝ r x (b3 2)) ^ 2)) := by ring
      _ ≤ c₂ x * (Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
            (fderiv ℝ r x (b3 1)) ^ 2 + (fderiv ℝ r x (b3 2)) ^ 2) :=
          mul_le_mul hc2_ge hsum_ge (by positivity) (hc₂pos x).le
  -- Upper bound via norm of RHS + Cauchy-Schwarz!
  have hpot_c : ∀ {c : R3 → ℝ}, ContDiff ℝ 2 c → (∀ x, 0 < c x) → Continuous (ctaPotential μ c) :=
    fun {c} hc hcp => by
      unfold ctaPotential ctaLaplacian
      have hs := contDiff_realCondSqrt hc hcp
      have hd : ∀ j : Fin 3, Continuous (dirDeriv b3 j (dirDeriv b3 j (realCondSqrt c))) := fun j =>
        (ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp
          ((contDiff_dirDeriv b3 j hs).continuous_fderiv one_ne_zero)
      have hexp : Continuous (fun x : R3 => ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous)))
      exact ((hd 0).add (hexp.mul ((hd 1).add (hd 2)))).div hs.continuous (realCondSqrt_ne_zero hcp)
  have hdq_c : Continuous (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) :=
    (hpot_c hc₁ hc₁pos).sub (hpot_c hc₂ hc₂pos)
  have hupper : ∫ x in boxSetND b3 L, c₂ x * (Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
        (fderiv ℝ r x (b3 1)) ^ 2 + (fderiv ℝ r x (b3 2)) ^ 2) ≤
      C_max * Real.exp (2 * μ_max) * (Real.sqrt R2_int * Real.sqrt Q2) := by
    have hnn_int : 0 ≤ ∫ x in boxSetND b3 L,
        c₂ x * (Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
          (fderiv ℝ r x (b3 1)) ^ 2 + (fderiv ℝ r x (b3 2)) ^ 2) :=
      le_trans (mul_nonneg (by positivity) hG2_nn) hcoer
    have hnorm_lhs : ∫ x in boxSetND b3 L,
          c₂ x * (Real.exp (2 * μ (yz2 x)) * (fderiv ℝ r x (b3 0)) ^ 2 +
            (fderiv ℝ r x (b3 1)) ^ 2 + (fderiv ℝ r x (b3 2)) ^ 2) =
        ‖∫ x in boxSetND b3 L, (r x : ℂ) * divAnisoOpND b3 (ctaAnisoMat μ c₂)
          (fun y => (r y : ℂ)) x‖ := by
      rw [hrhs_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn_int]
    rw [hnorm_lhs]
    have hnorm_int : ‖∫ x in boxSetND b3 L, (r x : ℂ) * divAnisoOpND b3 (ctaAnisoMat μ c₂)
          (fun y => (r y : ℂ)) x‖ ≤
        C_max * Real.exp (2 * μ_max) *
          ∫ x in boxSetND b3 L, |r x| * ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖ := by
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdiv_c : Continuous (fun x => (r x : ℂ) * divAnisoOpND b3 (ctaAnisoMat μ c₂)
          (fun y => (r y : ℂ)) x) := by
        simp_rw [hpde]
        have hexp : Continuous (fun x : R3 => ((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (hμ.continuous.comp contDiff_yz2.continuous)))
        exact (Complex.continuous_ofReal.comp hr_c2.continuous).mul
          ((hs₂.continuous.mul hexp).mul (hdq_c.mul hs₁.continuous))
      refine setIntegral_mono_on (integrableOn_boxSetND_of_continuous b3 L hdiv_c).norm
        (hint_r (continuous_const.mul (hr_c2.continuous.abs.mul hdq_c.norm)))
        (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [hpde x, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hs1_n : ‖s₁ x‖ ≤ Real.sqrt C_max := by
        dsimp only [s₁, realCondSqrt]; rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hc₁_bd x).2
      have hs2_n : ‖s₂ x‖ ≤ Real.sqrt C_max := by
        dsimp only [s₂, realCondSqrt]; rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hc₂_bd x).2
      have he_n : ‖((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ ≤ Real.exp (2 * μ_max) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by linarith [(hμ_bd (yz2 x)).2])
      have hprod : ‖s₂ x‖ * ‖((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ * ‖s₁ x‖ ≤
          C_max * Real.exp (2 * μ_max) := by
        calc ‖s₂ x‖ * ‖((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ * ‖s₁ x‖
            ≤ Real.sqrt C_max * Real.exp (2 * μ_max) * Real.sqrt C_max :=
              mul_le_mul (mul_le_mul hs2_n he_n (norm_nonneg _) (Real.sqrt_nonneg _)) hs1_n
                (norm_nonneg _) (by positivity)
          _ = C_max * Real.exp (2 * μ_max) := by
              rw [mul_right_comm, Real.mul_self_sqrt hC_pos.le]
      calc |r x| * (‖s₂ x‖ * ‖((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ *
              (‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖ * ‖s₁ x‖))
          = (‖s₂ x‖ * ‖((Real.exp (2 * μ (yz2 x)) : ℝ) : ℂ)‖ * ‖s₁ x‖) *
              (|r x| * ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖) := by ring
        _ ≤ C_max * Real.exp (2 * μ_max) *
              (|r x| * ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖) :=
            mul_le_mul_of_nonneg_right hprod (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    -- Cauchy-Schwarz for ∫ |r| * ‖dq‖ ≤ √R2_int * √Q2
    have hcs : ∫ x in boxSetND b3 L, |r x| * ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖ ≤
        Real.sqrt R2_int * Real.sqrt Q2 := by
      set B_cs := ∫ x in boxSetND b3 L, |r x| * ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖
      have hBnn : 0 ≤ B_cs := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
        mul_nonneg (abs_nonneg _) (norm_nonneg _)
      have hquad : ∀ t : ℝ, 0 ≤ R2_int * t ^ 2 + 2 * B_cs * t + Q2 := fun t => by
        have hnn : 0 ≤ ∫ x in boxSetND b3 L,
            (t * |r x| + ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖) ^ 2 :=
          setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
        have hexp : (fun x => (t * |r x| + ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖) ^ 2) =
            fun x => (t ^ 2 * (r x) ^ 2 +
              (2 * t) * (|r x| * ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖)) +
              ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖ ^ 2 := by
          funext x; have hsq : |r x| ^ 2 = (r x) ^ 2 := sq_abs _; nlinarith only [hsq]
        have hi1 : IntegrableOn (fun x => t ^ 2 * (r x) ^ 2) (boxSetND b3 L) volume :=
          hint_r (continuous_const.mul (hr_c2.continuous.pow 2))
        have hi2 : IntegrableOn (fun x =>
            (2 * t) * (|r x| * ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖))
            (boxSetND b3 L) volume :=
          hint_r (continuous_const.mul (hr_c2.continuous.abs.mul hdq_c.norm))
        have hi12 : IntegrableOn (fun x => t ^ 2 * (r x) ^ 2 +
            (2 * t) * (|r x| * ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖))
            (boxSetND b3 L) volume := hi1.add hi2
        have hi3 : IntegrableOn (fun x => ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖ ^ 2)
            (boxSetND b3 L) volume := hint_r (hdq_c.norm.pow 2)
        rw [hexp, integral_add hi12 hi3, integral_add hi1 hi2,
          integral_const_mul, integral_const_mul] at hnn
        linarith
      have hB2 : B_cs ^ 2 ≤ R2_int * Q2 := by
        by_cases hR0 : R2_int = 0
        · have hB0 : B_cs = 0 := by
            by_contra hne
            have := hquad (-(Q2 + 1) / (2 * B_cs))
            rw [hR0, zero_mul, zero_add] at this
            have hsimp : 2 * B_cs * (-(Q2 + 1) / (2 * B_cs)) = -(Q2 + 1) := by field_simp [hne]
            linarith
          simp [hR0, hB0]
        · have hRp : 0 < R2_int := lt_of_le_of_ne hR2_nn (Ne.symm hR0)
          have := hquad (-B_cs / R2_int)
          have hsimp : R2_int * (R2_int * (-B_cs / R2_int) ^ 2 + 2 * B_cs * (-B_cs / R2_int) + Q2) =
              R2_int * Q2 - B_cs ^ 2 := by field_simp [hR0]; ring
          nlinarith only [mul_nonneg hRp.le this, hsimp]
      exact (sq_le_sq₀ hBnn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
        (by rw [mul_pow, Real.sq_sqrt hR2_nn, Real.sq_sqrt hQ2_nn]; exact hB2)
    exact hnorm_int.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
  -- Step 4: 3D box Poincaré gives √R2_int ≤ (C_max e^{2μ_max} L² / (12 c_min m_μ)) √Q2
  have hpoin : R2_int ≤ (L ^ 2 / 12) * G2 := by
    have hp := box_poincare_ineq_ND b3 hL hr_c2 hr_bdry
    have h12 : L ^ 2 / (4 * ((2 + 1 : ℕ) : ℝ)) = L ^ 2 / 12 := by norm_num
    rw [h12] at hp
    exact hp
  have hR_le : Real.sqrt R2_int ≤
      (C_max * Real.exp (2 * μ_max) * L ^ 2 / (12 * c_min * m_μ)) * Real.sqrt Q2 := by
    have h1 : c_min * m_μ * R2_int ≤
        (L ^ 2 / 12) * (C_max * Real.exp (2 * μ_max) * (Real.sqrt R2_int * Real.sqrt Q2)) := by
      calc c_min * m_μ * R2_int
          ≤ c_min * m_μ * ((L ^ 2 / 12) * G2) := mul_le_mul_of_nonneg_left hpoin (by positivity)
        _ = (L ^ 2 / 12) * (c_min * m_μ * G2) := by ring
        _ ≤ (L ^ 2 / 12) * (C_max * Real.exp (2 * μ_max) * (Real.sqrt R2_int * Real.sqrt Q2)) :=
            mul_le_mul_of_nonneg_left (hcoer.trans hupper) (by positivity)
    by_cases hR0 : Real.sqrt R2_int = 0
    · rw [hR0]; positivity
    · have hRp : 0 < Real.sqrt R2_int := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
      have hsq : Real.sqrt R2_int * Real.sqrt R2_int = R2_int := Real.mul_self_sqrt hR2_nn
      have h1' : (c_min * m_μ * Real.sqrt R2_int) * Real.sqrt R2_int ≤
          ((L ^ 2 / 12) * (C_max * Real.exp (2 * μ_max) * Real.sqrt Q2)) * Real.sqrt R2_int := by
        calc (c_min * m_μ * Real.sqrt R2_int) * Real.sqrt R2_int
            = c_min * m_μ * (Real.sqrt R2_int * Real.sqrt R2_int) := by ring
          _ = c_min * m_μ * R2_int := by rw [hsq]
          _ ≤ (L ^ 2 / 12) * (C_max * Real.exp (2 * μ_max) * (Real.sqrt R2_int * Real.sqrt Q2)) :=
              h1
          _ = ((L ^ 2 / 12) * (C_max * Real.exp (2 * μ_max) * Real.sqrt Q2)) * Real.sqrt R2_int :=
              by ring
      have h2 : c_min * m_μ * Real.sqrt R2_int ≤
          (L ^ 2 / 12) * (C_max * Real.exp (2 * μ_max) * Real.sqrt Q2) :=
        le_of_mul_le_mul_right h1' hRp
      rw [show C_max * Real.exp (2 * μ_max) * L ^ 2 / (12 * c_min * m_μ) * Real.sqrt Q2 =
          ((L ^ 2 / 12) * (C_max * Real.exp (2 * μ_max) * Real.sqrt Q2)) / (c_min * m_μ) by
            field_simp [hc_min.ne', hmμ_pos.ne'],
        le_div_iff₀ (by positivity)]
      linarith
  -- Step 5: |c₁ - c₂| = (√c₁ + √c₂) √c₂ |r| ≤ 2 C_max |r|
  have hc_int_le : ∫ x in boxSetND b3 L, (c₁ x - c₂ x) ^ 2 ≤ (2 * C_max) ^ 2 * R2_int := by
    dsimp only [R2_int]
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_r ((hc₁.continuous.sub hc₂.continuous).pow 2))
      (hint_r (continuous_const.mul (hr_c2.continuous.pow 2))) (measurableSet_boxSetND b3 L)
      fun x _ => ?_
    have hident : c₁ x - c₂ x = (Real.sqrt (c₁ x) + Real.sqrt (c₂ x)) * Real.sqrt (c₂ x) * r x := by
      dsimp only [r]
      have hne := (Real.sqrt_pos.mpr (hc₂pos x)).ne'
      have hs1 := Real.sq_sqrt (hc₁pos x).le
      have hs2 := Real.sq_sqrt (hc₂pos x).le
      field_simp [hne]
      nlinarith only [hs1, hs2]
    have hfac : |(Real.sqrt (c₁ x) + Real.sqrt (c₂ x)) * Real.sqrt (c₂ x)| ≤ 2 * C_max := by
      rw [abs_of_nonneg (by positivity)]
      calc (Real.sqrt (c₁ x) + Real.sqrt (c₂ x)) * Real.sqrt (c₂ x)
          ≤ (Real.sqrt C_max + Real.sqrt C_max) * Real.sqrt C_max :=
            mul_le_mul
              (add_le_add (Real.sqrt_le_sqrt (hc₁_bd x).2) (Real.sqrt_le_sqrt (hc₂_bd x).2))
              (Real.sqrt_le_sqrt (hc₂_bd x).2) (Real.sqrt_nonneg _) (by positivity)
        _ = 2 * C_max := by
            have h := Real.mul_self_sqrt hC_pos.le; linarith
    rw [hident, mul_pow]
    calc ((Real.sqrt (c₁ x) + Real.sqrt (c₂ x)) * Real.sqrt (c₂ x)) ^ 2 * r x ^ 2
        = |(Real.sqrt (c₁ x) + Real.sqrt (c₂ x)) * Real.sqrt (c₂ x)| ^ 2 * r x ^ 2 := by rw [sq_abs]
      _ ≤ (2 * C_max) ^ 2 * r x ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hfac 2) (sq_nonneg _)
  calc Real.sqrt (∫ x in boxSetND b3 L, (c₁ x - c₂ x) ^ 2)
      ≤ Real.sqrt ((2 * C_max) ^ 2 * R2_int) := Real.sqrt_le_sqrt hc_int_le
    _ = 2 * C_max * Real.sqrt R2_int := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ 2 * C_max * ((C_max * Real.exp (2 * μ_max) * L ^ 2 / (12 * c_min * m_μ)) * Real.sqrt Q2) :=
        mul_le_mul_of_nonneg_left hR_le (by positivity)
    _ = (C_max ^ 2 * Real.exp (2 * μ_max) * L ^ 2 / (6 * c_min * m_μ)) * Real.sqrt Q2 := by
        field_simp [hc_min.ne', hmμ_pos.ne']; ring

/-- **Full Smooth Curved-Manifold DKSU (Caro–Dos Santos Ferreira–Ruiz 2016) Explicit Closed-Form
Double-Logarithmic Stability (`O((log log(M_s / δ))^{-1/2})`):**
combines `dksu_double_log_potential_stability_3D` with `cta_potential_to_conformal_L2_stability_3D`
to give a 100% explicit closed-form double-logarithmic `L²(Q_L)` stability estimate for `c₁ - c₂`
on curved 3D CTA manifolds `g_c = c² (dx₀² + e^{2 μ(x₁, x₂)} (dx₁² + dx₂²))`. -/
theorem dksu_curved_anisotropic_double_log_stability_3D
    {L lam₀ c_min C_max μ_min μ_max M₀ M₁ δ : ℝ}
    (hL : 0 < L) (hlam₀ : 0 < lam₀) (hc_min : 0 < c_min)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hδ : 0 < δ)
    (hδ_small : Real.exp (Real.exp 4) * δ ≤ L * Real.exp (2 * lam₀ * L) * M₀)
    {μ : R2 → ℝ} (hμ : ContDiff ℝ 2 μ)
    (hμ_bd : ∀ y : R2, μ_min ≤ μ y ∧ μ y ≤ μ_max)
    {c₁ c₂ : R3 → ℝ} (hc₁ : ContDiff ℝ 3 c₁) (hc₂ : ContDiff ℝ 3 c₂)
    (hc₁_bd : ∀ x : R3, c_min ≤ c₁ x ∧ c₁ x ≤ C_max)
    (hc₂_bd : ∀ x : R3, c_min ≤ c₂ x ∧ c₂ x ≤ C_max)
    (hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      c₁ (boxPoint b3 j (L / 2) y) = c₂ (boxPoint b3 j (L / 2) y) ∧
      c₁ (boxPoint b3 j (-L / 2) y) = c₂ (boxPoint b3 j (-L / 2) y))
    (hM₀_bd : ∀ x₀ ∈ Set.Icc (-L / 2) (L / 2), ∀ y₀ ∈ Set.Icc (-L / 2) (L / 2),
      ∀ y₁ ∈ Set.Icc (-L / 2) (L / 2),
        ‖ctaPotential μ c₁ (mk3 x₀ y₀ y₁) - ctaPotential μ c₂ (mk3 x₀ y₀ y₁)‖ ≤ M₀)
    (hM₁_bd : ∀ x₀ ∈ Set.Icc (-L / 2) (L / 2), ∀ y₀ ∈ Set.Icc (-L / 2) (L / 2),
      ∀ y₁ ∈ Set.Icc (-L / 2) (L / 2),
        ‖dirDeriv b3 0 (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) (mk3 x₀ y₀ y₁)‖ ≤ M₁)
    (hdata : ∀ lam ∈ Set.Icc (-lam₀) lam₀,
      ∀ y₀ ∈ Set.Icc (-L / 2) (L / 2), ∀ y₁ ∈ Set.Icc (-L / 2) (L / 2),
        ‖partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) lam (mk2 y₀ y₁)‖ ≤
          δ) :
    let M_s := L * Real.exp (2 * lam₀ * L) * M₀
    Real.sqrt (∫ x in boxSetND b3 L, (c₁ x - c₂ x) ^ 2) ≤
      (C_max ^ 2 * Real.exp (2 * μ_max) * L ^ 2 / (6 * c_min * min (Real.exp (2 * μ_min)) 1)) *
        dksuDoubleLogPotentialC L lam₀ M₀ M₁ *
        (Real.log (Real.log (M_s / δ))) ^ (-(1 / 2 : ℝ)) := by
  intro M_s
  have hc₁pos : ∀ x, 0 < c₁ x := fun x => lt_of_lt_of_le hc_min (hc₁_bd x).1
  have hc₂pos : ∀ x, 0 < c₂ x := fun x => lt_of_lt_of_le hc_min (hc₂_bd x).1
  have hpot_c1 : ∀ {c : R3 → ℝ}, ContDiff ℝ 3 c → (∀ x, 0 < c x) →
      ContDiff ℝ 1 (ctaPotential μ c) := fun {c} hc hcp => by
    have hs : ContDiff ℝ 3 (realCondSqrt c) :=
      Complex.ofRealCLM.contDiff.comp (hc.sqrt fun x => (hcp x).ne')
    have hd1 : ∀ j : Fin 3, ContDiff ℝ 2 (dirDeriv b3 j (realCondSqrt c)) := fun j =>
      ((contDiff_succ_iff_fderiv_apply (n := 2)).mp
        (show ContDiff ℝ (2 + 1) (realCondSqrt c) from hs)).2.2 (b3 j)
    have hd2 : ∀ j : Fin 3,
        ContDiff ℝ 1 (dirDeriv b3 j (dirDeriv b3 j (realCondSqrt c))) := fun j =>
      ((contDiff_succ_iff_fderiv_apply (n := 1)).mp
        (show ContDiff ℝ (1 + 1) (dirDeriv b3 j (realCondSqrt c)) from hd1 j)).2.2 (b3 j)
    have hexp : ContDiff ℝ 1 (fun x : R3 => ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.mul ((hμ.of_le (by norm_num)).comp (contDiff_yz2.of_le le_top))).exp)
    have hinv_s : ContDiff ℝ 1 (fun x : R3 => (realCondSqrt c x)⁻¹) := by
      have heq : (fun x : R3 => (realCondSqrt c x)⁻¹) =
          fun x => (((Real.sqrt (c x))⁻¹ : ℝ) : ℂ) := funext fun x => by
        simp [realCondSqrt]
      rw [heq]
      exact Complex.ofRealCLM.contDiff.comp
        (((hc.of_le (by norm_num)).sqrt fun x => (hcp x).ne').inv
          fun x => (Real.sqrt_pos.mpr (hcp x)).ne')
    have hpot_eq : ctaPotential μ c =
        fun x => (dirDeriv b3 0 (dirDeriv b3 0 (realCondSqrt c)) x +
          ((Real.exp (-2 * μ (yz2 x)) : ℝ) : ℂ) *
            (dirDeriv b3 1 (dirDeriv b3 1 (realCondSqrt c)) x +
              dirDeriv b3 2 (dirDeriv b3 2 (realCondSqrt c)) x)) * (realCondSqrt c x)⁻¹ :=
      funext fun x => by unfold ctaPotential ctaLaplacian; exact div_eq_mul_inv _ _
    rw [hpot_eq]
    exact ((hd2 0).add (hexp.mul ((hd2 1).add (hd2 2)))).mul hinv_s
  have hdq_c1 : ContDiff ℝ 1 (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x) :=
    (hpot_c1 hc₁ hc₁pos).sub (hpot_c1 hc₂ hc₂pos)
  have hell := cta_potential_to_conformal_L2_stability_3D hL hc_min hμ hμ_bd
    (hc₁.of_le (by norm_num)) (hc₂.of_le (by norm_num)) hc₁_bd hc₂_bd hbdry
  have hpot := dksu_double_log_potential_stability_3D hL hlam₀ hM₀ hM₁ hδ hδ_small hdq_c1
    hM₀_bd hM₁_bd hdata
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hc₁_bd 0).1.trans (hc₁_bd 0).2)
  have hmμ_pos : 0 < min (Real.exp (2 * μ_min)) 1 := lt_min (Real.exp_pos _) zero_lt_one
  calc Real.sqrt (∫ x in boxSetND b3 L, (c₁ x - c₂ x) ^ 2)
      ≤ (C_max ^ 2 * Real.exp (2 * μ_max) * L ^ 2 / (6 * c_min * min (Real.exp (2 * μ_min)) 1)) *
          Real.sqrt (∫ x in boxSetND b3 L, ‖ctaPotential μ c₁ x - ctaPotential μ c₂ x‖ ^ 2) := hell
    _ ≤ (C_max ^ 2 * Real.exp (2 * μ_max) * L ^ 2 / (6 * c_min * min (Real.exp (2 * μ_min)) 1)) *
          (dksuDoubleLogPotentialC L lam₀ M₀ M₁ *
            (Real.log (Real.log (M_s / δ))) ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpot (by positivity)
    _ = _ := by ring

/-- **Rough `C^{0,α}` Curved 3D CTA Double-Logarithmic Stability:**
wires `rough_cta_curved_anisotropic_stability_3D` (AH36) directly to the double-logarithmic
schedule `Φ = log log (M_s / δ)` from `dksu_curved_anisotropic_double_log_stability_3D`! -/
theorem rough_cta_double_log_stability_3D {L α β L_c C₀ M_s δ : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hβ : 0 < β) (hLc : 0 ≤ L_c) (hC₀ : 0 ≤ C₀)
    (hδ : 0 < δ) (hδ_small : Real.exp (Real.exp 1) * δ < M_s)
    {c₁ c₂ : R3 → ℝ} (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hhol₁ : ∀ x y : R3, |c₁ x - c₁ y| ≤ L_c * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x y : R3, |c₂ x - c₂ y| ≤ L_c * ‖x - y‖ ^ α)
    (hstab_moll : ∀ h > 0,
      Real.sqrt (∫ x in boxSetND b3 L, (mollify3D h c₁ x - mollify3D h c₂ x) ^ 2) ≤
        C₀ * h ^ (-β) * (Real.log (Real.log (M_s / δ))) ^ (-(1 / 2 : ℝ))) :
    Real.sqrt (∫ x in boxSetND b3 L, (c₁ x - c₂ x) ^ 2) ≤
      (2 * L ^ (3 / 2 : ℝ) * L_c * (Real.sqrt 3) ^ α + C₀) *
        (Real.log (Real.log (M_s / δ))) ^ (-(α * (1 / 2) / (α + β))) := by
  have hratio : Real.exp (Real.exp 1) < M_s / δ := (lt_div_iff₀ hδ).mpr hδ_small
  have hlog1 : Real.exp 1 < Real.log (M_s / δ) := by
    calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ < Real.log (M_s / δ) := Real.log_lt_log (Real.exp_pos _) hratio
  have hΦ : 0 < Real.log (Real.log (M_s / δ)) := by
    have h1 : (1 : ℝ) < Real.log (Real.log (M_s / δ)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (Real.log (M_s / δ)) := Real.log_lt_log (Real.exp_pos 1) hlog1
    linarith
  exact rough_cta_curved_anisotropic_stability_3D hL hα hβ (by norm_num : (0 : ℝ) < 1 / 2)
    hLc hC₀ hΦ hc₁ hc₂ hhol₁ hhol₂ hstab_moll

end ExplicitCurvedDKSUStability

/-! ## Section 4: Capstone -/

/-- **EXPLICIT CLOSED-FORM 3D ANISOTROPIC CALDERÓN STABILITY CAPSTONE (AH37):**
bundles explicit closed-form quantitative stability rates across all three provable regimes of
3D anisotropic Calderón:
1. **Zero-smoothness `C^{0,α}` boundary Lipschitz stability (`H^{1/2} → H^{-1/2}`)**
   (`rough_holder_aniso_bdry_lipschitz_stability_3D`) and **explicit Hölder boundary stability
   `O(ε^{α / (α + 2)})` (`H¹(∂Q_L)`)** (`rough_holder_aniso_bdry_holder_stability_3D`),
2. **Real-analytic interior `L²(Q_L)` Hölder stability** (`δ ^ ((1/2)^⌈4 L / r⌉)`,
   `real_analytic_aniso_interior_L2_holder_stability_3D`),
3. **Quantitative 2D curved Pestov attenuated X-ray stability under `K ≤ 0`**
   (`pestov_attenuated_xray_stability_2D`),
4. **Caro–Dos Santos Ferreira–Ruiz (2016) explicit closed-form curved 3D CTA double-logarithmic
   stability** (`dksu_curved_anisotropic_double_log_stability_3D`,
   `rough_cta_double_log_stability_3D`).

> **Honest Mathematical Scope:** General smooth or rough 3D anisotropic Calderón uniqueness and
> stability up to boundary-fixing diffeomorphism *without* real-analyticity or CTA/product
> geometric structure remains an open problem. -/
theorem explicit_anisotropic_calderon_stability_3D_capstone :
    (∀ {L α c_min C_max L_A ε : ℝ},
      0 < L → 0 < α → α ≤ 1 → 0 < c_min → 0 ≤ L_A → 0 ≤ ε →
      ∀ {A₁ A₂ : AnisoMatR 3},
        (∀ i j : Fin 3, Continuous (fun x => A₁ x i j)) →
        (∀ i j : Fin 3, Continuous (fun x => A₂ x i j)) →
        IsAnisoElliptic c_min C_max A₁ → IsAnisoElliptic c_min C_max A₂ →
      ∀ {x₀ : R2}, |x₀ 0| < L / 2 → |x₀ 1| < L / 2 →
        (A₁ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₁ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
          A₁ (pt3 x₀ (-L / 2)) 0 0 * A₁ (pt3 x₀ (-L / 2)) 1 1 -
            A₁ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1) →
        (A₂ (pt3 x₀ (-L / 2)) 0 2 = 0 ∧ A₂ (pt3 x₀ (-L / 2)) 1 2 = 0 ∧
          A₂ (pt3 x₀ (-L / 2)) 0 0 * A₂ (pt3 x₀ (-L / 2)) 1 1 -
            A₂ (pt3 x₀ (-L / 2)) 0 1 ^ 2 = 1) →
        (∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
          |A₁ x i j - A₁ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α) →
        (∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3,
          |A₂ x i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤ L_A * ‖x - pt3 x₀ (-L / 2)‖ ^ α) →
        (∀ (ξ : R2) (s : ℝ), ξ ≠ 0 → 0 < s → s ≤ 1 →
          |x₀ 0| + s < L / 2 → |x₀ 1| + s < L / 2 →
          ∃ u₁c u₁s u₂c u₂s : R3 → ℝ,
            ContDiff ℝ 2 u₁c ∧ ContDiff ℝ 2 u₁s ∧ ContDiff ℝ 2 u₂c ∧ ContDiff ℝ 2 u₂s ∧
            IsWeakAnisoHarmonic L A₁ u₁c ∧ IsWeakAnisoHarmonic L A₁ u₁s ∧
            IsWeakAnisoHarmonic L A₂ u₂c ∧ IsWeakAnisoHarmonic L A₂ u₂s ∧
            HasSameBdryTraceR L u₁c (roughWkbCosBdry L (L / 2) x₀ ξ s) ∧
            HasSameBdryTraceR L u₁s (roughWkbSinBdry L (L / 2) x₀ ξ s) ∧
            HasSameBdryTraceR L u₂c (roughWkbCosBdry L (L / 2) x₀ ξ s) ∧
            HasSameBdryTraceR L u₂s (roughWkbSinBdry L (L / 2) x₀ ξ s) ∧
            |(anisoWeakBilin L A₁ u₁c u₁c + anisoWeakBilin L A₁ u₁s u₁s) -
              (anisoWeakBilin L A₂ u₂c u₂c + anisoWeakBilin L A₂ u₂s u₂s)| ≤ ε) →
        ∀ i j : Fin 3, |A₁ (pt3 x₀ (-L / 2)) i j - A₂ (pt3 x₀ (-L / 2)) i j| ≤
          (anisoBdryInvConst c_min C_max / roughTanMass) * ε) ∧
    (∀ {L H r M δ : ℝ}, 0 < L → 0 < r → 4 * r ≤ H → 0 ≤ δ → δ ≤ 2 * M →
      ∀ {A₁ A₂ : AnisoMatR 3},
        (∀ i j : Fin 3, Continuous (fun x => A₁ x i j)) →
        (∀ i j : Fin 3, Continuous (fun x => A₂ x i j)) →
        (∀ (x₀ : R2) (i j : Fin 3), |x₀ 0| ≤ L / 2 → |x₀ 1| ≤ L / 2 →
          ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
            (∀ z ∈ Set.Icc (-L / 2) (L / 2),
              F (z : ℂ) = ((A₁ (pt3 x₀ z) i j - A₂ (pt3 x₀ z) i j : ℝ) : ℂ)) ∧
            (∀ z ∈ Set.Icc (-L / 2) (-L / 2 + 2 * r), ‖F (z : ℂ)‖ ≤ δ) ∧
            (∀ w : ℂ, |w.im| ≤ H → ‖F w‖ ≤ 2 * M)) →
        Real.sqrt (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3, (A₁ x i j - A₂ x i j) ^ 2) ≤
          3 * L ^ (3 / 2 : ℝ) * δ ^ ((1 / 2 : ℝ) ^ Nat.ceil (4 * L / r)) *
            (2 * M) ^ (1 - (1 / 2 : ℝ) ^ Nat.ceil (4 * L / r))) ∧
    (∀ {L D lam : ℝ}, 0 < L → lam ^ 2 * D ^ 2 ≤ 1 / 2 →
      ∀ {μ : R2 → ℝ}, ContDiff ℝ 3 μ →
        (∀ x ∈ Set.Icc (-L / 2) (L / 2), ∀ y ∈ Set.Icc (-L / 2) (L / 2),
          gaussCurv2D μ (mk2 x y) ≤ 0) →
      ∀ {u : R3 → ℝ}, ContDiff ℝ 3 u → IsPestovAdmissible L u →
        smNormSq L μ (vfV u) ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ (vfV u)) →
        smNormSq L μ u ≤ (D ^ 2 / 2) * smNormSq L μ (vfX μ u) →
      ∀ {f : R2 → ℝ}, Continuous f →
      ∀ {r : R3 → ℝ}, ContDiff ℝ 1 r →
        (∀ p : R3, vfX μ u p + lam * u p = -f (xy2 p) + r p) →
        2 * Real.pi * ∫ x in (-L / 2)..(L / 2), ∫ y in (-L / 2)..(L / 2),
            f (mk2 x y) ^ 2 * Real.exp (2 * μ (mk2 x y)) ≤
          3 * smNormSq L μ r + (15 / 2) * smNormSq L μ (vfV r)) ∧
    (∀ {L lam₀ c_min C_max μ_min μ_max M₀ M₁ δ : ℝ},
      0 < L → 0 < lam₀ → 0 < c_min → 0 ≤ M₀ → 0 ≤ M₁ → 0 < δ →
      Real.exp (Real.exp 4) * δ ≤ L * Real.exp (2 * lam₀ * L) * M₀ →
      ∀ {μ : R2 → ℝ}, ContDiff ℝ 2 μ →
        (∀ y : R2, μ_min ≤ μ y ∧ μ y ≤ μ_max) →
      ∀ {c₁ c₂ : R3 → ℝ}, ContDiff ℝ 3 c₁ → ContDiff ℝ 3 c₂ →
        (∀ x : R3, c_min ≤ c₁ x ∧ c₁ x ≤ C_max) →
        (∀ x : R3, c_min ≤ c₂ x ∧ c₂ x ≤ C_max) →
        (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
          c₁ (boxPoint b3 j (L / 2) y) = c₂ (boxPoint b3 j (L / 2) y) ∧
          c₁ (boxPoint b3 j (-L / 2) y) = c₂ (boxPoint b3 j (-L / 2) y)) →
        (∀ x₀ ∈ Set.Icc (-L / 2) (L / 2), ∀ y₀ ∈ Set.Icc (-L / 2) (L / 2),
          ∀ y₁ ∈ Set.Icc (-L / 2) (L / 2),
            ‖ctaPotential μ c₁ (mk3 x₀ y₀ y₁) - ctaPotential μ c₂ (mk3 x₀ y₀ y₁)‖ ≤ M₀) →
        (∀ x₀ ∈ Set.Icc (-L / 2) (L / 2), ∀ y₀ ∈ Set.Icc (-L / 2) (L / 2),
          ∀ y₁ ∈ Set.Icc (-L / 2) (L / 2),
            ‖dirDeriv b3 0 (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x)
              (mk3 x₀ y₀ y₁)‖ ≤ M₁) →
        (∀ lam ∈ Set.Icc (-lam₀) lam₀,
          ∀ y₀ ∈ Set.Icc (-L / 2) (L / 2), ∀ y₁ ∈ Set.Icc (-L / 2) (L / 2),
            ‖partialFourierX0 L (fun x => ctaPotential μ c₁ x - ctaPotential μ c₂ x)
              lam (mk2 y₀ y₁)‖ ≤ δ) →
        Real.sqrt (∫ x in boxSetND b3 L, (c₁ x - c₂ x) ^ 2) ≤
          (C_max ^ 2 * Real.exp (2 * μ_max) * L ^ 2 /
              (6 * c_min * min (Real.exp (2 * μ_min)) 1)) *
            dksuDoubleLogPotentialC L lam₀ M₀ M₁ *
            (Real.log (Real.log ((L * Real.exp (2 * lam₀ * L) * M₀) / δ))) ^ (-(1 / 2 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L α c_min C_max L_A ε hL hα0 hα1 hcm hLA hε A₁ A₂ hA1 hA2 hE1 hE2 x₀ hx0 hx1
      hb1 hb2 hh1 hh2 hdtn
    exact rough_holder_aniso_bdry_lipschitz_stability_3D hL hα0 hα1 hcm hLA hε hA1 hA2 hE1 hE2
      hx0 hx1 hb1 hb2 hh1 hh2 hdtn
  · intro L H r M δ hL hr h4r hδ hδM A₁ A₂ hA1 hA2 hext
    exact real_analytic_aniso_interior_L2_holder_stability_3D hL hr h4r hδ hδM hA1 hA2 hext
  · intro L D lam hL hsm μ hμ hK u hu hadm hpV hpU f hf r hr htr
    exact pestov_attenuated_xray_stability_2D hL hsm hμ hK hu hadm hpV hpU hf hr htr
  · intro L lam₀ c_min C_max μ_min μ_max M₀ M₁ δ hL hlam hcm hM0 hM1 hδ hds μ hμ hμb c₁ c₂
      hc1 hc2 hc1b hc2b hb h0 h1 hd
    exact dksu_curved_anisotropic_double_log_stability_3D hL hlam hcm hM0 hM1 hδ hds hμ hμb
      hc1 hc2 hc1b hc2b hb h0 h1 hd

end MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D
