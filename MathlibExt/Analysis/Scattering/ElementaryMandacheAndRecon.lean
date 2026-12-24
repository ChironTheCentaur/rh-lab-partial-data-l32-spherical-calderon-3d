/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import MathlibExt.Analysis.Scattering.ElementaryWiring2D
public import MathlibExt.Analysis.Scattering.ElementaryConstants3D
public import MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D

/-!
# Elementary 2D forward/Mandache constants and zero-existential 3D Mandache optimality (AG6)

This module closes the remaining non-elementary gaps left in 2D data-only reconstruction,
2D nonlinear Mandache optimality, and 3D nonlinear Mandache optimality:

1. **Elementary 2D forward Lipschitz constant and elementary-step 2D reconstruction (Section 1):**
   `NoisyDataReconstruction2D.fwdConst` still contained the unevaluated lintegral `greenL2Mass`,
   `volume X`, `‖farFieldCoeff2D k‖` and `explicitResolventBound2D`. We prove
   `fwdConst_le_elem : fwdConst k hR X M ≤ elemFwdConst2D k R M`, giving
   `norm_ffData_sub_le_elemFwd` and `norm_ffData2D_sub_le_elemFwd`. We also build
   `elemRecon2D` and `elemRecon2DArcs`, whose candidate net step `elemNetStep2D` uses
   `elemFwdConst2D` instead of `fwdConst`, removing `greenL2Mass` even from the reconstruction
   grid while preserving the elementary full-aperture and open-arc rates.
2. **100% elementary 2D nonlinear Mandache optimality and two-sided sharpness (Section 2):**
   `MandacheNonlinearOptimality2D` left `explicitResolventBound2D`, `volume (ballX ρ)` and
   `‖obsConst k‖` inside `mandacheConst2D`, `mandacheC₄` and `mandacheNoise2D`. Running AF5a's
   `exists_exp_decay_partition` and `mandache_entropy_log_minimax_lower_bound` directly with the
   elementary upper bounds `elemClassTail2D` and `elemClassCoef2D` yields purely elementary
   `elemMandacheConst2D`, `elemMandacheC4_2D` and `elemMandacheNoise2D`, culminating in the
   two-sided elementary theorems `logType_sharp2D_full_elementary` and
   `logType_sharp2D_arcs_full_elementary`.
3. **Explicit radial polynomial bump in 3D (Section 3):**
   `NonlinearMandacheOptimality3D` used `ContDiffBump` and an existential constant `bumpConst m`
   (`(exists_baseBump_bound m).choose`) for the `Cᵐ` derivative bound, plus
   `(volume : Measure R3).real (closedBall 0 1)` inside `pktSepConst`. We construct an explicit
   radial polynomial `Cᵐ` bump `elemPolyBump3D m x = posPow (m + 1) (1 - 9 ‖x‖²)` supported in
   `ball 0 (1/3)` with `(3/4)^{m+1} ≤ elemPolyBump3D m x` on `closedBall 0 (1/6)` and explicit
   uniform derivative bound `‖Dʲ (elemPolyBump3D m) x‖ ≤ elemBumpConst3D m := (18 · 2^m)^{m+1}`
   for all `j ≤ m` and `x ∈ ℝ³` (proved via `norm_iteratedFDeriv_mul_le`).
4. **100% closed-form 3D nonlinear Mandache optimality (Section 4):**
   Combining the explicit polynomial bump packing (`elemBumpConst3D m ≤ M`) and the elementary
   3D resolvent bound (`elemResolventBound3D`) inside AF5a's covering and minimax engines yields
   `nonlinear_mandache_log_lower_bound_3D_closed_form`,
   `nonlinear_no_holder_from_directions_3D_closed_form`, and
   `nonlinear_no_holder_reconstruction_3D_closed_form` with zero existential constants,
   zero `ContDiffBump`, zero `volume`, and zero unevaluated integrals or suprema.

No existing file is changed. All results use only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon

open MeasureTheory Filter Topology Metric Set Finset
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Elementary 2D forward constant and elementary-step reconstruction -/

section ElemFwd2D

open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D
open MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability
open MathlibExt.Analysis.Scattering.ElementaryConstants2D
open MathlibExt.Analysis.Scattering.NoisyDataReconstruction2D
open MathlibExt.Analysis.Scattering.ElementaryWiring2D

/-- Elementary upper bound for `NoisyDataReconstruction2D.opSqConst k R`:
`k⁴ · elemGreenL2Mass2D k R`. -/
def elemOpSqConst2D (k R : ℝ) : ℝ := k ^ 4 * elemGreenL2Mass2D k R

theorem elemOpSqConst2D_nonneg {k R : ℝ} (hR : 0 ≤ R) : 0 ≤ elemOpSqConst2D k R :=
  mul_nonneg (by positivity) (elemGreenL2Mass2D_nonneg hR)

theorem opSqConst_le_elem {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R) :
    opSqConst k R ≤ elemOpSqConst2D k R := by
  unfold opSqConst elemOpSqConst2D
  have hk4 : ‖((k ^ 2 : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (k ^ 4) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg k), ← ENNReal.ofReal_pow (sq_nonneg k)]
    congr 1; ring
  have hle : ‖((k ^ 2 : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) * greenL2Mass k R ≤
      ENNReal.ofReal (k ^ 4 * elemGreenL2Mass2D k R) := by
    rw [hk4, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (greenL2Mass_le_elem hk hR) zero_le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (elemGreenL2Mass2D_nonneg hR)))

/-- **100% elementary 2D forward Lipschitz constant** dominating `fwdConst k hR X M` for every
`X ⊆ closedBall 0 R`: no `greenL2Mass`, no `volume`, no `‖farFieldCoeff2D‖`, and no
`explicitResolventBound2D`. -/
def elemFwdConst2D (k R M : ℝ) : ℝ :=
  1 / Real.sqrt (8 * Real.pi * k) * k ^ 2 *
    (elemResolventBound2D k R M * (Real.sqrt Real.pi * R)) *
    (1 + Real.sqrt Real.pi * R * M * elemResolventBound2D k R M *
      Real.sqrt (elemOpSqConst2D k R))

theorem elemFwdConst2D_nonneg {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    0 ≤ elemFwdConst2D k R M := by
  have hπ := Real.pi_pos
  have hΛ := (elemResolventBound2D_pos hk hR hM).le
  have h1 : 0 ≤ Real.sqrt Real.pi * R * M * elemResolventBound2D k R M *
      Real.sqrt (elemOpSqConst2D k R) := by positivity
  unfold elemFwdConst2D; positivity

/-- `fwdConst k hR X M ≤ elemFwdConst2D k R M` for any `X ⊆ closedBall 0 R`. -/
theorem fwdConst_le_elem {k : ℝ} (hk : 0 < k) {X : Set R2} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R2) R) {M : ℝ} (hM : 0 ≤ M) :
    fwdConst k hR X M ≤ elemFwdConst2D k R M := by
  have hπ := Real.pi_pos
  have hvol : (volume X).toReal ≤ (volume (ballX R)).toReal :=
    ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono hXsub)
  have hV : (volume X).toReal ^ (1 / 2 : ℝ) ≤ Real.sqrt Real.pi * R :=
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hvol (by norm_num)).trans_eq
      (volume_ballX_toReal_rpow hR.le)
  have hV0 : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hΛ0 := (explicitResolventBound2D_pos hR hk hM).le
  have hΛ := explicitResolventBound2D_le_elem hk hR hM
  have hΛe := (elemResolventBound2D_pos hk hR hM).le
  have hS := Real.sqrt_le_sqrt (opSqConst_le_elem hk hR.le)
  unfold fwdConst elemFwdConst2D
  rw [norm_farFieldCoeff2D k]
  gcongr

/-- **Elementary 2D forward Lipschitz bound on `L²(X)`:** for passive `η₁, η₂ ∈ L²(X)` with
`‖ηⱼ‖_∞ ≤ M`, `|A_{η₁}(θ; θ') - A_{η₂}(θ; θ')| ≤ elemFwdConst2D k R M · ‖η₁ - η₂‖`. -/
theorem norm_ffData_sub_le_elemFwd {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X)
    {R : ℝ} (hXsub : X ⊆ closedBall (0 : R2) R) (hR : 0 < R) (η₁ η₂ : Lp ℂ 2 (volX X))
    {M : ℝ} (hM : 0 ≤ M) (hB₁ : ∀ᵐ y ∂volX X, ‖(η₁ : R2 → ℂ) y‖ ≤ M)
    (hB₂ : ∀ᵐ y ∂volX X, ‖(η₂ : R2 → ℂ) y‖ ≤ M)
    (hp₁ : ∀ᵐ y ∂volX X, 0 ≤ ((η₁ : R2 → ℂ) y).im)
    (hp₂ : ∀ᵐ y ∂volX X, 0 ≤ ((η₂ : R2 → ℂ) y).im) (θ θ' : R2) :
    ‖ffData hk hX hXsub η₁ θ θ' - ffData hk hX hXsub η₂ θ θ'‖ ≤
      elemFwdConst2D k R M * ‖η₁ - η₂‖ :=
  (norm_ffData_sub_le_fwd hk hX hXsub hR η₁ η₂ hM hB₁ hB₂ hp₁ hp₂ θ θ').trans
    (mul_le_mul_of_nonneg_right (fwdConst_le_elem hk hR hXsub hM) (norm_nonneg _))

/-- **Elementary 2D forward Lipschitz bound for contrasts on `ℂ`:** for bounded passive `η₁, η₂`
on `D_ρ` with `|ηⱼ| ≤ M` and `|η₁ - η₂| ≤ D`, the far fields differ by at most
`elemFwdConst2D k ρ M · (√π ρ · D)`. -/
theorem norm_ffData2D_sub_le_elemFwd {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}
    (h₁ : IsBddc ρ η₁) (h₂ : IsBddc ρ η₂) (M : ℝ≥0) (hM₁ : ∀ z, ‖η₁ z‖ ≤ M)
    (hM₂ : ∀ z, ‖η₂ z‖ ≤ M) (hp₁ : ∀ z, 0 ≤ (η₁ z).im) (hp₂ : ∀ z, 0 ≤ (η₂ z).im)
    {D : ℝ} (hD : 0 ≤ D) (hd : ∀ z, ‖η₁ z - η₂ z‖ ≤ D) (θ θ' : R2) :
    ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤
      elemFwdConst2D k ρ M * (Real.sqrt Real.pi * ρ * D) := by
  have h1 := norm_ffData2D_sub_le_fwd hk hρ h₁ h₂ M hM₁ hM₂ hp₁ hp₂ hD hd θ θ'
  rw [volume_ballX_toReal_rpow hρ.le] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (fwdConst_le_elem hk hρ (ballX_subset ρ) M.2) (by have := Real.pi_pos; positivity))

/-- Elementary sup-norm forward constant at bound `2M`: `elemFwdConst2D k ρ (2M) · (√π ρ)`. -/
def elemFwdSup2D (k ρ M : ℝ) : ℝ :=
  elemFwdConst2D k ρ (2 * M) * (Real.sqrt Real.pi * ρ)

/-- Elementary candidate value step `s_elem(δ) = δ / (4 (elemFwdSup2D + 1))`. -/
def elemNetStep2D (k ρ M δ : ℝ) : ℝ := δ / (4 * (elemFwdSup2D k ρ M + 1))

/-- Elementary candidate grid width `h_elem(δ) = s_elem(δ) / (4 (L + 1))`. -/
def elemNetH2D (k ρ L M δ : ℝ) : ℝ := elemNetStep2D k ρ M δ / (4 * (L + 1))

/-- Candidate family with 100% elementary grid width and value step (zero `greenL2Mass`). -/
def elemNetCand2D (k ρ ρ₀ : ℝ) (L M : ℝ≥0) (δ : ℝ) (n : ℕ) : ℂ → ℂ :=
  candOfNat L M ρ₀ (elemNetH2D k ρ L M δ) (elemNetStep2D k ρ M δ) n

open Classical in
/-- **2D data-only reconstruction (full aperture) with 100% elementary grid step:** no
`greenL2Mass`, no `volume`, no `explicitResolventBound2D` anywhere in the candidate net or the
error rate. -/
def elemRecon2D {k : ℝ} (hk : 0 < k) (ρ ρ₀ : ℝ) (L M : ℝ≥0) (δ : ℝ)
    (A : R2 → R2 → ℂ) : ℂ → ℂ :=
  if hex : ∃ n, FitsAll hk ρ A (2 * δ) (elemNetCand2D k ρ ρ₀ L M δ n) then
    elemNetCand2D k ρ ρ₀ L M δ (Nat.find hex)
  else fun _ => 0

open Classical in
/-- **2D data-only reconstruction (two open arcs) with 100% elementary grid step.** -/
def elemRecon2DArcs {k : ℝ} (hk : 0 < k) (ρ ρ₀ : ℝ) (L M : ℝ≥0) (p p' : R2) (ε ε' δ : ℝ)
    (A : R2 → R2 → ℂ) : ℂ → ℂ :=
  if hex : ∃ n, FitsArcs hk ρ p p' ε ε' A (2 * δ) (elemNetCand2D k ρ ρ₀ L M δ n) then
    elemNetCand2D k ρ ρ₀ L M δ (Nat.find hex)
  else fun _ => 0

theorem elemFwdSup2D_nonneg {k ρ M : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hM : 0 ≤ M) :
    0 ≤ elemFwdSup2D k ρ M := by
  have h1 := elemFwdConst2D_nonneg hk hρ (by linarith : 0 ≤ 2 * M)
  have := Real.pi_pos
  unfold elemFwdSup2D; positivity

theorem elemNetStep2D_pos {k ρ M δ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hM : 0 ≤ M) (hδ : 0 < δ) :
    0 < elemNetStep2D k ρ M δ := by
  have := elemFwdSup2D_nonneg hk hρ hM
  unfold elemNetStep2D; positivity

theorem elemNetH2D_pos {k ρ L M δ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hδ : 0 < δ) : 0 < elemNetH2D k ρ L M δ := by
  have := elemNetStep2D_pos hk hρ hM hδ
  unfold elemNetH2D; positivity

theorem elemNet_err_le {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    2 * (elemNetStep2D k ρ M δ + 4 * L * elemNetH2D k ρ L M δ) ≤
      4 * elemNetStep2D k ρ M δ := by
  have hs := elemNetStep2D_pos hk hρ M.2 hδ
  have hL := L.2
  have h1 : 4 * (L : ℝ) * elemNetH2D k ρ L M δ ≤ elemNetStep2D k ρ M δ := by
    rw [elemNetH2D, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc 4 * (L : ℝ) * elemNetStep2D k ρ M δ
        ≤ 4 * (L : ℝ) * elemNetStep2D k ρ M δ + 4 * elemNetStep2D k ρ M δ :=
          le_add_of_nonneg_right (mul_nonneg (by norm_num) hs.le)
      _ = elemNetStep2D k ρ M δ * (4 * ((L : ℝ) + 1)) := by ring
  calc 2 * (elemNetStep2D k ρ M δ + 4 * (L : ℝ) * elemNetH2D k ρ L M δ)
      ≤ 2 * (elemNetStep2D k ρ M δ + elemNetStep2D k ρ M δ) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by norm_num)
    _ = 4 * elemNetStep2D k ρ M δ := by ring

theorem elemFwdSup2D_mul_step_le {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (M : ℝ≥0) {δ : ℝ}
    (hδ : 0 < δ) : elemFwdSup2D k ρ M * (4 * elemNetStep2D k ρ M δ) ≤ δ := by
  have hf := elemFwdSup2D_nonneg hk hρ M.2
  have hden : 0 < 4 * (elemFwdSup2D k ρ M + 1) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hf zero_lt_one)
  rw [elemNetStep2D, show elemFwdSup2D k ρ M *
      (4 * (δ / (4 * (elemFwdSup2D k ρ M + 1)))) =
      (4 * elemFwdSup2D k ρ M * δ) / (4 * (elemFwdSup2D k ρ M + 1)) by ring,
      div_le_iff₀ hden]
  calc 4 * elemFwdSup2D k ρ M * δ
      ≤ 4 * (elemFwdSup2D k ρ M + 1) * δ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num)) hδ.le
    _ = δ * (4 * (elemFwdSup2D k ρ M + 1)) := by ring

theorem isLipc_elemRecon2D {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) (δ : ℝ)
    (A : R2 → R2 → ℂ) : IsLipc ρ (elemRecon2D hk ρ ρ₀ L M δ A) := by
  unfold elemRecon2D
  split
  · exact isLipc_candOfNat hρ₀ _
  · exact isLipc_zero ρ

theorem isLipc_elemRecon2DArcs {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0)
    (p p' : R2) (ε ε' δ : ℝ) (A : R2 → R2 → ℂ) :
    IsLipc ρ (elemRecon2DArcs hk ρ ρ₀ L M p p' ε ε' δ A) := by
  unfold elemRecon2DArcs
  split
  · exact isLipc_candOfNat hρ₀ _
  · exact isLipc_zero ρ

theorem exists_elemNetCand2D_fits {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hρ₀ : ρ₀ < ρ)
    (L M : ℝ≥0) {η : ℂ → ℂ} (hη : IsLipc ρ₀ η) (hL : LipschitzWith L η)
    (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) {δ : ℝ} (hδ : 0 < δ)
    (P : R2 → R2 → Prop) {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ', P θ θ' → ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ∃ n, ∀ θ θ', P θ θ' →
      ‖ffData2D hk ρ (elemNetCand2D k ρ ρ₀ L M δ n) θ θ' - A θ θ'‖ ≤ 2 * δ := by
  set s := elemNetStep2D k ρ M δ
  set hh := elemNetH2D k ρ L M δ
  obtain ⟨c, hc⟩ := exists_code_norm_candidate_sub_le (elemNetH2D_pos hk hρ L.2 M.2 hδ)
    (elemNetStep2D_pos hk hρ M.2 hδ) hη hL hM hp
  refine ⟨Encodable.encode c, fun θ θ' hP => ?_⟩
  have hηρ : IsLipc ρ η :=
    ⟨hη.lipschitz, hη.hasCompactSupport, hη.tsupport_subset.trans (ball_subset_ball hρ₀.le)⟩
  have hM2 : ∀ z, ‖η z‖ ≤ ((2 * M : ℝ≥0) : ℝ) := fun z => by
    have := hM z; push_cast; linarith [M.2]
  have hfwd := norm_ffData2D_sub_le_elemFwd hk hρ
    (isBddc_of_isLipc (isLipc_candOfNat (L := L) (M := M) (h := hh) (e := s) hρ₀
      (Encodable.encode c)))
    (isBddc_of_isLipc hηρ) (2 * M) (norm_candOfNat_le _) hM2 (candOfNat_im_nonneg _) hp
    (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (elemNetStep2D_pos hk hρ M.2 hδ).le)
    (fun z => by
      rw [candOfNat_encode]
      exact (hc z).trans (elemNet_err_le hk hρ L M hδ)) θ θ'
  have h2 : elemFwdConst2D k ρ ((2 * M : ℝ≥0) : ℝ) * (Real.sqrt Real.pi * ρ * (4 * s)) ≤ δ := by
    have hstep := elemFwdSup2D_mul_step_le hk hρ M hδ
    rw [elemFwdSup2D] at hstep
    push_cast
    linarith
  have h3 := hA θ θ' hP
  calc ‖ffData2D hk ρ (elemNetCand2D k ρ ρ₀ L M δ (Encodable.encode c)) θ θ' - A θ θ'‖
      ≤ ‖ffData2D hk ρ (elemNetCand2D k ρ ρ₀ L M δ (Encodable.encode c)) θ θ' -
          ffData2D hk ρ η θ θ'‖ + ‖A θ θ' - ffData2D hk ρ η θ θ'‖ := by
        rw [norm_sub_rev (A θ θ')]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ + δ := add_le_add (hfwd.trans h2) h3
    _ = 2 * δ := by ring

/-- **100% closed-form 2D data-only noisy reconstruction (full aperture):** elementary grid step
(`elemNetStep2D`), elementary noise threshold (`elemNoiseLevel2D`), and elementary stability
constant (`elemStabilityConst2D`). -/
theorem integral_norm_sq_elemRecon2D_sub_le {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {η : ℂ → ℂ} (hη : IsLipc ρ₀ η) (hL : LipschitzWith L η)
    (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) {δ : ℝ} (hδ : 0 < δ)
    (hlevel : 3 * δ ≤ elemNoiseLevel2D k ρ (2 * M)) {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ∫ z, ‖elemRecon2D hk ρ ρ₀ L M δ A z - η z‖ ^ 2 ≤
      elemStabilityConst2D k ρ (2 * L) (2 * M) * (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  classical
  obtain ⟨n₀, hn₀⟩ := exists_elemNetCand2D_fits hk hρ hρ₀ L M hη hL hM hp hδ
    (fun θ θ' => ‖θ‖ = 1 ∧ ‖θ'‖ = 1) (A := A) fun θ θ' hP => hA θ θ' hP.1 hP.2
  have hex : ∃ n, FitsAll hk ρ A (2 * δ) (elemNetCand2D k ρ ρ₀ L M δ n) :=
    ⟨n₀, fun θ θ' hθ hθ' => hn₀ θ θ' ⟨hθ, hθ'⟩⟩
  set n := Nat.find hex
  have hfit : FitsAll hk ρ A (2 * δ) (elemNetCand2D k ρ ρ₀ L M δ n) := Nat.find_spec hex
  have hrec : elemRecon2D hk ρ ρ₀ L M δ A = elemNetCand2D k ρ ρ₀ L M δ n := by
    unfold elemRecon2D; simp only [hex, ↓reduceDIte]; rfl
  have hηρ : IsLipc ρ η :=
    ⟨hη.lipschitz, hη.hasCompactSupport, hη.tsupport_subset.trans (ball_subset_ball hρ₀.le)⟩
  have hM2 : ∀ z, ‖η z‖ ≤ ((2 * M : ℝ≥0) : ℝ) := fun z => by
    have := hM z; push_cast; linarith [M.2]
  rw [hrec]
  have hdata : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      ‖ffData2D hk ρ (elemNetCand2D k ρ ρ₀ L M δ n) θ θ' - ffData2D hk ρ η θ θ'‖ ≤ 3 * δ := by
    intro θ θ' hθ hθ'
    calc ‖ffData2D hk ρ (elemNetCand2D k ρ ρ₀ L M δ n) θ θ' - ffData2D hk ρ η θ θ'‖
        ≤ ‖ffData2D hk ρ (elemNetCand2D k ρ ρ₀ L M δ n) θ θ' - A θ θ'‖ +
            ‖A θ θ' - ffData2D hk ρ η θ θ'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * δ + δ := add_le_add (hfit θ θ' hθ hθ') (hA θ θ' hθ hθ')
      _ = 3 * δ := by ring
  have hmain := integral_norm_sq_sub_le_log_rate_elementary hk hρ (2 * L) (2 * M)
    (η₁ := elemNetCand2D k ρ ρ₀ L M δ n)
    (isLipc_candOfNat hρ₀ n) hηρ (lipschitzWith_candOfNat n)
    (hL.weaken (le_mul_of_one_le_left zero_le (by norm_num)))
    (norm_candOfNat_le n) hM2 (candOfNat_im_nonneg n) hp (by positivity : 0 < 3 * δ)
    (by simpa [NNReal.coe_mul, NNReal.coe_ofNat] using hlevel) hdata
  simpa [NNReal.coe_mul, NNReal.coe_ofNat] using hmain

/-- **100% closed-form 2D data-only noisy reconstruction (two open arcs):** elementary grid step,
elementary noise threshold, and elementary stability constant. -/
theorem integral_norm_sq_elemRecon2DArcs_sub_le {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {η : ℂ → ℂ} (hη : IsLipc ρ₀ η) (hL : LipschitzWith L η)
    (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) {p p' : R2} (hpn : ‖p‖ = 1)
    (hpn' : ‖p'‖ = 1) {ε ε' δ : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ)
    (hlevel : 3 * δ ≤ elemArcNoiseLevel2D k ρ (2 * M) ε ε') {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ∫ z, ‖elemRecon2DArcs hk ρ ρ₀ L M p p' ε ε' δ A z - η z‖ ^ 2 ≤
      elemArcStabilityConst2D k ρ (2 * L) (2 * M) ε ε' *
        (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  classical
  obtain ⟨n₀, hn₀⟩ := exists_elemNetCand2D_fits hk hρ hρ₀ L M hη hL hM hp hδ
    (fun θ θ' => ‖θ‖ = 1 ∧ ‖θ'‖ = 1 ∧ dist θ p < ε ∧ dist θ' p' < ε') (A := A)
    fun θ θ' hP => hA θ θ' hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  have hex : ∃ n, FitsArcs hk ρ p p' ε ε' A (2 * δ) (elemNetCand2D k ρ ρ₀ L M δ n) :=
    ⟨n₀, fun θ θ' hθ hθ' h1 h2 => hn₀ θ θ' ⟨hθ, hθ', h1, h2⟩⟩
  set n := Nat.find hex
  have hfit : FitsArcs hk ρ p p' ε ε' A (2 * δ) (elemNetCand2D k ρ ρ₀ L M δ n) :=
    Nat.find_spec hex
  have hrec : elemRecon2DArcs hk ρ ρ₀ L M p p' ε ε' δ A = elemNetCand2D k ρ ρ₀ L M δ n := by
    unfold elemRecon2DArcs; simp only [hex, ↓reduceDIte]; rfl
  have hηρ : IsLipc ρ η :=
    ⟨hη.lipschitz, hη.hasCompactSupport, hη.tsupport_subset.trans (ball_subset_ball hρ₀.le)⟩
  have hM2 : ∀ z, ‖η z‖ ≤ ((2 * M : ℝ≥0) : ℝ) := fun z => by
    have := hM z; push_cast; linarith [M.2]
  rw [hrec]
  have hdata : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖ffData2D hk ρ (elemNetCand2D k ρ ρ₀ L M δ n) θ θ' - ffData2D hk ρ η θ θ'‖ ≤ 3 * δ := by
    intro θ θ' hθ hθ' h1 h2
    calc ‖ffData2D hk ρ (elemNetCand2D k ρ ρ₀ L M δ n) θ θ' - ffData2D hk ρ η θ θ'‖
        ≤ ‖ffData2D hk ρ (elemNetCand2D k ρ ρ₀ L M δ n) θ θ' - A θ θ'‖ +
            ‖A θ θ' - ffData2D hk ρ η θ θ'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * δ + δ := add_le_add (hfit θ θ' hθ hθ' h1 h2) (hA θ θ' hθ hθ' h1 h2)
      _ = 3 * δ := by ring
  have hmain := integral_norm_sq_sub_le_log_of_arcs_elementary hk hρ (2 * L) (2 * M)
    (η₁ := elemNetCand2D k ρ ρ₀ L M δ n)
    (isLipc_candOfNat hρ₀ n) hηρ (lipschitzWith_candOfNat n)
    (hL.weaken (le_mul_of_one_le_left zero_le (by norm_num)))
    (norm_candOfNat_le n) hM2 (candOfNat_im_nonneg n) hp hpn hpn' hε hε'
    (by positivity : 0 < 3 * δ) (by simpa [NNReal.coe_mul, NNReal.coe_ofNat] using hlevel) hdata
  simpa [NNReal.coe_mul, NNReal.coe_ofNat] using hmain

/-- The elementary-step full-aperture reconstruction error in `L²(D_ρ)`. -/
theorem norm_contrastLp_elemRecon2D_sub_sq_le {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {η : ℂ → ℂ} (hη : IsLipc ρ₀ η) (hL : LipschitzWith L η)
    (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) {δ : ℝ} (hδ : 0 < δ)
    (hlevel : 3 * δ ≤ elemNoiseLevel2D k ρ (2 * M)) {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ‖contrastLp ρ (elemRecon2D hk ρ ρ₀ L M δ A) - contrastLp ρ η‖ ^ 2 ≤
      elemStabilityConst2D k ρ (2 * L) (2 * M) * (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have hηρ : IsLipc ρ η :=
    ⟨hη.lipschitz, hη.hasCompactSupport, hη.tsupport_subset.trans (ball_subset_ball hρ₀.le)⟩
  rw [norm_contrastLp_sub_sq_eq (isBddc_of_isLipc (isLipc_elemRecon2D hk hρ₀ L M δ A))
    (isBddc_of_isLipc hηρ)]
  exact integral_norm_sq_elemRecon2D_sub_le hk hρ hρ₀ L M hη hL hM hp hδ hlevel hA

/-- The elementary-step open-arc reconstruction error in `L²(D_ρ)`. -/
theorem norm_contrastLp_elemRecon2DArcs_sub_sq_le {k ρ ρ₀ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hρ₀ : ρ₀ < ρ) (L M : ℝ≥0) {η : ℂ → ℂ} (hη : IsLipc ρ₀ η) (hL : LipschitzWith L η)
    (hM : ∀ z, ‖η z‖ ≤ M) (hp : ∀ z, 0 ≤ (η z).im) {p p' : R2} (hpn : ‖p‖ = 1)
    (hpn' : ‖p'‖ = 1) {ε ε' δ : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ)
    (hlevel : 3 * δ ≤ elemArcNoiseLevel2D k ρ (2 * M) ε ε') {A : R2 → R2 → ℂ}
    (hA : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖A θ θ' - ffData2D hk ρ η θ θ'‖ ≤ δ) :
    ‖contrastLp ρ (elemRecon2DArcs hk ρ ρ₀ L M p p' ε ε' δ A) - contrastLp ρ η‖ ^ 2 ≤
      elemArcStabilityConst2D k ρ (2 * L) (2 * M) ε ε' *
        (Real.log (3 * δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have hηρ : IsLipc ρ η :=
    ⟨hη.lipschitz, hη.hasCompactSupport, hη.tsupport_subset.trans (ball_subset_ball hρ₀.le)⟩
  rw [norm_contrastLp_sub_sq_eq
    (isBddc_of_isLipc (isLipc_elemRecon2DArcs hk hρ₀ L M p p' ε ε' δ A))
    (isBddc_of_isLipc hηρ)]
  exact integral_norm_sq_elemRecon2DArcs_sub_le hk hρ hρ₀ L M hη hL hM hp hpn hpn' hε hε' hδ
    hlevel hA

end ElemFwd2D

/-! ### Section 2: 100% elementary 2D Mandache lower bound and two-sided sharpness -/

section ElemMandache2D

open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound2D
open MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability
open MathlibExt.Analysis.Scattering.ElementaryConstants2D
open MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality
open MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D

/-- Elementary upper bound for `classTail k hρ M`: zero `volume`, zero `‖obsConst‖`, zero
`explicitResolventBound2D`. -/
def elemClassTail2D (k ρ M : ℝ) : ℝ :=
  1 / Real.sqrt (8 * Real.pi * k) * k ^ 2 * (Real.sqrt Real.pi * ρ * M) *
    elemResolventBound2D k ρ M * (Real.sqrt Real.pi * ρ) *
    (2 + MandacheNonlinearOptimality2D.taylorConst (k * ρ)) *
    MandacheNonlinearOptimality2D.taylorConst (k * ρ)

/-- Elementary upper bound for `classCoef k hρ M`. -/
def elemClassCoef2D (k ρ M : ℝ) : ℝ :=
  Real.exp (4 * k * ρ) * (1 / Real.sqrt (8 * Real.pi * k) * k ^ 2) *
    (Real.sqrt Real.pi * ρ * M) * elemResolventBound2D k ρ M * (Real.sqrt Real.pi * ρ)

/-- Elementary covering noise ceiling `C₀_elem = 2 · elemClassTail2D + 1`. -/
def elemCoverC0_2D (k ρ M : ℝ) : ℝ := 2 * elemClassTail2D k ρ M + 1

/-- Elementary 2D covering-entropy prefactor. -/
def elemCoverConst2D (k ρ M : ℝ) : ℝ :=
  expDecayCoverConst 1 4 (elemClassCoef2D k ρ M) 1 (elemCoverC0_2D k ρ M) 1

/-- Elementary covering exponent `C₃_elem = elemCoverConst2D + 1`. -/
def elemCoverC3_2D (k ρ M : ℝ) : ℝ := elemCoverConst2D k ρ M + 1

/-- Elementary 2D Mandache scale `C₄_elem = 2 C₀_elem e`. -/
def elemMandacheC4_2D (k ρ M : ℝ) : ℝ := 2 * elemCoverC0_2D k ρ M * Real.exp 1

/-- **100% elementary 2D Mandache lower-bound constant** `c_elem(k, ρ, L, M)`. -/
def elemMandacheConst2D (k ρ : ℝ) (L M : ℝ≥0) : ℝ :=
  entropyLogConst (Real.log 2 / 8) (packSep ρ L M) (elemCoverC3_2D k ρ M) 1 2

/-- **100% elementary 2D Mandache noise threshold** `δ₀_elem(k, ρ, M)`. -/
def elemMandacheNoise2D (k ρ M : ℝ) : ℝ :=
  entropyNoiseThreshold 3 (Real.log 2 / 8) (elemCoverC3_2D k ρ M) (elemMandacheC4_2D k ρ M)
    2 5 (elemCoverC0_2D k ρ M)

theorem elemClassTail2D_nonneg {k ρ M : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hM : 0 ≤ M) :
    0 ≤ elemClassTail2D k ρ M := by
  have hπ := Real.pi_pos
  have hΛ := (elemResolventBound2D_pos hk hρ hM).le
  have ht := (MandacheNonlinearOptimality2D.taylorConst_pos (k * ρ)).le
  have h2t : 0 ≤ 2 + MandacheNonlinearOptimality2D.taylorConst (k * ρ) := by linarith
  unfold elemClassTail2D; positivity

theorem elemClassCoef2D_nonneg {k ρ M : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hM : 0 ≤ M) :
    0 ≤ elemClassCoef2D k ρ M := by
  have hπ := Real.pi_pos
  have hΛ := (elemResolventBound2D_pos hk hρ hM).le
  unfold elemClassCoef2D; positivity

theorem classTail_le_elem {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (M : ℝ≥0) :
    classTail k hρ M ≤ elemClassTail2D k ρ M := by
  have hπ := Real.pi_pos
  have hΛ := explicitResolventBound2D_le_elem hk hρ M.2
  have ht := (MandacheNonlinearOptimality2D.taylorConst_pos (k * ρ)).le
  have h2t : 0 ≤ 2 + MandacheNonlinearOptimality2D.taylorConst (k * ρ) := by linarith
  unfold classTail elemClassTail2D
  rw [norm_obsConst, norm_farFieldCoeff2D k, volume_ballX_toReal_rpow hρ.le]
  gcongr; exact hΛ

theorem classCoef_le_elem {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (M : ℝ≥0) :
    classCoef k hρ M ≤ elemClassCoef2D k ρ M := by
  have hπ := Real.pi_pos
  have hΛ := explicitResolventBound2D_le_elem hk hρ M.2
  unfold classCoef elemClassCoef2D
  rw [norm_obsConst, norm_farFieldCoeff2D k, volume_ballX_toReal_rpow hρ.le]
  gcongr; exact hΛ

theorem elemCoverC0_2D_pos {k ρ M : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hM : 0 ≤ M) :
    0 < elemCoverC0_2D k ρ M := by
  have := elemClassTail2D_nonneg hk hρ hM; unfold elemCoverC0_2D; linarith

theorem elemCoverC3_2D_pos (k ρ M : ℝ) : 0 < elemCoverC3_2D k ρ M := by
  have := expDecayCoverConst_nonneg 1 4 (elemClassCoef2D k ρ M) 1 (elemCoverC0_2D k ρ M) one_pos
  unfold elemCoverC3_2D elemCoverConst2D; linarith

theorem elemMandacheC4_2D_pos {k ρ M : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hM : 0 ≤ M) :
    0 < elemMandacheC4_2D k ρ M := by
  have := elemCoverC0_2D_pos hk hρ hM; unfold elemMandacheC4_2D; positivity

theorem elemMandacheConst2D_pos {k ρ : ℝ} (hρ : 0 < ρ) (L M : ℝ≥0) (hL : 0 < L) (hM : 0 < M) :
    0 < elemMandacheConst2D k ρ L M :=
  entropyLogConst_pos (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
    (packSep_pos hρ L M hL hM) (elemCoverC3_2D_pos k ρ M)

theorem elemMandacheNoise2D_pos {k ρ M : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (hM : 0 ≤ M) :
    0 < elemMandacheNoise2D k ρ M :=
  entropyNoiseThreshold_pos 3 (elemMandacheC4_2D_pos hk hρ hM) (elemCoverC0_2D_pos hk hρ hM)

/-- Elementary covering-entropy partition for the 2D nonlinear far-field map. -/
theorem exists_partition_fwd_elem {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) {L M : ℝ≥0} {δ : ℝ}
    (hδ0 : 0 < δ) (hδle : δ ≤ elemCoverC0_2D k ρ M) :
    ∃ N : ℕ, HasDiamPartition (fwd hk ρ L M) (Kset ρ L M) δ N ∧
      (N : ℝ) ≤ Real.exp (elemCoverConst2D k ρ M *
        (Real.log (2 * elemCoverC0_2D k ρ M * Real.exp 1 / δ)) ^ (4 + 1)) := by
  refine exists_exp_decay_partition (fwd hk ρ L M) (Kset ρ L M) (modeE hk ρ L M) modeIdx
    le_rfl (elemClassCoef2D_nonneg hk hρ M.2) one_pos (elemCoverC0_2D_pos hk hρ M.2) one_pos
    card_modeIdx_le ?_ ?_ hδ0 hδle
  · intro x hx L' p hp
    obtain ⟨η, h, _, hΦ⟩ := modeE_spec hk hx
    rw [hΦ]
    exact ((norm_modeCoef_le hk hρ.le _ hp).trans (coefConst_le hk hρ h)).trans
      (classCoef_le_elem hk hρ M)
  · intro L' x₁ hx₁ x₂ hx₂
    obtain ⟨η₁, h₁, hF₁, hΦ₁⟩ := modeE_spec hk hx₁
    obtain ⟨η₂, h₂, hF₂, hΦ₂⟩ := modeE_spec hk hx₂
    rw [hΦ₁, hΦ₂, hF₁, hF₂, one_mul, show (-1 : ℝ) * L' = -(L' : ℝ) by ring]
    have ht1 := (tailConst_le hk hρ h₁).trans (classTail_le_elem hk hρ M)
    have ht2 := (tailConst_le hk hρ h₂).trans (classTail_le_elem hk hρ M)
    have he := (Real.exp_pos (-(L' : ℝ))).le
    have hC := (elemCoverC0_2D_pos hk hρ M.2).le
    refine dist_dataVec_le hk _ _
      (add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg hC he))
      fun θ θ' hθ hθ' => (norm_dataFF_sub_le_modes hk _ _ L' hθ hθ').trans ?_
    gcongr
    unfold elemCoverC0_2D
    calc tailConst hk ρ (contrastLp ρ η₁) + tailConst hk ρ (contrastLp ρ η₂)
        ≤ elemClassTail2D k ρ M + elemClassTail2D k ρ M := add_le_add ht1 ht2
      _ ≤ elemClassTail2D k ρ M + elemClassTail2D k ρ M + 1 :=
          le_add_of_nonneg_right zero_le_one
      _ = 2 * elemClassTail2D k ρ M + 1 := by ring

theorem hcov_fwd_elem {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0) {δ : ℝ} (hδ0 : 0 < δ)
    (hδle : δ ≤ elemCoverC0_2D k ρ M) :
    ∃ N : ℕ, HasDiamPartition (fwd hk ρ L M) (Kset ρ L M) δ N ∧
      (N : ℝ) ≤ Real.exp (elemCoverC3_2D k ρ M *
        (Real.log (elemMandacheC4_2D k ρ M / δ)) ^ (5 : ℝ)) := by
  obtain ⟨N, hpart, hN⟩ := exists_partition_fwd_elem hk hρ (L := L) hδ0 hδle
  refine ⟨N, hpart, hN.trans (Real.exp_le_exp.mpr ?_)⟩
  have hC₀ := elemCoverC0_2D_pos hk hρ M.2
  have hu : 0 ≤ Real.log (2 * elemCoverC0_2D k ρ M * Real.exp 1 / δ) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hδ0, one_mul]
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  have h5 : (Real.log (elemMandacheC4_2D k ρ M / δ)) ^ (5 : ℝ) =
      (Real.log (2 * elemCoverC0_2D k ρ M * Real.exp 1 / δ)) ^ (4 + 1) := by
    rw [elemMandacheC4_2D, show (5 : ℝ) = ((4 + 1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h5, elemCoverC3_2D]
  nlinarith [pow_nonneg hu (4 + 1)]

theorem log_elemMandacheC4_div_pos {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (M : ℝ≥0) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ elemMandacheNoise2D k ρ M) :
    0 < Real.log (elemMandacheC4_2D k ρ M / δ) := by
  have hle : δ ≤ elemCoverC0_2D k ρ M := hδ.trans (min_le_left _ _)
  have hC₀ := elemCoverC0_2D_pos hk hρ M.2
  refine Real.log_pos ?_
  rw [lt_div_iff₀ hδ0, one_mul, elemMandacheC4_2D]
  have h1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  nlinarith

theorem fwd_log_minimax_elem {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0) (hL : 0 < L)
    (hM : 0 < M) {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ elemMandacheNoise2D k ρ M) :
    ∃ x₁ ∈ Kset ρ L M, ∃ x₂ ∈ Kset ρ L M, x₁ ≠ x₂ ∧
      dist (fwd hk ρ L M x₁) (fwd hk ρ L M x₂) ≤ δ ∧
      elemMandacheConst2D k ρ L M * (Real.log (elemMandacheC4_2D k ρ M / δ)) ^ (-(1 * 5 / 2 : ℝ))
        ≤ dist x₁ x₂ ∧
      ∀ ℛ : DataSpace → ContrastSpace,
        (elemMandacheConst2D k ρ L M / 2) *
            (Real.log (elemMandacheC4_2D k ρ M / δ)) ^ (-(1 * 5 / 2 : ℝ)) ≤
          max (dist (ℛ (fwd hk ρ L M x₁)) x₁) (dist (ℛ (fwd hk ρ L M x₁)) x₂) := by
  refine mandache_entropy_log_minimax_lower_bound (fwd hk ρ L M) (Kset ρ L M)
    (packSet hρ L M hL hM) (n₀ := 3)
    (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
    (packSep_pos hρ L M hL hM) one_pos two_pos (elemCoverC3_2D_pos k ρ M)
    (elemMandacheC4_2D_pos hk hρ M.2) (by norm_num) (elemCoverC0_2D_pos hk hρ M.2)
    ?_ ?_ ?_ (fun δ' h0 h1 => hcov_fwd_elem hk hρ L M h0 h1) hδ0 hδle
  · intro n hn
    rw [packSet, dite_eq_left_of_eq_true (eq_true hn)]
    exact (exists_packing hρ L M hL hM hn).choose_spec.1
  · intro n hn x₁ hx₁ x₂ hx₂ hne
    rw [packSet, dite_eq_left_of_eq_true (eq_true hn)] at hx₁ hx₂
    exact (packSep_le hρ L M hL hM hn).trans
      ((exists_packing hρ L M hL hM hn).choose_spec.2.2 x₁ hx₁ x₂ hx₂ hne)
  · intro n hn
    rw [packSet, dite_eq_left_of_eq_true (eq_true hn)]
    refine (exp_le_two_pow hn).trans ?_
    exact_mod_cast (exists_packing hρ L M hL hM hn).choose_spec.2.1

/-- **100% elementary 2D nonlinear Mandache lower bound (full aperture `S¹ × S¹`).** -/
theorem mandache2D_log_lower_bound_elementary {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0)
    (hL : 0 < L) (hM : 0 < M) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ elemMandacheNoise2D k ρ M) :
    ∃ η₁ η₂ : ℂ → ℂ, ∃ h₁ : InClass ρ L M η₁, ∃ h₂ : InClass ρ L M η₂,
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) ∧
      elemMandacheConst2D k ρ L M * (Real.log (elemMandacheC4_2D k ρ M / δ)) ^ (-(5 / 2 : ℝ)) ≤
        Real.sqrt (∫ z, ‖η₁ z - η₂ z‖ ^ 2) ∧
      ∀ ℛ : (R2 → R2 → ℂ) → ContrastSpace,
        (elemMandacheConst2D k ρ L M / 2) *
            (Real.log (elemMandacheC4_2D k ρ M / δ)) ^ (-(5 / 2 : ℝ)) ≤
          max (dist (ℛ (ffData2D hk ρ η₁)) (toE h₁)) (dist (ℛ (ffData2D hk ρ η₁)) (toE h₂)) := by
  obtain ⟨x₁, hx₁, x₂, hx₂, _, hF, hsep, _⟩ := fwd_log_minimax_elem hk hρ L M hL hM hδ0 hδ
  obtain ⟨η₁, h₁, e₁, F₁⟩ := fwd_spec hk hx₁
  obtain ⟨η₂, h₂, e₂, F₂⟩ := fwd_spec hk hx₂
  have h52 : (-(1 * 5 / 2 : ℝ)) = -(5 / 2 : ℝ) := by norm_num
  rw [h52] at hsep
  have hsep' : elemMandacheConst2D k ρ L M *
      (Real.log (elemMandacheC4_2D k ρ M / δ)) ^ (-(5 / 2 : ℝ)) ≤ dist (toE h₁) (toE h₂) := by
    rw [← e₁, ← e₂]; exact hsep
  refine ⟨η₁, η₂, h₁, h₂, fun θ θ' hθ hθ' => ?_, ?_, fun ℛ => ?_⟩
  · have := norm_dataFF_sub_le_dist hk (contrastLp ρ η₁) (contrastLp ρ η₂) hθ hθ'
    rw [← F₁, ← F₂] at this
    exact this.trans hF
  · rwa [← dist_toE_eq_sqrt h₁ h₂]
  · have htri := dist_triangle_left (toE h₁) (toE h₂) (ℛ (ffData2D hk ρ η₁))
    have hm1 := le_max_left (dist (ℛ (ffData2D hk ρ η₁)) (toE h₁))
      (dist (ℛ (ffData2D hk ρ η₁)) (toE h₂))
    have hm2 := le_max_right (dist (ℛ (ffData2D hk ρ η₁)) (toE h₁))
      (dist (ℛ (ffData2D hk ρ η₁)) (toE h₂))
    linarith

/-- Squared form of `mandache2D_log_lower_bound_elementary`. -/
theorem mandache2D_log_lower_bound_sq_elementary {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (L M : ℝ≥0) (hL : 0 < L) (hM : 0 < M) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ elemMandacheNoise2D k ρ M) :
    ∃ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ ∧ InClass ρ L M η₂ ∧
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) ∧
      (elemMandacheConst2D k ρ L M *
          (Real.log (elemMandacheC4_2D k ρ M / δ)) ^ (-(5 / 2 : ℝ))) ^ 2 ≤
        ∫ z, ‖η₁ z - η₂ z‖ ^ 2 := by
  obtain ⟨η₁, η₂, h₁, h₂, hd, hs, _⟩ :=
    mandache2D_log_lower_bound_elementary hk hρ L M hL hM hδ0 hδ
  refine ⟨η₁, η₂, h₁, h₂, hd, ?_⟩
  have h0 : 0 ≤ elemMandacheConst2D k ρ L M *
      (Real.log (elemMandacheC4_2D k ρ M / δ)) ^ (-(5 / 2 : ℝ)) :=
    mul_nonneg (elemMandacheConst2D_pos hρ L M hL hM).le
      (Real.rpow_nonneg (log_elemMandacheC4_div_pos hk hρ M hδ0 hδ).le _)
  have hI : 0 ≤ ∫ z, ‖η₁ z - η₂ z‖ ^ 2 := integral_nonneg fun z => by positivity
  calc _ ≤ Real.sqrt (∫ z, ‖η₁ z - η₂ z‖ ^ 2) ^ 2 := pow_le_pow_left₀ h0 hs 2
    _ = _ := Real.sq_sqrt hI

/-- Elementary 2D nonlinear Mandache lower bound from open arcs. -/
theorem mandache2D_arcs_log_lower_bound_elementary {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (L M : ℝ≥0) (hL : 0 < L) (hM : 0 < M) (p p' : R2) (ε ε' : ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ elemMandacheNoise2D k ρ M) :
    ∃ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ ∧ InClass ρ L M η₂ ∧
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) ∧
      elemMandacheConst2D k ρ L M * (Real.log (elemMandacheC4_2D k ρ M / δ)) ^ (-(5 / 2 : ℝ)) ≤
        Real.sqrt (∫ z, ‖η₁ z - η₂ z‖ ^ 2) := by
  obtain ⟨η₁, η₂, h₁, h₂, hd, hs, _⟩ :=
    mandache2D_log_lower_bound_elementary hk hρ L M hL hM hδ0 hδ
  exact ⟨η₁, η₂, h₁, h₂, fun θ θ' hθ hθ' _ _ => hd θ θ' hθ hθ', hs⟩

/-- **100% elementary two-sided logarithmic optimality in 2D (full aperture):** BOTH the upper
bound (`elemStabilityConst2D`, `elemNoiseLevel2D`) AND the lower bound (`elemMandacheConst2D`,
`elemMandacheC4_2D`, `elemMandacheNoise2D`) are purely elementary closed forms. -/
theorem logType_sharp2D_full_elementary {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0)
    (hL : 0 < L) (hM : 0 < M) {δ : ℝ} (hδ0 : 0 < δ) (hδ₁ : δ ≤ elemMandacheNoise2D k ρ M)
    (hδ₂ : δ ≤ elemNoiseLevel2D k ρ M) :
    (∀ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ → InClass ρ L M η₂ →
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) →
      ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
        elemStabilityConst2D k ρ L M * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ))) ∧
    ∃ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ ∧ InClass ρ L M η₂ ∧
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) ∧
      (elemMandacheConst2D k ρ L M *
          (Real.log (elemMandacheC4_2D k ρ M / δ)) ^ (-(5 / 2 : ℝ))) ^ 2 ≤
        ∫ z, ‖η₁ z - η₂ z‖ ^ 2 :=
  ⟨fun _ _ h₁ h₂ hd => integral_norm_sq_sub_le_log_rate_elementary hk hρ L M h₁.lipc h₂.lipc
      h₁.lip h₂.lip h₁.bound h₂.bound h₁.passive h₂.passive hδ0 hδ₂ hd,
    mandache2D_log_lower_bound_sq_elementary hk hρ L M hL hM hδ0 hδ₁⟩

/-- **100% elementary two-sided logarithmic optimality in 2D (two open arcs):** BOTH the upper
bound (`elemArcStabilityConst2D`, `elemArcNoiseLevel2D`) AND the lower bound
(`elemMandacheConst2D`, `elemMandacheC4_2D`, `elemMandacheNoise2D`) are purely elementary closed
forms. -/
theorem logType_sharp2D_arcs_full_elementary {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0)
    (hL : 0 < L) (hM : 0 < M) {p p' : R2} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' δ : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (hδ0 : 0 < δ) (hδ₁ : δ ≤ elemMandacheNoise2D k ρ M)
    (hδ₂ : δ ≤ elemArcNoiseLevel2D k ρ M ε ε') :
    (∀ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ → InClass ρ L M η₂ →
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) →
      ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
        elemArcStabilityConst2D k ρ L M ε ε' * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ))) ∧
    ∃ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ ∧ InClass ρ L M η₂ ∧
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) ∧
      (elemMandacheConst2D k ρ L M *
          (Real.log (elemMandacheC4_2D k ρ M / δ)) ^ (-(5 / 2 : ℝ))) ^ 2 ≤
        ∫ z, ‖η₁ z - η₂ z‖ ^ 2 := by
  refine ⟨fun _ _ h₁ h₂ hd => integral_norm_sq_sub_le_log_of_arcs_elementary hk hρ L M h₁.lipc
      h₂.lipc h₁.lip h₂.lip h₁.bound h₂.bound h₁.passive h₂.passive hp hp' hε hε' hδ0 hδ₂ hd, ?_⟩
  obtain ⟨η₁, η₂, h₁, h₂, hd, hs⟩ :=
    mandache2D_log_lower_bound_sq_elementary hk hρ L M hL hM hδ0 hδ₁
  exact ⟨η₁, η₂, h₁, h₂, fun θ θ' hθ hθ' _ _ => hd θ θ' hθ hθ', hs⟩

end ElemMandache2D

/-! ### Section 3: Explicit radial polynomial `Cᵐ` bump in 3D (eliminating `bumpConst m`) -/

section ElemPolyBump3D

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.ElementaryConstants3D
open MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality
open MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D

/-- One-sided truncated power `t ↦ max(0, t)^k` (zero for `t ≤ 0`, `t^k` for `t > 0`). -/
def posPow (k : ℕ) (t : ℝ) : ℝ := if 0 < t then t ^ k else 0

theorem posPow_of_pos {k : ℕ} {t : ℝ} (ht : 0 < t) : posPow k t = t ^ k := by
  simp [posPow, ht]

theorem posPow_of_nonpos {k : ℕ} {t : ℝ} (ht : t ≤ 0) : posPow k t = 0 := by
  simp [posPow, not_lt.mpr ht]

theorem posPow_succ_eq_max_pow (k : ℕ) (t : ℝ) : posPow (k + 1) t = (max 0 t) ^ (k + 1) := by
  by_cases ht : 0 < t
  · rw [posPow_of_pos ht, max_eq_right ht.le]
  · push Not at ht
    rw [posPow_of_nonpos ht, max_eq_left ht, zero_pow (Nat.succ_ne_zero k)]

theorem continuous_posPow_succ (k : ℕ) : Continuous (posPow (k + 1)) := by
  have heq : posPow (k + 1) = fun t : ℝ => (max 0 t) ^ (k + 1) :=
    funext (posPow_succ_eq_max_pow k)
  rw [heq]
  exact (continuous_const.max continuous_id).pow (k + 1)

theorem hasDerivAt_posPow_add_two (k : ℕ) (t : ℝ) :
    HasDerivAt (posPow (k + 2)) (((k + 2 : ℕ) : ℝ) * posPow (k + 1) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [posPow_of_nonpos ht.le, mul_zero]
    have hev : posPow (k + 2) =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun u hu => posPow_of_nonpos (mem_Iio.mp hu).le
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [posPow_of_nonpos le_rfl, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : posPow (k + 2) 0 = 0 := posPow_of_nonpos le_rfl
    have hnorm : ∀ u : ℝ, ‖u⁻¹ • (posPow (k + 2) (0 + u) - posPow (k + 2) 0)‖ ≤ |u| ^ (k + 1) := by
      intro u
      rw [zero_add, h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases hu : 0 < u
      · rw [posPow_of_pos hu, abs_pow, abs_of_pos hu, pow_succ', ← mul_assoc,
          inv_mul_cancel₀ hu.ne', one_mul]
      · push Not at hu
        rw [posPow_of_nonpos hu, abs_zero, mul_zero]
        positivity
    have hlim : Tendsto (fun u : ℝ => |u| ^ (k + 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ => |u| ^ (k + 1)) := continuous_abs.pow (k + 1)
      have ht : Tendsto (fun u : ℝ => |u| ^ (k + 1)) (𝓝 (0 : ℝ)) (𝓝 (|(0 : ℝ)| ^ (k + 1))) :=
        hc.continuousAt.tendsto
      rw [abs_zero, zero_pow (Nat.succ_ne_zero k)] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm hnorm hlim
  · rw [posPow_of_pos ht]
    have hev : posPow (k + 2) =ᶠ[𝓝 t] fun u => u ^ (k + 2) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun u hu => posPow_of_pos (mem_Ioi.mp hu)
    simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (k + 2) t).congr_of_eventuallyEq hev

theorem contDiff_posPow_add (m : ℕ) : ∀ r : ℕ, ContDiff ℝ m (posPow (m + r + 1)) := by
  induction m with
  | zero =>
    intro r
    change ContDiff ℝ (0 : WithTop ℕ∞) (posPow (0 + r + 1))
    rw [zero_add]
    exact contDiff_zero.mpr (continuous_posPow_succ r)
  | succ m ih =>
    intro r
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun t => ?_, fun h => by simp at h, ?_⟩
    · have h := hasDerivAt_posPow_add_two (m + r) t
      have heq : m + 1 + r + 1 = m + r + 2 := by omega
      rw [heq]
      exact h.differentiableAt
    · have hderiv : deriv (posPow (m + 1 + r + 1)) =
          fun t => (((m + r + 2 : ℕ) : ℝ) * posPow (m + r + 1) t) := by
        funext t
        have heq : m + 1 + r + 1 = m + r + 2 := by omega
        rw [heq]
        exact (hasDerivAt_posPow_add_two (m + r) t).deriv
      rw [hderiv]
      exact contDiff_const.mul (ih r)

theorem contDiff_posPow (m : ℕ) : ContDiff ℝ m (posPow (m + 1)) := by
  simpa using contDiff_posPow_add m 0

/-- The radial quadratic `q(x) = 1 - 9 ‖x‖²` on `ℝ³`. -/
def quad3D (x : R3) : ℝ := 1 - 9 * ‖x‖ ^ 2

theorem contDiff_quad3D : ContDiff ℝ ⊤ quad3D := by
  unfold quad3D
  exact contDiff_const.sub (contDiff_const.mul (contDiff_id.norm_sq ℝ))

theorem hasFDerivAt_quad3D (x : R3) :
    HasFDerivAt quad3D (((-18 : ℝ) • (innerSL ℝ : R3 →L[ℝ] R3 →L[ℝ] ℝ)) x) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (9 : ℝ)).const_sub (1 : ℝ)
  exact h.congr_fderiv (by ext v; simp [innerSL_apply_apply, smul_eq_mul]; ring)

theorem fderiv_quad3D : fderiv ℝ quad3D = ((-18 : ℝ) • (innerSL ℝ : R3 →L[ℝ] R3 →L[ℝ] ℝ)) := by
  funext x
  exact (hasFDerivAt_quad3D x).fderiv

theorem norm_innerSL_R3_le : ‖(innerSL ℝ : R3 →L[ℝ] R3 →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y => ?_
  simpa [Real.norm_eq_abs] using abs_real_inner_le_norm x y

theorem norm_neg18_innerSL_le :
    ‖(-18 : ℝ) • (innerSL ℝ : R3 →L[ℝ] R3 →L[ℝ] ℝ)‖ ≤ 18 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 18)]
  have h := abs_real_inner_le_norm x y
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- Every iterated Fréchet derivative of `q(x) = 1 - 9 ‖x‖²` on `closedBall 0 (1/3)` has norm
at most `18`. -/
theorem norm_iteratedFDeriv_quad3D_le (j : ℕ) {x : R3} (hx : ‖x‖ ≤ 1 / 3) :
    ‖iteratedFDeriv ℝ j quad3D x‖ ≤ 18 := by
  match j with
  | 0 =>
    rw [norm_iteratedFDeriv_zero, quad3D, Real.norm_eq_abs]
    have hsq : ‖x‖ ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith [sq_nonneg ‖x‖]
  | 1 =>
    rw [norm_iteratedFDeriv_one, fderiv_quad3D]
    let T : R3 →L[ℝ] R3 →L[ℝ] ℝ := (-18 : ℝ) • (innerSL ℝ : R3 →L[ℝ] R3 →L[ℝ] ℝ)
    change ‖T x‖ ≤ 18
    refine (T.le_opNorm x).trans ?_
    have h18 : ‖T‖ ≤ 18 := norm_neg18_innerSL_le
    nlinarith [norm_nonneg x]
  | 2 =>
    rw [← norm_iteratedFDeriv_fderiv (n := 1), fderiv_quad3D, norm_iteratedFDeriv_one]
    let T : R3 →L[ℝ] R3 →L[ℝ] ℝ := (-18 : ℝ) • (innerSL ℝ : R3 →L[ℝ] R3 →L[ℝ] ℝ)
    change ‖fderiv ℝ T x‖ ≤ 18
    rw [T.hasFDerivAt.fderiv]
    exact norm_neg18_innerSL_le
  | r + 3 =>
    rw [← norm_iteratedFDeriv_fderiv (n := r + 2), ← norm_iteratedFDeriv_fderiv (n := r + 1),
      fderiv_quad3D]
    let T : R3 →L[ℝ] R3 →L[ℝ] ℝ := (-18 : ℝ) • (innerSL ℝ : R3 →L[ℝ] R3 →L[ℝ] ℝ)
    change ‖iteratedFDeriv ℝ (r + 1) (fderiv ℝ T) x‖ ≤ 18
    have hconst : fderiv ℝ T = fun _ => T := funext fun y => T.hasFDerivAt.fderiv
    rw [hconst, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r) T]
    simp

/-- Explicit Leibniz derivative bound for powers `q^k`:
`‖Dʲ (q^k)(x)‖ ≤ (18 · 2^j)^k` for all `k, j` and `‖x‖ ≤ 1/3`. -/
theorem norm_iteratedFDeriv_quad3D_pow_le (k : ℕ) :
    ∀ (j : ℕ) {x : R3}, ‖x‖ ≤ 1 / 3 →
      ‖iteratedFDeriv ℝ j (fun y => quad3D y ^ k) x‖ ≤ (18 * (2 : ℝ) ^ j) ^ k := by
  induction k with
  | zero =>
    intro j x _
    simp only [pow_zero]
    cases j with
    | zero => simp
    | succ r => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r)]; simp
  | succ k ih =>
    intro j x hx
    have heq : (fun y => quad3D y ^ (k + 1)) = fun y => quad3D y * quad3D y ^ k := by
      funext y; exact pow_succ' (quad3D y) k
    rw [heq]
    have hmul := norm_iteratedFDeriv_mul_le (n := j)
      contDiff_quad3D (contDiff_quad3D.pow k) x (by exact_mod_cast le_top)
    refine hmul.trans ?_
    have hterm : ∀ i ∈ range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i quad3D x‖ *
          ‖iteratedFDeriv ℝ (j - i) (fun y => quad3D y ^ k) x‖ ≤
        (j.choose i : ℝ) * (18 * (18 * (2 : ℝ) ^ j) ^ k) := by
      intro i _
      have h1 := norm_iteratedFDeriv_quad3D_le i hx
      have h2 := (ih (j - i) hx).trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le j i))
          (by norm_num : (0 : ℝ) ≤ 18)) k)
      have hch : (0 : ℝ) ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
      have h12 : ‖iteratedFDeriv ℝ i quad3D x‖ *
          ‖iteratedFDeriv ℝ (j - i) (fun y => quad3D y ^ k) x‖ ≤
          18 * (18 * (2 : ℝ) ^ j) ^ k :=
        mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i quad3D x‖ *
            ‖iteratedFDeriv ℝ (j - i) (fun y => quad3D y ^ k) x‖
          = (j.choose i : ℝ) * (‖iteratedFDeriv ℝ i quad3D x‖ *
              ‖iteratedFDeriv ℝ (j - i) (fun y => quad3D y ^ k) x‖) := by ring
        _ ≤ (j.choose i : ℝ) * (18 * (18 * (2 : ℝ) ^ j) ^ k) :=
            mul_le_mul_of_nonneg_left h12 hch
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← Finset.sum_mul]
    have hsum : (∑ i ∈ range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    rw [hsum, pow_succ']
    ring

/-- **Explicit radial polynomial `Cᵐ` bump on `ℝ³`:**
`elemPolyBump3D m x = max(0, 1 - 9 ‖x‖²)^{m+1}`. Supported in `ball 0 (1/3)`, bounded below by
`(3/4)^{m+1}` on `closedBall 0 (1/6)`, with explicit `Cᵐ` derivative bound
`elemBumpConst3D m = (18 · 2^m)^{m+1}` (zero `ContDiffBump`, zero existential choice). -/
def elemPolyBump3D (m : ℕ) (x : R3) : ℝ := posPow (m + 1) (quad3D x)

/-- **100% elementary `Cᵐ` derivative bound** for `elemPolyBump3D m`: `(18 · 2^m)^{m+1}`. -/
def elemBumpConst3D (m : ℕ) : ℝ := (18 * (2 : ℝ) ^ m) ^ (m + 1)

theorem one_le_elemBumpConst3D (m : ℕ) : 1 ≤ elemBumpConst3D m := by
  unfold elemBumpConst3D
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  exact one_le_pow₀ (by linarith)

theorem contDiff_elemPolyBump3D (m : ℕ) : ContDiff ℝ m (elemPolyBump3D m) :=
  (contDiff_posPow m).comp (contDiff_quad3D.of_le (by exact_mod_cast le_top))

theorem elemPolyBump3D_nonneg (m : ℕ) (x : R3) : 0 ≤ elemPolyBump3D m x := by
  unfold elemPolyBump3D
  rw [posPow_succ_eq_max_pow]
  exact pow_nonneg (le_max_left _ _) _

theorem elemPolyBump3D_ge_on_inner (m : ℕ) {x : R3} (hx : ‖x‖ ≤ 1 / 6) :
    (3 / 4 : ℝ) ^ (m + 1) ≤ elemPolyBump3D m x := by
  have hsq : ‖x‖ ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hq : 3 / 4 ≤ quad3D x := by unfold quad3D; nlinarith
  unfold elemPolyBump3D
  rw [posPow_of_pos (by linarith : 0 < quad3D x)]
  exact pow_le_pow_left₀ (by norm_num) hq (m + 1)

theorem norm_lt_of_elemPolyBump3D_ne {m : ℕ} {x : R3} (hx : elemPolyBump3D m x ≠ 0) :
    ‖x‖ < 1 / 3 := by
  by_contra h
  push Not at h
  have hsq : (1 / 3 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  have hq : quad3D x ≤ 0 := by unfold quad3D; nlinarith
  exact hx (posPow_of_nonpos hq)

theorem iteratedFDeriv_elemPolyBump3D_eq_zero_of_gt {m j : ℕ} {x : R3} (hx : 1 / 3 < ‖x‖) :
    iteratedFDeriv ℝ j (elemPolyBump3D m) x = 0 := by
  have hopen : IsOpen {y : R3 | 1 / 3 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have hev : elemPolyBump3D m =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    refine Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => ?_
    have hsq : (1 / 3 : ℝ) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hy.out.le 2
    exact posPow_of_nonpos (by unfold quad3D; nlinarith)
  have h := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev j).eq_of_nhds
  rw [h, iteratedFDeriv_fun_zero, Pi.zero_apply]

/-- **Explicit uniform `Cᵐ` bound for `elemPolyBump3D m`:**
for every `j ≤ m` and every `x ∈ ℝ³`,
`‖iteratedFDeriv ℝ j (elemPolyBump3D m) x‖ ≤ (18 · 2^m)^{m+1}`. -/
theorem norm_iteratedFDeriv_elemPolyBump3D_le {m j : ℕ} (hj : j ≤ m) (x : R3) :
    ‖iteratedFDeriv ℝ j (elemPolyBump3D m) x‖ ≤ elemBumpConst3D m := by
  rcases lt_trichotomy ‖x‖ (1 / 3 : ℝ) with hx | hx | hx
  · have hopen : IsOpen {y : R3 | ‖y‖ < 1 / 3} := isOpen_lt continuous_norm continuous_const
    have hev : elemPolyBump3D m =ᶠ[𝓝 x] fun y => quad3D y ^ (m + 1) := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => ?_
      have hsq : ‖y‖ ^ 2 < (1 / 3 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hy.out (norm_nonneg y) two_ne_zero
      exact posPow_of_pos (by unfold quad3D; nlinarith)
    have h := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev j).eq_of_nhds
    rw [h]
    refine (norm_iteratedFDeriv_quad3D_pow_le (m + 1) j hx.le).trans ?_
    unfold elemBumpConst3D
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) (by norm_num)) (m + 1)
  · have hcont : Continuous (iteratedFDeriv ℝ j (elemPolyBump3D m)) :=
      (contDiff_elemPolyBump3D m).continuous_iteratedFDeriv (by exact_mod_cast hj)
    let seq : ℕ → R3 := fun t => (1 + 1 / ((t : ℝ) + 1)) • x
    have hlim : Tendsto seq atTop (𝓝 x) := by
      have h1 : Tendsto (fun t : ℕ => (1 : ℝ) + 1 / ((t : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq] using h1.smul (tendsto_const_nhds (x := x))
    have hzero : ∀ t : ℕ, iteratedFDeriv ℝ j (elemPolyBump3D m) (seq t) = 0 := fun t => by
      refine iteratedFDeriv_elemPolyBump3D_eq_zero_of_gt ?_
      have hpos : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hx]
      linarith
    have hval : iteratedFDeriv ℝ j (elemPolyBump3D m) x = 0 := by
      have h1 : Tendsto (fun t => iteratedFDeriv ℝ j (elemPolyBump3D m) (seq t)) atTop
          (𝓝 (iteratedFDeriv ℝ j (elemPolyBump3D m) x)) :=
        (hcont.tendsto x).comp hlim
      have h2 : Tendsto (fun t => iteratedFDeriv ℝ j (elemPolyBump3D m) (seq t)) atTop (𝓝 0) := by
        simp_rw [hzero]; exact tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
    rw [hval, norm_zero]
    exact zero_le_one.trans (one_le_elemBumpConst3D m)
  · rw [iteratedFDeriv_elemPolyBump3D_eq_zero_of_gt hx, norm_zero]
    exact zero_le_one.trans (one_le_elemBumpConst3D m)

/-- The scaled polynomial bump `x ↦ elemPolyBump3D m ((x - c_l) / h)` at grid point `l`. -/
def elemGridBump (ρ : ℝ) (n m : ℕ) (l : Fin 3 → Fin n) (x : R3) : ℝ :=
  elemPolyBump3D m ((gridStep ρ n)⁻¹ • (x - gridPt ρ n l))

theorem elemGridBump_ge_on_inner {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) (m : ℕ)
    (l : Fin 3 → Fin n) {x : R3} (hx : ‖x - gridPt ρ n l‖ ≤ gridStep ρ n / 6) :
    (3 / 4 : ℝ) ^ (m + 1) ≤ elemGridBump ρ n m l x := by
  have hh := gridStep_pos hρ hn
  refine elemPolyBump3D_ge_on_inner m ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh, inv_mul_le_iff₀ hh]
  linarith

theorem norm_sub_lt_of_elemGridBump_ne {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) {m : ℕ}
    (l : Fin 3 → Fin n) {x : R3} (hx : elemGridBump ρ n m l x ≠ 0) :
    ‖x - gridPt ρ n l‖ < gridStep ρ n / 3 := by
  have hh := gridStep_pos hρ hn
  have hlt := norm_lt_of_elemPolyBump3D_ne hx
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh, inv_mul_lt_iff₀ hh] at hlt
  linarith

theorem tsupport_elemGridBump_subset {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) (m : ℕ)
    (l : Fin 3 → Fin n) :
    tsupport (elemGridBump ρ n m l) ⊆ closedBall (gridPt ρ n l) (gridStep ρ n / 3) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_lt_of_elemGridBump_ne hρ hn l hx).le

theorem elemGridBump_eq_zero_of_ne {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) (m : ℕ)
    {l l' : Fin 3 → Fin n} (hne : l ≠ l') {x : R3}
    (hx : x ∈ closedBall (gridPt ρ n l) (gridStep ρ n / 3)) :
    elemGridBump ρ n m l' x = 0 := by
  by_contra h
  exact not_mem_closedBall_of_ne hρ hn hne hx
    (tsupport_elemGridBump_subset hρ hn m l' (subset_tsupport _ h))

theorem contDiff_elemGridBump (ρ : ℝ) (n m : ℕ) (l : Fin 3 → Fin n) :
    ContDiff ℝ m (elemGridBump ρ n m l) :=
  (contDiff_elemPolyBump3D m).comp
    (((contDiff_id.sub contDiff_const).const_smul _).of_le (by exact_mod_cast le_top))

theorem norm_iteratedFDeriv_elemGridBump_le {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n)
    (l : Fin 3 → Fin n) {m j : ℕ} (hj : j ≤ m) (x : R3) :
    ‖iteratedFDeriv ℝ j (elemGridBump ρ n m l) x‖ ≤ elemBumpConst3D m * (gridStep ρ n)⁻¹ ^ j := by
  have hh := gridStep_pos hρ hn
  set L : R3 →L[ℝ] R3 := (gridStep ρ n)⁻¹ • ContinuousLinearMap.id ℝ R3
  have hfun : elemGridBump ρ n m l = fun x => (elemPolyBump3D m ∘ L) (x - gridPt ρ n l) := by
    funext x; rfl
  rw [hfun, iteratedFDeriv_comp_sub']
  dsimp only
  rw [L.iteratedFDeriv_comp_right
    ((contDiff_elemPolyBump3D m).of_le (by exact_mod_cast hj)) _ le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖L‖ ≤ (gridStep ρ n)⁻¹ := by
    refine (norm_smul_le (gridStep ρ n)⁻¹ (ContinuousLinearMap.id ℝ R3)).trans ?_
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hh]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (norm_iteratedFDeriv_elemPolyBump3D_le hj _)
    (pow_le_pow_left₀ (norm_nonneg _) hL j) (by positivity)
    (zero_le_one.trans (one_le_elemBumpConst3D m))

/-- **Explicit polynomial-bump packet:** `hᵐ ∑_t ±_{σ t} elemPolyBump3D m ((x - c_t) / h)`. -/
def elemPktFun (ρ : ℝ) (n m : ℕ) (σ : Fin (n ^ 3) → Bool) (x : R3) : ℝ :=
  gridStep ρ n ^ m * ∑ t, bitSign (σ t) * elemGridBump ρ n m (gridEquiv n t) x

theorem contDiff_elemPktFun (ρ : ℝ) (n m : ℕ) (σ : Fin (n ^ 3) → Bool) :
    ContDiff ℝ m (elemPktFun ρ n m σ) := by
  unfold elemPktFun
  exact contDiff_const.mul
    (ContDiff.sum fun t _ => contDiff_const.mul (contDiff_elemGridBump _ _ _ _))

theorem elemPktFun_eq_of_mem {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) (m : ℕ)
    (σ : Fin (n ^ 3) → Bool) (t : Fin (n ^ 3)) {x : R3}
    (hx : x ∈ closedBall (gridPt ρ n (gridEquiv n t)) (gridStep ρ n / 3)) :
    elemPktFun ρ n m σ x =
      gridStep ρ n ^ m * (bitSign (σ t) * elemGridBump ρ n m (gridEquiv n t) x) := by
  unfold elemPktFun
  congr 1
  refine Finset.sum_eq_single t (fun t' _ ht' => ?_) (fun h => absurd (Finset.mem_univ t) h)
  rw [elemGridBump_eq_zero_of_ne hρ hn m (fun h => ht' ((gridEquiv n).injective h).symm) hx,
    mul_zero]

/-- **Uniform explicit `Cᵐ` bound for the polynomial packets:**
`‖Dʲ (elemPktFun ρ n m σ) x‖ ≤ elemBumpConst3D m` for all `j ≤ m` (`ρ ≤ 1`). -/
theorem norm_iteratedFDeriv_elemPktFun_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {n : ℕ} (hn : 0 < n)
    {m j : ℕ} (hj : j ≤ m) (σ : Fin (n ^ 3) → Bool) (x : R3) :
    ‖iteratedFDeriv ℝ j (elemPktFun ρ n m σ) x‖ ≤ elemBumpConst3D m := by
  have hh := gridStep_pos hρ hn
  have hh1 := gridStep_le_one hρ1 hn
  have hcd : ∀ t : Fin (n ^ 3), ContDiff ℝ j (elemGridBump ρ n m (gridEquiv n t)) :=
    fun t => (contDiff_elemGridBump ρ n m (gridEquiv n t)).of_le (by exact_mod_cast hj)
  have hfun : elemPktFun ρ n m σ = gridStep ρ n ^ m •
      (fun x => ∑ t, bitSign (σ t) • elemGridBump ρ n m (gridEquiv n t) x) := by
    funext x; simp [elemPktFun, smul_eq_mul]
  have hsum : iteratedFDeriv ℝ j
      (fun x => ∑ t, bitSign (σ t) • elemGridBump ρ n m (gridEquiv n t) x) x =
      ∑ t, bitSign (σ t) • iteratedFDeriv ℝ j (elemGridBump ρ n m (gridEquiv n t)) x := by
    rw [iteratedFDeriv_sum (fun t _ => (hcd t).const_smul (bitSign (σ t))), Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact iteratedFDeriv_const_smul_apply (a := bitSign (σ t)) (hcd t).contDiffAt
  rw [hfun, iteratedFDeriv_const_smul_apply
    ((ContDiff.sum fun t _ => (hcd t).const_smul (bitSign (σ t))).contDiffAt), hsum,
    norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hh]
  have hB : ‖∑ t, bitSign (σ t) • iteratedFDeriv ℝ j (elemGridBump ρ n m (gridEquiv n t)) x‖ ≤
      elemBumpConst3D m * (gridStep ρ n)⁻¹ ^ j := by
    by_cases hx : ∃ t, x ∈ closedBall (gridPt ρ n (gridEquiv n t)) (gridStep ρ n / 3)
    · obtain ⟨t, ht⟩ := hx
      rw [Finset.sum_eq_single t (fun t' _ ht' => ?_) (fun h => absurd (Finset.mem_univ t) h)]
      · rw [norm_smul, Real.norm_eq_abs, abs_bitSign, one_mul]
        exact norm_iteratedFDeriv_elemGridBump_le hρ hn _ hj x
      · have hne : gridEquiv n t ≠ gridEquiv n t' :=
          fun h => ht' ((gridEquiv n).injective h).symm
        have hnot := not_mem_closedBall_of_ne hρ hn hne ht
        have h0 : iteratedFDeriv ℝ j (elemGridBump ρ n m (gridEquiv n t')) x = 0 := by
          by_contra h
          exact hnot (tsupport_elemGridBump_subset hρ hn m _ (support_iteratedFDeriv_subset j h))
        rw [h0, smul_zero]
    · push Not at hx
      rw [Finset.sum_eq_zero fun t _ => ?_, norm_zero]
      · have := one_le_elemBumpConst3D m; positivity
      · have h0 : iteratedFDeriv ℝ j (elemGridBump ρ n m (gridEquiv n t)) x = 0 := by
          by_contra h
          exact hx t (tsupport_elemGridBump_subset hρ hn m _ (support_iteratedFDeriv_subset j h))
        rw [h0, smul_zero]
  have hpow : gridStep ρ n ^ m * (gridStep ρ n)⁻¹ ^ j = gridStep ρ n ^ (m - j) := by
    rw [← Nat.sub_add_cancel hj, pow_add, Nat.add_sub_cancel, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hh.ne', one_pow, mul_one]
  calc gridStep ρ n ^ m * ‖∑ t, bitSign (σ t) • iteratedFDeriv ℝ j
        (elemGridBump ρ n m (gridEquiv n t)) x‖
      ≤ gridStep ρ n ^ m * (elemBumpConst3D m * (gridStep ρ n)⁻¹ ^ j) := by gcongr
    _ = elemBumpConst3D m * gridStep ρ n ^ (m - j) := by rw [← hpow]; ring
    _ ≤ elemBumpConst3D m * 1 := by
        gcongr
        · exact zero_le_one.trans (one_le_elemBumpConst3D m)
        · exact pow_le_one₀ hh.le hh1
    _ = elemBumpConst3D m := mul_one _

theorem norm_lt_of_elemPktFun_ne {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) {m : ℕ}
    {σ : Fin (n ^ 3) → Bool} {x : R3} (hx : elemPktFun ρ n m σ x ≠ 0) : ‖x‖ < ρ := by
  have hh := gridStep_pos hρ hn
  have hex : ∃ t, elemGridBump ρ n m (gridEquiv n t) x ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    unfold elemPktFun
    rw [Finset.sum_eq_zero fun t _ => by rw [h t, mul_zero], mul_zero]
  obtain ⟨t, ht⟩ := hex
  have h1 := norm_sub_lt_of_elemGridBump_ne hρ hn _ ht
  have h2 := norm_gridPt_le hρ hn (gridEquiv n t)
  have h3 : gridStep ρ n ≤ ρ / 4 := by
    have := gridStep_mul (ρ := ρ) hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  calc ‖x‖ = ‖(x - gridPt ρ n (gridEquiv n t)) + gridPt ρ n (gridEquiv n t)‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖x - gridPt ρ n (gridEquiv n t)‖ + ‖gridPt ρ n (gridEquiv n t)‖ := norm_add_le _ _
    _ < ρ := by linarith

theorem memLp_elemPktFun {X : Set R3} {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {n : ℕ} (hn : 0 < n) (m : ℕ) (σ : Fin (n ^ 3) → Bool) :
    MemLp (fun x => ((elemPktFun ρ n m σ x : ℝ) : ℂ)) ∞ ((volume : Measure R3).restrict X) := by
  have := NovikovVolumeEquation3D.isFiniteMeasure_restrict_X hXsub
  refine MemLp.of_bound (Complex.continuous_ofReal.comp
    (contDiff_elemPktFun ρ n m σ).continuous).aestronglyMeasurable (elemBumpConst3D m)
    (Eventually.of_forall fun x => ?_)
  rw [Complex.norm_real]
  simpa [norm_iteratedFDeriv_zero] using
    norm_iteratedFDeriv_elemPktFun_le hρ hρ1 hn (Nat.zero_le m) σ x

/-- The polynomial-bump packet as a contrast in `L^∞(X)`. -/
def elemPktL {X : Set R3} {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) {n : ℕ} (hn : 0 < n) (m : ℕ) (σ : Fin (n ^ 3) → Bool) : LInfR3 X :=
  (memLp_elemPktFun hXsub hρ hρ1 hn m σ).toLp _

/-- Every explicit polynomial-bump packet lies in `smoothClass X m (elemBumpConst3D m)`. -/
theorem elemPktL_mem_smoothClass {X : Set R3} {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hball : closedBall (0 : R3) ρ ⊆ X) {n : ℕ} (hn : 0 < n)
    (m : ℕ) (σ : Fin (n ^ 3) → Bool) :
    elemPktL hXsub hρ hρ1 hn m σ ∈ smoothClass X m (elemBumpConst3D m) := by
  refine ⟨elemPktFun ρ n m σ, contDiff_elemPktFun ρ n m σ, fun x hx => hball ?_,
    fun j hj x => norm_iteratedFDeriv_elemPktFun_le hρ hρ1 hn hj σ x,
    (memLp_elemPktFun hXsub hρ hρ1 hn m σ).coeFn_toLp⟩
  rw [mem_closedBall_zero_iff]
  exact (norm_lt_of_elemPktFun_ne hρ hn hx).le

/-- Exact real volume of the unit closed ball in `ℝ³`: `4π / 3`. -/
theorem volume_real_closedBall_one_eq :
    (volume : Measure R3).real (closedBall (0 : R3) 1) = 4 * Real.pi / 3 := by
  rw [Measure.real, volume_closedBall_R3 0 zero_le_one,
    ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity)]
  ring

/-- Elementary packet separation squared: `4 (3/4)^{2(m+1)} h^{2m} (h/6)³ (4π/3)`. -/
def elemPktSepSq3D (ρ : ℝ) (n m : ℕ) : ℝ :=
  4 * ((3 / 4 : ℝ) ^ (m + 1)) ^ 2 * gridStep ρ n ^ (2 * m) *
    ((gridStep ρ n / 6) ^ 3 * (4 * Real.pi / 3))

/-- Elementary packet separation constant `c₂_elem(ρ, m)` (zero `volume`). -/
def elemPktSepConst3D (ρ : ℝ) (m : ℕ) : ℝ :=
  2 * (3 / 4 : ℝ) ^ (m + 1) * (ρ / 4) ^ m *
    Real.sqrt ((ρ / 24) ^ 3 * (4 * Real.pi / 3) / 8)

theorem elemPktSepConst3D_pos {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) : 0 < elemPktSepConst3D ρ m := by
  have := Real.pi_pos; unfold elemPktSepConst3D; positivity

theorem sqrt_elemPktSepSq3D_mul {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Real.sqrt (elemPktSepSq3D ρ n m) * Real.sqrt ((n ^ 3 : ℕ) / 8 : ℝ) =
      elemPktSepConst3D ρ m * (n : ℝ) ^ (-(m : ℝ)) := by
  have hπ := Real.pi_pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : gridStep ρ n = ρ / 4 / n := by unfold gridStep; field_simp
  rw [← Real.sqrt_mul (by unfold elemPktSepSq3D; have := gridStep_pos hρ hn; positivity)]
  unfold elemPktSepSq3D elemPktSepConst3D
  rw [Real.rpow_neg hnr.le, Real.rpow_natCast, hh]
  have e : 4 * ((3 / 4 : ℝ) ^ (m + 1)) ^ 2 * (ρ / 4 / n) ^ (2 * m) *
      ((ρ / 4 / n / 6) ^ 3 * (4 * Real.pi / 3)) * (((n ^ 3 : ℕ) : ℝ) / 8) =
      ((3 / 4 : ℝ) ^ (m + 1) * ((ρ / 4) ^ m / (n : ℝ) ^ m)) ^ 2 *
        (2 ^ 2 * ((ρ / 24) ^ 3 * (4 * Real.pi / 3) / 8)) := by
    have hn0 : (n : ℝ) ≠ 0 := hnr.ne'
    push_cast
    simp only [div_pow]
    field_simp
    ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  field_simp

/-- **Hamming separation of the explicit polynomial-bump packets in `L²(X)`.** -/
theorem elemPktSepSq3D_mul_hamming_le {X : Set R3} {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hball : closedBall (0 : R3) ρ ⊆ X) {n : ℕ} (hn : 0 < n) (m : ℕ)
    (σ σ' : Fin (n ^ 3) → Bool) :
    elemPktSepSq3D ρ n m * (MandacheMetricEntropyOptimality.hammingDist σ σ' : ℝ) ≤
      dist (toL2 hXsub (elemPktL hXsub hρ hρ1 hn m σ))
        (toL2 hXsub (elemPktL hXsub hρ hρ1 hn m σ')) ^ 2 := by
  have := NovikovVolumeEquation3D.isFiniteMeasure_restrict_X hXsub
  have hh := gridStep_pos hρ hn
  set h := gridStep ρ n
  set V₁ := (volume : Measure R3).real (closedBall (0 : R3) 1)
  set g : R3 → ℝ := fun y => (elemPktFun ρ n m σ y - elemPktFun ρ n m σ' y) ^ 2
  have hgc : Continuous g :=
    ((contDiff_elemPktFun ρ n m σ).continuous.sub
      (contDiff_elemPktFun ρ n m σ').continuous).pow 2
  set B : Fin (n ^ 3) → Set R3 := fun t => closedBall (gridPt ρ n (gridEquiv n t)) (h / 6)
  have hdist : dist (toL2 hXsub (elemPktL hXsub hρ hρ1 hn m σ))
      (toL2 hXsub (elemPktL hXsub hρ hρ1 hn m σ')) ^ 2 = ∫ y in X, g y := by
    rw [dist_eq_norm, norm_sq_L2X]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (toL2 hXsub (elemPktL hXsub hρ hρ1 hn m σ))
        (toL2 hXsub (elemPktL hXsub hρ hρ1 hn m σ')),
      toL2_ae hXsub (elemPktL hXsub hρ hρ1 hn m σ),
      toL2_ae hXsub (elemPktL hXsub hρ hρ1 hn m σ'),
      (memLp_elemPktFun hXsub hρ hρ1 hn m σ).coeFn_toLp,
      (memLp_elemPktFun hXsub hρ hρ1 hn m σ').coeFn_toLp] with y h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3]
    change ‖(elemPktL hXsub hρ hρ1 hn m σ : R3 → ℂ) y -
      (elemPktL hXsub hρ hρ1 hn m σ' : R3 → ℂ) y‖ ^ 2 = _
    rw [elemPktL, elemPktL, h4, h5, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  have hBsub : (⋃ t ∈ (univ : Finset (Fin (n ^ 3))), B t) ⊆ X := by
    intro y hy
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hy
    obtain ⟨t, ht⟩ := hy
    refine hball ?_
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at ht
    have h2 := norm_gridPt_le hρ hn (gridEquiv n t)
    have h3 : h ≤ ρ / 4 := by
      have := gridStep_mul (ρ := ρ) hn
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    calc ‖y‖ = ‖(y - gridPt ρ n (gridEquiv n t)) + gridPt ρ n (gridEquiv n t)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖y - gridPt ρ n (gridEquiv n t)‖ + ‖gridPt ρ n (gridEquiv n t)‖ := norm_add_le _ _
      _ ≤ ρ := by linarith
  have hgX : IntegrableOn g X := by
    refine Integrable.of_bound hgc.aestronglyMeasurable ((2 * elemBumpConst3D m) ^ 2)
      (Eventually.of_forall fun y => ?_)
    have h1 := norm_iteratedFDeriv_elemPktFun_le hρ hρ1 hn (Nat.zero_le m) σ y
    have h2 := norm_iteratedFDeriv_elemPktFun_le hρ hρ1 hn (Nat.zero_le m) σ' y
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1 h2
    simp only [g, Real.norm_eq_abs, abs_pow]
    have h3 : |elemPktFun ρ n m σ y - elemPktFun ρ n m σ' y| ≤ 2 * elemBumpConst3D m := by
      have := abs_sub (elemPktFun ρ n m σ y) (elemPktFun ρ n m σ' y)
      linarith
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hmono : ∫ y in ⋃ t ∈ (univ : Finset (Fin (n ^ 3))), B t, g y ≤ ∫ y in X, g y :=
    setIntegral_mono_set hgX (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hBsub)
  have hdisj : Set.Pairwise (↑(univ : Finset (Fin (n ^ 3)))) (Function.onFun Disjoint B) := by
    intro t _ t' _ htt'
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    have hne : gridEquiv n t ≠ gridEquiv n t' := fun h' => htt' ((gridEquiv n).injective h')
    have hsub : ∀ s, B s ⊆ closedBall (gridPt ρ n (gridEquiv n s)) (h / 3) :=
      fun s => closedBall_subset_closedBall (by linarith)
    exact not_mem_closedBall_of_ne hρ hn hne (hsub t hy) (hsub t' hy')
  rw [integral_biUnion_finset _ (fun t _ => measurableSet_closedBall) hdisj
    (fun t _ => hgc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))] at hmono
  have hball_lb : ∀ t,
      (h / 6) ^ 3 * V₁ * (((3 / 4 : ℝ) ^ (m + 1)) ^ 2 *
        (h ^ m) ^ 2 * (bitSign (σ t) - bitSign (σ' t)) ^ 2) ≤ ∫ y in B t, g y := by
    intro t
    have hconst : ∫ _y in B t, (((3 / 4 : ℝ) ^ (m + 1)) ^ 2 *
        (h ^ m) ^ 2 * (bitSign (σ t) - bitSign (σ' t)) ^ 2) =
        (h / 6) ^ 3 * V₁ * (((3 / 4 : ℝ) ^ (m + 1)) ^ 2 *
          (h ^ m) ^ 2 * (bitSign (σ t) - bitSign (σ' t)) ^ 2) := by
      rw [setIntegral_const, smul_eq_mul, volume_real_closedBall_R3 _ (by positivity)]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (measure_closedBall_lt_top.ne))
      (hgc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      measurableSet_closedBall fun y hy => ?_
    have hy3 : y ∈ closedBall (gridPt ρ n (gridEquiv n t)) (h / 3) :=
      closedBall_subset_closedBall (by linarith) hy
    have hge : (3 / 4 : ℝ) ^ (m + 1) ≤ elemGridBump ρ n m (gridEquiv n t) y :=
      elemGridBump_ge_on_inner hρ hn m _
        (by simpa only [B, h, mem_closedBall, dist_eq_norm] using hy)
    have hsq : ((3 / 4 : ℝ) ^ (m + 1)) ^ 2 ≤ elemGridBump ρ n m (gridEquiv n t) y ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    simp only [g]
    rw [elemPktFun_eq_of_mem hρ hn m σ t hy3, elemPktFun_eq_of_mem hρ hn m σ' t hy3]
    have hfac : (h ^ m * (bitSign (σ t) * elemGridBump ρ n m (gridEquiv n t) y) -
        h ^ m * (bitSign (σ' t) * elemGridBump ρ n m (gridEquiv n t) y)) ^ 2 =
        elemGridBump ρ n m (gridEquiv n t) y ^ 2 *
          ((h ^ m) ^ 2 * (bitSign (σ t) - bitSign (σ' t)) ^ 2) := by ring
    rw [hfac, mul_assoc (((3 / 4 : ℝ) ^ (m + 1)) ^ 2)]
    exact mul_le_mul_of_nonneg_right hsq (by positivity)
  have hsum_le : ∑ t : Fin (n ^ 3),
      (h / 6) ^ 3 * V₁ * (((3 / 4 : ℝ) ^ (m + 1)) ^ 2 *
        (h ^ m) ^ 2 * (bitSign (σ t) - bitSign (σ' t)) ^ 2) ≤ ∫ y in X, g y :=
    (Finset.sum_le_sum fun t _ => hball_lb t).trans hmono
  rw [hdist]
  refine le_trans (le_of_eq ?_) hsum_le
  have hham : (MandacheMetricEntropyOptimality.hammingDist σ σ' : ℝ) =
      ∑ t, (if σ t ≠ σ' t then (1 : ℝ) else 0) := by
    unfold MandacheMetricEntropyOptimality.hammingDist
    rw [Finset.card_filter]; push_cast; rfl
  rw [hham, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [bitSign_sub_sq]
  unfold elemPktSepSq3D
  have hVeq : V₁ = 4 * Real.pi / 3 := volume_real_closedBall_one_eq
  rw [hVeq, ← pow_mul]
  ring

/-- **Zero-existential smooth packing of `Cᵐ(M)` in 3D:** requires only the explicit closed-form
bound `elemBumpConst3D m ≤ M` (zero `bumpConst m`, zero `ContDiffBump`). -/
theorem exists_smoothClass_packing_elem {X : Set R3} {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hball : closedBall (0 : R3) ρ ⊆ X) (m : ℕ) {M : ℝ} (hM : elemBumpConst3D m ≤ M) {n : ℕ}
    (hn : 0 < n) :
    ∃ S : Finset (L2X X), (S : Set (L2X X)) ⊆ toL2 hXsub '' smoothClass X m M ∧
      2 ^ (n ^ 3 / 4) ≤ S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → elemPktSepConst3D ρ m * (n : ℝ) ^ (-(m : ℝ)) ≤ dist x y := by
  have hpos : 0 < Real.sqrt (elemPktSepSq3D ρ n m) := by
    have := gridStep_pos hρ hn
    have := Real.pi_pos
    exact Real.sqrt_pos.mpr (by unfold elemPktSepSq3D; positivity)
  obtain ⟨S, hS, hcard, hsep⟩ := exists_orthogonal_packet_packing (n ^ 3)
    (fun σ => toL2 hXsub (elemPktL hXsub hρ hρ1 hn m σ)) hpos (fun σ σ' => by
      have h0 : 0 ≤ elemPktSepSq3D ρ n m := by
        have := gridStep_pos hρ hn
        have := Real.pi_pos
        unfold elemPktSepSq3D; positivity
      rw [Real.sq_sqrt h0]
      exact elemPktSepSq3D_mul_hamming_le hXsub hρ hρ1 hball hn m σ σ')
  refine ⟨S, fun x hx => ?_, hcard, fun x hx y hy hxy => ?_⟩
  · obtain ⟨σ, rfl⟩ := hS hx
    refine ⟨elemPktL hXsub hρ hρ1 hn m σ, ?_, rfl⟩
    obtain ⟨f, h1, h2, h3, h4⟩ := elemPktL_mem_smoothClass hXsub hρ hρ1 hball hn m σ
    exact ⟨f, h1, h2, fun j hj x => (h3 j hj x).trans hM, h4⟩
  · rw [← sqrt_elemPktSepSq3D_mul hρ hn m]
    have := hsep x hx y hy hxy
    push_cast at this ⊢
    exact this

end ElemPolyBump3D

/-! ### Section 4: 100% closed-form 3D nonlinear Mandache optimality -/

section ElemMandache3D

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D (L2X)
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.LimitedApertureStability3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.ElementaryConstants3D
open MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality
open MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D

/-- Elementary upper bound for `LimitedApertureStability3D.totalOpBound k hR M`:
`1 + |B_R|^{1/2} (Λ_elem · k² √(R/(2π)) M)`. -/
def elemMandacheTotalOp3D (k R M : ℝ) : ℝ :=
  1 + ballVol R ^ (1 / 2 : ℝ) *
    (elemResolventBound3D k R M * (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M))

/-- Elementary upper bound for `NonlinearMandacheOptimality3D.coeffBound k hR M`. -/
def elemCoeffBound3D (k R M : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * (M * elemMandacheTotalOp3D k R M) *
    (ballVol R * Real.exp (6 * (|k| * R)))

/-- Elementary upper bound for `NonlinearMandacheOptimality3D.tailConst k hR M`. -/
def elemTailConst3D (k R M : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * (M * elemMandacheTotalOp3D k R M) * ballVol R *
    ((2 + NonlinearMandacheOptimality3D.taylorConst k R) *
      NonlinearMandacheOptimality3D.taylorConst k R)

/-- Elementary 3D covering-entropy prefactor. -/
def elemFFCoverConst3D (k R M : ℝ) : ℝ :=
  expDecayCoverConst 1 6 (elemCoeffBound3D k R M) 1 (2 * elemTailConst3D k R M) 1

/-- **100% elementary 3D nonlinear Mandache noise threshold** `δ₀_elem(k, R, M)`. -/
def elemNlNoiseThreshold3D (k R M : ℝ) : ℝ :=
  entropyNoiseThreshold 2 (Real.log 2 / 8) (elemFFCoverConst3D k R M)
    (2 * (2 * elemTailConst3D k R M) * Real.exp 1) 3 7 (2 * elemTailConst3D k R M)

/-- **100% elementary 3D nonlinear Mandache leading constant** `c_elem(k, R, ρ, m, M)`. -/
def elemNlLogConst3D (k R ρ : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  entropyLogConst (Real.log 2 / 8) (elemPktSepConst3D ρ m) (elemFFCoverConst3D k R M) m 3

theorem elemMandacheTotalOp3D_pos {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    0 < elemMandacheTotalOp3D k R M := by
  have hπ := Real.pi_pos
  have hΛ := (elemResolventBound3D_pos hk hR hM).le
  have hB := ballVol_nonneg hR.le
  unfold elemMandacheTotalOp3D; positivity

theorem totalOpBound_le_elemMandache {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    totalOpBound k hR M ≤ elemMandacheTotalOp3D k R M := by
  have hπ := Real.pi_pos
  have hB := ballVol_nonneg hR.le
  have hΛ := explicitResolventBound_le_elem hk hR hM
  unfold totalOpBound elemMandacheTotalOp3D
  gcongr

theorem coeffBound_le_elem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    coeffBound k hR M ≤ elemCoeffBound3D k R M := by
  have hπ := Real.pi_pos
  have hB := ballVol_nonneg hR.le
  have hT := totalOpBound_le_elemMandache hk hR hM
  unfold coeffBound elemCoeffBound3D
  gcongr

theorem tailConst_le_elem {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    tailConst k hR M ≤ elemTailConst3D k R M := by
  have hπ := Real.pi_pos
  have hB := ballVol_nonneg hR.le
  have hT := totalOpBound_le_elemMandache hk hR hM
  have ht := (NonlinearMandacheOptimality3D.taylorConst_pos k R).le
  have h2t : 0 ≤ 2 + NonlinearMandacheOptimality3D.taylorConst k R := by linarith
  unfold tailConst elemTailConst3D
  gcongr

theorem elemCoeffBound3D_nonneg {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    0 ≤ elemCoeffBound3D k R M := by
  have hπ := Real.pi_pos
  have hB := ballVol_nonneg hR.le
  have hT := (elemMandacheTotalOp3D_pos hk hR hM).le
  unfold elemCoeffBound3D; positivity

theorem elemTailConst3D_pos {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 < M) :
    0 < elemTailConst3D k R M := by
  have hπ := Real.pi_pos
  have hB := ballVol_pos hR
  have hT := elemMandacheTotalOp3D_pos hk hR hM.le
  have ht := NonlinearMandacheOptimality3D.taylorConst_pos k R
  unfold elemTailConst3D; positivity

theorem elemFFCoverConst3D_pos (k R M : ℝ) : 0 < elemFFCoverConst3D k R M := by
  unfold elemFFCoverConst3D expDecayCoverConst
  dsimp only
  positivity

theorem elemNlNoiseThreshold3D_pos {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 < M) :
    0 < elemNlNoiseThreshold3D k R M := by
  have hT := elemTailConst3D_pos hk hR hM
  exact entropyNoiseThreshold_pos 2 (by positivity) (by positivity)

theorem elemNlLogConst3D_pos {k R ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) (M : ℝ) :
    0 < elemNlLogConst3D k R ρ m M :=
  entropyLogConst_pos (by have := Real.log_pos one_lt_two; positivity)
    (elemPktSepConst3D_pos hρ m) (elemFFCoverConst3D_pos k R M)

/-- Elementary covering-entropy partition for the 3D nonlinear far-field map. -/
theorem exists_farFieldMap_partition_elem {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {M : ℝ} (hM : 0 < M) {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ 2 * elemTailConst3D k R M) :
    ∃ N : ℕ, HasDiamPartition (farFieldMap k hX hR hXsub) (passiveBall X M) δ N ∧
      (N : ℝ) ≤ Real.exp (elemFFCoverConst3D k R M *
        (Real.log (2 * (2 * elemTailConst3D k R M) * Real.exp 1 / δ)) ^ (6 + 1)) := by
  classical
  set F := farFieldMap k hX hR hXsub
  set K := passiveBall X M
  let pre : FFData → Option (LInfR3 X) := fun y =>
    if h : ∃ η ∈ K, F η = y then some h.choose else none
  have hpre : ∀ η ∈ K, ∃ η' ∈ K, pre (F η) = some η' ∧ F η' = F η := by
    intro η hη
    have h : ∃ η' ∈ K, F η' = F η := ⟨η, hη, rfl⟩
    exact ⟨h.choose, h.choose_spec.1, by simp only [pre, dite_eq_left h], h.choose_spec.2⟩
  let Φ : FFData → (Fin 3 → ℕ) × (Fin 3 → ℕ) → ℂ := fun y i =>
    match pre y with
    | some η => ffCoeff k hX hR hXsub η i
    | none => 0
  have hΦ : ∀ η ∈ K, ∃ η' ∈ K, F η' = F η ∧ ∀ i, Φ (F η) i = ffCoeff k hX hR hXsub η' i := by
    intro η hη
    obtain ⟨η', hη', hs, hF⟩ := hpre η hη
    exact ⟨η', hη', hF, fun i => by simp only [Φ, hs]⟩
  refine exists_exp_decay_partition F K Φ (fun L => mIdx L ×ˢ mIdx L) (A := 1) (r := 6)
    le_rfl (elemCoeffBound3D_nonneg hk hR hM.le) one_pos
    (by have := elemTailConst3D_pos hk hR hM; positivity) one_pos ?_ ?_ ?_ hδ0 hδle
  · intro L
    rw [Finset.card_product, card_mIdx, one_mul, ← pow_add]
  · intro η hη L i _
    obtain ⟨η', hη', _, hc⟩ := hΦ η hη
    rw [hc i]
    exact (norm_ffCoeff_le hk hX hR hXsub hM.le η' hη'.1 hη'.2 i).trans
      (coeffBound_le_elem hk hR hM.le)
  · intro L η₁ h₁ η₂ h₂
    obtain ⟨η₁', h₁', hF₁, hc₁⟩ := hΦ η₁ h₁
    obtain ⟨η₂', h₂', hF₂, hc₂⟩ := hΦ η₂ h₂
    simp only [hc₁, hc₂]
    rw [← hF₁, ← hF₂]
    refine (dist_farFieldMap_le_coeff hk hX hR hXsub hM.le h₁' h₂' L).trans ?_
    have ht := tailConst_le_elem hk hR hM.le
    gcongr

theorem farFieldMapL2_entropy_hyps_closed_form {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hball : closedBall (0 : R3) ρ ⊆ X) (m : ℕ)
    {M : ℝ} (hM : elemBumpConst3D m ≤ M) :
    ∃ S : ℕ → Finset (L2X X),
      (∀ n : ℕ, 2 ≤ n → (S n : Set (L2X X)) ⊆ toL2 hXsub '' smoothClass X m M) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ x₁ ∈ S n, ∀ x₂ ∈ S n, x₁ ≠ x₂ →
        elemPktSepConst3D ρ m * (n : ℝ) ^ (-(m : ℝ)) ≤ dist x₁ x₂) ∧
      (∀ n : ℕ, 2 ≤ n → Real.exp (Real.log 2 / 8 * (n : ℝ) ^ (3 : ℝ)) ≤ ((S n).card : ℝ)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 2 * elemTailConst3D k R M →
        ∃ N : ℕ, HasDiamPartition (farFieldMapL2 k hX hR hXsub M)
            (toL2 hXsub '' smoothClass X m M) δ N ∧
          (N : ℝ) ≤ Real.exp (elemFFCoverConst3D k R M *
            (Real.log (2 * (2 * elemTailConst3D k R M) * Real.exp 1 / δ)) ^ ((7 : ℕ) : ℝ))) := by
  classical
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_elemBumpConst3D m)).trans_le hM
  let S : ℕ → Finset (L2X X) := fun n =>
    if hn : 0 < n then (exists_smoothClass_packing_elem hXsub hρ hρ1 hball m hM hn).choose else ∅
  have hS : ∀ n (hn : 0 < n),
      S n = (exists_smoothClass_packing_elem hXsub hρ hρ1 hball m hM hn).choose :=
    fun n hn => dite_eq_left hn
  refine ⟨S, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun δ hδ0 hδle => ?_⟩
  · rw [hS n (by omega)]
    exact (exists_smoothClass_packing_elem hXsub hρ hρ1 hball m hM (by omega)).choose_spec.1
  · rw [hS n (by omega)]
    exact (exists_smoothClass_packing_elem hXsub hρ hρ1 hball m hM (by omega)).choose_spec.2.2
  · rw [hS n (by omega)]
    refine (exp_le_two_pow_div hn).trans ?_
    exact_mod_cast
      (exists_smoothClass_packing_elem hXsub hρ hρ1 hball m hM (by omega)).choose_spec.2.1
  · obtain ⟨N, hN, hNle⟩ := exists_farFieldMap_partition_elem hk hX hR hXsub hM0 hδ0 hδle
    refine ⟨N, hasDiamPartition_image
      (hasDiamPartition_mono_set hN (smoothClass_subset_passiveBall hXsub m hM0.le))
      fun η hη => farFieldMapL2_toL2 k hX hR hXsub
        (smoothClass_subset_passiveBall hXsub m hM0.le hη), ?_⟩
    rw [Real.rpow_natCast]
    exact hNle

/-- **100% closed-form 3D nonlinear Mandache logarithmic lower bound (full sphere and any caps):**
zero existential constants (`bumpConst m` replaced by `elemBumpConst3D m = (18 · 2^m)^{m+1}`),
zero `ContDiffBump`, zero `volume`, and zero `explicitResolventBound` — every threshold and
constant is a 100% elementary closed form in `(k, R, ρ, m, M)`. -/
theorem nonlinear_mandache_log_lower_bound_3D_closed_form {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hball : closedBall (0 : R3) ρ ⊆ X) {m : ℕ} (hm : 1 ≤ m)
    {M : ℝ} (hM : elemBumpConst3D m ≤ M) {δ : ℝ} (hδ0 : 0 < δ)
    (hδle : δ ≤ elemNlNoiseThreshold3D k R M) :
    ∃ η₁ ∈ smoothClass X m M, ∃ η₂ ∈ smoothClass X m M,
      (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
        ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) ∧
      elemNlLogConst3D k R ρ m M *
          (Real.log (2 * (2 * elemTailConst3D k R M) * Real.exp 1 / δ)) ^
            (-((m : ℝ) * 7 / 3)) ≤
        ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ ∧
      ∀ (C₁ C₂ : Set R3) (ℛ : (C₁ → C₂ → ℂ) → L2X X),
        (elemNlLogConst3D k R ρ m M / 2) *
            (Real.log (2 * (2 * elemTailConst3D k R M) * Real.exp 1 / δ)) ^
              (-((m : ℝ) * 7 / 3)) ≤
          max ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₁‖
            ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₂‖ := by
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_elemBumpConst3D m)).trans_le hM
  obtain ⟨S, hSK, hsep, hcard, hcov⟩ :=
    farFieldMapL2_entropy_hyps_closed_form hk hX hR hXsub hρ hρ1 hball m hM
  have hT := elemTailConst3D_pos hk hR hM0
  obtain ⟨u₁, hu₁, u₂, hu₂, -, hF, hdist, hmin⟩ :=
    mandache_entropy_log_minimax_lower_bound (farFieldMapL2 k hX hR hXsub M)
      (toL2 hXsub '' smoothClass X m M) S (n₀ := 2)
      (by have := Real.log_pos one_lt_two; positivity) (elemPktSepConst3D_pos hρ m)
      (by exact_mod_cast hm) (by norm_num) (elemFFCoverConst3D_pos k R M) (by positivity)
      (by norm_num) (by positivity) hSK hsep hcard hcov hδ0 hδle
  obtain ⟨η₁, h₁, rfl⟩ := hu₁
  obtain ⟨η₂, h₂, rfl⟩ := hu₂
  have p₁ := smoothClass_subset_passiveBall hXsub m hM0.le h₁
  have p₂ := smoothClass_subset_passiveBall hXsub m hM0.le h₂
  rw [farFieldMapL2_toL2 k hX hR hXsub p₁, farFieldMapL2_toL2 k hX hR hXsub p₂] at hF
  have hexp : (m : ℝ) * 7 / 3 = (m : ℝ) * ((7 : ℕ) : ℝ) / 3 := by norm_num
  refine ⟨η₁, h₁, η₂, h₂, fun ω θ hω hθ => ?_, ?_, fun C₁ C₂ ℛ => ?_⟩
  · have := norm_farFieldData_sub_le_dist hk hX hR hXsub hM0.le p₁ p₂
      (⟨ω, mem_sphere_zero_iff_norm.mpr hω⟩, ⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩)
    exact this.trans hF
  · rw [← dist_eq_norm, hexp]
    exact hdist
  · rw [← dist_eq_norm, ← dist_eq_norm, hexp]
    exact hmin (fun _ => ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ))

/-- **No Hölder stability from any direction sets (3D, nonlinear), zero-existential hypothesis
`elemBumpConst3D m ≤ M`.** -/
theorem nonlinear_no_holder_from_directions_3D_closed_form {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hball : closedBall (0 : R3) ρ ⊆ X) {m : ℕ} (hm : 1 ≤ m)
    {M : ℝ} (hM : elemBumpConst3D m ≤ M) (C₁ C₂ : Set R3) (hC₁ : C₁ ⊆ sphere (0 : R3) 1)
    (hC₂ : C₂ ⊆ sphere (0 : R3) 1) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) :
    ¬ ∀ η₁ ∈ smoothClass X m M, ∀ η₂ ∈ smoothClass X m M, ∀ δ : ℝ, 0 ≤ δ →
      (∀ ω ∈ C₁, ∀ θ ∈ C₂,
        ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) →
      ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ ≤ C * δ ^ γ := by
  intro hhol
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_elemBumpConst3D m)).trans_le hM
  obtain ⟨S, hSK, hsep, hcard, hcov⟩ :=
    farFieldMapL2_entropy_hyps_closed_form hk hX hR hXsub hρ hρ1 hball m hM
  have hT := elemTailConst3D_pos hk hR hM0
  refine mandache_entropy_rules_out_conditional_holder (farFieldMapL2 k hX hR hXsub M)
    (toL2 hXsub '' smoothClass X m M) S (n₀ := 2)
    (by have := Real.log_pos one_lt_two; positivity) (elemPktSepConst3D_pos hρ m)
    (by exact_mod_cast hm) (by norm_num) (elemFFCoverConst3D_pos k R M) (by positivity)
    (by norm_num) (by positivity) hSK hsep hcard hcov hC hγ ?_
  rintro _ ⟨η₁, h₁, rfl⟩ _ ⟨η₂, h₂, rfl⟩
  have p₁ := smoothClass_subset_passiveBall hXsub m hM0.le h₁
  have p₂ := smoothClass_subset_passiveBall hXsub m hM0.le h₂
  rw [farFieldMapL2_toL2 k hX hR hXsub p₁, farFieldMapL2_toL2 k hX hR hXsub p₂, dist_eq_norm]
  exact hhol η₁ h₁ η₂ h₂ _ dist_nonneg fun ω hω θ hθ =>
    norm_farFieldData_sub_le_dist hk hX hR hXsub hM0.le p₁ p₂ (⟨ω, hC₁ hω⟩, ⟨θ, hC₂ hθ⟩)

/-- **No reconstruction algorithm has a Hölder rate (3D, nonlinear, any direction sets),
zero-existential hypothesis `elemBumpConst3D m ≤ M`.** -/
theorem nonlinear_no_holder_reconstruction_3D_closed_form {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hball : closedBall (0 : R3) ρ ⊆ X) {m : ℕ} (hm : 1 ≤ m)
    {M : ℝ} (hM : elemBumpConst3D m ≤ M) (C₁ C₂ : Set R3) (hC₁ : C₁ ⊆ sphere (0 : R3) 1)
    (hC₂ : C₂ ⊆ sphere (0 : R3) 1) (ℛ : (C₁ → C₂ → ℂ) → L2X X) {C γ : ℝ} (hC : 0 ≤ C)
    (hγ : 0 < γ) :
    ¬ ∀ η₁ ∈ smoothClass X m M, ∀ η₂ ∈ smoothClass X m M, ∀ δ : ℝ, 0 ≤ δ →
      (∀ ω ∈ C₁, ∀ θ ∈ C₂,
        ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) →
      max ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₁‖
        ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₂‖ ≤ C * δ ^ γ := by
  intro hhol
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_elemBumpConst3D m)).trans_le hM
  obtain ⟨S, hSK, hsep, hcard, hcov⟩ :=
    farFieldMapL2_entropy_hyps_closed_form hk hX hR hXsub hρ hρ1 hball m hM
  have hT := elemTailConst3D_pos hk hR hM0
  let ℛ' : FFData → L2X X := fun y => ℛ fun ω θ => y (⟨ω.1, hC₁ ω.2⟩, ⟨θ.1, hC₂ θ.2⟩)
  refine mandache_entropy_rules_out_every_holder_rate (farFieldMapL2 k hX hR hXsub M)
    (toL2 hXsub '' smoothClass X m M) S (n₀ := 2)
    (by have := Real.log_pos one_lt_two; positivity) (elemPktSepConst3D_pos hρ m)
    (by exact_mod_cast hm) (by norm_num) (elemFFCoverConst3D_pos k R M) (by positivity)
    (by norm_num) (by positivity) hSK hsep hcard hcov ℛ' hC hγ ?_
  rintro _ ⟨η₁, h₁, rfl⟩ _ ⟨η₂, h₂, rfl⟩
  have p₁ := smoothClass_subset_passiveBall hXsub m hM0.le h₁
  have p₂ := smoothClass_subset_passiveBall hXsub m hM0.le h₂
  have hℛ : ℛ' (farFieldMap k hX hR hXsub η₁) =
      ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) := by
    simp only [ℛ']
    congr 1
    funext ω θ
    exact farFieldMap_apply hk hX hR hXsub hM0.le p₁ _
  rw [farFieldMapL2_toL2 k hX hR hXsub p₁, farFieldMapL2_toL2 k hX hR hXsub p₂, hℛ,
    dist_eq_norm, dist_eq_norm]
  exact hhol η₁ h₁ η₂ h₂ _ dist_nonneg fun ω hω θ hθ =>
    norm_farFieldData_sub_le_dist hk hX hR hXsub hM0.le p₁ p₂ (⟨ω, hC₁ hω⟩, ⟨θ, hC₂ hθ⟩)

end ElemMandache3D

end MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon
