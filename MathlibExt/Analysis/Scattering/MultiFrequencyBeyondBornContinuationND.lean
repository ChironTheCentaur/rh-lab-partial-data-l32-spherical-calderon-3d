/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Topology.UniformSpace.HeineCantor
public import MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
public import MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND

/-!
# Multi-Frequency Beyond-Born DBIM Continuation, Automatic Low-Frequency Born-Ball Entry &
Frequency-Swept Literal 3D Outgoing Helmholtz Reconstruction

Track A Central Spine **Step 34**: proves that ANY arbitrarily strong non-resonant scatterer `η_*`
connected along a continuous parameter/frequency sweep `τ ↦ (S_path τ, γ τ)` (in particular, fixed
strong contrast `γ τ = η_*` swept from low frequency `ω = 0` inside Born's ball up to arbitrarily
high frequency `ω = 1` where `‖S(1).G‖ * ‖η_*‖ ≫ 1`!) is reconstructed by **finite-stage
multi-frequency predictor–corrector Distorted-Born continuation** (`multiFreqHomotopyDbimChain`)
with **ZERO error accumulation across all `M` frequency stages**, **doubly-exponential** clean
refinement, **automatic low-frequency Born-ball entry from literal vacuum `η = 0`** on 3D outgoing
Helmholtz, and a **constructive arbitrary-`B` frequency-stepping witness (`∀ B > 0`)**!

## Main Results

1. **Joint `(S, η)` Banach Resolvent Stability, Distorted-Born Fréchet Perturbation & Tube
   Transfer (`Section 1`):**
   - `systemDist S₁ S₂ := max (max ‖S₁.G - S₂.G‖ ‖S₁.M - S₂.M‖) ‖S₁.u₀ - S₂.u₀‖` with nonnegativity,
     symmetry, and triangle inequality.
   - `isUnit_one_sub_of_norm_lt_one`, `norm_inverse_one_sub_le`, `clmLeftInvPerturb`,
     `clmLeftInvPerturb_apply`, `norm_clmLeftInvPerturb_le`: general Banach Neumann inversion &
     perturbed left-inverse stability.
   - `joint_resolvent_stability`, `norm_resolventTotalField_sub_le`,
     `norm_distortedBornDeriv_sub_le`: explicit joint perturbation bounds when BOTH the scattering
     system `S` (frequency/geometry) AND background contrast `η_bg` vary simultaneously.
   - `exists_joint_beyondBorn_dbim_tube_transfer`: around ANY non-resonant left-invertible pair
     `(S_*, η_*)`, constructs `(ρ_S, r_t, R_t)` (`4 * r_t ≤ R_t`) such that EVERY nearby system
     `systemDist S S_* ≤ ρ_S` and background `‖η_bg - η_*‖ ≤ r_t` inherits non-resonance,
     left-invertibility (`‖K_bg‖ ≤ 2 κ_*`), and uniform clean/noisy DBIM recovery on `R_t / 2`!
2. **Global Heine–Borel Parameter-Varying Multi-Frequency DBIM Continuation (`Section 2`):**
   - `ContinuousOnSystem`, `uniformContinuousOn_systemDist_Icc`, `multiFreqHomotopyDbimChain`,
     `multiFreqHomotopyDbimFinalRefine`.
   - `exists_compact_multiFreq_path_dbim_tube`: via Heine–Borel compactness and Heine–Cantor
     uniform continuity on `[0, 1]`, constructs uniform `(κ_path, r_path)`, explicit stage count
     `M ≥ 1`, and a noise-independent selector `K_sel : ℝ → E → (F →L[𝕜] E)` certifying
     `IsUniformDbimTubePoint (S_path t) κ_path r_path η_bg (K_sel t η_bg)` across the ENTIRE
     frequency–contrast tube!
   - `multiFreqHomotopyDbimChain_noisy_zero_accumulation`: with `m_stage ≥ 2`, maintains the tube
     invariant `‖η_j - γ(t_j)‖ ≤ r_path / 2` and non-resonance `IsUnit (1 - (S_path t_j).G η_j)`
     across ALL `0 ≤ j ≤ M` and locks onto `γ(t_M)` at **`≤ 10 * κ_path * δ`** — **ZERO error
     accumulation in `M` and ZERO Born smallness bound**!
   - `multiFreqHomotopyDbimChain_clean_doubly_exponential`: with `m_stage ≥ 1` on clean data,
     tracks all `M` frequency stages and converges doubly-exponentially `O((1/2)^{2^m - 1})`!
3. **Literal 3D Outgoing Helmholtz Frequency-Swept Continuation, Automatic Low-Frequency Born-Ball
   Entry & Constructive Arbitrary-`B` Witness (`Section 3`):**
   - Explicit local Lipschitz continuity of `helmholtzGreen3D`, `helmholtzVolumeBilin`,
     `incidentPlaneWave`, `helmholtzMaskedMeasBilin`, and `multiAngleHelmholtz3DSystem` in
     wavenumber/frequency scale `ω` (`continuousOnSystem_multiAngleHelmholtz3D_freqScale`).
   - `exists_lowFreq_bornBall_entry_helmholtz3D`: for EVERY arbitrarily strong 3D contrast `η_*`
     (`‖η_*‖` unrestricted!), constructs an explicit low frequency `ω_0 > 0` where
     `‖(S_H ω_0).G‖ * ‖η_*‖ < 1 / 2` AND the 1-step closed-form linear Papoulis–Gerchberg Born
     formula `K_multi ϕ_0` (ZERO prior guess!) lands inside any prescribed tube radius `r_target`!
   - `helmholtz3D_vacuum_to_highFreq_beyondBorn_continuation`: on literal 3D outgoing Helmholtz,
     certifies `Helmholtz3DBeyondBornPhysicalWavefieldCert` (whole-space distributional PDE +
     classical exterior PDE + `O(r⁻²)` far-field + Sommerfeld radiation) at EVERY frequency
     `ω ∈ [0, 1]`, enters the continuation tube automatically at low frequency via `K_multi ϕ_0`,
     and marches to high frequency `ω = 1` cleanly (doubly-exponentially) and noisily (zero error
     accumulation)!
   - `freqScaledScalarSystem` & `exists_multiFreq_bornToBeyondBorn_witness_gt`: for EVERY `B > 0`,
     fixes a SINGLE strong contrast `η_* = B + 1` starting strictly inside Born's ball at `ω = 0`
     (`‖G(0)‖ * ‖η_*‖ = 0 < 1`) and marching frequency `ω : 0 → 1` straight past the Born wall to
     `B < ‖G(1)‖ * ‖η_*‖` with zero error accumulation!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND

open Filter Topology Metric Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND

/-!
## Section 1: Joint `(S, η)` Banach Resolvent Stability & Distorted-Born Tube Transfer
-/

section JointSystemPerturbation

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Operator-norm distance between two Banach-space `LippmannSchwingerSystem` models
`(G, M, u₀)`. -/
def systemDist (S₁ S₂ : LippmannSchwingerSystem 𝕜 E U F) : ℝ :=
  max (max ‖S₁.G - S₂.G‖ ‖S₁.M - S₂.M‖) ‖S₁.u₀ - S₂.u₀‖

theorem systemDist_nonneg (S₁ S₂ : LippmannSchwingerSystem 𝕜 E U F) :
    0 ≤ systemDist S₁ S₂ :=
  le_trans (norm_nonneg _) (le_max_right _ _)

@[simp] theorem systemDist_self (S : LippmannSchwingerSystem 𝕜 E U F) :
    systemDist S S = 0 := by
  simp [systemDist, ContinuousLinearMap.opNorm_zero]

theorem systemDist_symm (S₁ S₂ : LippmannSchwingerSystem 𝕜 E U F) :
    systemDist S₁ S₂ = systemDist S₂ S₁ := by
  unfold systemDist
  rw [norm_sub_rev S₁.G S₂.G, norm_sub_rev S₁.M S₂.M, norm_sub_rev S₁.u₀ S₂.u₀]

theorem norm_G_sub_le_systemDist (S₁ S₂ : LippmannSchwingerSystem 𝕜 E U F) :
    ‖S₁.G - S₂.G‖ ≤ systemDist S₁ S₂ :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem norm_M_sub_le_systemDist (S₁ S₂ : LippmannSchwingerSystem 𝕜 E U F) :
    ‖S₁.M - S₂.M‖ ≤ systemDist S₁ S₂ :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem norm_u0_sub_le_systemDist (S₁ S₂ : LippmannSchwingerSystem 𝕜 E U F) :
    ‖S₁.u₀ - S₂.u₀‖ ≤ systemDist S₁ S₂ :=
  le_max_right _ _

theorem systemDist_le_iff {S₁ S₂ : LippmannSchwingerSystem 𝕜 E U F} {ρ : ℝ} :
    systemDist S₁ S₂ ≤ ρ ↔
      ‖S₁.G - S₂.G‖ ≤ ρ ∧ ‖S₁.M - S₂.M‖ ≤ ρ ∧ ‖S₁.u₀ - S₂.u₀‖ ≤ ρ := by
  unfold systemDist
  simp [max_le_iff, and_assoc]

theorem systemDist_triangle (S₁ S₂ S₃ : LippmannSchwingerSystem 𝕜 E U F) :
    systemDist S₁ S₃ ≤ systemDist S₁ S₂ + systemDist S₂ S₃ := by
  rw [systemDist_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact (norm_sub_le_norm_sub_add_norm_sub S₁.G S₂.G S₃.G).trans
      (add_le_add (norm_G_sub_le_systemDist S₁ S₂) (norm_G_sub_le_systemDist S₂ S₃))
  · exact (norm_sub_le_norm_sub_add_norm_sub S₁.M S₂.M S₃.M).trans
      (add_le_add (norm_M_sub_le_systemDist S₁ S₂) (norm_M_sub_le_systemDist S₂ S₃))
  · exact (norm_sub_le_norm_sub_add_norm_sub S₁.u₀ S₂.u₀ S₃.u₀).trans
      (add_le_add (norm_u0_sub_le_systemDist S₁ S₂) (norm_u0_sub_le_systemDist S₂ S₃))

/-- Banach Neumann invertibility: `‖A‖ < 1 → IsUnit (1 - A)` on `W →L[𝕜] W`. -/
theorem isUnit_one_sub_of_norm_lt_one {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [CompleteSpace W] {A : W →L[𝕜] W} (hA : ‖A‖ < 1) :
    IsUnit ((1 : W →L[𝕜] W) - A) :=
  (Units.oneSub A hA).isUnit

/-- Explicit Neumann operator-norm bound: `‖A‖ < 1 → ‖Ring.inverse (1 - A)‖ ≤ (1 - ‖A‖)⁻¹`. -/
theorem norm_inverse_one_sub_le {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [CompleteSpace W] {A : W →L[𝕜] W} (hA : ‖A‖ < 1) :
    ‖Ring.inverse ((1 : W →L[𝕜] W) - A)‖ ≤ (1 - ‖A‖)⁻¹ := by
  have hpow : ∀ n : ℕ, ‖A ^ n‖ ≤ ‖A‖ ^ n := fun n => by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have hgeom : Summable (fun n : ℕ => ‖A‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg _) hA
  have hnorm_sum : Summable (fun n : ℕ => ‖A ^ n‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hpow
  have htsum : Ring.inverse ((1 : W →L[𝕜] W) - A) = ∑' n : ℕ, A ^ n := by
    rw [NormedRing.inverse_one_sub A hA]; rfl
  rw [htsum]
  calc ‖∑' n : ℕ, A ^ n‖
      ≤ ∑' n : ℕ, ‖A ^ n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖A‖ ^ n := hnorm_sum.tsum_le_tsum hpow hgeom
    _ = (1 - ‖A‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg _) hA

/-- Perturbed Banach left inverse `K_pert := (1 + K ∘ (D - D₀))⁻¹ ∘ K` of a perturbed linear map
`D` near a left-invertible reference operator `D₀` (`K ∘ D₀ = id`). -/
def clmLeftInvPerturb (K : F →L[𝕜] E) (D₀ D : E →L[𝕜] F) : F →L[𝕜] E :=
  (Ring.inverse ((1 : E →L[𝕜] E) + K.comp (D - D₀))).comp K

theorem clmLeftInvPerturb_apply [CompleteSpace E] (K : F →L[𝕜] E) (D₀ D : E →L[𝕜] F)
    (hleft : ∀ x : E, K (D₀ x) = x) (hpert : ‖K‖ * ‖D - D₀‖ < 1) (x : E) :
    clmLeftInvPerturb K D₀ D (D x) = x := by
  set A : E →L[𝕜] E := -(K.comp (D - D₀))
  have hA_le : ‖A‖ ≤ ‖K‖ * ‖D - D₀‖ := by
    have hneg : ‖A‖ = ‖K.comp (D - D₀)‖ := norm_neg _
    rw [hneg]
    exact ContinuousLinearMap.opNorm_comp_le K (D - D₀)
  have hA_lt1 : ‖A‖ < 1 := hA_le.trans_lt hpert
  have h1mA : (1 : E →L[𝕜] E) - A = 1 + K.comp (D - D₀) := by dsimp only [A]; abel
  have hunit : IsUnit ((1 : E →L[𝕜] E) + K.comp (D - D₀)) := by
    rw [← h1mA]
    exact isUnit_one_sub_of_norm_lt_one hA_lt1
  have h1p_eq : (1 : E →L[𝕜] E) + K.comp (D - D₀) = K.comp D := by
    ext y
    change y + K ((D - D₀) y) = K (D y)
    rw [sub_apply, map_sub, hleft y]
    abel
  have hcomp : (clmLeftInvPerturb K D₀ D).comp D = ContinuousLinearMap.id 𝕜 E := by
    unfold clmLeftInvPerturb
    rw [ContinuousLinearMap.comp_assoc, ← h1p_eq]
    exact Ring.inverse_mul_cancel _ hunit
  exact DFunLike.congr_fun hcomp x

theorem norm_clmLeftInvPerturb_le [CompleteSpace E] (K : F →L[𝕜] E) (D₀ D : E →L[𝕜] F)
    (hpert : ‖K‖ * ‖D - D₀‖ < 1) :
    ‖clmLeftInvPerturb K D₀ D‖ ≤ ‖K‖ / (1 - ‖K‖ * ‖D - D₀‖) := by
  set A : E →L[𝕜] E := -(K.comp (D - D₀))
  have hA_le : ‖A‖ ≤ ‖K‖ * ‖D - D₀‖ := by
    have hneg : ‖A‖ = ‖K.comp (D - D₀)‖ := norm_neg _
    rw [hneg]
    exact ContinuousLinearMap.opNorm_comp_le K (D - D₀)
  have hA_lt1 : ‖A‖ < 1 := hA_le.trans_lt hpert
  have h1mA : (1 : E →L[𝕜] E) - A = 1 + K.comp (D - D₀) := by dsimp only [A]; abel
  have hR_le : ‖Ring.inverse ((1 : E →L[𝕜] E) + K.comp (D - D₀))‖ ≤
      (1 - ‖K‖ * ‖D - D₀‖)⁻¹ := by
    rw [← h1mA]
    exact (norm_inverse_one_sub_le hA_lt1).trans (inv_anti₀ (sub_pos.mpr hpert) (by linarith))
  unfold clmLeftInvPerturb
  calc ‖(Ring.inverse ((1 : E →L[𝕜] E) + K.comp (D - D₀))).comp K‖
      ≤ ‖Ring.inverse ((1 : E →L[𝕜] E) + K.comp (D - D₀))‖ * ‖K‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - ‖K‖ * ‖D - D₀‖)⁻¹ * ‖K‖ := mul_le_mul_of_nonneg_right hR_le (norm_nonneg K)
    _ = ‖K‖ / (1 - ‖K‖ * ‖D - D₀‖) := by ring

/-- Joint perturbation bound on `S.G η_bg - S_*.G η_*`. -/
theorem norm_G_apply_sub_le (S S_star : LippmannSchwingerSystem 𝕜 E U F) (η_bg η_star : E) :
    ‖S.G η_bg - S_star.G η_star‖ ≤
      systemDist S S_star * ‖η_bg‖ + ‖S_star.G‖ * ‖η_bg - η_star‖ := by
  have hsplit : S.G η_bg - S_star.G η_star =
      (S.G - S_star.G) η_bg + S_star.G (η_bg - η_star) := by
    rw [sub_apply, map_sub]; abel
  rw [hsplit]
  have h1 : ‖(S.G - S_star.G) η_bg‖ ≤ systemDist S S_star * ‖η_bg‖ :=
    ((S.G - S_star.G).le_opNorm η_bg).trans
      (mul_le_mul_of_nonneg_right (norm_G_sub_le_systemDist S S_star) (norm_nonneg η_bg))
  have h2 : ‖S_star.G (η_bg - η_star)‖ ≤ ‖S_star.G‖ * ‖η_bg - η_star‖ :=
    S_star.G.le_opNorm (η_bg - η_star)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Exact multiplicative factorization of `1 - S.G η_bg` around a non-resonant `(S_*, η_*)`. -/
theorem one_sub_G_eq_mul_of_isUnit (S S_star : LippmannSchwingerSystem 𝕜 E U F)
    {η_star : E} (hunit : IsUnit (1 - S_star.G η_star)) (η_bg : E) :
    1 - S.G η_bg =
      (1 - S_star.G η_star) * (1 - lsResolvent S_star η_star * (S.G η_bg - S_star.G η_star)) := by
  have hcancel : (1 - S_star.G η_star) * lsResolvent S_star η_star = 1 :=
    Ring.mul_inverse_cancel _ hunit
  rw [mul_sub, mul_one, ← mul_assoc, hcancel, one_mul]
  abel

/-- **Joint `(S, η)` Banach Resolvent Stability & Second Resolvent Identity:**
whenever `‖R_*‖ * ‖S.G η_bg - S_*.G η_*‖ ≤ 1 / 2` around a non-resonant `(S_*, η_*)`:
1. `(S, η_bg)` is strictly non-resonant (`IsUnit (1 - S.G η_bg)`);
2. `‖lsResolvent S η_bg‖ ≤ 2 * ‖lsResolvent S_* η_*‖`;
3. `lsResolvent S η_bg - lsResolvent S_* η_* = R * (S.G η_bg - S_*.G η_*) * R_*`;
4. `‖lsResolvent S η_bg - lsResolvent S_* η_*‖ ≤ 2 * ‖R_*‖ ^ 2 * ‖S.G η_bg - S_*.G η_*‖`! -/
theorem joint_resolvent_stability [CompleteSpace U]
    (S S_star : LippmannSchwingerSystem 𝕜 E U F) {η_star : E}
    (hunit : IsUnit (1 - S_star.G η_star)) (η_bg : E)
    (hsmall : ‖lsResolvent S_star η_star‖ * ‖S.G η_bg - S_star.G η_star‖ ≤ 1 / 2) :
    IsUnit (1 - S.G η_bg) ∧
      ‖lsResolvent S η_bg‖ ≤ 2 * ‖lsResolvent S_star η_star‖ ∧
      lsResolvent S η_bg - lsResolvent S_star η_star =
        lsResolvent S η_bg * (S.G η_bg - S_star.G η_star) * lsResolvent S_star η_star ∧
      ‖lsResolvent S η_bg - lsResolvent S_star η_star‖ ≤
        2 * ‖lsResolvent S_star η_star‖ ^ 2 * ‖S.G η_bg - S_star.G η_star‖ := by
  set R_star : U →L[𝕜] U := lsResolvent S_star η_star
  set ΔG : U →L[𝕜] U := S.G η_bg - S_star.G η_star
  set A : U →L[𝕜] U := R_star * ΔG
  have hA_le : ‖A‖ ≤ 1 / 2 :=
    (ContinuousLinearMap.opNorm_comp_le R_star ΔG).trans hsmall
  have hA_lt1 : ‖A‖ < 1 := by linarith only [hA_le]
  have hunitA : IsUnit (1 - A) := isUnit_one_sub_of_norm_lt_one hA_lt1
  have hfac : 1 - S.G η_bg = (1 - S_star.G η_star) * (1 - A) :=
    one_sub_G_eq_mul_of_isUnit S S_star hunit η_bg
  have hunit_bg : IsUnit (1 - S.G η_bg) := by rw [hfac]; exact hunit.mul hunitA
  have hRstar_L : R_star * (1 - S_star.G η_star) = 1 := Ring.inverse_mul_cancel _ hunit
  have hRstar_R : (1 - S_star.G η_star) * R_star = 1 := Ring.mul_inverse_cancel _ hunit
  have hRbg_L : lsResolvent S η_bg * (1 - S.G η_bg) = 1 := Ring.inverse_mul_cancel _ hunit_bg
  have hRbg_R : (1 - S.G η_bg) * lsResolvent S η_bg = 1 := Ring.mul_inverse_cancel _ hunit_bg
  have hR_eq : lsResolvent S η_bg = Ring.inverse (1 - A) * R_star := by
    have hmul : (Ring.inverse (1 - A) * R_star) * (1 - S.G η_bg) = 1 := by
      rw [hfac, ← mul_assoc, mul_assoc (Ring.inverse (1 - A)) R_star (1 - S_star.G η_star),
        hRstar_L, mul_one, Ring.inverse_mul_cancel _ hunitA]
    have hinv_eq : Ring.inverse (1 - A) * R_star = lsResolvent S η_bg := by
      calc Ring.inverse (1 - A) * R_star
          = (Ring.inverse (1 - A) * R_star) * ((1 - S.G η_bg) * lsResolvent S η_bg) := by
            rw [hRbg_R, mul_one]
        _ = ((Ring.inverse (1 - A) * R_star) * (1 - S.G η_bg)) * lsResolvent S η_bg := by
            simp only [mul_assoc]
        _ = lsResolvent S η_bg := by rw [hmul, one_mul]
    exact hinv_eq.symm
  have hR_norm : ‖lsResolvent S η_bg‖ ≤ 2 * ‖R_star‖ := by
    rw [hR_eq]
    have hinvA : ‖Ring.inverse (1 - A)‖ ≤ 2 := by
      have h1 := norm_inverse_one_sub_le hA_lt1
      have h12 : (1 / 2 : ℝ) ≤ 1 - ‖A‖ := by linarith only [hA_le]
      have h2 : (1 - ‖A‖)⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith only [h12])]; linarith only [h12]
      exact h1.trans h2
    calc ‖Ring.inverse (1 - A) * R_star‖
        ≤ ‖Ring.inverse (1 - A)‖ * ‖R_star‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * ‖R_star‖ := mul_le_mul_of_nonneg_right hinvA (norm_nonneg R_star)
  have h2nd : lsResolvent S η_bg - R_star = lsResolvent S η_bg * ΔG * R_star := by
    have hdiff : (1 - S_star.G η_star) - (1 - S.G η_bg) = ΔG := by dsimp only [ΔG]; abel
    calc lsResolvent S η_bg - R_star
        = lsResolvent S η_bg * ((1 - S_star.G η_star) * R_star) -
            (lsResolvent S η_bg * (1 - S.G η_bg)) * R_star := by
          rw [hRstar_R, mul_one, hRbg_L, one_mul]
      _ = lsResolvent S η_bg * ((1 - S_star.G η_star) - (1 - S.G η_bg)) * R_star := by
          noncomm_ring
      _ = lsResolvent S η_bg * ΔG * R_star := by rw [hdiff]
  have h2nd_norm : ‖lsResolvent S η_bg - R_star‖ ≤ 2 * ‖R_star‖ ^ 2 * ‖ΔG‖ := by
    rw [h2nd]
    calc ‖lsResolvent S η_bg * ΔG * R_star‖
        ≤ ‖lsResolvent S η_bg * ΔG‖ * ‖R_star‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖lsResolvent S η_bg‖ * ‖ΔG‖) * ‖R_star‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (2 * ‖R_star‖ * ‖ΔG‖) * ‖R_star‖ := by gcongr
      _ = 2 * ‖R_star‖ ^ 2 * ‖ΔG‖ := by ring
  exact ⟨hunit_bg, hR_norm, h2nd, h2nd_norm⟩

/-- Explicit joint perturbation bound on `resolventTotalField S η_bg - resolventTotalField S_* η_*`.
-/
theorem norm_resolventTotalField_sub_le [CompleteSpace U]
    (S S_star : LippmannSchwingerSystem 𝕜 E U F) {η_star : E}
    (hunit : IsUnit (1 - S_star.G η_star)) (η_bg : E)
    (hsmall : ‖lsResolvent S_star η_star‖ * ‖S.G η_bg - S_star.G η_star‖ ≤ 1 / 2) :
    ‖resolventTotalField S η_bg - resolventTotalField S_star η_star‖ ≤
      2 * ‖lsResolvent S_star η_star‖ * systemDist S S_star +
        2 * ‖lsResolvent S_star η_star‖ ^ 2 * ‖S.G η_bg - S_star.G η_star‖ * ‖S_star.u₀‖ := by
  obtain ⟨_, hR_norm, _, hR_diff⟩ := joint_resolvent_stability S S_star hunit η_bg hsmall
  have hsplit : resolventTotalField S η_bg - resolventTotalField S_star η_star =
      lsResolvent S η_bg (S.u₀ - S_star.u₀) +
        (lsResolvent S η_bg - lsResolvent S_star η_star) S_star.u₀ := by
    unfold resolventTotalField
    rw [map_sub, sub_apply]
    abel
  rw [hsplit]
  have h1 : ‖lsResolvent S η_bg (S.u₀ - S_star.u₀)‖ ≤
      2 * ‖lsResolvent S_star η_star‖ * systemDist S S_star :=
    ((lsResolvent S η_bg).le_opNorm _).trans
      (mul_le_mul hR_norm (norm_u0_sub_le_systemDist S S_star) (norm_nonneg _) (by positivity))
  have h2 : ‖(lsResolvent S η_bg - lsResolvent S_star η_star) S_star.u₀‖ ≤
      2 * ‖lsResolvent S_star η_star‖ ^ 2 * ‖S.G η_bg - S_star.G η_star‖ * ‖S_star.u₀‖ :=
    ((lsResolvent S η_bg - lsResolvent S_star η_star).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hR_diff (norm_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Explicit joint perturbation bound on `distortedBornDeriv S η_bg - distortedBornDeriv S_* η_*`.
-/
theorem norm_distortedBornDeriv_sub_le
    (S S_star : LippmannSchwingerSystem 𝕜 E U F) (η_bg η_star : E) :
    let R := lsResolvent S η_bg
    let R_star := lsResolvent S_star η_star
    let u := resolventTotalField S η_bg
    let u_star := resolventTotalField S_star η_star
    ‖distortedBornDeriv S η_bg - distortedBornDeriv S_star η_star‖ ≤
      ‖S.M - S_star.M‖ * ‖u‖ + ‖S_star.M‖ * ‖u - u_star‖ +
        ‖S.M - S_star.M‖ * ‖η_bg‖ * ‖R‖ * ‖S.G‖ * ‖u‖ +
        ‖S_star.M‖ * ‖η_bg - η_star‖ * ‖R‖ * ‖S.G‖ * ‖u‖ +
        ‖S_star.M‖ * ‖η_star‖ * ‖R - R_star‖ * ‖S.G‖ * ‖u‖ +
        ‖S_star.M‖ * ‖η_star‖ * ‖R_star‖ * ‖S.G - S_star.G‖ * ‖u‖ +
        ‖S_star.M‖ * ‖η_star‖ * ‖R_star‖ * ‖S_star.G‖ * ‖u - u_star‖ := by
  intro R R_star u u_star
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  change ‖distortedBornDeriv S η_bg h - distortedBornDeriv S_star η_star h‖ ≤ _
  simp only [distortedBornDeriv_apply]
  have h1split : S.M h u - S_star.M h u_star =
      (S.M - S_star.M) h u + S_star.M h (u - u_star) := by
    rw [sub_apply, sub_apply, map_sub]; abel
  have h2split : S.M η_bg (R (S.G h u)) - S_star.M η_star (R_star (S_star.G h u_star)) =
      (S.M - S_star.M) η_bg (R (S.G h u)) +
        S_star.M (η_bg - η_star) (R (S.G h u)) +
        S_star.M η_star ((R - R_star) (S.G h u)) +
        S_star.M η_star (R_star ((S.G - S_star.G) h u)) +
        S_star.M η_star (R_star (S_star.G h (u - u_star))) := by
    simp only [sub_apply, map_sub]
    abel
  have htot : (S.M h u + S.M η_bg (R (S.G h u))) -
        (S_star.M h u_star + S_star.M η_star (R_star (S_star.G h u_star))) =
      (S.M h u - S_star.M h u_star) +
        (S.M η_bg (R (S.G h u)) - S_star.M η_star (R_star (S_star.G h u_star))) := by abel
  rw [htot, h1split, h2split]
  have hb1 : ‖(S.M - S_star.M) h u‖ ≤ ‖S.M - S_star.M‖ * ‖u‖ * ‖h‖ := by
    have h0 := ((S.M - S_star.M) h).le_opNorm u
    have h1 := (S.M - S_star.M).le_opNorm h
    nlinarith [norm_nonneg u, norm_nonneg h]
  have hb2 : ‖S_star.M h (u - u_star)‖ ≤ ‖S_star.M‖ * ‖u - u_star‖ * ‖h‖ := by
    have h0 := (S_star.M h).le_opNorm (u - u_star)
    have h1 := S_star.M.le_opNorm h
    nlinarith [norm_nonneg (u - u_star), norm_nonneg h]
  have hRGu : ‖R (S.G h u)‖ ≤ ‖R‖ * ‖S.G‖ * ‖u‖ * ‖h‖ := by
    have h0 := R.le_opNorm (S.G h u)
    have h1 := (S.G h).le_opNorm u
    have h2 := S.G.le_opNorm h
    have h3 : ‖S.G h u‖ ≤ ‖S.G‖ * ‖h‖ * ‖u‖ :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    calc ‖R (S.G h u)‖ ≤ ‖R‖ * ‖S.G h u‖ := h0
      _ ≤ ‖R‖ * (‖S.G‖ * ‖h‖ * ‖u‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg R)
      _ = ‖R‖ * ‖S.G‖ * ‖u‖ * ‖h‖ := by ring
  have hb3 : ‖(S.M - S_star.M) η_bg (R (S.G h u))‖ ≤
      ‖S.M - S_star.M‖ * ‖η_bg‖ * ‖R‖ * ‖S.G‖ * ‖u‖ * ‖h‖ := by
    calc ‖(S.M - S_star.M) η_bg (R (S.G h u))‖
        ≤ ‖(S.M - S_star.M) η_bg‖ * ‖R (S.G h u)‖ := ((S.M - S_star.M) η_bg).le_opNorm _
      _ ≤ (‖S.M - S_star.M‖ * ‖η_bg‖) * (‖R‖ * ‖S.G‖ * ‖u‖ * ‖h‖) :=
          mul_le_mul ((S.M - S_star.M).le_opNorm η_bg) hRGu (norm_nonneg _) (by positivity)
      _ = ‖S.M - S_star.M‖ * ‖η_bg‖ * ‖R‖ * ‖S.G‖ * ‖u‖ * ‖h‖ := by ring
  have hb4 : ‖S_star.M (η_bg - η_star) (R (S.G h u))‖ ≤
      ‖S_star.M‖ * ‖η_bg - η_star‖ * ‖R‖ * ‖S.G‖ * ‖u‖ * ‖h‖ := by
    calc ‖S_star.M (η_bg - η_star) (R (S.G h u))‖
        ≤ ‖S_star.M (η_bg - η_star)‖ * ‖R (S.G h u)‖ := (S_star.M (η_bg - η_star)).le_opNorm _
      _ ≤ (‖S_star.M‖ * ‖η_bg - η_star‖) * (‖R‖ * ‖S.G‖ * ‖u‖ * ‖h‖) :=
          mul_le_mul (S_star.M.le_opNorm _) hRGu (norm_nonneg _) (by positivity)
      _ = ‖S_star.M‖ * ‖η_bg - η_star‖ * ‖R‖ * ‖S.G‖ * ‖u‖ * ‖h‖ := by ring
  have hb5 : ‖S_star.M η_star ((R - R_star) (S.G h u))‖ ≤
      ‖S_star.M‖ * ‖η_star‖ * ‖R - R_star‖ * ‖S.G‖ * ‖u‖ * ‖h‖ := by
    have hGu : ‖S.G h u‖ ≤ ‖S.G‖ * ‖h‖ * ‖u‖ :=
      ((S.G h).le_opNorm u).trans (mul_le_mul_of_nonneg_right (S.G.le_opNorm h) (norm_nonneg _))
    have hRR : ‖(R - R_star) (S.G h u)‖ ≤ ‖R - R_star‖ * (‖S.G‖ * ‖h‖ * ‖u‖) :=
      ((R - R_star).le_opNorm _).trans (mul_le_mul_of_nonneg_left hGu (norm_nonneg _))
    calc ‖S_star.M η_star ((R - R_star) (S.G h u))‖
        ≤ ‖S_star.M η_star‖ * ‖(R - R_star) (S.G h u)‖ := (S_star.M η_star).le_opNorm _
      _ ≤ (‖S_star.M‖ * ‖η_star‖) * (‖R - R_star‖ * (‖S.G‖ * ‖h‖ * ‖u‖)) :=
          mul_le_mul (S_star.M.le_opNorm η_star) hRR (norm_nonneg _) (by positivity)
      _ = ‖S_star.M‖ * ‖η_star‖ * ‖R - R_star‖ * ‖S.G‖ * ‖u‖ * ‖h‖ := by ring
  have hb6 : ‖S_star.M η_star (R_star ((S.G - S_star.G) h u))‖ ≤
      ‖S_star.M‖ * ‖η_star‖ * ‖R_star‖ * ‖S.G - S_star.G‖ * ‖u‖ * ‖h‖ := by
    have hdGu : ‖(S.G - S_star.G) h u‖ ≤ ‖S.G - S_star.G‖ * ‖h‖ * ‖u‖ :=
      (((S.G - S_star.G) h).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right ((S.G - S_star.G).le_opNorm h) (norm_nonneg _))
    have hR0 : ‖R_star ((S.G - S_star.G) h u)‖ ≤ ‖R_star‖ * (‖S.G - S_star.G‖ * ‖h‖ * ‖u‖) :=
      (R_star.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdGu (norm_nonneg _))
    calc ‖S_star.M η_star (R_star ((S.G - S_star.G) h u))‖
        ≤ ‖S_star.M η_star‖ * ‖R_star ((S.G - S_star.G) h u)‖ := (S_star.M η_star).le_opNorm _
      _ ≤ (‖S_star.M‖ * ‖η_star‖) * (‖R_star‖ * (‖S.G - S_star.G‖ * ‖h‖ * ‖u‖)) :=
          mul_le_mul (S_star.M.le_opNorm η_star) hR0 (norm_nonneg _) (by positivity)
      _ = ‖S_star.M‖ * ‖η_star‖ * ‖R_star‖ * ‖S.G - S_star.G‖ * ‖u‖ * ‖h‖ := by ring
  have hb7 : ‖S_star.M η_star (R_star (S_star.G h (u - u_star)))‖ ≤
      ‖S_star.M‖ * ‖η_star‖ * ‖R_star‖ * ‖S_star.G‖ * ‖u - u_star‖ * ‖h‖ := by
    have hGdu : ‖S_star.G h (u - u_star)‖ ≤ ‖S_star.G‖ * ‖h‖ * ‖u - u_star‖ :=
      ((S_star.G h).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (S_star.G.le_opNorm h) (norm_nonneg _))
    have hR0 : ‖R_star (S_star.G h (u - u_star))‖ ≤ ‖R_star‖ * (‖S_star.G‖ * ‖h‖ * ‖u - u_star‖) :=
      (R_star.le_opNorm _).trans (mul_le_mul_of_nonneg_left hGdu (norm_nonneg _))
    calc ‖S_star.M η_star (R_star (S_star.G h (u - u_star)))‖
        ≤ ‖S_star.M η_star‖ * ‖R_star (S_star.G h (u - u_star))‖ := (S_star.M η_star).le_opNorm _
      _ ≤ (‖S_star.M‖ * ‖η_star‖) * (‖R_star‖ * (‖S_star.G‖ * ‖h‖ * ‖u - u_star‖)) :=
          mul_le_mul (S_star.M.le_opNorm η_star) hR0 (norm_nonneg _) (by positivity)
      _ = ‖S_star.M‖ * ‖η_star‖ * ‖R_star‖ * ‖S_star.G‖ * ‖u - u_star‖ * ‖h‖ := by ring
  have htri1 := norm_add_le ((S.M - S_star.M) h u + S_star.M h (u - u_star))
    ((S.M - S_star.M) η_bg (R (S.G h u)) + S_star.M (η_bg - η_star) (R (S.G h u)) +
      S_star.M η_star ((R - R_star) (S.G h u)) +
      S_star.M η_star (R_star ((S.G - S_star.G) h u)) +
      S_star.M η_star (R_star (S_star.G h (u - u_star))))
  have htriA := norm_add_le ((S.M - S_star.M) h u) (S_star.M h (u - u_star))
  have htriB1 := norm_add_le
    ((S.M - S_star.M) η_bg (R (S.G h u)) + S_star.M (η_bg - η_star) (R (S.G h u)) +
      S_star.M η_star ((R - R_star) (S.G h u)) +
      S_star.M η_star (R_star ((S.G - S_star.G) h u)))
    (S_star.M η_star (R_star (S_star.G h (u - u_star))))
  have htriB2 := norm_add_le
    ((S.M - S_star.M) η_bg (R (S.G h u)) + S_star.M (η_bg - η_star) (R (S.G h u)) +
      S_star.M η_star ((R - R_star) (S.G h u)))
    (S_star.M η_star (R_star ((S.G - S_star.G) h u)))
  have htriB3 := norm_add_le
    ((S.M - S_star.M) η_bg (R (S.G h u)) + S_star.M (η_bg - η_star) (R (S.G h u)))
    (S_star.M η_star ((R - R_star) (S.G h u)))
  have htriB4 := norm_add_le
    ((S.M - S_star.M) η_bg (R (S.G h u))) (S_star.M (η_bg - η_star) (R (S.G h u)))
  linarith only [htri1, htriA, htriB1, htriB2, htriB3, htriB4, hb1, hb2, hb3, hb4, hb5, hb6, hb7]

/-- **JOINT `(S, η)` BEYOND-BORN DBIM TUBE PERTURBATION TRANSFER THEOREM:**
around ANY non-resonant left-invertible pair `(S_*, η_*)` (`IsUnit (1 - S_*.G η_*)`,
`K_* ∘ distortedBornDeriv S_* η_* = id`, `‖K_*‖ ≤ κ_*`), constructs explicit joint radii
`ρ_S > 0`, `r_t > 0`, `R_t > 0` (`4 * r_t ≤ R_t`) such that for EVERY nearby scattering system `S`
(`systemDist S S_* ≤ ρ_S`) AND EVERY nearby background `η_bg` (`‖η_bg - η_*‖ ≤ r_t`), the perturbed
left inverse
`K_bg := clmLeftInvPerturb K_* (distortedBornDeriv S_* η_*) (distortedBornDeriv S η_bg)`
certifies:
1. Non-resonance `IsUnit (1 - S.G η_bg)`, exact left invertibility `K_bg ∘ DΦ_S(η_bg) = id`, and
   `‖K_bg‖ ≤ 2 * κ_*`;
2. Clean doubly-exponential DBIM convergence `≤ ‖η_target - η_bg‖ * (1 / 2)^{2^n - 1}` for every
   `‖η_target - η_bg‖ ≤ R_t / 2`;
3. Noisy optimal linear DBIM convergence `≤ (1 / 2)^n * ‖η_target - η_bg‖ + 8 * κ_* * δ` for every
   `‖η_target - η_bg‖ ≤ R_t / 2`! -/
theorem exists_joint_beyondBorn_dbim_tube_transfer [CompleteSpace E] [CompleteSpace U]
    (S_star : LippmannSchwingerSystem 𝕜 E U F) (η_star : E)
    (hunit : IsUnit (1 - S_star.G η_star))
    (K_star : F →L[𝕜] E) (hleft : ∀ x : E, K_star (distortedBornDeriv S_star η_star x) = x)
    {κ_star : ℝ} (hK_le : ‖K_star‖ ≤ κ_star) :
    ∃ (ρ_S r_t R_t : ℝ), 0 < ρ_S ∧ 0 < r_t ∧ 0 < R_t ∧ 4 * r_t ≤ R_t ∧
      ∀ (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E),
        systemDist S S_star ≤ ρ_S → ‖η_bg - η_star‖ ≤ r_t →
        let K_bg := clmLeftInvPerturb K_star
          (distortedBornDeriv S_star η_star) (distortedBornDeriv S η_bg)
        IsUnit (1 - S.G η_bg) ∧
          (∀ x : E, K_bg (distortedBornDeriv S η_bg x) = x) ∧
          ‖K_bg‖ ≤ 2 * κ_star ∧
          (∀ η : E, ‖η - η_bg‖ ≤ R_t → IsUnit (1 - S.G η)) ∧
          (∀ η_target : E, ‖η_target - η_bg‖ ≤ R_t / 2 →
            (∀ n : ℕ,
              ‖dbimIter S η_bg K_bg (resolventForwardMap S η_target) η_bg n - η_target‖ ≤
                ‖η_target - η_bg‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
            Tendsto (dbimIter S η_bg K_bg (resolventForwardMap S η_target) η_bg)
              atTop (𝓝 η_target)) ∧
          (∀ (η_target : E) (ϕ_δ : F) (δ : ℝ),
            ‖η_target - η_bg‖ ≤ R_t / 2 → 0 ≤ δ → 8 * κ_star * δ ≤ R_t / 2 →
            ‖ϕ_δ - resolventForwardMap S η_target‖ ≤ δ →
            ∀ n : ℕ, ‖dbimIter S η_bg K_bg ϕ_δ η_bg n - η_target‖ ≤
              (1 / 2 : ℝ) ^ n * ‖η_target - η_bg‖ + 8 * κ_star * δ) := by
  have hκ_nn : 0 ≤ κ_star := (norm_nonneg K_star).trans hK_le
  set R0 : ℝ := ‖lsResolvent S_star η_star‖
  set G0 : ℝ := ‖S_star.G‖
  set M0 : ℝ := ‖S_star.M‖
  set U0 : ℝ := ‖S_star.u₀‖
  set E0 : ℝ := ‖η_star‖
  set G_bnd : ℝ := 2 * R0 * (G0 + 1)
  set U_bnd : ℝ := 2 * R0 * (U0 + 1)
  set M_bnd : ℝ := (M0 + 1) + (M0 + 1) * (E0 + 1) * G_bnd
  have hG_nn : 0 ≤ G_bnd := by dsimp only [G_bnd, R0, G0]; positivity
  have hU_nn : 0 ≤ U_bnd := by dsimp only [U_bnd, R0, U0]; positivity
  have hM_nn : 0 ≤ M_bnd := by dsimp only [M_bnd, M0, E0]; positivity
  set R_t : ℝ := explicitUniformGalerkinRadius (2 * κ_star) M_bnd G_bnd U_bnd
  have hRt_pos : 0 < R_t :=
    explicitUniformGalerkinRadius_pos (by linarith only [hκ_nn]) hM_nn hG_nn hU_nn
  set C_g : ℝ := (E0 + 1) + G0
  set C_u : ℝ := 2 * R0 + 2 * R0 ^ 2 * C_g * U0
  set C_D : ℝ := U_bnd + M0 * C_u + (E0 + 1) * G_bnd * U_bnd + M0 * G_bnd * U_bnd +
    M0 * E0 * (2 * R0 ^ 2 * C_g) * (G0 + 1) * U_bnd +
    M0 * E0 * R0 * U_bnd + M0 * E0 * R0 * G0 * C_u
  have hCg_nn : 0 ≤ C_g := by dsimp only [C_g, E0, G0]; positivity
  have hCu_nn : 0 ≤ C_u := by dsimp only [C_u, R0, U0]; positivity
  have hCD_nn : 0 ≤ C_D := by dsimp only [C_D, M0, E0, R0, G0]; positivity
  set ρ_0 : ℝ := min (min 1 (R_t / 4))
    (min ((2 * (R0 * C_g + 1))⁻¹) ((2 * (κ_star * C_D + 1))⁻¹))
  have hρ0_pos : 0 < ρ_0 := by
    dsimp only [ρ_0]
    refine lt_min (lt_min zero_lt_one (by linarith only [hRt_pos])) (lt_min ?_ ?_)
    · exact inv_pos.mpr (by positivity)
    · exact inv_pos.mpr (by positivity)
  have hρ0_le1 : ρ_0 ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ0_leQ : ρ_0 ≤ R_t / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ0_leR : ρ_0 ≤ (2 * (R0 * C_g + 1))⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ0_leK : ρ_0 ≤ (2 * (κ_star * C_D + 1))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ_0, ρ_0, R_t, hρ0_pos, hρ0_pos, hRt_pos, by linarith only [hρ0_leQ],
    fun S η_bg hS hbg => ?_⟩
  have hR0_nn : 0 ≤ R0 := norm_nonneg (lsResolvent S_star η_star)
  have hG0_nn : 0 ≤ G0 := norm_nonneg S_star.G
  have hM0_nn : 0 ≤ M0 := norm_nonneg S_star.M
  have hU0_nn : 0 ≤ U0 := norm_nonneg S_star.u₀
  have hE0_nn : 0 ≤ E0 := norm_nonneg η_star
  have hηbg_le : ‖η_bg‖ ≤ E0 + 1 := by
    have h1 : ‖η_bg‖ ≤ ‖η_star‖ + ‖η_bg - η_star‖ := by
      have heq : η_bg = η_star + (η_bg - η_star) := by abel
      conv_lhs => rw [heq]
      exact norm_add_le η_star (η_bg - η_star)
    linarith only [h1, hbg, hρ0_le1]
  have hSG_le : ‖S.G‖ ≤ G0 + 1 := by
    have h1 : ‖S.G‖ ≤ ‖S_star.G‖ + ‖S.G - S_star.G‖ := by
      have heq : S.G = S_star.G + (S.G - S_star.G) := by abel
      conv_lhs => rw [heq]
      exact norm_add_le S_star.G (S.G - S_star.G)
    have h2 : ‖S.G - S_star.G‖ ≤ ρ_0 := (norm_G_sub_le_systemDist S S_star).trans hS
    linarith only [h1, h2, hρ0_le1]
  have hSM_le : ‖S.M‖ ≤ M0 + 1 := by
    have h1 : ‖S.M‖ ≤ ‖S_star.M‖ + ‖S.M - S_star.M‖ := by
      have heq : S.M = S_star.M + (S.M - S_star.M) := by abel
      conv_lhs => rw [heq]
      exact norm_add_le S_star.M (S.M - S_star.M)
    have h2 : ‖S.M - S_star.M‖ ≤ ρ_0 := (norm_M_sub_le_systemDist S S_star).trans hS
    linarith only [h1, h2, hρ0_le1]
  have hSu0_le : ‖S.u₀‖ ≤ U0 + 1 := by
    have h1 : ‖S.u₀‖ ≤ ‖S_star.u₀‖ + ‖S.u₀ - S_star.u₀‖ := by
      have heq : S.u₀ = S_star.u₀ + (S.u₀ - S_star.u₀) := by abel
      conv_lhs => rw [heq]
      exact norm_add_le S_star.u₀ (S.u₀ - S_star.u₀)
    have h2 : ‖S.u₀ - S_star.u₀‖ ≤ ρ_0 := (norm_u0_sub_le_systemDist S S_star).trans hS
    linarith only [h1, h2, hρ0_le1]
  have hΔG_le : ‖S.G η_bg - S_star.G η_star‖ ≤ C_g * ρ_0 := by
    have h1 := norm_G_apply_sub_le S S_star η_bg η_star
    have h2 : systemDist S S_star * ‖η_bg‖ ≤ ρ_0 * (E0 + 1) :=
      mul_le_mul hS hηbg_le (norm_nonneg η_bg) hρ0_pos.le
    have h3 : ‖S_star.G‖ * ‖η_bg - η_star‖ ≤ G0 * ρ_0 :=
      mul_le_mul_of_nonneg_left hbg hG0_nn
    have heq : C_g * ρ_0 = ρ_0 * (E0 + 1) + G0 * ρ_0 := by dsimp only [C_g]; ring
    linarith only [h1, h2, h3, heq]
  have hsmall : ‖lsResolvent S_star η_star‖ * ‖S.G η_bg - S_star.G η_star‖ ≤ 1 / 2 := by
    have hden_pos : 0 < R0 * C_g + 1 := by
      have : 0 ≤ R0 * C_g := mul_nonneg hR0_nn hCg_nn
      linarith only [this]
    have hmul : R0 * C_g * ρ_0 ≤ 1 / 2 := by
      calc R0 * C_g * ρ_0
          ≤ (R0 * C_g + 1) * (2 * (R0 * C_g + 1))⁻¹ :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) hρ0_leR hρ0_pos.le hden_pos.le
        _ = 1 / 2 := by field_simp [hden_pos.ne']
    calc ‖lsResolvent S_star η_star‖ * ‖S.G η_bg - S_star.G η_star‖
        ≤ R0 * (C_g * ρ_0) := mul_le_mul_of_nonneg_left hΔG_le hR0_nn
      _ = R0 * C_g * ρ_0 := by ring
      _ ≤ 1 / 2 := hmul
  obtain ⟨hunit_bg, hRbg_norm, _, hRdiff_norm⟩ :=
    joint_resolvent_stability S S_star hunit η_bg hsmall
  have hRdiff_le : ‖lsResolvent S η_bg - lsResolvent S_star η_star‖ ≤
      2 * R0 ^ 2 * C_g * ρ_0 := by
    calc ‖lsResolvent S η_bg - lsResolvent S_star η_star‖
        ≤ 2 * R0 ^ 2 * ‖S.G η_bg - S_star.G η_star‖ := hRdiff_norm
      _ ≤ 2 * R0 ^ 2 * (C_g * ρ_0) :=
          mul_le_mul_of_nonneg_left hΔG_le (mul_nonneg zero_le_two (sq_nonneg R0))
      _ = 2 * R0 ^ 2 * C_g * ρ_0 := by ring
  have hUbg_le : ‖resolventTotalField S η_bg‖ ≤ U_bnd := by
    unfold resolventTotalField
    calc ‖lsResolvent S η_bg S.u₀‖
        ≤ ‖lsResolvent S η_bg‖ * ‖S.u₀‖ := (lsResolvent S η_bg).le_opNorm S.u₀
      _ ≤ (2 * R0) * (U0 + 1) :=
          mul_le_mul hRbg_norm hSu0_le (norm_nonneg S.u₀) (mul_nonneg zero_le_two hR0_nn)
      _ = U_bnd := by dsimp only [U_bnd]
  have hUdiff_le : ‖resolventTotalField S η_bg - resolventTotalField S_star η_star‖ ≤
      C_u * ρ_0 := by
    have h1 := norm_resolventTotalField_sub_le S S_star hunit η_bg hsmall
    have h2 : 2 * R0 * systemDist S S_star ≤ 2 * R0 * ρ_0 :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg zero_le_two hR0_nn)
    have h3 : 2 * R0 ^ 2 * ‖S.G η_bg - S_star.G η_star‖ * U0 ≤
        2 * R0 ^ 2 * (C_g * ρ_0) * U0 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΔG_le (mul_nonneg zero_le_two (sq_nonneg R0))) hU0_nn
    have heq : C_u * ρ_0 = 2 * R0 * ρ_0 + 2 * R0 ^ 2 * (C_g * ρ_0) * U0 := by
      dsimp only [C_u]; ring
    linarith only [h1, h2, h3, heq]
  have hGbg_le : ‖(distortedBornSystem S η_bg).G‖ ≤ G_bnd := by
    refine ContinuousLinearMap.opNorm_le_bound _ hG_nn fun x => ?_
    calc ‖(distortedBornSystem S η_bg).G x‖
        = ‖(lsResolvent S η_bg).comp (S.G x)‖ := rfl
      _ ≤ ‖lsResolvent S η_bg‖ * ‖S.G x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 * R0) * ((G0 + 1) * ‖x‖) :=
          mul_le_mul hRbg_norm
            ((S.G.le_opNorm x).trans (mul_le_mul_of_nonneg_right hSG_le (norm_nonneg x)))
            (norm_nonneg (S.G x)) (mul_nonneg zero_le_two hR0_nn)
      _ = G_bnd * ‖x‖ := by dsimp only [G_bnd]; ring
  have hMbg_le : ‖(distortedBornSystem S η_bg).M‖ ≤ M_bnd := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun x => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM_nn (norm_nonneg x)) fun u => ?_
    change ‖S.M x u + S.M η_bg ((distortedBornSystem S η_bg).G x u)‖ ≤ M_bnd * ‖x‖ * ‖u‖
    have h1 : ‖S.M x u‖ ≤ (M0 + 1) * ‖x‖ * ‖u‖ :=
      ((S.M x).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right
          ((S.M.le_opNorm x).trans (mul_le_mul_of_nonneg_right hSM_le (norm_nonneg x)))
          (norm_nonneg u))
    have h2 : ‖S.M η_bg ((distortedBornSystem S η_bg).G x u)‖ ≤
        (M0 + 1) * (E0 + 1) * G_bnd * ‖x‖ * ‖u‖ := by
      have ha : ‖S.M η_bg‖ ≤ (M0 + 1) * (E0 + 1) :=
        (S.M.le_opNorm η_bg).trans
          (mul_le_mul hSM_le hηbg_le (norm_nonneg η_bg) (by linarith only [hM0_nn]))
      have hb : ‖(distortedBornSystem S η_bg).G x u‖ ≤ G_bnd * ‖x‖ * ‖u‖ :=
        (((distortedBornSystem S η_bg).G x).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right
            (((distortedBornSystem S η_bg).G.le_opNorm x).trans
              (mul_le_mul_of_nonneg_right hGbg_le (norm_nonneg x))) (norm_nonneg u))
      calc ‖S.M η_bg ((distortedBornSystem S η_bg).G x u)‖
          ≤ ‖S.M η_bg‖ * ‖(distortedBornSystem S η_bg).G x u‖ := (S.M η_bg).le_opNorm _
        _ ≤ ((M0 + 1) * (E0 + 1)) * (G_bnd * ‖x‖ * ‖u‖) :=
            mul_le_mul ha hb (norm_nonneg _)
              (mul_nonneg (by linarith only [hM0_nn]) (by linarith only [hE0_nn]))
        _ = (M0 + 1) * (E0 + 1) * G_bnd * ‖x‖ * ‖u‖ := by ring
    have htri := norm_add_le (S.M x u) (S.M η_bg ((distortedBornSystem S η_bg).G x u))
    have heq : M_bnd * ‖x‖ * ‖u‖ =
        (M0 + 1) * ‖x‖ * ‖u‖ + (M0 + 1) * (E0 + 1) * G_bnd * ‖x‖ * ‖u‖ := by
      dsimp only [M_bnd]; ring
    linarith only [htri, h1, h2, heq]
  have hDdiff_le : ‖distortedBornDeriv S η_bg - distortedBornDeriv S_star η_star‖ ≤ C_D * ρ_0 := by
    have hmain := norm_distortedBornDeriv_sub_le S S_star η_bg η_star
    dsimp only at hmain
    have hMsub : ‖S.M - S_star.M‖ ≤ ρ_0 := (norm_M_sub_le_systemDist S S_star).trans hS
    have hGsub : ‖S.G - S_star.G‖ ≤ ρ_0 := (norm_G_sub_le_systemDist S S_star).trans hS
    have hR_SG : ‖lsResolvent S η_bg‖ * ‖S.G‖ ≤ G_bnd := by
      calc ‖lsResolvent S η_bg‖ * ‖S.G‖ ≤ (2 * R0) * (G0 + 1) :=
            mul_le_mul hRbg_norm hSG_le (norm_nonneg S.G) (mul_nonneg zero_le_two hR0_nn)
        _ = G_bnd := rfl
    have hR_SG_nn : 0 ≤ ‖lsResolvent S η_bg‖ * ‖S.G‖ :=
      mul_nonneg (norm_nonneg (lsResolvent S η_bg)) (norm_nonneg S.G)
    have ht1 : ‖S.M - S_star.M‖ * ‖resolventTotalField S η_bg‖ ≤ U_bnd * ρ_0 := by
      calc ‖S.M - S_star.M‖ * ‖resolventTotalField S η_bg‖
          ≤ ρ_0 * U_bnd := mul_le_mul hMsub hUbg_le (norm_nonneg _) hρ0_pos.le
        _ = U_bnd * ρ_0 := by ring
    have ht2 : M0 * ‖resolventTotalField S η_bg - resolventTotalField S_star η_star‖ ≤
        M0 * C_u * ρ_0 := by
      calc M0 * ‖resolventTotalField S η_bg - resolventTotalField S_star η_star‖
          ≤ M0 * (C_u * ρ_0) := mul_le_mul_of_nonneg_left hUdiff_le hM0_nn
        _ = M0 * C_u * ρ_0 := by ring
    have ht3 : ‖S.M - S_star.M‖ * ‖η_bg‖ * ‖lsResolvent S η_bg‖ * ‖S.G‖ *
        ‖resolventTotalField S η_bg‖ ≤ (E0 + 1) * G_bnd * U_bnd * ρ_0 := by
      have ha : ‖S.M - S_star.M‖ * ‖η_bg‖ ≤ ρ_0 * (E0 + 1) :=
        mul_le_mul hMsub hηbg_le (norm_nonneg η_bg) hρ0_pos.le
      have hab : (‖S.M - S_star.M‖ * ‖η_bg‖) * (‖lsResolvent S η_bg‖ * ‖S.G‖) ≤
          (ρ_0 * (E0 + 1)) * G_bnd :=
        mul_le_mul ha hR_SG hR_SG_nn (mul_nonneg hρ0_pos.le (by linarith only [hE0_nn]))
      have habc := mul_le_mul hab hUbg_le (norm_nonneg (resolventTotalField S η_bg))
        (mul_nonneg (mul_nonneg hρ0_pos.le (by linarith only [hE0_nn])) hG_nn)
      calc ‖S.M - S_star.M‖ * ‖η_bg‖ * ‖lsResolvent S η_bg‖ * ‖S.G‖ *
            ‖resolventTotalField S η_bg‖
          = (‖S.M - S_star.M‖ * ‖η_bg‖) * (‖lsResolvent S η_bg‖ * ‖S.G‖) *
              ‖resolventTotalField S η_bg‖ := by ring
        _ ≤ (ρ_0 * (E0 + 1)) * G_bnd * U_bnd := habc
        _ = (E0 + 1) * G_bnd * U_bnd * ρ_0 := by ring
    have ht4 : M0 * ‖η_bg - η_star‖ * ‖lsResolvent S η_bg‖ * ‖S.G‖ *
        ‖resolventTotalField S η_bg‖ ≤ M0 * G_bnd * U_bnd * ρ_0 := by
      have ha : M0 * ‖η_bg - η_star‖ ≤ M0 * ρ_0 := mul_le_mul_of_nonneg_left hbg hM0_nn
      have hab : (M0 * ‖η_bg - η_star‖) * (‖lsResolvent S η_bg‖ * ‖S.G‖) ≤
          (M0 * ρ_0) * G_bnd :=
        mul_le_mul ha hR_SG hR_SG_nn (mul_nonneg hM0_nn hρ0_pos.le)
      have habc := mul_le_mul hab hUbg_le (norm_nonneg (resolventTotalField S η_bg))
        (mul_nonneg (mul_nonneg hM0_nn hρ0_pos.le) hG_nn)
      calc M0 * ‖η_bg - η_star‖ * ‖lsResolvent S η_bg‖ * ‖S.G‖ *
            ‖resolventTotalField S η_bg‖
          = (M0 * ‖η_bg - η_star‖) * (‖lsResolvent S η_bg‖ * ‖S.G‖) *
              ‖resolventTotalField S η_bg‖ := by ring
        _ ≤ (M0 * ρ_0) * G_bnd * U_bnd := habc
        _ = M0 * G_bnd * U_bnd * ρ_0 := by ring
    have ht5 : M0 * E0 * ‖lsResolvent S η_bg - lsResolvent S_star η_star‖ * ‖S.G‖ *
        ‖resolventTotalField S η_bg‖ ≤
        M0 * E0 * (2 * R0 ^ 2 * C_g) * (G0 + 1) * U_bnd * ρ_0 := by
      have hME_nn : 0 ≤ M0 * E0 := mul_nonneg hM0_nn hE0_nn
      have h1 : M0 * E0 * ‖lsResolvent S η_bg - lsResolvent S_star η_star‖ ≤
          M0 * E0 * (2 * R0 ^ 2 * C_g * ρ_0) :=
        mul_le_mul_of_nonneg_left hRdiff_le hME_nn
      have h1_nn : 0 ≤ M0 * E0 * (2 * R0 ^ 2 * C_g * ρ_0) :=
        mul_nonneg hME_nn (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg R0)) hCg_nn)
          hρ0_pos.le)
      have h2 := mul_le_mul h1 hSG_le (norm_nonneg S.G) h1_nn
      have h3 := mul_le_mul h2 hUbg_le (norm_nonneg (resolventTotalField S η_bg))
        (mul_nonneg h1_nn (by linarith only [hG0_nn]))
      calc M0 * E0 * ‖lsResolvent S η_bg - lsResolvent S_star η_star‖ * ‖S.G‖ *
            ‖resolventTotalField S η_bg‖
          ≤ M0 * E0 * (2 * R0 ^ 2 * C_g * ρ_0) * (G0 + 1) * U_bnd := h3
        _ = M0 * E0 * (2 * R0 ^ 2 * C_g) * (G0 + 1) * U_bnd * ρ_0 := by ring
    have ht6 : M0 * E0 * R0 * ‖S.G - S_star.G‖ * ‖resolventTotalField S η_bg‖ ≤
        M0 * E0 * R0 * U_bnd * ρ_0 := by
      have hMER_nn : 0 ≤ M0 * E0 * R0 := mul_nonneg (mul_nonneg hM0_nn hE0_nn) hR0_nn
      have h1 : M0 * E0 * R0 * ‖S.G - S_star.G‖ ≤ M0 * E0 * R0 * ρ_0 :=
        mul_le_mul_of_nonneg_left hGsub hMER_nn
      have h2 := mul_le_mul h1 hUbg_le (norm_nonneg (resolventTotalField S η_bg))
        (mul_nonneg hMER_nn hρ0_pos.le)
      calc M0 * E0 * R0 * ‖S.G - S_star.G‖ * ‖resolventTotalField S η_bg‖
          ≤ M0 * E0 * R0 * ρ_0 * U_bnd := h2
        _ = M0 * E0 * R0 * U_bnd * ρ_0 := by ring
    have ht7 : M0 * E0 * R0 * G0 *
        ‖resolventTotalField S η_bg - resolventTotalField S_star η_star‖ ≤
        M0 * E0 * R0 * G0 * C_u * ρ_0 := by
      have hMERG_nn : 0 ≤ M0 * E0 * R0 * G0 :=
        mul_nonneg (mul_nonneg (mul_nonneg hM0_nn hE0_nn) hR0_nn) hG0_nn
      calc M0 * E0 * R0 * G0 *
            ‖resolventTotalField S η_bg - resolventTotalField S_star η_star‖
          ≤ M0 * E0 * R0 * G0 * (C_u * ρ_0) := mul_le_mul_of_nonneg_left hUdiff_le hMERG_nn
        _ = M0 * E0 * R0 * G0 * C_u * ρ_0 := by ring
    have heq : C_D * ρ_0 = U_bnd * ρ_0 + M0 * C_u * ρ_0 + (E0 + 1) * G_bnd * U_bnd * ρ_0 +
        M0 * G_bnd * U_bnd * ρ_0 + M0 * E0 * (2 * R0 ^ 2 * C_g) * (G0 + 1) * U_bnd * ρ_0 +
        M0 * E0 * R0 * U_bnd * ρ_0 + M0 * E0 * R0 * G0 * C_u * ρ_0 := by
      dsimp only [C_D]; ring
    linarith only [hmain, ht1, ht2, ht3, ht4, ht5, ht6, ht7, heq]
  have hpert_le : ‖K_star‖ * ‖distortedBornDeriv S η_bg - distortedBornDeriv S_star η_star‖ ≤
      1 / 2 := by
    have hκCD_nn : 0 ≤ κ_star * C_D := mul_nonneg hκ_nn hCD_nn
    have hden_pos : 0 < κ_star * C_D + 1 := by linarith only [hκCD_nn]
    calc ‖K_star‖ * ‖distortedBornDeriv S η_bg - distortedBornDeriv S_star η_star‖
        ≤ κ_star * (C_D * ρ_0) :=
          mul_le_mul hK_le hDdiff_le (norm_nonneg _) hκ_nn
      _ = (κ_star * C_D) * ρ_0 := by ring
      _ ≤ (κ_star * C_D + 1) * (2 * (κ_star * C_D + 1))⁻¹ :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) hρ0_leK hρ0_pos.le hden_pos.le
      _ = 1 / 2 := by field_simp [hden_pos.ne']
  have hpert_lt1 : ‖K_star‖ * ‖distortedBornDeriv S η_bg - distortedBornDeriv S_star η_star‖ < 1 :=
    by linarith only [hpert_le]
  let K_bg := clmLeftInvPerturb K_star
    (distortedBornDeriv S_star η_star) (distortedBornDeriv S η_bg)
  have hKbg_left : ∀ x : E, K_bg (distortedBornDeriv S η_bg x) = x := fun x =>
    clmLeftInvPerturb_apply K_star (distortedBornDeriv S_star η_star)
      (distortedBornDeriv S η_bg) hleft hpert_lt1 x
  have hKbg_norm : ‖K_bg‖ ≤ 2 * κ_star := by
    have h1 := norm_clmLeftInvPerturb_le K_star
      (distortedBornDeriv S_star η_star) (distortedBornDeriv S η_bg) hpert_lt1
    have h12 : (1 / 2 : ℝ) ≤
        1 - ‖K_star‖ * ‖distortedBornDeriv S η_bg - distortedBornDeriv S_star η_star‖ := by
      linarith only [hpert_le]
    have h2 : ‖K_star‖ /
        (1 - ‖K_star‖ * ‖distortedBornDeriv S η_bg - distortedBornDeriv S_star η_star‖) ≤
        2 * ‖K_star‖ := by
      rw [div_le_iff₀ (by linarith only [h12])]
      nlinarith only [h12, norm_nonneg K_star]
    linarith only [h1, h2, hK_le]
  obtain ⟨_, hnonres, hclean, hnoisy⟩ :=
    uniform_dbim_quadratic_and_noisy_of_norm_bounds S η_bg hunit_bg K_bg hKbg_left
      hKbg_norm hMbg_le hGbg_le hUbg_le
  refine ⟨hunit_bg, hKbg_left, hKbg_norm, hnonres, hclean, ?_⟩
  intro η_target ϕ_δ δ hη hδ hδ_bas hnoise n
  have h1 := hnoisy η_target ϕ_δ δ hη hδ (by linarith only [hδ_bas]) hnoise n
  linarith only [h1]

end JointSystemPerturbation

/-!
## Section 2: Heine–Borel Parameter-Varying Multi-Frequency Beyond-Born DBIM Continuation
-/

section MultiFrequencyContinuation

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Operator-norm continuity of a parameter-varying `LippmannSchwingerSystem` path
`t ↦ (G(t), M(t), u₀(t))` on a parameter set `s ⊆ ℝ`. -/
def ContinuousOnSystem (S_path : ℝ → LippmannSchwingerSystem 𝕜 E U F) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ s, |r - t| < δ → systemDist (S_path r) (S_path t) < ε

/-- Local `systemDist` continuity at any point `t ∈ s` of a `ContinuousOnSystem` path. -/
theorem continuousOnSystem_exists_delta {S_path : ℝ → LippmannSchwingerSystem 𝕜 E U F}
    {s : Set ℝ} (hS : ContinuousOnSystem S_path s) {t : ℝ} (ht : t ∈ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ s, |r - t| < δ → systemDist (S_path r) (S_path t) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := hS t ht ε hε
  exact ⟨δ, hδ, fun r hr hrt => (h r hr hrt).le⟩

/-- Heine–Cantor uniform continuity of `systemDist` on `[0, 1]`. -/
theorem uniformContinuousOn_systemDist_Icc {S_path : ℝ → LippmannSchwingerSystem 𝕜 E U F}
    (hS : ContinuousOnSystem S_path (Set.Icc (0 : ℝ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      |t₁ - t₂| < δ → systemDist (S_path t₁) (S_path t₂) < ε := by
  have hloc : ∀ t : Set.Icc (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
      ∀ r ∈ Set.Icc (0 : ℝ) 1, |r - t.1| < δ → systemDist (S_path r) (S_path t.1) < ε / 2 :=
    fun t => hS t.1 t.2 (ε / 2) (half_pos hε)
  choose δ_fn hδ_pos hδ_bd using hloc
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t : Set.Icc (0 : ℝ) 1, Metric.ball t.1 (δ_fn t / 2) :=
    fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (half_pos (hδ_pos ⟨s, hs⟩))⟩
  obtain ⟨s_fin, hs_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc (0 : ℝ) 1 => Metric.ball t.1 (δ_fn t / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have hs_ne : s_fin.Nonempty := by
    have hmem := hs_cov (⟨le_refl 0, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, ht, _⟩ := hmem
    exact ⟨t, ht⟩
  let δ_min : ℝ := (s_fin.image (fun t => δ_fn t / 2)).min' (hs_ne.image _)
  have hδmin_pos : 0 < δ_min := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    exact half_pos (hδ_pos t)
  refine ⟨δ_min, hδmin_pos, fun t₁ ht1 t₂ ht2 hdt => ?_⟩
  have hmem := hs_cov ht1
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨i, hi_s, hi_ball⟩ := hmem
  rw [Metric.mem_ball, Real.dist_eq] at hi_ball
  have hδ_le : δ_min ≤ δ_fn i / 2 :=
    Finset.min'_le (s_fin.image (fun t => δ_fn t / 2)) (δ_fn i / 2)
      (Finset.mem_image_of_mem _ hi_s)
  have ht1_i : |t₁ - i.1| < δ_fn i := by linarith only [hi_ball, hδ_pos i]
  have ht2_i : |t₂ - i.1| < δ_fn i := by
    have htri : |t₂ - i.1| ≤ |t₁ - t₂| + |t₁ - i.1| := by
      have heq : t₂ - i.1 = -(t₁ - t₂) + (t₁ - i.1) := by ring
      rw [heq]
      calc |-(t₁ - t₂) + (t₁ - i.1)| ≤ |-(t₁ - t₂)| + |t₁ - i.1| := abs_add_le _ _
        _ = |t₁ - t₂| + |t₁ - i.1| := by rw [abs_neg]
    linarith only [htri, hdt, hi_ball, hδ_le]
  have h1 := hδ_bd i t₁ ht1 ht1_i
  have h2 := hδ_bd i t₂ ht2 ht2_i
  rw [systemDist_symm (S_path t₂) (S_path i.1)] at h2
  exact (systemDist_triangle (S_path t₁) (S_path i.1) (S_path t₂)).trans_lt
    (by linarith only [h1, h2])

/-- **MULTI-FREQUENCY PREDICTOR–CORRECTOR DISTORTED-BORN CONTINUATION CHAIN:**
starting from `η₀`, at each frequency/parameter stage `j → j + 1`, advances to the new physical
scattering operator `S_seq (j + 1)`, re-centers around the PREVIOUS computed estimate `η_prev`,
and runs `m_stage` DBIM iterations against stage data `ϕ_seq (j + 1)`! -/
def multiFreqHomotopyDbimChain (S_seq : ℕ → LippmannSchwingerSystem 𝕜 E U F)
    (K_sel : ℕ → E → (F →L[𝕜] E)) (ϕ_seq : ℕ → F) (m_stage : ℕ) (η₀ : E) : ℕ → E
  | 0 => η₀
  | j + 1 =>
    let η_prev := multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η₀ j
    dbimIter (S_seq (j + 1)) η_prev (K_sel (j + 1) η_prev) (ϕ_seq (j + 1)) η_prev m_stage

@[simp] theorem multiFreqHomotopyDbimChain_zero (S_seq : ℕ → LippmannSchwingerSystem 𝕜 E U F)
    (K_sel : ℕ → E → (F →L[𝕜] E)) (ϕ_seq : ℕ → F) (m_stage : ℕ) (η₀ : E) :
    multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η₀ 0 = η₀ := rfl

@[simp] theorem multiFreqHomotopyDbimChain_succ (S_seq : ℕ → LippmannSchwingerSystem 𝕜 E U F)
    (K_sel : ℕ → E → (F →L[𝕜] E)) (ϕ_seq : ℕ → F) (m_stage : ℕ) (η₀ : E) (j : ℕ) :
    multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η₀ (j + 1) =
      dbimIter (S_seq (j + 1))
        (multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η₀ j)
        (K_sel (j + 1) (multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η₀ j))
        (ϕ_seq (j + 1))
        (multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η₀ j) m_stage := rfl

/-- **Final-Stage Multi-Frequency DBIM Refinement:**
takes the `(M - 1)`-th continuation iterate `η_{M-1}` and runs `m_final` DBIM iterations on the
terminal high-frequency system `S_seq M` against `ϕ_seq M`. -/
def multiFreqHomotopyDbimFinalRefine (S_seq : ℕ → LippmannSchwingerSystem 𝕜 E U F)
    (K_sel : ℕ → E → (F →L[𝕜] E)) (ϕ_seq : ℕ → F) (m_stage M m_final : ℕ) (η₀ : E) : E :=
  let η_prev := multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η₀ (M - 1)
  dbimIter (S_seq M) η_prev (K_sel M η_prev) (ϕ_seq M) η_prev m_final

/-- **HEINE–BOREL COMPACT PARAMETER-VARYING MULTI-FREQUENCY DBIM TUBE THEOREM:**
for ANY continuous scattering-system sweep `S_path : [0, 1] → LippmannSchwingerSystem` and ANY
continuous contrast path `γ : [0, 1] → E` (including fixed strong contrast `γ t = η_*`!) that is
pointwise non-resonant and distorted-Born left-invertible (`ZERO Born smallness!` and `ZERO` a
priori uniform condition bound!), constructs:
1. Uniform condition bound `κ_path > 0`, uniform tube radius `r_path > 0`, and explicit stage count
   `M ≥ 1`;
2. Uniform grid step bound `‖γ((j + 1) / M) - γ(j / M)‖ ≤ r_path / 2` for every `j < M`;
3. A noise-independent selector `K_param : ℝ → E → (F →L[𝕜] E)` certifying
   `IsUniformDbimTubePoint (S_path t) κ_path r_path η_bg (K_param t η_bg)` for EVERY `t ∈ [0, 1]`
   and EVERY `‖η_bg - γ t‖ ≤ r_path`! -/
theorem exists_compact_multiFreq_path_dbim_tube [CompleteSpace E] [CompleteSpace U]
    (S_path : ℝ → LippmannSchwingerSystem 𝕜 E U F) (γ : ℝ → E)
    (hS_cont : ContinuousOnSystem S_path (Set.Icc (0 : ℝ) 1))
    (hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hgood : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - (S_path t).G (γ t)) ∧
        ∃ K_t : F →L[𝕜] E, ∀ x : E, K_t (distortedBornDeriv (S_path t) (γ t) x) = x) :
    ∃ (κ_path r_path : ℝ) (M : ℕ) (K_param : ℝ → E → (F →L[𝕜] E)),
      0 < κ_path ∧ 0 < r_path ∧ 1 ≤ M ∧
      (∀ j : ℕ, j < M →
        ‖γ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) - γ ((j : ℝ) / (M : ℝ))‖ ≤ r_path / 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : E, ‖η_bg - γ t‖ ≤ r_path →
        IsUniformDbimTubePoint (S_path t) κ_path r_path η_bg (K_param t η_bg)) := by
  classical
  have hloc : ∀ t : Set.Icc (0 : ℝ) 1,
      ∃ (κ_t ρ_t r_t R_t δ_t : ℝ) (K_t : F →L[𝕜] E),
        0 < κ_t ∧ 0 < ρ_t ∧ 0 < r_t ∧ 0 < R_t ∧ 0 < δ_t ∧ 4 * r_t ≤ R_t ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, |s - t.1| < δ_t →
          systemDist (S_path s) (S_path t.1) ≤ ρ_t ∧ ‖γ s - γ t.1‖ ≤ r_t / 2) ∧
        (∀ (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E),
          systemDist S (S_path t.1) ≤ ρ_t → ‖η_bg - γ t.1‖ ≤ r_t →
          let K_bg := clmLeftInvPerturb K_t
            (distortedBornDeriv (S_path t.1) (γ t.1)) (distortedBornDeriv S η_bg)
          IsUnit (1 - S.G η_bg) ∧
            (∀ x : E, K_bg (distortedBornDeriv S η_bg x) = x) ∧
            ‖K_bg‖ ≤ 2 * κ_t ∧
            (∀ η_target : E, ‖η_target - η_bg‖ ≤ R_t / 2 →
              (∀ m : ℕ,
                ‖dbimIter S η_bg K_bg (resolventForwardMap S η_target) η_bg m - η_target‖ ≤
                  ‖η_target - η_bg‖ * (1 / 2 : ℝ) ^ (2 ^ m - 1)) ∧
              Tendsto (dbimIter S η_bg K_bg (resolventForwardMap S η_target) η_bg)
                atTop (𝓝 η_target)) ∧
            (∀ (η_target : E) (ϕ : F) (δ : ℝ),
              ‖η_target - η_bg‖ ≤ R_t / 2 → 0 ≤ δ → 8 * κ_t * δ ≤ R_t / 2 →
              ‖ϕ - resolventForwardMap S η_target‖ ≤ δ →
              ∀ m : ℕ, ‖dbimIter S η_bg K_bg ϕ η_bg m - η_target‖ ≤
                (1 / 2 : ℝ) ^ m * ‖η_target - η_bg‖ + 8 * κ_t * δ)) := by
    intro t
    obtain ⟨hunit_t, K_t, hleft_t⟩ := hgood t.1 t.2
    let κ_t : ℝ := ‖K_t‖ + 1
    have hκ_pos : 0 < κ_t := by dsimp only [κ_t]; positivity
    have hK_le : ‖K_t‖ ≤ κ_t := by dsimp only [κ_t]; linarith
    obtain ⟨ρ_t, r_t, R_t, hρ_pos, hr_pos, hR_pos, h4r, htr⟩ :=
      exists_joint_beyondBorn_dbim_tube_transfer (S_path t.1) (γ t.1) hunit_t K_t hleft_t hK_le
    obtain ⟨δ_S, hδS_pos, hδS⟩ := continuousOnSystem_exists_delta hS_cont t.2 hρ_pos
    obtain ⟨δ_γ, hδγ_pos, hδγ⟩ :=
      Metric.continuousWithinAt_iff.mp (hγ_cont t.1 t.2) (r_t / 2) (half_pos hr_pos)
    refine ⟨κ_t, ρ_t, r_t, R_t, min δ_S δ_γ, K_t, hκ_pos, hρ_pos, hr_pos, hR_pos,
      lt_min hδS_pos hδγ_pos, h4r, ?_, ?_⟩
    · intro s hs hst
      refine ⟨hδS s hs (hst.trans_le (min_le_left _ _)), ?_⟩
      have hdist : dist s t.1 < δ_γ := by
        rw [Real.dist_eq]; exact hst.trans_le (min_le_right _ _)
      have hres := (hδγ hs hdist).le
      rwa [dist_eq_norm] at hres
    · intro S η_bg hS hbg
      obtain ⟨hu, hl, hn, _, hc, hno⟩ := htr S η_bg hS hbg
      exact ⟨hu, hl, hn, hc, hno⟩
  choose κ_fn ρ_fn r_fn R_fn δ_fn K_fn hκ_pos _ hr_pos _ hδ_pos h4r hclose htr using hloc
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t : Set.Icc (0 : ℝ) 1, Metric.ball t.1 (δ_fn t) := fun s hs =>
    Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hδ_pos ⟨s, hs⟩)⟩
  obtain ⟨s_fin, hs_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc (0 : ℝ) 1 => Metric.ball t.1 (δ_fn t))
    (fun _ => Metric.isOpen_ball) hcov
  have hs_ne : s_fin.Nonempty := by
    have hmem := hs_cov (⟨le_refl 0, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, ht, _⟩ := hmem
    exact ⟨t, ht⟩
  let κ_path : ℝ := (s_fin.image κ_fn).max' (hs_ne.image κ_fn)
  let r_path : ℝ := (s_fin.image (fun t => r_fn t / 2)).min' (hs_ne.image _)
  have hκ_path_pos : 0 < κ_path := by
    obtain ⟨t₀, ht₀⟩ := hs_ne
    exact lt_of_lt_of_le (hκ_pos t₀)
      (Finset.le_max' (s_fin.image κ_fn) (κ_fn t₀) (Finset.mem_image_of_mem κ_fn ht₀))
  have hr_path_pos : 0 < r_path := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    exact half_pos (hr_pos t)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ_u, hδu_pos, hδu⟩ := huc (r_path / 2) (half_pos hr_path_pos)
  let M : ℕ := Nat.floor (1 / δ_u) + 1
  have hM_ge1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinvM_lt : 1 / (M : ℝ) < δ_u := by
    have hlt : 1 / δ_u < (M : ℝ) := by
      dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (1 / δ_u)
    rw [div_lt_iff₀ hM_pos]
    have h1 := (div_lt_iff₀ hδu_pos).mp hlt
    linarith only [h1]
  have hgrid : ∀ j : ℕ, j < M →
      ‖γ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) - γ ((j : ℝ) / (M : ℝ))‖ ≤ r_path / 2 := by
    intro j hj
    have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj.le
    have ht1 : ((j + 1 : ℕ) : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, (div_le_one hM_pos).mpr hj1_le⟩
    have ht0 : (j : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, (div_le_one hM_pos).mpr hj_le⟩
    have hdist : dist (((j + 1 : ℕ) : ℝ) / (M : ℝ)) ((j : ℝ) / (M : ℝ)) < δ_u := by
      rw [Real.dist_eq]
      have hsub : ((j + 1 : ℕ) : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
        push_cast; field_simp [hM_pos.ne']; ring
      rw [hsub, abs_of_pos (div_pos one_pos hM_pos)]
      exact hinvM_lt
    have hres := hδu _ ht1 _ ht0 hdist
    rw [dist_eq_norm] at hres
    exact hres.le
  have hex_tube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : E, ‖η_bg - γ t‖ ≤ r_path →
      ∃ K_bg : F →L[𝕜] E, IsUniformDbimTubePoint (S_path t) κ_path r_path η_bg K_bg := by
    intro t ht η_bg hbg
    have hmem := hs_cov ht
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨i, hi_s, hi_ball⟩ := hmem
    rw [Metric.mem_ball, Real.dist_eq] at hi_ball
    obtain ⟨hS_i, hγ_i⟩ := hclose i t ht hi_ball
    have hr_le_i : r_path ≤ r_fn i / 2 :=
      Finset.min'_le (s_fin.image (fun x => r_fn x / 2)) (r_fn i / 2)
        (Finset.mem_image_of_mem _ hi_s)
    have hκ_i_le : κ_fn i ≤ κ_path :=
      Finset.le_max' (s_fin.image κ_fn) (κ_fn i) (Finset.mem_image_of_mem κ_fn hi_s)
    have hbg_i : ‖η_bg - γ i.1‖ ≤ r_fn i := by
      have htri : ‖η_bg - γ i.1‖ ≤ ‖η_bg - γ t‖ + ‖γ t - γ i.1‖ := by
        have heq : η_bg - γ i.1 = (η_bg - γ t) + (γ t - γ i.1) := by abel
        rw [heq]; exact norm_add_le _ _
      linarith only [htri, hbg, hγ_i, hr_le_i]
    obtain ⟨hunit_bg, hleft_bg, hnorm_bg, hclean_bg, hnoisy_bg⟩ :=
      htr i (S_path t) η_bg hS_i hbg_i
    have h2r_le : 2 * r_path ≤ R_fn i / 2 := by
      have h4 := h4r i
      linarith only [hr_le_i, h4, hr_pos i]
    refine ⟨clmLeftInvPerturb (K_fn i)
      (distortedBornDeriv (S_path i.1) (γ i.1)) (distortedBornDeriv (S_path t) η_bg),
      hunit_bg, hleft_bg, by linarith only [hnorm_bg, hκ_i_le], ?_, ?_⟩
    · intro η_target htarget
      exact hclean_bg η_target (htarget.trans h2r_le)
    · intro η_target ϕ δ htarget hδ hδ_bas hnoise m
      have hδ_i : 8 * κ_fn i * δ ≤ R_fn i / 2 := by
        have h1 : 8 * κ_fn i * δ ≤ 8 * κ_path * δ :=
          mul_le_mul_of_nonneg_right (by linarith only [hκ_i_le]) hδ
        linarith only [h1, hδ_bas, h2r_le]
      have hstep := hnoisy_bg η_target ϕ δ (htarget.trans h2r_le) hδ hδ_i hnoise m
      have h2 : 8 * κ_fn i * δ ≤ 8 * κ_path * δ :=
        mul_le_mul_of_nonneg_right (by linarith only [hκ_i_le]) hδ
      linarith only [hstep, h2]
  let K_param : ℝ → E → (F →L[𝕜] E) := fun t η_bg =>
    if h : ∃ K_bg : F →L[𝕜] E, IsUniformDbimTubePoint (S_path t) κ_path r_path η_bg K_bg then
      Classical.choose h
    else
      0
  refine ⟨κ_path, r_path, M, K_param, hκ_path_pos, hr_path_pos, hM_ge1, hgrid, ?_⟩
  intro t ht η_bg hbg
  have hex := hex_tube t ht η_bg hbg
  dsimp only [K_param]
  simp only [hex, dite_true]
  exact Classical.choose_spec hex

/-- **ZERO-ERROR-ACCUMULATION NOISY MULTI-FREQUENCY CONTINUATION THEOREM:**
for ANY schedule `t_seq : ℕ → ℝ` in `[0, 1]` (`M ≥ 1`) with `‖γ(t_seq (j+1)) - γ(t_seq j)‖ ≤
r_path / 2` (in particular, ANY frequency ladder `t_seq` for fixed strong contrast `γ t = η_*`!),
ANY starting guess `η₀` with `‖η₀ - γ(t_seq 0)‖ ≤ r_path / 2`, noisy stage data
`‖ϕ_seq j - resolventForwardMap (S_path (t_seq j)) (γ (t_seq j))‖ ≤ δ` (`1 ≤ j ≤ M`) with
`8 * κ_path * δ ≤ r_path / 4`, and just **`m_stage ≥ 2` DBIM iterations per frequency stage**:
1. **Uniform Tube & Non-Resonance Invariant (`∀ j ≤ M`):**
   `‖multiFreqHomotopyDbimChain ... j - γ (t_seq j)‖ ≤ r_path / 2` AND
   `IsUnit (1 - (S_path (t_seq j)).G (η_hat j))`;
2. **ZERO ERROR ACCUMULATION at target frequency `t_seq M`:** for EVERY `m_final : ℕ`,
   `‖multiFreqHomotopyDbimFinalRefine ... - γ (t_seq M)‖ ≤ (1 / 2) ^ m_final * r_path +`
   `8 * κ_path * δ`, and for `m_final ≥ ⌈log₂(r_path / (2 * κ_path * δ))⌉` (`δ > 0`),
   **`≤ 10 * κ_path * δ` — INDEPENDENT OF `M` AND WITH ZERO BORN SMALLNESS!** -/
theorem multiFreqHomotopyDbimChain_noisy_zero_accumulation
    (S_path : ℝ → LippmannSchwingerSystem 𝕜 E U F) (γ : ℝ → E)
    {κ_path r_path δ : ℝ} {M m_stage : ℕ}
    (hκ_pos : 0 < κ_path) (hr_pos : 0 < r_path) (hM : 1 ≤ M) (hm : 2 ≤ m_stage)
    (t_seq : ℕ → ℝ) (ht_mem : ∀ j : ℕ, j ≤ M → t_seq j ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j : ℕ, j < M → ‖γ (t_seq (j + 1)) - γ (t_seq j)‖ ≤ r_path / 2)
    (K_param : ℝ → E → (F →L[𝕜] E))
    (htube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : E, ‖η_bg - γ t‖ ≤ r_path →
      IsUniformDbimTubePoint (S_path t) κ_path r_path η_bg (K_param t η_bg))
    (η₀ : E) (hη0 : ‖η₀ - γ (t_seq 0)‖ ≤ r_path / 2)
    (ϕ_seq : ℕ → F) (hδ : 0 ≤ δ) (hδ_small : 8 * κ_path * δ ≤ r_path / 4)
    (hnoise : ∀ j : ℕ, 1 ≤ j → j ≤ M →
      ‖ϕ_seq j - resolventForwardMap (S_path (t_seq j)) (γ (t_seq j))‖ ≤ δ) :
    let S_seq : ℕ → LippmannSchwingerSystem 𝕜 E U F := fun j => S_path (t_seq j)
    let K_sel : ℕ → E → (F →L[𝕜] E) := fun j => K_param (t_seq j)
    (∀ j : ℕ, j ≤ M →
      ‖multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η₀ j - γ (t_seq j)‖ ≤ r_path / 2 ∧
        IsUnit (1 - (S_seq j).G
          (multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η₀ j))) ∧
      (∀ m_final : ℕ,
        ‖multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_seq m_stage M m_final η₀ -
            γ (t_seq M)‖ ≤
          (1 / 2 : ℝ) ^ m_final * r_path + 8 * κ_path * δ) ∧
      (0 < δ → ∀ m_final : ℕ,
        Nat.ceil (Real.log (r_path / (2 * κ_path * δ)) / Real.log 2) ≤ m_final →
        ‖multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_seq m_stage M m_final η₀ -
            γ (t_seq M)‖ ≤
          10 * κ_path * δ) := by
  intro S_seq K_sel
  have hinv : ∀ j : ℕ, j ≤ M →
      ‖multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η₀ j - γ (t_seq j)‖ ≤ r_path / 2 := by
    intro j hj
    induction j with
    | zero => simpa only [multiFreqHomotopyDbimChain_zero] using hη0
    | succ j ih =>
      have hj_lt : j < M := Nat.lt_of_succ_le hj
      have hprev := ih hj_lt.le
      set η_prev := multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η₀ j
      have hdist_next : ‖η_prev - γ (t_seq (j + 1))‖ ≤ r_path := by
        have htri : ‖η_prev - γ (t_seq (j + 1))‖ ≤
            ‖η_prev - γ (t_seq j)‖ + ‖γ (t_seq (j + 1)) - γ (t_seq j)‖ := by
          have heq : η_prev - γ (t_seq (j + 1)) =
              (η_prev - γ (t_seq j)) - (γ (t_seq (j + 1)) - γ (t_seq j)) := by abel
          rw [heq]; exact norm_sub_le _ _
        linarith only [htri, hprev, hstep j hj_lt]
      have htube_next := htube (t_seq (j + 1)) (ht_mem (j + 1) hj) η_prev hdist_next
      have htarget_dist : ‖γ (t_seq (j + 1)) - η_prev‖ ≤ 2 * r_path := by
        rw [norm_sub_rev]; linarith only [hdist_next, hr_pos]
      have hstep_bd := htube_next.2.2.2.2 (γ (t_seq (j + 1))) (ϕ_seq (j + 1)) δ htarget_dist hδ
        (by linarith only [hδ_small, hr_pos]) (hnoise (j + 1) (Nat.succ_pos j) hj) m_stage
      have hhalf_m : (1 / 2 : ℝ) ^ m_stage ≤ 1 / 4 := by
        have h1 : (1 / 2 : ℝ) ^ m_stage ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        norm_num at h1 ⊢
        exact h1
      have hrev : ‖γ (t_seq (j + 1)) - η_prev‖ ≤ r_path := by
        rw [norm_sub_rev]; exact hdist_next
      have hprod : (1 / 2 : ℝ) ^ m_stage * ‖γ (t_seq (j + 1)) - η_prev‖ ≤ r_path / 4 := by
        calc (1 / 2 : ℝ) ^ m_stage * ‖γ (t_seq (j + 1)) - η_prev‖
            ≤ (1 / 4 : ℝ) * r_path := mul_le_mul hhalf_m hrev (norm_nonneg _) (by norm_num)
          _ = r_path / 4 := by ring
      rw [multiFreqHomotopyDbimChain_succ]
      linarith only [hstep_bd, hprod, hδ_small]
  have hinv_full : ∀ j : ℕ, j ≤ M →
      ‖multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η₀ j - γ (t_seq j)‖ ≤ r_path / 2 ∧
        IsUnit (1 - (S_seq j).G
          (multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η₀ j)) := fun j hj =>
    ⟨hinv j hj, (htube (t_seq j) (ht_mem j hj) _
      ((hinv j hj).trans (by linarith only [hr_pos]))).1⟩
  have hfin : ∀ m_final : ℕ,
      ‖multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_seq m_stage M m_final η₀ - γ (t_seq M)‖ ≤
        (1 / 2 : ℝ) ^ m_final * r_path + 8 * κ_path * δ := fun m_final => by
    have hM1_lt : M - 1 < M := Nat.sub_lt hM zero_lt_one
    have hM1_succ : M - 1 + 1 = M := Nat.sub_add_cancel hM
    have hprev := hinv (M - 1) hM1_lt.le
    set η_prev := multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η₀ (M - 1)
    have hstep_last : ‖γ (t_seq M) - γ (t_seq (M - 1))‖ ≤ r_path / 2 := by
      have h1 := hstep (M - 1) hM1_lt
      rwa [hM1_succ] at h1
    have hdist_last : ‖η_prev - γ (t_seq M)‖ ≤ r_path := by
      have htri : ‖η_prev - γ (t_seq M)‖ ≤
          ‖η_prev - γ (t_seq (M - 1))‖ + ‖γ (t_seq M) - γ (t_seq (M - 1))‖ := by
        have heq : η_prev - γ (t_seq M) =
            (η_prev - γ (t_seq (M - 1))) - (γ (t_seq M) - γ (t_seq (M - 1))) := by abel
        rw [heq]; exact norm_sub_le _ _
      linarith only [htri, hprev, hstep_last]
    have htube_last := htube (t_seq M) (ht_mem M (le_refl M)) η_prev hdist_last
    have hrev : ‖γ (t_seq M) - η_prev‖ ≤ r_path := by rw [norm_sub_rev]; exact hdist_last
    have hbd := htube_last.2.2.2.2 (γ (t_seq M)) (ϕ_seq M) δ
      (by linarith only [hrev, hr_pos]) hδ (by linarith only [hδ_small, hr_pos])
      (hnoise M hM (le_refl M)) m_final
    have hmul : (1 / 2 : ℝ) ^ m_final * ‖γ (t_seq M) - η_prev‖ ≤
        (1 / 2 : ℝ) ^ m_final * r_path :=
      mul_le_mul_of_nonneg_left hrev (by positivity)
    unfold multiFreqHomotopyDbimFinalRefine
    linarith only [hbd, hmul]
  refine ⟨hinv_full, hfin, ?_⟩
  intro hδ_pos m_final hm_final
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2κδ_pos : 0 < 2 * κ_path * δ := by positivity
  have hratio_pos : 0 < r_path / (2 * κ_path * δ) := div_pos hr_pos h2κδ_pos
  have hlog_le : Real.log (r_path / (2 * κ_path * δ)) / Real.log 2 ≤ (m_final : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hm_final)
  have hmul_log : Real.log (r_path / (2 * κ_path * δ)) ≤ (m_final : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp hlog_le
  have hexp_le : r_path / (2 * κ_path * δ) ≤ (2 : ℝ) ^ m_final := by
    have h1 := Real.exp_le_exp.mpr hmul_log
    rw [Real.exp_log hratio_pos, mul_comm (m_final : ℝ) (Real.log 2),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast] at h1
    exact h1
  have hterm1 : (1 / 2 : ℝ) ^ m_final * r_path ≤ 2 * κ_path * δ := by
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m_final := by positivity
    have h1 : r_path ≤ (2 : ℝ) ^ m_final * (2 * κ_path * δ) :=
      (div_le_iff₀ h2κδ_pos).mp hexp_le
    rw [one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ h2m_pos]
    linarith only [h1]
  linarith only [hfin m_final, hterm1]

/-- **DOUBLY-EXPONENTIAL CLEAN MULTI-FREQUENCY CONTINUATION THEOREM:**
on exact stage data `ϕ_seq j = resolventForwardMap (S_path (t_seq j)) (γ (t_seq j))`, just
**`m_stage ≥ 1` DBIM step per frequency stage** tracks the entire frequency–contrast path and
converges **doubly-exponentially** (`≤ r_path * (1 / 2)^{2^m - 1} → 0`) at `t_seq M`! -/
theorem multiFreqHomotopyDbimChain_clean_doubly_exponential
    (S_path : ℝ → LippmannSchwingerSystem 𝕜 E U F) (γ : ℝ → E)
    {κ_path r_path : ℝ} {M m_stage : ℕ}
    (hr_pos : 0 < r_path) (hM : 1 ≤ M) (hm : 1 ≤ m_stage)
    (t_seq : ℕ → ℝ) (ht_mem : ∀ j : ℕ, j ≤ M → t_seq j ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j : ℕ, j < M → ‖γ (t_seq (j + 1)) - γ (t_seq j)‖ ≤ r_path / 2)
    (K_param : ℝ → E → (F →L[𝕜] E))
    (htube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : E, ‖η_bg - γ t‖ ≤ r_path →
      IsUniformDbimTubePoint (S_path t) κ_path r_path η_bg (K_param t η_bg))
    (η₀ : E) (hη0 : ‖η₀ - γ (t_seq 0)‖ ≤ r_path / 2) :
    let S_seq : ℕ → LippmannSchwingerSystem 𝕜 E U F := fun j => S_path (t_seq j)
    let K_sel : ℕ → E → (F →L[𝕜] E) := fun j => K_param (t_seq j)
    let ϕ_clean : ℕ → F := fun j => resolventForwardMap (S_seq j) (γ (t_seq j))
    (∀ j : ℕ, j ≤ M →
      ‖multiFreqHomotopyDbimChain S_seq K_sel ϕ_clean m_stage η₀ j - γ (t_seq j)‖ ≤ r_path / 2 ∧
        IsUnit (1 - (S_seq j).G
          (multiFreqHomotopyDbimChain S_seq K_sel ϕ_clean m_stage η₀ j))) ∧
      (∀ m_final : ℕ,
        ‖multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_clean m_stage M m_final η₀ -
            γ (t_seq M)‖ ≤
          r_path * (1 / 2 : ℝ) ^ (2 ^ m_final - 1)) ∧
      Tendsto (fun m_final =>
        multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_clean m_stage M m_final η₀)
        atTop (𝓝 (γ (t_seq M))) := by
  intro S_seq K_sel ϕ_clean
  have hinv : ∀ j : ℕ, j ≤ M →
      ‖multiFreqHomotopyDbimChain S_seq K_sel ϕ_clean m_stage η₀ j - γ (t_seq j)‖ ≤
        r_path / 2 := by
    intro j hj
    induction j with
    | zero => simpa only [multiFreqHomotopyDbimChain_zero] using hη0
    | succ j ih =>
      have hj_lt : j < M := Nat.lt_of_succ_le hj
      have hprev := ih hj_lt.le
      set η_prev := multiFreqHomotopyDbimChain S_seq K_sel ϕ_clean m_stage η₀ j
      have hdist_next : ‖η_prev - γ (t_seq (j + 1))‖ ≤ r_path := by
        have htri : ‖η_prev - γ (t_seq (j + 1))‖ ≤
            ‖η_prev - γ (t_seq j)‖ + ‖γ (t_seq (j + 1)) - γ (t_seq j)‖ := by
          have heq : η_prev - γ (t_seq (j + 1)) =
              (η_prev - γ (t_seq j)) - (γ (t_seq (j + 1)) - γ (t_seq j)) := by abel
          rw [heq]; exact norm_sub_le _ _
        linarith only [htri, hprev, hstep j hj_lt]
      have htube_next := htube (t_seq (j + 1)) (ht_mem (j + 1) hj) η_prev hdist_next
      have hrev : ‖γ (t_seq (j + 1)) - η_prev‖ ≤ r_path := by
        rw [norm_sub_rev]; exact hdist_next
      have hstep_bd := (htube_next.2.2.2.1 (γ (t_seq (j + 1)))
        (by linarith only [hrev, hr_pos])).1 m_stage
      have hexp_ge1 : 1 ≤ 2 ^ m_stage - 1 := by
        have h2 : 2 ≤ 2 ^ m_stage := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m_stage := Nat.pow_le_pow_right (by norm_num) hm
        omega
      have hpow_le : (1 / 2 : ℝ) ^ (2 ^ m_stage - 1) ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ (2 ^ m_stage - 1)
            ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_ge1
          _ = 1 / 2 := pow_one _
      rw [multiFreqHomotopyDbimChain_succ]
      calc ‖dbimIter (S_seq (j + 1)) η_prev (K_sel (j + 1) η_prev) (ϕ_clean (j + 1))
              η_prev m_stage - γ (t_seq (j + 1))‖
          ≤ ‖γ (t_seq (j + 1)) - η_prev‖ * (1 / 2 : ℝ) ^ (2 ^ m_stage - 1) := hstep_bd
        _ ≤ r_path * (1 / 2 : ℝ) := mul_le_mul hrev hpow_le (by positivity) hr_pos.le
        _ = r_path / 2 := by ring
  have hM1_lt : M - 1 < M := Nat.sub_lt hM zero_lt_one
  have hM1_succ : M - 1 + 1 = M := Nat.sub_add_cancel hM
  have hprev_last := hinv (M - 1) hM1_lt.le
  set η_prev := multiFreqHomotopyDbimChain S_seq K_sel ϕ_clean m_stage η₀ (M - 1)
  have hstep_last : ‖γ (t_seq M) - γ (t_seq (M - 1))‖ ≤ r_path / 2 := by
    have h1 := hstep (M - 1) hM1_lt
    rwa [hM1_succ] at h1
  have hdist_last : ‖η_prev - γ (t_seq M)‖ ≤ r_path := by
    have htri : ‖η_prev - γ (t_seq M)‖ ≤
        ‖η_prev - γ (t_seq (M - 1))‖ + ‖γ (t_seq M) - γ (t_seq (M - 1))‖ := by
      have heq : η_prev - γ (t_seq M) =
          (η_prev - γ (t_seq (M - 1))) - (γ (t_seq M) - γ (t_seq (M - 1))) := by abel
      rw [heq]; exact norm_sub_le _ _
    linarith only [htri, hprev_last, hstep_last]
  have htube_last := htube (t_seq M) (ht_mem M (le_refl M)) η_prev hdist_last
  have hrev_last : ‖γ (t_seq M) - η_prev‖ ≤ r_path := by rw [norm_sub_rev]; exact hdist_last
  obtain ⟨hfin_bd, hfin_tend⟩ := htube_last.2.2.2.1 (γ (t_seq M))
    (by linarith only [hrev_last, hr_pos])
  refine ⟨fun j hj => ⟨hinv j hj, (htube (t_seq j) (ht_mem j hj) _
    ((hinv j hj).trans (by linarith only [hr_pos]))).1⟩, fun m_final => ?_, hfin_tend⟩
  exact (hfin_bd m_final).trans (mul_le_mul_of_nonneg_right hrev_last (by positivity))

end MultiFrequencyContinuation

/-!
## Section 3: Literal 3D Outgoing Helmholtz Frequency-Swept Continuation, Automatic Low-Frequency
Born-Ball Entry & Constructive Arbitrary-`B` Witness
-/

section ConcretePhysicalMultiFrequency

/-! ### 3.1 Explicit Wavenumber Lipschitz Continuity of 3D Outgoing Helmholtz Operators -/

/-- Pointwise wavenumber Lipschitz bound on the 3D outgoing Helmholtz Green's kernel:
`‖G_{k₁}(z) - G_{k₂}(z)‖ ≤ |k₁ - k₂| * ‖z‖ * ‖G_0(z)‖` for ALL `z : ℝ³`. -/
theorem norm_helmholtzGreen3D_sub_le (k₁ k₂ : ℝ) (z : R3) :
    ‖helmholtzGreen3D k₁ z - helmholtzGreen3D k₂ z‖ ≤
      |k₁ - k₂| * ‖z‖ * ‖helmholtzGreen3D 0 z‖ := by
  by_cases hz : z = 0
  · subst hz; simp [helmholtzGreen3D]
  · have hnz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have h4pi_pos : 0 < 4 * Real.pi * ‖z‖ := by positivity
    rw [norm_helmholtzGreen3D 0 z]
    unfold helmholtzGreen3D
    rw [← sub_div, norm_div]
    have harg1 : Complex.I * (k₁ : ℂ) * (‖z‖ : ℂ) = Complex.I * ((k₁ * ‖z‖ : ℝ) : ℂ) := by
      push_cast; ring
    have harg2 : Complex.I * (k₂ : ℂ) * (‖z‖ : ℂ) = Complex.I * ((k₂ * ‖z‖ : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg1, harg2]
    have hnum : ‖Complex.exp (Complex.I * ((k₁ * ‖z‖ : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((k₂ * ‖z‖ : ℝ) : ℂ))‖ ≤ |k₁ - k₂| * ‖z‖ := by
      have h1 := norm_exp_I_mul_sub_le (k₁ * ‖z‖) (k₂ * ‖z‖)
      have h2 : |k₁ * ‖z‖ - k₂ * ‖z‖| = |k₁ - k₂| * ‖z‖ := by
        rw [← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg z)]
      rwa [h2] at h1
    have hden : ‖((4 * Real.pi * ‖z‖ : ℝ) : ℂ)‖ = 4 * Real.pi * ‖z‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h4pi_pos]
    rw [hden, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr h4pi_pos.le)

/-- Explicit wavenumber local Lipschitz bound on the 3D Helmholtz volume-integral operator
`helmholtzVolumeBilin`:
`‖V_{k₁} - V_{k₂}‖ ≤ (|k₁² - k₂²| + k₂² * (2 R) * |k₁ - k₂|) * √(R / (2π))`. -/
theorem norm_helmholtzVolumeBilin_sub_le (k₁ k₂ : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    ‖helmholtzVolumeBilin k₁ hX hR hXsub - helmholtzVolumeBilin k₂ hX hR hXsub‖ ≤
      (|k₁ ^ 2 - k₂ ^ 2| + k₂ ^ 2 * (2 * R) * |k₁ - k₂|) * Real.sqrt (R / (2 * Real.pi)) := by
  set C_k : ℝ := |k₁ ^ 2 - k₂ ^ 2| + k₂ ^ 2 * (2 * R) * |k₁ - k₂|
  have hCk_nn : 0 ≤ C_k := by dsimp only [C_k]; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  change ‖helmholtzVolumeOp k₁ hX hR hXsub η u - helmholtzVolumeOp k₂ hX hR hXsub η u‖ ≤ _
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hcoe : ((helmholtzVolumeOp k₁ hX hR hXsub η u -
        helmholtzVolumeOp k₂ hX hR hXsub η u : LInfR3 X) : R3 → ℂ) =ᵐ[μX]
      fun x => helmholtzVolumeRaw k₁ η u x - helmholtzVolumeRaw k₂ η u x := by
    filter_upwards [Lp.coeFn_sub (helmholtzVolumeOp k₁ hX hR hXsub η u)
      (helmholtzVolumeOp k₂ hX hR hXsub η u),
      helmholtzVolumeOp_coeFn k₁ hX hR hXsub η u,
      helmholtzVolumeOp_coeFn k₂ hX hR hXsub η u] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hpt : ∀ x ∈ X, ‖helmholtzVolumeRaw k₁ η u x - helmholtzVolumeRaw k₂ η u x‖ ≤
      C_k * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := fun x hx => by
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hx
    unfold helmholtzVolumeRaw
    have hint1 := (integrable_helmholtzGreen_mul k₁ hR hXsub η u hx).1
    have hint2 := (integrable_helmholtzGreen_mul k₂ hR hXsub η u hx).1
    have hsplit : ((k₁ ^ 2 : ℝ) : ℂ) *
          (∫ y in X, helmholtzGreen3D k₁ (x - y) * ((η : L2R 3) y * u y)) -
        ((k₂ ^ 2 : ℝ) : ℂ) *
          (∫ y in X, helmholtzGreen3D k₂ (x - y) * ((η : L2R 3) y * u y)) =
        (((k₁ ^ 2 - k₂ ^ 2 : ℝ) : ℂ) *
          ∫ y in X, helmholtzGreen3D k₁ (x - y) * ((η : L2R 3) y * u y)) +
        ((k₂ ^ 2 : ℝ) : ℂ) *
          ∫ y in X, (helmholtzGreen3D k₁ (x - y) - helmholtzGreen3D k₂ (x - y)) *
            ((η : L2R 3) y * u y) := by
      have hsub_int : (∫ y in X, helmholtzGreen3D k₁ (x - y) * ((η : L2R 3) y * u y)) -
            (∫ y in X, helmholtzGreen3D k₂ (x - y) * ((η : L2R 3) y * u y)) =
          ∫ y in X, (helmholtzGreen3D k₁ (x - y) - helmholtzGreen3D k₂ (x - y)) *
            ((η : L2R 3) y * u y) := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun y => by ring)
      rw [← hsub_int]
      push_cast; ring
    rw [hsplit]
    have hbd1 : ‖((k₁ ^ 2 - k₂ ^ 2 : ℝ) : ℂ) *
        ∫ y in X, helmholtzGreen3D k₁ (x - y) * ((η : L2R 3) y * u y)‖ ≤
        |k₁ ^ 2 - k₂ ^ 2| * (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (integrable_helmholtzGreen_mul k₁ hR hXsub η u hx).2
        (abs_nonneg _)
    have hbd2_int : ‖∫ y in X, (helmholtzGreen3D k₁ (x - y) - helmholtzGreen3D k₂ (x - y)) *
        ((η : L2R 3) y * u y)‖ ≤
        (2 * R * |k₁ - k₂|) * (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
      have hint0 := (integrable_helmholtzGreen_mul 0 hR hXsub η u hx).1
      have hdom : Integrable (fun y : R3 =>
          (2 * R * |k₁ - k₂|) * ‖helmholtzGreen3D 0 (x - y) * ((η : L2R 3) y * u y)‖) μX :=
        hint0.norm.const_mul (2 * R * |k₁ - k₂|)
      have hdiff_int : Integrable (fun y : R3 =>
          (helmholtzGreen3D k₁ (x - y) - helmholtzGreen3D k₂ (x - y)) *
            ((η : L2R 3) y * u y)) μX := by
        have heq : (fun y : R3 =>
            (helmholtzGreen3D k₁ (x - y) - helmholtzGreen3D k₂ (x - y)) *
              ((η : L2R 3) y * u y)) =
            fun y => helmholtzGreen3D k₁ (x - y) * ((η : L2R 3) y * u y) -
              helmholtzGreen3D k₂ (x - y) * ((η : L2R 3) y * u y) := by ext y; ring
        rw [heq]; exact hint1.sub hint2
      have hae_le : (fun y : R3 =>
            ‖(helmholtzGreen3D k₁ (x - y) - helmholtzGreen3D k₂ (x - y)) *
              ((η : L2R 3) y * u y)‖) ≤ᵐ[μX]
          fun y : R3 =>
            (2 * R * |k₁ - k₂|) * ‖helmholtzGreen3D 0 (x - y) * ((η : L2R 3) y * u y)‖ := by
        filter_upwards [ae_restrict_mem hX] with y hy
        have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
        have hxy : ‖x - y‖ ≤ 2 * R := by linarith [norm_sub_le x y, hxR, hyR]
        have hker := norm_helmholtzGreen3D_sub_le k₁ k₂ (x - y)
        have hker2 : ‖helmholtzGreen3D k₁ (x - y) - helmholtzGreen3D k₂ (x - y)‖ ≤
            (2 * R * |k₁ - k₂|) * ‖helmholtzGreen3D 0 (x - y)‖ := by
          calc ‖helmholtzGreen3D k₁ (x - y) - helmholtzGreen3D k₂ (x - y)‖
              ≤ |k₁ - k₂| * ‖x - y‖ * ‖helmholtzGreen3D 0 (x - y)‖ := hker
            _ ≤ |k₁ - k₂| * (2 * R) * ‖helmholtzGreen3D 0 (x - y)‖ := by gcongr
            _ = (2 * R * |k₁ - k₂|) * ‖helmholtzGreen3D 0 (x - y)‖ := by ring
        rw [norm_mul (helmholtzGreen3D k₁ (x - y) - helmholtzGreen3D k₂ (x - y)),
          norm_mul (helmholtzGreen3D 0 (x - y)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hker2 (norm_nonneg ((η : L2R 3) y * u y))
      have h0_norm : ∫ y in X, ‖helmholtzGreen3D 0 (x - y) * ((η : L2R 3) y * u y)‖ ≤
          Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by
        -- Use Holder directly via `integral_norm_eq_lintegral_eNorm`
        have hHolder : ∫⁻ y, ‖helmholtzGreen3D 0 (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX ≤
            ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
          have hG_mble : Measurable (fun y : R3 => helmholtzGreen3D 0 (x - y)) :=
            (measurable_helmholtzGreen3D 0).comp (measurable_const.sub measurable_id)
          have hηu_mble : AEStronglyMeasurable (fun y : R3 => (η : L2R 3) y * u y) μX :=
            (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
          have hmul_eq : (fun y : R3 => ‖helmholtzGreen3D 0 (x - y) * ((η : L2R 3) y * u y)‖ₑ) =
              (fun y : R3 => ‖helmholtzGreen3D 0 (x - y)‖ₑ) *
              (fun y : R3 => ‖(η : L2R 3) y * u y‖ₑ) := by ext y; simp
          rw [hmul_eq]
          have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
            hG_mble.eNorm.aemeasurable hηu_mble.eNorm
          have hG_sq : (∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
              ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
            have hr2 : (fun y : R3 => ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ)) =
                fun y : R3 => ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℕ) := by
              ext y; exact ENNReal.rpow_two _
            rw [hr2]
            calc (∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℕ) ∂μX) ^ (1 / 2 : ℝ)
                ≤ (ENNReal.ofReal (R / (2 * Real.pi))) ^ (1 / 2 : ℝ) :=
                  ENNReal.rpow_le_rpow
                    (lintegral_eNorm_sq_helmholtzGreen3D_sub_le 0 hX hR hXsub hx) (by norm_num)
              _ = ENNReal.ofReal ((R / (2 * Real.pi)) ^ (1 / 2 : ℝ)) :=
                  ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
              _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by rw [Real.sqrt_eq_rpow]
          calc ∫⁻ y, ((fun y => ‖helmholtzGreen3D 0 (x - y)‖ₑ) *
                (fun y => ‖(η : L2R 3) y * u y‖ₑ)) y ∂μX
              ≤ (∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
                  (∫⁻ y, ‖(η : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
            _ ≤ ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) *
                  (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) :=
                mul_le_mul' hG_sq (lintegral_eNorm_sq_mul_le η u)
            _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
                rw [← ENNReal.ofReal_mul (norm_nonneg η), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
                  mul_assoc]
        calc ∫ y in X, ‖helmholtzGreen3D 0 (x - y) * ((η : L2R 3) y * u y)‖
            = (∫⁻ y, ‖helmholtzGreen3D 0 (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX).toReal :=
              integral_norm_eq_lintegral_eNorm hint0.1
          _ ≤ (ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder
          _ = Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := ENNReal.toReal_ofReal (by positivity)
      calc ‖∫ y in X, (helmholtzGreen3D k₁ (x - y) - helmholtzGreen3D k₂ (x - y)) *
              ((η : L2R 3) y * u y)‖
          ≤ ∫ y in X, ‖(helmholtzGreen3D k₁ (x - y) - helmholtzGreen3D k₂ (x - y)) *
              ((η : L2R 3) y * u y)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in X, (2 * R * |k₁ - k₂|) *
              ‖helmholtzGreen3D 0 (x - y) * ((η : L2R 3) y * u y)‖ :=
            integral_mono_ae hdiff_int.norm hdom hae_le
        _ = (2 * R * |k₁ - k₂|) *
              ∫ y in X, ‖helmholtzGreen3D 0 (x - y) * ((η : L2R 3) y * u y)‖ :=
            integral_const_mul _ _
        _ ≤ (2 * R * |k₁ - k₂|) * (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left h0_norm (by positivity)
    have hbd2 : ‖((k₂ ^ 2 : ℝ) : ℂ) *
        ∫ y in X, (helmholtzGreen3D k₁ (x - y) - helmholtzGreen3D k₂ (x - y)) *
          ((η : L2R 3) y * u y)‖ ≤
        k₂ ^ 2 * (2 * R) * |k₁ - k₂| * (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k₂)]
      calc k₂ ^ 2 * ‖∫ y in X, (helmholtzGreen3D k₁ (x - y) - helmholtzGreen3D k₂ (x - y)) *
              ((η : L2R 3) y * u y)‖
          ≤ k₂ ^ 2 * ((2 * R * |k₁ - k₂|) * (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖)) :=
            mul_le_mul_of_nonneg_left hbd2_int (sq_nonneg k₂)
        _ = k₂ ^ 2 * (2 * R) * |k₁ - k₂| * (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by ring
    calc ‖(((k₁ ^ 2 - k₂ ^ 2 : ℝ) : ℂ) *
            ∫ y in X, helmholtzGreen3D k₁ (x - y) * ((η : L2R 3) y * u y)) +
          ((k₂ ^ 2 : ℝ) : ℂ) *
            ∫ y in X, (helmholtzGreen3D k₁ (x - y) - helmholtzGreen3D k₂ (x - y)) *
              ((η : L2R 3) y * u y)‖
        ≤ |k₁ ^ 2 - k₂ ^ 2| * (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) +
            k₂ ^ 2 * (2 * R) * |k₁ - k₂| * (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) :=
          (norm_add_le _ _).trans (add_le_add hbd1 hbd2)
      _ = C_k * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by dsimp only [C_k]; ring
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  have hae : ∀ᵐ x ∂μX,
      ‖((helmholtzVolumeOp k₁ hX hR hXsub η u -
          helmholtzVolumeOp k₂ hX hR hXsub η u : LInfR3 X) : R3 → ℂ) x‖ ≤
        C_k * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by
    filter_upwards [hcoe, ae_restrict_mem hX] with x h1 hx
    rw [h1]
    exact hpt x hx
  have hle := eLpNormEssSup_le_of_ae_bound hae
  calc (eLpNormEssSup _ μX).toReal
      ≤ (ENNReal.ofReal (C_k * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = C_k * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := ENNReal.toReal_ofReal (by positivity)

/-- Pointwise wavenumber Lipschitz bound on the 3D incident plane wave on `X ⊆ closedBall 0 R`. -/
theorem norm_planeWaveFun_sub_le (k₁ k₂ : ℝ) (θ : R3) {R : ℝ} {x : R3} (hx : ‖x‖ ≤ R) :
    ‖planeWaveFun k₁ θ x - planeWaveFun k₂ θ x‖ ≤ |k₁ - k₂| * R * ‖θ‖ := by
  unfold planeWaveFun
  have harg1 : Complex.I * (k₁ : ℂ) * (⟪x, θ⟫ : ℂ) = Complex.I * ((k₁ * ⟪x, θ⟫ : ℝ) : ℂ) := by
    push_cast; ring
  have harg2 : Complex.I * (k₂ : ℂ) * (⟪x, θ⟫ : ℂ) = Complex.I * ((k₂ * ⟪x, θ⟫ : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg1, harg2]
  have h1 := norm_exp_I_mul_sub_le (k₁ * ⟪x, θ⟫) (k₂ * ⟪x, θ⟫)
  have hcs : |⟪x, θ⟫| ≤ R * ‖θ‖ :=
    (abs_real_inner_le_norm x θ).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg θ))
  calc ‖Complex.exp (Complex.I * ((k₁ * ⟪x, θ⟫ : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((k₂ * ⟪x, θ⟫ : ℝ) : ℂ))‖
      ≤ |k₁ * ⟪x, θ⟫ - k₂ * ⟪x, θ⟫| := h1
    _ = |k₁ - k₂| * |⟪x, θ⟫| := by rw [← sub_mul, abs_mul]
    _ ≤ |k₁ - k₂| * (R * ‖θ‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    _ = |k₁ - k₂| * R * ‖θ‖ := by ring

/-- Explicit wavenumber Lipschitz bound on `incidentPlaneWave` in `L^∞(X)`. -/
theorem norm_incidentPlaneWave_sub_le (k₁ k₂ : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    ‖incidentPlaneWave k₁ θ X - incidentPlaneWave k₂ θ X‖ ≤ |k₁ - k₂| * R * ‖θ‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  have hae : ∀ᵐ x ∂μX,
      ‖((incidentPlaneWave k₁ θ X - incidentPlaneWave k₂ θ X : LInfR3 X) : R3 → ℂ) x‖ ≤
        |k₁ - k₂| * R * ‖θ‖ := by
    filter_upwards [Lp.coeFn_sub (incidentPlaneWave k₁ θ X) (incidentPlaneWave k₂ θ X),
      incidentPlaneWave_coeFn k₁ θ X, incidentPlaneWave_coeFn k₂ θ X, ae_restrict_mem hX]
      with x h1 h2 h3 hx
    rw [h1, Pi.sub_apply, h2, h3]
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hx
    exact norm_planeWaveFun_sub_le k₁ k₂ θ hxR
  have hle := eLpNormEssSup_le_of_ae_bound hae
  calc (eLpNormEssSup _ μX).toReal
      ≤ (ENNReal.ofReal (|k₁ - k₂| * R * ‖θ‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = |k₁ - k₂| * R * ‖θ‖ := ENNReal.toReal_ofReal (by positivity)

/-- Explicit wavenumber Lipschitz bound on the 3D Helmholtz masked measurement operator
`helmholtzMaskedMeasBilin`. -/
theorem norm_helmholtzMaskedMeasBilin_sub_le (k₁ k₂ : ℝ) (θ : R3) {X Y : Set R3}
    (hX : MeasurableSet X) (hY : MeasurableSet Y)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    ‖helmholtzMaskedMeasBilin k₁ θ hX hY - helmholtzMaskedMeasBilin k₂ θ hX hY‖ ≤
      |k₁ - k₂| * R * ‖θ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  change ‖spectralProj Yᶜ hY.compl (scatteredSourceOp k₁ θ hX η u) -
      spectralProj Yᶜ hY.compl (scatteredSourceOp k₂ θ hX η u)‖ ≤ _
  rw [← map_sub]
  have hproj : ‖spectralProj Yᶜ hY.compl
      (scatteredSourceOp k₁ θ hX η u - scatteredSourceOp k₂ θ hX η u)‖ ≤
      ‖scatteredSourceOp k₁ θ hX η u - scatteredSourceOp k₂ θ hX η u‖ := by
    calc _ ≤ ‖spectralProj Yᶜ hY.compl‖ *
            ‖scatteredSourceOp k₁ θ hX η u - scatteredSourceOp k₂ θ hX η u‖ :=
          (spectralProj Yᶜ hY.compl).le_opNorm _
      _ ≤ 1 * ‖scatteredSourceOp k₁ θ hX η u - scatteredSourceOp k₂ θ hX η u‖ :=
          mul_le_mul_of_nonneg_right (norm_spectralProj_le_one Yᶜ hY.compl) (norm_nonneg _)
      _ = _ := one_mul _
  refine hproj.trans ?_
  set c : ℝ := |k₁ - k₂| * R * ‖θ‖
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have heLp : eLpNorm ((scatteredSourceOp k₁ θ hX η u -
        scatteredSourceOp k₂ θ hX η u : L2R 3) : R3 → ℂ) 2 volume ≤
      ENNReal.ofReal c * (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) := by
    have hdiff_ae : ((scatteredSourceOp k₁ θ hX η u -
          scatteredSourceOp k₂ θ hX η u : L2R 3) : R3 → ℂ) =ᵐ[volume]
        fun x => scatteredSourceFun k₁ θ η u x - scatteredSourceFun k₂ θ η u x := by
      filter_upwards [Lp.coeFn_sub (scatteredSourceOp k₁ θ hX η u) (scatteredSourceOp k₂ θ hX η u),
        scatteredSourceOp_coeFn k₁ θ hX η u, scatteredSourceOp_coeFn k₂ θ hX η u] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [eLpNorm_congr_ae hdiff_ae]
    have hdom_eq : (fun x : R3 =>
          scatteredSourceFun k₁ θ η u x - scatteredSourceFun k₂ θ η u x) =
        X.indicator fun x =>
          ((η : L2R 3) x * u x) * (planeWaveFun (-k₁) θ x - planeWaveFun (-k₂) θ x) := by
      ext x
      by_cases hx : x ∈ X
      · simp only [scatteredSourceFun, Set.indicator_of_mem hx]; ring
      · simp [scatteredSourceFun, Set.indicator_of_notMem hx]
    rw [hdom_eq, eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet]
    set μX : Measure R3 := (volume : Measure R3).restrict X
    have hpt_le : ∀ᵐ x ∂μX,
        ‖((η : L2R 3) x * u x) * (planeWaveFun (-k₁) θ x - planeWaveFun (-k₂) θ x)‖ ≤
          ‖((c : ℂ) * ((η : L2R 3) x * u x))‖ := by
      filter_upwards [ae_restrict_mem hX] with x hx
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hx
      have hpw := norm_planeWaveFun_sub_le (-k₁) (-k₂) θ hxR
      have habs : |-k₁ - -k₂| = |k₁ - k₂| := by
        rw [show -k₁ - -k₂ = -(k₁ - k₂) by ring, abs_neg]
      rw [habs] at hpw
      rw [norm_mul ((η : L2R 3) x * u x), norm_mul (c : ℂ), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hc_nn, mul_comm c]
      exact mul_le_mul_of_nonneg_left hpw (norm_nonneg ((η : L2R 3) x * u x))
    have hf_meas : AEStronglyMeasurable
        (fun x : R3 =>
          ((η : L2R 3) x * u x) * (planeWaveFun (-k₁) θ x - planeWaveFun (-k₂) θ x)) μX := by
      have hpw_cont : Continuous (fun x : R3 =>
          planeWaveFun (-k₁) θ x - planeWaveFun (-k₂) θ x) :=
        (continuous_planeWaveFun (-k₁) θ).sub (continuous_planeWaveFun (-k₂) θ)
      exact ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)).mul
        hpw_cont.aestronglyMeasurable
    have hmono := eLpNorm_mono_ae (p := 2) hf_meas hpt_le
    have hconst : eLpNorm (fun x : R3 => (c : ℂ) * ((η : L2R 3) x * u x)) 2 μX =
        ENNReal.ofReal c * eLpNorm (fun x : R3 => (η : L2R 3) x * u x) 2 μX := by
      have hsm : (fun x : R3 => (c : ℂ) * ((η : L2R 3) x * u x)) =
          (c : ℂ) • (fun x : R3 => (η : L2R 3) x * u x) := rfl
      rw [hsm, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hc_nn]
    have hmul_le : eLpNorm (fun x : R3 => (η : L2R 3) x * u x) 2 μX ≤
        ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖ := by
      have hmeas : AEStronglyMeasurable (fun x : R3 => (η : L2R 3) x * u x) μX :=
        (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmeas, eLpNorm'_eq_lintegral_eNorm]
      simpa using lintegral_eNorm_sq_mul_le η u
    exact hmono.trans (hconst.le.trans (mul_le_mul_of_nonneg_left hmul_le (by positivity)))
  rw [Lp.norm_def]
  have hfin : ENNReal.ofReal c * (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  calc (eLpNorm _ 2 volume).toReal
      ≤ (ENNReal.ofReal c * (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖)).toReal :=
        ENNReal.toReal_mono hfin heLp
    _ = |k₁ - k₂| * R * ‖θ‖ * ‖η‖ * ‖u‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn,
          ENNReal.toReal_ofReal (norm_nonneg η), ENNReal.toReal_ofReal (norm_nonneg u)]
        dsimp only [c]; ring

private theorem norm_clm2_sub_apply_le_mul {𝕜 E U F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (A B : E →L[𝕜] U →L[𝕜] F) (η : E) (v : U) {C_AB B_v : ℝ}
    (hAB : ‖A - B‖ ≤ C_AB) (hv : ‖v‖ ≤ B_v) :
    ‖A η v - B η v‖ ≤ C_AB * ‖η‖ * B_v := by
  have h1 : A η v - B η v = ((A - B) η) v := rfl
  rw [h1]
  calc ‖((A - B) η) v‖
      ≤ ‖(A - B) η‖ * ‖v‖ := ((A - B) η).le_opNorm v
    _ ≤ (‖A - B‖ * ‖η‖) * B_v :=
        mul_le_mul ((A - B).le_opNorm η) hv (norm_nonneg v)
          (mul_nonneg (norm_nonneg (A - B)) (norm_nonneg η))
    _ ≤ (C_AB * ‖η‖) * B_v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB (norm_nonneg η))
          ((norm_nonneg v).trans hv)

/-- Maximum Euclidean norm among a finite family of incidence direction vectors. -/
noncomputable def maxDirNorm {ι : Type*} [Fintype ι] (θ_v : ι → R3) : ℝ :=
  ((Finset.univ.sup fun j : ι => ‖θ_v j‖₊ : ℝ≥0) : ℝ)

theorem maxDirNorm_nonneg {ι : Type*} [Fintype ι] (θ_v : ι → R3) : 0 ≤ maxDirNorm θ_v :=
  NNReal.coe_nonneg _

theorem norm_le_maxDirNorm {ι : Type*} [Fintype ι] (θ_v : ι → R3) (j : ι) :
    ‖θ_v j‖ ≤ maxDirNorm θ_v :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i : ι => ‖θ_v i‖₊) (Finset.mem_univ j))

/-- Frequency-scale local Lipschitz bound on `multiAngleVolumeBilin`. -/
theorem norm_multiAngleVolumeBilin_freqScale_sub_le {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ω₁ ω₂ : ℝ) :
    ‖multiAngleVolumeBilin (fun j => ω₁ * k_v j) hX hR hXsub -
        multiAngleVolumeBilin (fun j => ω₂ * k_v j) hX hR hXsub‖ ≤
      (|ω₁ ^ 2 - ω₂ ^ 2| * maxWavenumber k_v ^ 2 +
        ω₂ ^ 2 * maxWavenumber k_v ^ 3 * (2 * R) * |ω₁ - ω₂|) *
        Real.sqrt (R / (2 * Real.pi)) := by
  set K_max : ℝ := maxWavenumber k_v
  have hK_nn : 0 ≤ K_max := NNReal.coe_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  change ‖fun j : ι => helmholtzVolumeBilin (ω₁ * k_v j) hX hR hXsub η (u j) -
      helmholtzVolumeBilin (ω₂ * k_v j) hX hR hXsub η (u j)‖ ≤ _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hbd := norm_helmholtzVolumeBilin_sub_le (ω₁ * k_v j) (ω₂ * k_v j) hX hR hXsub
  have hkj : |k_v j| ≤ K_max := abs_le_maxWavenumber k_v j
  have hkj2 : k_v j ^ 2 ≤ K_max ^ 2 := sq_le_maxWavenumber_sq k_v j
  have hkj3 : k_v j ^ 2 * |k_v j| ≤ K_max ^ 3 := by
    calc k_v j ^ 2 * |k_v j| ≤ K_max ^ 2 * K_max :=
          mul_le_mul hkj2 hkj (abs_nonneg _) (sq_nonneg K_max)
      _ = K_max ^ 3 := by ring
  have hc1 : |(ω₁ * k_v j) ^ 2 - (ω₂ * k_v j) ^ 2| ≤ |ω₁ ^ 2 - ω₂ ^ 2| * K_max ^ 2 := by
    rw [show (ω₁ * k_v j) ^ 2 - (ω₂ * k_v j) ^ 2 = (ω₁ ^ 2 - ω₂ ^ 2) * k_v j ^ 2 by ring,
      abs_mul, abs_of_nonneg (sq_nonneg (k_v j))]
    exact mul_le_mul_of_nonneg_left hkj2 (abs_nonneg _)
  have hc2 : (ω₂ * k_v j) ^ 2 * (2 * R) * |ω₁ * k_v j - ω₂ * k_v j| ≤
      ω₂ ^ 2 * K_max ^ 3 * (2 * R) * |ω₁ - ω₂| := by
    rw [show ω₁ * k_v j - ω₂ * k_v j = (ω₁ - ω₂) * k_v j by ring, abs_mul]
    calc (ω₂ * k_v j) ^ 2 * (2 * R) * (|ω₁ - ω₂| * |k_v j|)
        = ω₂ ^ 2 * (k_v j ^ 2 * |k_v j|) * (2 * R) * |ω₁ - ω₂| := by ring
      _ ≤ ω₂ ^ 2 * K_max ^ 3 * (2 * R) * |ω₁ - ω₂| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hkj3 (sq_nonneg ω₂)) (by positivity))
            (abs_nonneg _)
  have hbd2 : ‖helmholtzVolumeBilin (ω₁ * k_v j) hX hR hXsub -
      helmholtzVolumeBilin (ω₂ * k_v j) hX hR hXsub‖ ≤
      (|ω₁ ^ 2 - ω₂ ^ 2| * K_max ^ 2 + ω₂ ^ 2 * K_max ^ 3 * (2 * R) * |ω₁ - ω₂|) *
        Real.sqrt (R / (2 * Real.pi)) :=
    hbd.trans (mul_le_mul_of_nonneg_right (add_le_add hc1 hc2) (Real.sqrt_nonneg _))
  exact norm_clm2_sub_apply_le_mul _ _ η (u j) hbd2 (norm_le_pi_norm u j)

/-- Frequency-scale Lipschitz bound on `multiAngleMeasBilin`. -/
theorem norm_multiAngleMeasBilin_freqScale_sub_le {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ω₁ ω₂ : ℝ) :
    ‖multiAngleMeasBilin (fun j => ω₁ * k_v j) θ_v hX Y hY -
        multiAngleMeasBilin (fun j => ω₂ * k_v j) θ_v hX Y hY‖ ≤
      |ω₁ - ω₂| * maxWavenumber k_v * R * maxDirNorm θ_v := by
  let K_max : ℝ := maxWavenumber k_v
  let Θ_max : ℝ := maxDirNorm θ_v
  have hΘ_nn : 0 ≤ Θ_max := maxDirNorm_nonneg θ_v
  have hK_nn : 0 ≤ K_max := NNReal.coe_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  change ‖fun j : ι => helmholtzMaskedMeasBilin (ω₁ * k_v j) (θ_v j) hX (hY j) η (u j) -
      helmholtzMaskedMeasBilin (ω₂ * k_v j) (θ_v j) hX (hY j) η (u j)‖ ≤ _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hbd := norm_helmholtzMaskedMeasBilin_sub_le (ω₁ * k_v j) (ω₂ * k_v j) (θ_v j)
    hX (hY j) hR hXsub
  have hkj : |k_v j| ≤ K_max := abs_le_maxWavenumber k_v j
  have hθj : ‖θ_v j‖ ≤ Θ_max := norm_le_maxDirNorm θ_v j
  have hbd2 : ‖helmholtzMaskedMeasBilin (ω₁ * k_v j) (θ_v j) hX (hY j) -
      helmholtzMaskedMeasBilin (ω₂ * k_v j) (θ_v j) hX (hY j)‖ ≤
      |ω₁ - ω₂| * K_max * R * Θ_max := by
    refine hbd.trans ?_
    rw [show ω₁ * k_v j - ω₂ * k_v j = (ω₁ - ω₂) * k_v j by ring, abs_mul]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkj (abs_nonneg _)) hR.le)
      hθj (norm_nonneg _) (by positivity)
  exact norm_clm2_sub_apply_le_mul _ _ η (u j) hbd2 (norm_le_pi_norm u j)

/-- Frequency-scale Lipschitz bound on `multiAngleIncidentWave`. -/
theorem norm_multiAngleIncidentWave_freqScale_sub_le {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ω₁ ω₂ : ℝ) :
    ‖multiAngleIncidentWave (fun j => ω₁ * k_v j) θ_v X -
        multiAngleIncidentWave (fun j => ω₂ * k_v j) θ_v X‖ ≤
      |ω₁ - ω₂| * maxWavenumber k_v * R * maxDirNorm θ_v := by
  let K_max : ℝ := maxWavenumber k_v
  let Θ_max : ℝ := maxDirNorm θ_v
  have hΘ_nn : 0 ≤ Θ_max := maxDirNorm_nonneg θ_v
  have hK_nn : 0 ≤ K_max := NNReal.coe_nonneg _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hbd := norm_incidentPlaneWave_sub_le (ω₁ * k_v j) (ω₂ * k_v j) (θ_v j) hX hR hXsub
  have hkj : |k_v j| ≤ K_max := abs_le_maxWavenumber k_v j
  have hθj : ‖θ_v j‖ ≤ Θ_max := norm_le_maxDirNorm θ_v j
  refine hbd.trans ?_
  rw [show ω₁ * k_v j - ω₂ * k_v j = (ω₁ - ω₂) * k_v j by ring, abs_mul]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkj (abs_nonneg _)) hR.le)
    hθj (norm_nonneg _) (by positivity)

/-- **CONTINUITY OF FREQUENCY-SWEPT MULTI-ANGLE 3D OUTGOING HELMHOLTZ SYSTEMS:**
for EVERY continuous frequency sweep `ω_path : ℝ → ℝ` on `[0, 1]`, the frequency-scaled 3D outgoing
Helmholtz Lippmann–Schwinger family
`t ↦ multiAngleHelmholtz3DSystem (fun j => ω_path t * k_v j) θ_v hX Y hY hR hXsub`
satisfies `ContinuousOnSystem` on `[0, 1]`! -/
theorem continuousOnSystem_multiAngleHelmholtz3D_freqScale {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ω_path : ℝ → ℝ)
    (hω : ContinuousOn ω_path (Set.Icc (0 : ℝ) 1)) :
    ContinuousOnSystem
      (fun t => multiAngleHelmholtz3DSystem (fun j => ω_path t * k_v j) θ_v hX Y hY hR hXsub)
      (Set.Icc (0 : ℝ) 1) := by
  set K_max : ℝ := maxWavenumber k_v
  set Θ_max : ℝ := maxDirNorm θ_v
  have hΘ_nn : 0 ≤ Θ_max := maxDirNorm_nonneg θ_v
  have hK_nn : 0 ≤ K_max := NNReal.coe_nonneg _
  intro t ht ε hε
  set A_t : ℝ := ((2 * |ω_path t| + 1) * K_max ^ 2 +
      ω_path t ^ 2 * K_max ^ 3 * (2 * R)) * Real.sqrt (R / (2 * Real.pi))
  set B_t : ℝ := K_max * R * Θ_max
  set L_t : ℝ := A_t + B_t + 1
  have hAt_nn : 0 ≤ A_t := by dsimp only [A_t]; positivity
  have hBt_nn : 0 ≤ B_t := by dsimp only [B_t]; positivity
  have hLt_pos : 0 < L_t := by dsimp only [L_t]; linarith only [hAt_nn, hBt_nn]
  have hAt_le : A_t ≤ L_t := by dsimp only [L_t]; linarith only [hBt_nn]
  have hBt_le : B_t ≤ L_t := by dsimp only [L_t]; linarith only [hAt_nn]
  obtain ⟨δ, hδ, hω_d⟩ := Metric.continuousWithinAt_iff.mp (hω t ht) (min 1 (ε / L_t))
    (lt_min zero_lt_one (div_pos hε hLt_pos))
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  have hst_dist : dist s t < δ := by rwa [Real.dist_eq]
  have hω_lt : |ω_path s - ω_path t| < min 1 (ε / L_t) := by
    simpa [Real.dist_eq] using hω_d hs hst_dist
  have hω_1 : |ω_path s - ω_path t| ≤ 1 := (hω_lt.trans_le (min_le_left _ _)).le
  have hω_ε : |ω_path s - ω_path t| < ε / L_t := hω_lt.trans_le (min_le_right _ _)
  have hL_lt : L_t * |ω_path s - ω_path t| < ε := by
    calc L_t * |ω_path s - ω_path t| < L_t * (ε / L_t) := mul_lt_mul_of_pos_left hω_ε hLt_pos
      _ = ε := mul_div_cancel₀ ε hLt_pos.ne'
  have hsum_le : |ω_path s + ω_path t| ≤ 2 * |ω_path t| + 1 := by
    have h1 : ω_path s + ω_path t = (ω_path s - ω_path t) + 2 * ω_path t := by ring
    rw [h1]
    calc |(ω_path s - ω_path t) + 2 * ω_path t|
        ≤ |ω_path s - ω_path t| + |2 * ω_path t| := abs_add_le _ _
      _ = |ω_path s - ω_path t| + 2 * |ω_path t| := by
          rw [abs_mul (2 : ℝ) (ω_path t), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * |ω_path t| + 1 := by linarith only [hω_1]
  have hsq_le : |ω_path s ^ 2 - ω_path t ^ 2| ≤ (2 * |ω_path t| + 1) * |ω_path s - ω_path t| := by
    rw [show ω_path s ^ 2 - ω_path t ^ 2 = (ω_path s + ω_path t) * (ω_path s - ω_path t) by ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
  have hB_lt : |ω_path s - ω_path t| * K_max * R * Θ_max < ε := by
    have h2 : |ω_path s - ω_path t| * K_max * R * Θ_max ≤ L_t * |ω_path s - ω_path t| := by
      calc |ω_path s - ω_path t| * K_max * R * Θ_max
          = B_t * |ω_path s - ω_path t| := by dsimp only [B_t]; ring
        _ ≤ L_t * |ω_path s - ω_path t| := mul_le_mul_of_nonneg_right hBt_le (abs_nonneg _)
    exact h2.trans_lt hL_lt
  have hG_lt : ‖(multiAngleHelmholtz3DSystem (fun j => ω_path s * k_v j) θ_v hX Y hY hR hXsub).G -
      (multiAngleHelmholtz3DSystem (fun j => ω_path t * k_v j) θ_v hX Y hY hR hXsub).G‖ < ε := by
    have h1 := norm_multiAngleVolumeBilin_freqScale_sub_le k_v hX hR hXsub (ω_path s) (ω_path t)
    have ha : |ω_path s ^ 2 - ω_path t ^ 2| * K_max ^ 2 ≤
        (2 * |ω_path t| + 1) * K_max ^ 2 * |ω_path s - ω_path t| := by
      calc |ω_path s ^ 2 - ω_path t ^ 2| * K_max ^ 2
          ≤ (2 * |ω_path t| + 1) * |ω_path s - ω_path t| * K_max ^ 2 :=
            mul_le_mul_of_nonneg_right hsq_le (sq_nonneg K_max)
        _ = (2 * |ω_path t| + 1) * K_max ^ 2 * |ω_path s - ω_path t| := by ring
    have h2 : (|ω_path s ^ 2 - ω_path t ^ 2| * K_max ^ 2 +
          ω_path t ^ 2 * K_max ^ 3 * (2 * R) * |ω_path s - ω_path t|) *
          Real.sqrt (R / (2 * Real.pi)) ≤ L_t * |ω_path s - ω_path t| := by
      calc (|ω_path s ^ 2 - ω_path t ^ 2| * K_max ^ 2 +
            ω_path t ^ 2 * K_max ^ 3 * (2 * R) * |ω_path s - ω_path t|) *
            Real.sqrt (R / (2 * Real.pi))
          ≤ ((2 * |ω_path t| + 1) * K_max ^ 2 * |ω_path s - ω_path t| +
              ω_path t ^ 2 * K_max ^ 3 * (2 * R) * |ω_path s - ω_path t|) *
              Real.sqrt (R / (2 * Real.pi)) :=
            mul_le_mul_of_nonneg_right (add_le_add ha le_rfl) (Real.sqrt_nonneg _)
        _ = A_t * |ω_path s - ω_path t| := by dsimp only [A_t]; ring
        _ ≤ L_t * |ω_path s - ω_path t| := mul_le_mul_of_nonneg_right hAt_le (abs_nonneg _)
    exact (h1.trans h2).trans_lt hL_lt
  have hM_lt : ‖(multiAngleHelmholtz3DSystem (fun j => ω_path s * k_v j) θ_v hX Y hY hR hXsub).M -
      (multiAngleHelmholtz3DSystem (fun j => ω_path t * k_v j) θ_v hX Y hY hR hXsub).M‖ < ε :=
    (norm_multiAngleMeasBilin_freqScale_sub_le k_v θ_v hX Y hY hR hXsub
      (ω_path s) (ω_path t)).trans_lt hB_lt
  have hu_lt : ‖(multiAngleHelmholtz3DSystem (fun j => ω_path s * k_v j) θ_v hX Y hY hR hXsub).u₀ -
      (multiAngleHelmholtz3DSystem (fun j => ω_path t * k_v j) θ_v hX Y hY hR hXsub).u₀‖ < ε :=
    (norm_multiAngleIncidentWave_freqScale_sub_le k_v θ_v hX hR hXsub
      (ω_path s) (ω_path t)).trans_lt hB_lt
  unfold systemDist
  exact max_lt (max_lt hG_lt hM_lt) hu_lt

/-! ### 3.2 Automatic Low-Frequency Born-Ball Entry from Literal Vacuum `0` on 3D Helmholtz -/

/-- Named frequency-scaled multi-angle 3D outgoing Helmholtz Lippmann–Schwinger system. -/
def helmholtz3DFreqScaledSystem {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ω : ℝ) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (ι → LInfR3 X) (ι → L2R 3) :=
  multiAngleHelmholtz3DSystem (fun j => ω * k_v j) θ_v hX Y hY hR hXsub

/-- Abstract 1-step linear Born-inverse accuracy inside `{‖S.G‖ * ‖η_*‖ < 1 / 2}`:
`‖K (resolventForwardMap S η_*) - η_*‖ ≤ 2 * ‖K‖ * ‖S.G‖ * ‖η_*‖ ^ 2`. -/
theorem norm_K_resolventForwardMap_sub_le_of_born {𝕜 E U F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) (η_star : E)
    (hleft : K (S.firstBorn η_star) = η_star)
    (hGη : ‖S.G‖ * ‖η_star‖ < 1 / 2) (hM_le1 : ‖S.M‖ ≤ 1) (hu0_le1 : ‖S.u₀‖ ≤ 1) :
    ‖K (resolventForwardMap S η_star) - η_star‖ ≤ 2 * ‖K‖ * ‖S.G‖ * ‖η_star‖ ^ 2 := by
  have hGη_lt1 : ‖S.G‖ * ‖η_star‖ < 1 := by linarith only [hGη]
  have hunit0 : IsUnit (1 - S.G η_star) := isUnit_one_sub_G S hGη_lt1
  have hdiff_fm : resolventForwardMap S η_star - S.firstBorn η_star =
      S.M η_star (S.G η_star (resolventTotalField S η_star)) := by
    have hfb : S.firstBorn η_star = S.M η_star S.u₀ := rfl
    rw [hfb]
    unfold resolventForwardMap
    rw [← map_sub]
    congr 1
    have hls := resolventTotalField_lippmannSchwinger S hunit0
    calc resolventTotalField S η_star - S.u₀
        = (S.u₀ + S.G η_star (resolventTotalField S η_star)) - S.u₀ := by rw [← hls]
      _ = S.G η_star (resolventTotalField S η_star) := by abel
  have hu_le2 : ‖resolventTotalField S η_star‖ ≤ 2 := by
    rw [resolventTotalField_eq_totalField_of_lt_one S hGη_lt1]
    have h1 := S.norm_totalField_le hGη_lt1
    have h12 : (1 / 2 : ℝ) ≤ 1 - ‖S.G‖ * ‖η_star‖ := by linarith only [hGη]
    calc ‖S.totalField η_star‖
        ≤ ‖S.u₀‖ / (1 - ‖S.G‖ * ‖η_star‖) := h1
      _ ≤ 1 / (1 / 2) := div_le_div₀ zero_le_one hu0_le1 (by norm_num) h12
      _ = 2 := by norm_num
  have hGu : ‖S.G η_star (resolventTotalField S η_star)‖ ≤ 2 * ‖S.G‖ * ‖η_star‖ := by
    calc ‖S.G η_star (resolventTotalField S η_star)‖
        ≤ ‖S.G η_star‖ * ‖resolventTotalField S η_star‖ := (S.G η_star).le_opNorm _
      _ ≤ (‖S.G‖ * ‖η_star‖) * 2 :=
          mul_le_mul (S.G.le_opNorm η_star) hu_le2 (norm_nonneg _)
            (mul_nonneg (norm_nonneg S.G) (norm_nonneg η_star))
      _ = 2 * ‖S.G‖ * ‖η_star‖ := by ring
  have hnl_le : ‖resolventForwardMap S η_star - S.firstBorn η_star‖ ≤
      2 * ‖S.G‖ * ‖η_star‖ ^ 2 := by
    rw [hdiff_fm]
    calc ‖S.M η_star (S.G η_star (resolventTotalField S η_star))‖
        ≤ ‖S.M η_star‖ * ‖S.G η_star (resolventTotalField S η_star)‖ := (S.M η_star).le_opNorm _
      _ ≤ (1 * ‖η_star‖) * (2 * ‖S.G‖ * ‖η_star‖) :=
          mul_le_mul ((S.M.le_opNorm η_star).trans
            (mul_le_mul_of_nonneg_right hM_le1 (norm_nonneg η_star))) hGu (norm_nonneg _)
            (mul_nonneg zero_le_one (norm_nonneg η_star))
      _ = 2 * ‖S.G‖ * ‖η_star‖ ^ 2 := by ring
  have hK_eq : K (resolventForwardMap S η_star) - η_star =
      K (resolventForwardMap S η_star - S.firstBorn η_star) := by
    rw [map_sub, hleft]
  rw [hK_eq]
  calc ‖K (resolventForwardMap S η_star - S.firstBorn η_star)‖
      ≤ ‖K‖ * ‖resolventForwardMap S η_star - S.firstBorn η_star‖ := K.le_opNorm _
    _ ≤ ‖K‖ * (2 * ‖S.G‖ * ‖η_star‖ ^ 2) := mul_le_mul_of_nonneg_left hnl_le (norm_nonneg K)
    _ = 2 * ‖K‖ * ‖S.G‖ * ‖η_star‖ ^ 2 := by ring

/-- Pure real algebra choosing a low-frequency scale `ω_0 ∈ (0, 1]` from operator bounds
`(C_0, nK, nη, r_target)` so that `ω_0^2 * C_0 * nη ≤ 1 / 4` and
`2 * nK * (ω_0^2 * C_0) * nη^2 ≤ r_target / 4`. -/
theorem exists_lowFreq_scale_algebra {C_0 nK nη r_target : ℝ}
    (hC0 : 0 ≤ C_0) (hnK : 0 ≤ nK) (hnη : 0 ≤ nη) (hr : 0 < r_target) :
    ∃ ω_0 : ℝ, 0 < ω_0 ∧ ω_0 ≤ 1 ∧
      ω_0 ^ 2 * C_0 * nη ≤ 1 / 4 ∧
      2 * nK * (ω_0 ^ 2 * C_0) * nη ^ 2 ≤ r_target / 4 := by
  set D_0 : ℝ := 4 * (C_0 * nη + 1) + 8 * (nK * C_0 * nη ^ 2 + 1) / r_target
  have hterm1_nn : 0 ≤ 4 * (C_0 * nη + 1) := by positivity
  have hterm2_nn : 0 ≤ 8 * (nK * C_0 * nη ^ 2 + 1) / r_target := by positivity
  have hD0_ge4 : 4 ≤ D_0 := by
    have h1 : 0 ≤ C_0 * nη := mul_nonneg hC0 hnη
    dsimp only [D_0]; linarith only [hterm2_nn, h1]
  have hD0_pos : 0 < D_0 := by linarith only [hD0_ge4]
  have hsq : (Real.sqrt D_0⁻¹) ^ 2 = D_0⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hD0_pos.le)
  refine ⟨Real.sqrt D_0⁻¹, Real.sqrt_pos.mpr (inv_pos.mpr hD0_pos), ?_, ?_, ?_⟩
  · have hinv_le1 : D_0⁻¹ ≤ 1 := by rw [inv_le_one₀ hD0_pos]; linarith only [hD0_ge4]
    exact (Real.sqrt_le_sqrt hinv_le1).trans_eq Real.sqrt_one
  · have hden : 4 * (C_0 * nη + 1) ≤ D_0 := by dsimp only [D_0]; linarith only [hterm2_nn]
    calc (Real.sqrt D_0⁻¹) ^ 2 * C_0 * nη
        = C_0 * nη / D_0 := by rw [hsq]; ring
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hD0_pos (by norm_num : (0 : ℝ) < 4)]
          linarith only [hden]
  · have hden : 8 * (nK * C_0 * nη ^ 2 + 1) / r_target ≤ D_0 := by
      dsimp only [D_0]; linarith only [hterm1_nn]
    calc 2 * nK * ((Real.sqrt D_0⁻¹) ^ 2 * C_0) * nη ^ 2
        = 2 * (nK * C_0 * nη ^ 2) / D_0 := by rw [hsq]; ring
      _ ≤ r_target / 4 := by
          rw [div_le_div_iff₀ hD0_pos (by norm_num : (0 : ℝ) < 4)]
          have hmul := (div_le_iff₀ hr).mp hden
          linarith only [hmul]

/-- Abstract noisy Born-initialization triangle inequality: if clean linear Born inversion hits
`r_target / 4` and measurement noise satisfies `‖K‖ * δ ≤ r_target / 4`, then noisy Born
initialization hits `r_target / 2`. -/
theorem norm_K_apply_sub_le_of_clean {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (K : F →L[𝕜] E) (ϕ_0 ϕ_clean : F) (η_star : E) {δ r_target : ℝ}
    (hclean : ‖K ϕ_clean - η_star‖ ≤ r_target / 4)
    (hnoise : ‖ϕ_0 - ϕ_clean‖ ≤ δ) (hKδ : ‖K‖ * δ ≤ r_target / 4) :
    ‖K ϕ_0 - η_star‖ ≤ r_target / 2 := by
  have hsplit : K ϕ_0 - η_star = K (ϕ_0 - ϕ_clean) + (K ϕ_clean - η_star) := by
    rw [map_sub, sub_add_sub_cancel]
  rw [hsplit]
  have h1 : ‖K (ϕ_0 - ϕ_clean)‖ ≤ r_target / 4 :=
    ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnoise (norm_nonneg K))).trans hKδ
  exact (norm_add_le _ _).trans (by linarith only [h1, hclean])

/-- **AUTOMATIC LOW-FREQUENCY BORN-BALL ENTRY ON 3D OUTGOING HELMHOLTZ (`ZERO` Born Smallness at
Target Frequency, `ZERO` Prior Guess!):**
for EVERY arbitrarily strong 3D scatterer contrast `η_* ∈ SupportedL2 X hX`, EVERY joint
spatial–spectral contraction `‖P_X P_{⋂ j, Y j}‖ < 1`, and EVERY target continuation tube radius
`r_target > 0`, constructs an explicit low frequency scale `ω_0 ∈ (0, 1]` such that:
1. `‖(S_H ω_0).G‖ * ‖η_*‖ < 1 / 2` (automatic strict entry into Born's convergence ball!);
2. On clean data (`ϕ_0 = resolventForwardMap (S_H ω_0) η_*`), the **SINGLE CLOSED-FORM LINEAR BORN
   FORMULA `K_multi ϕ_0`** lands strictly inside `r_target / 4` of `η_*`;
3. On noisy data (`‖ϕ_0 - resolventForwardMap (S_H ω_0) η_*‖ ≤ δ` with `‖K_multi‖ * δ ≤
   r_target / 4`), **`‖K_multi ϕ_0 - η_*‖ ≤ r_target / 2`**! -/
theorem exists_lowFreq_bornBall_entry_helmholtz3D {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η_star : SupportedL2 X hX) {r_target : ℝ} (hr_pos : 0 < r_target) :
    let K_multi := multiAnglePapoulisGerchbergCLM hX Y hY hT
    ∃ ω_0 : ℝ, 0 < ω_0 ∧ ω_0 ≤ 1 ∧
      let S_0 := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub ω_0
      ‖S_0.G‖ * ‖η_star‖ < 1 / 2 ∧
        ‖K_multi (resolventForwardMap S_0 η_star) - η_star‖ ≤ r_target / 4 ∧
        (∀ (ϕ_0 : ι → L2R 3) (δ : ℝ),
          ‖ϕ_0 - resolventForwardMap S_0 η_star‖ ≤ δ →
          ‖K_multi‖ * δ ≤ r_target / 4 →
          ‖K_multi ϕ_0 - η_star‖ ≤ r_target / 2) := by
  intro K_multi
  let C_0 : ℝ := maxWavenumber k_v ^ 2 * Real.sqrt (R / (2 * Real.pi))
  have hC0_nn : 0 ≤ C_0 := by dsimp only [C_0]; positivity
  obtain ⟨ω_0, hω0_pos, hω0_le1, hborn_alg, hquad_alg⟩ :=
    exists_lowFreq_scale_algebra hC0_nn (norm_nonneg K_multi) (norm_nonneg η_star) hr_pos
  refine ⟨ω_0, hω0_pos, hω0_le1, ?_⟩
  intro S_0
  have hmax_scale : maxWavenumber (fun j : ι => ω_0 * k_v j) ≤ ω_0 * maxWavenumber k_v := by
    unfold maxWavenumber
    have hsup : (Finset.univ.sup fun j : ι => ‖ω_0 * k_v j‖₊) ≤
        ‖ω_0‖₊ * (Finset.univ.sup fun j : ι => ‖k_v j‖₊) := by
      refine Finset.sup_le fun j _ => ?_
      rw [nnNorm_mul]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup (f := fun i : ι => ‖k_v i‖₊) (Finset.mem_univ j)) zero_le
    have hcoe := NNReal.coe_le_coe.mpr hsup
    push_cast at hcoe
    rw [Real.norm_eq_abs, abs_of_pos hω0_pos] at hcoe
    exact hcoe
  have hG0_le : ‖S_0.G‖ ≤ ω_0 ^ 2 * C_0 := by
    have h1 := norm_multiAngleVolumeBilin_le (fun j => ω_0 * k_v j) hX hR hXsub
    have hsq : maxWavenumber (fun j : ι => ω_0 * k_v j) ^ 2 ≤ ω_0 ^ 2 * maxWavenumber k_v ^ 2 := by
      calc maxWavenumber (fun j : ι => ω_0 * k_v j) ^ 2
          ≤ (ω_0 * maxWavenumber k_v) ^ 2 :=
            pow_le_pow_left₀ (NNReal.coe_nonneg _) hmax_scale 2
        _ = ω_0 ^ 2 * maxWavenumber k_v ^ 2 := mul_pow _ _ 2
    calc ‖S_0.G‖ ≤ maxWavenumber (fun j : ι => ω_0 * k_v j) ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
          h1
      _ ≤ (ω_0 ^ 2 * maxWavenumber k_v ^ 2) * Real.sqrt (R / (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
      _ = ω_0 ^ 2 * C_0 := by dsimp only [C_0]; ring
  have hGη_lt : ‖S_0.G‖ * ‖η_star‖ < 1 / 2 := by
    have h1 : ‖S_0.G‖ * ‖η_star‖ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hG0_le (norm_nonneg η_star)).trans hborn_alg
    linarith only [h1]
  have hclean : ‖K_multi (resolventForwardMap S_0 η_star) - η_star‖ ≤ r_target / 4 := by
    have hleft : K_multi (S_0.firstBorn η_star) = η_star :=
      multiAnglePapoulisGerchbergCLM_leftInverse (fun j => ω_0 * k_v j) θ_v hX Y hY hR hXsub hT
        η_star
    have hM_le1 : ‖S_0.M‖ ≤ 1 :=
      norm_multiAngleMeasBilin_le_one (fun j => ω_0 * k_v j) θ_v hX Y hY
    have hu0_le1 : ‖S_0.u₀‖ ≤ 1 := norm_multiAngleIncidentWave_le_one (fun j => ω_0 * k_v j) θ_v X
    have hborn := norm_K_resolventForwardMap_sub_le_of_born S_0 K_multi η_star hleft hGη_lt
      hM_le1 hu0_le1
    exact hborn.trans
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG0_le (mul_nonneg zero_le_two (norm_nonneg K_multi)))
        (sq_nonneg ‖η_star‖)).trans hquad_alg)
  exact ⟨hGη_lt, hclean, fun ϕ_0 δ hnoise hKδ =>
    norm_K_apply_sub_le_of_clean K_multi ϕ_0 (resolventForwardMap S_0 η_star) η_star
      hclean hnoise hKδ⟩

/-! ### 3.3 Abstract & Literal 3D Helmholtz Vacuum-Initialized Multi-Frequency Continuation -/

/-- Abstract vacuum-initialized multi-frequency beyond-Born continuation along any
`ContinuousOnSystem` path `S_H` equipped with automatic low-frequency Born-ball entry `K_init`. -/
theorem abstract_vacuum_to_highFreq_continuation {𝕜 E U F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (S_H : ℝ → LippmannSchwingerSystem 𝕜 E U F) (K_init : F →L[𝕜] E) (η_star : E)
    (hS_cont : ContinuousOnSystem S_H (Set.Icc (0 : ℝ) 1))
    (hgood : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - (S_H ω).G η_star) ∧
        ∃ K_ω : F →L[𝕜] E, ∀ x : E, K_ω (distortedBornDeriv (S_H ω) η_star x) = x)
    (hlow : ∀ r_target : ℝ, 0 < r_target →
      ∃ ω_0 : ℝ, 0 < ω_0 ∧ ω_0 ≤ 1 ∧
        ‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
        ‖K_init (resolventForwardMap (S_H ω_0) η_star) - η_star‖ ≤ r_target / 4 ∧
        (∀ (ϕ_0 : F) (δ : ℝ),
          ‖ϕ_0 - resolventForwardMap (S_H ω_0) η_star‖ ≤ δ →
          ‖K_init‖ * δ ≤ r_target / 4 →
          ‖K_init ϕ_0 - η_star‖ ≤ r_target / 2)) :
    ∃ (ω_0 κ_path r_path : ℝ) (M : ℕ) (K_param : ℝ → E → (F →L[𝕜] E)),
      0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 < r_path ∧ 1 ≤ M ∧
      ‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
      let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
      let S_seq : ℕ → LippmannSchwingerSystem 𝕜 E U F := fun j => S_H (t_seq j)
      let K_sel : ℕ → E → (F →L[𝕜] E) := fun j => K_param (t_seq j)
      (∀ m_stage : ℕ, 1 ≤ m_stage →
        let ϕ_clean : ℕ → F := fun j => resolventForwardMap (S_seq j) η_star
        let η_init := K_init (ϕ_clean 0)
        (∀ m_final : ℕ,
          ‖multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_clean m_stage M m_final η_init -
              η_star‖ ≤
            r_path * (1 / 2 : ℝ) ^ (2 ^ m_final - 1)) ∧
        Tendsto (fun m_final =>
          multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_clean m_stage M m_final η_init)
          atTop (𝓝 η_star)) ∧
      (∀ (m_stage : ℕ) (ϕ_seq : ℕ → F) (δ : ℝ),
        2 ≤ m_stage → 0 < δ → 8 * κ_path * δ ≤ r_path / 4 →
        ‖K_init‖ * δ ≤ r_path / 4 →
        (∀ j : ℕ, j ≤ M → ‖ϕ_seq j - resolventForwardMap (S_seq j) η_star‖ ≤ δ) →
        let η_init := K_init (ϕ_seq 0)
        (∀ j : ℕ, j ≤ M →
          ‖multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η_init j - η_star‖ ≤
            r_path / 2 ∧
            IsUnit (1 - (S_seq j).G
              (multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η_init j))) ∧
        (∀ m_final : ℕ,
          Nat.ceil (Real.log (r_path / (2 * κ_path * δ)) / Real.log 2) ≤ m_final →
          ‖multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_seq m_stage M m_final η_init -
              η_star‖ ≤
            10 * κ_path * δ)) := by
  obtain ⟨κ_path, r_path, M, K_param, hκ_pos, hr_pos, hM, _, htube⟩ :=
    exists_compact_multiFreq_path_dbim_tube S_H (fun _ => η_star) hS_cont continuousOn_const hgood
  obtain ⟨ω_0, hω0_pos, hω0_le1, hborn, hclean_init, hnoisy_init⟩ := hlow r_path hr_pos
  refine ⟨ω_0, κ_path, r_path, M, K_param, hω0_pos, hω0_le1, hκ_pos, hr_pos, hM, hborn, ?_, ?_⟩
  · intro m_stage hm
    let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_mem : ∀ j : ℕ, j ≤ M → t_seq j ∈ Set.Icc (0 : ℝ) 1 := fun j hj => by
      have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
      have hfrac_nn : 0 ≤ (j : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg j) hM_pos.le
      have hfrac_le1 : (j : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hj_le
      dsimp only [t_seq]
      constructor <;> nlinarith only [hω0_pos, hω0_le1, hfrac_nn, hfrac_le1]
    have ht0 : t_seq 0 = ω_0 := by dsimp only [t_seq]; simp
    have hinit : ‖K_init (resolventForwardMap (S_H (t_seq 0)) η_star) - η_star‖ ≤ r_path / 2 := by
      rw [ht0]; linarith only [hclean_init, hr_pos]
    have hstep : ∀ j : ℕ, j < M → ‖η_star - η_star‖ ≤ r_path / 2 := fun _ _ => by
      rw [sub_self, norm_zero]; positivity
    obtain ⟨_, hfin, htend⟩ := multiFreqHomotopyDbimChain_clean_doubly_exponential S_H
      (fun _ => η_star) hr_pos hM hm t_seq ht_mem hstep K_param htube
      (K_init (resolventForwardMap (S_H (t_seq 0)) η_star)) hinit
    exact ⟨hfin, htend⟩
  · intro m_stage ϕ_seq δ hm hδ_pos hδ_small hKδ hnoise
    let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have ht_mem : ∀ j : ℕ, j ≤ M → t_seq j ∈ Set.Icc (0 : ℝ) 1 := fun j hj => by
      have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
      have hfrac_nn : 0 ≤ (j : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg j) hM_pos.le
      have hfrac_le1 : (j : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hj_le
      dsimp only [t_seq]
      constructor <;> nlinarith only [hω0_pos, hω0_le1, hfrac_nn, hfrac_le1]
    have hinit : ‖K_init (ϕ_seq 0) - η_star‖ ≤ r_path / 2 := by
      have hn0 : ‖ϕ_seq 0 - resolventForwardMap (S_H ω_0) η_star‖ ≤ δ := by
        simpa using hnoise 0 (Nat.zero_le M)
      exact hnoisy_init (ϕ_seq 0) δ hn0 hKδ
    have hstep : ∀ j : ℕ, j < M → ‖η_star - η_star‖ ≤ r_path / 2 := fun _ _ => by
      rw [sub_self, norm_zero]; positivity
    obtain ⟨hinv, _, h10⟩ := multiFreqHomotopyDbimChain_noisy_zero_accumulation S_H
      (fun _ => η_star) hκ_pos hr_pos hM hm t_seq ht_mem hstep K_param htube
      (K_init (ϕ_seq 0)) hinit ϕ_seq hδ_pos.le hδ_small (fun j _ hj => hnoise j hj)
    exact ⟨hinv, h10 hδ_pos⟩

/-- **VACUUM-INITIALIZED MULTI-FREQUENCY BEYOND-BORN CONTINUATION ON LITERAL 3D HELMHOLTZ:**
for ANY arbitrarily strong 3D contrast `η_* ∈ SupportedL2 X hX` (**ZERO Born smallness at target
high frequency `ω = 1`!**), ANY joint spatial–spectral contraction `‖P_X P_{⋂ j, Y j}‖ < 1`,
assuming ONLY that along the frequency ramp `ω ∈ [0, 1]` the scaled 3D Helmholtz system
`helmholtz3DFreqScaledSystem ... ω` is non-resonant and distorted-Born left-invertible at `η_*`:
1. **Literal 3D Outgoing Helmholtz PDE Certificate at EVERY frequency `ω ∈ [0, 1]`:**
   `Helmholtz3DBeyondBornPhysicalWavefieldCert` (Lippmann–Schwinger + whole-space distributional
   PDE + classical exterior PDE + `O(r⁻²)` far-field + Sommerfeld radiation) holds for EVERY
   `ω ∈ [0, 1]` (including target high frequency `ω = 1`!);
2. **Automatic Low-Frequency Born-Ball Entry (`ZERO` prior guess!):** constructs explicit
   `ω_0 ∈ (0, 1]` with `‖(S_H ω_0).G‖ * ‖η_*‖ < 1 / 2` where the 1-step linear Papoulis–Gerchberg
   Born formula `η_init := K_multi ϕ_0` enters the continuation tube directly;
3. **Full Frequency-Marching Continuation (`ω_0 → ⋯ → 1`) with ZERO Error Accumulation:**
   starting from `η_init = K_multi ϕ_0` (`ZERO` knowledge of `η_*`!), `multiFreqHomotopyDbimChain`
   marches straight past the Born wall up to target frequency `ω = 1` with doubly-exponential clean
   convergence `O((1/2)^{2^m - 1})` AND zero-error-accumulation noisy floor `≤ 10 * κ_path * δ`! -/
theorem helmholtz3D_vacuum_to_highFreq_beyondBorn_continuation {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η_star : SupportedL2 X hX)
    (hgood : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      let S_ω := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub ω
      IsUnit (1 - S_ω.G η_star) ∧
        ∃ K_ω : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
          ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv S_ω η_star x) = x) :
    let S_H := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub
    let K_multi := multiAnglePapoulisGerchbergCLM hX Y hY hT
    (∀ ω ∈ Set.Icc (0 : ℝ) 1,
      Helmholtz3DBeyondBornPhysicalWavefieldCert (fun j => ω * k_v j) θ_v hX Y hY hR hXsub
        η_star) ∧
      ∃ (ω_0 κ_path r_path : ℝ) (M : ℕ)
        (K_param : ℝ → SupportedL2 X hX → ((ι → L2R 3) →L[ℂ] SupportedL2 X hX)),
        0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 < r_path ∧ 1 ≤ M ∧
        ‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
        let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
        let S_seq : ℕ → _ := fun j => S_H (t_seq j)
        let K_sel : ℕ → _ := fun j => K_param (t_seq j)
        (∀ m_stage : ℕ, 1 ≤ m_stage →
          let ϕ_clean : ℕ → (ι → L2R 3) := fun j => resolventForwardMap (S_seq j) η_star
          let η_init := K_multi (ϕ_clean 0)
          (∀ m_final : ℕ,
            ‖multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_clean m_stage M m_final η_init -
                η_star‖ ≤
              r_path * (1 / 2 : ℝ) ^ (2 ^ m_final - 1)) ∧
          Tendsto (fun m_final =>
            multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_clean m_stage M m_final η_init)
            atTop (𝓝 η_star)) ∧
        (∀ (m_stage : ℕ) (ϕ_seq : ℕ → (ι → L2R 3)) (δ : ℝ),
          2 ≤ m_stage → 0 < δ → 8 * κ_path * δ ≤ r_path / 4 →
          ‖K_multi‖ * δ ≤ r_path / 4 →
          (∀ j : ℕ, j ≤ M → ‖ϕ_seq j - resolventForwardMap (S_seq j) η_star‖ ≤ δ) →
          let η_init := K_multi (ϕ_seq 0)
          (∀ j : ℕ, j ≤ M →
            ‖multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η_init j - η_star‖ ≤
              r_path / 2 ∧
              IsUnit (1 - (S_seq j).G
                (multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η_init j))) ∧
          (∀ m_final : ℕ,
            Nat.ceil (Real.log (r_path / (2 * κ_path * δ)) / Real.log 2) ≤ m_final →
            ‖multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_seq m_stage M m_final η_init -
                η_star‖ ≤
              10 * κ_path * δ)) := by
  intro S_H K_multi
  exact ⟨fun ω hω => helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit
      (fun j => ω * k_v j) θ_v hθ hX Y hY hR hXsub (hgood ω hω).1,
    abstract_vacuum_to_highFreq_continuation S_H K_multi η_star
      (continuousOnSystem_multiAngleHelmholtz3D_freqScale k_v θ_v hX Y hY hR hXsub id
        continuousOn_id)
      hgood (fun r hr => exists_lowFreq_bornBall_entry_helmholtz3D k_v θ_v hX Y hY hR hXsub hT
        η_star hr)⟩

/-! ### 3.4 Constructive Arbitrary-`B` Multi-Frequency Born-to-Beyond-Born Witness (`∀ B > 0`) -/

/-- Explicit frequency-scaled scalar Lippmann–Schwinger model on `ℂ`:
- `G(ω)(η)(u) = -(ω² · η · u)` (so `‖G(ω)‖ = ω²`, `1 - G(ω)(η) = 1 + ω² η`),
- `M(ω)(η)(u) = η · u`,
- `u₀(ω) = 1`.
For every positive contrast `η_* = B + 1 > 0` and every `ω ∈ [0, 1]`, `(S(ω), η_*)` is strictly
non-resonant (`1 + ω²(B + 1) ≥ 1`) with exact Fréchet derivative `(1 + ω²(B + 1))⁻² ≠ 0`, starts
strictly inside Born's ball at `ω = 0` (`‖G(0)‖ * ‖η_*‖ = 0 < 1`), and finishes at `ω = 1`
arbitrarily far beyond Born's barrier (`‖G(1)‖ * ‖η_*‖ = B + 1 > B`)! -/
def freqScaledScalarSystem (ω : ℝ) : LippmannSchwingerSystem ℂ ℂ ℂ ℂ where
  G := (ContinuousLinearMap.mul ℂ ℂ).comp (-((ω ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
  M := ContinuousLinearMap.mul ℂ ℂ
  u₀ := (1 : ℂ)

theorem continuousOnSystem_freqScaledScalarSystem :
    ContinuousOnSystem freqScaledScalarSystem (Set.Icc (0 : ℝ) 1) := by
  intro t ht ε hε
  refine ⟨min 1 (ε / (2 * |t| + 2)), lt_min zero_lt_one (div_pos hε (by positivity)),
    fun s hs hst => ?_⟩
  have h1 : |s - t| ≤ 1 := (hst.trans_le (min_le_left _ _)).le
  have h2 : |s - t| < ε / (2 * |t| + 2) := hst.trans_le (min_le_right _ _)
  have hsum : |s + t| ≤ 2 * |t| + 1 := by
    have heq : s + t = (s - t) + 2 * t := by ring
    rw [heq]
    calc |(s - t) + 2 * t| ≤ |s - t| + |2 * t| := abs_add_le _ _
      _ = |s - t| + 2 * |t| := by
          rw [abs_mul (2 : ℝ) t, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * |t| + 1 := by linarith only [h1]
  have hG_le : ‖(freqScaledScalarSystem s).G - (freqScaledScalarSystem t).G‖ ≤
      |s ^ 2 - t ^ 2| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun η => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) (norm_nonneg η))
      fun u => ?_
    change ‖(-((s ^ 2 : ℝ) : ℂ) * η) * u - (-((t ^ 2 : ℝ) : ℂ) * η) * u‖ ≤
      |s ^ 2 - t ^ 2| * ‖η‖ * ‖u‖
    have hrew : (-((s ^ 2 : ℝ) : ℂ) * η) * u - (-((t ^ 2 : ℝ) : ℂ) * η) * u =
        -(((s ^ 2 - t ^ 2 : ℝ) : ℂ) * η * u) := by push_cast; ring
    rw [hrew, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hG_lt : ‖(freqScaledScalarSystem s).G - (freqScaledScalarSystem t).G‖ < ε := by
    have hsq : |s ^ 2 - t ^ 2| ≤ (2 * |t| + 2) * |s - t| := by
      rw [show s ^ 2 - t ^ 2 = (s + t) * (s - t) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hsum]) (abs_nonneg _)
    calc ‖(freqScaledScalarSystem s).G - (freqScaledScalarSystem t).G‖
        ≤ |s ^ 2 - t ^ 2| := hG_le
      _ ≤ (2 * |t| + 2) * |s - t| := hsq
      _ < (2 * |t| + 2) * (ε / (2 * |t| + 2)) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  unfold systemDist
  have hM0 : ‖(freqScaledScalarSystem s).M - (freqScaledScalarSystem t).M‖ < ε := by
    change ‖ContinuousLinearMap.mul ℂ ℂ - ContinuousLinearMap.mul ℂ ℂ‖ < ε
    rw [sub_self, ContinuousLinearMap.opNorm_zero]; exact hε
  have hu0 : ‖(freqScaledScalarSystem s).u₀ - (freqScaledScalarSystem t).u₀‖ < ε := by
    change ‖(1 : ℂ) - 1‖ < ε
    rw [sub_self, norm_zero]; exact hε
  exact max_lt (max_lt hG_lt hM0) hu0

/-- **CONSTRUCTIVE ARBITRARY-`B` MULTI-FREQUENCY BORN-TO-BEYOND-BORN WITNESS (`∀ B > 0`, ZERO
Abstract Assumptions!):**
for EVERY prescribed multiple `B > 0` of the Born convergence radius, fixes the SINGLE strong
contrast `η_* := (B + 1 : ℂ)` and marches frequency `ω : 0 → 1` along `freqScaledScalarSystem`:
1. At low frequency `ω = 0`: `‖(S 0).G‖ * ‖η_*‖ = 0 < 1` (strictly inside Born's ball, literal
   1-step Born init `η_init = ϕ_0` with ZERO prior knowledge of `η_*`!);
2. At target frequency `ω = 1`: **`B < ‖(S 1).G‖ * ‖η_*‖`** (arbitrarily far beyond the Born
   convergence barrier `= 1`!);
3. `multiFreqHomotopyDbimChain` marches straight past the Born wall `ω = 1 / √(B + 1)` with
   doubly-exponential clean convergence `O((1/2)^{2^m - 1})` AND zero-error-accumulation noisy
   floor `≤ 10 * κ_path * δ`! -/
theorem exists_multiFreq_bornToBeyondBorn_witness_gt {B : ℝ} (hB : 0 < B) :
    let η_star : ℂ := ((B + 1 : ℝ) : ℂ)
    ‖(freqScaledScalarSystem 0).G‖ * ‖η_star‖ < 1 ∧
      B < ‖(freqScaledScalarSystem 1).G‖ * ‖η_star‖ ∧
      ∃ (κ_path r_path : ℝ) (M : ℕ) (K_param : ℝ → ℂ → (ℂ →L[ℂ] ℂ)),
        0 < κ_path ∧ 0 < r_path ∧ 1 ≤ M ∧
        let t_seq : ℕ → ℝ := fun j => (j : ℝ) / (M : ℝ)
        let S_seq : ℕ → _ := fun j => freqScaledScalarSystem (t_seq j)
        let K_sel : ℕ → _ := fun j => K_param (t_seq j)
        (∀ m_stage : ℕ, 1 ≤ m_stage →
          let ϕ_clean : ℕ → ℂ := fun j => resolventForwardMap (S_seq j) η_star
          (∀ m_final : ℕ,
            ‖multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_clean m_stage M m_final (ϕ_clean 0) -
                η_star‖ ≤
              r_path * (1 / 2 : ℝ) ^ (2 ^ m_final - 1)) ∧
          Tendsto (fun m_final =>
            multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_clean m_stage M m_final (ϕ_clean 0))
            atTop (𝓝 η_star)) ∧
        (∀ (m_stage : ℕ) (ϕ_seq : ℕ → ℂ) (δ : ℝ),
          2 ≤ m_stage → 0 < δ → 8 * κ_path * δ ≤ r_path / 4 → δ ≤ r_path / 2 →
          (∀ j : ℕ, j ≤ M → ‖ϕ_seq j - resolventForwardMap (S_seq j) η_star‖ ≤ δ) →
          (∀ j : ℕ, j ≤ M →
            ‖multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage (ϕ_seq 0) j - η_star‖ ≤
              r_path / 2 ∧
              IsUnit (1 - (S_seq j).G
                (multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage (ϕ_seq 0) j))) ∧
          (∀ m_final : ℕ,
            Nat.ceil (Real.log (r_path / (2 * κ_path * δ)) / Real.log 2) ≤ m_final →
            ‖multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_seq m_stage M m_final (ϕ_seq 0) -
                η_star‖ ≤
              10 * κ_path * δ)) := by
  intro η_star
  have hη_norm : ‖η_star‖ = B + 1 := by
    dsimp only [η_star]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hG0 : ‖(freqScaledScalarSystem 0).G‖ * ‖η_star‖ < 1 := by
    have h0 : (freqScaledScalarSystem 0).G = 0 := by
      ext1; ext1
      change (-(((0 : ℝ) ^ 2 : ℝ) : ℂ) * (1 : ℂ)) * (1 : ℂ) = 0
      simp
    rw [h0, ContinuousLinearMap.opNorm_zero, zero_mul]; exact zero_lt_one
  have hG1 : B < ‖(freqScaledScalarSystem 1).G‖ * ‖η_star‖ := by
    have h1_ge : (1 : ℝ) ≤ ‖(freqScaledScalarSystem 1).G‖ := by
      have h1 := ((freqScaledScalarSystem 1).G).le_opNorm (1 : ℂ)
      have h2 := ((freqScaledScalarSystem 1).G (1 : ℂ)).le_opNorm (1 : ℂ)
      have hval : (freqScaledScalarSystem 1).G (1 : ℂ) (1 : ℂ) = -1 := by
        change (-(((1 : ℝ) ^ 2 : ℝ) : ℂ) * (1 : ℂ)) * (1 : ℂ) = -1
        simp
      rw [hval, norm_neg, norm_one, mul_one] at h2
      rw [norm_one, mul_one] at h1
      exact h2.trans h1
    rw [hη_norm]
    nlinarith only [h1_ge, hB]
  have hgood : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - (freqScaledScalarSystem ω).G η_star) ∧
        ∃ K_ω : ℂ →L[ℂ] ℂ,
          ∀ x : ℂ, K_ω (distortedBornDeriv (freqScaledScalarSystem ω) η_star x) = x := by
    intro ω hω
    set d_r : ℝ := 1 + ω ^ 2 * (B + 1)
    have hdr_pos : 0 < d_r := by dsimp only [d_r]; positivity
    have hd_ne : (d_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdr_pos.ne'
    have h1mG : (1 : ℂ →L[ℂ] ℂ) - (freqScaledScalarSystem ω).G η_star =
        (d_r : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
      ext1
      change (1 : ℂ) - (-((ω ^ 2 : ℝ) : ℂ) * η_star) * (1 : ℂ) = (d_r : ℂ) * (1 : ℂ)
      dsimp only [d_r, η_star]; push_cast; ring
    have hunit : IsUnit (1 - (freqScaledScalarSystem ω).G η_star) := by
      rw [h1mG]
      refine ⟨⟨(d_r : ℂ) • ContinuousLinearMap.id ℂ ℂ, (d_r : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ,
        ?_, ?_⟩, rfl⟩
      · ext1; change (d_r : ℂ) * ((d_r : ℂ)⁻¹ * (1 : ℂ)) = 1
        rw [mul_one, mul_inv_cancel₀ hd_ne]
      · ext1; change (d_r : ℂ)⁻¹ * ((d_r : ℂ) * (1 : ℂ)) = 1
        rw [mul_one, inv_mul_cancel₀ hd_ne]
    have hR_eq : lsResolvent (freqScaledScalarSystem ω) η_star =
        (d_r : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ := by
      have hmul : ((d_r : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ) *
          (1 - (freqScaledScalarSystem ω).G η_star) = 1 := by
        rw [h1mG]; ext1; change (d_r : ℂ)⁻¹ * ((d_r : ℂ) * (1 : ℂ)) = 1
        rw [mul_one, inv_mul_cancel₀ hd_ne]
      have hcancel : (1 - (freqScaledScalarSystem ω).G η_star) *
          lsResolvent (freqScaledScalarSystem ω) η_star = 1 :=
        Ring.mul_inverse_cancel _ hunit
      calc lsResolvent (freqScaledScalarSystem ω) η_star
          = (((d_r : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ) *
              (1 - (freqScaledScalarSystem ω).G η_star)) *
              lsResolvent (freqScaledScalarSystem ω) η_star := by rw [hmul, one_mul]
        _ = ((d_r : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ) *
              ((1 - (freqScaledScalarSystem ω).G η_star) *
                lsResolvent (freqScaledScalarSystem ω) η_star) := by rw [mul_assoc]
        _ = (d_r : ℂ)⁻¹ • ContinuousLinearMap.id ℂ ℂ := by rw [hcancel, mul_one]
    refine ⟨hunit, ((d_r : ℂ) ^ 2) • ContinuousLinearMap.id ℂ ℂ, fun x => ?_⟩
    change (d_r : ℂ) ^ 2 * distortedBornDeriv (freqScaledScalarSystem ω) η_star x = x
    simp only [distortedBornDeriv_apply, resolventTotalField, hR_eq]
    change (d_r : ℂ) ^ 2 * (x * ((d_r : ℂ)⁻¹ * 1) +
      η_star * ((d_r : ℂ)⁻¹ * ((-((ω ^ 2 : ℝ) : ℂ) * x) * ((d_r : ℂ)⁻¹ * 1)))) = x
    have hsimp : x * ((d_r : ℂ)⁻¹ * 1) +
        η_star * ((d_r : ℂ)⁻¹ * ((-((ω ^ 2 : ℝ) : ℂ) * x) * ((d_r : ℂ)⁻¹ * 1))) =
        x * ((d_r : ℂ) ^ 2)⁻¹ := by
      dsimp only [d_r, η_star]
      push_cast
      have hne2 : (1 + (ω : ℂ) ^ 2 * ((B : ℂ) + 1)) ≠ 0 := by simpa [d_r] using hd_ne
      field_simp [hne2]
      ring
    rw [hsimp, mul_comm x, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hd_ne), one_mul]
  obtain ⟨κ_path, r_path, M, K_param, hκ_pos, hr_pos, hM, _, htube⟩ :=
    exists_compact_multiFreq_path_dbim_tube freqScaledScalarSystem (fun _ => η_star)
      continuousOnSystem_freqScaledScalarSystem continuousOn_const hgood
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_mem : ∀ j : ℕ, j ≤ M → (j : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun j hj =>
    ⟨div_nonneg (Nat.cast_nonneg j) hM_pos.le,
      (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
  have hstep : ∀ j : ℕ, j < M → ‖η_star - η_star‖ ≤ r_path / 2 := fun _ _ => by
    rw [sub_self, norm_zero]; positivity
  have hfm0 : resolventForwardMap (freqScaledScalarSystem 0) η_star = η_star := by
    have h0 : (freqScaledScalarSystem 0).G η_star = 0 := by
      ext1
      change (-(((0 : ℝ) ^ 2 : ℝ) : ℂ) * η_star) * (1 : ℂ) = 0
      simp
    unfold resolventForwardMap resolventTotalField lsResolvent
    rw [h0, sub_zero, Ring.inverse_one]
    change η_star * (1 : ℂ) = η_star
    exact mul_one η_star
  refine ⟨hG0, hG1, κ_path, r_path, M, K_param, hκ_pos, hr_pos, hM, ?_, ?_⟩
  · intro m_stage hm
    have h0eq : ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
    have hinit : ‖resolventForwardMap (freqScaledScalarSystem (((0 : ℕ) : ℝ) / (M : ℝ))) η_star -
        η_star‖ ≤ r_path / 2 := by
      rw [h0eq, hfm0, sub_self, norm_zero]; positivity
    obtain ⟨_, hfin, htend⟩ := multiFreqHomotopyDbimChain_clean_doubly_exponential
      freqScaledScalarSystem (fun _ => η_star) hr_pos hM hm
      (fun j => (j : ℝ) / (M : ℝ)) ht_mem hstep K_param htube
      (resolventForwardMap (freqScaledScalarSystem (((0 : ℕ) : ℝ) / (M : ℝ))) η_star) hinit
    exact ⟨hfin, htend⟩
  · intro m_stage ϕ_seq δ hm hδ_pos hδ_small hδ_r hnoise
    have h0eq : ((0 : ℕ) : ℝ) / (M : ℝ) = 0 := by simp
    have hinit : ‖ϕ_seq 0 - η_star‖ ≤ r_path / 2 := by
      have hn0 := hnoise 0 (Nat.zero_le M)
      dsimp only at hn0
      rw [h0eq, hfm0] at hn0
      exact hn0.trans hδ_r
    obtain ⟨hinv, _, h10⟩ := multiFreqHomotopyDbimChain_noisy_zero_accumulation
      freqScaledScalarSystem (fun _ => η_star) hκ_pos hr_pos hM hm
      (fun j => (j : ℝ) / (M : ℝ)) ht_mem hstep K_param htube (ϕ_seq 0) hinit
      ϕ_seq hδ_pos.le hδ_small (fun j _ hj => hnoise j hj)
    exact ⟨hinv, h10 hδ_pos⟩

end ConcretePhysicalMultiFrequency

end MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
