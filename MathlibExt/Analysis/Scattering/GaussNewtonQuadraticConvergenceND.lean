/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
public import MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND

/-!
# Closed-Form Banach Gauss–Newton Quadratic Convergence & Global Tomography Synthesis (`∀ d ≥ 3`)

Track A Central Spine **Step 13**: upgrades the closed-form Inverse Born Series (`O(q^n)` geometric
convergence) to a **closed-form Banach Gauss–Newton / Newton–Kantorovich nonlinear solver** with
provable **doubly-exponential `O(q^{2^n - 1})` quadratic convergence**, optimal linear `O(δ)` noisy
stability, hybrid Inverse-Born warm-start acceleration, concrete 3D outgoing Helmholtz & all-`d ≥ 1`
Riesz–Helmholtz instantiations, and a unified synthesis with purely real-`S^{d-1}`
arbitrary-contrast logarithmic stability (`Step 12`) and Mandache optimality (`Steps 8 & 11`).

## Main Results

1. **Closed-Form Banach Gauss–Newton Operator & Quadratic Convergence (`Section 1`):**
   - `forwardMapDerivLeftInv`: explicit closed-form Neumann left inverse
     `J_inv(η) = (1 + K (DΦ(η) - K₁))⁻¹ ∘ K` with `J_inv(η) ∘ DΦ(η) = id` and
     `‖J_inv(η)‖ ≤ ‖K‖ / (1 - ‖K‖ ‖DΦ(η) - K₁‖)`.
   - `lsGaussNewtonStep` & `lsGaussNewtonIter`: closed-form nonlinear Gauss–Newton iteration
     `η_{n+1} = η_n - J_inv(η_n) (Φ(η_n) - ϕ)`.
   - `lsGaussNewtonStep_sub_exact_eq` & `norm_lsGaussNewtonStep_sub_le`: exact quadratic residual
     identity & explicit one-step bound `‖GN(η) - η_*‖ ≤ Q ‖η - η_*‖² + L_inv δ`.
   - `norm_lsGaussNewtonIter_clean_quadratic_le` & `tendsto_lsGaussNewtonIter_clean`: exact
     basin-invariant **doubly-exponential quadratic convergence**
     `‖η_n - η_*‖ ≤ ‖η₀ - η_*‖ * (Q ‖η₀ - η_*‖)^{2^n - 1} → 0`!
   - `norm_lsGaussNewtonIter_noisy_le`: noisy basin invariance and convergence to the **optimal
     linear noise floor** `‖η_n - η_*‖ ≤ (1 / 2)^n ‖η₀ - η_*‖ + 2 L_inv δ`.
   - `exists_gaussNewton_basin_radius`: explicit strictly positive basin radius `R_b > 0` on every
     Banach Lippmann–Schwinger system with left-invertible first Born operator.
2. **Concrete 3D Helmholtz & All-`d ≥ 1` Riesz–Helmholtz Quadratic Solvers (`Section 2`):**
   - `multiAngle_helmholtz3D_gaussNewton_quadratic_convergence` &
     `multiAngle_rieszND_gaussNewton_quadratic_convergence`.
3. **Hybrid Inverse-Born Warm-Start Acceleration & Global Real-Sphere Synthesis (`Section 3`):**
   - `invBorn_warmStart_gaussNewton_quadratic_refinement`: initializing Gauss–Newton from the
     `N`-term Inverse Born partial sum accelerates `O(ρ^{N+1})` error into
     `O((Q B ρ^{N+1})^{2^m - 1})`.
   - `gaussNewton_and_global_realSphere_tomography_capstone_ND`: flagship all-`d ≥ 3` capstone
     uniting quadratic Gauss–Newton super-resolution, arbitrary-contrast real-`S^{d-1}` logarithmic
     stability (`Step 12`), and sharp Mandache / condition-number lower bounds (`Steps 8 & 11`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND

open Filter Topology Metric Set MeasureTheory FourierTransform
open scoped ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND

/-! ### Section 1: Closed-Form Banach Gauss–Newton Operator & Quadratic Convergence -/

section AbstractBanachGaussNewton

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Closed-Form Neumann Left Inverse of the Nonlinear Fréchet Jacobian `DΦ(η)`:**
`J_inv(η) := (1 + K ∘ (DΦ(η) - K₁))⁻¹ ∘ K`. -/
def forwardMapDerivLeftInv (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) (η : E) :
    F →L[𝕜] E :=
  (Ring.inverse (1 + K.comp (forwardMapDeriv S η - S.firstBorn))).comp K

/-- **Closed-Form Nonlinear Gauss–Newton / Newton–Kantorovich Update Map:**
`GN(ϕ, η) := η - J_inv(η) (Φ(η) - ϕ)`. -/
def lsGaussNewtonStep (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) (ϕ : F) (η : E) : E :=
  η - forwardMapDerivLeftInv S K η (S.forwardMap η - ϕ)

/-- **Closed-Form Nonlinear Gauss–Newton Iteration:**
`η_0 = η₀`, `η_{n+1} = lsGaussNewtonStep S K ϕ η_n`. -/
def lsGaussNewtonIter (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) (ϕ : F) (η₀ : E) :
    ℕ → E
  | 0 => η₀
  | n + 1 => lsGaussNewtonStep S K ϕ (lsGaussNewtonIter S K ϕ η₀ n)

@[simp] theorem lsGaussNewtonIter_zero (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (ϕ : F) (η₀ : E) : lsGaussNewtonIter S K ϕ η₀ 0 = η₀ := rfl

@[simp] theorem lsGaussNewtonIter_succ (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (ϕ : F) (η₀ : E) (n : ℕ) :
    lsGaussNewtonIter S K ϕ η₀ (n + 1) =
      lsGaussNewtonStep S K ϕ (lsGaussNewtonIter S K ϕ η₀ n) := rfl

/-- Exact left-inverse identity `J_inv(η) ∘ DΦ(η) = id` whenever `‖K‖ * ‖DΦ(η) - K₁‖ < 1`. -/
theorem forwardMapDerivLeftInv_comp_forwardMapDeriv [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {η : E}
    (hpert : ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ < 1) :
    (forwardMapDerivLeftInv S K η).comp (forwardMapDeriv S η) = ContinuousLinearMap.id 𝕜 E := by
  set A : E →L[𝕜] E := -(K.comp (forwardMapDeriv S η - S.firstBorn))
  have hA_le : ‖A‖ ≤ ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ := by
    have hneg : ‖A‖ ≤ ‖K.comp (forwardMapDeriv S η - S.firstBorn)‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
        change ‖-((K.comp (forwardMapDeriv S η - S.firstBorn)) x)‖ ≤ _
        rw [norm_neg]
        exact (K.comp (forwardMapDeriv S η - S.firstBorn)).le_opNorm x
    exact hneg.trans (ContinuousLinearMap.opNorm_comp_le _ _)
  have hA_lt1 : ‖A‖ < 1 := hA_le.trans_lt hpert
  have h1mA_eq : (1 : E →L[𝕜] E) - A = 1 + K.comp (forwardMapDeriv S η - S.firstBorn) := by
    dsimp only [A]; abel
  have hunit : IsUnit (1 + K.comp (forwardMapDeriv S η - S.firstBorn)) := by
    rw [← h1mA_eq]
    exact (Units.oneSub A hA_lt1).isUnit
  have hR_mul : Ring.inverse (1 + K.comp (forwardMapDeriv S η - S.firstBorn)) *
      (1 + K.comp (forwardMapDeriv S η - S.firstBorn)) = 1 :=
    Ring.inverse_mul_cancel _ hunit
  have h1p_eq : (1 : E →L[𝕜] E) + K.comp (forwardMapDeriv S η - S.firstBorn) =
      K.comp (forwardMapDeriv S η) := by
    ext x
    change x + K ((forwardMapDeriv S η - S.firstBorn) x) = K (forwardMapDeriv S η x)
    rw [sub_apply, map_sub, hleft x]
    abel
  unfold forwardMapDerivLeftInv
  rw [ContinuousLinearMap.comp_assoc, ← h1p_eq]
  exact hR_mul

theorem forwardMapDerivLeftInv_apply_forwardMapDeriv [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {η : E}
    (hpert : ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ < 1) (h : E) :
    forwardMapDerivLeftInv S K η (forwardMapDeriv S η h) = h := by
  have heq := forwardMapDerivLeftInv_comp_forwardMapDeriv S K hleft hpert
  exact DFunLike.congr_fun heq h

/-- Explicit Neumann operator-norm bound on `J_inv(η)`:
`‖J_inv(η)‖ ≤ ‖K‖ / (1 - ‖K‖ * ‖DΦ(η) - K₁‖)`. -/
theorem norm_forwardMapDerivLeftInv_le [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) {η : E}
    (hpert : ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ < 1) :
    ‖forwardMapDerivLeftInv S K η‖ ≤
      ‖K‖ / (1 - ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖) := by
  set A : E →L[𝕜] E := -(K.comp (forwardMapDeriv S η - S.firstBorn))
  have hA_le : ‖A‖ ≤ ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ := by
    have hneg : ‖A‖ ≤ ‖K.comp (forwardMapDeriv S η - S.firstBorn)‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
        change ‖-((K.comp (forwardMapDeriv S η - S.firstBorn)) x)‖ ≤ _
        rw [norm_neg]
        exact (K.comp (forwardMapDeriv S η - S.firstBorn)).le_opNorm x
    exact hneg.trans (ContinuousLinearMap.opNorm_comp_le _ _)
  have hA_lt1 : ‖A‖ < 1 := hA_le.trans_lt hpert
  have h1mA_eq : (1 : E →L[𝕜] E) - A = 1 + K.comp (forwardMapDeriv S η - S.firstBorn) := by
    dsimp only [A]; abel
  set R : E →L[𝕜] E := Ring.inverse (1 + K.comp (forwardMapDeriv S η - S.firstBorn))
  have hpow : ∀ n : ℕ, ‖A ^ n‖ ≤ ‖A‖ ^ n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have hgeom : Summable (fun n : ℕ => ‖A‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg _) hA_lt1
  have hnorm_sum : Summable (fun n : ℕ => ‖A ^ n‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hpow
  have hR_tsum : R = ∑' n : ℕ, A ^ n := by
    dsimp only [R]; rw [← h1mA_eq, NormedRing.inverse_one_sub A hA_lt1]; rfl
  have hR_le : ‖R‖ ≤ (1 - ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖)⁻¹ := by
    have h1 : ‖R‖ ≤ (1 - ‖A‖)⁻¹ := by
      rw [hR_tsum]
      calc ‖∑' n : ℕ, A ^ n‖
          ≤ ∑' n : ℕ, ‖A ^ n‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' n : ℕ, ‖A‖ ^ n := hnorm_sum.tsum_le_tsum hpow hgeom
        _ = (1 - ‖A‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg _) hA_lt1
    exact h1.trans (inv_anti₀ (sub_pos.mpr hpert) (by linarith))
  unfold forwardMapDerivLeftInv
  calc ‖R.comp K‖
      ≤ ‖R‖ * ‖K‖ := ContinuousLinearMap.opNorm_comp_le R K
    _ ≤ (1 - ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖)⁻¹ * ‖K‖ :=
        mul_le_mul_of_nonneg_right hR_le (norm_nonneg K)
    _ = ‖K‖ / (1 - ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖) := by ring

/-- **Exact One-Step Gauss–Newton Quadratic Residual Identity:**
for any target contrast `η_*` and any (clean or noisy) measurement `ϕ`:
`GN(ϕ, η) - η_* = J_inv(η) (Φ(η_*) - Φ(η) - DΦ(η)[η_* - η]) + J_inv(η) (ϕ - Φ(η_*))`. -/
theorem lsGaussNewtonStep_sub_exact_eq [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {η : E}
    (hpert : ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ < 1) (η_star : E) (ϕ : F) :
    lsGaussNewtonStep S K ϕ η - η_star =
      forwardMapDerivLeftInv S K η
          (S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η)) +
        forwardMapDerivLeftInv S K η (ϕ - S.forwardMap η_star) := by
  have hid := forwardMapDerivLeftInv_apply_forwardMapDeriv S K hleft hpert (η_star - η)
  unfold lsGaussNewtonStep
  rw [← map_add]
  have hdata : (S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η)) +
      (ϕ - S.forwardMap η_star) =
      -(S.forwardMap η - ϕ) - forwardMapDeriv S η (η_star - η) := by abel
  conv_rhs => rw [hdata, map_sub, map_neg, hid]
  abel

/-- **Explicit One-Step Quadratic + Linear-Noise Error Contraction:**
if `‖S.G‖ * ‖η‖ ≤ θ < 1`, `‖S.G‖ * ‖η_*‖ ≤ θ`, `‖K‖ * ‖DΦ(η) - K₁‖ ≤ β < 1`, and
`‖ϕ - S.forwardMap η_*‖ ≤ δ`, then:
`‖GN(ϕ, η) - η_*‖ ≤ (‖K‖ / (1 - β)) * (‖S.M‖ ‖S.G‖ ‖S.u₀‖ / (1 - θ)³) * ‖η - η_*‖²`
`  + (‖K‖ / (1 - β)) * δ`. -/
theorem norm_lsGaussNewtonStep_sub_le [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {η η_star : E} {ϕ : F} {θ β δ : ℝ}
    (hθ1 : θ < 1) (hβ1 : β < 1)
    (hηθ : ‖S.G‖ * ‖η‖ ≤ θ) (hstarθ : ‖S.G‖ * ‖η_star‖ ≤ θ)
    (hpertβ : ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ ≤ β)
    (hnoise : ‖ϕ - S.forwardMap η_star‖ ≤ δ) :
    let L_inv := ‖K‖ / (1 - β)
    let Q := L_inv * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3)
    ‖lsGaussNewtonStep S K ϕ η - η_star‖ ≤ Q * ‖η - η_star‖ ^ 2 + L_inv * δ := by
  intro L_inv Q
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hη : ‖S.G‖ * ‖η‖ < 1 := hηθ.trans_lt hθ1
  have hstar : ‖S.G‖ * ‖η_star‖ < 1 := hstarθ.trans_lt hθ1
  have hpert : ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ < 1 := hpertβ.trans_lt hβ1
  have hJ_le : ‖forwardMapDerivLeftInv S K η‖ ≤ L_inv := by
    have h1 := norm_forwardMapDerivLeftInv_le S K hpert
    exact h1.trans (div_le_div_of_nonneg_left (norm_nonneg K) h1β (by linarith))
  have hrem : ‖S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η)‖ ≤
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3 * ‖η - η_star‖ ^ 2 := by
    have hadd : η + (η_star - η) = η_star := by abel
    have ht := norm_forwardMap_taylor_remainder_le S hη (by rwa [hadd])
    rw [hadd] at ht
    have hnorm_sym : ‖η_star - η‖ = ‖η - η_star‖ := norm_sub_rev η_star η
    rw [hnorm_sym] at ht
    have hden_ge : (1 - θ) ^ 3 ≤ (1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η_star‖) := by
      have h1 : 1 - θ ≤ 1 - ‖S.G‖ * ‖η‖ := by linarith
      have h2 : 1 - θ ≤ 1 - ‖S.G‖ * ‖η_star‖ := by linarith
      have hsq : (1 - θ) ^ 2 ≤ (1 - ‖S.G‖ * ‖η‖) ^ 2 := pow_le_pow_left₀ h1θ.le h1 2
      calc (1 - θ) ^ 3 = (1 - θ) ^ 2 * (1 - θ) := by ring
        _ ≤ (1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η_star‖) :=
            mul_le_mul hsq h2 h1θ.le (by positivity)
    have hfrac : ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η_star‖)) ≤
        ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    exact ht.trans (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _))
  rw [lsGaussNewtonStep_sub_exact_eq S K hleft hpert η_star ϕ]
  have ht1 : ‖forwardMapDerivLeftInv S K η
      (S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η))‖ ≤
      Q * ‖η - η_star‖ ^ 2 := by
    calc ‖forwardMapDerivLeftInv S K η
            (S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η))‖
        ≤ ‖forwardMapDerivLeftInv S K η‖ *
            ‖S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η)‖ :=
          (forwardMapDerivLeftInv S K η).le_opNorm _
      _ ≤ L_inv * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3 * ‖η - η_star‖ ^ 2) :=
          mul_le_mul hJ_le hrem (norm_nonneg _) (by positivity)
      _ = Q * ‖η - η_star‖ ^ 2 := by dsimp only [Q]; ring
  have ht2 : ‖forwardMapDerivLeftInv S K η (ϕ - S.forwardMap η_star)‖ ≤ L_inv * δ :=
    ((forwardMapDerivLeftInv S K η).le_opNorm _).trans
      (mul_le_mul hJ_le hnoise (norm_nonneg _) (by positivity))
  exact (norm_add_le _ _).trans (add_le_add ht1 ht2)

/-- Uniform Jacobian perturbation bound `‖K‖ * ‖DΦ(η) - K₁‖ ≤ β(R_b)` on any closed ball
`‖η‖ ≤ R_b` inside `{‖S.G‖ * R_b < 1}`. -/
theorem norm_K_mul_forwardMapDeriv_sub_firstBorn_le_of_ball [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) {R_b : ℝ}
    (hθ : ‖S.G‖ * R_b < 1) {η : E} (hηR : ‖η‖ ≤ R_b) :
    ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ ≤
      ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * R_b) ^ 2) := by
  have hRb_nn : 0 ≤ R_b := (norm_nonneg η).trans hηR
  have h1R : 0 < 1 - ‖S.G‖ * R_b := sub_pos.mpr hθ
  have hGη_le : ‖S.G‖ * ‖η‖ ≤ ‖S.G‖ * R_b := mul_le_mul_of_nonneg_left hηR (norm_nonneg S.G)
  have hGη : ‖S.G‖ * ‖η‖ < 1 := hGη_le.trans_lt hθ
  have hsub := norm_forwardMapDeriv_sub_firstBorn_le S hGη
  have hnum : ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ * (2 - ‖S.G‖ * ‖η‖) ≤
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 := by
    have h2 : 2 - ‖S.G‖ * ‖η‖ ≤ 2 := by linarith [mul_nonneg (norm_nonneg S.G) (norm_nonneg η)]
    have h2nn : 0 ≤ 2 - ‖S.G‖ * ‖η‖ := by linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left hηR (by positivity)) h2 h2nn (by positivity)
  have hden : (1 - ‖S.G‖ * R_b) ^ 2 ≤ (1 - ‖S.G‖ * ‖η‖) ^ 2 :=
    pow_le_pow_left₀ h1R.le (by linarith) 2
  have hfrac : ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ * (2 - ‖S.G‖ * ‖η‖) / (1 - ‖S.G‖ * ‖η‖) ^ 2 ≤
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * R_b) ^ 2 := by
    calc ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ * (2 - ‖S.G‖ * ‖η‖) / (1 - ‖S.G‖ * ‖η‖) ^ 2
        ≤ ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * ‖η‖) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * R_b) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  exact mul_le_mul_of_nonneg_left (hsub.trans hfrac) (norm_nonneg K)

/-- **DOUBLY-EXPONENTIAL `O(q^{2^n - 1})` QUADRATIC CONVERGENCE OF CLOSED-FORM BANACH
GAUSS–NEWTON (Clean Data):**
on any ball `R_b` where `θ = ‖S.G‖ * R_b < 1` and `β = 2 ‖K‖ ‖S.M‖ ‖S.G‖ ‖S.u₀‖ R_b / (1 - θ)² < 1`,
for ANY target `η_*` and initial guess `η₀` with `‖η_*‖ + ‖η₀ - η_*‖ ≤ R_b` and
`q := Q * ‖η₀ - η_*‖ < 1`, every Gauss–Newton iterate stays inside the closed ball `‖η_n‖ ≤ R_b`
and satisfies the exact doubly-exponential quadratic convergence law:
`‖η_n - η_*‖ ≤ ‖η₀ - η_*‖ * (Q * ‖η₀ - η_*‖) ^ (2 ^ n - 1)`. -/
theorem norm_lsGaussNewtonIter_clean_quadratic_le [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {R_b : ℝ} (hθ : ‖S.G‖ * R_b < 1)
    (hβ : ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * R_b) ^ 2) < 1)
    {η_star η₀ : E} (hball : ‖η_star‖ + ‖η₀ - η_star‖ ≤ R_b)
    (hq :
      let θ := ‖S.G‖ * R_b
      let β := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ) ^ 2)
      let Q := (‖K‖ / (1 - β)) * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3)
      Q * ‖η₀ - η_star‖ < 1) (n : ℕ) :
    let θ := ‖S.G‖ * R_b
    let β := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ) ^ 2)
    let Q := (‖K‖ / (1 - β)) * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3)
    ‖lsGaussNewtonIter S K (S.forwardMap η_star) η₀ n - η_star‖ ≤
      ‖η₀ - η_star‖ * (Q * ‖η₀ - η_star‖) ^ (2 ^ n - 1) ∧
    ‖lsGaussNewtonIter S K (S.forwardMap η_star) η₀ n‖ ≤ R_b := by
  intro θ β Q
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  set e₀ : ℝ := ‖η₀ - η_star‖
  set q : ℝ := Q * e₀
  have hq_nn : 0 ≤ q := mul_nonneg hQ_nn (norm_nonneg _)
  have hstarR : ‖η_star‖ ≤ R_b := by linarith [norm_nonneg (η₀ - η_star)]
  induction n with
  | zero =>
    simp only [lsGaussNewtonIter_zero, pow_zero, tsub_self, mul_one]
    have htri : ‖η₀‖ ≤ ‖η_star‖ + ‖η₀ - η_star‖ := by
      have : η₀ = η_star + (η₀ - η_star) := by abel
      calc ‖η₀‖ = ‖η_star + (η₀ - η_star)‖ := by rw [← this]
        _ ≤ ‖η_star‖ + ‖η₀ - η_star‖ := norm_add_le _ _
    exact ⟨le_rfl, htri.trans hball⟩
  | succ k ih =>
    rcases ih with ⟨ih_err, ih_ball⟩
    set η_k := lsGaussNewtonIter S K (S.forwardMap η_star) η₀ k
    have hpert_k : ‖K‖ * ‖forwardMapDeriv S η_k - S.firstBorn‖ ≤ β :=
      norm_K_mul_forwardMapDeriv_sub_firstBorn_le_of_ball S K hθ ih_ball
    have hstep := norm_lsGaussNewtonStep_sub_le S K hleft hθ hβ
      (mul_le_mul_of_nonneg_left ih_ball (norm_nonneg S.G))
      (mul_le_mul_of_nonneg_left hstarR (norm_nonneg S.G))
      hpert_k (by rw [sub_self, norm_zero] : ‖S.forwardMap η_star - S.forwardMap η_star‖ ≤ 0)
    dsimp only at hstep
    rw [mul_zero, add_zero] at hstep
    have hexp_eq : 1 + 2 * (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      rw [pow_succ]
      omega
    have herr_succ : ‖lsGaussNewtonIter S K (S.forwardMap η_star) η₀ (k + 1) - η_star‖ ≤
        e₀ * q ^ (2 ^ (k + 1) - 1) := by
      calc ‖lsGaussNewtonStep S K (S.forwardMap η_star) η_k - η_star‖
          ≤ Q * ‖η_k - η_star‖ ^ 2 := hstep
        _ ≤ Q * (e₀ * q ^ (2 ^ k - 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ih_err 2) hQ_nn
        _ = e₀ * (q ^ 1 * q ^ (2 * (2 ^ k - 1))) := by
            dsimp only [q]
            rw [mul_pow, ← pow_mul, mul_comm (2 ^ k - 1) 2, pow_one]
            ring
        _ = e₀ * q ^ (1 + 2 * (2 ^ k - 1)) := by rw [← pow_add]
        _ = e₀ * q ^ (2 ^ (k + 1) - 1) := by rw [hexp_eq]
    have hq_pow_le1 : q ^ (2 ^ (k + 1) - 1) ≤ 1 := pow_le_one₀ hq_nn hq.le
    have herr_le_e0 : ‖lsGaussNewtonIter S K (S.forwardMap η_star) η₀ (k + 1) - η_star‖ ≤ e₀ :=
      herr_succ.trans (by nlinarith [norm_nonneg (η₀ - η_star)])
    have hball_succ : ‖lsGaussNewtonIter S K (S.forwardMap η_star) η₀ (k + 1)‖ ≤ R_b := by
      have htri : ‖lsGaussNewtonIter S K (S.forwardMap η_star) η₀ (k + 1)‖ ≤
          ‖η_star‖ + ‖lsGaussNewtonIter S K (S.forwardMap η_star) η₀ (k + 1) - η_star‖ := by
        have hdecomp : lsGaussNewtonIter S K (S.forwardMap η_star) η₀ (k + 1) =
            η_star + (lsGaussNewtonIter S K (S.forwardMap η_star) η₀ (k + 1) - η_star) := by abel
        calc ‖lsGaussNewtonIter S K (S.forwardMap η_star) η₀ (k + 1)‖
            = ‖η_star + (lsGaussNewtonIter S K (S.forwardMap η_star) η₀ (k + 1) - η_star)‖ := by
                rw [← hdecomp]
          _ ≤ ‖η_star‖ + ‖lsGaussNewtonIter S K (S.forwardMap η_star) η₀ (k + 1) - η_star‖ :=
                norm_add_le _ _
      linarith
    exact ⟨herr_succ, hball_succ⟩

/-- **Asymptotic Exact Recovery by Closed-Form Banach Gauss–Newton:**
`lsGaussNewtonIter S K (S.forwardMap η_star) η₀ n → η_star` as `n → ∞`. -/
theorem tendsto_lsGaussNewtonIter_clean [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {R_b : ℝ} (hθ : ‖S.G‖ * R_b < 1)
    (hβ : ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * R_b) ^ 2) < 1)
    {η_star η₀ : E} (hball : ‖η_star‖ + ‖η₀ - η_star‖ ≤ R_b)
    (hq :
      let θ := ‖S.G‖ * R_b
      let β := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ) ^ 2)
      let Q := (‖K‖ / (1 - β)) * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3)
      Q * ‖η₀ - η_star‖ < 1) :
    Tendsto (lsGaussNewtonIter S K (S.forwardMap η_star) η₀) atTop (𝓝 η_star) := by
  set θ := ‖S.G‖ * R_b
  set β := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ) ^ 2)
  set Q := (‖K‖ / (1 - β)) * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3)
  set q := Q * ‖η₀ - η_star‖
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hq_nn : 0 ≤ q := by dsimp only [q, Q]; positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => ‖η₀ - η_star‖ * q ^ n)
    (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · have hbound := (norm_lsGaussNewtonIter_clean_quadratic_le S K hleft hθ hβ hball hq n).1
    have hle_n : n ≤ 2 ^ n - 1 := by
      have hpow : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
      omega
    have hpow_le : q ^ (2 ^ n - 1) ≤ q ^ n := pow_le_pow_of_le_one hq_nn hq.le hle_n
    exact hbound.trans (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _))
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq).const_mul ‖η₀ - η_star‖

/-- **Noisy Closed-Form Banach Gauss–Newton Convergence to Optimal Linear `O(δ)` Floor:**
if `‖η_*‖ + ρ₀ ≤ R_b`, `‖η₀ - η_*‖ ≤ ρ₀`, `Q * ρ₀ ≤ 1 / 2`, `2 * L_inv * δ ≤ ρ₀`, and
`‖ϕ_δ - S.forwardMap η_*‖ ≤ δ`, then for EVERY `n : ℕ`:
`‖η_n - η_*‖ ≤ (1 / 2) ^ n * ‖η₀ - η_*‖ + 2 * L_inv * δ` and `‖η_n‖ ≤ R_b`! -/
theorem norm_lsGaussNewtonIter_noisy_le [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {R_b : ℝ} (hθ : ‖S.G‖ * R_b < 1)
    (hβ : ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * R_b) ^ 2) < 1)
    {η_star η₀ : E} {ϕ_δ : F} {ρ₀ δ : ℝ} (hδ : 0 ≤ δ)
    (hball : ‖η_star‖ + ρ₀ ≤ R_b) (hinit : ‖η₀ - η_star‖ ≤ ρ₀)
    (hQρ :
      let θ := ‖S.G‖ * R_b
      let β := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ) ^ 2)
      let Q := (‖K‖ / (1 - β)) * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3)
      Q * ρ₀ ≤ 1 / 2)
    (hnoise_basin :
      let θ := ‖S.G‖ * R_b
      let β := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ) ^ 2)
      let L_inv := ‖K‖ / (1 - β)
      2 * L_inv * δ ≤ ρ₀)
    (hnoise : ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ) (n : ℕ) :
    let θ := ‖S.G‖ * R_b
    let β := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ) ^ 2)
    let L_inv := ‖K‖ / (1 - β)
    ‖lsGaussNewtonIter S K ϕ_δ η₀ n - η_star‖ ≤ (1 / 2 : ℝ) ^ n * ‖η₀ - η_star‖ + 2 * L_inv * δ ∧
    ‖lsGaussNewtonIter S K ϕ_δ η₀ n - η_star‖ ≤ ρ₀ ∧
    ‖lsGaussNewtonIter S K ϕ_δ η₀ n‖ ≤ R_b := by
  intro θ β L_inv
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hL_nn : 0 ≤ L_inv := by dsimp only [L_inv]; positivity
  set Q := L_inv * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3)
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  have hρ₀_nn : 0 ≤ ρ₀ := (norm_nonneg (η₀ - η_star)).trans hinit
  have hstarR : ‖η_star‖ ≤ R_b := by linarith
  induction n with
  | zero =>
    simp only [lsGaussNewtonIter_zero, pow_zero, one_mul]
    have htri : ‖η₀‖ ≤ ‖η_star‖ + ‖η₀ - η_star‖ := by
      have : η₀ = η_star + (η₀ - η_star) := by abel
      calc ‖η₀‖ = ‖η_star + (η₀ - η_star)‖ := by rw [← this]
        _ ≤ ‖η_star‖ + ‖η₀ - η_star‖ := norm_add_le _ _
    exact ⟨by linarith [mul_nonneg hL_nn hδ], hinit, by linarith⟩
  | succ k ih =>
    rcases ih with ⟨ih_rate, ih_ρ, ih_ball⟩
    set η_k := lsGaussNewtonIter S K ϕ_δ η₀ k
    have hpert_k : ‖K‖ * ‖forwardMapDeriv S η_k - S.firstBorn‖ ≤ β :=
      norm_K_mul_forwardMapDeriv_sub_firstBorn_le_of_ball S K hθ ih_ball
    have hstep := norm_lsGaussNewtonStep_sub_le S K hleft hθ hβ
      (mul_le_mul_of_nonneg_left ih_ball (norm_nonneg S.G))
      (mul_le_mul_of_nonneg_left hstarR (norm_nonneg S.G))
      hpert_k hnoise
    have hquad_le : Q * ‖η_k - η_star‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖η_k - η_star‖ := by
      calc Q * ‖η_k - η_star‖ ^ 2
          = (Q * ‖η_k - η_star‖) * ‖η_k - η_star‖ := by ring
        _ ≤ (Q * ρ₀) * ‖η_k - η_star‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ih_ρ hQ_nn) (norm_nonneg _)
        _ ≤ (1 / 2 : ℝ) * ‖η_k - η_star‖ :=
            mul_le_mul_of_nonneg_right hQρ (norm_nonneg _)
    have hstep_lin : ‖lsGaussNewtonStep S K ϕ_δ η_k - η_star‖ ≤
        (1 / 2 : ℝ) * ‖η_k - η_star‖ + L_inv * δ :=
      hstep.trans (add_le_add hquad_le le_rfl)
    have hrate_succ : ‖lsGaussNewtonIter S K ϕ_δ η₀ (k + 1) - η_star‖ ≤
        (1 / 2 : ℝ) ^ (k + 1) * ‖η₀ - η_star‖ + 2 * L_inv * δ := by
      calc ‖lsGaussNewtonStep S K ϕ_δ η_k - η_star‖
          ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖η₀ - η_star‖ + 2 * L_inv * δ) + L_inv * δ :=
            hstep_lin.trans (add_le_add (mul_le_mul_of_nonneg_left ih_rate (by norm_num)) le_rfl)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖η₀ - η_star‖ + 2 * L_inv * δ := by
            rw [pow_succ']; ring
    have hρ_succ : ‖lsGaussNewtonIter S K ϕ_δ η₀ (k + 1) - η_star‖ ≤ ρ₀ := by
      rw [lsGaussNewtonIter_succ]
      have h1 : (1 / 2 : ℝ) * ‖η_k - η_star‖ ≤ (1 / 2 : ℝ) * ρ₀ :=
        mul_le_mul_of_nonneg_left ih_ρ (by norm_num)
      have hnb : 2 * L_inv * δ ≤ ρ₀ := hnoise_basin
      linarith
    have hball_succ : ‖lsGaussNewtonIter S K ϕ_δ η₀ (k + 1)‖ ≤ R_b := by
      have htri : ‖lsGaussNewtonIter S K ϕ_δ η₀ (k + 1)‖ ≤
          ‖η_star‖ + ‖lsGaussNewtonIter S K ϕ_δ η₀ (k + 1) - η_star‖ := by
        have hdecomp : lsGaussNewtonIter S K ϕ_δ η₀ (k + 1) =
            η_star + (lsGaussNewtonIter S K ϕ_δ η₀ (k + 1) - η_star) := by abel
        calc ‖lsGaussNewtonIter S K ϕ_δ η₀ (k + 1)‖
            = ‖η_star + (lsGaussNewtonIter S K ϕ_δ η₀ (k + 1) - η_star)‖ := by rw [← hdecomp]
          _ ≤ ‖η_star‖ + ‖lsGaussNewtonIter S K ϕ_δ η₀ (k + 1) - η_star‖ := norm_add_le _ _
      linarith
    exact ⟨hrate_succ, hρ_succ, hball_succ⟩

/-- **Existence of an Explicit Non-Vacuous Gauss–Newton Quadratic Basin Radius `R_b > 0`:**
on EVERY Banach `LippmannSchwingerSystem` with bounded left inverse `K`, choosing
`R_b := (2 * (‖S.G‖ + 1) + 32 * (‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ + 1))⁻¹ > 0` satisfies
`θ ≤ 1/2`, `β ≤ 1/2`, AND `Q * R_b ≤ 1/2`! -/
theorem exists_gaussNewton_basin_radius (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) :
    ∃ R_b : ℝ, 0 < R_b ∧
      ‖S.G‖ * R_b ≤ 1 / 2 ∧
      ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * R_b) ^ 2) ≤ 1 / 2 ∧
      ((‖K‖ / (1 - ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * R_b) ^ 2))) *
        (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - ‖S.G‖ * R_b) ^ 3)) * R_b ≤ 1 / 2 := by
  set C_sys : ℝ := ‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖
  have hC_nn : 0 ≤ C_sys := by dsimp only [C_sys]; positivity
  set D : ℝ := 2 * (‖S.G‖ + 1) + 32 * (C_sys + 1)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hθ : ‖S.G‖ * D⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hD_pos]
    dsimp only [D]; linarith
  have h1θ : (1 / 2 : ℝ) ≤ 1 - ‖S.G‖ * D⁻¹ := by linarith
  have hsq : (1 / 4 : ℝ) ≤ (1 - ‖S.G‖ * D⁻¹) ^ 2 := by nlinarith
  have hcube : (1 / 8 : ℝ) ≤ (1 - ‖S.G‖ * D⁻¹) ^ 3 := by nlinarith
  have hCD : C_sys * D⁻¹ ≤ 1 / 32 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hD_pos]
    dsimp only [D]; linarith [norm_nonneg S.G]
  have hβ : ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * D⁻¹ * 2 / (1 - ‖S.G‖ * D⁻¹) ^ 2) ≤ 1 / 2 := by
    have hnum_eq : ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * D⁻¹ * 2 / (1 - ‖S.G‖ * D⁻¹) ^ 2) =
        (2 * C_sys * D⁻¹) / (1 - ‖S.G‖ * D⁻¹) ^ 2 := by
      dsimp only [C_sys]; ring
    rw [hnum_eq, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨D⁻¹, inv_pos.mpr hD_pos, hθ, hβ, ?_⟩
  set d₁ : ℝ := 1 - ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * D⁻¹ * 2 / (1 - ‖S.G‖ * D⁻¹) ^ 2)
  set d₂ : ℝ := (1 - ‖S.G‖ * D⁻¹) ^ 3
  have hd₁ : (1 / 2 : ℝ) ≤ d₁ := by dsimp only [d₁]; linarith
  have hd₂ : (1 / 8 : ℝ) ≤ d₂ := hcube
  have hprod_eq : (‖K‖ / d₁ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / d₂)) * D⁻¹ =
      (C_sys * D⁻¹) / (d₁ * d₂) := by
    rw [div_mul_div_comm, div_mul_eq_mul_div]
    congr 1
    dsimp only [C_sys]; ring
  rw [hprod_eq, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  have hden_ge : (1 / 16 : ℝ) ≤ d₁ * d₂ := by nlinarith
  nlinarith

/-- **Abstract Zero-Initialized Quadratic Gauss–Newton Basin Package:**
for ANY Banach `LippmannSchwingerSystem` with left inverse `K` satisfying `‖K‖ ≤ κ`, yields a
strictly positive basin `R_b > 0` with doubly-exponential `O((1/2)^{2^n - 1})` clean recovery and
optimal linear `O(κ δ)` noisy stability from `η₀ = 0`! -/
theorem exists_gaussNewton_quadratic_from_zero [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {κ : ℝ} (hK_le : ‖K‖ ≤ κ) :
    ∃ R_b : ℝ, 0 < R_b ∧
      (∀ η_star : E, ‖η_star‖ ≤ R_b / 2 →
        (∀ n : ℕ, ‖lsGaussNewtonIter S K (S.forwardMap η_star) 0 n - η_star‖ ≤
          ‖η_star‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
        Tendsto (lsGaussNewtonIter S K (S.forwardMap η_star) 0) atTop (𝓝 η_star)) ∧
      (∀ (η_star : E) (ϕ_δ : F) (δ : ℝ),
        ‖η_star‖ ≤ R_b / 2 → 0 ≤ δ → 4 * κ * δ ≤ R_b / 2 →
        ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ →
        ∀ n : ℕ, ‖lsGaussNewtonIter S K ϕ_δ 0 n - η_star‖ ≤
          (1 / 2 : ℝ) ^ n * ‖η_star‖ + 4 * κ * δ) := by
  obtain ⟨R_b, hRb_pos, hθ_le, hβ_le, hQR_le⟩ := exists_gaussNewton_basin_radius S K
  have hθ : ‖S.G‖ * R_b < 1 := by linarith
  have hβ : ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * R_b) ^ 2) < 1 := by linarith
  set θ_b := ‖S.G‖ * R_b
  set β_b := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ_b) ^ 2)
  set L_inv := ‖K‖ / (1 - β_b)
  set Q := L_inv * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ_b) ^ 3)
  have hQ_nn : 0 ≤ Q := by dsimp only [Q, L_inv]; positivity
  have hL_le : 2 * L_inv ≤ 4 * κ := by
    have h1β : (1 / 2 : ℝ) ≤ 1 - β_b := by linarith
    have hinv : L_inv ≤ 2 * ‖K‖ := by
      dsimp only [L_inv]
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg K]
    linarith
  refine ⟨R_b, hRb_pos, fun η_star hη => ?_, fun η_star ϕ_δ δ hη hδ hδ_bas hnoise n => ?_⟩
  · have h0sub : ‖(0 : E) - η_star‖ = ‖η_star‖ := by rw [zero_sub, norm_neg]
    have hball : ‖η_star‖ + ‖(0 : E) - η_star‖ ≤ R_b := by rw [h0sub]; linarith
    have hq_le : Q * ‖(0 : E) - η_star‖ ≤ 1 / 2 := by
      rw [h0sub]
      calc Q * ‖η_star‖ ≤ Q * R_b := mul_le_mul_of_nonneg_left (by linarith) hQ_nn
        _ ≤ 1 / 2 := hQR_le
    have hq : Q * ‖(0 : E) - η_star‖ < 1 := by linarith
    refine ⟨fun n => ?_, tendsto_lsGaussNewtonIter_clean S K hleft hθ hβ hball hq⟩
    have hclean := (norm_lsGaussNewtonIter_clean_quadratic_le S K hleft hθ hβ hball hq n).1
    have hpow : (Q * ‖(0 : E) - η_star‖) ^ (2 ^ n - 1) ≤ (1 / 2 : ℝ) ^ (2 ^ n - 1) :=
      pow_le_pow_left₀ (mul_nonneg hQ_nn (norm_nonneg _)) hq_le _
    rw [h0sub] at hclean hpow
    exact hclean.trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg _))
  · have h0sub : ‖(0 : E) - η_star‖ = ‖η_star‖ := by rw [zero_sub, norm_neg]
    have hQρ : Q * (R_b / 2) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith : R_b / 2 ≤ R_b) hQ_nn).trans hQR_le
    have hnb : 2 * L_inv * δ ≤ R_b / 2 :=
      (mul_le_mul_of_nonneg_right hL_le hδ).trans hδ_bas
    have hnoisy := (norm_lsGaussNewtonIter_noisy_le S K hleft hθ hβ hδ
      (by linarith : ‖η_star‖ + R_b / 2 ≤ R_b) (by rw [h0sub]; exact hη) hQρ hnb hnoise n).1
    rw [h0sub] at hnoisy
    exact hnoisy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hL_le hδ))

end AbstractBanachGaussNewton

/-! ### Section 2: Concrete 3D Outgoing Helmholtz & All-`d ≥ 1` Riesz–Helmholtz Quadratic Solvers -/

section ConcreteGaussNewtonND

/-- **Concrete 3D Outgoing Multi-Angle Helmholtz Closed-Form Quadratic Gauss–Newton Solver:**
for ANY FUP-regularized 3D scatterer (`‖P_X P_Y‖ ≤ α_fup < 1`), there exists an explicit strictly
positive quadratic basin `R_b > 0` such that EVERY contrast `η_*` with `‖η_*‖ ≤ R_b / 2` is
recovered from `η₀ = 0` by `lsGaussNewtonIter` with doubly-exponential speed `O((1/2)^{2^n - 1})`
on clean data and optimal linear `O(δ)` stability on noisy data! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem multiAngle_helmholtz3D_gaussNewton_quadratic_convergence {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) :
    let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
    let K := multiAnglePapoulisGerchbergCLM hX Y hY (hnorm.trans_lt hα1)
    ∃ R_b : ℝ, 0 < R_b ∧
      -- (1) Clean doubly-exponential O((1/2)^{2^n - 1}) quadratic convergence from η₀ = 0
      (∀ η_star : SupportedL2 X hX, ‖η_star‖ ≤ R_b / 2 →
        (∀ n : ℕ, ‖lsGaussNewtonIter S K (S.forwardMap η_star) 0 n - η_star‖ ≤
          ‖η_star‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
        Tendsto (lsGaussNewtonIter S K (S.forwardMap η_star) 0) atTop (𝓝 η_star)) ∧
      -- (2) Noisy convergence to optimal linear O(δ) floor with explicit FUP constant
      (∀ (η_star : SupportedL2 X hX) (ϕ_δ : ι → L2R 3) (δ : ℝ),
        ‖η_star‖ ≤ R_b / 2 → 0 ≤ δ →
        4 * (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹) * δ ≤ R_b / 2 →
        ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ →
        ∀ n : ℕ, ‖lsGaussNewtonIter S K ϕ_δ 0 n - η_star‖ ≤
          (1 / 2 : ℝ) ^ n * ‖η_star‖ +
            4 * (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹) * δ) :=
  exists_gaussNewton_quadratic_from_zero
    (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub)
    (multiAnglePapoulisGerchbergCLM hX Y hY (hnorm.trans_lt hα1))
    (multiAnglePapoulisGerchbergCLM_leftInverse k θ hX Y hY hR hXsub (hnorm.trans_lt hα1))
    (norm_multiAnglePapoulisGerchbergCLM_le hX Y hY hnorm hα1)

/-- **Concrete All-Dimension (`d ≥ 1`) Multi-Angle Riesz–Helmholtz Closed-Form Quadratic
Gauss–Newton Solver:**
for EVERY dimension `d ≥ 1`, Riesz index `0 < α_r < d / 2`, and FUP-regularized multi-angle
geometry (`‖P_X P_Y‖ ≤ α_fup < 1`), produces an explicit strictly positive quadratic basin `R_b > 0`
with doubly-exponential `O((1/2)^{2^n - 1})` clean convergence and optimal `O(δ)` noisy floor! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem multiAngle_rieszND_gaussNewton_quadratic_convergence {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 1 ≤ d) (k : ι → ℝ) (θ : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r)
    (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) :
    let S := multiAngleRieszNDSystem hd k θ hαr0 hαrd hR hX Y hY hXsub
    let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
    ∃ R_b : ℝ, 0 < R_b ∧
      (∀ η_star : SupportedL2 X hX, ‖η_star‖ ≤ R_b / 2 →
        (∀ n : ℕ, ‖lsGaussNewtonIter S K (S.forwardMap η_star) 0 n - η_star‖ ≤
          ‖η_star‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
        Tendsto (lsGaussNewtonIter S K (S.forwardMap η_star) 0) atTop (𝓝 η_star)) ∧
      (∀ (η_star : SupportedL2 X hX) (ϕ_δ : ι → L2R d) (δ : ℝ),
        ‖η_star‖ ≤ R_b / 2 → 0 ≤ δ →
        4 * (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹) * δ ≤ R_b / 2 →
        ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ →
        ∀ n : ℕ, ‖lsGaussNewtonIter S K ϕ_δ 0 n - η_star‖ ≤
          (1 / 2 : ℝ) ^ n * ‖η_star‖ +
            4 * (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹) * δ) :=
  exists_gaussNewton_quadratic_from_zero
    (multiAngleRieszNDSystem hd k θ hαr0 hαrd hR hX Y hY hXsub)
    (multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1))
    (multiAnglePapoulisGerchbergCLMND_leftInverse hd k θ hαr0 hαrd hR hX Y hY hXsub
      (hnorm.trans_lt hα1))
    (norm_multiAnglePapoulisGerchbergCLMND_le hX Y hY hnorm hα1)

end ConcreteGaussNewtonND

/-! ### Section 3: Hybrid Inverse-Born Warm-Start Acceleration & Global Real-Sphere Synthesis -/

section HybridWarmStartAndSynthesisND

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Hybrid Closed-Form Inverse-Born Warm-Start → Doubly-Exponential Gauss–Newton Refinement:**
initializing `lsGaussNewtonIter` from the `N`-term Inverse Born partial sum
`η₀ := invBornPartialSum S K (S.forwardMap η_*) N` (which has geometric truncation error
`≤ B * ρ^{N+1}`) accelerates convergence to **`B * ρ^{N+1} * (Q * B * ρ^{N+1})^{2^m - 1}`**
after only `m` Gauss–Newton steps! -/
theorem invBorn_warmStart_gaussNewton_quadratic_refinement [CompleteSpace E] [CompleteSpace U]
    [CompleteSpace F] (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {R_b ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hθ : ‖S.G‖ * R_b < 1)
    (hβ : ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * R_b) ^ 2) < 1)
    {η_star : E}
    (hη_ibs : ‖S.G‖ * ‖η_star‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) / 2)
    (hϕ_ibs : ‖S.G‖ * ‖K (S.forwardMap η_star)‖ <
      ρ * sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖))
    (N : ℕ)
    (hball :
      let B := ∑' n : ℕ, ‖S.invBornTerm K (((ρ⁻¹ : ℝ) : 𝕜) • S.forwardMap η_star) n‖
      ‖η_star‖ + ρ ^ (N + 1) * B ≤ R_b)
    (hq :
      let θ := ‖S.G‖ * R_b
      let β := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ) ^ 2)
      let Q := (‖K‖ / (1 - β)) * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3)
      let B := ∑' n : ℕ, ‖S.invBornTerm K (((ρ⁻¹ : ℝ) : 𝕜) • S.forwardMap η_star) n‖
      Q * (ρ ^ (N + 1) * B) < 1) (m : ℕ) :
    let θ := ‖S.G‖ * R_b
    let β := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ) ^ 2)
    let Q := (‖K‖ / (1 - β)) * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3)
    let B := ∑' n : ℕ, ‖S.invBornTerm K (((ρ⁻¹ : ℝ) : 𝕜) • S.forwardMap η_star) n‖
    let η₀ := invBornPartialSum S K (S.forwardMap η_star) N
    ‖lsGaussNewtonIter S K (S.forwardMap η_star) η₀ m - η_star‖ ≤
      (ρ ^ (N + 1) * B) * (Q * (ρ ^ (N + 1) * B)) ^ (2 ^ m - 1) := by
  intro θ β Q B η₀
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  have hB_nn : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
  have hrec : S.invBornSum K (S.forwardMap η_star) = η_star :=
    (S.inverseBornSeries_recovers_of_contrast_bound K hleft hη_ibs).tsum_eq
  have hinit_err : ‖η₀ - η_star‖ ≤ ρ ^ (N + 1) * B := by
    have hpart := S.norm_invBornSum_sub_partial_le K hρ0 hρ1 hϕ_ibs N
    rw [hrec] at hpart
    rw [norm_sub_rev]
    exact hpart
  have hball_init : ‖η_star‖ + ‖η₀ - η_star‖ ≤ R_b := by linarith
  have hq_init : Q * ‖η₀ - η_star‖ < 1 :=
    (mul_le_mul_of_nonneg_left hinit_err hQ_nn).trans_lt hq
  have hmain := (norm_lsGaussNewtonIter_clean_quadratic_le S K hleft hθ hβ hball_init hq_init m).1
  have hpow_le : (Q * ‖η₀ - η_star‖) ^ (2 ^ m - 1) ≤ (Q * (ρ ^ (N + 1) * B)) ^ (2 ^ m - 1) :=
    pow_le_pow_left₀ (mul_nonneg hQ_nn (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hinit_err hQ_nn) _
  exact hmain.trans (mul_le_mul hinit_err hpow_le (pow_nonneg (mul_nonneg hQ_nn (norm_nonneg _)) _)
    (by positivity))

/-- **TRACK A STEP 13 CAPSTONE — QUADRATIC GAUSS–NEWTON + PURELY REAL-SPHERE ARBITRARY-CONTRAST
LOGARITHMIC STABILITY + SHARP MANDACHE / CONDITION-NUMBER LOWER BOUNDS (`∀ d ≥ 3`):**
Unites across EVERY spatial dimension `d ≥ 3` under standard Lean axioms only:
1. **(Sub-Born FUP Super-Resolution — Doubly-Exponential `O((1/2)^{2^n - 1})` Gauss–Newton &
   Optimal `O(δ)` Noise Floor):** concrete multi-angle `d`-dim Riesz–Helmholtz quadratic solver.
2. **(Arbitrary-Contrast Real-`S^{d-1}` Global Logarithmic Stability — Zero Complex-Angle Data &
   Zero Born Smallness):** constructive `O((log(1/δ))^{-(α / (2α + d))})` stability directly from
   real physical `S^{d-1}` far-field data (`Step 12`), vanishing as `δ → 0⁺`.
3. **(Sharp Lower Bounds — No Hölder Stability & Unbounded Physical Condition Number):**
   Mandache impossibility of any Hölder reconstruction (`Step 8`) and unbounded physical
   `S^{d-1} × S^{d-1}` Born condition number (`Step 11`). -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem gaussNewton_and_global_realSphere_tomography_capstone_ND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r)
    (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (M_η : ℝ) (hM_η : 0 ≤ M_η) {α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ hαr0 hαrd hR hX Y hY hXsub
    let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
    -- (I) Closed-form doubly-exponential Gauss-Newton quadratic solver + optimal O(δ) noise floor
    (∃ R_b : ℝ, 0 < R_b ∧
      (∀ η_star : SupportedL2 X hX, ‖η_star‖ ≤ R_b / 2 →
        (∀ n : ℕ, ‖lsGaussNewtonIter S K (S.forwardMap η_star) 0 n - η_star‖ ≤
          ‖η_star‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
        Tendsto (lsGaussNewtonIter S K (S.forwardMap η_star) 0) atTop (𝓝 η_star)) ∧
      (∀ (η_star : SupportedL2 X hX) (ϕ_δ : ι → L2R d) (δ : ℝ),
        ‖η_star‖ ≤ R_b / 2 → 0 ≤ δ →
        4 * (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹) * δ ≤ R_b / 2 →
        ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ →
        ∀ n : ℕ, ‖lsGaussNewtonIter S K ϕ_δ 0 n - η_star‖ ≤
          (1 / 2 : ℝ) ^ n * ‖η_star‖ +
            4 * (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹) * δ)) ∧
    -- (II) Arbitrary-contrast purely real-S^{d-1} quantitative logarithmic L² stability
    (∀ (η₁ η₂ : LInfRd d X), ‖η₁‖ ≤ M_η → ‖η₂‖ ≤ M_η →
      Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2) volume →
      (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2 ≤ S_H ^ 2) →
      Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2) volume →
      (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2 ≤ S_H ^ 2) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ realSphereLogThresholdND R k L M_η →
        (let c_pw := 164 * R / |k|
         let s := Real.sqrt (Real.log (1 / δ) / (8 * c_pw))
         let ρ := (s / Real.pi) ^ (2 / (2 * α + (d : ℝ)))
         ∀ (hs : 0 < s), ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ, ∀ φ θ : ℝ,
           ‖scatteringAmpRealND k η₁
               (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₁ hs hRL)
               (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ) -
             scatteringAmpRealND k η₂
               (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₂ hs hRL)
               (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ) →
        ‖(memLp_two_contrastExtND hX hR hXsub η₁).toLp (contrastExtND X η₁) -
          (memLp_two_contrastExtND hX hR hXsub η₂).toLp (contrastExtND X η₂)‖ ≤
          realSphereLogStabilityConstND d X R k L M_η α S_H *
            (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))) ∧
    -- (III) Sharp lower bounds: no Hölder reconstruction & unbounded physical condition number
    (∀ (ℛ : (Rd d → Rd d → ℂ) → L2R d) {C γ : ℝ}, 0 ≤ C → 0 < γ →
      ¬ (∀ M : ℝ, max (2 * |k| / Real.pi + 1) 1 ≤ M →
        ∀ δ : ℝ, (∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
            ‖bornFarFieldND k
              (contrastExtND (Metric.closedBall (0 : Rd d) R)
                (modulatedBumpLInfND (by omega : 1 ≤ d) hR α M)) ω θ‖ ≤ δ) →
          max ‖ℛ (bornFarFieldND k 0) - 0‖
              ‖ℛ (bornFarFieldND k 0) -
                modulatedBumpL2ND (by omega : 1 ≤ d) hR α M‖ ≤ C * δ ^ γ)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ η : LInfRd d (Metric.closedBall (0 : Rd d) R),
        0 < ‖contrastExtL2ND isClosed_closedBall.measurableSet hR Subset.rfl η‖ ∧
        ∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
          ‖bornFarFieldND k (contrastExtND (Metric.closedBall (0 : Rd d) R) η) ω θ‖ <
            ε * ‖contrastExtL2ND isClosed_closedBall.measurableSet hR Subset.rfl η‖) := by
  have hgn := multiAngle_rieszND_gaussNewton_quadratic_convergence (by omega : 1 ≤ d) k_v θ
    hαr0 hαrd hR hX Y hY hXsub hnorm hα1
  have hqc := quantitative_real_sphere_continuation_capstone_ND hd hX hR hXsub hk hRL M_η hM_η
    hα hSH
  exact ⟨hgn, hqc.1, hqc.2.2,
    fun ε hε => physical_farField_unbounded_condition_number_ND (by omega : 1 ≤ d) k hR hε⟩

end HybridWarmStartAndSynthesisND

end MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
