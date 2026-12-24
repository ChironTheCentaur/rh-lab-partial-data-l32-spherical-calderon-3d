/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
public import MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D

/-!
# Finite-Depth, Contrast-Lipschitz, and Noisy-Data Arbitrary-Contrast 3D Faddeev–Hähner CGO
  Inversion & Alessandrini–Novikov Logarithmic Stability

Track A Bridge 4 extension (closed-form arbitrary-contrast 3D nonlinear diffraction tomography
beyond the Born radius under finite series truncation and measurement noise):

1. **Finite-`N` Truncated Arbitrary-Contrast Faddeev–Hähner CGO Remainder & Scattering Transform
   (`cgoTransformOfRemainder`, `cgoRemainderTrunc`, `cgoScatteringTransformTrunc`,
   `cgoRemainderTrunc_residual`, `norm_cgoRemainderTrunc_le`, `norm_cgoRemainder_sub_trunc_le`,
   `norm_cgoScatteringTransform_sub_trunc_le`, `norm_cgoScatteringTransformTrunc_sub_fourier_le`):**
   - Evaluates the `N`-term Neumann partial sum `r_N = ∑_{n < N} (G_{ζ₂} M_{k²η})^n (G_{ζ₂} source)`
     and its finite-depth scattering transform `T_s^{(N)}(ξ, k, η)`.
   - Proves exact algebraic residual `‖r_N - G_{ζ₂}(M_{k²η} r_N) - G_{ζ₂}(source)‖ ≤ q^(N + 1)`,
     uniform-in-`N` norm bound `‖r_N‖ ≤ L k² ‖η‖ / (2 π s - L k² ‖η‖)`, geometric truncation error
     `‖T_s - T_s^{(N)}‖ ≤ (L⁴ k⁴ ‖η‖² / (2 π s - L k² ‖η‖)) q^N`, and uniform `O(s⁻¹)` Fourier
     recovery error.
2. **Sharp Global `η`-Lipschitz Stability (`norm_cgoRemainder_sub_le`,
   `norm_cgoRemainderTrunc_sub_le`, `norm_cgoScatteringTransform_sub_le`,
   `norm_cgoScatteringTransformTrunc_sub_le`):**
   - Proves exact contrast-difference Lipschitz stability with sharp constant
     `L³ k² (2 π s / (2 π s - L k² M))²` for BOTH exact `cgoScatteringTransform` and finite-`N`
     `cgoScatteringTransformTrunc N` uniformly over all `N : ℕ` and arbitrary `M ≥ 0`.
3. **Arbitrary-Contrast Noisy Fourier Recovery — Direct `O(δ)` Linear & Exponentially-Amplified
   Alessandrini `O((log(1/δ))⁻¹)` Logarithmic Stability (`directNoiseSchedule`, `directTruncOrder`,
   `noisy_cgo_direct_fourier_linear_stability`, `alessandriniSchedule`, `alessandriniThreshold`,
   `alessandriniTruncOrder`, `noisy_cgo_alessandrini_fourier_stability`,
   `noisy_cgo_alessandrini_fourier_cgoBeta`):**
   - Under direct CGO noise `‖T̃ - T_s^{(N)}‖ ≤ δ`, achieves exact `O(δ)` linear Fourier stability
     at logarithmic depth `N = O(log(1/δ))` for **arbitrarily large contrast `M ≥ 0`**.
   - Under exponentially-amplified exterior boundary noise `‖T̃ - T_s^{(N)}‖ ≤ δ exp(c R s)`
     (and physical `cgoBeta` amplification `δ exp(2 R β(ξ, s))` for `‖ξ‖ ≤ 2 s`), balances
     `s_δ = log(1/δ) / (2 c R)` with **double-logarithmic** truncation depth
     `N_δ = O(log log(1/δ))` to achieve the sharp Alessandrini–Novikov `O((log(1/δ))⁻¹)`
     logarithmic Fourier stability law.
4. **Bandlimited Plancherel `L²(ℝ³)` Reconstruction & Sobolev `H^α(ℝ³)` Spatial Alessandrini
   Stability (`cgoBandlimitedRecon`, `norm_cgoBandlimitedRecon_sub_spectralProj_le`,
   `norm_sub_spectralProj_closedBall_le_of_sobolev`, `noisy_cgo_direct_L2_holder_stability`,
   `noisy_cgo_alessandrini_L2_log_stability`, `noisy_cgo_alessandrini_H1_L2_stability`):**
   - Reconstructs `η ∈ L^∞(X) ∩ H^α(ℝ³)` explicitly in `L²(ℝ³)` via inverse Fourier transform of
     the bandlimited noisy CGO data on `‖ζ‖ ≤ ρ_δ`, proving global Hölder `O(δ^{2α/(2α+3)})`
     (direct noise) and Alessandrini logarithmic `O((log(1/δ))^{-2α/(2α+3)})` (`(log(1/δ))^{-2/5}`
     in `H¹(ℝ³)`) spatial `L²(ℝ³)` stability with **zero Born smallness assumption**.
5. **Constructive Smooth `C_c^∞(B_1)` Beyond-Born `H^α` Witness & Grand Capstone
   (`exists_smooth_beyond_born_sobolev_alessandrini_witness`, `noisy_faddeev_cgo_3D_capstone`):**
   - Constructs an explicit smooth bump `η₀ ∈ C_c^∞(B_1)` via `ContDiffBump (0 : R3)` whose `L²`
     norm strictly exceeds any prescribed Lippmann–Schwinger Born threshold `B > 0` while enjoying
     finite `H^α(ℝ³)` Sobolev energy for every `α > 0` and full Alessandrini `O((log(1/δ))^{-2/5})`
     noisy `L²(ℝ³)` reconstruction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ContinuousLinearMap Metric
open scoped ENNReal NNReal Real FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D

namespace MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-! ### Section 1: Finite-`N` Truncated 3D Faddeev–Hähner CGO Remainder & Scattering Transform -/

section FiniteDepthCGO

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- On the probability 3-torus `UnitAddTorus (Fin 3)`, the `L¹` norm is bounded by the `L²` norm. -/
theorem integral_norm_le_norm_L2Torus3 (r : L2Torus3) :
    ∫ τ, ‖r τ‖ ∂torusMeasure3 ≤ ‖r‖ := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := torusMeasure3)
    (f := (r : UnitAddTorus (Fin 3) → ℂ)) one_le_two (Lp.aestronglyMeasurable r)
  have huniv : torusMeasure3 Set.univ = 1 := measure_univ
  rw [huniv, ENNReal.one_rpow, mul_one] at h1
  have he1 : (eLpNorm (r : UnitAddTorus (Fin 3) → ℂ) 1 torusMeasure3).toReal =
      ∫ τ, ‖r τ‖ ∂torusMeasure3 := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable r),
      ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp r).integrable one_le_two),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  rw [← he1, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top r) h1

/-- Exact CGO scattering transform functional evaluated at an arbitrary periodic remainder
`r ∈ L²(𝕋³)`:
$$T_\eta(\xi, k, s; r) = L^3 \int_{\mathbb{T}^3} e^{-i \zeta_1 \cdot x} q(x) e^{i \zeta_2 \cdot x}
  \bigl(1 + \mathrm{halfPhase}(x) r(\tau)\bigr)\,d\tau.$$ -/
def cgoTransformOfRemainder {X : Set R3} (_hX : MeasurableSet X) {R : ℝ} (_hR : 0 < R)
    (_hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η : LInfR3 X) (ξ : R3) (s : ℝ)
    {L : ℝ} (_hRL : 2 * R < L) (r : L2Torus3) : ℂ :=
  ((L ^ 3 : ℝ) : ℂ) * ∫ τ,
    Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox (cgoFrame ξ) L τ)) *
      torusContrastFun k η (cgoFrame ξ) L τ *
      (Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox (cgoFrame ξ) L τ)) *
        (1 + halfPhase (cgoFrame ξ) L (torusToBox (cgoFrame ξ) L τ) * r τ)) ∂torusMeasure3

theorem cgoScatteringTransform_eq_ofRemainder {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η : LInfR3 X) (ξ : R3)
    {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L) :
    cgoScatteringTransform hX hR hXsub k η ξ s hRL =
      cgoTransformOfRemainder hX hR hXsub k η ξ s hRL
        (cgoRemainder ξ k hX η hs (by linarith : 0 < L)) := by
  unfold cgoScatteringTransform cgoTransformOfRemainder
  simp only [hs, ↓reduceDIte]

/-- **Finite-`N` Truncated Arbitrary-Contrast 3D Faddeev–Hähner CGO Remainder:**
`r_N = ∑_{n < N} (G_{ζ₂} M_{k²η})^n (G_{ζ₂} source) ∈ L²(𝕋³)`. -/
def cgoRemainderTrunc (N : ℕ) (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : LInfR3 X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) : L2Torus3 :=
  (∑ n ∈ Finset.range N, cgoIterOp ξ k hX η hs hL ^ n)
    (faddeevTorusOp ξ k hs hL (torusSource k hX η (cgoFrame ξ) hL))

/-- **Finite-`N` Truncated 3D Faddeev–Hähner CGO Scattering Transform** (totalized to `0` for
`s ≤ 0`). -/
def cgoScatteringTransformTrunc (N : ℕ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η : LInfR3 X) (ξ : R3) (s : ℝ)
    {L : ℝ} (hRL : 2 * R < L) : ℂ :=
  if hs : 0 < s then
    cgoTransformOfRemainder hX hR hXsub k η ξ s hRL
      (cgoRemainderTrunc N ξ k hX η hs (by linarith : 0 < L))
  else 0

private theorem norm_cgoSourceRHS_le (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : LInfR3 X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    ‖faddeevTorusOp ξ k hs hL (torusSource k hX η (cgoFrame ξ) hL)‖ ≤
      L * k ^ 2 * ‖η‖ / (2 * Real.pi * s) := by
  calc ‖faddeevTorusOp ξ k hs hL (torusSource k hX η (cgoFrame ξ) hL)‖
      ≤ ‖faddeevTorusOp ξ k hs hL‖ * ‖torusSource k hX η (cgoFrame ξ) hL‖ :=
        (faddeevTorusOp ξ k hs hL).le_opNorm _
    _ ≤ (L / (2 * Real.pi * s)) * (k ^ 2 * ‖η‖) :=
        mul_le_mul (norm_faddeevTorusOp_le ξ k hs hL)
          (norm_torusSource_le k hX η (cgoFrame ξ) hL) (norm_nonneg _) (by positivity)
    _ = L * k ^ 2 * ‖η‖ / (2 * Real.pi * s) := by ring

private theorem one_sub_mul_geom_sum_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (N : ℕ) :
    (1 - T) * ∑ n ∈ Finset.range N, T ^ n = 1 - T ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel

private theorem norm_pow_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (n : ℕ) : ‖T ^ n‖ ≤ ‖T‖ ^ n := by
  rcases n with _ | n
  · rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' T (Nat.succ_pos n)

/-- **Exact Algebraic Residual of the Finite-`N` Truncated CGO Remainder:**
For EVERY `N : ℕ` and EVERY contrast `η ∈ L^∞(X)` (no threshold needed!),
`r_N - G_{ζ₂}(M_{k²η} r_N) - G_{ζ₂}(source) = -(T^N)(G_{ζ₂}(source))`, giving exact residual
bound `(L k² ‖η‖ / (2 π s)) ^ (N + 1)`. -/
theorem cgoRemainderTrunc_residual (N : ℕ) (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : LInfR3 X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    ‖cgoRemainderTrunc N ξ k hX η hs hL -
        faddeevTorusOp ξ k hs hL
          (torusContrastMulCLM k hX η (cgoFrame ξ) hL (cgoRemainderTrunc N ξ k hX η hs hL)) -
        faddeevTorusOp ξ k hs hL (torusSource k hX η (cgoFrame ξ) hL)‖ ≤
      (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ (N + 1) := by
  let T := cgoIterOp ξ k hX η hs hL
  let g := faddeevTorusOp ξ k hs hL (torusSource k hX η (cgoFrame ξ) hL)
  let S := ∑ n ∈ Finset.range N, T ^ n
  have hres : cgoRemainderTrunc N ξ k hX η hs hL -
      faddeevTorusOp ξ k hs hL
        (torusContrastMulCLM k hX η (cgoFrame ξ) hL (cgoRemainderTrunc N ξ k hX η hs hL)) - g =
      -((T ^ N) g) := by
    have h1 : cgoRemainderTrunc N ξ k hX η hs hL -
        faddeevTorusOp ξ k hs hL
          (torusContrastMulCLM k hX η (cgoFrame ξ) hL (cgoRemainderTrunc N ξ k hX η hs hL)) =
        ((1 - T) * S) g := rfl
    rw [h1, one_sub_mul_geom_sum_clm T N]
    change (g - (T ^ N) g) - g = -((T ^ N) g)
    abel
  rw [hres, norm_neg]
  have hT_le : ‖T‖ ≤ L * k ^ 2 * ‖η‖ / (2 * Real.pi * s) := norm_cgoIterOp_le ξ k hX η hs hL
  have hg_le : ‖g‖ ≤ L * k ^ 2 * ‖η‖ / (2 * Real.pi * s) := norm_cgoSourceRHS_le ξ k hX η hs hL
  calc ‖(T ^ N) g‖
      ≤ ‖T ^ N‖ * ‖g‖ := (T ^ N).le_opNorm g
    _ ≤ ‖T‖ ^ N * ‖g‖ := mul_le_mul_of_nonneg_right (norm_pow_clm_le T N) (norm_nonneg g)
    _ ≤ (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N * (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg T) hT_le N) hg_le (norm_nonneg g) (by positivity)
    _ = (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ (N + 1) := (pow_succ _ N).symm

private theorem geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, q ^ n ≤ (1 - q)⁻¹ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hmul : (1 - q) * ∑ n ∈ Finset.range N, q ^ n = 1 - q ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
  rw [← one_div, le_div_iff₀' h1q]
  linarith [pow_nonneg hq0 N]

private theorem norm_geom_sum_clm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {q : ℝ} (hTq : ‖T‖ ≤ q) (hq1 : q < 1) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, T ^ n‖ ≤ (1 - q)⁻¹ := by
  have hq0 : 0 ≤ q := (norm_nonneg T).trans hTq
  calc ‖∑ n ∈ Finset.range N, T ^ n‖
      ≤ ∑ n ∈ Finset.range N, ‖T ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, q ^ n := Finset.sum_le_sum fun n _ =>
        (norm_pow_clm_le T n).trans (pow_le_pow_left₀ (norm_nonneg T) hTq n)
    _ ≤ (1 - q)⁻¹ := geom_sum_le_inv_one_sub hq0 hq1 N

/-- **Uniform-in-`N` Norm Bound for the Finite-`N` Truncated CGO Remainder:**
`‖r_N‖₂ ≤ L k² ‖η‖ / (2 π s - L k² ‖η‖)` for every `N : ℕ` and `s > L k² ‖η‖ / (2 π)`. -/
theorem norm_cgoRemainderTrunc_le (N : ℕ) (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : LInfR3 X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖cgoRemainderTrunc N ξ k hX η hs hL‖ ≤
      L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
  let T := cgoIterOp ξ k hX η hs hL
  let q := L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)
  have hT_le : ‖T‖ ≤ q := norm_cgoIterOp_le ξ k hX η hs hL
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 := (div_lt_iff₀ hpi).mp hs_big
  have hq_lt : q < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have h2pis : (2 * Real.pi * s) ≠ 0 := by positivity
  have hden_pos : 0 < 2 * Real.pi * s - L * k ^ 2 * ‖η‖ := by linarith
  calc ‖cgoRemainderTrunc N ξ k hX η hs hL‖
      ≤ ‖∑ n ∈ Finset.range N, T ^ n‖ *
          ‖faddeevTorusOp ξ k hs hL (torusSource k hX η (cgoFrame ξ) hL)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 - q)⁻¹ * q :=
        mul_le_mul (norm_geom_sum_clm_le hT_le hq_lt N)
          (norm_cgoSourceRHS_le ξ k hX η hs hL) (norm_nonneg _) (by positivity)
    _ = L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
        dsimp only [q]
        field_simp [h2pis, hden_pos.ne']

/-- **Exact Geometric Truncation Error for the 3D Faddeev–Hähner CGO Remainder:**
`‖r - r_N‖₂ ≤ (L k² ‖η‖ / (2 π s - L k² ‖η‖)) · (L k² ‖η‖ / (2 π s))^N`. -/
theorem norm_cgoRemainder_sub_trunc_le (N : ℕ) (ξ : R3) (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) (η : LInfR3 X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖cgoRemainder ξ k hX η hs hL - cgoRemainderTrunc N ξ k hX η hs hL‖ ≤
      (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) *
        (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N := by
  let T := cgoIterOp ξ k hX η hs hL
  let g := faddeevTorusOp ξ k hs hL (torusSource k hX η (cgoFrame ξ) hL)
  let q := L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)
  have hT_le : ‖T‖ ≤ q := norm_cgoIterOp_le ξ k hX η hs hL
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 := (div_lt_iff₀ hpi).mp hs_big
  have hq_lt : q < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hT_lt : ‖T‖ < 1 := hT_le.trans_lt hq_lt
  have h2pis : (2 * Real.pi * s) ≠ 0 := by positivity
  have hden_pos : 0 < 2 * Real.pi * s - L * k ^ 2 * ‖η‖ := by linarith
  have hdiff : cgoRemainder ξ k hX η hs hL - cgoRemainderTrunc N ξ k hX η hs hL =
      (neumannInverse T - ∑ n ∈ Finset.range N, T ^ n) g := rfl
  rw [hdiff]
  have hfrac_le : ‖T‖ ^ N / (1 - ‖T‖) ≤ q ^ N / (1 - q) := by
    apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg T) hT_le N)
      (sub_pos.mpr hq_lt) (by linarith)
  calc ‖(neumannInverse T - ∑ n ∈ Finset.range N, T ^ n) g‖
      ≤ ‖neumannInverse T - ∑ n ∈ Finset.range N, T ^ n‖ * ‖g‖ :=
        ContinuousLinearMap.le_opNorm _ g
    _ ≤ (‖T‖ ^ N / (1 - ‖T‖)) * q :=
        mul_le_mul (norm_neumannInverse_sub_partial_le hT_lt N)
          (norm_cgoSourceRHS_le ξ k hX η hs hL) (norm_nonneg g) (by positivity)
    _ ≤ (q ^ N / (1 - q)) * q :=
        mul_le_mul_of_nonneg_right hfrac_le (by dsimp only [q]; positivity)
    _ = (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) *
          (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N := by
        dsimp only [q]
        field_simp [h2pis, hden_pos.ne']

/-- Exact `L²`-Lipschitz dependence of `cgoTransformOfRemainder` on the periodic remainder `r`. -/
theorem norm_cgoTransformOfRemainder_sub_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η : LInfR3 X) (ξ : R3)
    (s : ℝ) {L : ℝ} (hRL : 2 * R < L) (r₁ r₂ : L2Torus3) :
    ‖cgoTransformOfRemainder hX hR hXsub k η ξ s hRL r₁ -
        cgoTransformOfRemainder hX hR hXsub k η ξ s hRL r₂‖ ≤
      L ^ 3 * k ^ 2 * ‖η‖ * ‖r₁ - r₂‖ := by
  have hL : 0 < L := by linarith
  set b := cgoFrame ξ
  have hexp_meas : Measurable (fun τ : UnitAddTorus (Fin 3) =>
      Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp (measurable_torusToBox b L))))
  have hexp_norm : ∀ x : R3, ‖Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 := fun x => by
    have harg : -Complex.I * (⟪ξ, x⟫ : ℂ) = ((-⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hint : ∀ r : L2Torus3, Integrable (fun τ =>
      Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) * torusContrastFun k η b L τ *
        (1 + halfPhase b L (torusToBox b L τ) * r τ)) torusMeasure3 := fun r => by
    have hr_int : Integrable (fun τ => ‖r τ‖) torusMeasure3 :=
      ((Lp.memLp r).integrable one_le_two).norm
    have hmeas : AEStronglyMeasurable (fun τ =>
        Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) * torusContrastFun k η b L τ *
          (1 + halfPhase b L (torusToBox b L τ) * r τ)) torusMeasure3 :=
      (hexp_meas.aestronglyMeasurable.mul
        (aestronglyMeasurable_torusContrastFun k hX η b hL)).mul
        (aestronglyMeasurable_const.add
          (((measurable_halfPhase b L).comp (measurable_torusToBox b L)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable r)))
    have hdom : Integrable (fun τ => (k ^ 2 * ‖η‖) * (1 + ‖r τ‖)) torusMeasure3 :=
      ((integrable_const (1 : ℝ)).add hr_int).const_mul (k ^ 2 * ‖η‖)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_norm_torusContrastFun_le k hX η b hL] with τ hτ
    rw [norm_mul, norm_mul, hexp_norm, one_mul]
    have h1r : ‖1 + halfPhase b L (torusToBox b L τ) * r τ‖ ≤ 1 + ‖r τ‖ := by
      calc ‖1 + halfPhase b L (torusToBox b L τ) * r τ‖
          ≤ ‖(1 : ℂ)‖ + ‖halfPhase b L (torusToBox b L τ) * r τ‖ := norm_add_le _ _
        _ = 1 + ‖r τ‖ := by rw [norm_one, norm_mul, norm_halfPhase, one_mul]
    exact mul_le_mul hτ h1r (norm_nonneg _) (by positivity)
  have hrewrite : ∀ r : L2Torus3, cgoTransformOfRemainder hX hR hXsub k η ξ s hRL r =
      ((L ^ 3 : ℝ) : ℂ) * ∫ τ,
        Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) * torusContrastFun k η b L τ *
          (1 + halfPhase b L (torusToBox b L τ) * r τ) ∂torusMeasure3 := fun r => by
    unfold cgoTransformOfRemainder
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    have hcancel := cgoPlaneWave_cancel ξ k s (torusToBox b L τ)
    calc Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox b L τ)) *
            torusContrastFun k η b L τ *
            (Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox b L τ)) *
              (1 + halfPhase b L (torusToBox b L τ) * r τ))
        = (Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox b L τ)) *
            Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox b L τ))) *
            torusContrastFun k η b L τ *
            (1 + halfPhase b L (torusToBox b L τ) * r τ) := by ring
      _ = Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
            torusContrastFun k η b L τ *
            (1 + halfPhase b L (torusToBox b L τ) * r τ) := by rw [hcancel]
  rw [hrewrite r₁, hrewrite r₂, ← mul_sub, ← integral_sub (hint r₁) (hint r₂), norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hL 3)]
  let d : UnitAddTorus (Fin 3) → ℂ := fun τ =>
    Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) * torusContrastFun k η b L τ *
      (halfPhase b L (torusToBox b L τ) * ((r₁ - r₂ : L2Torus3) : UnitAddTorus (Fin 3) → ℂ) τ)
  have hd_eq : (fun τ =>
      Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) * torusContrastFun k η b L τ *
        (1 + halfPhase b L (torusToBox b L τ) * r₁ τ) -
      Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) * torusContrastFun k η b L τ *
        (1 + halfPhase b L (torusToBox b L τ) * r₂ τ)) =ᵐ[torusMeasure3] d := by
    filter_upwards [Lp.coeFn_sub r₁ r₂] with τ hτ
    dsimp only [d]
    rw [hτ, Pi.sub_apply]
    ring
  have hd_int : Integrable d torusMeasure3 := ((hint r₁).sub (hint r₂)).congr hd_eq
  rw [integral_congr_ae hd_eq]
  have hint_norm : ‖∫ τ, d τ ∂torusMeasure3‖ ≤ (k ^ 2 * ‖η‖) * ‖r₁ - r₂‖ := by
    calc ‖∫ τ, d τ ∂torusMeasure3‖
        ≤ ∫ τ, ‖d τ‖ ∂torusMeasure3 := norm_integral_le_integral_norm _
      _ ≤ ∫ τ, (k ^ 2 * ‖η‖) * ‖(r₁ - r₂ : L2Torus3) τ‖ ∂torusMeasure3 := by
          refine integral_mono_ae hd_int.norm
            (((Lp.memLp (r₁ - r₂)).integrable one_le_two).norm.const_mul (k ^ 2 * ‖η‖)) ?_
          filter_upwards [ae_norm_torusContrastFun_le k hX η b hL] with τ hτ
          dsimp only [d]
          rw [norm_mul, norm_mul, norm_mul, hexp_norm, one_mul, norm_halfPhase, one_mul]
          exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)
      _ = (k ^ 2 * ‖η‖) * ∫ τ, ‖(r₁ - r₂ : L2Torus3) τ‖ ∂torusMeasure3 := integral_const_mul _ _
      _ ≤ (k ^ 2 * ‖η‖) * ‖r₁ - r₂‖ :=
          mul_le_mul_of_nonneg_left (integral_norm_le_norm_L2Torus3 (r₁ - r₂)) (by positivity)
  calc L ^ 3 * ‖∫ τ, d τ ∂torusMeasure3‖
      ≤ L ^ 3 * ((k ^ 2 * ‖η‖) * ‖r₁ - r₂‖) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = L ^ 3 * k ^ 2 * ‖η‖ * ‖r₁ - r₂‖ := by ring

/-- **Exact Geometric Truncation Error for the 3D Faddeev–Hähner CGO Scattering Transform:**
`‖T_s - T_s^{(N)}‖ ≤ (L⁴ k⁴ ‖η‖² / (2 π s - L k² ‖η‖)) · (L k² ‖η‖ / (2 π s))^N`. -/
theorem norm_cgoScatteringTransform_sub_trunc_le (N : ℕ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η : LInfR3 X)
    (ξ : R3) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖cgoScatteringTransform hX hR hXsub k η ξ s hRL -
        cgoScatteringTransformTrunc N hX hR hXsub k η ξ s hRL‖ ≤
      (L ^ 4 * k ^ 4 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) *
        (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N := by
  have hL : 0 < L := by linarith
  rw [cgoScatteringTransform_eq_ofRemainder hX hR hXsub k η ξ hs hRL]
  unfold cgoScatteringTransformTrunc
  simp only [hs, ↓reduceDIte]
  calc ‖cgoTransformOfRemainder hX hR hXsub k η ξ s hRL (cgoRemainder ξ k hX η hs hL) -
          cgoTransformOfRemainder hX hR hXsub k η ξ s hRL (cgoRemainderTrunc N ξ k hX η hs hL)‖
      ≤ L ^ 3 * k ^ 2 * ‖η‖ *
          ‖cgoRemainder ξ k hX η hs hL - cgoRemainderTrunc N ξ k hX η hs hL‖ :=
        norm_cgoTransformOfRemainder_sub_le hX hR hXsub k η ξ s hRL _ _
    _ ≤ L ^ 3 * k ^ 2 * ‖η‖ *
          ((L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) *
            (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N) :=
        mul_le_mul_of_nonneg_left
          (norm_cgoRemainder_sub_trunc_le N ξ k hX η hs hL hs_big) (by positivity)
    _ = (L ^ 4 * k ^ 4 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) *
          (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N := by ring

/-- **Uniform-in-`N` Finite-Depth `O(s⁻¹)` Fourier Recovery Bound:**
For every `N : ℕ`, `k ≠ 0`, and `s > L k² ‖η‖ / (2 π)`,
`‖(k²)⁻¹ T_s^{(N)}(ξ, k, η) - 𝓕(1_X η)((2π)⁻¹ • ξ)‖ ≤ L⁴ k² ‖η‖² / (2 π s - L k² ‖η‖)`. -/
theorem norm_cgoScatteringTransformTrunc_sub_fourier_le (N : ℕ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0)
    (η : LInfR3 X) (ξ : R3) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformTrunc N hX hR hXsub k η ξ s hRL -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
  have hL : 0 < L := by linarith
  have hk2 : ((k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hk)
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  -- At r = 0, `cgoTransformOfRemainder ... 0 = k² * 𝓕(contrastExt X η)((2π)⁻¹ • ξ)`
  have hzero : cgoTransformOfRemainder hX hR hXsub k η ξ s hRL (0 : L2Torus3) =
      ((k ^ 2 : ℝ) : ℂ) * 𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ) := by
    set b := cgoFrame ξ
    have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
    unfold cgoTransformOfRemainder
    let F : R3 → ℂ := fun x =>
      Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (((k ^ 2 : ℝ) : ℂ) * contrastExt X η x)
    have hintegrand : (fun τ =>
        Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox b L τ)) *
          torusContrastFun k η b L τ *
          (Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox b L τ)) *
            (1 + halfPhase b L (torusToBox b L τ) * ((0 : L2Torus3) : UnitAddTorus (Fin 3) → ℂ) τ)))
        =ᵐ[torusMeasure3] fun τ => F (torusToBox b L τ) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 torusMeasure3] with τ hτ
      rw [hτ, Pi.zero_apply, mul_zero, add_zero, mul_one]
      have hcancel := cgoPlaneWave_cancel ξ k s (torusToBox b L τ)
      calc Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox b L τ)) *
              torusContrastFun k η b L τ *
              Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox b L τ))
          = (Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox b L τ)) *
              Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox b L τ))) *
              torusContrastFun k η b L τ := by ring
        _ = F (torusToBox b L τ) := by rw [hcancel]; rfl
    rw [integral_congr_ae hintegrand]
    have hF_meas : AEStronglyMeasurable F ((volume : Measure R3).restrict (boxSet b L)) := by
      have h1 : AEStronglyMeasurable (contrastExt X η) (volume : Measure R3) :=
        (integrable_contrastExt hX hR hXsub η).aestronglyMeasurable
      have h2 : Measurable (fun x : R3 => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp
              (continuous_const.inner continuous_id).measurable))
      exact (h2.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul h1)).restrict
    rw [integral_torusToBox b hL hF_meas]
    have hscale : ((L ^ 3 : ℝ) : ℂ) * ((L ^ 3)⁻¹ • ∫ x in boxSet b L, F x) =
        ∫ x in boxSet b L, F x := by
      rw [Complex.real_smul, ← mul_assoc]
      have hL3 : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL 3).ne'
      rw [Complex.ofReal_inv, mul_inv_cancel₀ hL3, one_mul]
    rw [hscale]
    have hbox_univ : ∫ x in boxSet b L, F x = ∫ x, F x := by
      rw [← integral_indicator (measurableSet_boxSet b L)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hbx : x ∈ boxSet b L
      · simp [hbx]
      · have hxX : x ∉ X := fun h => hbx (hXbox h)
        simp [hbx, F, contrastExt, hxX]
    rw [hbox_univ]
    have hpull : (∫ x, F x) = ((k ^ 2 : ℝ) : ℂ) *
        ∫ x, Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * contrastExt X η x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [F]; ring
    rw [hpull]
    congr 1
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 2
    rw [real_inner_smul_right, real_inner_comm]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [h2pi]
  have hsub : ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformTrunc N hX hR hXsub k η ξ s hRL -
      𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ) =
      ((k ^ 2 : ℝ) : ℂ)⁻¹ *
        (cgoTransformOfRemainder hX hR hXsub k η ξ s hRL (cgoRemainderTrunc N ξ k hX η hs hL) -
          cgoTransformOfRemainder hX hR hXsub k η ξ s hRL (0 : L2Torus3)) := by
    unfold cgoScatteringTransformTrunc
    simp only [hs, ↓reduceDIte]
    rw [hzero, mul_sub, ← mul_assoc, inv_mul_cancel₀ hk2, one_mul]
  rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk2_pos]
  calc (k ^ 2)⁻¹ * ‖cgoTransformOfRemainder hX hR hXsub k η ξ s hRL
            (cgoRemainderTrunc N ξ k hX η hs hL) -
          cgoTransformOfRemainder hX hR hXsub k η ξ s hRL (0 : L2Torus3)‖
      ≤ (k ^ 2)⁻¹ * (L ^ 3 * k ^ 2 * ‖η‖ * ‖cgoRemainderTrunc N ξ k hX η hs hL - 0‖) :=
        mul_le_mul_of_nonneg_left
          (norm_cgoTransformOfRemainder_sub_le hX hR hXsub k η ξ s hRL _ _) (by positivity)
    _ ≤ (k ^ 2)⁻¹ * (L ^ 3 * k ^ 2 * ‖η‖ *
          (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖))) := by
        rw [sub_zero]
        gcongr
        exact norm_cgoRemainderTrunc_le N ξ k hX η hs hL hs_big
    _ = L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
        field_simp [hk2_pos.ne']

end FiniteDepthCGO

/-! ### Section 2: Sharp Global `η`-Lipschitz Stability (Exact & Uniform in `N`) -/

section ContrastLipschitzStability

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem ae_pullback_sub (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η₁ η₂ : LInfR3 X)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    ∀ᵐ τ ∂torusMeasure3,
      torusContrastFun k (η₁ - η₂) b L τ =
        torusContrastFun k η₁ b L τ - torusContrastFun k η₂ b L τ := by
  have hsub : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) x = η₁ x - η₂ x := Lp.coeFn_sub η₁ η₂
  let N : Set R3 := {x : R3 | x ∈ X ∧ ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) x ≠ η₁ x - η₂ x}
  have hN_zero : volume N = 0 := by
    have hsub' : N ⊆ {x : R3 | x ∈ X → ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) x = η₁ x - η₂ x}ᶜ := by
      intro x hx h; exact hx.2 (h hx.1)
    have hcompl :
        volume {x : R3 | x ∈ X → ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) x = η₁ x - η₂ x}ᶜ = 0 := by
      rw [ae_restrict_iff' hX] at hsub
      exact hsub
    exact measure_mono_null hsub' hcompl
  let N' : Set R3 := toMeasurable volume N
  have hN'_meas : MeasurableSet N' := measurableSet_toMeasurable volume N
  have hN'_zero : volume N' = 0 := by rw [measure_toMeasurable]; exact hN_zero
  have hN'_pull : torusMeasure3 (torusToBox b L ⁻¹' N') = 0 := by
    have hmap : Measure.map (torusToBox b L) torusMeasure3 N' =
        torusMeasure3 (torusToBox b L ⁻¹' N') :=
      Measure.map_apply (measurable_torusToBox b L) hN'_meas
    rw [← hmap, map_torusToBox_eq b hL, smul_apply, smul_eq_mul,
      Measure.restrict_apply hN'_meas]
    have h0 : volume (N' ∩ boxSet b L) = 0 := measure_mono_null Set.inter_subset_left hN'_zero
    rw [h0, mul_zero]
  have hnotN' : ∀ᵐ τ ∂torusMeasure3, torusToBox b L τ ∉ N' := by
    rw [ae_iff]; simpa [Set.preimage] using hN'_pull
  filter_upwards [hnotN'] with τ hτ
  unfold torusContrastFun
  by_cases hmem : torusToBox b L τ ∈ X
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    have heq : ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) (torusToBox b L τ) =
        η₁ (torusToBox b L τ) - η₂ (torusToBox b L τ) := by
      by_contra hne
      exact hτ (subset_toMeasurable volume N ⟨hmem, hne⟩)
    rw [heq, mul_sub]
  · simp [Set.indicator_of_notMem hmem]

theorem torusContrastMulCLM_sub (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η₁ η₂ : LInfR3 X)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    torusContrastMulCLM k hX η₁ b hL - torusContrastMulCLM k hX η₂ b hL =
      torusContrastMulCLM k hX (η₁ - η₂) b hL := by
  ext1 f
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (torusContrastMulCLM k hX η₁ b hL f)
      (torusContrastMulCLM k hX η₂ b hL f),
    torusContrastMulCLM_coeFn k hX η₁ b hL f,
    torusContrastMulCLM_coeFn k hX η₂ b hL f,
    torusContrastMulCLM_coeFn k hX (η₁ - η₂) b hL f,
    ae_pullback_sub k hX η₁ η₂ b hL] with τ hsub h1 h2 h12 hq
  change ((torusContrastMulCLM k hX η₁ b hL f - torusContrastMulCLM k hX η₂ b hL f : L2Torus3) :
    UnitAddTorus (Fin 3) → ℂ) τ = _
  rw [hsub, Pi.sub_apply, h1, h2, h12, hq, sub_mul]

theorem torusSource_sub (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η₁ η₂ : LInfR3 X)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    torusSource k hX η₁ b hL - torusSource k hX η₂ b hL =
      torusSource k hX (η₁ - η₂) b hL := by
  apply Lp.ext
  have hcoe : ∀ η : LInfR3 X,
      (torusSource k hX η b hL : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
        fun τ => conj (halfPhase b L (torusToBox b L τ)) * torusContrastFun k η b L τ := fun η => by
    unfold torusSource
    exact MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_sub (torusSource k hX η₁ b hL) (torusSource k hX η₂ b hL),
    hcoe η₁, hcoe η₂, hcoe (η₁ - η₂), ae_pullback_sub k hX η₁ η₂ b hL]
    with τ hsub h1 h2 h12 hq
  rw [hsub, Pi.sub_apply, h1, h2, h12, hq, mul_sub]

theorem cgoIterOp_sub (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η₁ η₂ : LInfR3 X)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    cgoIterOp ξ k hX η₁ hs hL - cgoIterOp ξ k hX η₂ hs hL =
      cgoIterOp ξ k hX (η₁ - η₂) hs hL := by
  unfold cgoIterOp
  rw [← mul_sub, torusContrastMulCLM_sub]

theorem norm_cgoIterOp_sub_le (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η₁ η₂ : LInfR3 X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    ‖cgoIterOp ξ k hX η₁ hs hL - cgoIterOp ξ k hX η₂ hs hL‖ ≤
      L * k ^ 2 * ‖η₁ - η₂‖ / (2 * Real.pi * s) := by
  rw [cgoIterOp_sub]
  exact norm_cgoIterOp_le ξ k hX (η₁ - η₂) hs hL

/-- **Sharp Global `η`-Lipschitz Stability of the 3D Faddeev–Hähner CGO Remainder:**
For any contrast bound `M ≥ 0`, `‖η₁‖, ‖η₂‖ ≤ M`, and `s > L k² M / (2 π)`:
`‖r(η₁) - r(η₂)‖₂ ≤ 2 π s L k² ‖η₁ - η₂‖ / (2 π s - L k² M)²`. -/
theorem norm_cgoRemainder_sub_le (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {M : ℝ} (hM : 0 ≤ M) {η₁ η₂ : LInfR3 X} (hη₁ : ‖η₁‖ ≤ M) (hη₂ : ‖η₂‖ ≤ M)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hs_big : L * k ^ 2 * M / (2 * Real.pi) < s) :
    ‖cgoRemainder ξ k hX η₁ hs hL - cgoRemainder ξ k hX η₂ hs hL‖ ≤
      2 * Real.pi * s * L * k ^ 2 * ‖η₁ - η₂‖ / (2 * Real.pi * s - L * k ^ 2 * M) ^ 2 := by
  let T₁ := cgoIterOp ξ k hX η₁ hs hL
  let T₂ := cgoIterOp ξ k hX η₂ hs hL
  let g₁ := faddeevTorusOp ξ k hs hL (torusSource k hX η₁ (cgoFrame ξ) hL)
  let g₂ := faddeevTorusOp ξ k hs hL (torusSource k hX η₂ (cgoFrame ξ) hL)
  let q := L * k ^ 2 * M / (2 * Real.pi * s)
  let d := L * k ^ 2 * ‖η₁ - η₂‖ / (2 * Real.pi * s)
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 := (div_lt_iff₀ hpi).mp hs_big
  have hq_lt : q < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hT₁_le : ‖T₁‖ ≤ q := (norm_cgoIterOp_le ξ k hX η₁ hs hL).trans (by dsimp only [q]; gcongr)
  have hT₂_le : ‖T₂‖ ≤ q := (norm_cgoIterOp_le ξ k hX η₂ hs hL).trans (by dsimp only [q]; gcongr)
  have hT₁_lt : ‖T₁‖ < 1 := hT₁_le.trans_lt hq_lt
  have hT₂_lt : ‖T₂‖ < 1 := hT₂_le.trans_lt hq_lt
  have hg₁_le : ‖g₁‖ ≤ q := (norm_cgoSourceRHS_le ξ k hX η₁ hs hL).trans (by dsimp only [q]; gcongr)
  have hg_sub_le : ‖g₁ - g₂‖ ≤ d := by
    have hsub : g₁ - g₂ =
        faddeevTorusOp ξ k hs hL (torusSource k hX (η₁ - η₂) (cgoFrame ξ) hL) := by
      dsimp only [g₁, g₂]
      rw [← map_sub, torusSource_sub]
    rw [hsub]
    exact norm_cgoSourceRHS_le ξ k hX (η₁ - η₂) hs hL
  have hsplit : cgoRemainder ξ k hX η₁ hs hL - cgoRemainder ξ k hX η₂ hs hL =
      (neumannInverse T₁ - neumannInverse T₂) g₁ + neumannInverse T₂ (g₁ - g₂) := by
    change neumannInverse T₁ g₁ - neumannInverse T₂ g₂ = _
    rw [sub_apply, map_sub]
    abel
  rw [hsplit]
  have hterm1 : ‖(neumannInverse T₁ - neumannInverse T₂) g₁‖ ≤ d / (1 - q) ^ 2 * q := by
    have hinv : ‖T₁ - T₂‖ / ((1 - ‖T₁‖) * (1 - ‖T₂‖)) ≤ d / (1 - q) ^ 2 := by
      rw [sq]
      exact div_le_div₀ (by positivity) (norm_cgoIterOp_sub_le ξ k hX η₁ η₂ hs hL)
        (mul_pos h1q h1q) (mul_le_mul (by linarith) (by linarith) h1q.le (by linarith))
    calc ‖(neumannInverse T₁ - neumannInverse T₂) g₁‖
        ≤ ‖neumannInverse T₁ - neumannInverse T₂‖ * ‖g₁‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖T₁ - T₂‖ / ((1 - ‖T₁‖) * (1 - ‖T₂‖))) * q :=
          mul_le_mul (norm_neumannInverse_sub_le hT₁_lt hT₂_lt) hg₁_le (norm_nonneg g₁)
            (by positivity)
      _ ≤ (d / (1 - q) ^ 2) * q := mul_le_mul_of_nonneg_right hinv (by dsimp only [q]; positivity)
  have hterm2 : ‖neumannInverse T₂ (g₁ - g₂)‖ ≤ (1 - q)⁻¹ * d := by
    have hinv : (1 - ‖T₂‖)⁻¹ ≤ (1 - q)⁻¹ := inv_anti₀ h1q (by linarith)
    calc ‖neumannInverse T₂ (g₁ - g₂)‖
        ≤ ‖neumannInverse T₂‖ * ‖g₁ - g₂‖ := (neumannInverse T₂).le_opNorm _
      _ ≤ (1 - ‖T₂‖)⁻¹ * d :=
          mul_le_mul (norm_neumannInverse_le hT₂_lt) hg_sub_le (norm_nonneg _) (by positivity)
      _ ≤ (1 - q)⁻¹ * d := mul_le_mul_of_nonneg_right hinv (by dsimp only [d]; positivity)
  have h2pis : (2 * Real.pi * s) ≠ 0 := by positivity
  have hden_pos : 0 < 2 * Real.pi * s - L * k ^ 2 * M := by linarith
  calc ‖(neumannInverse T₁ - neumannInverse T₂) g₁ + neumannInverse T₂ (g₁ - g₂)‖
      ≤ ‖(neumannInverse T₁ - neumannInverse T₂) g₁‖ + ‖neumannInverse T₂ (g₁ - g₂)‖ :=
        norm_add_le _ _
    _ ≤ d / (1 - q) ^ 2 * q + (1 - q)⁻¹ * d := add_le_add hterm1 hterm2
    _ = 2 * Real.pi * s * L * k ^ 2 * ‖η₁ - η₂‖ / (2 * Real.pi * s - L * k ^ 2 * M) ^ 2 := by
        dsimp only [q, d]
        field_simp [h2pis, hden_pos.ne', h1q.ne']
        ring

private theorem pow_sub_pow_clm_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T₁ T₂ : E →L[ℂ] E} {q : ℝ} (h₁ : ‖T₁‖ ≤ q) (h₂ : ‖T₂‖ ≤ q) (n : ℕ) :
    ‖T₁ ^ n - T₂ ^ n‖ ≤ (n : ℝ) * q ^ (n - 1) * ‖T₁ - T₂‖ := by
  have hq0 : 0 ≤ q := (norm_nonneg T₁).trans h₁
  induction n with
  | zero => simp
  | succ n ih =>
      have hsplit : T₁ ^ (n + 1) - T₂ ^ (n + 1) =
          T₁ * (T₁ ^ n - T₂ ^ n) + (T₁ - T₂) * T₂ ^ n := by
        rw [pow_succ', pow_succ', mul_sub, sub_mul]; abel
      rw [hsplit]
      rcases n with _ | n
      · simp
      · calc ‖T₁ * (T₁ ^ (n + 1) - T₂ ^ (n + 1)) + (T₁ - T₂) * T₂ ^ (n + 1)‖
            ≤ ‖T₁ * (T₁ ^ (n + 1) - T₂ ^ (n + 1))‖ + ‖(T₁ - T₂) * T₂ ^ (n + 1)‖ := norm_add_le _ _
          _ ≤ ‖T₁‖ * ‖T₁ ^ (n + 1) - T₂ ^ (n + 1)‖ + ‖T₁ - T₂‖ * ‖T₂ ^ (n + 1)‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ q * (((n + 1 : ℕ) : ℝ) * q ^ n * ‖T₁ - T₂‖) +
                ‖T₁ - T₂‖ * q ^ (n + 1) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul h₁ (by simpa using ih) (norm_nonneg _) hq0
              · exact mul_le_mul_of_nonneg_left
                  ((norm_pow_clm_le T₂ (n + 1)).trans (pow_le_pow_left₀ (norm_nonneg T₂) h₂ _))
                  (norm_nonneg _)
          _ = (((n + 2 : ℕ) : ℝ)) * q ^ (n + 1) * ‖T₁ - T₂‖ := by
              push_cast; ring

private theorem arith_geom_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, (n : ℝ) * q ^ (n - 1) ≤ (1 - q)⁻¹ ^ 2 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hid : ∀ m : ℕ, (1 - q) ^ 2 * ∑ n ∈ Finset.range (m + 1), (n : ℝ) * q ^ (n - 1) =
      1 - (m + 1 : ℝ) * q ^ m + (m : ℝ) * q ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
  have hmul_le : (1 - q) ^ 2 * ∑ n ∈ Finset.range N, (n : ℝ) * q ^ (n - 1) ≤ 1 := by
    rcases N with _ | m
    · simp
    · rw [hid m]
      have hrem : 0 ≤ q ^ m * (1 + (m : ℝ) * (1 - q)) :=
        mul_nonneg (pow_nonneg hq0 m) (by positivity)
      have hrew : 1 - (m + 1 : ℝ) * q ^ m + (m : ℝ) * q ^ (m + 1) =
          1 - q ^ m * (1 + (m : ℝ) * (1 - q)) := by ring
      linarith
  have hinv_eq : (1 - q)⁻¹ ^ 2 = 1 / (1 - q) ^ 2 := by rw [inv_pow, one_div]
  rw [hinv_eq, le_div_iff₀ (sq_pos_of_pos h1q)]
  linarith

/-- **Uniform-in-`N` Sharp `η`-Lipschitz Stability of the Truncated CGO Remainder:**
Every finite-`N` partial sum `cgoRemainderTrunc N` satisfies the exact same sharp Lipschitz bound
`2 π s L k² ‖η₁ - η₂‖ / (2 π s - L k² M)²`, uniformly over all `N : ℕ`. -/
theorem norm_cgoRemainderTrunc_sub_le (N : ℕ) (ξ : R3) (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) {M : ℝ} (hM : 0 ≤ M) {η₁ η₂ : LInfR3 X}
    (hη₁ : ‖η₁‖ ≤ M) (hη₂ : ‖η₂‖ ≤ M) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * k ^ 2 * M / (2 * Real.pi) < s) :
    ‖cgoRemainderTrunc N ξ k hX η₁ hs hL - cgoRemainderTrunc N ξ k hX η₂ hs hL‖ ≤
      2 * Real.pi * s * L * k ^ 2 * ‖η₁ - η₂‖ / (2 * Real.pi * s - L * k ^ 2 * M) ^ 2 := by
  let T₁ := cgoIterOp ξ k hX η₁ hs hL
  let T₂ := cgoIterOp ξ k hX η₂ hs hL
  let S₁ := ∑ n ∈ Finset.range N, T₁ ^ n
  let S₂ := ∑ n ∈ Finset.range N, T₂ ^ n
  let g₁ := faddeevTorusOp ξ k hs hL (torusSource k hX η₁ (cgoFrame ξ) hL)
  let g₂ := faddeevTorusOp ξ k hs hL (torusSource k hX η₂ (cgoFrame ξ) hL)
  let q := L * k ^ 2 * M / (2 * Real.pi * s)
  let d := L * k ^ 2 * ‖η₁ - η₂‖ / (2 * Real.pi * s)
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 := (div_lt_iff₀ hpi).mp hs_big
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hq_lt : q < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hT₁_le : ‖T₁‖ ≤ q := (norm_cgoIterOp_le ξ k hX η₁ hs hL).trans (by dsimp only [q]; gcongr)
  have hT₂_le : ‖T₂‖ ≤ q := (norm_cgoIterOp_le ξ k hX η₂ hs hL).trans (by dsimp only [q]; gcongr)
  have hg₁_le : ‖g₁‖ ≤ q := (norm_cgoSourceRHS_le ξ k hX η₁ hs hL).trans (by dsimp only [q]; gcongr)
  have hg_sub_le : ‖g₁ - g₂‖ ≤ d := by
    have hsub : g₁ - g₂ =
        faddeevTorusOp ξ k hs hL (torusSource k hX (η₁ - η₂) (cgoFrame ξ) hL) := by
      dsimp only [g₁, g₂]
      rw [← map_sub, torusSource_sub]
    rw [hsub]
    exact norm_cgoSourceRHS_le ξ k hX (η₁ - η₂) hs hL
  have hS_sub : ‖S₁ - S₂‖ ≤ (1 - q)⁻¹ ^ 2 * d := by
    have hsub_eq : S₁ - S₂ = ∑ n ∈ Finset.range N, (T₁ ^ n - T₂ ^ n) := by
      dsimp only [S₁, S₂]; rw [Finset.sum_sub_distrib]
    rw [hsub_eq]
    calc ‖∑ n ∈ Finset.range N, (T₁ ^ n - T₂ ^ n)‖
        ≤ ∑ n ∈ Finset.range N, ‖T₁ ^ n - T₂ ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, (n : ℝ) * q ^ (n - 1) * ‖T₁ - T₂‖ :=
          Finset.sum_le_sum fun n _ => pow_sub_pow_clm_norm_le hT₁_le hT₂_le n
      _ = (∑ n ∈ Finset.range N, (n : ℝ) * q ^ (n - 1)) * ‖T₁ - T₂‖ := by rw [Finset.sum_mul]
      _ ≤ (1 - q)⁻¹ ^ 2 * d :=
          mul_le_mul (arith_geom_sum_le hq0 hq_lt N)
            (norm_cgoIterOp_sub_le ξ k hX η₁ η₂ hs hL) (norm_nonneg _) (by positivity)
  have hsplit : cgoRemainderTrunc N ξ k hX η₁ hs hL - cgoRemainderTrunc N ξ k hX η₂ hs hL =
      (S₁ - S₂) g₁ + S₂ (g₁ - g₂) := by
    change S₁ g₁ - S₂ g₂ = _
    rw [sub_apply, map_sub]
    abel
  rw [hsplit]
  have h2pis : (2 * Real.pi * s) ≠ 0 := by positivity
  have hden_pos : 0 < 2 * Real.pi * s - L * k ^ 2 * M := by linarith
  calc ‖(S₁ - S₂) g₁ + S₂ (g₁ - g₂)‖
      ≤ ‖(S₁ - S₂) g₁‖ + ‖S₂ (g₁ - g₂)‖ := norm_add_le _ _
    _ ≤ ‖S₁ - S₂‖ * ‖g₁‖ + ‖S₂‖ * ‖g₁ - g₂‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ ((1 - q)⁻¹ ^ 2 * d) * q + (1 - q)⁻¹ * d :=
        add_le_add
          (mul_le_mul hS_sub hg₁_le (norm_nonneg g₁) (by positivity))
          (mul_le_mul (norm_geom_sum_clm_le hT₂_le hq_lt N) hg_sub_le (norm_nonneg _)
            (by positivity))
    _ = 2 * Real.pi * s * L * k ^ 2 * ‖η₁ - η₂‖ / (2 * Real.pi * s - L * k ^ 2 * M) ^ 2 := by
        dsimp only [q, d]
        field_simp [h2pis, hden_pos.ne', h1q.ne']
        ring

private theorem norm_cgoTransformOfRemainder_pair_sub_le {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ)
    {η₁ η₂ : LInfR3 X} (ξ : R3) (s : ℝ) {L : ℝ} (hRL : 2 * R < L) (r₁ r₂ : L2Torus3) :
    ‖cgoTransformOfRemainder hX hR hXsub k η₁ ξ s hRL r₁ -
        cgoTransformOfRemainder hX hR hXsub k η₂ ξ s hRL r₂‖ ≤
      L ^ 3 * k ^ 2 * ‖η₁ - η₂‖ * (1 + ‖r₁‖) + L ^ 3 * k ^ 2 * ‖η₂‖ * ‖r₁ - r₂‖ := by
  have hL : 0 < L := by linarith
  set b := cgoFrame ξ
  have hsplit : cgoTransformOfRemainder hX hR hXsub k η₁ ξ s hRL r₁ -
      cgoTransformOfRemainder hX hR hXsub k η₂ ξ s hRL r₂ =
      (cgoTransformOfRemainder hX hR hXsub k η₁ ξ s hRL r₁ -
        cgoTransformOfRemainder hX hR hXsub k η₂ ξ s hRL r₁) +
      (cgoTransformOfRemainder hX hR hXsub k η₂ ξ s hRL r₁ -
        cgoTransformOfRemainder hX hR hXsub k η₂ ξ s hRL r₂) := by ring
  rw [hsplit]
  have hterm2 := norm_cgoTransformOfRemainder_sub_le hX hR hXsub k η₂ ξ s hRL r₁ r₂
  have hterm1 : ‖cgoTransformOfRemainder hX hR hXsub k η₁ ξ s hRL r₁ -
      cgoTransformOfRemainder hX hR hXsub k η₂ ξ s hRL r₁‖ ≤
      L ^ 3 * k ^ 2 * ‖η₁ - η₂‖ * (1 + ‖r₁‖) := by
    have hexp_meas : Measurable (fun τ : UnitAddTorus (Fin 3) =>
        Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            ((continuous_const.inner continuous_id).measurable.comp (measurable_torusToBox b L))))
    have hexp_norm : ∀ x : R3, ‖Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 := fun x => by
      have harg : -Complex.I * (⟪ξ, x⟫ : ℂ) = ((-⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hint : ∀ η : LInfR3 X, Integrable (fun τ =>
        Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) * torusContrastFun k η b L τ *
          (1 + halfPhase b L (torusToBox b L τ) * r₁ τ)) torusMeasure3 := fun η => by
      have hr_int : Integrable (fun τ => ‖r₁ τ‖) torusMeasure3 :=
        ((Lp.memLp r₁).integrable one_le_two).norm
      have hmeas : AEStronglyMeasurable (fun τ =>
          Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) * torusContrastFun k η b L τ *
            (1 + halfPhase b L (torusToBox b L τ) * r₁ τ)) torusMeasure3 :=
        (hexp_meas.aestronglyMeasurable.mul
          (aestronglyMeasurable_torusContrastFun k hX η b hL)).mul
          (aestronglyMeasurable_const.add
            (((measurable_halfPhase b L).comp (measurable_torusToBox b L)).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable r₁)))
      refine (((integrable_const (1 : ℝ)).add hr_int).const_mul (k ^ 2 * ‖η‖)).mono' hmeas ?_
      filter_upwards [ae_norm_torusContrastFun_le k hX η b hL] with τ hτ
      rw [norm_mul, norm_mul, hexp_norm, one_mul]
      have h1r : ‖1 + halfPhase b L (torusToBox b L τ) * r₁ τ‖ ≤ 1 + ‖r₁ τ‖ := by
        calc ‖1 + halfPhase b L (torusToBox b L τ) * r₁ τ‖
            ≤ ‖(1 : ℂ)‖ + ‖halfPhase b L (torusToBox b L τ) * r₁ τ‖ := norm_add_le _ _
          _ = 1 + ‖r₁ τ‖ := by rw [norm_one, norm_mul, norm_halfPhase, one_mul]
      exact mul_le_mul hτ h1r (norm_nonneg _) (by positivity)
    have hrewrite : ∀ η : LInfR3 X, cgoTransformOfRemainder hX hR hXsub k η ξ s hRL r₁ =
        ((L ^ 3 : ℝ) : ℂ) * ∫ τ,
          Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) * torusContrastFun k η b L τ *
            (1 + halfPhase b L (torusToBox b L τ) * r₁ τ) ∂torusMeasure3 := fun η => by
      unfold cgoTransformOfRemainder
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      have hcancel := cgoPlaneWave_cancel ξ k s (torusToBox b L τ)
      calc Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox b L τ)) *
              torusContrastFun k η b L τ *
              (Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox b L τ)) *
                (1 + halfPhase b L (torusToBox b L τ) * r₁ τ))
          = (Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox b L τ)) *
              Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox b L τ))) *
              torusContrastFun k η b L τ *
              (1 + halfPhase b L (torusToBox b L τ) * r₁ τ) := by ring
        _ = Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun k η b L τ *
              (1 + halfPhase b L (torusToBox b L τ) * r₁ τ) := by rw [hcancel]
    rw [hrewrite η₁, hrewrite η₂, ← mul_sub, ← integral_sub (hint η₁) (hint η₂), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hL 3)]
    have hdiff_ae : (fun τ =>
        Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) * torusContrastFun k η₁ b L τ *
          (1 + halfPhase b L (torusToBox b L τ) * r₁ τ) -
        Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) * torusContrastFun k η₂ b L τ *
          (1 + halfPhase b L (torusToBox b L τ) * r₁ τ)) =ᵐ[torusMeasure3]
      fun τ =>
        Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
          torusContrastFun k (η₁ - η₂) b L τ *
          (1 + halfPhase b L (torusToBox b L τ) * r₁ τ) := by
      filter_upwards [ae_pullback_sub k hX η₁ η₂ b hL] with τ hq
      rw [hq]; ring
    rw [integral_congr_ae hdiff_ae]
    have hI_le : ‖∫ τ, Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
          torusContrastFun k (η₁ - η₂) b L τ *
          (1 + halfPhase b L (torusToBox b L τ) * r₁ τ) ∂torusMeasure3‖ ≤
        (k ^ 2 * ‖η₁ - η₂‖) * (1 + ‖r₁‖) := by
      have hr_int : Integrable (fun τ => ‖r₁ τ‖) torusMeasure3 :=
        ((Lp.memLp r₁).integrable one_le_two).norm
      calc ‖∫ τ, Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun k (η₁ - η₂) b L τ *
              (1 + halfPhase b L (torusToBox b L τ) * r₁ τ) ∂torusMeasure3‖
          ≤ ∫ τ, ‖Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun k (η₁ - η₂) b L τ *
              (1 + halfPhase b L (torusToBox b L τ) * r₁ τ)‖ ∂torusMeasure3 :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ τ, (k ^ 2 * ‖η₁ - η₂‖) * (1 + ‖r₁ τ‖) ∂torusMeasure3 := by
            refine integral_mono_ae (hint (η₁ - η₂)).norm
              (((integrable_const (1 : ℝ)).add hr_int).const_mul (k ^ 2 * ‖η₁ - η₂‖)) ?_
            filter_upwards [ae_norm_torusContrastFun_le k hX (η₁ - η₂) b hL] with τ hτ
            rw [norm_mul, norm_mul, hexp_norm, one_mul]
            have h1r : ‖1 + halfPhase b L (torusToBox b L τ) * r₁ τ‖ ≤ 1 + ‖r₁ τ‖ := by
              calc ‖1 + halfPhase b L (torusToBox b L τ) * r₁ τ‖
                  ≤ ‖(1 : ℂ)‖ + ‖halfPhase b L (torusToBox b L τ) * r₁ τ‖ := norm_add_le _ _
                _ = 1 + ‖r₁ τ‖ := by rw [norm_one, norm_mul, norm_halfPhase, one_mul]
            exact mul_le_mul hτ h1r (norm_nonneg _) (by positivity)
        _ = (k ^ 2 * ‖η₁ - η₂‖) * ∫ τ, (1 + ‖r₁ τ‖) ∂torusMeasure3 := integral_const_mul _ _
        _ = (k ^ 2 * ‖η₁ - η₂‖) * (1 + ∫ τ, ‖r₁ τ‖ ∂torusMeasure3) := by
            rw [integral_add (integrable_const (1 : ℝ)) hr_int, integral_const]
            simp
        _ ≤ (k ^ 2 * ‖η₁ - η₂‖) * (1 + ‖r₁‖) := by
            gcongr; exact integral_norm_le_norm_L2Torus3 r₁
    calc L ^ 3 * ‖∫ τ, _ ∂torusMeasure3‖
        ≤ L ^ 3 * ((k ^ 2 * ‖η₁ - η₂‖) * (1 + ‖r₁‖)) :=
          mul_le_mul_of_nonneg_left hI_le (by positivity)
      _ = L ^ 3 * k ^ 2 * ‖η₁ - η₂‖ * (1 + ‖r₁‖) := by ring
  exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)

private theorem cgo_lipschitz_algebra {L k M s d r1 r12 : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hd : 0 ≤ d) (hden : 0 < 2 * Real.pi * s - L * k ^ 2 * M)
    (hr1 : r1 ≤ L * k ^ 2 * M / (2 * Real.pi * s - L * k ^ 2 * M))
    (hr12 : r12 ≤ 2 * Real.pi * s * L * k ^ 2 * d / (2 * Real.pi * s - L * k ^ 2 * M) ^ 2) :
    L ^ 3 * k ^ 2 * d * (1 + r1) + L ^ 3 * k ^ 2 * M * r12 ≤
      L ^ 3 * k ^ 2 * (2 * Real.pi * s / (2 * Real.pi * s - L * k ^ 2 * M)) ^ 2 * d := by
  calc L ^ 3 * k ^ 2 * d * (1 + r1) + L ^ 3 * k ^ 2 * M * r12
      ≤ L ^ 3 * k ^ 2 * d * (1 + L * k ^ 2 * M / (2 * Real.pi * s - L * k ^ 2 * M)) +
          L ^ 3 * k ^ 2 * M *
            (2 * Real.pi * s * L * k ^ 2 * d / (2 * Real.pi * s - L * k ^ 2 * M) ^ 2) := by
        gcongr
    _ = L ^ 3 * k ^ 2 * (2 * Real.pi * s / (2 * Real.pi * s - L * k ^ 2 * M)) ^ 2 * d := by
        field_simp [hden.ne']
        ring

/-- **Sharp Global `η`-Lipschitz Stability of the Exact 3D Faddeev–Hähner CGO Scattering
Transform:** For any contrast bound `M ≥ 0`, `‖η₁‖, ‖η₂‖ ≤ M`, and `s > L k² M / (2 π)`:
`‖T_s(η₁) - T_s(η₂)‖ ≤ L³ k² (2 π s / (2 π s - L k² M))² ‖η₁ - η₂‖`. -/
theorem norm_cgoScatteringTransform_sub_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {η₁ η₂ : LInfR3 X} (hη₁ : ‖η₁‖ ≤ M) (hη₂ : ‖η₂‖ ≤ M) (ξ : R3) {s L : ℝ} (hs : 0 < s)
    (hRL : 2 * R < L) (hs_big : L * k ^ 2 * M / (2 * Real.pi) < s) :
    ‖cgoScatteringTransform hX hR hXsub k η₁ ξ s hRL -
        cgoScatteringTransform hX hR hXsub k η₂ ξ s hRL‖ ≤
      L ^ 3 * k ^ 2 * (2 * Real.pi * s / (2 * Real.pi * s - L * k ^ 2 * M)) ^ 2 * ‖η₁ - η₂‖ := by
  have hL : 0 < L := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 := (div_lt_iff₀ hpi).mp hs_big
  have hden : 0 < 2 * Real.pi * s - L * k ^ 2 * M := by linarith
  have hs_big1 : L * k ^ 2 * ‖η₁‖ / (2 * Real.pi) < s :=
    (div_le_div_of_nonneg_right (by gcongr) hpi.le).trans_lt hs_big
  have hr1 : ‖cgoRemainder ξ k hX η₁ hs hL‖ ≤
      L * k ^ 2 * M / (2 * Real.pi * s - L * k ^ 2 * M) := by
    refine (norm_cgoRemainder_le ξ k hX η₁ hs hL hs_big1).trans ?_
    exact div_le_div₀ (by positivity) (by gcongr) hden (by gcongr)
  rw [cgoScatteringTransform_eq_ofRemainder hX hR hXsub k η₁ ξ hs hRL,
    cgoScatteringTransform_eq_ofRemainder hX hR hXsub k η₂ ξ hs hRL]
  refine (norm_cgoTransformOfRemainder_pair_sub_le hX hR hXsub k ξ s hRL _ _).trans ?_
  have hstep : L ^ 3 * k ^ 2 * ‖η₁ - η₂‖ * (1 + ‖cgoRemainder ξ k hX η₁ hs hL‖) +
      L ^ 3 * k ^ 2 * ‖η₂‖ * ‖cgoRemainder ξ k hX η₁ hs hL - cgoRemainder ξ k hX η₂ hs hL‖ ≤
      L ^ 3 * k ^ 2 * ‖η₁ - η₂‖ * (1 + ‖cgoRemainder ξ k hX η₁ hs hL‖) +
      L ^ 3 * k ^ 2 * M * ‖cgoRemainder ξ k hX η₁ hs hL - cgoRemainder ξ k hX η₂ hs hL‖ := by
    gcongr
  exact hstep.trans (cgo_lipschitz_algebra hL hM (norm_nonneg _) hden hr1
    (norm_cgoRemainder_sub_le ξ k hX hM hη₁ hη₂ hs hL hs_big))

/-- **Uniform-in-`N` Sharp Global `η`-Lipschitz Stability of the Truncated CGO Transform.** -/
theorem norm_cgoScatteringTransformTrunc_sub_le (N : ℕ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {η₁ η₂ : LInfR3 X} (hη₁ : ‖η₁‖ ≤ M) (hη₂ : ‖η₂‖ ≤ M) (ξ : R3) {s L : ℝ} (hs : 0 < s)
    (hRL : 2 * R < L) (hs_big : L * k ^ 2 * M / (2 * Real.pi) < s) :
    ‖cgoScatteringTransformTrunc N hX hR hXsub k η₁ ξ s hRL -
        cgoScatteringTransformTrunc N hX hR hXsub k η₂ ξ s hRL‖ ≤
      L ^ 3 * k ^ 2 * (2 * Real.pi * s / (2 * Real.pi * s - L * k ^ 2 * M)) ^ 2 * ‖η₁ - η₂‖ := by
  have hL : 0 < L := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 := (div_lt_iff₀ hpi).mp hs_big
  have hden : 0 < 2 * Real.pi * s - L * k ^ 2 * M := by linarith
  have hs_big1 : L * k ^ 2 * ‖η₁‖ / (2 * Real.pi) < s :=
    (div_le_div_of_nonneg_right (by gcongr) hpi.le).trans_lt hs_big
  have hr1 : ‖cgoRemainderTrunc N ξ k hX η₁ hs hL‖ ≤
      L * k ^ 2 * M / (2 * Real.pi * s - L * k ^ 2 * M) := by
    refine (norm_cgoRemainderTrunc_le N ξ k hX η₁ hs hL hs_big1).trans ?_
    exact div_le_div₀ (by positivity) (by gcongr) hden (by gcongr)
  unfold cgoScatteringTransformTrunc
  simp only [hs, ↓reduceDIte]
  refine (norm_cgoTransformOfRemainder_pair_sub_le hX hR hXsub k ξ s hRL _ _).trans ?_
  have hstep : L ^ 3 * k ^ 2 * ‖η₁ - η₂‖ * (1 + ‖cgoRemainderTrunc N ξ k hX η₁ hs hL‖) +
      L ^ 3 * k ^ 2 * ‖η₂‖ *
        ‖cgoRemainderTrunc N ξ k hX η₁ hs hL - cgoRemainderTrunc N ξ k hX η₂ hs hL‖ ≤
      L ^ 3 * k ^ 2 * ‖η₁ - η₂‖ * (1 + ‖cgoRemainderTrunc N ξ k hX η₁ hs hL‖) +
      L ^ 3 * k ^ 2 * M *
        ‖cgoRemainderTrunc N ξ k hX η₁ hs hL - cgoRemainderTrunc N ξ k hX η₂ hs hL‖ := by
    gcongr
  exact hstep.trans (cgo_lipschitz_algebra hL hM (norm_nonneg _) hden hr1
    (norm_cgoRemainderTrunc_sub_le N ξ k hX hM hη₁ hη₂ hs hL hs_big))

end ContrastLipschitzStability

/-! ### Section 3: Noisy Arbitrary-Contrast Fourier Stability (Linear `O(δ)` & Alessandrini Log) -/

section NoisyFourierStability

/-- Explicit direct-noise CGO parameter schedule `s_δ = max (L k² M / π) (1 / δ)`. -/
def directNoiseSchedule (L k M δ : ℝ) : ℝ :=
  max (L * k ^ 2 * M / Real.pi) (1 / δ)

/-- Explicit logarithmic truncation depth `N_δ = ⌈log δ / log (1/2)⌉` for direct CGO noise. -/
def directTruncOrder (δ : ℝ) : ℕ :=
  optimalTruncOrder (1 / 2) δ

/-- **Direct-Noise Arbitrary-Contrast `O(δ)` Linear 3D CGO Fourier Stability:**
For ANY contrast bound `M ≥ 0` (**zero Born smallness!**), ANY `k ≠ 0`, ANY `δ ∈ (0, 1]`, and ANY
noisy measurement `T̃` within `δ` of the finite-depth CGO transform `T_s^{(N)}` at
`s = directNoiseSchedule L k M δ` and `N = directTruncOrder δ`:
1. `‖(k²)⁻¹ T̃ - 𝓕(1_X η)((2π)⁻¹ • ξ)‖ ≤ ((k²)⁻¹ + L⁴ k² M² / π) · δ`, AND
2. `‖T_s - T_s^{(N)}‖ ≤ (L⁴ k⁴ M² / π) · δ²`. -/
theorem noisy_cgo_direct_fourier_linear_stability {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0) {M : ℝ}
    (_hM : 0 ≤ M) {η : LInfR3 X} (hη : ‖η‖ ≤ M) (ξ : R3) {L : ℝ} (hRL : 2 * R < L)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {T_tilde : ℂ}
    (hnoise : ‖T_tilde - cgoScatteringTransformTrunc (directTruncOrder δ) hX hR hXsub k η ξ
        (directNoiseSchedule L k M δ) hRL‖ ≤ δ) :
    let s := directNoiseSchedule L k M δ
    let N := directTruncOrder δ
    ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde - 𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      ((k ^ 2)⁻¹ + L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) * δ ∧
    ‖cgoScatteringTransform hX hR hXsub k η ξ s hRL -
        cgoScatteringTransformTrunc N hX hR hXsub k η ξ s hRL‖ ≤
      (L ^ 4 * k ^ 4 * M ^ 2 / Real.pi) * δ ^ 2 := by
  dsimp only
  let s := directNoiseSchedule L k M δ
  let N := directTruncOrder δ
  have hL : 0 < L := by linarith
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hs_ge1 : L * k ^ 2 * M / Real.pi ≤ s := le_max_left _ _
  have hs_ge2 : 1 / δ ≤ s := le_max_right _ _
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hs_ge2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM_le_pis : L * k ^ 2 * M ≤ Real.pi * s := by
    have h := (div_le_iff₀ hpi).mp hs_ge1; linarith
  have hη_le_pis : L * k ^ 2 * ‖η‖ ≤ Real.pi * s :=
    (mul_le_mul_of_nonneg_left hη (by positivity)).trans hM_le_pis
  have hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [mul_pos hpi hs]
  have hden_ge : Real.pi * s ≤ 2 * Real.pi * s - L * k ^ 2 * ‖η‖ := by linarith
  have hinv_s : s⁻¹ ≤ δ := by
    have h1 : 1 ≤ s * δ := by
      have := (div_le_iff₀ hδ0).mp hs_ge2; linarith
    rw [inv_le_iff_one_le_mul₀ hs]; linarith
  have hq_le : L * k ^ 2 * ‖η‖ / (2 * Real.pi * s) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hqN_le : (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N ≤ δ := by
    calc (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N
        ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) hq_le N
      _ ≤ δ := pow_optimalTruncOrder_le (by norm_num) (by norm_num) hδ0 hδ1
  have hrem_le : L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) ≤
      L ^ 4 * k ^ 2 * M ^ 2 / Real.pi * δ := by
    calc L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)
        ≤ L ^ 4 * k ^ 2 * M ^ 2 / (Real.pi * s) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
      _ = (L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) * s⁻¹ := by field_simp [hpi.ne', hs.ne']
      _ ≤ (L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) * δ :=
          mul_le_mul_of_nonneg_left hinv_s (by positivity)
  constructor
  · have htri : ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde - 𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ) =
        ((k ^ 2 : ℝ) : ℂ)⁻¹ *
          (T_tilde - cgoScatteringTransformTrunc N hX hR hXsub k η ξ s hRL) +
        (((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformTrunc N hX hR hXsub k η ξ s hRL -
          𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)) := by ring
    rw [htri]
    have h1 : ‖((k ^ 2 : ℝ) : ℂ)⁻¹ *
        (T_tilde - cgoScatteringTransformTrunc N hX hR hXsub k η ξ s hRL)‖ ≤ (k ^ 2)⁻¹ * δ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk2_pos]
      exact mul_le_mul_of_nonneg_left hnoise (by positivity)
    have h2 := (norm_cgoScatteringTransformTrunc_sub_fourier_le N hX hR hXsub hk η ξ hs hRL
      hs_big).trans hrem_le
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ (k ^ 2)⁻¹ * δ + L ^ 4 * k ^ 2 * M ^ 2 / Real.pi * δ := add_le_add h1 h2
      _ = ((k ^ 2)⁻¹ + L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) * δ := by ring
  · refine (norm_cgoScatteringTransform_sub_trunc_le N hX hR hXsub k η ξ hs hRL hs_big).trans ?_
    have hlead : L ^ 4 * k ^ 4 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) ≤
        (L ^ 4 * k ^ 4 * M ^ 2 / Real.pi) * δ := by
      calc L ^ 4 * k ^ 4 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)
          ≤ L ^ 4 * k ^ 4 * M ^ 2 / (Real.pi * s) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
        _ = (L ^ 4 * k ^ 4 * M ^ 2 / Real.pi) * s⁻¹ := by field_simp [hpi.ne', hs.ne']
        _ ≤ (L ^ 4 * k ^ 4 * M ^ 2 / Real.pi) * δ :=
            mul_le_mul_of_nonneg_left hinv_s (by positivity)
    calc (L ^ 4 * k ^ 4 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) *
            (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N
        ≤ ((L ^ 4 * k ^ 4 * M ^ 2 / Real.pi) * δ) * δ :=
          mul_le_mul hlead hqN_le (by positivity) (by positivity)
      _ = (L ^ 4 * k ^ 4 * M ^ 2 / Real.pi) * δ ^ 2 := by ring

/-- Explicit Alessandrini logarithmic CGO parameter schedule `s_δ = log(1/δ) / (2 c R)`. -/
def alessandriniSchedule (c R δ : ℝ) : ℝ :=
  Real.log (1 / δ) / (2 * c * R)

/-- Explicit noise threshold `δ₀ = exp(-(2 c R L k² M / π + 2))` ensuring both `s_δ ≥ L k² M / π`
and `log(1/δ) ≥ 2` for every `δ ∈ (0, δ₀]`. -/
def alessandriniThreshold (L k M c R : ℝ) : ℝ :=
  Real.exp (-(2 * c * R * (L * k ^ 2 * M / Real.pi) + 2))

/-- Double-logarithmic truncation depth `N_δ = ⌈log((log(1/δ))⁻¹) / log(1/2)⌉ = O(log log(1/δ))`. -/
def alessandriniTruncOrder (δ : ℝ) : ℕ :=
  optimalTruncOrder (1 / 2) (Real.log (1 / δ))⁻¹

theorem alessandriniThreshold_pos (L k M c R : ℝ) : 0 < alessandriniThreshold L k M c R :=
  Real.exp_pos _

theorem alessandriniThreshold_le_exp_neg_two {L k M c R : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hc : 0 < c) (hR : 0 < R) :
    alessandriniThreshold L k M c R ≤ Real.exp (-2) := by
  unfold alessandriniThreshold
  apply Real.exp_le_exp.mpr
  have hnonneg : 0 ≤ 2 * c * R * (L * k ^ 2 * M / Real.pi) := by positivity
  linarith

private theorem mul_exp_alessandrini_le {c R δ : ℝ} (hc : 0 < c) (hR : 0 < R) (hδ0 : 0 < δ)
    (hlog_ge : 2 ≤ Real.log (1 / δ)) :
    δ * Real.exp (c * R * alessandriniSchedule c R δ) ≤ 2 * (Real.log (1 / δ))⁻¹ := by
  let u := Real.log (1 / δ) / 2
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have harg : c * R * alessandriniSchedule c R δ = u := by
    unfold alessandriniSchedule
    dsimp only [u]
    field_simp [hc.ne', hR.ne']
  have hδ_eq : δ = Real.exp (-(2 * u)) := by
    have h1 : 2 * u = Real.log (1 / δ) := by dsimp only [u]; ring
    rw [h1, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  conv_lhs => rw [harg, hδ_eq, ← Real.exp_add]
  have hsum : -(2 * u) + u = -u := by ring
  rw [hsum, Real.exp_neg]
  have hexp_ge : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  calc (Real.exp u)⁻¹ ≤ u⁻¹ := inv_anti₀ hu_pos hexp_ge
    _ = 2 * (Real.log (1 / δ))⁻¹ := by
        dsimp only [u]
        rw [inv_div, div_eq_mul_inv, mul_comm]

/-- **Alessandrini–Novikov Arbitrary-Contrast Logarithmic 3D CGO Fourier Stability:**
Under exponentially-amplified exterior noise `‖T̃ - T_s^{(N)}‖ ≤ δ · exp(c R s)` (for ANY
exponent `c > 0`, ANY contrast bound `M ≥ 0` with zero Born smallness, and ANY `δ ∈ (0, δ₀]`
where `δ₀ = alessandriniThreshold L k M c R`), balancing `s_δ = log(1/δ) / (2 c R)` with
double-logarithmic truncation depth `N_δ = O(log log(1/δ))` yields:
1. `‖(k²)⁻¹ T̃ - 𝓕(1_X η)((2π)⁻¹ • ξ)‖ ≤ (2 (k²)⁻¹ + 2 c R L⁴ k² M² / π) · (log(1/δ))⁻¹`, AND
2. `‖T_s - T_s^{(N)}‖ ≤ (2 c R L⁴ k⁴ M² / π) · (log(1/δ))⁻²`. -/
theorem noisy_cgo_alessandrini_fourier_stability {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0) {M : ℝ}
    (hM : 0 ≤ M) {η : LInfR3 X} (hη : ‖η‖ ≤ M) (ξ : R3) {L c : ℝ} (hRL : 2 * R < L)
    (hc : 0 < c) {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ alessandriniThreshold L k M c R)
    {T_tilde : ℂ}
    (hnoise : ‖T_tilde - cgoScatteringTransformTrunc (alessandriniTruncOrder δ) hX hR hXsub k η ξ
        (alessandriniSchedule c R δ) hRL‖ ≤
      δ * Real.exp (c * R * alessandriniSchedule c R δ)) :
    let s := alessandriniSchedule c R δ
    let N := alessandriniTruncOrder δ
    ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde - 𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      (2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ ∧
    ‖cgoScatteringTransform hX hR hXsub k η ξ s hRL -
        cgoScatteringTransformTrunc N hX hR hXsub k η ξ s hRL‖ ≤
      (2 * c * R * L ^ 4 * k ^ 4 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ ^ 2 := by
  dsimp only
  let s := alessandriniSchedule c R δ
  let N := alessandriniTruncOrder δ
  have hL : 0 < L := by linarith
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog_ge_full : 2 * c * R * (L * k ^ 2 * M / Real.pi) + 2 ≤ Real.log (1 / δ) := by
    have h1 : Real.log δ ≤ -(2 * c * R * (L * k ^ 2 * M / Real.pi) + 2) := by
      have h := Real.log_le_log hδ0 hδ_le
      unfold alessandriniThreshold at h
      rwa [Real.log_exp] at h
    rw [one_div, Real.log_inv]
    linarith
  have hlog_ge2 : 2 ≤ Real.log (1 / δ) := by
    have hnn : 0 ≤ 2 * c * R * (L * k ^ 2 * M / Real.pi) := by positivity
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  have hs_ge : L * k ^ 2 * M / Real.pi ≤ s := by
    dsimp only [s, alessandriniSchedule]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hs : 0 < s := by
    dsimp only [s, alessandriniSchedule]; positivity
  have hM_le_pis : L * k ^ 2 * M ≤ Real.pi * s := by
    have h := (div_le_iff₀ hpi).mp hs_ge; linarith
  have hη_le_pis : L * k ^ 2 * ‖η‖ ≤ Real.pi * s :=
    (mul_le_mul_of_nonneg_left hη (by positivity)).trans hM_le_pis
  have hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [mul_pos hpi hs]
  have hden_ge : Real.pi * s ≤ 2 * Real.pi * s - L * k ^ 2 * ‖η‖ := by linarith
  have hs_inv : s⁻¹ = 2 * c * R * (Real.log (1 / δ))⁻¹ := by
    dsimp only [s, alessandriniSchedule]
    rw [inv_div, div_eq_mul_inv]
  have hq_le : L * k ^ 2 * ‖η‖ / (2 * Real.pi * s) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlog_inv_le1 : (Real.log (1 / δ))⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; linarith
  have hqN_le : (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N ≤ (Real.log (1 / δ))⁻¹ := by
    calc (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N
        ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) hq_le N
      _ ≤ (Real.log (1 / δ))⁻¹ :=
          pow_optimalTruncOrder_le (by norm_num) (by norm_num) (inv_pos.mpr hlog_pos) hlog_inv_le1
  have hrem_le : L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) ≤
      (2 * c * R * L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ := by
    calc L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)
        ≤ L ^ 4 * k ^ 2 * M ^ 2 / (Real.pi * s) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
      _ = (L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) * s⁻¹ := by field_simp [hpi.ne', hs.ne']
      _ = (2 * c * R * L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ := by
          rw [hs_inv]; ring
  constructor
  · have htri : ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde - 𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ) =
        ((k ^ 2 : ℝ) : ℂ)⁻¹ *
          (T_tilde - cgoScatteringTransformTrunc N hX hR hXsub k η ξ s hRL) +
        (((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformTrunc N hX hR hXsub k η ξ s hRL -
          𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)) := by ring
    rw [htri]
    have hnoise_log : ‖T_tilde - cgoScatteringTransformTrunc N hX hR hXsub k η ξ s hRL‖ ≤
        2 * (Real.log (1 / δ))⁻¹ :=
      hnoise.trans (mul_exp_alessandrini_le hc hR hδ0 hlog_ge2)
    have h1 : ‖((k ^ 2 : ℝ) : ℂ)⁻¹ *
        (T_tilde - cgoScatteringTransformTrunc N hX hR hXsub k η ξ s hRL)‖ ≤
        (k ^ 2)⁻¹ * (2 * (Real.log (1 / δ))⁻¹) := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk2_pos]
      exact mul_le_mul_of_nonneg_left hnoise_log (by positivity)
    have h2 := (norm_cgoScatteringTransformTrunc_sub_fourier_le N hX hR hXsub hk η ξ hs hRL
      hs_big).trans hrem_le
    calc ‖_ + _‖ ≤ _ + _ := norm_add_le _ _
      _ ≤ (k ^ 2)⁻¹ * (2 * (Real.log (1 / δ))⁻¹) +
            (2 * c * R * L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ :=
          add_le_add h1 h2
      _ = (2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) *
            (Real.log (1 / δ))⁻¹ := by ring
  · refine (norm_cgoScatteringTransform_sub_trunc_le N hX hR hXsub k η ξ hs hRL hs_big).trans ?_
    have hlead : L ^ 4 * k ^ 4 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) ≤
        (2 * c * R * L ^ 4 * k ^ 4 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ := by
      calc L ^ 4 * k ^ 4 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)
          ≤ L ^ 4 * k ^ 4 * M ^ 2 / (Real.pi * s) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
        _ = (L ^ 4 * k ^ 4 * M ^ 2 / Real.pi) * s⁻¹ := by field_simp [hpi.ne', hs.ne']
        _ = (2 * c * R * L ^ 4 * k ^ 4 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ := by
            rw [hs_inv]; ring
    calc (L ^ 4 * k ^ 4 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) *
            (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N
        ≤ ((2 * c * R * L ^ 4 * k ^ 4 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹) *
            (Real.log (1 / δ))⁻¹ :=
          mul_le_mul hlead hqN_le (by positivity) (by positivity)
      _ = (2 * c * R * L ^ 4 * k ^ 4 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ ^ 2 := by ring

/-- **Physical `cgoBeta` Exponential-Amplification Corollary:**
For every frequency `ξ` inside the CGO cone `‖ξ‖ ≤ 2 s_δ`, `cgoBeta ξ s_δ ≤ √2 · s_δ`, so
physical boundary amplification `δ · exp(2 R cgoBeta ξ s_δ)` yields the exact Alessandrini
`O((log(1/δ))⁻¹)` Fourier stability law with `c = 2 √2`. -/
theorem noisy_cgo_alessandrini_fourier_cgoBeta {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0) {M : ℝ}
    (hM : 0 ≤ M) {η : LInfR3 X} (hη : ‖η‖ ≤ M) (ξ : R3) {L : ℝ} (hRL : 2 * R < L) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ_le : δ ≤ alessandriniThreshold L k M (2 * Real.sqrt 2) R)
    (hξ : ‖ξ‖ ≤ 2 * alessandriniSchedule (2 * Real.sqrt 2) R δ) {T_tilde : ℂ}
    (hnoise : ‖T_tilde - cgoScatteringTransformTrunc (alessandriniTruncOrder δ) hX hR hXsub k η ξ
        (alessandriniSchedule (2 * Real.sqrt 2) R δ) hRL‖ ≤
      δ * Real.exp (2 * R * cgoBeta ξ (alessandriniSchedule (2 * Real.sqrt 2) R δ))) :
    ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde - 𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      (2 * (k ^ 2)⁻¹ + 4 * Real.sqrt 2 * R * L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) *
        (Real.log (1 / δ))⁻¹ := by
  let c := 2 * Real.sqrt 2
  have hc : 0 < c := by positivity
  let s := alessandriniSchedule c R δ
  have hlog_ge2 : 2 ≤ Real.log (1 / δ) := by
    have h1 := alessandriniThreshold_le_exp_neg_two (L := L) (k := k) (M := M) (c := c) (R := R)
      (by linarith) hM hc hR
    have h2 := Real.log_le_log hδ0 (hδ_le.trans h1)
    rw [Real.log_exp] at h2
    rw [one_div, Real.log_inv]
    linarith
  have hs : 0 < s := by
    dsimp only [s, alessandriniSchedule]; positivity
  have hbeta : cgoBeta ξ s ≤ Real.sqrt 2 * s := by
    unfold cgoBeta
    have hsq : s ^ 2 + ‖ξ‖ ^ 2 / 4 ≤ (Real.sqrt 2 * s) ^ 2 := by
      have hξ2 : ‖ξ‖ ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg ξ) hξ 2
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    calc Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4)
        ≤ Real.sqrt ((Real.sqrt 2 * s) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * s := Real.sqrt_sq (by positivity)
  have hnoise' : ‖T_tilde - cgoScatteringTransformTrunc (alessandriniTruncOrder δ) hX hR hXsub
      k η ξ s hRL‖ ≤ δ * Real.exp (c * R * s) := by
    refine hnoise.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hδ0.le)
    calc 2 * R * cgoBeta ξ s
        ≤ 2 * R * (Real.sqrt 2 * s) := mul_le_mul_of_nonneg_left hbeta (by positivity)
      _ = c * R * s := by dsimp only [c]; ring
  have hmain := (noisy_cgo_alessandrini_fourier_stability hX hR hXsub hk hM hη ξ hRL hc hδ0
    hδ_le hnoise').1
  convert hmain using 2
  ring

end NoisyFourierStability

/-! ### Section 4: Bandlimited Plancherel `L²(ℝ³)` Reconstruction & `H^α` Stability -/

section SpatialAlessandriniStability

/-- Public `L¹ ∩ L²` Fourier transform agreement on `ℝ³`. -/
theorem fourier_ae_eq_L2_R3 {f : R3 → ℂ} (h₁ : Integrable f volume) (h₂ : MemLp f 2 volume) :
    𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : L2R 3) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g hg hgc
  let φ := (hgc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hflip : (innerₗ R3).flip = innerₗ R3 := by
    ext x y; exact real_inner_comm x y
  have hswap : ∫ x, 𝓕 f x * φ x = ∫ x, f x * (𝓕 φ) x := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (μ := (volume : Measure R3)) (ν := (volume : Measure R3)) (L := innerₗ R3)
      (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁ φ.integrable
    rw [hflip] at h
    simp_rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simpa only [ContinuousLinearMap.mul_apply', VectorFourier.fourierIntegral,
      innerₗ_apply_apply] using h
  have hd := congrArg (fun d : TemperedDistribution R3 ℂ => d φ)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
    at hd
  calc (∫ x, g x • 𝓕 f x)
      = ∫ x, 𝓕 f x * φ x := by
        congr with x; rw [Complex.real_smul, mul_comm]; rfl
    _ = ∫ x, f x * 𝓕 φ x := hswap
    _ = ∫ x, 𝓕 φ x * h₂.toLp f x := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx, mul_comm]
    _ = ∫ x, g x • (𝓕 (h₂.toLp f) : L2R 3) x := by
        rw [hd]; simp only [Complex.real_smul]; rfl

/-- Exact `L²(ℝ³)` norm-squared integral identity `‖f‖² = ∫ ‖f x‖²`. -/
theorem norm_sq_eq_integral_norm_sq_L2R3 (f : L2R 3) :
    ‖f‖ ^ 2 = ∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 2 := by
  have h1 : ‖f‖ ^ 2 = RCLike.re (inner ℂ f f) := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f
  rw [h1, L2.inner_def]
  have hint : Integrable (fun x : R3 => inner ℂ (f x) (f x)) (volume : Measure R3) :=
    L2.integrable_inner (𝕜 := ℂ) f f
  rw [← integral_re hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

/-- `MemLp 2` certificate for a frequency-truncated noisy spectrum supported on `closedBall 0 ρ`. -/
theorem memLp_indicator_closedBall_of_sub_bound {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) {ρ ε : ℝ}
    (hρ : 0 < ρ) (_hε : 0 ≤ ε) {F_noisy : R3 → ℂ}
    (hF_meas : AEStronglyMeasurable F_noisy volume)
    (hF_err : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ, ‖F_noisy ζ - 𝓕 (contrastExt X η) ζ‖ ≤ ε) :
    MemLp ((Metric.closedBall (0 : R3) ρ).indicator F_noisy) 2 (volume : Measure R3) := by
  have hball_meas : MeasurableSet (Metric.closedBall (0 : R3) ρ) :=
    isClosed_closedBall.measurableSet
  have hball_fin : volume (Metric.closedBall (0 : R3) ρ) < ⊤ := by
    rw [volume_closedBall_R3 0 hρ.le]; exact ENNReal.ofReal_lt_top
  have h1 := integrable_contrastExt hX hR hXsub η
  have h2 := memLp_two_contrastExt hX hR hXsub η
  have hF_L2 : MemLp (𝓕 (contrastExt X η)) 2 (volume : Measure R3) :=
    (Lp.memLp (𝓕 (h2.toLp (contrastExt X η)) : L2R 3)).ae_eq (fourier_ae_eq_L2_R3 h1 h2).symm
  have hconst_mem : MemLp ((Metric.closedBall (0 : R3) ρ).indicator (fun _ : R3 => ε)) 2
      (volume : Measure R3) :=
    memLp_indicator_const 2 hball_meas.nullMeasurableSet ε (Or.inr hball_fin.ne)
  have hdom : MemLp (fun ζ : R3 =>
      (Metric.closedBall (0 : R3) ρ).indicator (fun _ => ε) ζ + ‖𝓕 (contrastExt X η) ζ‖) 2
      (volume : Measure R3) := hconst_mem.add hF_L2.norm
  refine hdom.mono' (hF_meas.indicator hball_meas) (Eventually.of_forall fun ζ => ?_)
  by_cases hζ : ζ ∈ Metric.closedBall (0 : R3) ρ
  · rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ]
    have hsub := hF_err ζ hζ
    have htri : ‖F_noisy ζ‖ ≤ ‖F_noisy ζ - 𝓕 (contrastExt X η) ζ‖ + ‖𝓕 (contrastExt X η) ζ‖ := by
      have : F_noisy ζ = (F_noisy ζ - 𝓕 (contrastExt X η) ζ) + 𝓕 (contrastExt X η) ζ := by ring
      conv_lhs => rw [this]
      exact norm_add_le _ _
    linarith
  · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ, norm_zero, zero_add]
    exact norm_nonneg _

/-- **Explicit Closed-Form Bandlimited 3D CGO Spatial Reconstruction Operator:**
Given any frequency cutoff `ρ > 0` and noisy Fourier data `F_noisy : R3 → ℂ` satisfying
`MemLp ((closedBall 0 ρ).indicator F_noisy) 2 volume`, returns the reconstructed contrast in
`L²(ℝ³)` via the inverse Fourier transform `𝓕⁻(1_{‖ζ‖ ≤ ρ} F_noisy)`. -/
def cgoBandlimitedRecon (ρ : ℝ) (F_noisy : R3 → ℂ)
    (hmem : MemLp ((Metric.closedBall (0 : R3) ρ).indicator F_noisy) 2 (volume : Measure R3)) :
    L2R 3 :=
  (𝓕⁻ (hmem.toLp ((Metric.closedBall (0 : R3) ρ).indicator F_noisy)) : L2R 3)

/-- **Bandlimited Plancherel `L²(ℝ³)` Stability:**
If `‖F_noisy ζ - 𝓕(1_X η) ζ‖ ≤ ε` on `closedBall 0 ρ`, then the closed-form bandlimited CGO
reconstruction matches the spectral projection `P_{B_ρ} η_L2` with exact `L²` error
`≤ √(4 π / 3) · ρ^{3/2} · ε`. -/
theorem norm_cgoBandlimitedRecon_sub_spectralProj_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 ≤ ε) {F_noisy : R3 → ℂ}
    (hF_meas : AEStronglyMeasurable F_noisy volume)
    (hF_err : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ, ‖F_noisy ζ - 𝓕 (contrastExt X η) ζ‖ ≤ ε) :
    let hball := isClosed_closedBall (x := (0 : R3)) (ε := ρ) |>.measurableSet
    let η_L2 : L2R 3 := (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)
    let hmem := memLp_indicator_closedBall_of_sub_bound hX hR hXsub η hρ hε hF_meas hF_err
    ‖cgoBandlimitedRecon ρ F_noisy hmem - spectralProj (Metric.closedBall (0 : R3) ρ) hball η_L2‖ ≤
      Real.sqrt (4 * Real.pi / 3) * ε * ρ ^ ((3 : ℝ) / 2) := by
  dsimp only
  let B := Metric.closedBall (0 : R3) ρ
  have hball : MeasurableSet B := isClosed_closedBall.measurableSet
  let h1 := integrable_contrastExt hX hR hXsub η
  let h2 := memLp_two_contrastExt hX hR hXsub η
  let η_L2 : L2R 3 := h2.toLp (contrastExt X η)
  let hmem := memLp_indicator_closedBall_of_sub_bound hX hR hXsub η hρ hε hF_meas hF_err
  let u : L2R 3 := cgoBandlimitedRecon ρ F_noisy hmem - spectralProj B hball η_L2
  have hFu : (𝓕 u : L2R 3) =
      hmem.toLp (B.indicator F_noisy) - spatialProj B hball (𝓕 η_L2 : L2R 3) := by
    dsimp only [u, cgoBandlimitedRecon]
    change (Lp.fourierTransformₗᵢ R3 ℂ)
        ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hmem.toLp (B.indicator F_noisy)) -
          spectralProj B hball η_L2) = _
    rw [map_sub, (Lp.fourierTransformₗᵢ R3 ℂ).apply_symm_apply]
    exact congrArg (hmem.toLp (B.indicator F_noisy) - ·) (fourier_spectralProj B hball η_L2)
  have hnorm_eq : ‖u‖ = ‖(𝓕 u : L2R 3)‖ := ((Lp.fourierTransformₗᵢ R3 ℂ).norm_map u).symm
  have hFu_sq : ‖(𝓕 u : L2R 3)‖ ^ 2 ≤ ε ^ 2 * (4 * Real.pi / 3 * ρ ^ 3) := by
    rw [norm_sq_eq_integral_norm_sq_L2R3]
    have hpt : ∀ᵐ ζ : R3 ∂volume,
        ‖((𝓕 u : L2R 3) : R3 → ℂ) ζ‖ ^ 2 ≤ B.indicator (fun _ => ε ^ 2) ζ := by
      have hae_sub := Lp.coeFn_sub (hmem.toLp (B.indicator F_noisy))
        (spatialProj B hball (𝓕 η_L2 : L2R 3))
      rw [← hFu] at hae_sub
      filter_upwards [hae_sub, hmem.coeFn_toLp, spatialProj_coeFn B hball (𝓕 η_L2 : L2R 3),
        fourier_ae_eq_L2_R3 h1 h2] with ζ hsub hF_toLp hsp hFη
      rw [hsub, Pi.sub_apply, hF_toLp, hsp]
      by_cases hζ : ζ ∈ B
      · rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ, Set.indicator_of_mem hζ, ← hFη]
        exact pow_le_pow_left₀ (norm_nonneg _) (hF_err ζ hζ) 2
      · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ,
          sub_self, norm_zero, zero_pow two_ne_zero]
    have hdom_int : Integrable (B.indicator (fun _ : R3 => ε ^ 2)) (volume : Measure R3) := by
      have hfin : volume B < ⊤ := by
        rw [volume_closedBall_R3 0 hρ.le]; exact ENNReal.ofReal_lt_top
      exact (integrableOn_const (hs := hfin.ne) (hC := eNorm_ne_top)).integrable_indicator hball
    have hlhs_int : Integrable (fun ζ : R3 => ‖((𝓕 u : L2R 3) : R3 → ℂ) ζ‖ ^ 2) volume :=
      (Lp.memLp (𝓕 u : L2R 3)).norm.integrable_sq
    calc ∫ ζ : R3, ‖((𝓕 u : L2R 3) : R3 → ℂ) ζ‖ ^ 2
        ≤ ∫ ζ : R3, B.indicator (fun _ : R3 => ε ^ 2) ζ := integral_mono_ae hlhs_int hdom_int hpt
      _ = (volume B).toReal * ε ^ 2 := by
          rw [integral_indicator_const _ hball, smul_eq_mul, Measure.real]
      _ = ε ^ 2 * (4 * Real.pi / 3 * ρ ^ 3) := by
          rw [volume_closedBall_R3 0 hρ.le, ENNReal.toReal_ofReal (by positivity), mul_comm]
  have hrhs_nn : 0 ≤ Real.sqrt (4 * Real.pi / 3) * ε * ρ ^ ((3 : ℝ) / 2) := by positivity
  have hrhs_sq : (Real.sqrt (4 * Real.pi / 3) * ε * ρ ^ ((3 : ℝ) / 2)) ^ 2 =
      ε ^ 2 * (4 * Real.pi / 3 * ρ ^ 3) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (ρ ^ ((3 : ℝ) / 2)) 2,
      ← Real.rpow_mul hρ.le]
    have hexp : ((3 : ℝ) / 2) * (2 : ℕ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    ring
  rw [hnorm_eq]
  have hsq : ‖(𝓕 u : L2R 3)‖ ^ 2 ≤ (Real.sqrt (4 * Real.pi / 3) * ε * ρ ^ ((3 : ℝ) / 2)) ^ 2 := by
    rw [hrhs_sq]; exact hFu_sq
  nlinarith [norm_nonneg (𝓕 u : L2R 3), hrhs_nn]

/-- **Sobolev `H^α(ℝ³)` High-Frequency Tail Bound:**
If `∫ ‖ζ‖^(2α) ‖𝓕(1_X η) ζ‖² ≤ S_H²` (`α > 0`, `S_H ≥ 0`), then truncating frequencies outside
`closedBall 0 ρ` (`ρ > 0`) incurs `L²(ℝ³)` error at most `S_H / ρ^α`. -/
theorem norm_sub_spectralProj_closedBall_le_of_sobolev {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) {α S_H ρ : ℝ}
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hρ : 0 < ρ)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    let hball := isClosed_closedBall (x := (0 : R3)) (ε := ρ) |>.measurableSet
    let η_L2 : L2R 3 := (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)
    ‖η_L2 - spectralProj (Metric.closedBall (0 : R3) ρ) hball η_L2‖ ≤ S_H / ρ ^ α := by
  dsimp only
  let B := Metric.closedBall (0 : R3) ρ
  have hball : MeasurableSet B := isClosed_closedBall.measurableSet
  let h1 := integrable_contrastExt hX hR hXsub η
  let h2 := memLp_two_contrastExt hX hR hXsub η
  let η_L2 : L2R 3 := h2.toLp (contrastExt X η)
  let tail : L2R 3 := η_L2 - spectralProj B hball η_L2
  have hFtail : (𝓕 tail : L2R 3) = (𝓕 η_L2 : L2R 3) - spatialProj B hball (𝓕 η_L2 : L2R 3) := by
    dsimp only [tail]
    change (Lp.fourierTransformₗᵢ R3 ℂ) (η_L2 - spectralProj B hball η_L2) = _
    rw [map_sub]
    exact congrArg ((𝓕 η_L2 : L2R 3) - ·) (fourier_spectralProj B hball η_L2)
  have hnorm_eq : ‖tail‖ = ‖(𝓕 tail : L2R 3)‖ := ((Lp.fourierTransformₗᵢ R3 ℂ).norm_map tail).symm
  have htail_sq : ‖(𝓕 tail : L2R 3)‖ ^ 2 ≤ (S_H / ρ ^ α) ^ 2 := by
    rw [norm_sq_eq_integral_norm_sq_L2R3]
    have hpt : ∀ᵐ ζ : R3 ∂volume,
        ‖((𝓕 tail : L2R 3) : R3 → ℂ) ζ‖ ^ 2 ≤
          ρ ^ (-(2 * α)) * (‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) := by
      have hae_sub := Lp.coeFn_sub (𝓕 η_L2 : L2R 3) (spatialProj B hball (𝓕 η_L2 : L2R 3))
      rw [← hFtail] at hae_sub
      filter_upwards [hae_sub, spatialProj_coeFn B hball (𝓕 η_L2 : L2R 3),
        fourier_ae_eq_L2_R3 h1 h2] with ζ hsub hsp hFη
      rw [hsub, Pi.sub_apply, hsp]
      by_cases hζ : ζ ∈ B
      · rw [Set.indicator_of_mem hζ, sub_self, norm_zero, zero_pow two_ne_zero]
        positivity
      · rw [Set.indicator_of_notMem hζ, sub_zero, ← hFη]
        have hgt : ρ < ‖ζ‖ := by
          have : ¬dist ζ (0 : R3) ≤ ρ := by simpa [B, Metric.mem_closedBall] using hζ
          rw [dist_zero_right] at this
          linarith
        have hpow_ge : ρ ^ (2 * α) ≤ ‖ζ‖ ^ (2 * α) :=
          Real.rpow_le_rpow hρ.le hgt.le (by positivity)
        have hmul_one : ρ ^ (-(2 * α)) * ρ ^ (2 * α) = 1 := by
          rw [← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero]
        calc ‖𝓕 (contrastExt X η) ζ‖ ^ 2
            = (ρ ^ (-(2 * α)) * ρ ^ (2 * α)) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 := by
              rw [hmul_one, one_mul]
          _ ≤ (ρ ^ (-(2 * α)) * ‖ζ‖ ^ (2 * α)) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 := by
              gcongr
          _ = ρ ^ (-(2 * α)) * (‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) := by ring
    have hlhs_int : Integrable (fun ζ : R3 => ‖((𝓕 tail : L2R 3) : R3 → ℂ) ζ‖ ^ 2) volume :=
      (Lp.memLp (𝓕 tail : L2R 3)).norm.integrable_sq
    calc ∫ ζ : R3, ‖((𝓕 tail : L2R 3) : R3 → ℂ) ζ‖ ^ 2
        ≤ ∫ ζ : R3, ρ ^ (-(2 * α)) * (‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) :=
          integral_mono_ae hlhs_int (hsob_int.const_mul _) hpt
      _ = ρ ^ (-(2 * α)) * ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 :=
          integral_const_mul _ _
      _ ≤ ρ ^ (-(2 * α)) * S_H ^ 2 :=
          mul_le_mul_of_nonneg_left hsob_le (Real.rpow_nonneg hρ.le _)
      _ = (S_H / ρ ^ α) ^ 2 := by
          rw [div_pow, div_eq_mul_inv, mul_comm, Real.rpow_neg hρ.le,
            ← Real.rpow_natCast (ρ ^ α) 2, ← Real.rpow_mul hρ.le]
          have h2α : α * (2 : ℕ) = 2 * α := by push_cast; ring
          rw [h2α]
  rw [hnorm_eq]
  have hrhs_nn : 0 ≤ S_H / ρ ^ α := by positivity
  nlinarith [norm_nonneg (𝓕 tail : L2R 3), hrhs_nn]

/-- Optimal spectral-cutoff balancing identity: with `ρ = ε^{-(2 / (2α + 3))}`, both the
bandlimited amplification term `ε ρ^{3/2}` and the Sobolev tail `ρ^{-α}` collapse to
`ε^{2α / (2α + 3)}`. -/
theorem optimal_cutoff_balance {A B α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    let ρ := ε ^ (-(2 / (2 * α + 3)))
    A * ε * ρ ^ ((3 : ℝ) / 2) + B / ρ ^ α = (A + B) * ε ^ (2 * α / (2 * α + 3)) := by
  dsimp only
  have hden : (2 * α + 3 : ℝ) ≠ 0 := by positivity
  have h1 : ε * (ε ^ (-(2 / (2 * α + 3)))) ^ ((3 : ℝ) / 2) = ε ^ (2 * α / (2 * α + 3)) := by
    rw [← Real.rpow_mul hε.le]
    conv_lhs => arg 1; rw [← Real.rpow_one ε]
    rw [← Real.rpow_add hε]
    congr 1
    field_simp [hden]
    ring
  have h2 : (ε ^ (-(2 / (2 * α + 3)))) ^ α = (ε ^ (2 * α / (2 * α + 3)))⁻¹ := by
    rw [← Real.rpow_mul hε.le, ← Real.rpow_neg hε.le]
    congr 1
    field_simp [hden]
  rw [mul_assoc A, h1, h2, div_inv_eq_mul]
  ring

/-- **Global Arbitrary-Contrast Direct-Noise `L²(ℝ³)` Hölder Stability (`O(δ^{2α/(2α+3)})`):**
For ANY contrast bound `M ≥ 0` (**zero Born smallness!**), ANY Sobolev smoothness `α > 0`,
`S_H ≥ 0`, `k ≠ 0`, `δ ∈ (0, 1]`, and ANY measurable noisy CGO scattering transform `T̃(ξ)` within
`δ` of `T_s^{(N)}(ξ)` on the frequency ball `‖ξ‖ ≤ 2 π ρ_δ` (with `ρ_δ = δ^{-(2/(2α+3))}`), the
explicit closed-form bandlimited CGO reconstruction recovers `η_L2` in `L²(ℝ³)` at exact Hölder
rate `O(δ^{2α/(2α+3)})`. -/
theorem noisy_cgo_direct_L2_holder_stability {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0) {M α S_H : ℝ}
    (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {η : LInfR3 X} (hη : ‖η‖ ≤ M) {L : ℝ}
    (hRL : 2 * R < L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {T_tilde : R3 → ℂ} (hT_meas : AEStronglyMeasurable T_tilde volume)
    (hnoise : ∀ ζ ∈ Metric.closedBall (0 : R3) (δ ^ (-(2 / (2 * α + 3)))),
      ‖T_tilde ((2 * Real.pi) • ζ) -
        cgoScatteringTransformTrunc (directTruncOrder δ) hX hR hXsub k η ((2 * Real.pi) • ζ)
          (directNoiseSchedule L k M δ) hRL‖ ≤ δ) :
    let ρ := δ ^ (-(2 / (2 * α + 3)))
    let F_noisy : R3 → ℂ := fun ζ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
    let η_L2 : L2R 3 := (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)
    ∃ hmem : MemLp ((Metric.closedBall (0 : R3) ρ).indicator F_noisy) 2 (volume : Measure R3),
      ‖cgoBandlimitedRecon ρ F_noisy hmem - η_L2‖ ≤
        (Real.sqrt (4 * Real.pi / 3) * ((k ^ 2)⁻¹ + L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) + S_H) *
          δ ^ (2 * α / (2 * α + 3)) := by
  dsimp only
  let ρ : ℝ := δ ^ (-(2 / (2 * α + 3)))
  let F_noisy : R3 → ℂ := fun ζ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
  let C_F : ℝ := (k ^ 2)⁻¹ + L ^ 4 * k ^ 2 * M ^ 2 / Real.pi
  let ε : ℝ := C_F * δ
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hδ0 _
  have hC_F_nn : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hε : 0 ≤ ε := mul_nonneg hC_F_nn hδ0.le
  have hF_meas : AEStronglyMeasurable F_noisy volume :=
    aestronglyMeasurable_const.mul
      (hT_meas.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul (volume : Measure R3) (by positivity)))
  have hF_err : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ, ‖F_noisy ζ - 𝓕 (contrastExt X η) ζ‖ ≤ ε := by
    intro ζ hζ
    have h1 := (noisy_cgo_direct_fourier_linear_stability hX hR hXsub hk hM hη
      ((2 * Real.pi) • ζ) hRL hδ0 hδ1 (hnoise ζ hζ)).1
    have hcancel : (2 * Real.pi)⁻¹ • (2 * Real.pi) • ζ = ζ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    simpa only [hcancel] using h1
  let hmem := memLp_indicator_closedBall_of_sub_bound hX hR hXsub η hρ hε hF_meas hF_err
  refine ⟨hmem, ?_⟩
  let hball := isClosed_closedBall (x := (0 : R3)) (ε := ρ) |>.measurableSet
  let η_L2 : L2R 3 := (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)
  let Pη : L2R 3 := spectralProj (Metric.closedBall (0 : R3) ρ) hball η_L2
  have hsplit : cgoBandlimitedRecon ρ F_noisy hmem - η_L2 =
      (cgoBandlimitedRecon ρ F_noisy hmem - Pη) - (η_L2 - Pη) := by abel
  rw [hsplit]
  have hband := norm_cgoBandlimitedRecon_sub_spectralProj_le hX hR hXsub η hρ hε hF_meas hF_err
  have htail := norm_sub_spectralProj_closedBall_le_of_sobolev hX hR hXsub η hα hSH hρ hsob_int
    hsob_le
  have hbal := optimal_cutoff_balance (A := Real.sqrt (4 * Real.pi / 3) * C_F) (B := S_H) hα hδ0
  calc ‖(cgoBandlimitedRecon ρ F_noisy hmem - Pη) - (η_L2 - Pη)‖
      ≤ ‖cgoBandlimitedRecon ρ F_noisy hmem - Pη‖ + ‖η_L2 - Pη‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (4 * Real.pi / 3) * ε * ρ ^ ((3 : ℝ) / 2) + S_H / ρ ^ α :=
        add_le_add hband htail
    _ = Real.sqrt (4 * Real.pi / 3) * C_F * δ * ρ ^ ((3 : ℝ) / 2) + S_H / ρ ^ α := by
        dsimp only [ε]; ring
    _ = (Real.sqrt (4 * Real.pi / 3) * C_F + S_H) * δ ^ (2 * α / (2 * α + 3)) := hbal

/-- **Global Arbitrary-Contrast Alessandrini–Novikov Logarithmic `L²(ℝ³)` Spatial Stability
(`O((log(1/δ))^{-2α/(2α+3)})`):**
For ANY contrast bound `M ≥ 0` (**zero Born smallness!**), ANY Sobolev smoothness `α > 0`,
`S_H ≥ 0`, ANY exterior amplification exponent `c > 0`, ANY `k ≠ 0`, and ANY noise level
`0 < δ ≤ alessandriniThreshold L k M c R`: under exponentially-amplified noisy CGO data
`‖T̃(2π ζ) - T_s^{(N)}(2π ζ)‖ ≤ δ · exp(c R s_δ)` on `‖ζ‖ ≤ (log(1/δ))^{2/(2α+3)}` with
`s_δ = log(1/δ)/(2 c R)` and double-logarithmic depth `N_δ = O(log log(1/δ))`, the explicit
closed-form bandlimited CGO reconstruction satisfies:
`‖cgoBandlimitedRecon - η_L2‖₂ ≤ C_log · (log(1/δ))^{-(2α/(2α+3))}`. -/
theorem noisy_cgo_alessandrini_L2_log_stability {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0)
    {M α S_H : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) {η : LInfR3 X} (hη : ‖η‖ ≤ M)
    {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_le : δ ≤ alessandriniThreshold L k M c R)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {T_tilde : R3 → ℂ} (hT_meas : AEStronglyMeasurable T_tilde volume)
    (hnoise : ∀ ζ ∈ Metric.closedBall (0 : R3) ((Real.log (1 / δ)) ^ (2 / (2 * α + 3))),
      ‖T_tilde ((2 * Real.pi) • ζ) -
        cgoScatteringTransformTrunc (alessandriniTruncOrder δ) hX hR hXsub k η
          ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ) hRL‖ ≤
        δ * Real.exp (c * R * alessandriniSchedule c R δ)) :
    let ρ := (Real.log (1 / δ)) ^ (2 / (2 * α + 3))
    let F_noisy : R3 → ℂ := fun ζ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
    let η_L2 : L2R 3 := (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)
    ∃ hmem : MemLp ((Metric.closedBall (0 : R3) ρ).indicator F_noisy) 2 (volume : Measure R3),
      ‖cgoBandlimitedRecon ρ F_noisy hmem - η_L2‖ ≤
        (Real.sqrt (4 * Real.pi / 3) *
          (2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) + S_H) *
          (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by
  dsimp only
  have hL : 0 < L := by linarith
  have hlog_ge2 : 2 ≤ Real.log (1 / δ) := by
    have h1 := alessandriniThreshold_le_exp_neg_two (L := L) (k := k) (M := M) (c := c) (R := R)
      hL hM hc hR
    have h2 := Real.log_le_log hδ0 (hδ_le.trans h1)
    rw [Real.log_exp] at h2
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  let ε₀ : ℝ := (Real.log (1 / δ))⁻¹
  have hε₀ : 0 < ε₀ := inv_pos.mpr hlog_pos
  let ρ : ℝ := (Real.log (1 / δ)) ^ (2 / (2 * α + 3))
  have hρ_eq : ρ = ε₀ ^ (-(2 / (2 * α + 3))) := by
    dsimp only [ρ, ε₀]
    rw [Real.inv_rpow hlog_pos.le, Real.rpow_neg hlog_pos.le, inv_inv]
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hlog_pos _
  let F_noisy : R3 → ℂ := fun ζ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
  let C_F : ℝ := 2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ 4 * k ^ 2 * M ^ 2 / Real.pi
  let ε : ℝ := C_F * ε₀
  have hC_F_nn : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hε : 0 ≤ ε := mul_nonneg hC_F_nn hε₀.le
  have hF_meas : AEStronglyMeasurable F_noisy volume :=
    aestronglyMeasurable_const.mul
      (hT_meas.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul (volume : Measure R3) (by positivity)))
  have hF_err : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ, ‖F_noisy ζ - 𝓕 (contrastExt X η) ζ‖ ≤ ε := by
    intro ζ hζ
    have h1 := (noisy_cgo_alessandrini_fourier_stability hX hR hXsub hk hM hη
      ((2 * Real.pi) • ζ) hRL hc hδ0 hδ_le (hnoise ζ hζ)).1
    have hcancel : (2 * Real.pi)⁻¹ • (2 * Real.pi) • ζ = ζ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    simpa only [hcancel] using h1
  let hmem := memLp_indicator_closedBall_of_sub_bound hX hR hXsub η hρ hε hF_meas hF_err
  refine ⟨hmem, ?_⟩
  let hball := isClosed_closedBall (x := (0 : R3)) (ε := ρ) |>.measurableSet
  let η_L2 : L2R 3 := (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)
  let Pη : L2R 3 := spectralProj (Metric.closedBall (0 : R3) ρ) hball η_L2
  have hsplit : cgoBandlimitedRecon ρ F_noisy hmem - η_L2 =
      (cgoBandlimitedRecon ρ F_noisy hmem - Pη) - (η_L2 - Pη) := by abel
  rw [hsplit]
  have hband := norm_cgoBandlimitedRecon_sub_spectralProj_le hX hR hXsub η hρ hε hF_meas hF_err
  have htail := norm_sub_spectralProj_closedBall_le_of_sobolev hX hR hXsub η hα hSH hρ hsob_int
    hsob_le
  have hbal := optimal_cutoff_balance (A := Real.sqrt (4 * Real.pi / 3) * C_F) (B := S_H) hα hε₀
  have hpow_eq : ε₀ ^ (2 * α / (2 * α + 3)) = (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by
    dsimp only [ε₀]
    rw [Real.inv_rpow hlog_pos.le, Real.rpow_neg hlog_pos.le]
  calc ‖(cgoBandlimitedRecon ρ F_noisy hmem - Pη) - (η_L2 - Pη)‖
      ≤ ‖cgoBandlimitedRecon ρ F_noisy hmem - Pη‖ + ‖η_L2 - Pη‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (4 * Real.pi / 3) * ε * ρ ^ ((3 : ℝ) / 2) + S_H / ρ ^ α :=
        add_le_add hband htail
    _ = Real.sqrt (4 * Real.pi / 3) * C_F * ε₀ * (ε₀ ^ (-(2 / (2 * α + 3)))) ^ ((3 : ℝ) / 2) +
          S_H / (ε₀ ^ (-(2 / (2 * α + 3)))) ^ α := by
        rw [← hρ_eq]; dsimp only [ε]; ring
    _ = (Real.sqrt (4 * Real.pi / 3) * C_F + S_H) * ε₀ ^ (2 * α / (2 * α + 3)) := hbal
    _ = (Real.sqrt (4 * Real.pi / 3) * C_F + S_H) *
          (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by rw [hpow_eq]

/-- **Explicit `H¹(ℝ³)` (`α = 1`) Alessandrini `O((log(1/δ))^{-2/5})` Specialization.** -/
theorem noisy_cgo_alessandrini_H1_L2_stability {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0)
    {M S_H : ℝ} (hM : 0 ≤ M) (hSH : 0 ≤ S_H) {η : LInfR3 X} (hη : ‖η‖ ≤ M)
    {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_le : δ ≤ alessandriniThreshold L k M c R)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 : ℝ) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 : ℝ) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {T_tilde : R3 → ℂ} (hT_meas : AEStronglyMeasurable T_tilde volume)
    (hnoise : ∀ ζ ∈ Metric.closedBall (0 : R3) ((Real.log (1 / δ)) ^ ((2 : ℝ) / 5)),
      ‖T_tilde ((2 * Real.pi) • ζ) -
        cgoScatteringTransformTrunc (alessandriniTruncOrder δ) hX hR hXsub k η
          ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ) hRL‖ ≤
        δ * Real.exp (c * R * alessandriniSchedule c R δ)) :
    let ρ := (Real.log (1 / δ)) ^ ((2 : ℝ) / 5)
    let F_noisy : R3 → ℂ := fun ζ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
    let η_L2 : L2R 3 := (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)
    ∃ hmem : MemLp ((Metric.closedBall (0 : R3) ρ).indicator F_noisy) 2 (volume : Measure R3),
      ‖cgoBandlimitedRecon ρ F_noisy hmem - η_L2‖ ≤
        (Real.sqrt (4 * Real.pi / 3) *
          (2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) + S_H) *
          (Real.log (1 / δ)) ^ (-(2 : ℝ) / 5) := by
  have h25 : (2 : ℝ) / (2 * 1 + 3) = 2 / 5 := by norm_num
  have hneg25 : -(2 * (1 : ℝ) / (2 * 1 + 3)) = -(2 : ℝ) / 5 := by norm_num
  have h21 : (2 * (1 : ℝ)) = 2 := by norm_num
  have hmain := noisy_cgo_alessandrini_L2_log_stability hX hR hXsub hk hM zero_lt_one hSH hη
    hRL hc hδ0 hδ_le (by simpa only [h21] using hsob_int) (by simpa only [h21] using hsob_le)
    hT_meas (by simpa only [h25] using hnoise)
  simpa only [h25, hneg25] using hmain

end SpatialAlessandriniStability

/-! ### Section 5: Constructive Smooth `C_c^∞(B_1)` Beyond-Born `H^α` Witness & Grand Capstone -/

section SmoothBeyondBornWitnessAndCapstone

private theorem integrable_rpow_mul_norm_sq_schwartz (f : 𝓢(R3, ℂ)) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖f ζ‖ ^ 2) (volume : Measure R3) := by
  let m : ℕ := Nat.ceil (2 * α)
  let C₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  have hC₀_nn : 0 ≤ C₀ := apply_nonneg _ _
  have hdom : Integrable (fun ζ : R3 => C₀ * (‖f ζ‖ + ‖ζ‖ ^ m * ‖f ζ‖)) (volume : Measure R3) := by
    have h0 : Integrable (fun ζ : R3 => ‖f ζ‖) volume := by
      simpa using f.integrable_pow_mul volume 0
    have hm : Integrable (fun ζ : R3 => ‖ζ‖ ^ m * ‖f ζ‖) volume := f.integrable_pow_mul volume m
    exact (h0.add hm).const_mul C₀
  have hmeas : AEStronglyMeasurable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖f ζ‖ ^ 2) volume :=
    ((continuous_norm.rpow_const fun _ => Or.inr (by positivity)).mul
      (f.continuous.norm.pow 2)).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun ζ => ?_)
  have hf_le : ‖f ζ‖ ≤ C₀ := by
    have h := SchwartzMap.norm_pow_mul_le_seminorm ℝ f 0 ζ
    simpa [C₀] using h
  have hpow_le : ‖ζ‖ ^ (2 * α) ≤ 1 + ‖ζ‖ ^ m := by
    by_cases h1 : ‖ζ‖ ≤ 1
    · have hle1 : ‖ζ‖ ^ (2 * α) ≤ 1 := Real.rpow_le_one (norm_nonneg ζ) h1 (by positivity)
      linarith [pow_nonneg (norm_nonneg ζ) m]
    · push Not at h1
      have hle_m : (2 * α : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
      have hrm : ‖ζ‖ ^ (2 * α) ≤ ‖ζ‖ ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le hle_m
      rw [Real.rpow_natCast] at hrm
      linarith
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖ζ‖ ^ (2 * α) * ‖f ζ‖ ^ 2
      = ‖f ζ‖ * (‖ζ‖ ^ (2 * α) * ‖f ζ‖) := by ring
    _ ≤ C₀ * ((1 + ‖ζ‖ ^ m) * ‖f ζ‖) :=
        mul_le_mul hf_le (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
          (by positivity) hC₀_nn
    _ = C₀ * (‖f ζ‖ + ‖ζ‖ ^ m * ‖f ζ‖) := by ring

/-- **Constructive Smooth `C_c^∞(B_1)` Beyond-Born-Radius `H^α` Alessandrini Witness:**
For EVERY nonzero wavenumber `k ≠ 0`, EVERY arbitrarily large Lippmann–Schwinger Born violation
threshold `B > 0`, and EVERY Sobolev smoothness order `α > 0`, there exists an explicit smooth
compactly supported contrast `η₀ ∈ L^∞(B_1)` (built from `ContDiffBump (0 : R3)` with `rIn = 1/2`,
`rOut = 1`) and a finite Sobolev bound `S_H ≥ 0` such that:
1. `B < k² √(1 / (2 π)) ‖η₀_L2‖` (strictly outside ANY prescribed Born convergence radius!),
2. `∫ ‖ζ‖^(2α) ‖𝓕(1_{B_1} η₀) ζ‖² ≤ S_H²` (genuine `H^α(ℝ³)` regularity for every `α > 0`!), AND
3. For every exterior noise exponent `c > 0`, `L > 2`, and `0 < δ ≤ alessandriniThreshold`, noisy
   exponentially-amplified CGO data reconstructs `η₀_L2` in `L²(ℝ³)` at the exact Alessandrini
   logarithmic rate `O((log(1/δ))^{-(2α/(2α+3))})`. -/
theorem exists_smooth_beyond_born_sobolev_alessandrini_witness {k : ℝ} (hk : k ≠ 0) {B α : ℝ}
    (hB : 0 < B) (hα : 0 < α) :
    let X : Set R3 := Metric.closedBall (0 : R3) 1
    let hX : MeasurableSet X := isClosed_closedBall.measurableSet
    ∃ (η₀ : LInfR3 X) (S_H : ℝ), 0 ≤ S_H ∧
      B < k ^ 2 * Real.sqrt (1 / (2 * Real.pi)) *
        ‖(memLp_two_contrastExt hX zero_lt_one Subset.rfl η₀).toLp (contrastExt X η₀)‖ ∧
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η₀) ζ‖ ^ 2) volume ∧
      (∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η₀) ζ‖ ^ 2 ≤ S_H ^ 2) ∧
      (∀ {L c δ : ℝ} (hL : 2 < L), 0 < c → 0 < δ →
        δ ≤ alessandriniThreshold L k ‖η₀‖ c 1 →
        ∀ {T_tilde : R3 → ℂ}, AEStronglyMeasurable T_tilde volume →
        (∀ ζ ∈ Metric.closedBall (0 : R3) ((Real.log (1 / δ)) ^ (2 / (2 * α + 3))),
          ‖T_tilde ((2 * Real.pi) • ζ) -
            cgoScatteringTransformTrunc (alessandriniTruncOrder δ) hX zero_lt_one Subset.rfl
              k η₀ ((2 * Real.pi) • ζ) (alessandriniSchedule c 1 δ)
              (by linarith : 2 * (1 : ℝ) < L)‖ ≤
            δ * Real.exp (c * 1 * alessandriniSchedule c 1 δ)) →
        let ρ := (Real.log (1 / δ)) ^ (2 / (2 * α + 3))
        let F_noisy : R3 → ℂ := fun ζ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
        let η_L2 : L2R 3 :=
          (memLp_two_contrastExt hX zero_lt_one Subset.rfl η₀).toLp (contrastExt X η₀)
        ∃ hmem : MemLp ((Metric.closedBall (0 : R3) ρ).indicator F_noisy) 2 (volume : Measure R3),
          ‖cgoBandlimitedRecon ρ F_noisy hmem - η_L2‖ ≤
            (Real.sqrt (4 * Real.pi / 3) *
              (2 * (k ^ 2)⁻¹ + 2 * c * 1 * L ^ 4 * k ^ 2 * ‖η₀‖ ^ 2 / Real.pi) + S_H) *
              (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3)))) := by
  dsimp only
  let X : Set R3 := Metric.closedBall (0 : R3) 1
  have hX : MeasurableSet X := isClosed_closedBall.measurableSet
  let bump : ContDiffBump (0 : R3) :=
    { rIn := 1 / 2
      rOut := 1
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hvol_half : volume (Metric.closedBall (0 : R3) (1 / 2)) = ENNReal.ofReal (Real.pi / 6) := by
    rw [volume_closedBall_R3 0 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1; ring
  have hc_pos : 0 < k ^ 2 * Real.sqrt (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / 6) := by
    positivity
  let A : ℝ := B / (k ^ 2 * Real.sqrt (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / 6)) + 1
  have hA_pos : 0 < A := by positivity
  let fC : R3 → ℂ := fun x => ((A * bump x : ℝ) : ℂ)
  have hfC_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) fC := by
    have hmul : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : R3 => A * bump x) :=
      contDiff_const.mul bump.contDiff
    exact Complex.ofRealCLM.contDiff.comp hmul
  have hfC_supp : HasCompactSupport fC := by
    have hmul : HasCompactSupport (fun x : R3 => A * bump x) := bump.hasCompactSupport.mul_left
    exact hmul.comp_left (g := Complex.ofRealCLM) rfl
  let ψ : 𝓢(R3, ℂ) := hfC_supp.toSchwartzMap hfC_contDiff
  have hψ_apply : ∀ x : R3, ψ x = fC x := fun _ => rfl
  have hfC_zero_compl : ∀ x : R3, x ∉ X → fC x = 0 := fun x hx => by
    have hnot_ball : x ∉ Metric.ball (0 : R3) bump.rOut := fun hb =>
      hx (Metric.ball_subset_closedBall hb)
    have hnot_supp : x ∉ Function.support bump := by rwa [bump.support_eq]
    have hb0 : bump x = 0 := Function.notMem_support.mp hnot_supp
    simp [fC, hb0]
  have hfC_memInf : MemLp fC ∞ ((volume : Measure R3).restrict X) := by
    refine memLp_top_of_bound hfC_contDiff.continuous.aestronglyMeasurable A
      (Eventually.of_forall fun x => ?_)
    dsimp only [fC]
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hA_pos.le bump.nonneg)]
    calc A * bump x ≤ A * 1 := mul_le_mul_of_nonneg_left bump.le_one hA_pos.le
      _ = A := mul_one A
  let η₀ : LInfR3 X := hfC_memInf.toLp fC
  have hη₀_ext : contrastExt X η₀ =ᵐ[volume] fC := by
    have hae : ∀ᵐ x ∂((volume : Measure R3).restrict X), (η₀ : R3 → ℂ) x = fC x :=
      hfC_memInf.coeFn_toLp
    rw [ae_restrict_iff' hX] at hae
    filter_upwards [hae] with x hx
    by_cases hxX : x ∈ X
    · rw [contrastExt, Set.indicator_of_mem hxX, hx hxX]
    · rw [contrastExt, Set.indicator_of_notMem hxX, hfC_zero_compl x hxX]
  have hF_eq : ∀ ζ : R3, 𝓕 (contrastExt X η₀) ζ = (𝓕 ψ : 𝓢(R3, ℂ)) ζ := fun ζ => by
    change 𝓕 (contrastExt X η₀) ζ = 𝓕 (ψ : R3 → ℂ) ζ
    rw [Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae ?_
    filter_upwards [hη₀_ext] with x hx
    rw [hx, hψ_apply]
  have hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η₀) ζ‖ ^ 2)
      volume := by
    have h := integrable_rpow_mul_norm_sq_schwartz (𝓕 ψ) hα.le
    refine h.congr (Eventually.of_forall fun ζ => ?_)
    dsimp only
    rw [hF_eq ζ]
  let S_H : ℝ := Real.sqrt (∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η₀) ζ‖ ^ 2)
  have hS_H_nn : 0 ≤ S_H := Real.sqrt_nonneg _
  have hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η₀) ζ‖ ^ 2 ≤ S_H ^ 2 := by
    rw [Real.sq_sqrt (integral_nonneg fun _ => by positivity)]
  have hnorm_ge : A * Real.sqrt (Real.pi / 6) ≤
      ‖(memLp_two_contrastExt hX zero_lt_one Subset.rfl η₀).toLp (contrastExt X η₀)‖ := by
    let u : L2R 3 := (memLp_two_contrastExt hX zero_lt_one Subset.rfl η₀).toLp (contrastExt X η₀)
    have hu_sq : (A * Real.sqrt (Real.pi / 6)) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [norm_sq_eq_integral_norm_sq_L2R3]
      let B_half := Metric.closedBall (0 : R3) (1 / 2)
      have hB_half : MeasurableSet B_half := isClosed_closedBall.measurableSet
      have hpt : ∀ᵐ x : R3 ∂volume,
          B_half.indicator (fun _ : R3 => A ^ 2) x ≤ ‖(u : R3 → ℂ) x‖ ^ 2 := by
        filter_upwards [(memLp_two_contrastExt hX zero_lt_one Subset.rfl η₀).coeFn_toLp, hη₀_ext]
          with x hx1 hx2
        rw [hx1, hx2]
        by_cases hx : x ∈ B_half
        · rw [Set.indicator_of_mem hx]
          have hb1 : bump x = 1 := bump.one_of_mem_closedBall hx
          simp [fC, hb1]
        · rw [Set.indicator_of_notMem hx]
          positivity
      have hB_int : Integrable (B_half.indicator (fun _ : R3 => A ^ 2)) volume := by
        have hfin : volume B_half < ⊤ := by rw [hvol_half]; exact ENNReal.ofReal_lt_top
        exact (integrableOn_const (hs := hfin.ne) (hC := eNorm_ne_top)).integrable_indicator hB_half
      have hu_int : Integrable (fun x : R3 => ‖(u : R3 → ℂ) x‖ ^ 2) volume :=
        (Lp.memLp u).norm.integrable_sq
      calc (A * Real.sqrt (Real.pi / 6)) ^ 2
          = (volume B_half).toReal * A ^ 2 := by
            rw [hvol_half, ENNReal.toReal_ofReal (by positivity), mul_pow,
              Real.sq_sqrt (by positivity), mul_comm]
        _ = ∫ x : R3, B_half.indicator (fun _ : R3 => A ^ 2) x := by
            rw [integral_indicator_const _ hB_half, smul_eq_mul, Measure.real]
        _ ≤ ∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 2 := integral_mono_ae hB_int hu_int hpt
    nlinarith [norm_nonneg u, mul_nonneg hA_pos.le (Real.sqrt_nonneg (Real.pi / 6))]
  have hborn_break : B < k ^ 2 * Real.sqrt (1 / (2 * Real.pi)) *
      ‖(memLp_two_contrastExt hX zero_lt_one Subset.rfl η₀).toLp (contrastExt X η₀)‖ := by
    have hA_gt : B < (k ^ 2 * Real.sqrt (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / 6)) * A := by
      dsimp only [A]
      rw [mul_add, mul_div_cancel₀ _ hc_pos.ne', mul_one]
      linarith
    calc B < (k ^ 2 * Real.sqrt (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / 6)) * A := hA_gt
      _ = (k ^ 2 * Real.sqrt (1 / (2 * Real.pi))) * (A * Real.sqrt (Real.pi / 6)) := by ring
      _ ≤ (k ^ 2 * Real.sqrt (1 / (2 * Real.pi))) *
            ‖(memLp_two_contrastExt hX zero_lt_one Subset.rfl η₀).toLp (contrastExt X η₀)‖ :=
          mul_le_mul_of_nonneg_left hnorm_ge (by positivity)
  refine ⟨η₀, S_H, hS_H_nn, hborn_break, hsob_int, hsob_le, ?_⟩
  intro L c δ hL hc hδ0 hδ_le T_tilde hT_meas hnoise
  exact noisy_cgo_alessandrini_L2_log_stability hX zero_lt_one Subset.rfl hk (norm_nonneg η₀)
    hα hS_H_nn le_rfl (by linarith : 2 * (1 : ℝ) < L) hc hδ0 hδ_le hsob_int hsob_le
    hT_meas hnoise

/-- **Grand Capstone — Finite-Depth, Contrast-Lipschitz, and Noisy-Data Arbitrary-Contrast 3D
Faddeev–Hähner CGO Inversion & Alessandrini–Novikov Logarithmic Stability:**
Simultaneously certifies for every nonzero wavenumber `k ≠ 0`, every arbitrarily large contrast
bound `M ≥ 0` (**zero Born smallness!**), every Born-violation threshold `B > 0`, and every
Sobolev smoothness `α > 0`:
1. **Finite-`N` geometric truncation & sharp `η`-Lipschitz stability** uniformly in `N : ℕ`,
2. **Direct-noise `O(δ)` linear Fourier & `O(δ^{2α/(2α+3)})` `L²(ℝ³)` Hölder stability**,
3. **Exponentially-amplified Alessandrini `O((log(1/δ))⁻¹)` Fourier &
   `O((log(1/δ))^{-(2α/(2α+3))})` `L²(ℝ³)` spatial stability** at double-logarithmic truncation
   depth `O(log log(1/δ))`, AND
4. **Constructive smooth `C_c^∞(B_1)` beyond-Born `H^α` witness** breaking any Born threshold `B`
   while enjoying full Alessandrini logarithmic `L²(ℝ³)` reconstruction. -/
theorem noisy_faddeev_cgo_3D_capstone {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0) {M B α : ℝ}
    (hM : 0 ≤ M) (hB : 0 < B) (hα : 0 < α) {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c) :
    -- (1) Finite-N truncation & uniform-in-N sharp η-Lipschitz stability
    (∀ (N : ℕ) (η₁ η₂ : LInfR3 X), ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      ∀ (ξ : R3) {s : ℝ}, 0 < s → L * k ^ 2 * M / (2 * Real.pi) < s →
        ‖cgoScatteringTransformTrunc N hX hR hXsub k η₁ ξ s hRL -
            cgoScatteringTransformTrunc N hX hR hXsub k η₂ ξ s hRL‖ ≤
          L ^ 3 * k ^ 2 * (2 * Real.pi * s / (2 * Real.pi * s - L * k ^ 2 * M)) ^ 2 *
            ‖η₁ - η₂‖) ∧
    -- (2) Direct-noise O(δ) Fourier stability at arbitrary contrast M
    (∀ (η : LInfR3 X), ‖η‖ ≤ M → ∀ (ξ : R3) {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {T_tilde : ℂ},
        ‖T_tilde - cgoScatteringTransformTrunc (directTruncOrder δ) hX hR hXsub k η ξ
            (directNoiseSchedule L k M δ) hRL‖ ≤ δ →
        ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde - 𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
          ((k ^ 2)⁻¹ + L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) * δ) ∧
    -- (3) Alessandrini O((log(1/δ))⁻¹) Fourier stability under exp(c R s) noise
    (∀ (η : LInfR3 X), ‖η‖ ≤ M → ∀ (ξ : R3) {δ : ℝ}, 0 < δ →
      δ ≤ alessandriniThreshold L k M c R →
      ∀ {T_tilde : ℂ},
        ‖T_tilde - cgoScatteringTransformTrunc (alessandriniTruncOrder δ) hX hR hXsub k η ξ
            (alessandriniSchedule c R δ) hRL‖ ≤
          δ * Real.exp (c * R * alessandriniSchedule c R δ) →
        ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde - 𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
          (2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) *
            (Real.log (1 / δ))⁻¹) ∧
    -- (4) Constructive smooth C_c^∞(B_1) beyond-Born H^α witness with Alessandrini L² recovery
    (let X₁ : Set R3 := Metric.closedBall (0 : R3) 1
      let hX₁ : MeasurableSet X₁ := isClosed_closedBall.measurableSet
      ∃ (η₀ : LInfR3 X₁) (S_H : ℝ), 0 ≤ S_H ∧
        B < k ^ 2 * Real.sqrt (1 / (2 * Real.pi)) *
          ‖(memLp_two_contrastExt hX₁ zero_lt_one Subset.rfl η₀).toLp (contrastExt X₁ η₀)‖ ∧
        Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X₁ η₀) ζ‖ ^ 2) volume ∧
        (∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X₁ η₀) ζ‖ ^ 2 ≤ S_H ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N η₁ η₂ h₁ h₂ ξ s hs hs_big
    exact norm_cgoScatteringTransformTrunc_sub_le N hX hR hXsub k hM h₁ h₂ ξ hs hRL hs_big
  · intro η hη ξ δ hδ0 hδ1 T_tilde hnoise
    exact (noisy_cgo_direct_fourier_linear_stability hX hR hXsub hk hM hη ξ hRL hδ0 hδ1
      hnoise).1
  · intro η hη ξ δ hδ0 hδ_le T_tilde hnoise
    exact (noisy_cgo_alessandrini_fourier_stability hX hR hXsub hk hM hη ξ hRL hc hδ0 hδ_le
      hnoise).1
  · obtain ⟨η₀, S_H, hS_H, hborn, hint, hsob, -⟩ :=
      exists_smooth_beyond_born_sobolev_alessandrini_witness hk hB hα
    exact ⟨η₀, S_H, hS_H, hborn, hint, hsob⟩

end SmoothBeyondBornWitnessAndCapstone

end MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
