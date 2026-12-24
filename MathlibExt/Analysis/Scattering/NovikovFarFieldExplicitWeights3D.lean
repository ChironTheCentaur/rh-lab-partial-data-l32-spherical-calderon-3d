/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
public import MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D

/-!
# Complex-direction pairings as explicit plane-wave far-field sums (3D)

For two CGO directions `ζ, ζ'` (`ζ · ζ = ζ' · ζ' = k²`, `Im ζ, Im ζ' ≠ 0`), the pairing
`P(ζ', ζ) = (k²/4π) ∫_X e^{iζ'·y} η(y) (U₀ e^{iζ·})(y) dy`
(the complex-direction continuation of the far-field pattern) is approximated by an **explicit**
double sum of measured plane-wave far fields:

`∑_{i < M'} ∑_{j < M} g'_i g_j A(-θ'_i; θ_j)`,

with the explicit directions `θ_j = quadDir ζ M j`, `θ'_i = quadDir ζ' M' i` and weights
`g_j = quadWeight M N τ j`, `g'_i = quadWeight M' N' τ' i` of `CGOPlaneWaveQuadrature3D`, and an
explicit error bound

`(k²/4π) ‖pairCLM η‖ ‖U₀‖ |X| (E' B + (B' + E') E)`,

where `|X|^{1/2}` is the `L²(X)` norm of `1`, `B = exp (‖Im ζ‖ R)`, `B' = exp (‖Im ζ'‖ R)`, and
`E, E'` are the explicit plane-wave errors `cgoQuadError` (which tend to `0`).

## Main results

1. `cgoHerglotzL2`: the explicit finite Herglotz field `∑_j g_j e^{ik⟨·,θ_j⟩}` in `L²(X)`.
2. `norm_cgoPlaneWaveL2_sub_cgoHerglotzL2_le`:
   `‖e^{iζ·} - ∑_j g_j e^{ik⟨·,θ_j⟩}‖_{L²(X)} ≤ |X|^{1/2} E`.
3. `norm_cgoPlaneWaveL2_le`: `‖e^{iζ·}‖_{L²(X)} ≤ |X|^{1/2} exp (‖Im ζ‖ R)`.
4. `cgoHerglotz_pairing_eq_farFieldData`: the pairing of the two explicit Herglotz fields is
   exactly the double far-field sum.
5. `norm_cgoPairing_sub_explicitFarFieldSum_le`: the explicit error bound.
6. `tendsto_explicitFarFieldSum`: with `M = M' = 2N + 1` and `N' = N`, the explicit far-field sums
   converge to `P(ζ', ζ)` as `N → ∞`.

## Scope

This makes explicit the pairings in which both fields are CGO plane waves. The Novikov
solution `V_s` in `t_η` is not a plane wave; turning its pairing into data is a separate step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace
open MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D

namespace MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D

variable {X : Set R3}

/-- `|X|^{1/2}`, the `L²(X)` norm bound of a function bounded by `1`. -/
def sqrtVol (X : Set R3) : ℝ :=
  (measureUnivNNReal ((volume : Measure R3).restrict X) ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0)

theorem sqrtVol_nonneg (X : Set R3) : 0 ≤ sqrtVol X := NNReal.coe_nonneg _

/-- The explicit finite Herglotz field `∑_{j < M} g_j e^{ik⟨·, θ_j⟩}` approximating `e^{iζ·x}`. -/
def cgoHerglotzL2 (k : ℝ) (ζ : ComplexVec3) (N M : ℕ) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) : L2X X :=
  herglotzL2 k (range M) (quadDir ζ M) (quadWeight M N (cgoTau ζ k)) hXsub

/-- **`L²(X)` error of the explicit weights.** -/
theorem norm_cgoPlaneWaveL2_sub_cgoHerglotzL2_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) {ζ : ComplexVec3}
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im ≠ 0) {N M : ℕ} (hM : 2 * N + 1 ≤ M) :
    ‖cgoPlaneWaveL2 ζ hX hXsub - cgoHerglotzL2 k ζ N M hXsub‖ ≤
      sqrtVol X * cgoQuadError ζ k R N := by
  have := isFiniteMeasure_restrict_X hXsub
  refine Lp.norm_le_of_ae_bound (quadError_nonneg _ _ _) ?_
  filter_upwards [Lp.coeFn_sub (cgoPlaneWaveL2 ζ hX hXsub) (cgoHerglotzL2 k ζ N M hXsub),
    cgoPlaneWaveL2_ae ζ hX hXsub, herglotzL2_ae k hXsub (range M) (quadDir ζ M)
      (quadWeight M N (cgoTau ζ k)), ae_restrict_mem hX] with y h1 h2 h3 hy
  rw [h1, Pi.sub_apply, h2]
  change ‖cgoPlaneWave ζ y - (herglotzL2 k (range M) (quadDir ζ M)
    (quadWeight M N (cgoTau ζ k)) hXsub : R3 → ℂ) y‖ ≤ _
  rw [h3]
  have hyR : ‖y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hXsub hy
  exact norm_cgoPlaneWave_sub_quad_le hk hζ him hM hyR

/-- `‖e^{iζ·}‖_{L²(X)} ≤ |X|^{1/2} exp (‖Im ζ‖ R)`. -/
theorem norm_cgoPlaneWaveL2_le (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (ζ : ComplexVec3) :
    ‖cgoPlaneWaveL2 ζ hX hXsub‖ ≤ sqrtVol X * Real.exp (‖ζ.im‖ * R) := by
  have := isFiniteMeasure_restrict_X hXsub
  refine Lp.norm_le_of_ae_bound (Real.exp_pos _).le ?_
  filter_upwards [cgoPlaneWaveL2_ae ζ hX hXsub, ae_restrict_mem hX] with y h hy
  rw [h]
  exact norm_cgoPlaneWave_le_of_mem hXsub ζ hy

/-- **The two explicit Herglotz fields pair to the explicit double far-field sum.** -/
theorem cgoHerglotz_pairing_eq_farFieldData (k : ℝ) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ζ ζ' : ComplexVec3) (N M N' M' : ℕ) :
    ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        pairCLM η (cgoHerglotzL2 k ζ' N' M' hXsub)
          (physTotalCLM k hX hR hXsub η hunit (cgoHerglotzL2 k ζ N M hXsub)) =
      ∑ i ∈ range M', ∑ j ∈ range M, quadWeight M' N' (cgoTau ζ' k) i *
        quadWeight M N (cgoTau ζ k) j *
          farFieldData k hX hR hXsub η (-quadDir ζ' M' i) (quadDir ζ M j) := by
  rw [← integral_pairing_eq_pairCLM k hX hR hXsub η hunit]
  exact herglotz_pairing_eq_farFieldData k hX hR hXsub η hunit (range M') (quadDir ζ' M')
    (quadWeight M' N' (cgoTau ζ' k)) (range M) (quadDir ζ M) (quadWeight M N (cgoTau ζ k))

/-- Bilinear perturbation bound for `(a, b) ↦ P a (U b)`, for any bounded bilinear form `P`
and bounded operator `U` on a normed space. -/
theorem norm_bilin_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E →L[ℂ] E →L[ℂ] ℂ) (U : E →L[ℂ] E) (a a' b b' : E) :
    ‖P a (U b) - P a' (U b')‖ ≤ ‖P‖ * ‖U‖ * (‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖) := by
  have e1 : P (a - a') (U b) = P a (U b) - P a' (U b) := by
    rw [map_sub]; rfl
  have e2 : P a' (U (b - b')) = P a' (U b) - P a' (U b') := by
    rw [map_sub, map_sub]
  have hsplit : P a (U b) - P a' (U b') = P (a - a') (U b) + P a' (U (b - b')) := by
    rw [e1, e2]; ring
  have h1 : ‖P (a - a') (U b)‖ ≤ ‖P‖ * ‖U‖ * (‖a - a'‖ * ‖b‖) := by
    calc ‖P (a - a') (U b)‖ ≤ ‖P‖ * ‖a - a'‖ * ‖U b‖ := P.le_opNorm₂ _ _
      _ ≤ ‖P‖ * ‖a - a'‖ * (‖U‖ * ‖b‖) := by gcongr; exact U.le_opNorm b
      _ = ‖P‖ * ‖U‖ * (‖a - a'‖ * ‖b‖) := by ring
  have h2 : ‖P a' (U (b - b'))‖ ≤ ‖P‖ * ‖U‖ * (‖a'‖ * ‖b - b'‖) := by
    calc ‖P a' (U (b - b'))‖ ≤ ‖P‖ * ‖a'‖ * ‖U (b - b')‖ := P.le_opNorm₂ _ _
      _ ≤ ‖P‖ * ‖a'‖ * (‖U‖ * ‖b - b'‖) := by gcongr; exact U.le_opNorm _
      _ = ‖P‖ * ‖U‖ * (‖a'‖ * ‖b - b'‖) := by ring
  rw [hsplit]
  calc ‖P (a - a') (U b) + P a' (U (b - b'))‖
      ≤ ‖P (a - a') (U b)‖ + ‖P a' (U (b - b'))‖ := norm_add_le _ _
    _ ≤ _ := by rw [mul_add]; exact add_le_add h1 h2

/-- Scaled bilinear perturbation bound with the four factor bounds as hypotheses. -/
theorem norm_smul_bilin_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E →L[ℂ] E →L[ℂ] ℂ) (U : E →L[ℂ] E) {c : ℝ} (hc : 0 ≤ c) {a a' b b' : E}
    {m e e' β β' : ℝ} (hm : 0 ≤ m) (he' : 0 ≤ e')
    (ha : ‖a - a'‖ ≤ m * e') (hb : ‖b - b'‖ ≤ m * e) (hbn : ‖b‖ ≤ m * β)
    (han : ‖a‖ ≤ m * β') :
    ‖(c : ℂ) * P a (U b) - (c : ℂ) * P a' (U b')‖ ≤
      c * ‖P‖ * ‖U‖ * (m ^ 2 * (e' * β + (β' + e') * e)) := by
  have ha'n : ‖a'‖ ≤ m * (β' + e') := by
    have h := norm_sub_le a (a - a')
    rw [sub_sub_cancel] at h
    nlinarith
  have hinner : ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ ≤ m ^ 2 * (e' * β + (β' + e') * e) := by
    calc ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖
        ≤ (m * e') * (m * β) + (m * (β' + e')) * (m * e) := by
          gcongr
          exact (norm_nonneg _).trans ha'n
      _ = m ^ 2 * (e' * β + (β' + e') * e) := by ring
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have hP := norm_bilin_sub_le P U a a' b b'
  calc c * ‖P a (U b) - P a' (U b')‖
      ≤ c * (‖P‖ * ‖U‖ * (‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖)) := by gcongr
    _ ≤ c * (‖P‖ * ‖U‖ * (m ^ 2 * (e' * β + (β' + e') * e))) := by gcongr
    _ = _ := by ring

/-- **Explicit far-field formula for complex-direction pairings, with error bound.** For
non-resonant `η ∈ L^∞(X)`, `k > 0`, CGO directions `ζ, ζ'` with nonzero imaginary parts,
`M ≥ 2N + 1`, `M' ≥ 2N' + 1`:
`‖(k²/4π) ∫_X e^{iζ'·y} η (U₀ e^{iζ·})(y) dy - ∑_{i<M'} ∑_{j<M} g'_i g_j A(-θ'_i; θ_j)‖`
`≤ (k²/4π) ‖pairCLM η‖ ‖U₀‖ |X| (E' B + (B' + E') E)`. -/
theorem norm_cgoPairing_sub_explicitFarFieldSum_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {ζ ζ' : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im ≠ 0)
    (hζ' : cdot ζ' ζ' = (k : ℂ) ^ 2) (him' : ζ'.im ≠ 0) {N M N' M' : ℕ}
    (hM : 2 * N + 1 ≤ M) (hM' : 2 * N' + 1 ≤ M') :
    ‖((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * (∫ y in X, cgoPlaneWaveL2 ζ' hX hXsub y *
          (η y * physTotal k hX hR hXsub η (cgoPlaneWaveL2 ζ hX hXsub) y)) -
        ∑ i ∈ range M', ∑ j ∈ range M, quadWeight M' N' (cgoTau ζ' k) i *
          quadWeight M N (cgoTau ζ k) j *
            farFieldData k hX hR hXsub η (-quadDir ζ' M' i) (quadDir ζ M j)‖ ≤
      k ^ 2 / (4 * Real.pi) * ‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ *
        (sqrtVol X ^ 2 * (cgoQuadError ζ' k R N' * Real.exp (‖ζ.im‖ * R) +
          (Real.exp (‖ζ'.im‖ * R) + cgoQuadError ζ' k R N') * cgoQuadError ζ k R N)) := by
  rw [integral_pairing_eq_pairCLM k hX hR hXsub η hunit,
    ← cgoHerglotz_pairing_eq_farFieldData k hX hR hXsub η hunit ζ ζ' N M N' M']
  exact norm_smul_bilin_sub_le (pairCLM η) (physTotalCLM k hX hR hXsub η hunit)
    (by positivity) (sqrtVol_nonneg X) (quadError_nonneg _ _ _)
    (norm_cgoPlaneWaveL2_sub_cgoHerglotzL2_le hk hX hXsub hζ' him' hM')
    (norm_cgoPlaneWaveL2_sub_cgoHerglotzL2_le hk hX hXsub hζ him hM)
    (norm_cgoPlaneWaveL2_le hX hXsub ζ) (norm_cgoPlaneWaveL2_le hX hXsub ζ')

/-- **The explicit far-field sums converge to the complex-direction pairing.** With
`M = M' = 2N + 1` and `N' = N`, as `N → ∞`
`∑_{i,j ≤ 2N} g'_i g_j A(-θ'_i; θ_j) → (k²/4π) ∫_X e^{iζ'·y} η (U₀ e^{iζ·})(y) dy`. -/
theorem tendsto_explicitFarFieldSum {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {ζ ζ' : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im ≠ 0)
    (hζ' : cdot ζ' ζ' = (k : ℂ) ^ 2) (him' : ζ'.im ≠ 0) :
    Tendsto (fun N : ℕ => ∑ i ∈ range (2 * N + 1), ∑ j ∈ range (2 * N + 1),
        quadWeight (2 * N + 1) N (cgoTau ζ' k) i * quadWeight (2 * N + 1) N (cgoTau ζ k) j *
          farFieldData k hX hR hXsub η (-quadDir ζ' (2 * N + 1) i) (quadDir ζ (2 * N + 1) j))
      atTop (𝓝 (((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * ∫ y in X, cgoPlaneWaveL2 ζ' hX hXsub y *
          (η y * physTotal k hX hR hXsub η (cgoPlaneWaveL2 ζ hX hXsub) y))) := by
  have hE := tendsto_cgoQuadError ζ k R
  have hE' := tendsto_cgoQuadError ζ' k R
  have hbound : Tendsto (fun N : ℕ => k ^ 2 / (4 * Real.pi) * ‖pairCLM η‖ *
      ‖physTotalCLM k hX hR hXsub η hunit‖ * (sqrtVol X ^ 2 *
        (cgoQuadError ζ' k R N * Real.exp (‖ζ.im‖ * R) + (Real.exp (‖ζ'.im‖ * R) +
          cgoQuadError ζ' k R N) * cgoQuadError ζ k R N))) atTop (𝓝 0) := by
    have := ((hE'.mul_const (Real.exp (‖ζ.im‖ * R))).add
      ((hE'.const_add (Real.exp (‖ζ'.im‖ * R))).mul hE)).const_mul (sqrtVol X ^ 2)
      |>.const_mul (k ^ 2 / (4 * Real.pi) * ‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hbound
  rw [norm_sub_rev]
  exact norm_cgoPairing_sub_explicitFarFieldSum_le hk hX hR hXsub η hunit hζ him hζ' him'
    (le_refl _) (le_refl _)

end MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
