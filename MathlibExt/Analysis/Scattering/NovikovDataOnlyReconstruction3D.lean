/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NovikovHEquation3D

/-!
# Reconstruction of `𝓕(1_X η)` from far-field data only (NB-4)

`NovikovHEquation3D` writes the CGO datum `t_η` through Novikov's `h`-equation whose coefficients
are complex-wave pairings `cwPair μ' μ = ∫_X e^{iμ'·y} η U₀(e^{iμ·})`. This file replaces every such
coefficient by a function of the measured far-field pattern `A : ℝ³ → ℝ³ → ℂ` alone and assembles a
reconstruction map that takes **only** `A` as input.

* `dataSum k μ' μ N A`: a finite double sum of values of `A` with explicit directions and weights.
  For `Im μ ≠ 0` they are the Jacobi–Anger rule of `CGOPlaneWaveQuadrature3D` (`2N + 1` nodes); for
  real `μ` (`μ · μ = k²`, so `e^{iμ·x}` is the plane wave in direction `μ/k`) a single node with
  weight `1`. The same on the `μ'` side.
* `dataPair k A μ' μ = (4π/k²) lim_N dataSum k μ' μ N A`.
* `dataPair_farFieldData`: for the far field of any non-resonant `η ∈ L^∞(X)` and any
  `μ · μ = μ' · μ' = k²`, `dataPair = cwPair` (`tendsto_dataSum` gives the convergence, with the
  explicit error of `norm_smul_bilin_sub_le`).
* `solveCGO`: from a free term, coefficients and densities, the value
  `P₀ + Σᵢ ∫ K_i P_i k² h` at a solution `h` of the `h`-equation in the growth class (any solution;
  `0` if there is none).
* `dataCGO k R hL a χ A ξ₀ s`: `solveCGO` with the data coefficients at `ζ = ζ₂(ξ₀, k, s)`.
  **Its type mentions no contrast and no domain `X`**: inputs are `(k, R, L, a, χ)`, the data `A`,
  `ξ₀` and `s`.
* `dataReconstruction k R hL a χ A ξ₀ = lim_{s → ∞} dataCGO k R hL a χ A ξ₀ s`.
* `dataReconstruction_congr`: the map reads `A` only at pairs of **unit** vectors, so it is a
  function of the restriction of `A` to `S² × S²` (`qDir_unit`).

## Main results

* `dataCGO_eq`: for passive bounded `η` and `s` above `L k² ‖η‖ / 2π`,
  `dataCGO … (farFieldData η) ξ₀ s = (k²)⁻¹ t_η(ξ₀, k, s)`.
* `norm_dataCGO_sub_fourier_le`: `‖dataCGO … - 𝓕(1_X η)(ξ₀/2π)‖ ≤ L⁴ k² ‖η‖² / (2πs - L k² ‖η‖)`.
  The rate is in `s` only, for exact data: the threshold and the constant involve `‖η‖_∞` (the
  bound is increasing in `‖η‖`, so an a-priori bound `M ≥ ‖η‖` may replace it above `M`'s
  threshold), and the inner limits (`N → ∞` in `dataPair`, the continuation of `A` to complex
  directions, which is exponentially unstable) carry no rate.
* `physical_diffraction_tomography_dataOnly_3D`: **for every passive `η ∈ L^∞(X)`, `X ⊆ B̄(0, R)`,
  and every `ξ₀`, `dataReconstruction k R hL a χ (farFieldData η) ξ₀ = 𝓕(1_X η)(ξ₀/2π)`**, and the
  `s`-family converges with that rate. The parameters `(L, a, r, χ)` are fixed before `η`
  (any cutoff with the stated support conditions); none of them depends on `η`.
* `physical_diffraction_tomography_dataOnly_sphere_3D`: the same identity for **every**
  `A : ℝ³ → ℝ³ → ℂ` that agrees with the far-field pattern of `η` on `S² × S²`, i.e. the
  reconstruction is a function of the measurable data alone.

## Scope

The reconstruction map is a definite function of the data, but not an algorithm: it uses limits
(`limUnder`) and selects a solution of the `h`-equation by choice. Since that equation is uniquely
solvable in the growth class above the threshold, the value does not depend on the choice. Noise is
not treated: the data are exact far fields of a passive bounded contrast. The class is passive
`L^∞` contrasts supported in a known ball, at one fixed `k > 0`. This formalizes Novikov's
data-only route in a variant of our own: the strategy (a linear integral equation, with
coefficients read off the far field, for a Faddeev-type amplitude, then `|Im ζ| → ∞`) is
Novikov's, but the equation here is not Novikov 2005 (math-ph/0505033) eq. (2.20). That equation
lives on the real sphere `S²_{√E}` with a step-function kernel and the 2005 reconstruction is
approximate as `E → ∞`; ours lives on six cube faces `× ℝ²`, with the face densities of Hähner's
periodic `G_ζ - Φ_k` as kernel, complex-direction coefficients, and is exact at fixed `k`. The
result (exact reconstruction of `𝓕(1_X η)` at one fixed energy from far-field data) is known; it
is not new mathematics. Normalisation: `𝓕(1_X η)(ξ₀/2π) = ∫ e^{-iξ₀·x} η(x) dx`, which is
`(2π)³ v̂(-ξ₀)` in Novikov's convention `v̂(p) = (2π)⁻³ ∫ e^{ipx} v(x) dx`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D

open MeasureTheory Filter Topology Metric Set Finset
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D
open MathlibExt.Analysis.Scattering.NovikovHEquation3D
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum

variable {X : Set R3}

/-! ### Section 1: data sums for every complex wave on the sphere -/

section DataPair

/-- Quadrature nodes: one node for a real wave vector, `2N + 1` Jacobi–Anger nodes otherwise. -/
def qSet (μ : ComplexVec3) (N : ℕ) : Finset ℕ :=
  if μ.im = 0 then {0} else range (2 * N + 1)

/-- Quadrature directions: `μ/k` for a real wave vector, `quadDir` otherwise. -/
def qDir (k : ℝ) (μ : ComplexVec3) (N j : ℕ) : R3 :=
  if μ.im = 0 then k⁻¹ • μ.re else quadDir μ (2 * N + 1) j

/-- Quadrature weights: `1` for a real wave vector, `quadWeight` otherwise. -/
def qWt (k : ℝ) (μ : ComplexVec3) (N j : ℕ) : ℂ :=
  if μ.im = 0 then 1 else quadWeight (2 * N + 1) N (cgoTau μ k) j

/-- Quadrature error: `0` for a real wave vector, `cgoQuadError` otherwise. -/
def qErr (k R : ℝ) (μ : ComplexVec3) (N : ℕ) : ℝ :=
  if μ.im = 0 then 0 else cgoQuadError μ k R N

/-- **The data sum.** A finite double sum of values of the far-field pattern `A`, with directions
and weights that depend on `(k, μ', μ, N)` only. -/
def dataSum (k : ℝ) (μ' μ : ComplexVec3) (N : ℕ) (A : R3 → R3 → ℂ) : ℂ :=
  ∑ i ∈ qSet μ' N, ∑ j ∈ qSet μ N,
    qWt k μ' N i * qWt k μ N j * A (-qDir k μ' N i) (qDir k μ N j)

/-- **The complex-wave pairing read off the far-field pattern:**
`dataPair k A μ' μ = (4π/k²) lim_N dataSum k μ' μ N A`. -/
def dataPair (k : ℝ) (A : R3 → R3 → ℂ) (μ' μ : ComplexVec3) : ℂ :=
  ((4 * Real.pi / k ^ 2 : ℝ) : ℂ) * limUnder atTop (fun N : ℕ => dataSum k μ' μ N A)

/-- The explicit finite Herglotz field of the quadrature rule. -/
def qHerglotzL2 (k : ℝ) (μ : ComplexVec3) (N : ℕ) {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) :
    L2X X :=
  herglotzL2 k (qSet μ N) (qDir k μ N) (qWt k μ N) hXsub

theorem qErr_nonneg (k R : ℝ) (μ : ComplexVec3) (N : ℕ) : 0 ≤ qErr k R μ N := by
  unfold qErr
  split_ifs
  · exact le_rfl
  · exact quadError_nonneg _ _ _

theorem tendsto_qErr (k R : ℝ) (μ : ComplexVec3) :
    Tendsto (qErr k R μ) atTop (𝓝 0) := by
  by_cases him : μ.im = 0
  · have : qErr k R μ = fun _ => 0 := funext fun N => by simp [qErr, him]
    rw [this]
    exact tendsto_const_nhds
  · have : qErr k R μ = cgoQuadError μ k R := funext fun N => by simp [qErr, him]
    rw [this]
    exact tendsto_cgoQuadError μ k R

/-- A real wave vector on the sphere gives a plane wave. -/
theorem cgoPlaneWaveL2_eq_planeWaveL2 {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) {μ : ComplexVec3} (him : μ.im = 0) :
    cgoPlaneWaveL2 μ hX hXsub = planeWaveL2 k (k⁻¹ • μ.re) hXsub := by
  apply Lp.ext
  filter_upwards [cgoPlaneWaveL2_ae μ hX hXsub, planeWaveL2_ae k (k⁻¹ • μ.re) hXsub] with x h1 h2
  rw [h1, h2, cgoPlaneWave, planeWaveFun, evalR, him]
  congr 1
  rw [real_inner_smul_right, real_inner_comm]
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_mul,
    Complex.ofReal_inv]
  field_simp

/-- **`L²(X)` error of the quadrature rule:** `‖e^{iμ·} - H_N‖ ≤ |X|^{1/2} qErr`. -/
theorem norm_cgoPlaneWaveL2_sub_qHerglotzL2_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) {μ : ComplexVec3} (hμ : cdot μ μ = (k : ℂ) ^ 2)
    (N : ℕ) :
    ‖cgoPlaneWaveL2 μ hX hXsub - qHerglotzL2 k μ N hXsub‖ ≤ sqrtVol X * qErr k R μ N := by
  by_cases him : μ.im = 0
  · have hH : qHerglotzL2 k μ N hXsub = planeWaveL2 k (k⁻¹ • μ.re) hXsub := by
      simp [qHerglotzL2, herglotzL2, qSet, qDir, qWt, him]
    rw [hH, ← cgoPlaneWaveL2_eq_planeWaveL2 hk hX hXsub him, sub_self, norm_zero]
    exact mul_nonneg (sqrtVol_nonneg X) (qErr_nonneg k R μ N)
  · have hH : qHerglotzL2 k μ N hXsub = cgoHerglotzL2 k μ N (2 * N + 1) hXsub := by
      simp only [qHerglotzL2, cgoHerglotzL2, qSet, him, ↓reduceIte]
      congr 1 <;> funext j <;> simp [qDir, qWt, him]
    have hE : qErr k R μ N = cgoQuadError μ k R N := by simp [qErr, him]
    rw [hH, hE]
    exact norm_cgoPlaneWaveL2_sub_cgoHerglotzL2_le hk hX hXsub hμ him le_rfl

/-- The quadrature Herglotz fields pair to the data sum. -/
theorem qHerglotz_pairing_eq_dataSum (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (μ' μ : ComplexVec3) (N : ℕ) :
    ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        pairCLM η (qHerglotzL2 k μ' N hXsub)
          (physTotalCLM k hX hR hXsub η hunit (qHerglotzL2 k μ N hXsub)) =
      dataSum k μ' μ N (farFieldData k hX hR hXsub η) := by
  rw [← integral_pairing_eq_pairCLM k hX hR hXsub η hunit]
  exact herglotz_pairing_eq_farFieldData k hX hR hXsub η hunit (qSet μ' N) (qDir k μ' N)
    (qWt k μ' N) (qSet μ N) (qDir k μ N) (qWt k μ N)

/-- **The data sums converge to the complex-wave pairing** (any `μ · μ = μ' · μ' = k²`, real or
not). -/
theorem tendsto_dataSum {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {μ' μ : ComplexVec3} (hμ' : cdot μ' μ' = (k : ℂ) ^ 2) (hμ : cdot μ μ = (k : ℂ) ^ 2) :
    Tendsto (fun N : ℕ => dataSum k μ' μ N (farFieldData k hX hR hXsub η)) atTop
      (𝓝 (((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * cwPair k hX hR hXsub η μ' μ)) := by
  set P := pairCLM η
  set U := physTotalCLM k hX hR hXsub η hunit
  have hc : (0 : ℝ) ≤ k ^ 2 / (4 * Real.pi) := by positivity
  have hbound : Tendsto (fun N : ℕ => k ^ 2 / (4 * Real.pi) * ‖P‖ * ‖U‖ *
      (sqrtVol X ^ 2 * (qErr k R μ' N * Real.exp (‖μ.im‖ * R) +
        (Real.exp (‖μ'.im‖ * R) + qErr k R μ' N) * qErr k R μ N))) atTop (𝓝 0) := by
    have hE := tendsto_qErr k R μ
    have hE' := tendsto_qErr k R μ'
    have := ((hE'.mul_const (Real.exp (‖μ.im‖ * R))).add
      ((hE'.const_add (Real.exp (‖μ'.im‖ * R))).mul hE)).const_mul (sqrtVol X ^ 2)
      |>.const_mul (k ^ 2 / (4 * Real.pi) * ‖P‖ * ‖U‖)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hbound
  rw [norm_sub_rev, cwPair, wavePair_eq_pairCLM hX hR hXsub η hunit,
    ← qHerglotz_pairing_eq_dataSum k hX hR hXsub η hunit μ' μ N]
  exact norm_smul_bilin_sub_le P U hc (sqrtVol_nonneg X) (qErr_nonneg k R μ' N)
    (norm_cgoPlaneWaveL2_sub_qHerglotzL2_le hk hX hXsub hμ' N)
    (norm_cgoPlaneWaveL2_sub_qHerglotzL2_le hk hX hXsub hμ N)
    (norm_cgoPlaneWaveL2_le hX hXsub μ) (norm_cgoPlaneWaveL2_le hX hXsub μ')

/-- **Every complex-wave pairing on the sphere is read off the far-field pattern.** -/
theorem dataPair_farFieldData {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {μ' μ : ComplexVec3} (hμ' : cdot μ' μ' = (k : ℂ) ^ 2) (hμ : cdot μ μ = (k : ℂ) ^ 2) :
    dataPair k (farFieldData k hX hR hXsub η) μ' μ = cwPair k hX hR hXsub η μ' μ := by
  rw [dataPair, (tendsto_dataSum hk hX hR hXsub η hunit hμ' hμ).limUnder_eq, ← mul_assoc,
    ← Complex.ofReal_mul]
  have : 4 * Real.pi / k ^ 2 * (k ^ 2 / (4 * Real.pi)) = 1 := by
    field_simp
  rw [this, Complex.ofReal_one, one_mul]

theorem cdot_negVec_faceVec (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) :
    cdot (negVec (faceVec k σ ξ)) (negVec (faceVec k σ ξ)) = (k : ℂ) ^ 2 := by
  rw [cdot_negVec_self, cdot_faceVec_self]

end DataPair

/-! ### Section 2: the `h`-equation with data coefficients -/

section DataEquation

/-- The free term read off the data. -/
def dataA₀ (k : ℝ) (A : R3 → R3 → ℂ) (ζ : ComplexVec3) (j : Fin 6) (ξ' : R2) : ℂ :=
  dataPair k A (negVec (faceVec k (faceIso j) ξ')) ζ

/-- The coefficients read off the data. -/
def dataB (k : ℝ) (A : R3 → R3 → ℂ) (j : Fin 6) (ξ' : R2) (i : Fin 6) (ξ : R2) : ℂ :=
  dataPair k A (negVec (faceVec k (faceIso j) ξ')) (faceVec k (faceIso i) ξ)

theorem dataA₀_farFieldData {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) :
    dataA₀ k (farFieldData k hX hR hXsub η) ζ = pairA₀ k hX hR hXsub η ζ :=
  funext fun _ => funext fun ξ' =>
    dataPair_farFieldData hk hX hR hXsub η hunit (cdot_negVec_faceVec k _ ξ') hζ

theorem dataB_farFieldData {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η))) :
    dataB k (farFieldData k hX hR hXsub η) = pairB k hX hR hXsub η :=
  funext fun _ => funext fun ξ' => funext fun _ => funext fun ξ =>
    dataPair_farFieldData hk hX hR hXsub η hunit (cdot_negVec_faceVec k _ ξ')
      (cdot_faceVec_self k _ ξ)

open Classical in
/-- The value `P₀ + Σᵢ ∫ K_i(ξ) P_i(ξ) k² h_i(ξ) dξ` at a solution `h` of the `h`-equation in the
growth class (chosen; `0` if the equation has no such solution). -/
def solveCGO (k R : ℝ) (K A₀ : Fin 6 → R2 → ℂ) (B : Fin 6 → R2 → Fin 6 → R2 → ℂ) (P₀ : ℂ)
    (P : Fin 6 → R2 → ℂ) : ℂ :=
  if hex : ∃ g, GrowthClass k R g ∧ HEquation k K A₀ B g then
    P₀ + ∑ i : Fin 6, ∫ ξ : R2, K i ξ * (P i ξ * (((k ^ 2 : ℝ) : ℂ) * hex.choose i ξ))
  else 0

theorem solveCGO_eq {k R : ℝ} {K A₀ : Fin 6 → R2 → ℂ} {B : Fin 6 → R2 → Fin 6 → R2 → ℂ}
    {P₀ : ℂ} {P : Fin 6 → R2 → ℂ} {g : Fin 6 → R2 → ℂ} (hg : GrowthClass k R g)
    (hgE : HEquation k K A₀ B g)
    (huniq : ∀ g', GrowthClass k R g' → HEquation k K A₀ B g' → ∀ i, g' i =ᵐ[volume] g i) :
    solveCGO k R K A₀ B P₀ P =
      P₀ + ∑ i : Fin 6, ∫ ξ : R2, K i ξ * (P i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) := by
  have hex : ∃ g, GrowthClass k R g ∧ HEquation k K A₀ B g := ⟨g, hg, hgE⟩
  rw [solveCGO, dite_eq_left_of_eq_true (eq_true hex)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [huniq _ hex.choose_spec.1 hex.choose_spec.2 i] with ξ hξ
  rw [hξ]

/-- **The data-only CGO value.** At `ζ = ζ₂(ξ₀, k, s)`, `s > 0`, the `h`-equation with densities
`faceK` and data coefficients, solved in the growth class, evaluated at `-ζ₁`. Inputs: `k, R, L, a,
χ`, the far-field pattern `A`, `ξ₀`, `s`. No contrast and no domain. -/
def dataCGO (k R : ℝ) {L : ℝ} (hL : 0 < L) (a : ℝ) (χ : R3 → ℂ) (A : R3 → R3 → ℂ) (ξ₀ : R3)
    (s : ℝ) : ℂ :=
  if hs : 0 < s then
    solveCGO k R (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
      (dataA₀ k A (cgoVec2 ξ₀ k s)) (dataB k A) (dataPair k A (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s))
      (fun i ξ => dataPair k A (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ))
  else 0

/-- **The data-only reconstruction** `lim_{s → ∞} dataCGO … A ξ₀ s`. -/
def dataReconstruction (k R : ℝ) {L : ℝ} (hL : 0 < L) (a : ℝ) (χ : R3 → ℂ)
    (A : R3 → R3 → ℂ) (ξ₀ : R3) : ℂ :=
  limUnder atTop (dataCGO k R hL a χ A ξ₀)

end DataEquation

/-! ### Section 3: the data-only capstone -/

section Capstone

variable {R : ℝ}

/-- **The data-only CGO value is `(k²)⁻¹ t_η`** above the threshold. -/
theorem dataCGO_eq {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ}
    (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ}
    (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a) (η : LInfR3 X) (hp : IsPassive η)
    (ξ₀ : R3) {s : ℝ} (hs : 0 < s) (hsb : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    dataCGO k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ s =
      ((k ^ 2 : ℝ) : ℂ)⁻¹ *
        cgoScatteringTransform hX hR hXsub k η ξ₀ s (show 2 * R < L by linarith) := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  obtain ⟨⟨g, hg, hgE⟩, huniq, ht, -⟩ := physical_diffraction_tomography_hEquation_3D hk hX hR
    hXsub hL hRL hr hrL hχ hχc hχs hχa hRa η hp ξ₀ s hs hsb
  rw [dataCGO, dite_eq_left_of_eq_true (eq_true hs),
    dataA₀_farFieldData hk hX hR hXsub η hunit (cdot_cgoVec2_self ξ₀ k s),
    dataB_farFieldData hk hX hR hXsub η hunit,
    solveCGO_eq hg hgE (fun g' hg' hg'E i => huniq g' g hg' hg'E hg hgE i), ht g hg hgE,
    dataPair_farFieldData hk hX hR hXsub η hunit (cdot_cgoVec1Neg_self ξ₀ k s)
      (cdot_cgoVec2_self ξ₀ k s)]
  have hP : ∀ (i : Fin 6) (ξ : R2), dataPair k (farFieldData k hX hR hXsub η) (cgoVec1Neg ξ₀ k s)
      (faceVec k (faceIso i) ξ) = cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s)
        (faceVec k (faceIso i) ξ) := fun i ξ =>
    dataPair_farFieldData hk hX hR hXsub η hunit (cdot_cgoVec1Neg_self ξ₀ k s)
      (cdot_faceVec_self k _ ξ)
  simp only [hP]
  have hk2 : ((k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← mul_assoc, inv_mul_cancel₀ hk2, one_mul]

/-- **Rate:** `‖dataCGO … (farFieldData η) ξ₀ s - 𝓕(1_X η)(ξ₀/2π)‖ ≤ L⁴ k² ‖η‖² / (2πs - L k² ‖η‖)`
above the threshold. -/
theorem norm_dataCGO_sub_fourier_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ}
    (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ}
    (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a) (η : LInfR3 X) (hp : IsPassive η)
    (ξ₀ : R3) {s : ℝ} (hs : 0 < s) (hsb : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖dataCGO k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ s -
        FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
  rw [dataCGO_eq hk hX hR hXsub hL hRL hr hrL hχ hχc hχs hχa hRa η hp ξ₀ hs hsb]
  exact (physical_diffraction_tomography_hEquation_3D hk hX hR hXsub hL hRL hr hrL hχ hχc hχs hχa
    hRa η hp ξ₀ s hs hsb).2.2.2

theorem tendsto_rate (L k e : ℝ) :
    Tendsto (fun s : ℝ => L ^ 4 * k ^ 2 * e ^ 2 / (2 * Real.pi * s - L * k ^ 2 * e)) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => 2 * Real.pi * s - L * k ^ 2 * e) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity))
  exact (tendsto_const_nhds (x := L ^ 4 * k ^ 2 * e ^ 2)).div_atTop h1

/-- **PHYSICAL DIFFRACTION TOMOGRAPHY IN 3D FROM FAR-FIELD DATA ONLY.** Fix `k > 0`, a radius
`R > 0`, a box `L`, and a cutoff `χ` (smooth, supported in `B(0, r)`, `r < L/2`, equal to `1`
on `(-a, a)³`, `a > 2R`); none of them depends on the contrast. (Since `(-a, a)³ ⊆ B(0, r)`,
these force `L > 2√3 a > 4√3 R`; the hypothesis `4R < L` is implied.) Then for **every** measurable
`X ⊆ B̄(0, R)`, every passive `η ∈ L^∞(X)` and every `ξ₀ ∈ ℝ³`:

1. `dataCGO k R hL a χ A_η ξ₀ s → 𝓕(1_X η)(ξ₀/2π)` as `s → ∞`, where `A_η = farFieldData η` is
   the measured plane-wave far-field pattern, with
   `‖dataCGO … s - 𝓕(1_X η)(ξ₀/2π)‖ ≤ L⁴ k² ‖η‖² / (2πs - L k² ‖η‖)` above the threshold;
2. `dataReconstruction k R hL a χ A_η ξ₀ = 𝓕(1_X η)(ξ₀/2π)`.

`dataCGO` and `dataReconstruction` take the far-field pattern `A : ℝ³ → ℝ³ → ℂ` as their only
contrast-related input, and read it only on `S² × S²`
(`physical_diffraction_tomography_dataOnly_sphere_3D`). The rate in 1. is in `s` only, for exact
data; its threshold and constant involve `‖η‖_∞` (an a-priori bound may replace it). -/
theorem physical_diffraction_tomography_dataOnly_3D {k : ℝ} (hk : 0 < k) (hR : 0 < R) {L : ℝ}
    (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hp : IsPassive η) (ξ₀ : R3) :
    Tendsto (dataCGO k R hL a χ (farFieldData k hX hR hXsub η) ξ₀) atTop
        (𝓝 (FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀))) ∧
      (∀ s : ℝ, 0 < s → L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        ‖dataCGO k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ s -
            FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
          L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) ∧
      dataReconstruction k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ =
        FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀) := by
  have hrate : ∀ s : ℝ, 0 < s → L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
      ‖dataCGO k R hL a χ (farFieldData k hX hR hXsub η) ξ₀ s -
          FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
        L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := fun s hs hsb =>
    norm_dataCGO_sub_fourier_le hk hX hR hXsub hL hRL hr hrL hχ hχc hχs hχa hRa η hp ξ₀ hs hsb
  have hlim : Tendsto (dataCGO k R hL a χ (farFieldData k hX hR hXsub η) ξ₀) atTop
      (𝓝 (FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_rate L k ‖η‖)
    filter_upwards [eventually_gt_atTop 0,
      eventually_gt_atTop (L * k ^ 2 * ‖η‖ / (2 * Real.pi))] with s hs hsb
    exact hrate s hs hsb
  exact ⟨hlim, hrate, hlim.limUnder_eq⟩

end Capstone

/-! ### Section 4: the map reads the data only on `S² × S²` -/

section Sphere

/-- Every quadrature direction is a unit vector. -/
theorem qDir_unit {k : ℝ} (hk : 0 < k) {μ : ComplexVec3} (hμ : cdot μ μ = (k : ℂ) ^ 2)
    (N j : ℕ) : ‖qDir k μ N j‖ = 1 := by
  unfold qDir
  split_ifs with him
  · have h := norm_re_sq_sub_norm_im_sq hμ
    rw [him, norm_zero] at h
    have hre : ‖μ.re‖ = k := by
      have := norm_nonneg μ.re
      nlinarith [sq_nonneg (‖μ.re‖ - k), sq_nonneg (‖μ.re‖ + k)]
    rw [norm_smul, hre, Real.norm_eq_abs, abs_inv, abs_of_pos hk, inv_mul_cancel₀ hk.ne']
  · exact norm_quadDir hk hμ him (2 * N + 1) j

theorem dataSum_congr {k : ℝ} (hk : 0 < k) {A A' : R3 → R3 → ℂ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → A ω θ = A' ω θ)
    {μ' μ : ComplexVec3} (hμ' : cdot μ' μ' = (k : ℂ) ^ 2) (hμ : cdot μ μ = (k : ℂ) ^ 2)
    (N : ℕ) : dataSum k μ' μ N A = dataSum k μ' μ N A' := by
  unfold dataSum
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA _ _ (by rw [norm_neg]; exact qDir_unit hk hμ' N i) (qDir_unit hk hμ N j)]

theorem dataPair_congr {k : ℝ} (hk : 0 < k) {A A' : R3 → R3 → ℂ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → A ω θ = A' ω θ)
    {μ' μ : ComplexVec3} (hμ' : cdot μ' μ' = (k : ℂ) ^ 2) (hμ : cdot μ μ = (k : ℂ) ^ 2) :
    dataPair k A μ' μ = dataPair k A' μ' μ := by
  unfold dataPair
  congr 2
  funext N
  exact dataSum_congr hk hA hμ' hμ N

theorem dataCGO_congr {k R : ℝ} (hk : 0 < k) {L : ℝ} (hL : 0 < L) (a : ℝ) (χ : R3 → ℂ)
    {A A' : R3 → R3 → ℂ} (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → A ω θ = A' ω θ)
    (ξ₀ : R3) (s : ℝ) : dataCGO k R hL a χ A ξ₀ s = dataCGO k R hL a χ A' ξ₀ s := by
  by_cases hs : 0 < s
  · have h1 : dataA₀ k A (cgoVec2 ξ₀ k s) = dataA₀ k A' (cgoVec2 ξ₀ k s) :=
      funext fun j => funext fun ξ' =>
        dataPair_congr hk hA (cdot_negVec_faceVec k _ ξ') (cdot_cgoVec2_self ξ₀ k s)
    have h2 : dataB k A = dataB k A' :=
      funext fun j => funext fun ξ' => funext fun i => funext fun ξ =>
        dataPair_congr hk hA (cdot_negVec_faceVec k _ ξ') (cdot_faceVec_self k _ ξ)
    have h3 := dataPair_congr hk hA (cdot_cgoVec1Neg_self ξ₀ k s) (cdot_cgoVec2_self ξ₀ k s)
    have h4 : (fun i ξ => dataPair k A (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ)) =
        (fun i ξ => dataPair k A' (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ)) :=
      funext fun i => funext fun ξ =>
        dataPair_congr hk hA (cdot_cgoVec1Neg_self ξ₀ k s) (cdot_faceVec_self k _ ξ)
    rw [dataCGO, dataCGO, dite_eq_left_of_eq_true (eq_true hs),
      dite_eq_left_of_eq_true (eq_true hs), h1, h2, h3, h4]
  · rw [dataCGO, dataCGO, dite_eq_right_of_eq_false (eq_false hs),
      dite_eq_right_of_eq_false (eq_false hs)]

/-- **The reconstruction is a function of the data on `S² × S²`.** -/
theorem dataReconstruction_congr {k R : ℝ} (hk : 0 < k) {L : ℝ} (hL : 0 < L) (a : ℝ)
    (χ : R3 → ℂ) {A A' : R3 → R3 → ℂ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → A ω θ = A' ω θ) (ξ₀ : R3) :
    dataReconstruction k R hL a χ A ξ₀ = dataReconstruction k R hL a χ A' ξ₀ := by
  have h : dataCGO k R hL a χ A ξ₀ = dataCGO k R hL a χ A' ξ₀ :=
    funext fun s => dataCGO_congr hk hL a χ hA ξ₀ s
  unfold dataReconstruction
  rw [h]

/-- **Reconstruction from the measurable data.** For every `A : ℝ³ → ℝ³ → ℂ` that agrees with the
far-field pattern of a passive `η ∈ L^∞(X)` on `S² × S²` (no other values of `A` are used),
`dataReconstruction k R hL a χ A ξ₀ = 𝓕(1_X η)(ξ₀/2π)`. -/
theorem physical_diffraction_tomography_dataOnly_sphere_3D {R k : ℝ} (hk : 0 < k) (hR : 0 < R)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hp : IsPassive η) (A : R3 → R3 → ℂ)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → A ω θ = farFieldData k hX hR hXsub η ω θ)
    (ξ₀ : R3) :
    dataReconstruction k R hL a χ A ξ₀ =
      FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀) := by
  rw [dataReconstruction_congr hk hL a χ hA ξ₀]
  exact (physical_diffraction_tomography_dataOnly_3D hk hR hL hRL hr hrL hχ hχc hχs hχa hRa hX
    hXsub η hp ξ₀).2.2

end Sphere

end MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D
