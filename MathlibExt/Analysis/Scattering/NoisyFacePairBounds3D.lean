/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyDataPair3D
public import MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound

/-!
# Noisy pairings uniformly over face directions, and the face tails (rung NS-2)

`NoisyDataPair3D` bounds one complex-wave pairing `cwPair μ' μ` read off noisy far-field data, at
a cut `N(δ)` that depends on `μ', μ`. The data-only `h`-equation (`NovikovDataOnlyReconstruction3D`)
needs these pairings for **every** face direction `ξ ∈ ℝ²` at once, and integrates over the face.
This file makes the NS-1 bounds uniform over bounded direction sets and bounds the face tails.

* **Direction sizes.** `cgoSize μ = |Re μ| + |Im μ|` controls everything: the quadrature weights
  grow like `(cgoSize/k)ᴺ` and the quadrature error is `qErrBound k R (cgoSize μ) N`.
  `cgoSize_faceVec_le`: `cgoSize (faceVec k σ ξ) ≤ |k| + 4π|ξ|`;
  `cgoSize_cgoVec2_le`, `cgoSize_cgoVec1Neg_le`: `≤ |ξ₀| + 2s + k`. Hence every direction used
  by `dataCGO` at frequency `ξ₀`, CGO size `s` and face radius `|ξ| ≤ Ξ` has size at most
  `dirBound k Ξ ξ₀ s = k + 4πΞ + |ξ₀| + 2s`.
* **Explicit quadrature error.** `qErr_le_qErrBound`: `qErr k R μ N ≤ qErrBound k R S N`
  whenever `cgoSize μ ≤ S`, with
  `qErrBound = 4ρ e^{(kR)²/4} e^ρ ρᴺ/N!`, `ρ = RS/2`, monotone in `S`.
  `pow_div_factorial_le`: `ρᴺ/N! ≤ (eρ/N)ᴺ` (Stirling-type), and `qErrBound_le_exp_neg`: once
  `N ≥ e²ρ`, `qErrBound ≤ 4ρ e^{(kR)²/4} e^ρ e^{-N}`.
* **One cut for all directions.** `uniformCut k S δ = ⌊log(1/δ) / (2(2 log(S/k) + 1))⌋₊` and
  `norm_noisyPair_uniformCut_sub_cwPair_le`: for every `μ', μ` with sizes `≤ S`,
  `‖noisyPair A_δ N_S(δ) - cwPair μ' μ‖ ≤ (4π/k²) 64 δ^{1/4} + pairErrBound S N_S(δ)`.
  The right side depends on `δ` and `S` only; `tendsto_uniformPairBound`: it tends to `0` as
  `δ → 0⁺`. Corollaries for the four kinds of coefficients of the data `h`-equation at one common
  cut: `noisy_dataB_uniform` (`B j ξ' i ξ`), `noisy_dataA₀_uniform` (`A₀ j ξ'`),
  `noisy_faceP_uniform` (`Pᵢ(ξ)`), `noisy_P₀_uniform` (`P₀`), all for `|ξ|, |ξ'| ≤ Ξ`.
* **A-priori pairing bound.** `norm_cwPair_le`:
  `|cwPair μ' μ| ≤ ‖P‖ ‖U₀‖ |X| e^{R|Im μ'|} e^{R|Im μ|}`, and on faces
  `norm_cwPair_faceVec_le` with `e^{R t(ξ)}`, `t(ξ) = √(4π²|ξ|² - k²)`.
* **Face tails.** `norm_integral_sub_setIntegral_closedBall_le`: if `|K(ξ)| ≤ (A + B|ξ|) B_a(|ξ|)`
  (the decay of the face densities, `norm_faceDensity_le_decay`) and `|F(ξ)| ≤ C e^{2R t(ξ)}` a.e.,
  with `2R + d ≤ a`, then for `Ξ ≥ k/π`
  `|∫ K F - ∫_{|ξ| ≤ Ξ} K F| ≤ C e^{-πdΞ/4} (A + B(2/d + k)/(2π)) ∫ B_{d/4}`.
  `norm_faceIntegral_tail_le` applies it to the true face integrand of the `h`-equation
  (`K = faceK`, `F = Pᵢ k² h`, `h` in the growth class).

## Scope

Exact data enter only through `cwPair`; the bounds here are for the coefficients and the face
integrals. The `h`-equation with perturbed coefficients (a quantitative inverse bound) is the next
rung NS-3 (plan: `dt-closure-map/noisy-reconstruction/SCOPE.md` in the project folder).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D

open MeasureTheory Filter Topology Metric Set Finset
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Laplacian Nat

open MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound
open MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D
open MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D
open MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D
open MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D
open MathlibExt.Analysis.Scattering.NovikovHEquation3D
open MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D
open MathlibExt.Analysis.Scattering.NoisyDataPair3D

variable {X : Set R3}

/-! ### Section 1: sizes of the wave vectors -/

section Sizes

/-- `cgoSize μ = |Re μ| + |Im μ|`. -/
def cgoSize (μ : ComplexVec3) : ℝ := ‖μ.re‖ + ‖μ.im‖

theorem cgoSize_nonneg (μ : ComplexVec3) : 0 ≤ cgoSize μ := by
  unfold cgoSize; positivity

theorem k_le_cgoSize {k : ℝ} (hk : 0 < k) {μ : ComplexVec3} (hμ : cdot μ μ = (k : ℂ) ^ 2) :
    k ≤ cgoSize μ := by
  unfold cgoSize
  linarith [k_le_norm_re hk hμ, norm_nonneg μ.im]

theorem norm_im_le_cgoSize (μ : ComplexVec3) : ‖μ.im‖ ≤ cgoSize μ := by
  unfold cgoSize
  linarith [norm_nonneg μ.re]

theorem cgoSize_negVec (μ : ComplexVec3) : cgoSize (negVec μ) = cgoSize μ := by
  simp [cgoSize, negVec, norm_neg]

theorem sq_rate0_im_le (k : ℝ) (ξ : R2) : (rate0 k ξ).im ^ 2 ≤ k ^ 2 := by
  rw [rate0_im, neg_sq]
  rcases le_total (k ^ 2 - 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) 0 with h | h
  · rw [Real.sqrt_eq_zero'.mpr h]
    nlinarith [sq_nonneg k]
  · rw [Real.sq_sqrt h]
    nlinarith [sq_nonneg (Real.pi * ‖ξ‖)]

theorem norm_faceVec_re_le (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) :
    ‖(faceVec k σ ξ).re‖ ≤ 2 * Real.pi * ‖ξ‖ + |k| := by
  have h : ‖(faceVec k σ ξ).re‖ = ‖lift3 (-(2 * Real.pi) • ξ) (rate0 k ξ).im‖ := by
    simp [faceVec]
  rw [h]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [norm_lift3_sq, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 := sq_rate0_im_le k ξ
  have h2 : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
  have h3 : 0 ≤ 2 * Real.pi * ‖ξ‖ * |k| := by positivity
  nlinarith

theorem norm_faceVec_im (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) :
    ‖(faceVec k σ ξ).im‖ = Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) := by
  have h : ‖(faceVec k σ ξ).im‖ = ‖lift3 0 (-(rate0 k ξ).re)‖ := by
    simp [faceVec]
  have hre : 0 ≤ (rate0 k ξ).re := by
    rw [rate0_re]
    exact Real.sqrt_nonneg _
  rw [h, ← rate0_re]
  calc ‖lift3 0 (-(rate0 k ξ).re)‖ = Real.sqrt (‖lift3 0 (-(rate0 k ξ).re)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((rate0 k ξ).re ^ 2) := by
        rw [norm_lift3_sq]
        simp
    _ = (rate0 k ξ).re := Real.sqrt_sq hre

theorem sqrt_rate_le (k : ℝ) (ξ : R2) :
    Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) ≤ 2 * Real.pi * ‖ξ‖ := by
  rw [show 2 * Real.pi * ‖ξ‖ = Real.sqrt ((2 * Real.pi * ‖ξ‖) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k])

/-- **Face directions:** `cgoSize (faceVec k σ ξ) ≤ |k| + 4π|ξ|`. -/
theorem cgoSize_faceVec_le (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) :
    cgoSize (faceVec k σ ξ) ≤ |k| + 4 * Real.pi * ‖ξ‖ := by
  unfold cgoSize
  rw [norm_faceVec_im]
  linarith [norm_faceVec_re_le k σ ξ, sqrt_rate_le k ξ]

theorem cgoSize_negVec_faceVec_le (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) :
    cgoSize (negVec (faceVec k σ ξ)) ≤ |k| + 4 * Real.pi * ‖ξ‖ := by
  rw [cgoSize_negVec]
  exact cgoSize_faceVec_le k σ ξ

theorem cgoAlpha_le {k s : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) : cgoAlpha k s ≤ s + k := by
  unfold cgoAlpha
  calc Real.sqrt (s ^ 2 + k ^ 2) ≤ Real.sqrt ((s + k) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = s + k := Real.sqrt_sq (by positivity)

theorem cgoBeta_le (ξ : R3) {s : ℝ} (hs : 0 ≤ s) : cgoBeta ξ s ≤ s + ‖ξ‖ / 2 := by
  unfold cgoBeta
  calc Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4) ≤ Real.sqrt ((s + ‖ξ‖ / 2) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg ξ])
    _ = s + ‖ξ‖ / 2 := Real.sqrt_sq (by positivity)

theorem cgoSize_frame_le (ξ : R3) {k s c : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) (hc : |c| = 1 / 2) :
    ‖c • ξ + cgoAlpha k s • cgoFrame ξ 1‖ + ‖cgoBeta ξ s • cgoFrame ξ 2‖ ≤
      ‖ξ‖ + 2 * s + k := by
  have he1 : ‖cgoFrame ξ 1‖ = 1 := (cgoFrame ξ).orthonormal.1 1
  have he2 : ‖cgoFrame ξ 2‖ = 1 := (cgoFrame ξ).orthonormal.1 2
  have hα0 : 0 ≤ cgoAlpha k s := Real.sqrt_nonneg _
  have hβ0 : 0 ≤ cgoBeta ξ s := Real.sqrt_nonneg _
  have h1 : ‖c • ξ + cgoAlpha k s • cgoFrame ξ 1‖ ≤ ‖ξ‖ / 2 + cgoAlpha k s := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, he1, Real.norm_eq_abs, Real.norm_eq_abs, hc,
      abs_of_nonneg hα0]
    ring
  have h2 : ‖cgoBeta ξ s • cgoFrame ξ 2‖ = cgoBeta ξ s := by
    rw [norm_smul, he2, Real.norm_eq_abs, abs_of_nonneg hβ0, mul_one]
  rw [h2]
  linarith [cgoAlpha_le hk hs, cgoBeta_le ξ hs]

/-- **CGO directions:** `cgoSize ζ₂(ξ₀, s) ≤ |ξ₀| + 2s + k`. -/
theorem cgoSize_cgoVec2_le (ξ : R3) {k s : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) :
    cgoSize (cgoVec2 ξ k s) ≤ ‖ξ‖ + 2 * s + k :=
  cgoSize_frame_le ξ hk hs (by norm_num)

/-- **CGO directions:** `cgoSize (-ζ₁(ξ₀, s)) ≤ |ξ₀| + 2s + k`. -/
theorem cgoSize_cgoVec1Neg_le (ξ : R3) {k s : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) :
    cgoSize (cgoVec1Neg ξ k s) ≤ ‖ξ‖ + 2 * s + k := by
  rw [cgoVec1Neg, cgoSize_negVec]
  exact cgoSize_frame_le ξ hk hs (by norm_num)

/-- A size bound for every direction used by `dataCGO` at `(ξ₀, s)` with faces `|ξ| ≤ Ξ`. -/
def dirBound (k Ξ : ℝ) (ξ₀ : R3) (s : ℝ) : ℝ := k + 4 * Real.pi * Ξ + ‖ξ₀‖ + 2 * s

theorem cgoSize_faceVec_le_dirBound {k : ℝ} (hk : 0 ≤ k) (σ : R3 ≃ₗᵢ[ℝ] R3) {ξ : R2}
    {Ξ : ℝ} (hξ : ‖ξ‖ ≤ Ξ) (ξ₀ : R3) {s : ℝ} (hs : 0 ≤ s) :
    cgoSize (faceVec k σ ξ) ≤ dirBound k Ξ ξ₀ s := by
  have := cgoSize_faceVec_le k σ ξ
  rw [abs_of_nonneg hk] at this
  unfold dirBound
  nlinarith [norm_nonneg ξ₀, Real.pi_pos]

theorem cgoSize_negVec_faceVec_le_dirBound {k : ℝ} (hk : 0 ≤ k) (σ : R3 ≃ₗᵢ[ℝ] R3) {ξ : R2}
    {Ξ : ℝ} (hξ : ‖ξ‖ ≤ Ξ) (ξ₀ : R3) {s : ℝ} (hs : 0 ≤ s) :
    cgoSize (negVec (faceVec k σ ξ)) ≤ dirBound k Ξ ξ₀ s := by
  rw [cgoSize_negVec]
  exact cgoSize_faceVec_le_dirBound hk σ hξ ξ₀ hs

theorem cgoSize_cgoVec2_le_dirBound {k : ℝ} (hk : 0 ≤ k) {Ξ : ℝ} (hΞ : 0 ≤ Ξ) (ξ₀ : R3)
    {s : ℝ} (hs : 0 ≤ s) : cgoSize (cgoVec2 ξ₀ k s) ≤ dirBound k Ξ ξ₀ s := by
  have := cgoSize_cgoVec2_le ξ₀ hk hs
  unfold dirBound
  nlinarith [Real.pi_pos]

theorem cgoSize_cgoVec1Neg_le_dirBound {k : ℝ} (hk : 0 ≤ k) {Ξ : ℝ} (hΞ : 0 ≤ Ξ) (ξ₀ : R3)
    {s : ℝ} (hs : 0 ≤ s) : cgoSize (cgoVec1Neg ξ₀ k s) ≤ dirBound k Ξ ξ₀ s := by
  have := cgoSize_cgoVec1Neg_le ξ₀ hk hs
  unfold dirBound
  nlinarith [Real.pi_pos]

end Sizes

/-! ### Section 2: the quadrature error, explicitly and uniformly -/

section QuadError

/-- **Explicit quadrature error at size `S`:** `4ρ e^{(kR)²/4} e^ρ ρᴺ/N!`, `ρ = RS/2`. -/
def qErrBound (k R S : ℝ) (N : ℕ) : ℝ :=
  4 * (R * S / 2) * Real.exp ((k * R) ^ 2 / 4) * Real.exp (R * S / 2) * ((R * S / 2) ^ N / N !)

theorem qErrBound_nonneg (k : ℝ) {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (N : ℕ) :
    0 ≤ qErrBound k R S N := by
  unfold qErrBound; positivity

theorem qErrBound_mono (k : ℝ) {R S S' : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hSS : S ≤ S') (N : ℕ) :
    qErrBound k R S N ≤ qErrBound k R S' N := by
  unfold qErrBound
  have h : R * S / 2 ≤ R * S' / 2 := by
    have := mul_le_mul_of_nonneg_left hSS hR
    linarith
  have h0 : 0 ≤ R * S / 2 := by positivity
  have hS' : 0 ≤ S' := hS.trans hSS
  gcongr

/-- **The quadrature error is bounded by its size:** `qErr k R μ N ≤ qErrBound k R S N` whenever
`cgoSize μ ≤ S`. -/
theorem qErr_le_qErrBound {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R) {μ : ComplexVec3}
    (hμ : cdot μ μ = (k : ℂ) ^ 2) {S : ℝ} (hS : cgoSize μ ≤ S) (N : ℕ) :
    qErr k R μ N ≤ qErrBound k R S N := by
  have hS0 : 0 ≤ S := (cgoSize_nonneg μ).trans hS
  unfold qErr
  split_ifs with him
  · exact qErrBound_nonneg k hR hS0 N
  · refine le_trans (le_of_eq ?_) (qErrBound_mono k hR (cgoSize_nonneg μ) hS N)
    unfold cgoQuadError quadError qErrBound
    rw [exp_cgoTau hk hμ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ k * R)]
    have h : k * R * ((‖μ.re‖ + ‖μ.im‖) / k) / 2 = R * cgoSize μ / 2 := by
      unfold cgoSize
      field_simp
    rw [h]

/-- **Stirling-type bound** `ρᴺ/N! ≤ (eρ/N)ᴺ`. -/
theorem pow_div_factorial_le {ρ : ℝ} (hρ : 0 ≤ ρ) (N : ℕ) :
    ρ ^ N / N ! ≤ (Real.exp 1 * ρ / N) ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h := Real.pow_div_factorial_le_exp (N : ℝ) hN'.le N
    have hf : (0 : ℝ) < N ! := Nat.cast_pos.mpr (Nat.factorial_pos N)
    calc ρ ^ N / N ! = (ρ / N) ^ N * ((N : ℝ) ^ N / N !) := by
          rw [div_pow]
          field_simp
      _ ≤ (ρ / N) ^ N * Real.exp N := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (Real.exp 1 * ρ / N) ^ N := by
          rw [show Real.exp (N : ℝ) = Real.exp 1 ^ N by
            rw [← Real.exp_nat_mul, mul_one], ← mul_pow]
          congr 1
          ring

/-- Once `N ≥ e² ρ`: `(eρ/N)ᴺ ≤ e^{-N}`. -/
theorem pow_le_exp_neg {ρ : ℝ} (hρ : 0 ≤ ρ) {N : ℕ} (hN : Real.exp 2 * ρ ≤ N) :
    (Real.exp 1 * ρ / N) ^ N ≤ Real.exp (-N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simp
  · have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
    have hb : Real.exp 1 * ρ / N ≤ Real.exp (-1) := by
      rw [div_le_iff₀ hN']
      have he : Real.exp 1 * ρ = Real.exp (-1) * (Real.exp 2 * ρ) := by
        rw [← mul_assoc, ← Real.exp_add]
        norm_num
      rw [he]
      exact mul_le_mul_of_nonneg_left hN (Real.exp_pos _).le
    calc (Real.exp 1 * ρ / N) ^ N ≤ Real.exp (-1) ^ N :=
          pow_le_pow_left₀ (by positivity) hb N
      _ = Real.exp (-N) := by
          rw [← Real.exp_nat_mul]
          ring_nf

/-- **Explicit quadrature error past the threshold:** for `N ≥ e² ρ`, `ρ = RS/2`,
`qErrBound ≤ 4ρ e^{(kR)²/4} e^ρ e^{-N}`. -/
theorem qErrBound_le_exp_neg (k : ℝ) {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) {N : ℕ}
    (hN : Real.exp 2 * (R * S / 2) ≤ N) :
    qErrBound k R S N ≤
      4 * (R * S / 2) * Real.exp ((k * R) ^ 2 / 4) * Real.exp (R * S / 2) * Real.exp (-N) := by
  have hρ : 0 ≤ R * S / 2 := by positivity
  unfold qErrBound
  gcongr
  exact (pow_div_factorial_le hρ N).trans (pow_le_exp_neg hρ hN)

theorem tendsto_qErrBound (k R S : ℝ) : Tendsto (qErrBound k R S) atTop (𝓝 0) := by
  have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (R * S / 2)).const_mul
    (4 * (R * S / 2) * Real.exp ((k * R) ^ 2 / 4) * Real.exp (R * S / 2))
  rw [mul_zero] at h
  exact h

/-- The finite-`N` pairing error at sizes `S', S` (constants `cP = ‖pairCLM η‖`,
`cU = ‖physTotalCLM‖`). -/
def pairErrBound (k R : ℝ) (X : Set R3) (cP cU S' S : ℝ) (N : ℕ) : ℝ :=
  cP * cU * (sqrtVol X ^ 2 * (qErrBound k R S' N * Real.exp (S * R) +
    (Real.exp (S' * R) + qErrBound k R S' N) * qErrBound k R S N))

/-- **The NS-1 exact-data error is bounded by sizes alone.** -/
theorem exactPairErr_le_pairErrBound {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R) (X : Set R3)
    {cP cU : ℝ} (hP : 0 ≤ cP) (hU : 0 ≤ cU) {μ' μ : ComplexVec3}
    (hμ' : cdot μ' μ' = (k : ℂ) ^ 2) (hμ : cdot μ μ = (k : ℂ) ^ 2) {S' S : ℝ}
    (hS' : cgoSize μ' ≤ S') (hS : cgoSize μ ≤ S) (N : ℕ) :
    exactPairErr k R X cP cU μ' μ N ≤ pairErrBound k R X cP cU S' S N := by
  have e1 := qErr_le_qErrBound hk hR hμ' hS' N
  have e2 := qErr_le_qErrBound hk hR hμ hS N
  have i1 : ‖μ.im‖ * R ≤ S * R :=
    mul_le_mul_of_nonneg_right ((norm_im_le_cgoSize μ).trans hS) hR
  have i2 : ‖μ'.im‖ * R ≤ S' * R :=
    mul_le_mul_of_nonneg_right ((norm_im_le_cgoSize μ').trans hS') hR
  have q1 := qErr_nonneg k R μ' N
  have q2 := qErr_nonneg k R μ N
  unfold exactPairErr pairErrBound
  have hv : 0 ≤ sqrtVol X ^ 2 := sq_nonneg _
  have hcc : 0 ≤ cP * cU := mul_nonneg hP hU
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hv) hcc
  have a1 : qErr k R μ' N * Real.exp (‖μ.im‖ * R) ≤ qErrBound k R S' N * Real.exp (S * R) :=
    mul_le_mul e1 (Real.exp_le_exp.mpr i1) (Real.exp_pos _).le (q1.trans e1)
  have a2 : Real.exp (‖μ'.im‖ * R) + qErr k R μ' N ≤ Real.exp (S' * R) + qErrBound k R S' N :=
    add_le_add (Real.exp_le_exp.mpr i2) e1
  have a3 : (Real.exp (‖μ'.im‖ * R) + qErr k R μ' N) * qErr k R μ N ≤
      (Real.exp (S' * R) + qErrBound k R S' N) * qErrBound k R S N :=
    mul_le_mul a2 e2 q2 (by have := Real.exp_pos (S' * R); linarith)
  exact add_le_add a1 a3

theorem tendsto_pairErrBound (k R : ℝ) (X : Set R3) (cP cU S' S : ℝ) {ι : Type*} {l : Filter ι}
    {Nf : ι → ℕ} (hN : Tendsto Nf l atTop) :
    Tendsto (fun t => pairErrBound k R X cP cU S' S (Nf t)) l (𝓝 0) := by
  have hE := (tendsto_qErrBound k R S).comp hN
  have hE' := (tendsto_qErrBound k R S').comp hN
  have := (((hE'.mul_const (Real.exp (S * R))).add
    ((hE'.const_add (Real.exp (S' * R))).mul hE)).const_mul (sqrtVol X ^ 2)).const_mul (cP * cU)
  simpa [pairErrBound, Function.comp_def] using this

end QuadError

/-! ### Section 3: one cut for every direction of bounded size -/

section UniformCut

/-- **Weight mass by size:** `qMass k μ N ≤ (2N + 1) e^{N log(S/k)}` if `cgoSize μ ≤ S`. -/
theorem qMass_le_of_cgoSize_le {k : ℝ} (hk : 0 < k) {μ : ComplexVec3}
    (hμ : cdot μ μ = (k : ℂ) ^ 2) {S : ℝ} (hS : cgoSize μ ≤ S) (N : ℕ) :
    qMass k μ N ≤ (2 * N + 1) * Real.exp (N * Real.log (S / k)) := by
  refine (qMass_le hk hμ N).trans ?_
  have hsz : 0 < cgoSize μ := lt_of_lt_of_le hk (k_le_cgoSize hk hμ)
  have hτ : cgoTau μ k ≤ Real.log (S / k) := by
    unfold cgoTau
    exact Real.log_le_log (div_pos hsz hk) (div_le_div_of_nonneg_right hS hk.le)
  gcongr

/-- The exponent `2 log(S/k) + 1` of the uniform cut. -/
def uniformExp (k S : ℝ) : ℝ := 2 * Real.log (S / k) + 1

/-- **The uniform cut** `N_S(δ) = ⌊log(1/δ) / (2 (2 log(S/k) + 1))⌋₊`. -/
def uniformCut (k S δ : ℝ) : ℕ := ⌊Real.log δ⁻¹ / (2 * uniformExp k S)⌋₊

theorem log_div_nonneg {k S : ℝ} (hk : 0 < k) (hkS : k ≤ S) : 0 ≤ Real.log (S / k) :=
  Real.log_nonneg ((one_le_div hk).mpr hkS)

theorem one_le_uniformExp {k S : ℝ} (hk : 0 < k) (hkS : k ≤ S) : 1 ≤ uniformExp k S := by
  unfold uniformExp
  linarith [log_div_nonneg hk hkS]

/-- **The noise term at the uniform cut:** `qMass' qMass δ ≤ 64 δ^{1/4}` for every pair of
directions of size `≤ S`. -/
theorem qMass_mul_qMass_uniformCut_le {k : ℝ} (hk : 0 < k) {μ' μ : ComplexVec3}
    (hμ' : cdot μ' μ' = (k : ℂ) ^ 2) (hμ : cdot μ μ = (k : ℂ) ^ 2) {S : ℝ}
    (hS' : cgoSize μ' ≤ S) (hS : cgoSize μ ≤ S) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    qMass k μ' (uniformCut k S δ) * qMass k μ (uniformCut k S δ) * δ ≤
      64 * δ ^ (1 / 4 : ℝ) := by
  have hkS : k ≤ S := (k_le_cgoSize hk hμ).trans hS
  obtain ⟨u, hu⟩ : ∃ u, u = Real.log δ⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact Real.log_nonneg (one_le_inv₀ hδ |>.mpr hδ1)
  have hδu : δ = Real.exp (-u) := by
    rw [hu, Real.log_inv, neg_neg, Real.exp_log hδ]
  have hc := one_le_uniformExp hk hkS
  have hL := log_div_nonneg hk hkS
  obtain ⟨n, hn⟩ : ∃ n, n = uniformCut k S δ := ⟨_, rfl⟩
  rw [← hn]
  have hnle : (n : ℝ) ≤ u / (2 * uniformExp k S) := by
    rw [hn, uniformCut, ← hu]
    exact Nat.floor_le (by positivity)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm' := qMass_le_of_cgoSize_le hk hμ' hS' n
  have hm := qMass_le_of_cgoSize_le hk hμ hS n
  have hexp : Real.exp (n * Real.log (S / k)) * Real.exp (n * Real.log (S / k)) ≤
      Real.exp (u / 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hc0 : 0 < uniformExp k S := by linarith
    have : (n : ℝ) * uniformExp k S ≤ u / 2 := by
      have := mul_le_mul_of_nonneg_right hnle hc0.le
      calc (n : ℝ) * uniformExp k S ≤ u / (2 * uniformExp k S) * uniformExp k S := this
        _ = u / 2 := by field_simp
    calc (n : ℝ) * Real.log (S / k) + n * Real.log (S / k) ≤ n * uniformExp k S := by
          unfold uniformExp
          nlinarith
      _ ≤ u / 2 := this
  have hrpow : δ ^ (1 / 4 : ℝ) = Real.exp (-(u / 4)) := by
    rw [hδu, ← Real.exp_mul]
    ring_nf
  rw [hrpow]
  have hkey := sq_mul_exp_le hu0 hc hn0 hnle
  have hmm : qMass k μ' n * qMass k μ n ≤ (2 * n + 1) ^ 2 * Real.exp (u / 2) := by
    calc qMass k μ' n * qMass k μ n
        ≤ ((2 * n + 1) * Real.exp (n * Real.log (S / k))) *
            ((2 * n + 1) * Real.exp (n * Real.log (S / k))) :=
          mul_le_mul hm' hm (qMass_nonneg k μ n) (by positivity)
      _ = (2 * n + 1) ^ 2 *
            (Real.exp (n * Real.log (S / k)) * Real.exp (n * Real.log (S / k))) := by ring
      _ ≤ (2 * n + 1) ^ 2 * Real.exp (u / 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  calc qMass k μ' n * qMass k μ n * δ ≤ (2 * n + 1) ^ 2 * Real.exp (u / 2) * δ :=
        mul_le_mul_of_nonneg_right hmm hδ.le
    _ = (2 * n + 1) ^ 2 * Real.exp (-(u / 2)) := by
        rw [hδu, mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ 64 * Real.exp (-(u / 4)) := hkey

/-- `N_S(δ) → ∞` as `δ → 0⁺`. -/
theorem tendsto_uniformCut {k S : ℝ} (hk : 0 < k) (hkS : k ≤ S) :
    Tendsto (uniformCut k S) (𝓝[>] 0) atTop := by
  have hc : 0 < 2 * uniformExp k S := by linarith [one_le_uniformExp hk hkS]
  have hlog : Tendsto (fun δ : ℝ => Real.log δ⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  exact tendsto_nat_floor_atTop.comp (hlog.atTop_div_const hc)

/-- **Noisy pairings, uniformly over directions of size `≤ S`.** For data `A` within
`δ ∈ (0, 1]` of the far field of `η` on `S² × S²` and every `μ', μ` on the complex sphere with
`cgoSize ≤ S`, at the common cut `N_S(δ)`:
`‖noisyPair A N_S(δ) - cwPair μ' μ‖ ≤ (4π/k²) 64 δ^{1/4} + pairErrBound S S N_S(δ)`.
The right side depends on `δ, S` (and `k, R, X, η`) only. -/
theorem norm_noisyPair_uniformCut_sub_cwPair_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {S : ℝ} {μ' μ : ComplexVec3} (hμ' : cdot μ' μ' = (k : ℂ) ^ 2)
    (hμ : cdot μ μ = (k : ℂ) ^ 2) (hS' : cgoSize μ' ≤ S) (hS : cgoSize μ ≤ S)
    {A : R3 → R3 → ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ‖noisyPair k A μ' μ (uniformCut k S δ) - cwPair k hX hR hXsub η μ' μ‖ ≤
      4 * Real.pi / k ^ 2 * (64 * δ ^ (1 / 4 : ℝ)) +
        pairErrBound k R X ‖pairCLM η‖ ‖physTotalCLM k hX hR hXsub η hunit‖ S S
          (uniformCut k S δ) := by
  have hc : (0 : ℝ) ≤ 4 * Real.pi / k ^ 2 := by positivity
  refine (norm_noisyPair_sub_cwPair_le hk hX hR hXsub η hunit hμ' hμ hA _).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left (qMass_mul_qMass_uniformCut_le hk hμ' hμ hS' hS hδ hδ1) hc)
    (exactPairErr_le_pairErrBound hk hR.le X (norm_nonneg (pairCLM η))
      (norm_nonneg (physTotalCLM k hX hR hXsub η hunit)) hμ' hμ hS' hS _)

/-- **Convergence, uniform over the data and over directions of size `≤ S`.** -/
theorem tendsto_uniformPairBound {k : ℝ} (hk : 0 < k) (R : ℝ) (X : Set R3) (cP cU : ℝ)
    {S : ℝ} (hkS : k ≤ S) :
    Tendsto (fun δ : ℝ => 4 * Real.pi / k ^ 2 * (64 * δ ^ (1 / 4 : ℝ)) +
        pairErrBound k R X cP cU S S (uniformCut k S δ)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun δ : ℝ => δ ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_pairErrBound k R X cP cU S S (tendsto_uniformCut hk hkS)
  simpa using ((h1.const_mul 64).const_mul (4 * Real.pi / k ^ 2)).add h2

end UniformCut

/-! ### Section 4: the coefficients of the data `h`-equation at one cut -/

section Coefficients

variable {k R : ℝ} (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
  (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
  {A : R3 → R3 → ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
  (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
  {Ξ : ℝ} (ξ₀ : R3) {s : ℝ} (hs : 0 ≤ s)

include hk hR hδ hδ1 hA hs

/-- **Coefficients `B j ξ' i ξ`, uniformly over `|ξ'|, |ξ| ≤ Ξ`.** -/
theorem noisy_dataB_uniform (j : Fin 6) {ξ' : R2} (hξ' : ‖ξ'‖ ≤ Ξ) (i : Fin 6) {ξ : R2}
    (hξ : ‖ξ‖ ≤ Ξ) :
    ‖noisyPair k A (negVec (faceVec k (faceIso j) ξ')) (faceVec k (faceIso i) ξ)
        (uniformCut k (dirBound k Ξ ξ₀ s) δ) - pairB k hX hR hXsub η j ξ' i ξ‖ ≤
      4 * Real.pi / k ^ 2 * (64 * δ ^ (1 / 4 : ℝ)) +
        pairErrBound k R X ‖pairCLM η‖ ‖physTotalCLM k hX hR hXsub η hunit‖
          (dirBound k Ξ ξ₀ s) (dirBound k Ξ ξ₀ s) (uniformCut k (dirBound k Ξ ξ₀ s) δ) :=
  norm_noisyPair_uniformCut_sub_cwPair_le hk hX hR hXsub η hunit
    (by rw [cdot_negVec_self]; exact cdot_faceVec_self k _ ξ') (cdot_faceVec_self k _ ξ)
    (cgoSize_negVec_faceVec_le_dirBound hk.le _ hξ' ξ₀ hs)
    (cgoSize_faceVec_le_dirBound hk.le _ hξ ξ₀ hs) hδ hδ1 hA

/-- **Free term `A₀ j ξ'`, uniformly over `|ξ'| ≤ Ξ`.** -/
theorem noisy_dataA₀_uniform (hΞ : 0 ≤ Ξ) (j : Fin 6) {ξ' : R2} (hξ' : ‖ξ'‖ ≤ Ξ) :
    ‖noisyPair k A (negVec (faceVec k (faceIso j) ξ')) (cgoVec2 ξ₀ k s)
        (uniformCut k (dirBound k Ξ ξ₀ s) δ) - pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ'‖ ≤
      4 * Real.pi / k ^ 2 * (64 * δ ^ (1 / 4 : ℝ)) +
        pairErrBound k R X ‖pairCLM η‖ ‖physTotalCLM k hX hR hXsub η hunit‖
          (dirBound k Ξ ξ₀ s) (dirBound k Ξ ξ₀ s) (uniformCut k (dirBound k Ξ ξ₀ s) δ) :=
  norm_noisyPair_uniformCut_sub_cwPair_le hk hX hR hXsub η hunit
    (by rw [cdot_negVec_self]; exact cdot_faceVec_self k _ ξ') (cdot_cgoVec2_self ξ₀ k s)
    (cgoSize_negVec_faceVec_le_dirBound hk.le _ hξ' ξ₀ hs)
    (cgoSize_cgoVec2_le_dirBound hk.le hΞ ξ₀ hs) hδ hδ1 hA

/-- **Face pairings `Pᵢ(ξ) = cwPair(-ζ₁, μᵢ(ξ))`, uniformly over `|ξ| ≤ Ξ`.** -/
theorem noisy_faceP_uniform (hΞ : 0 ≤ Ξ) (i : Fin 6) {ξ : R2} (hξ : ‖ξ‖ ≤ Ξ) :
    ‖noisyPair k A (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ)
        (uniformCut k (dirBound k Ξ ξ₀ s) δ) -
        cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ)‖ ≤
      4 * Real.pi / k ^ 2 * (64 * δ ^ (1 / 4 : ℝ)) +
        pairErrBound k R X ‖pairCLM η‖ ‖physTotalCLM k hX hR hXsub η hunit‖
          (dirBound k Ξ ξ₀ s) (dirBound k Ξ ξ₀ s) (uniformCut k (dirBound k Ξ ξ₀ s) δ) :=
  norm_noisyPair_uniformCut_sub_cwPair_le hk hX hR hXsub η hunit
    (cdot_cgoVec1Neg_self ξ₀ k s) (cdot_faceVec_self k _ ξ)
    (cgoSize_cgoVec1Neg_le_dirBound hk.le hΞ ξ₀ hs)
    (cgoSize_faceVec_le_dirBound hk.le _ hξ ξ₀ hs) hδ hδ1 hA

/-- **The CGO pairing `P₀ = cwPair(-ζ₁, ζ₂)` at the same cut.** -/
theorem noisy_P₀_uniform (hΞ : 0 ≤ Ξ) :
    ‖noisyPair k A (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s) (uniformCut k (dirBound k Ξ ξ₀ s) δ) -
        cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s)‖ ≤
      4 * Real.pi / k ^ 2 * (64 * δ ^ (1 / 4 : ℝ)) +
        pairErrBound k R X ‖pairCLM η‖ ‖physTotalCLM k hX hR hXsub η hunit‖
          (dirBound k Ξ ξ₀ s) (dirBound k Ξ ξ₀ s) (uniformCut k (dirBound k Ξ ξ₀ s) δ) :=
  norm_noisyPair_uniformCut_sub_cwPair_le hk hX hR hXsub η hunit
    (cdot_cgoVec1Neg_self ξ₀ k s) (cdot_cgoVec2_self ξ₀ k s)
    (cgoSize_cgoVec1Neg_le_dirBound hk.le hΞ ξ₀ hs)
    (cgoSize_cgoVec2_le_dirBound hk.le hΞ ξ₀ hs) hδ hδ1 hA

end Coefficients

/-! ### Section 5: a-priori bounds for the pairings -/

section APriori

variable {R : ℝ}

/-- **A-priori pairing bound:** `|cwPair μ' μ| ≤ ‖P‖ ‖U₀‖ |X| e^{R|Im μ'|} e^{R|Im μ|}`. -/
theorem norm_cwPair_le {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (μ' μ : ComplexVec3) :
    ‖cwPair k hX hR hXsub η μ' μ‖ ≤ ‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ *
      (sqrtVol X ^ 2 * (Real.exp (‖μ'.im‖ * R) * Real.exp (‖μ.im‖ * R))) := by
  rw [cwPair, wavePair_eq_pairCLM hX hR hXsub η hunit]
  have h1 := (pairCLM η).le_opNorm₂ (cgoPlaneWaveL2 μ' hX hXsub)
    (physTotalCLM k hX hR hXsub η hunit (cgoPlaneWaveL2 μ hX hXsub))
  have h2 := (physTotalCLM k hX hR hXsub η hunit).le_opNorm (cgoPlaneWaveL2 μ hX hXsub)
  have h3 := norm_cgoPlaneWaveL2_le hX hXsub μ'
  have h4 := norm_cgoPlaneWaveL2_le hX hXsub μ
  have hU : ‖physTotalCLM k hX hR hXsub η hunit (cgoPlaneWaveL2 μ hX hXsub)‖ ≤
      ‖physTotalCLM k hX hR hXsub η hunit‖ * (sqrtVol X * Real.exp (‖μ.im‖ * R)) :=
    h2.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
  calc _ ≤ ‖pairCLM η‖ * ‖cgoPlaneWaveL2 μ' hX hXsub‖ *
        ‖physTotalCLM k hX hR hXsub η hunit (cgoPlaneWaveL2 μ hX hXsub)‖ := h1
    _ ≤ ‖pairCLM η‖ * (sqrtVol X * Real.exp (‖μ'.im‖ * R)) *
        (‖physTotalCLM k hX hR hXsub η hunit‖ * (sqrtVol X * Real.exp (‖μ.im‖ * R))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 (norm_nonneg (pairCLM η))) hU (norm_nonneg _)
          (mul_nonneg (norm_nonneg (pairCLM η))
            (mul_nonneg (sqrtVol_nonneg X) (Real.exp_pos _).le))
    _ = _ := by ring

/-- **A-priori face pairing bound:** `|cwPair μ' μᵢ(ξ)| ≤ ‖P‖ ‖U₀‖ |X| e^{R|Im μ'|} e^{R t(ξ)}`. -/
theorem norm_cwPair_faceVec_le {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (μ' : ComplexVec3) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) :
    ‖cwPair k hX hR hXsub η μ' (faceVec k σ ξ)‖ ≤
      ‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ *
        (sqrtVol X ^ 2 * Real.exp (‖μ'.im‖ * R)) *
          Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) := by
  refine (norm_cwPair_le hX hR hXsub η hunit μ' _).trans (le_of_eq ?_)
  rw [norm_faceVec_im]
  ring_nf

/-- `ξ ↦ cwPair μ' μᵢ(ξ)` is continuous. -/
theorem continuous_cwPair_faceVec {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (μ' : ComplexVec3) (σ : R3 ≃ₗᵢ[ℝ] R3) :
    Continuous fun ξ : R2 => cwPair k hX hR hXsub η μ' (faceVec k σ ξ) := by
  have he : (fun ξ : R2 => cwPair k hX hR hXsub η μ' (faceVec k σ ξ)) = fun ξ =>
      pairCLM η (cgoPlaneWaveL2 μ' hX hXsub)
        (physTotalCLM k hX hR hXsub η hunit (cgoPlaneWaveL2 (faceVec k σ ξ) hX hXsub)) :=
    funext fun ξ => by rw [cwPair, wavePair_eq_pairCLM hX hR hXsub η hunit]
  rw [he]
  exact (ContinuousLinearMap.continuous _).comp ((ContinuousLinearMap.continuous _).comp
    (continuous_cgoPlaneWaveL2_comp hX hXsub (continuous_faceVec_wave k σ)))

end APriori

/-! ### Section 6: the face tails -/

section Tails

/-- Pointwise: `|K F| ≤ C (A + B|ξ|) B_d(|ξ|)` from `|K| ≤ (A + B|ξ|) B_a`, `|F| ≤ C e^{2Rt}`,
`2R + d ≤ a`. -/
theorem norm_mul_le_decay {k A B C R a d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hd : 0 < d) (had : 2 * R + d ≤ a) {ξ : R2} {K F : ℂ}
    (hK : ‖K‖ ≤ (A + B * ‖ξ‖) * helmholtzBoundRadial k a ‖ξ‖)
    (hF : ‖F‖ ≤ C * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) :
    ‖K * F‖ ≤ C * ((A + B * ‖ξ‖) * helmholtzBoundRadial k d ‖ξ‖) := by
  have hAB : 0 ≤ A + B * ‖ξ‖ := by positivity
  have hm := helmholtzBoundRadial_mul_exp_le (k := k) (by positivity : 0 ≤ 2 * R) hd had ‖ξ‖
  have hBa := helmholtzBoundRadial_nonneg k a ‖ξ‖
  rw [norm_mul]
  calc ‖K‖ * ‖F‖ ≤ ((A + B * ‖ξ‖) * helmholtzBoundRadial k a ‖ξ‖) *
        (C * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) :=
        mul_le_mul hK hF (norm_nonneg _) (by positivity)
    _ = C * ((A + B * ‖ξ‖) * (helmholtzBoundRadial k a ‖ξ‖ *
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)))) := by ring
    _ ≤ C * ((A + B * ‖ξ‖) * helmholtzBoundRadial k d ‖ξ‖) := by
        have hC : 0 ≤ C := by
          by_contra hC
          rw [not_le] at hC
          have := (norm_nonneg F).trans hF
          have := Real.exp_pos (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))
          nlinarith
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hAB) hC

/-- Pointwise tail: for `|ξ| = r > Ξ ≥ k/π`,
`(A + Br) B_d(r) ≤ e^{-πdΞ/4} (A + B c_d) B_{d/4}(r)`, `c_d = (2/d + k)/(2π)`. -/
theorem decay_le_tail {k A B d Ξ r : ℝ} (hk : 0 < k) (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 0 < d)
    (hΞ : k / Real.pi ≤ Ξ) (hr : Ξ < r) :
    (A + B * r) * helmholtzBoundRadial k d r ≤
      Real.exp (-(Real.pi * d * Ξ / 4)) *
        ((A + B * ((2 / d + k) / (2 * Real.pi))) * helmholtzBoundRadial k (d / 4) r) := by
  have hπ := Real.pi_pos
  have hΞ0 : 0 < Ξ := lt_of_lt_of_le (by positivity) hΞ
  set E2 := Real.exp (-(Real.pi * d * Ξ / 2)) with hE2
  set E4 := Real.exp (-(Real.pi * d * Ξ / 4)) with hE4
  set c := (2 / d + k) / (2 * Real.pi) with hc
  have hc0 : 0 ≤ c := by positivity
  have t1 : helmholtzBoundRadial k d r ≤ E2 * helmholtzBoundRadial k (d / 2) r :=
    helmholtzBoundRadial_le_tail hk hd hΞ hr
  have t2 : helmholtzBoundRadial k (d / 2) r ≤ E4 * helmholtzBoundRadial k (d / 4) r := by
    have := helmholtzBoundRadial_le_tail (k := k) (s := d / 2) hk (by positivity) hΞ hr
    rwa [show Real.pi * (d / 2) * Ξ / 2 = Real.pi * d * Ξ / 4 by ring,
      show d / 2 / 2 = d / 4 by ring] at this
  have m : r * helmholtzBoundRadial k d r ≤ c * helmholtzBoundRadial k (d / 2) r :=
    mul_helmholtzBoundRadial_le hk hd
  have hE2le : E2 ≤ 1 := by
    rw [hE2, Real.exp_le_one_iff]
    have : 0 ≤ Real.pi * d * Ξ / 2 := by positivity
    linarith
  have hE4 : 0 ≤ E4 := (Real.exp_pos _).le
  have hB4 := helmholtzBoundRadial_nonneg k (d / 4) r
  have hB2 := helmholtzBoundRadial_nonneg k (d / 2) r
  have s1 : A * helmholtzBoundRadial k d r ≤ A * (E4 * helmholtzBoundRadial k (d / 4) r) := by
    refine mul_le_mul_of_nonneg_left (t1.trans ?_) hA
    calc E2 * helmholtzBoundRadial k (d / 2) r ≤ 1 * helmholtzBoundRadial k (d / 2) r :=
          mul_le_mul_of_nonneg_right hE2le hB2
      _ ≤ E4 * helmholtzBoundRadial k (d / 4) r := by rw [one_mul]; exact t2
  have s2 : B * (r * helmholtzBoundRadial k d r) ≤
      B * (c * (E4 * helmholtzBoundRadial k (d / 4) r)) :=
    mul_le_mul_of_nonneg_left (m.trans (mul_le_mul_of_nonneg_left t2 hc0)) hB
  nlinarith [s1, s2]

/-- **Face tail bound.** If `|K(ξ)| ≤ (A + B|ξ|) B_a(|ξ|)` and `|F(ξ)| ≤ C e^{2R t(ξ)}` a.e., with
`2R + d ≤ a`, `d > 0`, then `K F` is integrable and for `Ξ ≥ k/π`
`|∫ K F - ∫_{|ξ| ≤ Ξ} K F| ≤ C e^{-πdΞ/4} (A + B (2/d + k)/(2π)) ∫ B_{d/4}`. -/
theorem norm_integral_sub_setIntegral_closedBall_le {k A B C R a d : ℝ} (hk : 0 < k)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hR : 0 ≤ R) (hd : 0 < d) (had : 2 * R + d ≤ a)
    {K F : R2 → ℂ} (hK : ∀ ξ, ‖K ξ‖ ≤ (A + B * ‖ξ‖) * helmholtzBoundRadial k a ‖ξ‖)
    (hF : ∀ᵐ ξ : R2, ‖F ξ‖ ≤ C * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)))
    (hmeas : AEStronglyMeasurable (fun ξ => K ξ * F ξ) volume) {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) :
    Integrable (fun ξ => K ξ * F ξ) ∧
    ‖(∫ ξ : R2, K ξ * F ξ) - ∫ ξ in closedBall (0 : R2) Ξ, K ξ * F ξ‖ ≤
      C * Real.exp (-(Real.pi * d * Ξ / 4)) * (A + B * ((2 / d + k) / (2 * Real.pi))) *
        ∫ ξ : R2, helmholtzBoundRadial k (d / 4) ‖ξ‖ := by
  set c := (2 / d + k) / (2 * Real.pi) with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ᵐ ξ : R2, ‖K ξ * F ξ‖ ≤ C * ((A + B * ‖ξ‖) * helmholtzBoundRadial k d ‖ξ‖) := by
    filter_upwards [hF] with ξ hFξ
    exact norm_mul_le_decay hA hB hR hd had (hK ξ) hFξ
  have hHint : Integrable (fun ξ : R2 => C * (A * helmholtzBoundRadial k d ‖ξ‖ +
      B * (c * helmholtzBoundRadial k (d / 2) ‖ξ‖))) :=
    (((integrable_helmholtzBound hk hd.ne').const_mul A).add
      (((integrable_helmholtzBound hk (by positivity : d / 2 ≠ 0)).const_mul c).const_mul
        B)).const_mul C
  have hint : Integrable (fun ξ => K ξ * F ξ) := by
    refine hHint.mono' hmeas ?_
    filter_upwards [hpt] with ξ h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have := mul_helmholtzBoundRadial_le (r := ‖ξ‖) hk hd (k := k)
    have := helmholtzBoundRadial_nonneg k d ‖ξ‖
    nlinarith
  refine ⟨hint, ?_⟩
  rw [← integral_add_compl (s := closedBall (0 : R2) Ξ) measurableSet_closedBall hint,
    add_sub_cancel_left]
  set E4 := Real.exp (-(Real.pi * d * Ξ / 4)) with hE4
  have hg : Integrable (fun ξ : R2 => (C * E4 * (A + B * c)) *
      helmholtzBoundRadial k (d / 4) ‖ξ‖) :=
    (integrable_helmholtzBound hk (by positivity : d / 4 ≠ 0)).const_mul _
  have hbd : ∀ᵐ ξ ∂(volume.restrict (closedBall (0 : R2) Ξ)ᶜ), ‖K ξ * F ξ‖ ≤
      (C * E4 * (A + B * c)) * helmholtzBoundRadial k (d / 4) ‖ξ‖ := by
    filter_upwards [ae_restrict_of_ae hpt,
      ae_restrict_mem (measurableSet_closedBall (x := (0 : R2)) (ε := Ξ)).compl] with ξ h hξ
    have hr : Ξ < ‖ξ‖ := by
      simpa [mem_closedBall, dist_zero_right] using hξ
    have := decay_le_tail (A := A) (B := B) hk hA hB hd hΞ hr
    calc ‖K ξ * F ξ‖ ≤ C * ((A + B * ‖ξ‖) * helmholtzBoundRadial k d ‖ξ‖) := h
      _ ≤ C * (E4 * ((A + B * c) * helmholtzBoundRadial k (d / 4) ‖ξ‖)) :=
          mul_le_mul_of_nonneg_left this hC
      _ = _ := by ring
  calc ‖∫ ξ in (closedBall (0 : R2) Ξ)ᶜ, K ξ * F ξ‖
      ≤ ∫ ξ in (closedBall (0 : R2) Ξ)ᶜ, (C * E4 * (A + B * c)) *
          helmholtzBoundRadial k (d / 4) ‖ξ‖ :=
        norm_integral_le_of_norm_le hg.integrableOn hbd
    _ ≤ ∫ ξ : R2, (C * E4 * (A + B * c)) * helmholtzBoundRadial k (d / 4) ‖ξ‖ :=
        setIntegral_le_integral hg (Eventually.of_forall fun ξ =>
          mul_nonneg (by positivity) (helmholtzBoundRadial_nonneg _ _ _))
    _ = _ := integral_const_mul _ _

/-- The constant `A` of the face-density decay. -/
def faceDecayA (k a : ℝ) (i : Fin 6) (q χ : R3 → ℂ) : ℝ :=
  (∫ y in facePiece a i, ‖q y * Δ χ y‖) +
    2 * |k| * ∑ j : Fin 3, ∫ y in facePiece a i, ‖q y * dirDeriv e3 j χ y‖

/-- The constant `B` of the face-density decay. -/
def faceDecayB (a : ℝ) (i : Fin 6) (q χ : R3 → ℂ) : ℝ :=
  8 * Real.pi * ∑ j : Fin 3, ∫ y in facePiece a i, ‖q y * dirDeriv e3 j χ y‖

theorem faceDecayA_nonneg (k a : ℝ) (i : Fin 6) (q χ : R3 → ℂ) : 0 ≤ faceDecayA k a i q χ := by
  unfold faceDecayA
  have h1 : 0 ≤ ∑ j : Fin 3, ∫ y in facePiece a i, ‖q y * dirDeriv e3 j χ y‖ :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun y => norm_nonneg _
  have h2 : 0 ≤ ∫ y in facePiece a i, ‖q y * Δ χ y‖ := integral_nonneg fun y => norm_nonneg _
  positivity

theorem faceDecayB_nonneg (a : ℝ) (i : Fin 6) (q χ : R3 → ℂ) : 0 ≤ faceDecayB a i q χ := by
  unfold faceDecayB
  have h1 : 0 ≤ ∑ j : Fin 3, ∫ y in facePiece a i, ‖q y * dirDeriv e3 j χ y‖ :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun y => norm_nonneg _
  positivity

/-- **Face-density decay in `(A + B|ξ|) B_a` form.** -/
theorem norm_faceDensity_le_decay {k a : ℝ} (ha : 0 ≤ a) (i : Fin 6) {q χ : R3 → ℂ}
    (h0 : IntegrableOn (fun y => q y * Δ χ y) (facePiece a i))
    (hj : ∀ j : Fin 3, IntegrableOn (fun y => q y * dirDeriv e3 j χ y) (facePiece a i))
    (ξ : R2) :
    ‖faceDensity k a i q χ ξ‖ ≤
      (faceDecayA k a i q χ + faceDecayB a i q χ * ‖ξ‖) * helmholtzBoundRadial k a ‖ξ‖ := by
  refine (norm_faceDensity_le ha i h0 hj ξ).trans (le_of_eq ?_)
  unfold faceDecayA faceDecayB
  ring

/-- **The face tails of the `h`-equation.** For the true face densities `Kᵢ = faceK` (`2R < a`,
`d = a - 2R`), the face pairing `Pᵢ(ξ) = cwPair(μ', μᵢ(ξ))` and any `g` with
`|gᵢ(ξ)| ≤ C_g e^{R t(ξ)}` a.e. (the growth class), for `Ξ ≥ k/π`:
`|∫ Kᵢ Pᵢ k² gᵢ - ∫_{|ξ| ≤ Ξ} Kᵢ Pᵢ k² gᵢ| ≤ C e^{-πdΞ/4} (A + B(2/d + k)/(2π)) ∫ B_{d/4}`,
`C = ‖P‖ ‖U₀‖ |X| e^{R|Im μ'|} k² C_g`, `A, B` the face-density constants. -/
theorem norm_faceIntegral_tail_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ} (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (μ' : ComplexVec3) (i : Fin 6) {g : R2 → ℂ}
    (hgm : AEStronglyMeasurable g volume) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg : ∀ᵐ ξ : R2, ‖g ξ‖ ≤ Cg * Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)))
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) :
    ‖(∫ ξ : R2, faceK k a i h hL χ ξ * (cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ) *
        (((k ^ 2 : ℝ) : ℂ) * g ξ))) -
      ∫ ξ in closedBall (0 : R2) Ξ, faceK k a i h hL χ ξ *
        (cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ) * (((k ^ 2 : ℝ) : ℂ) * g ξ))‖ ≤
      ‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ *
          (sqrtVol X ^ 2 * Real.exp (‖μ'.im‖ * R)) * k ^ 2 * Cg *
        Real.exp (-(Real.pi * (a - 2 * R) * Ξ / 4)) *
        (faceDecayA k a i (novKer k h hL) χ + faceDecayB a i (novKer k h hL) χ *
          ((2 / (a - 2 * R) + k) / (2 * Real.pi))) *
        ∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 4) ‖ξ‖ := by
  have ha : 0 ≤ a := by linarith
  have hq := integrableOn_novikovKernel_ball (k := k) h hL hr hrL.le
  have hχ2 : ContDiff ℝ 2 χ := contDiff_two_of_top hχ
  have h0 : IntegrableOn (fun y => novKer k h hL y * Δ χ y) (facePiece a i) :=
    (integrable_mul_of_integrableOn_ball hq (continuous_laplacian hχ2)
      (hχc.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset χ)))
      ((tsupport_laplacian_subset χ).trans hχs)).integrableOn
  have hj : ∀ j : Fin 3, IntegrableOn (fun y => novKer k h hL y * dirDeriv e3 j χ y)
      (facePiece a i) := fun j =>
    (integrable_mul_of_integrableOn_ball hq (continuous_dirDeriv e3 j hχ2)
      (hasCompactSupport_dirDeriv e3 j hχc) ((tsupport_dirDeriv_subset j χ).trans hχs)).integrableOn
  have hKm := (faceK_integrable hk h hL hr hrL hχ hχc hχs hR.le hRa i).1
  set CP := ‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ *
    (sqrtVol X ^ 2 * Real.exp (‖μ'.im‖ * R)) with hCP
  have hCP0 : 0 ≤ CP := by
    rw [hCP]
    have := sqrtVol_nonneg X
    positivity
  have hPc := continuous_cwPair_faceVec hX hR hXsub η hunit μ' (faceIso i)
  have hF : ∀ᵐ ξ : R2, ‖cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ) *
      (((k ^ 2 : ℝ) : ℂ) * g ξ)‖ ≤ (CP * k ^ 2 * Cg) *
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) := by
    filter_upwards [hg] with ξ hgξ
    have hP := norm_cwPair_faceVec_le hX hR hXsub η hunit μ' (faceIso i) ξ
    rw [← hCP] at hP
    set t := Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)
    have he : Real.exp (2 * R * t) = Real.exp (R * t) * Real.exp (R * t) := by
      rw [← Real.exp_add]; ring_nf
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), he]
    have hEt := Real.exp_pos (R * t)
    calc ‖cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ)‖ * (k ^ 2 * ‖g ξ‖)
        ≤ (CP * Real.exp (R * t)) * (k ^ 2 * (Cg * Real.exp (R * t))) :=
          mul_le_mul hP (mul_le_mul_of_nonneg_left hgξ (by positivity)) (by positivity)
            (by positivity)
      _ = _ := by ring
  have hmeas : AEStronglyMeasurable (fun ξ => faceK k a i h hL χ ξ *
      (cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ) * (((k ^ 2 : ℝ) : ℂ) * g ξ))) volume :=
    hKm.mul (hPc.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul hgm))
  have key := (norm_integral_sub_setIntegral_closedBall_le (k := k) (R := R) (a := a)
    (d := a - 2 * R) (C := CP * k ^ 2 * Cg) (A := faceDecayA k a i (novKer k h hL) χ)
    (B := faceDecayB a i (novKer k h hL) χ) hk (faceDecayA_nonneg _ _ _ _ _)
    (faceDecayB_nonneg _ _ _ _) (by positivity) hR.le (by linarith) (by linarith)
    (K := faceK k a i h hL χ) (fun ξ => norm_faceDensity_le_decay ha i h0 hj ξ) hF hmeas hΞ).2
  refine key.trans (le_of_eq ?_)
  rw [hCP]

/-- The face tail bound tends to `0` as `Ξ → ∞`. -/
theorem tendsto_faceTailBound (C d M : ℝ) (hd : 0 < d) :
    Tendsto (fun Ξ : ℝ => C * Real.exp (-(Real.pi * d * Ξ / 4)) * M) atTop (𝓝 0) := by
  have h : Tendsto (fun Ξ : ℝ => -(Real.pi * d * Ξ / 4)) atTop atBot := by
    have : Tendsto (fun Ξ : ℝ => Real.pi * d / 4 * Ξ) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    refine tendsto_neg_atTop_atBot.comp (this.congr fun Ξ => ?_)
    ring
  have := ((Real.tendsto_exp_atBot.comp h).const_mul C).mul_const M
  simpa using this

end Tails

end MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D
