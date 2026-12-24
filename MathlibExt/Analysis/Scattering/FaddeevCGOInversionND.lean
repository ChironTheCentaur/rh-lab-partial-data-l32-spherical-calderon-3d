/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-!
# Arbitrary-Contrast Higher-Dimensional (`d ≥ 3`) Faddeev–Hähner CGO Inversion &
  Alessandrini–Novikov `O((log(1/δ))^{-(2α/(2α+d))})` Stability

Central-spine generalization of `FaddeevCGOInversion3D` and `NoisyFaddeevCGOInversion3D` to
**every Euclidean dimension `d ≥ 3`** (`Rd d = EuclideanSpace ℝ (Fin d)`), establishing closed-form
arbitrary-contrast nonlinear inverse scattering with **zero Born smallness restriction**:

1. **`d`-Dimensional Ball Volume, CGO Orthonormal Frame (`d ≥ 3`), Null-Shell Complex Wavevectors,
   & Classical `d`-Dim Helmholtz PDE (`unitBallVol`, `volume_closedBall_Rd`, `ComplexVec`,
   `cgoFrameND`, `cgoVec1ND`, `cgoVec2ND`, `cgoPlaneWaveND`, `helmholtz_cgoPlaneWaveND_cgoVec1`,
   `helmholtz_cgoPlaneWaveND_cgoVec2`, `faddeevDiffOpND_shiftedModeND`,
   `helmholtz_cgoPlaneWaveND_mul_shiftedModeND`):**
   - For any dimension `d ≥ 3` and any frequency `ξ ∈ ℝᵈ`, constructs an orthonormal frame
     `b = cgoFrameND hd ξ` aligned with `ξ` along `e₀ = b ⟨0, _⟩` (`⟪ξ, e_j⟫ = 0` for all `j ≠ 0`)
     and null-shell complex wavevectors `ζ₁, ζ₂ ∈ ℂᵈ` with `ζ₁ · ζ₁ = k²`, `ζ₂ · ζ₂ = k²`,
     `ζ₁ - ζ₂ = ξ`, and exact classical `d`-dim Helmholtz PDE `(Δ + k²) e^{i ζ_j · x} = 0`.
2. **Dimension-Independent Uniform Faddeev Eigenvalue Bound & Hähner Periodic `d`-Torus Resolvent
   (`faddeevEigND_im`, `norm_faddeevEigND_ge`, `l2ZdDiagCLM`, `faddeevTorusOpND`,
   `norm_faddeevTorusOpND_le`, `faddeevTorusOpND_mFourierLp`):**
   - Proves `(λ_n).im = (4 π √(s² + ‖ξ‖²/4) / L) (n₂ + 1/2)` in EVERY dimension `d ≥ 3` (all
     transverse coordinates `j ≥ 3` contribute purely real terms to `λ_n`), yielding the
     dimension-independent resolvent bound `‖G_{ζ₂}‖ ≤ L / (2 π s)` on `L²(𝕋ᵈ)`.
3. **`d`-Dimensional Box-to-Torus Pushforward (`L^{-d}`), Arbitrary-Contrast Closed-Form Faddeev
   CGO Recovery, Finite-`N` Truncation, & Global `d`-Dim Sylvester–Uhlmann Uniqueness
   (`map_torusToBoxND_eq`, `cgoRemainderND`, `cgoRemainderTruncND`, `cgoScatteringTransformND`,
   `cgoScatteringTransformTruncND`, `norm_cgoScatteringTransformND_sub_fourier_le`,
   `norm_cgoScatteringTransformTruncND_sub_fourier_le`,
   `tendsto_cgoScatteringTransformND_eq_fourier`, `sylvester_uhlmann_global_uniqueness_ND`):**
   - Proves `Measure.map (torusToBoxND b L) (torusMeasureND d) =
       L⁻ᵈ • volume.restrict (boxSetND b L)`.
   - Recovers `𝓕(1_X η)((2π)⁻¹ • ξ)` at exact `O(s⁻¹)` rate with prefactor `L^(d+1) k² ‖η‖²`,
     uniformly for exact and finite-`N` truncated CGO Neumann series (`‖T_s - T_s^{(N)}‖ = O(q^N)`),
     and deduces **global arbitrary-contrast Sylvester–Uhlmann uniqueness** for all `d ≥ 3`.
4. **Global Arbitrary-Contrast Direct Hölder `O(δ^{2α/(2α+d)})` & Alessandrini–Novikov Logarithmic
   `O((log(1/δ))^{-(2α/(2α+d))})` `L²(ℝᵈ)` Spatial Stability
   (`noisy_cgo_direct_fourier_linear_stability_ND`, `noisy_cgo_alessandrini_fourier_stability_ND`,
   `cgoBandlimitedReconND`, `optimal_cutoff_balance_ND`, `noisy_cgo_direct_L2_holder_stability_ND`,
   `noisy_cgo_alessandrini_L2_log_stability_ND`):**
   - Balances bandlimited `L²(ℝᵈ)` Fourier inversion (`√(ω_d) ε ρ^{d/2}`) against Sobolev `H^α(ℝᵈ)`
     high-frequency decay (`S_H ρ^{-α}`) at `ρ = ε^{-2/(2α+d)}` to obtain the exact `d`-dimensional
     Hölder rate `O(δ^{2α/(2α+d)})` (direct noise) and Alessandrini–Novikov logarithmic rate
     `O((log(1/δ))^{-(2α/(2α+d))})` under `δ exp(c R s)` exterior noise at double-logarithmic depth.
5. **Constructive Smooth `C_c^∞(B_1 ⊂ ℝᵈ)` Arbitrary-Amplitude Witness & Grand `d ≥ 3` Capstone
   (`exists_smooth_sobolev_alessandrini_witness_ND`, `faddeev_cgo_ND_grand_capstone`):**
   - Constructs an explicit smooth bump `η₀ ∈ C_c^∞(B_1 ⊂ ℝᵈ)` of arbitrarily large `L²(ℝᵈ)` norm
     `> B`, finite `H^α(ℝᵈ)` Sobolev energy for every `α > 0`, and full Alessandrini logarithmic
     `L²(ℝᵈ)` reconstruction in every dimension `d ≥ 3`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace SchwartzMap

open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-! ### Section 1: `d`-dim ball volume, CGO frame (`d ≥ 3`), & classical `d`-dim Helmholtz PDE -/

section DimensionNDFrameAndPDE

/-- `d`-dimensional Euclidean space `ℝᵈ = EuclideanSpace ℝ (Fin d)`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Essentially bounded complex scatterer contrasts `L^∞(X)` on `X ⊆ ℝᵈ`. -/
abbrev LInfRd (d : ℕ) (X : Set (Rd d)) := Lp ℂ ∞ ((volume : Measure (Rd d)).restrict X)

/-- Volume of the unit `d`-dimensional Euclidean ball `ω_d = π^{d/2} / Γ(d/2 + 1)`. -/
def unitBallVol (d : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

theorem unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  unfold unitBallVol
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Exact Lebesgue volume of a closed ball of radius `r ≥ 0` in `ℝᵈ`:
`volume (closedBall x r) = ENNReal.ofReal (unitBallVol d * r ^ d)`. -/
theorem volume_closedBall_Rd (d : ℕ) (x : Rd d) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (unitBallVol d * r ^ d) := by
  cases d with
  | zero =>
      have hcb : Metric.closedBall x r = Set.univ := by
        ext y
        simp only [Metric.mem_closedBall, Set.mem_univ, iff_true]
        rw [Subsingleton.elim y x, dist_self]
        exact hr
      have hvol : (volume : Measure (Rd 0)) Set.univ = 1 := by
        have hmp := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
          (s := (Set.univ : Set (Rd 0))) MeasurableSet.univ.nullMeasurableSet
        rw [← hmp]
        change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
        rw [Measure.pi_univ]
        simp
      rw [hcb, hvol]
      simp [unitBallVol]
  | succ m =>
      rw [EuclideanSpace.volume_closedBall (Fin (m + 1)) x r, Fintype.card_fin,
        ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr (m + 1)), mul_comm]
      rfl

/-- Canonical first three basis indices in `Fin d` for `d ≥ 3`. -/
def idx0 {d : ℕ} (hd : 3 ≤ d) : Fin d := ⟨0, by omega⟩

/-- Second canonical basis index in `Fin d` for `d ≥ 3`. -/
def idx1 {d : ℕ} (hd : 3 ≤ d) : Fin d := ⟨1, by omega⟩

/-- Third canonical basis index in `Fin d` for `d ≥ 3`. -/
def idx2 {d : ℕ} (hd : 3 ≤ d) : Fin d := ⟨2, by omega⟩

theorem idx0_ne_idx1 {d : ℕ} (hd : 3 ≤ d) : idx0 hd ≠ idx1 hd := by
  intro h; have := congrArg Fin.val h; simp [idx0, idx1] at this

theorem idx0_ne_idx2 {d : ℕ} (hd : 3 ≤ d) : idx0 hd ≠ idx2 hd := by
  intro h; have := congrArg Fin.val h; simp [idx0, idx2] at this

theorem idx1_ne_idx2 {d : ℕ} (hd : 3 ≤ d) : idx1 hd ≠ idx2 hd := by
  intro h; have := congrArg Fin.val h; simp [idx1, idx2] at this

/-- A complex wavevector `ζ = ζ.re + i ζ.im ∈ ℂᵈ` in `d` dimensions. -/
structure ComplexVec (d : ℕ) where
  /-- Real part of the complex wavevector in `ℝᵈ`. -/
  re : Rd d
  /-- Imaginary part of the complex wavevector in `ℝᵈ`. -/
  im : Rd d

/-- Bilinear (non-Hermitian) complex dot product `ζ · w = ∑ j, ζ_j w_j` on `ComplexVec d`. -/
def cdotND {d : ℕ} (ζ w : ComplexVec d) : ℂ :=
  ((⟪ζ.re, w.re⟫ - ⟪ζ.im, w.im⟫ : ℝ) : ℂ) +
    Complex.I * ((⟪ζ.re, w.im⟫ + ⟪ζ.im, w.re⟫ : ℝ) : ℂ)

/-- Complex pairing `ζ · x = ⟨ζ.re, x⟩ + i ⟨ζ.im, x⟩` of `ζ ∈ ℂᵈ` with `x ∈ ℝᵈ`. -/
def evalRND {d : ℕ} (ζ : ComplexVec d) (x : Rd d) : ℂ :=
  (⟪ζ.re, x⟫ : ℂ) + Complex.I * (⟪ζ.im, x⟫ : ℂ)

/-- Continuous `ℝ`-linear map `x ↦ ζ · x` associated to `ζ : ComplexVec d`. -/
def evalRCLMND {d : ℕ} (ζ : ComplexVec d) : Rd d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ ζ.re) +
    Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ ζ.im))

@[simp]
theorem evalRCLMND_apply {d : ℕ} (ζ : ComplexVec d) (x : Rd d) :
    evalRCLMND ζ x = evalRND ζ x := by
  simp [evalRCLMND, evalRND, Complex.ofRealCLM_apply]

theorem cdotND_self {d : ℕ} (ζ : ComplexVec d) :
    cdotND ζ ζ = ((‖ζ.re‖ ^ 2 - ‖ζ.im‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * ((2 * ⟪ζ.re, ζ.im⟫ : ℝ) : ℂ) := by
  unfold cdotND
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm ζ.im ζ.re]
  congr 2
  push_cast
  ring

theorem sum_sq_evalRND_orthonormalBasis {d : ℕ} (ζ : ComplexVec d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) :
    ∑ j : Fin d, (evalRND ζ (b j)) ^ 2 = cdotND ζ ζ := by
  have hre : ∑ j : Fin d, ⟪ζ.re, b j⟫ ^ 2 = ⟪ζ.re, ζ.re⟫ := by
    rw [← b.sum_inner_mul_inner ζ.re ζ.re]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq, real_inner_comm (b j) ζ.re]
  have him : ∑ j : Fin d, ⟪ζ.im, b j⟫ ^ 2 = ⟪ζ.im, ζ.im⟫ := by
    rw [← b.sum_inner_mul_inner ζ.im ζ.im]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq, real_inner_comm (b j) ζ.im]
  have hmix : ∑ j : Fin d, ⟪ζ.re, b j⟫ * ⟪ζ.im, b j⟫ = ⟪ζ.re, ζ.im⟫ := by
    rw [← b.sum_inner_mul_inner ζ.re ζ.im]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (b j) ζ.im]
  have hexp : ∀ j : Fin d,
      (evalRND ζ (b j)) ^ 2 =
        (((⟪ζ.re, b j⟫ ^ 2 - ⟪ζ.im, b j⟫ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * (⟪ζ.re, b j⟫ * ⟪ζ.im, b j⟫) : ℝ) : ℂ)) := by
    intro j
    unfold evalRND
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hre, him, hmix]
  unfold cdotND
  rw [real_inner_comm ζ.im ζ.re]
  push_cast
  ring

/-- Existence of a `d`-dimensional CGO orthonormal frame adapted to any frequency `ξ ∈ ℝᵈ`
(`d ≥ 3`): `b (idx0 hd)` aligns with `ξ` and every other basis vector `b j` (`j ≠ idx0 hd`) is
orthogonal to `ξ`. -/
theorem exists_cgoFrameND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) :
    ∃ b : OrthonormalBasis (Fin d) ℝ (Rd d),
      ⟪ξ, b (idx0 hd)⟫ = ‖ξ‖ ∧ ∀ j : Fin d, j ≠ idx0 hd → ⟪ξ, b j⟫ = 0 := by
  by_cases hξ : ξ = 0
  · refine ⟨EuclideanSpace.basisFun (Fin d) ℝ, ?_, fun j _ => ?_⟩ <;> simp [hξ]
  · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let v : Fin d → Rd d := fun _ => ‖ξ‖⁻¹ • ξ
    have hv : Orthonormal ℝ (({idx0 hd} : Set (Fin d)).domRestrict v) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.mem_singleton_iff] at hi hj
      subst hi; subst hj
      simp only [Set.domRestrict_apply, ↓reduceIte, v, real_inner_self_eq_norm_sq]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne', one_pow]
    have hcard : Module.finrank ℝ (Rd d) = Fintype.card (Fin d) := by
      rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb0 : b (idx0 hd) = ‖ξ‖⁻¹ • ξ := hb (idx0 hd) (Set.mem_singleton _)
    have hξeq : ξ = ‖ξ‖ • b (idx0 hd) := by
      rw [hb0, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    refine ⟨b, ?_, fun j hj => ?_⟩
    · rw [hb0, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hnorm_pos.ne']
    · rw [hξeq, real_inner_smul_left, b.orthonormal.2 hj.symm, mul_zero]

/-- `d`-dimensional CGO orthonormal frame adapted to frequency `ξ ∈ ℝᵈ` (`d ≥ 3`). -/
def cgoFrameND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) : OrthonormalBasis (Fin d) ℝ (Rd d) :=
  Classical.choose (exists_cgoFrameND hd ξ)

theorem cgoFrameND_inner_zero {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) :
    ⟪ξ, cgoFrameND hd ξ (idx0 hd)⟫ = ‖ξ‖ :=
  (Classical.choose_spec (exists_cgoFrameND hd ξ)).1

theorem cgoFrameND_inner_ne_zero {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) {j : Fin d} (hj : j ≠ idx0 hd) :
    ⟪ξ, cgoFrameND hd ξ j⟫ = 0 :=
  (Classical.choose_spec (exists_cgoFrameND hd ξ)).2 j hj

/-- Imaginary CGO growth amplitude `β(ξ, s) = √(s² + ‖ξ‖² / 4)` on `ℝᵈ`. -/
def cgoBetaND {d : ℕ} (ξ : Rd d) (s : ℝ) : ℝ :=
  Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4)

theorem cgoBetaND_ge_self {d : ℕ} (ξ : Rd d) {s : ℝ} (hs : 0 ≤ s) : s ≤ cgoBetaND ξ s := by
  unfold cgoBetaND
  calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs).symm
    _ ≤ Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ‖])

theorem cgoBetaND_pos {d : ℕ} (ξ : Rd d) {s : ℝ} (hs : 0 < s) : 0 < cgoBetaND ξ s :=
  lt_of_lt_of_le hs (cgoBetaND_ge_self ξ hs.le)

/-- First `d`-dimensional Sylvester–Uhlmann CGO wavevector
`ζ₁ = (1/2) ξ + √(s² + k²) e₁ + i √(s² + ‖ξ‖²/4) e₂`. -/
def cgoVec1ND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s : ℝ) : ComplexVec d :=
  ⟨(1 / 2 : ℝ) • ξ + cgoAlpha k s • cgoFrameND hd ξ (idx1 hd),
    cgoBetaND ξ s • cgoFrameND hd ξ (idx2 hd)⟩

/-- Second `d`-dimensional Sylvester–Uhlmann CGO wavevector
`ζ₂ = -(1/2) ξ + √(s² + k²) e₁ + i √(s² + ‖ξ‖²/4) e₂`. -/
def cgoVec2ND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s : ℝ) : ComplexVec d :=
  ⟨(-(1 / 2 : ℝ)) • ξ + cgoAlpha k s • cgoFrameND hd ξ (idx1 hd),
    cgoBetaND ξ s • cgoFrameND hd ξ (idx2 hd)⟩

/-- Exact complex null-shell identity `ζ₁ · ζ₁ = k²` in every dimension `d ≥ 3`. -/
theorem cdotND_cgoVec1ND_self {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s : ℝ) :
    cdotND (cgoVec1ND hd ξ k s) (cgoVec1ND hd ξ k s) = (k : ℂ) ^ 2 := by
  rw [cdotND_self]
  set b := cgoFrameND hd ξ
  have h1 : ⟪ξ, b (idx1 hd)⟫ = 0 := cgoFrameND_inner_ne_zero hd ξ (idx0_ne_idx1 hd).symm
  have h2 : ⟪ξ, b (idx2 hd)⟫ = 0 := cgoFrameND_inner_ne_zero hd ξ (idx0_ne_idx2 hd).symm
  have h12 : ⟪b (idx1 hd), b (idx2 hd)⟫ = 0 := b.orthonormal.2 (idx1_ne_idx2 hd)
  have hn1 : ‖b (idx1 hd)‖ = 1 := b.orthonormal.1 (idx1 hd)
  have hn2 : ‖b (idx2 hd)‖ = 1 := b.orthonormal.1 (idx2 hd)
  have hre_sq : ‖(cgoVec1ND hd ξ k s).re‖ ^ 2 = ‖ξ‖ ^ 2 / 4 + (s ^ 2 + k ^ 2) := by
    change ‖(1 / 2 : ℝ) • ξ + cgoAlpha k s • b (idx1 hd)‖ ^ 2 = _
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hn1, mul_one,
      real_inner_smul_left, real_inner_smul_right, h1, mul_pow, sq_abs, sq_abs]
    unfold cgoAlpha
    rw [Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + k ^ 2)]
    ring
  have him_sq : ‖(cgoVec1ND hd ξ k s).im‖ ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 := by
    change ‖cgoBetaND ξ s • b (idx2 hd)‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, hn2, mul_one, sq_abs]
    unfold cgoBetaND
    rw [Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + ‖ξ‖ ^ 2 / 4)]
  have horth : ⟪(cgoVec1ND hd ξ k s).re, (cgoVec1ND hd ξ k s).im⟫ = 0 := by
    change ⟪(1 / 2 : ℝ) • ξ + cgoAlpha k s • b (idx1 hd), cgoBetaND ξ s • b (idx2 hd)⟫ = 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, h2,
      real_inner_smul_left, real_inner_smul_right, h12]
    ring
  rw [hre_sq, him_sq, horth]
  push_cast
  ring

/-- Exact complex null-shell identity `ζ₂ · ζ₂ = k²` in every dimension `d ≥ 3`. -/
theorem cdotND_cgoVec2ND_self {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s : ℝ) :
    cdotND (cgoVec2ND hd ξ k s) (cgoVec2ND hd ξ k s) = (k : ℂ) ^ 2 := by
  rw [cdotND_self]
  set b := cgoFrameND hd ξ
  have h1 : ⟪ξ, b (idx1 hd)⟫ = 0 := cgoFrameND_inner_ne_zero hd ξ (idx0_ne_idx1 hd).symm
  have h2 : ⟪ξ, b (idx2 hd)⟫ = 0 := cgoFrameND_inner_ne_zero hd ξ (idx0_ne_idx2 hd).symm
  have h12 : ⟪b (idx1 hd), b (idx2 hd)⟫ = 0 := b.orthonormal.2 (idx1_ne_idx2 hd)
  have hn1 : ‖b (idx1 hd)‖ = 1 := b.orthonormal.1 (idx1 hd)
  have hn2 : ‖b (idx2 hd)‖ = 1 := b.orthonormal.1 (idx2 hd)
  have hre_sq : ‖(cgoVec2ND hd ξ k s).re‖ ^ 2 = ‖ξ‖ ^ 2 / 4 + (s ^ 2 + k ^ 2) := by
    change ‖(-(1 / 2 : ℝ)) • ξ + cgoAlpha k s • b (idx1 hd)‖ ^ 2 = _
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hn1, mul_one,
      real_inner_smul_left, real_inner_smul_right, h1, mul_pow, sq_abs, sq_abs]
    unfold cgoAlpha
    rw [Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + k ^ 2)]
    ring
  have him_sq : ‖(cgoVec2ND hd ξ k s).im‖ ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 := by
    change ‖cgoBetaND ξ s • b (idx2 hd)‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, hn2, mul_one, sq_abs]
    unfold cgoBetaND
    rw [Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + ‖ξ‖ ^ 2 / 4)]
  have horth : ⟪(cgoVec2ND hd ξ k s).re, (cgoVec2ND hd ξ k s).im⟫ = 0 := by
    change ⟪(-(1 / 2 : ℝ)) • ξ + cgoAlpha k s • b (idx1 hd), cgoBetaND ξ s • b (idx2 hd)⟫ = 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, h2,
      real_inner_smul_left, real_inner_smul_right, h12]
    ring
  rw [hre_sq, him_sq, horth]
  push_cast
  ring

/-- Exact real frequency difference `ζ₁ · x - ζ₂ · x = ⟨ξ, x⟩` on `ℝᵈ`. -/
theorem evalRND_cgoVec1ND_sub_cgoVec2ND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s : ℝ) (x : Rd d) :
    evalRND (cgoVec1ND hd ξ k s) x - evalRND (cgoVec2ND hd ξ k s) x = (⟪ξ, x⟫ : ℂ) := by
  unfold evalRND cgoVec1ND cgoVec2ND
  simp only [inner_add_left, real_inner_smul_left]
  push_cast
  ring

/-- Exact complex plane-wave cancellation `e^{-i ζ₁ · x} e^{i ζ₂ · x} = e^{-i ⟨ξ, x⟩}` on `ℝᵈ`. -/
theorem cgoPlaneWaveND_cancel {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s : ℝ) (x : Rd d) :
    Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) x) *
        Complex.exp (Complex.I * evalRND (cgoVec2ND hd ξ k s) x) =
      Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  have hsub := evalRND_cgoVec1ND_sub_cgoVec2ND hd ξ k s x
  calc -Complex.I * evalRND (cgoVec1ND hd ξ k s) x + Complex.I * evalRND (cgoVec2ND hd ξ k s) x
      = -Complex.I * (evalRND (cgoVec1ND hd ξ k s) x - evalRND (cgoVec2ND hd ξ k s) x) := by ring
    _ = -Complex.I * (⟪ξ, x⟫ : ℂ) := by rw [hsub]

/-- Complex plane wave `cgoPlaneWaveND ζ x = exp (i ζ · x)` on `ℝᵈ`. -/
def cgoPlaneWaveND {d : ℕ} (ζ : ComplexVec d) (x : Rd d) : ℂ :=
  Complex.exp (Complex.I * evalRND ζ x)

private theorem hasFDerivAt_cexp_clmND {d : ℕ} (L : Rd d →L[ℝ] ℂ) (x : Rd d) :
    HasFDerivAt (fun y : Rd d => Complex.exp (L y)) (Complex.exp (L x) • L) x := by
  have hexp : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L x))).restrictScalars ℝ)
      (L x) := (Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ
  have hcomp := hexp.comp x L.hasFDerivAt
  have heq :
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (Complex.exp (L x))).restrictScalars ℝ).comp L =
        Complex.exp (L x) • L := by
    ext v; simp [mul_comm]
  rw [heq] at hcomp
  exact hcomp

private theorem fderiv_cexp_clmND {d : ℕ} (L : Rd d →L[ℝ] ℂ) (x : Rd d) :
    fderiv ℝ (fun y : Rd d => Complex.exp (L y)) x = Complex.exp (L x) • L :=
  (hasFDerivAt_cexp_clmND L x).fderiv

private theorem hasFDerivAt_fderiv_cexp_clmND {d : ℕ} (L : Rd d →L[ℝ] ℂ) (x : Rd d) :
    HasFDerivAt (fun y : Rd d => fderiv ℝ (fun z : Rd d => Complex.exp (L z)) y)
      ((Complex.exp (L x) • L).smulRight L) x := by
  have hfun : (fun y : Rd d => fderiv ℝ (fun z : Rd d => Complex.exp (L z)) y) =
      fun y : Rd d => Complex.exp (L y) • L := funext (fderiv_cexp_clmND L)
  rw [hfun]
  exact (hasFDerivAt_cexp_clmND L x).smul_const L

/-- Exact `d`-dimensional Laplacian formula for any exponential of a linear map `Rd d →L[ℝ] ℂ`. -/
theorem laplacian_cexp_clmND {d : ℕ} (L : Rd d →L[ℝ] ℂ)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (x : Rd d) :
    Δ (fun y : Rd d => Complex.exp (L y)) x = (∑ j : Fin d, (L (b j)) ^ 2) * Complex.exp (L x) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    (hasFDerivAt_fderiv_cexp_clmND L x).fderiv, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Exact classical `d`-dimensional Helmholtz identity for any complex plane wave:
`Δ (cgoPlaneWaveND ζ) x + (ζ · ζ) * cgoPlaneWaveND ζ x = 0` everywhere on `ℝᵈ`. -/
theorem laplacian_cgoPlaneWaveND {d : ℕ} (ζ : ComplexVec d) (x : Rd d) :
    Δ (cgoPlaneWaveND ζ) x + cdotND ζ ζ * cgoPlaneWaveND ζ x = 0 := by
  let L : Rd d →L[ℝ] ℂ := Complex.I • evalRCLMND ζ
  have hfun : cgoPlaneWaveND ζ = fun y : Rd d => Complex.exp (L y) := by
    ext y; simp [cgoPlaneWaveND, L]
  rw [hfun, laplacian_cexp_clmND L (EuclideanSpace.basisFun (Fin d) ℝ) x]
  have hsum : ∑ j : Fin d, (L (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2 = -cdotND ζ ζ := by
    have hterm : ∀ j : Fin d,
        (L (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2 =
          -(evalRND ζ (EuclideanSpace.basisFun (Fin d) ℝ j)) ^ 2 := by
      intro j; simp [L, mul_pow, Complex.I_sq]
    simp_rw [hterm, Finset.sum_neg_distrib,
      sum_sq_evalRND_orthonormalBasis ζ (EuclideanSpace.basisFun (Fin d) ℝ)]
  rw [hsum]
  ring

/-- **Literal Classical `d`-Dimensional Helmholtz PDE for `cgoPlaneWaveND (cgoVec1ND hd ξ k s)`:**
`(Δ + k²) (e^{i ζ₁ · x}) = 0` everywhere on `ℝᵈ` (`d ≥ 3`). -/
theorem helmholtz_cgoPlaneWaveND_cgoVec1 {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s : ℝ) (x : Rd d) :
    Δ (cgoPlaneWaveND (cgoVec1ND hd ξ k s)) x +
      (k : ℂ) ^ 2 * cgoPlaneWaveND (cgoVec1ND hd ξ k s) x = 0 := by
  simpa [cdotND_cgoVec1ND_self] using laplacian_cgoPlaneWaveND (cgoVec1ND hd ξ k s) x

/-- **Literal Classical `d`-Dimensional Helmholtz PDE for `cgoPlaneWaveND (cgoVec2ND hd ξ k s)`:**
`(Δ + k²) (e^{i ζ₂ · x}) = 0` everywhere on `ℝᵈ` (`d ≥ 3`). -/
theorem helmholtz_cgoPlaneWaveND_cgoVec2 {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s : ℝ) (x : Rd d) :
    Δ (cgoPlaneWaveND (cgoVec2ND hd ξ k s)) x +
      (k : ℂ) ^ 2 * cgoPlaneWaveND (cgoVec2ND hd ξ k s) x = 0 := by
  simpa [cdotND_cgoVec2ND_self] using laplacian_cgoPlaneWaveND (cgoVec2ND hd ξ k s) x

/-- Half-integer-shifted Hähner lattice frequency on the `d`-dimensional `L`-box:
`ν_L(n)_j = (2 π / L) (n_j + (1/2) δ_{j, idx2})`. -/
def shiftedFreqND {d : ℕ} (hd : 3 ≤ d) (L : ℝ) (n : Fin d → ℤ) (j : Fin d) : ℝ :=
  (2 * Real.pi / L) * ((n j : ℝ) + if j = idx2 hd then (1 / 2 : ℝ) else 0)

/-- Smooth half-integer-shifted periodic plane-wave mode on `ℝᵈ` aligned with basis `b`. -/
def shiftedModeND {d : ℕ} (hd : 3 ≤ d) (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ)
    (n : Fin d → ℤ) (x : Rd d) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin d, ((shiftedFreqND hd L n j * ⟪b j, x⟫ : ℝ) : ℂ))

/-- Classical `d`-dimensional Faddeev conjugate-Helmholtz differential operator
`(-Δ - 2 i ζ · ∇) f (x)`. -/
def faddeevDiffOpND {d : ℕ} (ζ : ComplexVec d) (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (f : Rd d → ℂ) (x : Rd d) : ℂ :=
  -(Δ f x) - 2 * Complex.I * ∑ j : Fin d, evalRND ζ (b j) * fderiv ℝ f x (b j)

/-- Exact `d`-dimensional Hähner–Faddeev symbol / eigenvalue
`λ_n = ∑_j (ν_L(n)_j² + 2 (ζ₂ · b_j) ν_L(n)_j)` for mode `n ∈ ℤᵈ`. -/
def faddeevEigND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s L : ℝ) (n : Fin d → ℤ) : ℂ :=
  ∑ j : Fin d,
    (((shiftedFreqND hd L n j : ℝ) : ℂ) ^ 2 +
      2 * evalRND (cgoVec2ND hd ξ k s) (cgoFrameND hd ξ j) * ((shiftedFreqND hd L n j : ℝ) : ℂ))

private def shiftedModeCLMND {d : ℕ} (hd : 3 ≤ d) (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ)
    (n : Fin d → ℤ) : Rd d →L[ℝ] ℂ :=
  ∑ j : Fin d, (Complex.I * (shiftedFreqND hd L n j : ℂ)) •
    (Complex.ofRealCLM.comp (innerSL ℝ (b j)))

private theorem shiftedModeCLMND_apply {d : ℕ} (hd : 3 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) (n : Fin d → ℤ) (x : Rd d) :
    shiftedModeCLMND hd b L n x =
      Complex.I * ∑ j : Fin d, ((shiftedFreqND hd L n j * ⟪b j, x⟫ : ℝ) : ℂ) := by
  simp only [shiftedModeCLMND, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

private theorem shiftedModeCLMND_basis {d : ℕ} (hd : 3 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) (n : Fin d → ℤ) (j : Fin d) :
    shiftedModeCLMND hd b L n (b j) = Complex.I * (shiftedFreqND hd L n j : ℂ) := by
  rw [shiftedModeCLMND_apply]
  have hinner : ∀ m : Fin d, ⟪b m, b j⟫ = if m = j then 1 else 0 := fun m =>
    (orthonormal_iff_ite.mp b.orthonormal) m j
  simp_rw [hinner, mul_ite, mul_one, mul_zero, apply_ite Complex.ofReal, Complex.ofReal_zero,
    Finset.sum_ite_eq', Finset.mem_univ]
  simp only [ite_true]

/-- **Exact Classical `d`-Dimensional Eigenfunction PDE for Hähner's Shifted Periodic Modes:**
`(-Δ - 2 i ζ₂ · ∇) φ_n = λ_n φ_n` everywhere on `ℝᵈ` (`d ≥ 3`). -/
theorem faddeevDiffOpND_shiftedModeND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s L : ℝ)
    (n : Fin d → ℤ) (x : Rd d) :
    faddeevDiffOpND (cgoVec2ND hd ξ k s) (cgoFrameND hd ξ)
        (shiftedModeND hd (cgoFrameND hd ξ) L n) x =
      faddeevEigND hd ξ k s L n * shiftedModeND hd (cgoFrameND hd ξ) L n x := by
  let b := cgoFrameND hd ξ
  let M : Rd d →L[ℝ] ℂ := shiftedModeCLMND hd b L n
  have hfun : shiftedModeND hd b L n = fun y : Rd d => Complex.exp (M y) := by
    ext y; simp [shiftedModeND, shiftedModeCLMND_apply, M]
  unfold faddeevDiffOpND faddeevEigND
  rw [hfun, laplacian_cexp_clmND M b x]
  simp_rw [fderiv_cexp_clmND M x, smul_apply, smul_eq_mul]
  have hMb : ∀ j : Fin d, M (cgoFrameND hd ξ j) = Complex.I * (shiftedFreqND hd L n j : ℂ) :=
    shiftedModeCLMND_basis hd (cgoFrameND hd ξ) L n
  dsimp only [b]
  simp_rw [hMb]
  have hsum1 : -(∑ j : Fin d, (Complex.I * (shiftedFreqND hd L n j : ℂ)) ^ 2) *
      Complex.exp (M x) =
      (∑ j : Fin d, ((shiftedFreqND hd L n j : ℝ) : ℂ) ^ 2) * Complex.exp (M x) := by
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Complex.I_sq]
    ring
  have hsum2 :
      -2 * Complex.I * ∑ j : Fin d,
          evalRND (cgoVec2ND hd ξ k s) (b j) *
            (Complex.exp (M x) * (Complex.I * (shiftedFreqND hd L n j : ℂ))) =
        (∑ j : Fin d, 2 * evalRND (cgoVec2ND hd ξ k s) (b j) * (shiftedFreqND hd L n j : ℂ)) *
          Complex.exp (M x) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring_nf
    simp only [Complex.I_sq]
    ring
  calc -((∑ j : Fin d, (Complex.I * (shiftedFreqND hd L n j : ℂ)) ^ 2) * Complex.exp (M x)) -
        2 * Complex.I *
          ∑ j : Fin d,
            evalRND (cgoVec2ND hd ξ k s) (b j) *
              (Complex.exp (M x) * (Complex.I * (shiftedFreqND hd L n j : ℂ)))
      = -(∑ j : Fin d, (Complex.I * (shiftedFreqND hd L n j : ℂ)) ^ 2) * Complex.exp (M x) +
        (-2 * Complex.I *
          ∑ j : Fin d,
            evalRND (cgoVec2ND hd ξ k s) (b j) *
              (Complex.exp (M x) * (Complex.I * (shiftedFreqND hd L n j : ℂ)))) := by ring
    _ = (∑ j : Fin d, ((shiftedFreqND hd L n j : ℝ) : ℂ) ^ 2) * Complex.exp (M x) +
        (∑ j : Fin d, 2 * evalRND (cgoVec2ND hd ξ k s) (b j) * (shiftedFreqND hd L n j : ℂ)) *
          Complex.exp (M x) := by rw [hsum1, hsum2]
    _ = (∑ j : Fin d,
          (((shiftedFreqND hd L n j : ℝ) : ℂ) ^ 2 +
            2 * evalRND (cgoVec2ND hd ξ k s) (b j) * (shiftedFreqND hd L n j : ℂ))) *
          Complex.exp (M x) := by rw [← add_mul, ← Finset.sum_add_distrib]

/-- **Literal Classical `d`-Dimensional Helmholtz Eigenfunction Identity for CGO-Modulated Modes:**
`(Δ + k²) (e^{i ζ₂ · x} φ_n(x)) = -λ_n (e^{i ζ₂ · x} φ_n(x))` everywhere on `ℝᵈ` (`d ≥ 3`). -/
theorem helmholtz_cgoPlaneWaveND_mul_shiftedModeND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s L : ℝ)
    (n : Fin d → ℤ) (x : Rd d) :
    Δ (fun y : Rd d => cgoPlaneWaveND (cgoVec2ND hd ξ k s) y *
          shiftedModeND hd (cgoFrameND hd ξ) L n y) x +
        (k : ℂ) ^ 2 * (cgoPlaneWaveND (cgoVec2ND hd ξ k s) x *
          shiftedModeND hd (cgoFrameND hd ξ) L n x) =
      -(faddeevEigND hd ξ k s L n) *
        (cgoPlaneWaveND (cgoVec2ND hd ξ k s) x * shiftedModeND hd (cgoFrameND hd ξ) L n x) := by
  let b := cgoFrameND hd ξ
  let Ltot : Rd d →L[ℝ] ℂ := Complex.I • evalRCLMND (cgoVec2ND hd ξ k s) + shiftedModeCLMND hd b L n
  have hfun : (fun y : Rd d =>
        cgoPlaneWaveND (cgoVec2ND hd ξ k s) y * shiftedModeND hd b L n y) =
      fun y : Rd d => Complex.exp (Ltot y) := by
    ext y
    simp only [cgoPlaneWaveND, shiftedModeND, ← Complex.exp_add, Ltot, add_apply, smul_apply,
      evalRCLMND_apply, smul_eq_mul, shiftedModeCLMND_apply]
  have hpt :
      cgoPlaneWaveND (cgoVec2ND hd ξ k s) x * shiftedModeND hd b L n x = Complex.exp (Ltot x) :=
    congrFun hfun x
  rw [hfun, hpt, laplacian_cexp_clmND Ltot b x]
  have hsum : ∑ j : Fin d, (Ltot (b j)) ^ 2 + (k : ℂ) ^ 2 = -(faddeevEigND hd ξ k s L n) := by
    have hsq : ∀ j : Fin d, (Ltot (b j)) ^ 2 =
        -(evalRND (cgoVec2ND hd ξ k s) (b j)) ^ 2 -
          (((shiftedFreqND hd L n j : ℝ) : ℂ) ^ 2 +
            2 * evalRND (cgoVec2ND hd ξ k s) (b j) * (shiftedFreqND hd L n j : ℂ)) := by
      intro j
      simp only [Ltot, add_apply, smul_apply, evalRCLMND_apply, smul_eq_mul,
        shiftedModeCLMND_basis]
      ring_nf
      simp only [Complex.I_sq]
      ring
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      sum_sq_evalRND_orthonormalBasis (cgoVec2ND hd ξ k s) b, cdotND_cgoVec2ND_self]
    unfold faddeevEigND
    ring
  calc (∑ j : Fin d, (Ltot (b j)) ^ 2) * Complex.exp (Ltot x) + (k : ℂ) ^ 2 * Complex.exp (Ltot x)
      = (∑ j : Fin d, (Ltot (b j)) ^ 2 + (k : ℂ) ^ 2) * Complex.exp (Ltot x) := by ring
    _ = -(faddeevEigND hd ξ k s L n) * Complex.exp (Ltot x) := by rw [hsum]

end DimensionNDFrameAndPDE

/-! ### Section 2: Dimension-independent Faddeev eigenvalue bound & Hähner periodic resolvent -/

section PeriodicFaddeevResolventND

/-- Exact imaginary part of the `d`-dimensional Hähner–Faddeev eigenvalue for ALL `d ≥ 3`:
`Im(λ_n) = (4 π √(s² + ‖ξ‖²/4) / L) (n₂ + 1/2)`.
All transverse coordinates `j ≥ 3` contribute purely real terms! -/
theorem faddeevEigND_im {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s L : ℝ) (n : Fin d → ℤ) :
    (faddeevEigND hd ξ k s L n).im =
      (4 * Real.pi * cgoBetaND ξ s / L) * ((n (idx2 hd) : ℝ) + 1 / 2) := by
  unfold faddeevEigND
  rw [Complex.im_sum]
  have hterm : ∀ j : Fin d,
      ((((shiftedFreqND hd L n j : ℝ) : ℂ) ^ 2 +
          2 * evalRND (cgoVec2ND hd ξ k s) (cgoFrameND hd ξ j) *
            ((shiftedFreqND hd L n j : ℝ) : ℂ))).im =
        if j = idx2 hd then 2 * cgoBetaND ξ s * shiftedFreqND hd L n (idx2 hd) else 0 := by
    intro j
    have heval_im : (evalRND (cgoVec2ND hd ξ k s) (cgoFrameND hd ξ j)).im =
        if j = idx2 hd then cgoBetaND ξ s else 0 := by
      unfold evalRND cgoVec2ND
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, Complex.ofReal_re]
      rw [real_inner_smul_left, (orthonormal_iff_ite.mp (cgoFrameND hd ξ).orthonormal) (idx2 hd) j]
      by_cases hj : j = idx2 hd
      · subst hj; simp
      · have hj' : idx2 hd ≠ j := Ne.symm hj
        simp [hj, hj']
    have hsq_im : (((shiftedFreqND hd L n j : ℝ) : ℂ) ^ 2).im = 0 := by
      norm_cast
    rw [Complex.add_im, hsq_im, zero_add]
    have hmul_im :
        (2 * evalRND (cgoVec2ND hd ξ k s) (cgoFrameND hd ξ j) *
            ((shiftedFreqND hd L n j : ℝ) : ℂ)).im =
          2 * (evalRND (cgoVec2ND hd ξ k s) (cgoFrameND hd ξ j)).im *
            shiftedFreqND hd L n j := by
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, mul_comm ((2 : ℝ) : ℂ), mul_assoc, ← Complex.ofReal_mul, Complex.mul_im,
        Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re]
      ring
    rw [hmul_im, heval_im]
    by_cases hj : j = idx2 hd
    · subst hj; simp
    · simp [hj]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  unfold shiftedFreqND
  simp only [↓reduceIte]
  ring

/-- **Sharp Uniform `d`-Dimensional Hähner–Faddeev Eigenvalue Lower Bound:**
`‖λ_n‖ ≥ 2 π √(s² + ‖ξ‖² / 4) / L` for EVERY `d ≥ 3`, `n ∈ ℤᵈ`, `s > 0`, `L > 0`. -/
theorem norm_faddeevEigND_ge_beta {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k : ℝ) {s L : ℝ}
    (hs : 0 < s) (hL : 0 < L) (n : Fin d → ℤ) :
    2 * Real.pi * cgoBetaND ξ s / L ≤ ‖faddeevEigND hd ξ k s L n‖ := by
  have hβ : 0 < cgoBetaND ξ s := cgoBetaND_pos ξ hs
  have hcoeff : 0 < 4 * Real.pi * cgoBetaND ξ s / L := by positivity
  calc 2 * Real.pi * cgoBetaND ξ s / L
      = (4 * Real.pi * cgoBetaND ξ s / L) * (1 / 2) := by ring
    _ ≤ (4 * Real.pi * cgoBetaND ξ s / L) * |(n (idx2 hd) : ℝ) + 1 / 2| :=
        mul_le_mul_of_nonneg_left (half_le_abs_int_add_half (n (idx2 hd))) hcoeff.le
    _ = |(4 * Real.pi * cgoBetaND ξ s / L) * ((n (idx2 hd) : ℝ) + 1 / 2)| := by
        rw [abs_mul, abs_of_pos hcoeff]
    _ = |(faddeevEigND hd ξ k s L n).im| := by rw [faddeevEigND_im]
    _ ≤ ‖faddeevEigND hd ξ k s L n‖ := Complex.abs_im_le_norm _

/-- **Dimension-Independent `s`-Linear Hähner–Faddeev Eigenvalue Lower Bound (`d ≥ 3`):**
`‖λ_n‖ ≥ 2 π s / L > 0` for EVERY `n ∈ ℤᵈ` and `s, L > 0`. -/
theorem norm_faddeevEigND_ge {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k : ℝ) {s L : ℝ}
    (hs : 0 < s) (hL : 0 < L) (n : Fin d → ℤ) :
    2 * Real.pi * s / L ≤ ‖faddeevEigND hd ξ k s L n‖ := by
  calc 2 * Real.pi * s / L
      ≤ 2 * Real.pi * cgoBetaND ξ s / L := by gcongr; exact cgoBetaND_ge_self ξ hs.le
    _ ≤ ‖faddeevEigND hd ξ k s L n‖ := norm_faddeevEigND_ge_beta hd ξ k hs hL n

theorem norm_inv_faddeevEigND_le {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k : ℝ) {s L : ℝ}
    (hs : 0 < s) (hL : 0 < L) (n : Fin d → ℤ) :
    ‖(faddeevEigND hd ξ k s L n)⁻¹‖ ≤ L / (2 * Real.pi * s) := by
  rw [norm_inv]
  have hpos : 0 < 2 * Real.pi * s / L := by positivity
  calc ‖faddeevEigND hd ξ k s L n‖⁻¹
      ≤ (2 * Real.pi * s / L)⁻¹ := inv_anti₀ hpos (norm_faddeevEigND_ge hd ξ k hs hL n)
    _ = L / (2 * Real.pi * s) := by field_simp [hL.ne', hs.ne', Real.pi_pos.ne']

/-- Square-summable lattice sequence space `ℓ²(ℤᵈ, ℂ)`. -/
abbrev l2Zd (d : ℕ) := lp (fun _ : Fin d → ℤ => ℂ) 2

/-- Bounded diagonal multiplier operator on `ℓ²(ℤᵈ, ℂ)`. -/
def l2ZdDiagCLM {d : ℕ} (m : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ n, ‖m n‖ ≤ C) :
    l2Zd d →L[ℂ] l2Zd d :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        ⟨fun n => m n * v n, by
          have hg : Memℓp (fun n : Fin d → ℤ => C * ‖v n‖) 2 :=
            ((lp.memℓp v).norm).const_mul C
          exact hg.mono fun n => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hm n) (norm_nonneg _)⟩
      map_add' := fun u v => by ext n; change m n * (u n + v n) = m n * u n + m n * v n; ring
      map_smul' := fun c v => by ext n; change m n * (c * v n) = c * (m n * v n); ring }
    C
    fun v => by
      have hC_eq : ‖(C : ℂ) • v‖ = C * ‖v‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
      rw [← hC_eq]
      refine lp.norm_mono (OfNat.ofNat_ne_zero 2) fun n => ?_
      change ‖m n * v n‖ ≤ ‖((C : ℂ) • v) n‖
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hm n) (norm_nonneg _)

@[simp]
theorem l2ZdDiagCLM_apply {d : ℕ} (m : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ n, ‖m n‖ ≤ C) (v : l2Zd d) (n : Fin d → ℤ) :
    l2ZdDiagCLM m hC hm v n = m n * v n := rfl

theorem norm_l2ZdDiagCLM_le {d : ℕ} (m : (Fin d → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ n, ‖m n‖ ≤ C) :
    ‖l2ZdDiagCLM m hC hm‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Normalized product Haar probability measure on the `d`-torus `UnitAddTorus (Fin d)`. -/
abbrev torusMeasureND (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)

/-- Complex Hilbert space `L²(UnitAddTorus (Fin d))` with normalized Haar probability measure. -/
abbrev L2TorusND (d : ℕ) := Lp ℂ 2 (torusMeasureND d)

/-- **Hähner's Periodic `d`-Dimensional Faddeev Green's Operator** on `L²(UnitAddTorus (Fin d))`
(`d ≥ 3`). -/
def faddeevTorusOpND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k : ℝ) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    L2TorusND d →L[ℂ] L2TorusND d :=
  ((UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
    ).comp
    ((l2ZdDiagCLM (fun n => (faddeevEigND hd ξ k s L n)⁻¹) (by positivity)
        (norm_inv_faddeevEigND_le hd ξ k hs hL)).comp
      (UnitAddTorus.mFourierBasis (d := Fin d)).repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- **Dimension-Independent Sharp Operator-Norm Decay of Hähner's Periodic `d`-Dim Faddeev
Resolvent:** `‖faddeevTorusOpND hd ξ k hs hL‖ ≤ L / (2 π s)` for ALL `d ≥ 3`! -/
theorem norm_faddeevTorusOpND_le {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k : ℝ) {s L : ℝ}
    (hs : 0 < s) (hL : 0 < L) :
    ‖faddeevTorusOpND hd ξ k hs hL‖ ≤ L / (2 * Real.pi * s) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  unfold faddeevTorusOpND
  change ‖(UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm
      (l2ZdDiagCLM (fun n => (faddeevEigND hd ξ k s L n)⁻¹) (by positivity)
        (norm_inv_faddeevEigND_le hd ξ k hs hL)
        ((UnitAddTorus.mFourierBasis (d := Fin d)).repr f))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  calc ‖l2ZdDiagCLM (fun n => (faddeevEigND hd ξ k s L n)⁻¹) (by positivity)
          (norm_inv_faddeevEigND_le hd ξ k hs hL)
          ((UnitAddTorus.mFourierBasis (d := Fin d)).repr f)‖
      ≤ L / (2 * Real.pi * s) * ‖(UnitAddTorus.mFourierBasis (d := Fin d)).repr f‖ :=
        ((l2ZdDiagCLM _ _ _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_l2ZdDiagCLM_le _ _ _) (norm_nonneg _))
    _ = L / (2 * Real.pi * s) * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]

theorem faddeevTorusOpND_repr {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k : ℝ) {s L : ℝ}
    (hs : 0 < s) (hL : 0 < L) (f : L2TorusND d) (n : Fin d → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin d)).repr (faddeevTorusOpND hd ξ k hs hL f) n =
      (faddeevEigND hd ξ k s L n)⁻¹ * (UnitAddTorus.mFourierBasis (d := Fin d)).repr f n := by
  unfold faddeevTorusOpND
  change (UnitAddTorus.mFourierBasis (d := Fin d)).repr
      ((UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm
        (l2ZdDiagCLM (fun n => (faddeevEigND hd ξ k s L n)⁻¹) (by positivity)
          (norm_inv_faddeevEigND_le hd ξ k hs hL)
          ((UnitAddTorus.mFourierBasis (d := Fin d)).repr f))) n = _
  rw [LinearIsometryEquiv.apply_symm_apply, l2ZdDiagCLM_apply]

theorem faddeevTorusOpND_mFourierLp {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k : ℝ) {s L : ℝ}
    (hs : 0 < s) (hL : 0 < L) (n : Fin d → ℤ) :
    faddeevTorusOpND hd ξ k hs hL (UnitAddTorus.mFourierLp (d := Fin d) 2 n) =
      (faddeevEigND hd ξ k s L n)⁻¹ • UnitAddTorus.mFourierLp (d := Fin d) 2 n := by
  apply (UnitAddTorus.mFourierBasis (d := Fin d)).repr.injective
  ext m
  rw [faddeevTorusOpND_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ← UnitAddTorus.coe_mFourierBasis (d := Fin d), HilbertBasis.repr_self]
  by_cases hmn : m = n
  · subst hmn; rfl
  · simp [lp.single_apply, hmn]

end PeriodicFaddeevResolventND

/-! ### Section 3: `d`-dim box-to-torus pushforward, arbitrary-contrast CGO & Sylvester–Uhlmann -/

section BoxEmbeddingAndGlobalCGOND

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Centered `d`-dimensional coordinate box `Q_L(b) = {x ∈ ℝᵈ | ∀ j, ⟨b j, x⟩ ∈ (-L/2, L/2]}`. -/
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}

theorem measurableSet_boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) :
    MeasurableSet (boxSetND b L) := by
  have heq : boxSetND b L =
      ⋂ j : Fin d, (fun x : Rd d => ⟪b j, x⟫) ⁻¹' Set.Ioc (-L / 2) (L / 2) := by
    ext x; simp [boxSetND]
  rw [heq]
  exact MeasurableSet.iInter fun j =>
    measurableSet_Ioc.preimage (continuous_const.inner continuous_id).measurable

theorem closedBall_subset_boxSetND {d : ℕ} {R L : ℝ} (hRL : 2 * R < L)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) :
    Metric.closedBall (0 : Rd d) R ⊆ boxSetND b L := by
  intro x hx j
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have habs : |⟪b j, x⟫| ≤ R := by
    calc |⟪b j, x⟫| ≤ ‖b j‖ * ‖x‖ := abs_real_inner_le_norm (b j) x
      _ = 1 * ‖x‖ := by rw [b.orthonormal.1 j]
      _ = ‖x‖ := one_mul _
      _ ≤ R := hx
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

/-- Centered unit `d`-cube `(-1/2, 1/2]ᵈ ⊆ (Fin d → ℝ)`. -/
def unitCubeND (d : ℕ) : Set (Fin d → ℝ) :=
  {t : Fin d → ℝ | ∀ j : Fin d, t j ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1)}

/-- Measurable chart `UnitAddTorus (Fin d) → Rd d` onto `boxSetND b L`. -/
def torusToBoxND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ)
    (τ : UnitAddTorus (Fin d)) : Rd d :=
  b.repr.symm (WithLp.toLp 2 (fun j =>
    L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (-1 / 2 : ℝ)) τ).1 j))

theorem measurable_torusToBoxND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) :
    Measurable (torusToBoxND b L) := by
  unfold torusToBoxND
  have h1 : Measurable (fun τ : UnitAddTorus (Fin d) =>
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (-1 / 2 : ℝ)) τ).1) :=
    measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc _).measurable
  have h2 : Measurable (fun t : Fin d → ℝ => L • t) := measurable_const_smul L
  have h3 : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → Rd d) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  exact b.repr.symm.continuous.measurable.comp (h3.comp (h2.comp h1))

/-- **Exact `d`-Dimensional Box-to-Torus Pushforward Measure Identity:**
`Measure.map (torusToBoxND b L) (torusMeasureND d) = L⁻ᵈ • volume.restrict (boxSetND b L)`. -/
theorem map_torusToBoxND_eq {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {L : ℝ} (hL : 0 < L) :
    Measure.map (torusToBoxND b L) (torusMeasureND d) =
      ENNReal.ofReal ((L ^ d)⁻¹) • ((volume : Measure (Rd d)).restrict (boxSetND b L)) := by
  let e1 := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (-1 / 2 : ℝ))
  let f2 : {t : Fin d → ℝ // ∀ j, t j ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1)} → (Fin d → ℝ) :=
    Subtype.val
  let f3 : (Fin d → ℝ) → (Fin d → ℝ) := fun t => L • t
  let f4 : (Fin d → ℝ) → Rd d := WithLp.toLp 2
  let f5 : Rd d → Rd d := b.repr.symm
  have hcomp : torusToBoxND b L = (f5 ∘ f4) ∘ f3 ∘ f2 ∘ e1 := rfl
  have hvol_torus : (volume : Measure (UnitAddTorus (Fin d))) = torusMeasureND d := rfl
  have hm1 : Measure.map e1 (torusMeasureND d) = (volume : Measure (Fin d → ℝ)).comap f2 := by
    rw [← hvol_torus]
    exact (UnitAddTorus.measurePreserving_equivPiIoc (fun _ : Fin d => (-1 / 2 : ℝ))).map_eq
  have huc : MeasurableSet (unitCubeND d) :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hm2 : Measure.map f2 ((volume : Measure (Fin d → ℝ)).comap f2) =
      (volume : Measure (Fin d → ℝ)).restrict (unitCubeND d) := map_comap_subtype_coe huc volume
  let boxPi : Set (Fin d → ℝ) := {t : Fin d → ℝ | ∀ j : Fin d, t j ∈ Set.Ioc (-L / 2) (L / 2)}
  have hm3 : Measure.map f3 ((volume : Measure (Fin d → ℝ)).restrict (unitCubeND d)) =
      ENNReal.ofReal ((L ^ d)⁻¹) • ((volume : Measure (Fin d → ℝ)).restrict boxPi) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_smul L) hs, Measure.restrict_apply
      (hs.preimage (measurable_const_smul L)), smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    have hpre : f3 ⁻¹' s ∩ unitCubeND d = f3 ⁻¹' (s ∩ boxPi) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, unitCubeND, boxPi,
        Set.mem_Ioc, f3, Pi.smul_apply, smul_eq_mul]
      refine and_congr_right fun _ => forall_congr' fun j => ⟨fun h => ?_, fun h => ?_⟩
      · exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
      · exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
    rw [hpre]
    have hsmul := Measure.addHaar_preimage_smul (volume : Measure (Fin d → ℝ)) hL.ne' (s ∩ boxPi)
    have hfin : Module.finrank ℝ (Fin d → ℝ) = d := by simp
    rw [hfin, abs_of_pos (inv_pos.mpr (pow_pos hL d))] at hsmul
    exact hsmul
  have h45 : MeasurePreserving (f5 ∘ f4) (volume : Measure (Fin d → ℝ)) (volume : Measure (Rd d)) :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin d))
  have hm45 : Measure.map (f5 ∘ f4) ((volume : Measure (Fin d → ℝ)).restrict boxPi) =
      (volume : Measure (Rd d)).restrict (boxSetND b L) := by
    let e45 : (Fin d → ℝ) ≃ᵐ Rd d :=
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toMeasurableEquiv
    have he45_coe : (e45 : (Fin d → ℝ) → Rd d) = f5 ∘ f4 := rfl
    ext s hs
    rw [← he45_coe, Measure.map_apply e45.measurable hs,
      Measure.restrict_apply (hs.preimage e45.measurable), Measure.restrict_apply hs]
    have hpre_eq : e45 ⁻¹' s ∩ boxPi = e45 ⁻¹' (s ∩ boxSetND b L) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, boxPi, boxSetND, e45,
        MeasurableEquiv.trans_apply, LinearIsometryEquiv.coe_toMeasurableEquiv]
      refine and_congr_right fun _ => forall_congr' fun j => ?_
      have hcoord : ⟪b j, b.repr.symm (WithLp.toLp 2 t)⟫ = t j := by
        rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      change t j ∈ Set.Ioc (-L / 2) (L / 2) ↔
        ⟪b j, b.repr.symm (WithLp.toLp 2 t)⟫ ∈ Set.Ioc (-L / 2) (L / 2)
      rw [hcoord]
    rw [hpre_eq]
    have hmap := h45.measure_preimage (hs.inter (measurableSet_boxSetND b L)).nullMeasurableSet
    simpa only [he45_coe] using hmap
  have hmeas_45 : Measurable (f5 ∘ f4) :=
    b.repr.symm.continuous.measurable.comp (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  have hmeas_3 : Measurable f3 := measurable_const_smul L
  have hmeas_2 : Measurable f2 := measurable_subtype_coe
  have hmeas_1 : Measurable e1 := e1.measurable
  rw [hcomp, ← Measure.map_map hmeas_45 (hmeas_3.comp (hmeas_2.comp hmeas_1)),
    ← Measure.map_map hmeas_3 (hmeas_2.comp hmeas_1),
    ← Measure.map_map hmeas_2 hmeas_1, hm1, hm2, hm3, Measure.map_smul, hm45]
  exact hmeas_45.aemeasurable

theorem integral_torusToBoxND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {L : ℝ}
    (hL : 0 < L) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Rd d → E}
    (hf : AEStronglyMeasurable f ((volume : Measure (Rd d)).restrict (boxSetND b L))) :
    ∫ τ, f (torusToBoxND b L τ) ∂(torusMeasureND d) = (L ^ d)⁻¹ • ∫ x in boxSetND b L, f x := by
  have hf_map : AEStronglyMeasurable f (Measure.map (torusToBoxND b L) (torusMeasureND d)) := by
    rw [map_torusToBoxND_eq b hL]
    exact hf.smul_measure _
  rw [← integral_map (measurable_torusToBoxND b L).aemeasurable hf_map,
    map_torusToBoxND_eq b hL, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

/-- Pullback of `q(x) = 1_X(x) k² η(x)` to `UnitAddTorus (Fin d)`. -/
def torusContrastFunND {d : ℕ} (k : ℝ) {X : Set (Rd d)} (η : LInfRd d X)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) (τ : UnitAddTorus (Fin d)) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) * X.indicator (η : Rd d → ℂ) (torusToBoxND b L τ)

theorem aestronglyMeasurable_torusContrastFunND {d : ℕ} (k : ℝ) {X : Set (Rd d)}
    (hX : MeasurableSet X) (η : LInfRd d X) (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {L : ℝ} (hL : 0 < L) :
    AEStronglyMeasurable (torusContrastFunND k η b L) (torusMeasureND d) := by
  have h1 : AEStronglyMeasurable (η : Rd d → ℂ) ((volume : Measure (Rd d)).restrict X) :=
    Lp.aestronglyMeasurable η
  have h2 : AEStronglyMeasurable (X.indicator (η : Rd d → ℂ)) (volume : Measure (Rd d)) :=
    (aestronglyMeasurable_indicator_iff hX).mpr h1
  have hq_m : AEStronglyMeasurable
      (fun x : Rd d => ((k ^ 2 : ℝ) : ℂ) * X.indicator (η : Rd d → ℂ) x)
      (Measure.map (torusToBoxND b L) (torusMeasureND d)) := by
    rw [map_torusToBoxND_eq b hL]
    exact (aestronglyMeasurable_const.mul h2.restrict).smul_measure _
  exact hq_m.comp_measurable (measurable_torusToBoxND b L)

theorem ae_norm_torusContrastFunND_le {d : ℕ} (k : ℝ) {X : Set (Rd d)} (hX : MeasurableSet X)
    (η : LInfRd d X) (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {L : ℝ} (hL : 0 < L) :
    ∀ᵐ τ ∂(torusMeasureND d), ‖torusContrastFunND k η b L τ‖ ≤ k ^ 2 * ‖η‖ := by
  have hη_ae : ∀ᵐ x ∂((volume : Measure (Rd d)).restrict X), ‖(η : Rd d → ℂ) x‖ ≤ ‖η‖ := by
    have hess : eLpNormEssSup (η : Rd d → ℂ) ((volume : Measure (Rd d)).restrict X) =
        ENNReal.ofReal ‖η‖ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable η), Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.memLp η).eLpNorm_ne_top]
    filter_upwards [ae_le_eLpNormEssSup (f := (η : Rd d → ℂ))
      (μ := (volume : Measure (Rd d)).restrict X)] with x hx
    rw [hess, ← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg η)).mp hx
  let N : Set (Rd d) := {x : Rd d | x ∈ X ∧ ¬‖(η : Rd d → ℂ) x‖ ≤ ‖η‖}
  have hN_zero : volume N = 0 := by
    have hsub : N ⊆ {x : Rd d | x ∈ X → ‖(η : Rd d → ℂ) x‖ ≤ ‖η‖}ᶜ := by
      intro x hx h; exact hx.2 (h hx.1)
    have hcompl : volume {x : Rd d | x ∈ X → ‖(η : Rd d → ℂ) x‖ ≤ ‖η‖}ᶜ = 0 := by
      rw [ae_restrict_iff' hX] at hη_ae
      exact hη_ae
    exact measure_mono_null hsub hcompl
  let N' : Set (Rd d) := toMeasurable volume N
  have hN'_meas : MeasurableSet N' := measurableSet_toMeasurable volume N
  have hN'_zero : volume N' = 0 := by rw [measure_toMeasurable]; exact hN_zero
  have hpre_zero : (torusMeasureND d) ((torusToBoxND b L) ⁻¹' N') = 0 := by
    have hmap : Measure.map (torusToBoxND b L) (torusMeasureND d) N' =
        (torusMeasureND d) ((torusToBoxND b L) ⁻¹' N') :=
      Measure.map_apply (measurable_torusToBoxND b L) hN'_meas
    rw [← hmap, map_torusToBoxND_eq b hL, smul_apply, smul_eq_mul,
      Measure.restrict_apply hN'_meas]
    have h0 : volume (N' ∩ boxSetND b L) = 0 := measure_mono_null Set.inter_subset_left hN'_zero
    rw [h0, mul_zero]
  have hae_notN : ∀ᵐ τ ∂(torusMeasureND d), torusToBoxND b L τ ∉ N' := by
    rw [ae_iff]; simpa [Set.preimage] using hpre_zero
  filter_upwards [hae_notN] with τ hτ
  unfold torusContrastFunND
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  by_cases hx : torusToBoxND b L τ ∈ X
  · rw [Set.indicator_of_mem hx]
    have hle : ‖(η : Rd d → ℂ) (torusToBoxND b L τ)‖ ≤ ‖η‖ := by
      by_contra hgt; exact hτ (subset_toMeasurable volume N ⟨hx, hgt⟩)
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg k)
  · rw [Set.indicator_of_notMem hx, norm_zero, mul_zero]
    positivity

theorem memLp_torusContrastFunND_mul {d : ℕ} (k : ℝ) {X : Set (Rd d)} (hX : MeasurableSet X)
    (η : LInfRd d X) (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {L : ℝ} (hL : 0 < L)
    (f : L2TorusND d) :
    MemLp (fun τ => torusContrastFunND k η b L τ * f τ) 2 (torusMeasureND d) := by
  have hmeas : AEStronglyMeasurable (fun τ => torusContrastFunND k η b L τ * f τ)
      (torusMeasureND d) :=
    (aestronglyMeasurable_torusContrastFunND k hX η b hL).mul (Lp.aestronglyMeasurable f)
  have hdom : MemLp (fun τ => (k ^ 2 * ‖η‖) * ‖f τ‖) 2 (torusMeasureND d) :=
    (Lp.memLp f).norm.const_mul (k ^ 2 * ‖η‖)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_norm_torusContrastFunND_le k hX η b hL] with τ hτ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)

/-- Bounded multiplication operator `M_{k²η} : L²(𝕋ᵈ) →L[ℂ] L²(𝕋ᵈ)`. -/
def torusContrastMulCLMND {d : ℕ} (k : ℝ) {X : Set (Rd d)} (hX : MeasurableSet X)
    (η : LInfRd d X) (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {L : ℝ} (hL : 0 < L) :
    L2TorusND d →L[ℂ] L2TorusND d :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        (memLp_torusContrastFunND_mul k hX η b hL f).toLp
          (fun τ => torusContrastFunND k η b L τ * f τ)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_torusContrastFunND_mul k hX η b hL (f + g)).coeFn_toLp,
          (memLp_torusContrastFunND_mul k hX η b hL f).coeFn_toLp,
          (memLp_torusContrastFunND_mul k hX η b hL g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add
            ((memLp_torusContrastFunND_mul k hX η b hL f).toLp
              (fun τ => torusContrastFunND k η b L τ * f τ))
            ((memLp_torusContrastFunND_mul k hX η b hL g).toLp
              (fun τ => torusContrastFunND k η b L τ * g τ))] with τ h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, mul_add, h5, Pi.add_apply, h2, h3]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_torusContrastFunND_mul k hX η b hL (c • f)).coeFn_toLp,
          (memLp_torusContrastFunND_mul k hX η b hL f).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c
            ((memLp_torusContrastFunND_mul k hX η b hL f).toLp
              (fun τ => torusContrastFunND k η b L τ * f τ))] with τ h1 h2 h3 h4
        simp only [RingHom.id_apply] at h4 ⊢
        rw [h1, h3, Pi.smul_apply, smul_eq_mul, h4, Pi.smul_apply, smul_eq_mul, h2]
        ring }
    (k ^ 2 * ‖η‖)
    fun f => by
      change ‖(memLp_torusContrastFunND_mul k hX η b hL f).toLp _‖ ≤ (k ^ 2 * ‖η‖) * ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hmeas_mul : AEStronglyMeasurable (fun τ => torusContrastFunND k η b L τ * f τ)
          (torusMeasureND d) :=
        (aestronglyMeasurable_torusContrastFunND k hX η b hL).mul (Lp.aestronglyMeasurable f)
      have hpt : ∀ᵐ τ ∂(torusMeasureND d),
          ‖torusContrastFunND k η b L τ * f τ‖ ≤
            ‖(((k ^ 2 * ‖η‖ : ℝ) : ℂ) • (f : UnitAddTorus (Fin d) → ℂ)) τ‖ := by
        filter_upwards [ae_norm_torusContrastFunND_le k hX η b hL] with τ hτ
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)
      have hmul : eLpNorm (fun τ => torusContrastFunND k η b L τ * f τ) 2 (torusMeasureND d) ≤
          ENNReal.ofReal (k ^ 2 * ‖η‖) * eLpNorm f 2 (torusMeasureND d) := by
        calc eLpNorm (fun τ => torusContrastFunND k η b L τ * f τ) 2 (torusMeasureND d)
            ≤ eLpNorm (((k ^ 2 * ‖η‖ : ℝ) : ℂ) • (f : UnitAddTorus (Fin d) → ℂ)) 2
                (torusMeasureND d) :=
              eLpNorm_mono_ae hmeas_mul hpt
          _ = ‖((k ^ 2 * ‖η‖ : ℝ) : ℂ)‖ₑ * eLpNorm f 2 (torusMeasureND d) :=
              eLpNorm_const_smul ((k ^ 2 * ‖η‖ : ℝ) : ℂ) (f : UnitAddTorus (Fin d) → ℂ)
                2 (torusMeasureND d)
          _ = ENNReal.ofReal (k ^ 2 * ‖η‖) * eLpNorm f 2 (torusMeasureND d) := by
              rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (by positivity)]
      calc (eLpNorm (fun τ => torusContrastFunND k η b L τ * f τ) 2 (torusMeasureND d)).toReal
          ≤ (ENNReal.ofReal (k ^ 2 * ‖η‖) * eLpNorm f 2 (torusMeasureND d)).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hmul
        _ = (k ^ 2 * ‖η‖) * (eLpNorm f 2 (torusMeasureND d)).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

theorem norm_torusContrastMulCLMND_le {d : ℕ} (k : ℝ) {X : Set (Rd d)} (hX : MeasurableSet X)
    (η : LInfRd d X) (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {L : ℝ} (hL : 0 < L) :
    ‖torusContrastMulCLMND k hX η b hL‖ ≤ k ^ 2 * ‖η‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Half-integer phase `e^{i (π/L) ⟨b (idx2 hd), x⟩}` on `ℝᵈ` (`d ≥ 3`). -/
def halfPhaseND {d : ℕ} (hd : 3 ≤ d) (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ)
    (x : Rd d) : ℂ :=
  Complex.exp (Complex.I * (((Real.pi / L) * ⟪b (idx2 hd), x⟫ : ℝ) : ℂ))

theorem norm_halfPhaseND {d : ℕ} (hd : 3 ≤ d) (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (L : ℝ) (x : Rd d) :
    ‖halfPhaseND hd b L x‖ = 1 := by
  unfold halfPhaseND
  have harg : Complex.I * (((Real.pi / L) * ⟪b (idx2 hd), x⟫ : ℝ) : ℂ) =
      (((Real.pi / L) * ⟪b (idx2 hd), x⟫ : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem measurable_halfPhaseND {d : ℕ} (hd : 3 ≤ d) (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (L : ℝ) :
    Measurable (halfPhaseND hd b L) := by
  unfold halfPhaseND
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (continuous_const.inner continuous_id).measurable)))

/-- Shifted periodic source term driving Hähner's `d`-dim Faddeev CGO equation on `L²(𝕋ᵈ)`. -/
def torusSourceND {d : ℕ} (hd : 3 ≤ d) (k : ℝ) {X : Set (Rd d)} (hX : MeasurableSet X)
    (η : LInfRd d X) (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {L : ℝ} (hL : 0 < L) :
    L2TorusND d :=
  have hmeas : AEStronglyMeasurable
      (fun τ => conj (halfPhaseND hd b L (torusToBoxND b L τ)) * torusContrastFunND k η b L τ)
      (torusMeasureND d) :=
    (Complex.continuous_conj.measurable.comp
      ((measurable_halfPhaseND hd b L).comp (measurable_torusToBoxND b L))).aestronglyMeasurable.mul
      (aestronglyMeasurable_torusContrastFunND k hX η b hL)
  have hmem : MemLp
      (fun τ => conj (halfPhaseND hd b L (torusToBoxND b L τ)) * torusContrastFunND k η b L τ)
      2 (torusMeasureND d) := by
    refine MemLp.of_bound hmeas (k ^ 2 * ‖η‖) ?_
    filter_upwards [ae_norm_torusContrastFunND_le k hX η b hL] with τ hτ
    rw [norm_mul, RCLike.norm_conj, norm_halfPhaseND, one_mul]
    exact hτ
  hmem.toLp _

theorem norm_torusSourceND_le {d : ℕ} (hd : 3 ≤ d) (k : ℝ) {X : Set (Rd d)} (hX : MeasurableSet X)
    (η : LInfRd d X) (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {L : ℝ} (hL : 0 < L) :
    ‖torusSourceND hd k hX η b hL‖ ≤ k ^ 2 * ‖η‖ := by
  unfold torusSourceND
  rw [Lp.norm_toLp]
  have hmeas : AEStronglyMeasurable
      (fun τ => conj (halfPhaseND hd b L (torusToBoxND b L τ)) * torusContrastFunND k η b L τ)
      (torusMeasureND d) :=
    (Complex.continuous_conj.measurable.comp
      ((measurable_halfPhaseND hd b L).comp (measurable_torusToBoxND b L))).aestronglyMeasurable.mul
      (aestronglyMeasurable_torusContrastFunND k hX η b hL)
  have hbound : ∀ᵐ τ ∂(torusMeasureND d),
      ‖conj (halfPhaseND hd b L (torusToBoxND b L τ)) * torusContrastFunND k η b L τ‖ ≤
        k ^ 2 * ‖η‖ := by
    filter_upwards [ae_norm_torusContrastFunND_le k hX η b hL] with τ hτ
    rw [norm_mul, RCLike.norm_conj, norm_halfPhaseND, one_mul]
    exact hτ
  have hle := eLpNorm_le_of_ae_bound (p := 2) hmeas hbound
  have huniv : torusMeasureND d Set.univ = 1 := measure_univ
  simp only [huniv, ENNReal.one_rpow, one_mul] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
    (le_of_eq (ENNReal.toReal_ofReal (by positivity)))

/-- `d`-dimensional Faddeev CGO iteration operator `T = G_{ζ₂} ∘ M_{k²η} : L²(𝕋ᵈ) →L[ℂ] L²(𝕋ᵈ)`. -/
def cgoIterOpND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k : ℝ) {X : Set (Rd d)} (hX : MeasurableSet X)
    (η : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    L2TorusND d →L[ℂ] L2TorusND d :=
  faddeevTorusOpND hd ξ k hs hL * torusContrastMulCLMND k hX η (cgoFrameND hd ξ) hL

theorem norm_cgoIterOpND_le {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k : ℝ) {X : Set (Rd d)}
    (hX : MeasurableSet X) (η : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    ‖cgoIterOpND hd ξ k hX η hs hL‖ ≤ L * k ^ 2 * ‖η‖ / (2 * Real.pi * s) := by
  unfold cgoIterOpND
  calc ‖faddeevTorusOpND hd ξ k hs hL * torusContrastMulCLMND k hX η (cgoFrameND hd ξ) hL‖
      ≤ ‖faddeevTorusOpND hd ξ k hs hL‖ * ‖torusContrastMulCLMND k hX η (cgoFrameND hd ξ) hL‖ :=
        norm_mul_le _ _
    _ ≤ (L / (2 * Real.pi * s)) * (k ^ 2 * ‖η‖) :=
        mul_le_mul (norm_faddeevTorusOpND_le hd ξ k hs hL)
          (norm_torusContrastMulCLMND_le k hX η (cgoFrameND hd ξ) hL) (norm_nonneg _)
          (by positivity)
    _ = L * k ^ 2 * ‖η‖ / (2 * Real.pi * s) := by ring

theorem norm_cgoIterOpND_lt_one {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k : ℝ) {X : Set (Rd d)}
    (hX : MeasurableSet X) (η : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖cgoIterOpND hd ξ k hX η hs hL‖ < 1 := by
  refine (norm_cgoIterOpND_le hd ξ k hX η hs hL).trans_lt ?_
  rw [div_lt_one (by positivity)]
  have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hs_big
  linarith

/-- Closed-form arbitrary-contrast `d`-dimensional Faddeev CGO remainder
`r_{ζ₂} = ∑' n, (G_{ζ₂} M_{k²η})^n (G_{ζ₂} source) ∈ L²(𝕋ᵈ)`. -/
def cgoRemainderND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k : ℝ) {X : Set (Rd d)} (hX : MeasurableSet X)
    (η : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) : L2TorusND d :=
  neumannInverse (cgoIterOpND hd ξ k hX η hs hL)
    (faddeevTorusOpND hd ξ k hs hL (torusSourceND hd k hX η (cgoFrameND hd ξ) hL))

/-- Finite-`N` truncated arbitrary-contrast `d`-dimensional Faddeev CGO remainder. -/
def cgoRemainderTruncND {d : ℕ} (hd : 3 ≤ d) (N : ℕ) (ξ : Rd d) (k : ℝ) {X : Set (Rd d)}
    (hX : MeasurableSet X) (η : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) : L2TorusND d :=
  (∑ n ∈ Finset.range N, cgoIterOpND hd ξ k hX η hs hL ^ n)
    (faddeevTorusOpND hd ξ k hs hL (torusSourceND hd k hX η (cgoFrameND hd ξ) hL))

theorem cgoRemainderND_solves {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k : ℝ) {X : Set (Rd d)}
    (hX : MeasurableSet X) (η : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    cgoRemainderND hd ξ k hX η hs hL -
        faddeevTorusOpND hd ξ k hs hL
          (torusContrastMulCLMND k hX η (cgoFrameND hd ξ) hL (cgoRemainderND hd ξ k hX η hs hL)) =
      faddeevTorusOpND hd ξ k hs hL (torusSourceND hd k hX η (cgoFrameND hd ξ) hL) :=
  neumannInverse_solves (norm_cgoIterOpND_lt_one hd ξ k hX η hs hL hs_big) _

private theorem norm_cgoSourceRHSND_le {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k : ℝ) {X : Set (Rd d)}
    (hX : MeasurableSet X) (η : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    ‖faddeevTorusOpND hd ξ k hs hL (torusSourceND hd k hX η (cgoFrameND hd ξ) hL)‖ ≤
      L * k ^ 2 * ‖η‖ / (2 * Real.pi * s) := by
  calc ‖faddeevTorusOpND hd ξ k hs hL (torusSourceND hd k hX η (cgoFrameND hd ξ) hL)‖
      ≤ ‖faddeevTorusOpND hd ξ k hs hL‖ * ‖torusSourceND hd k hX η (cgoFrameND hd ξ) hL‖ :=
        (faddeevTorusOpND hd ξ k hs hL).le_opNorm _
    _ ≤ (L / (2 * Real.pi * s)) * (k ^ 2 * ‖η‖) :=
        mul_le_mul (norm_faddeevTorusOpND_le hd ξ k hs hL)
          (norm_torusSourceND_le hd k hX η (cgoFrameND hd ξ) hL) (norm_nonneg _) (by positivity)
    _ = L * k ^ 2 * ‖η‖ / (2 * Real.pi * s) := by ring

theorem norm_cgoRemainderND_le {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k : ℝ) {X : Set (Rd d)}
    (hX : MeasurableSet X) (η : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖cgoRemainderND hd ξ k hX η hs hL‖ ≤
      L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
  set T := cgoIterOpND hd ξ k hX η hs hL
  set q := L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)
  have hT_le : ‖T‖ ≤ q := norm_cgoIterOpND_le hd ξ k hX η hs hL
  have hq_lt : q < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hs_big
    linarith
  have hT_lt : ‖T‖ < 1 := hT_le.trans_lt hq_lt
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hinv_le : (1 - ‖T‖)⁻¹ ≤ (1 - q)⁻¹ := inv_anti₀ h1q (by linarith)
  have hden_pos : 0 < 2 * Real.pi * s - L * k ^ 2 * ‖η‖ := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hs_big; linarith
  calc ‖cgoRemainderND hd ξ k hX η hs hL‖
      ≤ ‖neumannInverse T‖ *
          ‖faddeevTorusOpND hd ξ k hs hL (torusSourceND hd k hX η (cgoFrameND hd ξ) hL)‖ :=
        (neumannInverse T).le_opNorm _
    _ ≤ (1 - ‖T‖)⁻¹ * q :=
        mul_le_mul (norm_neumannInverse_le hT_lt)
          (norm_cgoSourceRHSND_le hd ξ k hX η hs hL) (norm_nonneg _)
          (inv_nonneg.mpr (sub_pos.mpr hT_lt).le)
    _ ≤ (1 - q)⁻¹ * q := mul_le_mul_of_nonneg_right hinv_le (by dsimp only [q]; positivity)
    _ = L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
        dsimp only [q]
        field_simp [(by positivity : (2 * Real.pi * s) ≠ 0), hden_pos.ne']

theorem norm_cgoRemainderTruncND_le {d : ℕ} (hd : 3 ≤ d) (N : ℕ) (ξ : Rd d) (k : ℝ)
    {X : Set (Rd d)} (hX : MeasurableSet X) (η : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖cgoRemainderTruncND hd N ξ k hX η hs hL‖ ≤
      L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
  set T := cgoIterOpND hd ξ k hX η hs hL
  set q := L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)
  have hT_le : ‖T‖ ≤ q := norm_cgoIterOpND_le hd ξ k hX η hs hL
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have hq_lt : q < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hs_big; linarith
  have hsum_le : ‖∑ n ∈ Finset.range N, T ^ n‖ ≤ (1 - q)⁻¹ := by
    calc ‖∑ n ∈ Finset.range N, T ^ n‖
        ≤ ∑ n ∈ Finset.range N, ‖T ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, q ^ n := Finset.sum_le_sum fun n _ => by
          cases n with
          | zero =>
              rw [pow_zero, pow_zero]
              exact ContinuousLinearMap.norm_id_le
          | succ m =>
              exact (norm_pow_le' T (Nat.succ_pos m)).trans
                (pow_le_pow_left₀ (norm_nonneg T) hT_le (m + 1))
      _ ≤ ∑' n : ℕ, q ^ n :=
          (summable_geometric_of_lt_one hq_nn hq_lt).sum_le_tsum (Finset.range N)
            (fun _ _ => pow_nonneg hq_nn _)
      _ = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq_nn hq_lt
  have hden_pos : 0 < 2 * Real.pi * s - L * k ^ 2 * ‖η‖ := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hs_big; linarith
  calc ‖cgoRemainderTruncND hd N ξ k hX η hs hL‖
      ≤ ‖∑ n ∈ Finset.range N, T ^ n‖ *
          ‖faddeevTorusOpND hd ξ k hs hL (torusSourceND hd k hX η (cgoFrameND hd ξ) hL)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 - q)⁻¹ * q :=
        mul_le_mul hsum_le (norm_cgoSourceRHSND_le hd ξ k hX η hs hL) (norm_nonneg _)
          (inv_nonneg.mpr (sub_pos.mpr hq_lt).le)
    _ = L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
        dsimp only [q]
        field_simp [(by positivity : (2 * Real.pi * s) ≠ 0), hden_pos.ne']

theorem norm_cgoRemainderND_sub_trunc_le {d : ℕ} (hd : 3 ≤ d) (N : ℕ) (ξ : Rd d) (k : ℝ)
    {X : Set (Rd d)} (hX : MeasurableSet X) (η : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖cgoRemainderND hd ξ k hX η hs hL - cgoRemainderTruncND hd N ξ k hX η hs hL‖ ≤
      (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) *
        (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N := by
  set T := cgoIterOpND hd ξ k hX η hs hL
  set g := faddeevTorusOpND hd ξ k hs hL (torusSourceND hd k hX η (cgoFrameND hd ξ) hL)
  set q := L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)
  have hT_le : ‖T‖ ≤ q := norm_cgoIterOpND_le hd ξ k hX η hs hL
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have hq_lt : q < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hs_big; linarith
  have hT_lt : ‖T‖ < 1 := hT_le.trans_lt hq_lt
  have hdiff : cgoRemainderND hd ξ k hX η hs hL - cgoRemainderTruncND hd N ξ k hX η hs hL =
      (neumannInverse T - ∑ n ∈ Finset.range N, T ^ n) g := by
    rw [sub_apply]; rfl
  rw [hdiff]
  have hinv_le : (1 - ‖T‖)⁻¹ ≤ (1 - q)⁻¹ := inv_anti₀ (sub_pos.mpr hq_lt) (by linarith)
  have hpow_le : ‖T‖ ^ N ≤ q ^ N := pow_le_pow_left₀ (norm_nonneg T) hT_le N
  have hden_pos : 0 < 2 * Real.pi * s - L * k ^ 2 * ‖η‖ := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hs_big; linarith
  calc ‖(neumannInverse T - ∑ n ∈ Finset.range N, T ^ n) g‖
      ≤ ‖neumannInverse T - ∑ n ∈ Finset.range N, T ^ n‖ * ‖g‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖T‖ ^ N / (1 - ‖T‖)) * q :=
        mul_le_mul (norm_neumannInverse_sub_partial_le hT_lt N)
          (norm_cgoSourceRHSND_le hd ξ k hX η hs hL) (norm_nonneg _)
          (div_nonneg (pow_nonneg (norm_nonneg T) N) (sub_pos.mpr hT_lt).le)
    _ = (1 - ‖T‖)⁻¹ * ‖T‖ ^ N * q := by rw [div_eq_mul_inv, mul_comm (‖T‖ ^ N)]
    _ ≤ (1 - q)⁻¹ * q ^ N * q := by
        gcongr
    _ = ((1 - q)⁻¹ * q) * q ^ N := by ring
    _ = (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) * q ^ N := by
        congr 1; dsimp only [q]
        field_simp [(by positivity : (2 * Real.pi * s) ≠ 0), hden_pos.ne']

/-- Zero-extension `contrastExtND X η = 1_X · η : ℝᵈ → ℂ` of a bounded contrast `η ∈ L^∞(X)`. -/
def contrastExtND {d : ℕ} (X : Set (Rd d)) (η : LInfRd d X) (x : Rd d) : ℂ :=
  X.indicator (η : Rd d → ℂ) x

theorem integrable_contrastExtND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : LInfRd d X) :
    Integrable (contrastExtND X η) (volume : Measure (Rd d)) := by
  have hXfin : volume X < ∞ := by
    calc volume X ≤ volume (Metric.closedBall (0 : Rd d) R) := measure_mono hXsub
      _ = ENNReal.ofReal (unitBallVol d * R ^ d) := volume_closedBall_Rd d 0 hR.le
      _ < ∞ := ENNReal.ofReal_lt_top
  have h1 : Integrable (η : Rd d → ℂ) ((volume : Measure (Rd d)).restrict X) := by
    have : IsFiniteMeasure ((volume : Measure (Rd d)).restrict X) := ⟨by simp [hXfin]⟩
    exact ((Lp.memLp η).mono_exponent (by simp : (1 : ℝ≥0∞) ≤ ∞)).integrable le_rfl
  exact (integrable_indicator_iff hX).mpr h1

theorem memLp_two_contrastExtND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : LInfRd d X) :
    MemLp (contrastExtND X η) 2 (volume : Measure (Rd d)) := by
  have hXfin : volume X < ∞ := by
    calc volume X ≤ volume (Metric.closedBall (0 : Rd d) R) := measure_mono hXsub
      _ = ENNReal.ofReal (unitBallVol d * R ^ d) := volume_closedBall_Rd d 0 hR.le
      _ < ∞ := ENNReal.ofReal_lt_top
  have h2 : MemLp (η : Rd d → ℂ) 2 ((volume : Measure (Rd d)).restrict X) := by
    have : IsFiniteMeasure ((volume : Measure (Rd d)).restrict X) := ⟨by simp [hXfin]⟩
    exact (Lp.memLp η).mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)
  exact (memLp_indicator_iff_restrict hX.nullMeasurableSet).mpr h2

theorem integral_norm_le_norm_L2TorusND {d : ℕ} (r : L2TorusND d) :
    ∫ τ, ‖r τ‖ ∂(torusMeasureND d) ≤ ‖r‖ := by
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := torusMeasureND d)
    (f := (r : UnitAddTorus (Fin d) → ℂ)) one_le_two (Lp.aestronglyMeasurable r)
  have huniv : torusMeasureND d Set.univ = 1 := measure_univ
  rw [huniv, ENNReal.one_rpow, mul_one] at h1
  have he1 : (eLpNorm (r : UnitAddTorus (Fin d) → ℂ) 1 (torusMeasureND d)).toReal =
      ∫ τ, ‖r τ‖ ∂(torusMeasureND d) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable r),
      ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp r).integrable one_le_two),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  rw [← he1, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top r) h1

/-- Exact `d`-dimensional CGO scattering transform functional evaluated at an arbitrary periodic
remainder `r ∈ L²(𝕋ᵈ)`. -/
def cgoTransformOfRemainderND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)} (_hX : MeasurableSet X)
    {R : ℝ} (_hR : 0 < R) (_hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (k : ℝ)
    (η : LInfRd d X) (ξ : Rd d) (s : ℝ) {L : ℝ} (_hRL : 2 * R < L) (r : L2TorusND d) : ℂ :=
  ((L ^ d : ℝ) : ℂ) * ∫ τ,
    Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) (torusToBoxND (cgoFrameND hd ξ) L τ)) *
      torusContrastFunND k η (cgoFrameND hd ξ) L τ *
      (Complex.exp (Complex.I * evalRND (cgoVec2ND hd ξ k s) (torusToBoxND (cgoFrameND hd ξ) L τ)) *
        (1 + halfPhaseND hd (cgoFrameND hd ξ) L (torusToBoxND (cgoFrameND hd ξ) L τ) * r τ))
    ∂(torusMeasureND d)

/-- Exact nonlinear `d`-dimensional Faddeev–Hähner CGO scattering transform (totalized to `0` for
`s ≤ 0`). -/
def cgoScatteringTransformND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (k : ℝ)
    (η : LInfRd d X) (ξ : Rd d) (s : ℝ) {L : ℝ} (hRL : 2 * R < L) : ℂ :=
  if hs : 0 < s then
    cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL
      (cgoRemainderND hd ξ k hX η hs (by linarith : 0 < L))
  else 0

/-- Finite-`N` truncated `d`-dimensional Faddeev–Hähner CGO scattering transform. -/
def cgoScatteringTransformTruncND {d : ℕ} (hd : 3 ≤ d) (N : ℕ) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (k : ℝ) (η : LInfRd d X) (ξ : Rd d) (s : ℝ) {L : ℝ} (hRL : 2 * R < L) : ℂ :=
  if hs : 0 < s then
    cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL
      (cgoRemainderTruncND hd N ξ k hX η hs (by linarith : 0 < L))
  else 0

private theorem norm_cgoTransformOfRemainderND_sub_le {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (k : ℝ) (η : LInfRd d X) (ξ : Rd d) (s : ℝ) {L : ℝ} (hRL : 2 * R < L)
    (r₁ r₂ : L2TorusND d) :
    ‖cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL r₁ -
        cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL r₂‖ ≤
      L ^ d * k ^ 2 * ‖η‖ * ‖r₁ - r₂‖ := by
  have hL : 0 < L := by linarith
  set b := cgoFrameND hd ξ
  have hexp_meas : Measurable (fun τ : UnitAddTorus (Fin d) =>
      Complex.exp (-Complex.I * (⟪ξ, torusToBoxND b L τ⟫ : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp (measurable_torusToBoxND b L))))
  have hexp_norm : ∀ x : Rd d, ‖Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 := fun x => by
    have harg : -Complex.I * (⟪ξ, x⟫ : ℂ) = ((-⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  let fg : L2TorusND d → UnitAddTorus (Fin d) → ℂ := fun r τ =>
    Complex.exp (-Complex.I * (⟪ξ, torusToBoxND b L τ⟫ : ℂ)) *
      torusContrastFunND k η b L τ *
      (1 + halfPhaseND hd b L (torusToBoxND b L τ) * r τ)
  have hT_eq : ∀ r : L2TorusND d,
      cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL r =
        ((L ^ d : ℝ) : ℂ) * ∫ τ, fg r τ ∂(torusMeasureND d) := fun r => by
    unfold cgoTransformOfRemainderND
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    have hcancel := cgoPlaneWaveND_cancel hd ξ k s (torusToBoxND b L τ)
    dsimp only [fg]
    calc Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) (torusToBoxND b L τ)) *
            torusContrastFunND k η b L τ *
            (Complex.exp (Complex.I * evalRND (cgoVec2ND hd ξ k s) (torusToBoxND b L τ)) *
              (1 + halfPhaseND hd b L (torusToBoxND b L τ) * r τ))
        = (Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) (torusToBoxND b L τ)) *
            Complex.exp (Complex.I * evalRND (cgoVec2ND hd ξ k s) (torusToBoxND b L τ))) *
            torusContrastFunND k η b L τ *
            (1 + halfPhaseND hd b L (torusToBoxND b L τ) * r τ) := by ring
      _ = Complex.exp (-Complex.I * (⟪ξ, torusToBoxND b L τ⟫ : ℂ)) *
            torusContrastFunND k η b L τ *
            (1 + halfPhaseND hd b L (torusToBoxND b L τ) * r τ) := by rw [hcancel]
  have hfg_int : ∀ r : L2TorusND d, Integrable (fg r) (torusMeasureND d) := fun r => by
    have hr_int : Integrable (fun τ => ‖r τ‖) (torusMeasureND d) :=
      ((Lp.memLp r).integrable one_le_two).norm
    have hmeas : AEStronglyMeasurable (fg r) (torusMeasureND d) :=
      (hexp_meas.aestronglyMeasurable.mul
        (aestronglyMeasurable_torusContrastFunND k hX η b hL)).mul
        (aestronglyMeasurable_const.add
          (((measurable_halfPhaseND hd b L).comp
            (measurable_torusToBoxND b L)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable r)))
    refine ((integrable_const (1 : ℝ)).add hr_int |>.const_mul (k ^ 2 * ‖η‖)).mono' hmeas ?_
    filter_upwards [ae_norm_torusContrastFunND_le k hX η b hL] with τ hτ
    dsimp only [fg]
    rw [norm_mul, norm_mul, hexp_norm, one_mul]
    have h1 : ‖1 + halfPhaseND hd b L (torusToBoxND b L τ) * r τ‖ ≤ 1 + ‖r τ‖ := by
      calc ‖1 + halfPhaseND hd b L (torusToBoxND b L τ) * r τ‖
          ≤ ‖(1 : ℂ)‖ + ‖halfPhaseND hd b L (torusToBoxND b L τ) * r τ‖ := norm_add_le _ _
        _ = 1 + ‖r τ‖ := by rw [norm_one, norm_mul, norm_halfPhaseND, one_mul]
    exact mul_le_mul hτ h1 (norm_nonneg _) (by positivity)
  rw [hT_eq r₁, hT_eq r₂, ← mul_sub, ← integral_sub (hfg_int r₁) (hfg_int r₂),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hL d)]
  have hsub_int : ‖∫ τ, (fg r₁ τ - fg r₂ τ) ∂(torusMeasureND d)‖ ≤
      (k ^ 2 * ‖η‖) * ‖r₁ - r₂‖ := by
    calc ‖∫ τ, (fg r₁ τ - fg r₂ τ) ∂(torusMeasureND d)‖
        ≤ ∫ τ, ‖fg r₁ τ - fg r₂ τ‖ ∂(torusMeasureND d) := norm_integral_le_integral_norm _
      _ ≤ ∫ τ, (k ^ 2 * ‖η‖) * ‖(r₁ - r₂ : L2TorusND d) τ‖ ∂(torusMeasureND d) := by
          refine integral_mono_ae ((hfg_int r₁).sub (hfg_int r₂)).norm
            (((Lp.memLp (r₁ - r₂)).integrable one_le_two).norm.const_mul (k ^ 2 * ‖η‖)) ?_
          filter_upwards [ae_norm_torusContrastFunND_le k hX η b hL, Lp.coeFn_sub r₁ r₂]
            with τ hτ hsub
          have hfact : fg r₁ τ - fg r₂ τ =
              Complex.exp (-Complex.I * (⟪ξ, torusToBoxND b L τ⟫ : ℂ)) *
                torusContrastFunND k η b L τ *
                (halfPhaseND hd b L (torusToBoxND b L τ) * (r₁ τ - r₂ τ)) := by
            dsimp only [fg]; ring
          rw [hfact, norm_mul, norm_mul, norm_mul, hexp_norm, one_mul, norm_halfPhaseND, one_mul,
            hsub, Pi.sub_apply]
          exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)
      _ = (k ^ 2 * ‖η‖) * ∫ τ, ‖(r₁ - r₂ : L2TorusND d) τ‖ ∂(torusMeasureND d) :=
          integral_const_mul _ _
      _ ≤ (k ^ 2 * ‖η‖) * ‖r₁ - r₂‖ :=
          mul_le_mul_of_nonneg_left (integral_norm_le_norm_L2TorusND (r₁ - r₂)) (by positivity)
  calc L ^ d * ‖∫ τ, (fg r₁ τ - fg r₂ τ) ∂(torusMeasureND d)‖
      ≤ L ^ d * ((k ^ 2 * ‖η‖) * ‖r₁ - r₂‖) := mul_le_mul_of_nonneg_left hsub_int (by positivity)
    _ = L ^ d * k ^ 2 * ‖η‖ * ‖r₁ - r₂‖ := by ring

private theorem cgoTransformOfRemainderND_zero {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (k : ℝ) (η : LInfRd d X) (ξ : Rd d) (s : ℝ) {L : ℝ} (hRL : 2 * R < L) :
    cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL 0 =
      ((k ^ 2 : ℝ) : ℂ) * 𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ) := by
  have hL : 0 < L := by linarith
  set b := cgoFrameND hd ξ
  have hXbox : X ⊆ boxSetND b L := hXsub.trans (closedBall_subset_boxSetND hRL b)
  let F : Rd d → ℂ := fun x =>
    Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (((k ^ 2 : ℝ) : ℂ) * contrastExtND X η x)
  have hF_meas : AEStronglyMeasurable F ((volume : Measure (Rd d)).restrict (boxSetND b L)) := by
    have h1 : AEStronglyMeasurable (contrastExtND X η) (volume : Measure (Rd d)) :=
      (integrable_contrastExtND hX hR hXsub η).aestronglyMeasurable
    have h2 : Measurable (fun x : Rd d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul
          (Complex.continuous_ofReal.measurable.comp
            (continuous_const.inner continuous_id).measurable))
    exact (h2.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul h1)).restrict
  have hint_eq : cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL 0 =
      ((L ^ d : ℝ) : ℂ) * ∫ τ, F (torusToBoxND b L τ) ∂(torusMeasureND d) := by
    unfold cgoTransformOfRemainderND
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 (torusMeasureND d)] with τ h0
    rw [h0, Pi.zero_apply, mul_zero, add_zero, mul_one]
    have hcancel := cgoPlaneWaveND_cancel hd ξ k s (torusToBoxND b L τ)
    dsimp only [F, torusContrastFunND, contrastExtND]
    calc Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) (torusToBoxND b L τ)) *
            (((k ^ 2 : ℝ) : ℂ) * X.indicator (η : Rd d → ℂ) (torusToBoxND b L τ)) *
            Complex.exp (Complex.I * evalRND (cgoVec2ND hd ξ k s) (torusToBoxND b L τ))
        = (Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) (torusToBoxND b L τ)) *
            Complex.exp (Complex.I * evalRND (cgoVec2ND hd ξ k s) (torusToBoxND b L τ))) *
            (((k ^ 2 : ℝ) : ℂ) * X.indicator (η : Rd d → ℂ) (torusToBoxND b L τ)) := by ring
      _ = Complex.exp (-Complex.I * (⟪ξ, torusToBoxND b L τ⟫ : ℂ)) *
            (((k ^ 2 : ℝ) : ℂ) * X.indicator (η : Rd d → ℂ) (torusToBoxND b L τ)) := by
          rw [hcancel]
  rw [hint_eq, integral_torusToBoxND b hL hF_meas]
  have hscale : ((L ^ d : ℝ) : ℂ) * ((L ^ d)⁻¹ • ∫ x in boxSetND b L, F x) =
      ∫ x in boxSetND b L, F x := by
    rw [Complex.real_smul, ← mul_assoc]
    have hLd : ((L ^ d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL d).ne'
    rw [Complex.ofReal_inv, mul_inv_cancel₀ hLd, one_mul]
  rw [hscale]
  have hbox_univ : ∫ x in boxSetND b L, F x = ∫ x, F x := by
    rw [← integral_indicator (measurableSet_boxSetND b L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hbx : x ∈ boxSetND b L
    · simp [hbx]
    · have hxX : x ∉ X := fun h => hbx (hXbox h)
      simp [hbx, F, contrastExtND, hxX]
  rw [hbox_univ]
  have hpull : (∫ x, F x) = ((k ^ 2 : ℝ) : ℂ) *
      ∫ x, Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * contrastExtND X η x := by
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

/-- **Quantitative `O(s⁻¹)` Closed-Form Arbitrary-Contrast `d`-Dimensional Fourier Recovery Bound:**
For **EVERY** dimension `d ≥ 3`, **EVERY** bounded contrast `η ∈ L^∞(X)` (zero Born smallness!),
`k ≠ 0`, `ξ ∈ ℝᵈ`, and `s > L k² ‖η‖ / (2 π)`:
`‖(k²)⁻¹ t_η(ξ, k, s) - 𝓕(1_X η)((2π)⁻¹ • ξ)‖ ≤ L^(d+1) k² ‖η‖² / (2 π s - L k² ‖η‖)`. -/
theorem norm_cgoScatteringTransformND_sub_fourier_le {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {k : ℝ} (hk : k ≠ 0) (η : LInfRd d X) (ξ : Rd d) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
        𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      L ^ (d + 1) * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
  have hL : 0 < L := by linarith
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hk2_ne : ((k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk2_pos.ne'
  unfold cgoScatteringTransformND
  simp only [hs, ↓reduceDIte]
  have h0 := cgoTransformOfRemainderND_zero hd hX hR hXsub k η ξ s hRL
  have hsub : ((k ^ 2 : ℝ) : ℂ)⁻¹ *
      cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL (cgoRemainderND hd ξ k hX η hs hL) -
      𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ) =
      ((k ^ 2 : ℝ) : ℂ)⁻¹ *
        (cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL (cgoRemainderND hd ξ k hX η hs hL) -
          cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL 0) := by
    rw [h0, mul_sub, ← mul_assoc, inv_mul_cancel₀ hk2_ne, one_mul]
  rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk2_pos]
  have hdiff := norm_cgoTransformOfRemainderND_sub_le hd hX hR hXsub k η ξ s hRL
    (cgoRemainderND hd ξ k hX η hs hL) 0
  rw [sub_zero] at hdiff
  have hr := norm_cgoRemainderND_le hd ξ k hX η hs hL hs_big
  calc (k ^ 2)⁻¹ * ‖cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL
          (cgoRemainderND hd ξ k hX η hs hL) -
          cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL 0‖
      ≤ (k ^ 2)⁻¹ * (L ^ d * k ^ 2 * ‖η‖ * ‖cgoRemainderND hd ξ k hX η hs hL‖) := by gcongr
    _ ≤ (k ^ 2)⁻¹ * (L ^ d * k ^ 2 * ‖η‖ *
          (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖))) := by gcongr
    _ = L ^ (d + 1) * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
        field_simp [hk2_pos.ne']
        rw [pow_succ]
        ring

/-- Uniform-in-`N` `O(s⁻¹)` Fourier recovery error for the finite-`N` truncated `d`-dim CGO
scattering transform. -/
theorem norm_cgoScatteringTransformTruncND_sub_fourier_le {d : ℕ} (hd : 3 ≤ d) (N : ℕ)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) (η : LInfRd d X)
    (ξ : Rd d) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL -
        𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      L ^ (d + 1) * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
  have hL : 0 < L := by linarith
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hk2_ne : ((k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk2_pos.ne'
  unfold cgoScatteringTransformTruncND
  simp only [hs, ↓reduceDIte]
  have h0 := cgoTransformOfRemainderND_zero hd hX hR hXsub k η ξ s hRL
  have hsub : ((k ^ 2 : ℝ) : ℂ)⁻¹ *
      cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL
        (cgoRemainderTruncND hd N ξ k hX η hs hL) -
      𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ) =
      ((k ^ 2 : ℝ) : ℂ)⁻¹ *
        (cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL
            (cgoRemainderTruncND hd N ξ k hX η hs hL) -
          cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL 0) := by
    rw [h0, mul_sub, ← mul_assoc, inv_mul_cancel₀ hk2_ne, one_mul]
  rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk2_pos]
  have hdiff := norm_cgoTransformOfRemainderND_sub_le hd hX hR hXsub k η ξ s hRL
    (cgoRemainderTruncND hd N ξ k hX η hs hL) 0
  rw [sub_zero] at hdiff
  have hr := norm_cgoRemainderTruncND_le hd N ξ k hX η hs hL hs_big
  calc (k ^ 2)⁻¹ * ‖cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL
          (cgoRemainderTruncND hd N ξ k hX η hs hL) -
          cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL 0‖
      ≤ (k ^ 2)⁻¹ * (L ^ d * k ^ 2 * ‖η‖ * ‖cgoRemainderTruncND hd N ξ k hX η hs hL‖) := by gcongr
    _ ≤ (k ^ 2)⁻¹ * (L ^ d * k ^ 2 * ‖η‖ *
          (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖))) := by gcongr
    _ = L ^ (d + 1) * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
        field_simp [hk2_pos.ne']
        rw [pow_succ]
        ring

/-- Geometric `O(q^N)` truncation error between exact and `N`-term `d`-dim CGO transforms. -/
theorem norm_cgoScatteringTransformND_sub_trunc_le {d : ℕ} (hd : 3 ≤ d) (N : ℕ)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (k : ℝ) (η : LInfRd d X) (ξ : Rd d)
    {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L) (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
        cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL‖ ≤
      (L ^ (d + 1) * k ^ 4 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) *
        (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N := by
  have hL : 0 < L := by linarith
  unfold cgoScatteringTransformND cgoScatteringTransformTruncND
  simp only [hs, ↓reduceDIte]
  calc ‖cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL (cgoRemainderND hd ξ k hX η hs hL) -
          cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL
            (cgoRemainderTruncND hd N ξ k hX η hs hL)‖
      ≤ L ^ d * k ^ 2 * ‖η‖ *
          ‖cgoRemainderND hd ξ k hX η hs hL - cgoRemainderTruncND hd N ξ k hX η hs hL‖ :=
        norm_cgoTransformOfRemainderND_sub_le hd hX hR hXsub k η ξ s hRL _ _
    _ ≤ L ^ d * k ^ 2 * ‖η‖ *
          ((L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) *
            (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N) := by
        gcongr
        exact norm_cgoRemainderND_sub_trunc_le hd N ξ k hX η hs hL hs_big
    _ = (L ^ (d + 1) * k ^ 4 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) *
          (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N := by
        rw [pow_succ]; ring

/-- **Exact `d`-Dimensional Saito–Novikov–Sylvester–Uhlmann Closed-Form Fourier Recovery Limit:**
For EVERY `d ≥ 3`, EVERY `η ∈ L^∞(X)` (**zero Born smallness!**), `k ≠ 0`, and `ξ ∈ ℝᵈ`:
`lim_{s → ∞} (k²)⁻¹ t_η(ξ, k, s) = 𝓕(1_X η)((2π)⁻¹ • ξ)`. -/
theorem tendsto_cgoScatteringTransformND_eq_fourier {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {k : ℝ} (hk : k ≠ 0) (η : LInfRd d X) (ξ : Rd d) {L : ℝ} (hRL : 2 * R < L) :
    Tendsto (fun s : ℝ =>
        ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL)
      atTop (𝓝 (𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ))) := by
  have hL : 0 < L := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set A := L * k ^ 2 * ‖η‖
  set B := L ^ (d + 1) * k ^ 2 * ‖η‖ ^ 2
  set S₀ := max 1 ((A + B / ε + 1) / (2 * Real.pi))
  refine ⟨S₀, fun s hs_ge => ?_⟩
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hs_ge)
  have h2pi_s : A + B / ε + 1 ≤ 2 * Real.pi * s := by
    have hge2 : (A + B / ε + 1) / (2 * Real.pi) ≤ s := le_trans (le_max_right _ _) hs_ge
    have h1 := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hge2
    linarith
  have hs_big : A / (2 * Real.pi) < s := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]
    have hB : 0 ≤ B / ε := by positivity
    linarith
  have hden_gt : B / ε < 2 * Real.pi * s - A := by linarith
  have hden_pos : 0 < 2 * Real.pi * s - A := lt_of_le_of_lt (by positivity) hden_gt
  rw [dist_eq_norm]
  calc ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
          𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ)‖
      ≤ B / (2 * Real.pi * s - A) :=
        norm_cgoScatteringTransformND_sub_fourier_le hd hX hR hXsub hk η ξ hs hRL hs_big
    _ < ε := by
        rw [div_lt_iff₀ hden_pos]
        have h1 := (div_lt_iff₀ hε).mp hden_gt
        linarith

/-- Public `L¹ ∩ L²` Fourier transform agreement on `ℝᵈ` for any dimension `d : ℕ`. -/
theorem fourier_ae_eq_L2_Rd {d : ℕ} {f : Rd d → ℂ} (h₁ : Integrable f volume)
    (h₂ : MemLp f 2 volume) :
    𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : L2R d) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g hg hgc
  let φ := (hgc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hflip : (innerₗ (Rd d)).flip = innerₗ (Rd d) := by
    ext x y; exact real_inner_comm x y
  have hswap : ∫ x, 𝓕 f x * φ x = ∫ x, f x * (𝓕 φ) x := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (μ := (volume : Measure (Rd d))) (ν := (volume : Measure (Rd d))) (L := innerₗ (Rd d))
      (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁ φ.integrable
    rw [hflip] at h
    simp_rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simpa only [ContinuousLinearMap.mul_apply', VectorFourier.fourierIntegral,
      innerₗ_apply_apply] using h
  have hd := congrArg (fun T : TemperedDistribution (Rd d) ℂ => T φ)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
    at hd
  calc (∫ x, g x • 𝓕 f x)
      = ∫ x, 𝓕 f x * φ x := by congr with x; rw [Complex.real_smul, mul_comm]; rfl
    _ = ∫ x, f x * 𝓕 φ x := hswap
    _ = ∫ x, 𝓕 φ x * h₂.toLp f x := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx, mul_comm]
    _ = ∫ x, g x • (𝓕 (h₂.toLp f) : L2R d) x := by
        rw [hd]; simp only [Complex.real_smul]; rfl

/-- **Global Arbitrary-Contrast `d`-Dimensional Sylvester–Uhlmann Inverse Scattering Uniqueness:**
For **EVERY** dimension `d ≥ 3`, **EVERY** bounded measurable scatterer `X ⊆ closedBall 0 R`,
**EVERY** nonzero wavenumber `k ≠ 0`, and **EVERY** two bounded contrasts `η₁, η₂ ∈ L^∞(X)`
(**zero Born smallness restriction!**): if their high-`s` Faddeev–CGO scattering transforms
eventually agree at every `ξ ∈ ℝᵈ`, then `η₁ = η₂` in `L^∞(X)`. -/
theorem sylvester_uhlmann_global_uniqueness_ND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L) {η₁ η₂ : LInfRd d X}
    (hdata : ∀ ξ : Rd d, ∀ᶠ s in atTop,
      cgoScatteringTransformND hd hX hR hXsub k η₁ ξ s hRL =
        cgoScatteringTransformND hd hX hR hXsub k η₂ ξ s hRL) :
    η₁ = η₂ := by
  have hF_eq : ∀ ζ : Rd d, 𝓕 (contrastExtND X η₁) ζ = 𝓕 (contrastExtND X η₂) ζ := by
    intro ζ
    let ξ : Rd d := (2 * Real.pi) • ζ
    have hζ : (2 * Real.pi)⁻¹ • ξ = ζ := by
      dsimp only [ξ]
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have ht1 := tendsto_cgoScatteringTransformND_eq_fourier hd hX hR hXsub hk η₁ ξ hRL
    have ht2 := tendsto_cgoScatteringTransformND_eq_fourier hd hX hR hXsub hk η₂ ξ hRL
    have hev : (fun s : ℝ => ((k ^ 2 : ℝ) : ℂ)⁻¹ *
        cgoScatteringTransformND hd hX hR hXsub k η₁ ξ s hRL) =ᶠ[atTop]
      fun s : ℝ => ((k ^ 2 : ℝ) : ℂ)⁻¹ *
        cgoScatteringTransformND hd hX hR hXsub k η₂ ξ s hRL := by
      filter_upwards [hdata ξ] with s hs
      rw [hs]
    have heq := tendsto_nhds_unique (ht1.congr' hev) ht2
    simpa only [hζ] using heq
  have h1_int := integrable_contrastExtND hX hR hXsub η₁
  have h2_int := integrable_contrastExtND hX hR hXsub η₂
  have h1_L2 := memLp_two_contrastExtND hX hR hXsub η₁
  have h2_L2 := memLp_two_contrastExtND hX hR hXsub η₂
  have hLp_fourier_eq : (𝓕 (h1_L2.toLp (contrastExtND X η₁)) : L2R d) =
      𝓕 (h2_L2.toLp (contrastExtND X η₂)) := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd h1_int h1_L2, fourier_ae_eq_L2_Rd h2_int h2_L2]
      with ζ h1 h2
    rw [← h1, ← h2, hF_eq ζ]
  have hLp_eq : h1_L2.toLp (contrastExtND X η₁) = h2_L2.toLp (contrastExtND X η₂) :=
    (Lp.fourierTransformₗᵢ (Rd d) ℂ).injective hLp_fourier_eq
  have hae_vol : contrastExtND X η₁ =ᵐ[volume] contrastExtND X η₂ := by
    filter_upwards [h1_L2.coeFn_toLp, h2_L2.coeFn_toLp, (Lp.ext_iff.mp hLp_eq)]
      with x hx1 hx2 hxeq
    rw [← hx1, ← hx2, hxeq]
  apply Lp.ext
  have hae_res : contrastExtND X η₁ =ᵐ[(volume : Measure (Rd d)).restrict X] contrastExtND X η₂ :=
    ae_restrict_of_ae hae_vol
  filter_upwards [hae_res, ae_restrict_mem hX] with x hx hxX
  simpa only [contrastExtND, Set.indicator_of_mem hxX] using hx

end BoxEmbeddingAndGlobalCGOND

/-! ### Section 4: `d`-dim Hölder `O(δ^{2α/(2α+d)})` & Alessandrini log stability -/

section NoisyStabilityND

/-- **Direct-Noise Arbitrary-Contrast `O(δ)` Linear `d`-Dim CGO Fourier Stability (`d ≥ 3`).** -/
theorem noisy_cgo_direct_fourier_linear_stability_ND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {k : ℝ} (hk : k ≠ 0) {M : ℝ} (_hM : 0 ≤ M) {η : LInfRd d X} (hη : ‖η‖ ≤ M) (ξ : Rd d)
    {L : ℝ} (hRL : 2 * R < L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {T_tilde : ℂ}
    (hnoise : ‖T_tilde - cgoScatteringTransformTruncND hd (directTruncOrder δ) hX hR hXsub k η ξ
        (directNoiseSchedule L k M δ) hRL‖ ≤ δ) :
    let s := directNoiseSchedule L k M δ
    let N := directTruncOrder δ
    ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde - 𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      ((k ^ 2)⁻¹ + L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) * δ ∧
    ‖cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
        cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL‖ ≤
      (L ^ (d + 1) * k ^ 4 * M ^ 2 / Real.pi) * δ ^ 2 := by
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
    have h1 : 1 ≤ s * δ := by have := (div_le_iff₀ hδ0).mp hs_ge2; linarith
    rw [inv_le_iff_one_le_mul₀ hs]; linarith
  have hq_le : L * k ^ 2 * ‖η‖ / (2 * Real.pi * s) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hqN_le : (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N ≤ δ := by
    calc (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N
        ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) hq_le N
      _ ≤ δ := pow_optimalTruncOrder_le (by norm_num) (by norm_num) hδ0 hδ1
  have hrem_le : L ^ (d + 1) * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) ≤
      L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi * δ := by
    calc L ^ (d + 1) * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)
        ≤ L ^ (d + 1) * k ^ 2 * M ^ 2 / (Real.pi * s) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
      _ = (L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) * s⁻¹ := by field_simp [hpi.ne', hs.ne']
      _ ≤ (L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) * δ :=
          mul_le_mul_of_nonneg_left hinv_s (by positivity)
  constructor
  · have htri : ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde - 𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ) =
        ((k ^ 2 : ℝ) : ℂ)⁻¹ *
          (T_tilde - cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL) +
        (((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL -
          𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ)) := by ring
    rw [htri]
    have h1 : ‖((k ^ 2 : ℝ) : ℂ)⁻¹ *
        (T_tilde - cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL)‖ ≤
          (k ^ 2)⁻¹ * δ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk2_pos]
      exact mul_le_mul_of_nonneg_left hnoise (by positivity)
    have h2 := (norm_cgoScatteringTransformTruncND_sub_fourier_le hd N hX hR hXsub hk η ξ hs hRL
      hs_big).trans hrem_le
    calc ‖((k ^ 2 : ℝ) : ℂ)⁻¹ *
            (T_tilde - cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL) +
          (((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ))‖
        ≤ (k ^ 2)⁻¹ * δ + L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi * δ :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = ((k ^ 2)⁻¹ + L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) * δ := by ring
  · have htr := norm_cgoScatteringTransformND_sub_trunc_le hd N hX hR hXsub k η ξ hs hRL hs_big
    have hfac : L ^ (d + 1) * k ^ 4 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) ≤
        (L ^ (d + 1) * k ^ 4 * M ^ 2 / Real.pi) * δ := by
      calc L ^ (d + 1) * k ^ 4 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)
          ≤ L ^ (d + 1) * k ^ 4 * M ^ 2 / (Real.pi * s) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
        _ = (L ^ (d + 1) * k ^ 4 * M ^ 2 / Real.pi) * s⁻¹ := by field_simp [hpi.ne', hs.ne']
        _ ≤ (L ^ (d + 1) * k ^ 4 * M ^ 2 / Real.pi) * δ :=
            mul_le_mul_of_nonneg_left hinv_s (by positivity)
    calc ‖cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
            cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL‖
        ≤ ((L ^ (d + 1) * k ^ 4 * M ^ 2 / Real.pi) * δ) * δ :=
          htr.trans (mul_le_mul hfac hqN_le (by positivity) (by positivity))
      _ = (L ^ (d + 1) * k ^ 4 * M ^ 2 / Real.pi) * δ ^ 2 := by ring

/-- **Alessandrini–Novikov `O((log(1/δ))⁻¹)` Logarithmic `d`-Dim Fourier Stability under
Exponentially-Amplified Exterior Noise (`d ≥ 3`):**
For ANY contrast bound `M ≥ 0` (**zero Born smallness!**), balances `s_δ = log(1/δ) / (2 c R)`
with double-logarithmic truncation depth `N_δ = O(log log(1/δ))`. -/
theorem noisy_cgo_alessandrini_fourier_stability_ND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {k : ℝ} (hk : k ≠ 0) {M : ℝ} (hM : 0 ≤ M) {η : LInfRd d X} (hη : ‖η‖ ≤ M) (ξ : Rd d)
    {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ_le : δ ≤ alessandriniThreshold L k M c R) {T_tilde : ℂ}
    (hnoise : ‖T_tilde - cgoScatteringTransformTruncND hd (alessandriniTruncOrder δ) hX hR hXsub
        k η ξ (alessandriniSchedule c R δ) hRL‖ ≤
      δ * Real.exp (c * R * alessandriniSchedule c R δ)) :
    let s := alessandriniSchedule c R δ
    let N := alessandriniTruncOrder δ
    ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde - 𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      (2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) *
        (Real.log (1 / δ))⁻¹ ∧
    ‖cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
        cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL‖ ≤
      (2 * c * R * L ^ (d + 1) * k ^ 4 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ ^ 2 := by
  dsimp only
  let s := alessandriniSchedule c R δ
  let N := alessandriniTruncOrder δ
  have hL : 0 < L := by linarith
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlog_ge2 : 2 ≤ Real.log (1 / δ) := by
    have h1 := alessandriniThreshold_le_exp_neg_two (k := k) hL hM hc hR
    have h2 := Real.log_le_log hδ0 (hδ_le.trans h1)
    rw [Real.log_exp] at h2
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  have hlog_ge_M : 2 * c * R * L * k ^ 2 * M / Real.pi ≤ Real.log (1 / δ) := by
    have h1 : alessandriniThreshold L k M c R ≤
        Real.exp (-(2 * c * R * L * k ^ 2 * M / Real.pi)) := by
      unfold alessandriniThreshold
      apply Real.exp_le_exp.mpr
      have heq : 2 * c * R * (L * k ^ 2 * M / Real.pi) =
          2 * c * R * L * k ^ 2 * M / Real.pi := by ring
      linarith
    have h2 := Real.log_le_log hδ0 (hδ_le.trans h1)
    rw [Real.log_exp] at h2
    rw [one_div, Real.log_inv]
    linarith
  have hs_pos : 0 < s := by dsimp only [s, alessandriniSchedule]; positivity
  have hM_le_pis : L * k ^ 2 * M ≤ Real.pi * s := by
    have h1 : Real.pi * s = Real.pi * Real.log (1 / δ) / (2 * c * R) := by
      dsimp only [s, alessandriniSchedule]; ring
    rw [h1, le_div_iff₀ (by positivity : 0 < 2 * c * R)]
    have h2 := (div_le_iff₀ hpi).mp hlog_ge_M
    nlinarith
  have hη_le_pis : L * k ^ 2 * ‖η‖ ≤ Real.pi * s :=
    (mul_le_mul_of_nonneg_left hη (by positivity)).trans hM_le_pis
  have hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [mul_pos hpi hs_pos]
  have hden_ge : Real.pi * s ≤ 2 * Real.pi * s - L * k ^ 2 * ‖η‖ := by linarith
  have hinv_s : s⁻¹ = 2 * c * R * (Real.log (1 / δ))⁻¹ := by
    dsimp only [s, alessandriniSchedule]
    field_simp [hc.ne', hR.ne', hlog_pos.ne']
  have hexp_noise : δ * Real.exp (c * R * s) ≤ 2 * (Real.log (1 / δ))⁻¹ := by
    have harg : c * R * s = Real.log (1 / δ) / 2 := by
      dsimp only [s, alessandriniSchedule]
      field_simp [hc.ne', hR.ne']
    have hδ_eq : δ = Real.exp (-Real.log (1 / δ)) := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ0]
    have hprod : δ * Real.exp (c * R * s) = Real.exp (-(Real.log (1 / δ) / 2)) := by
      calc δ * Real.exp (c * R * s)
          = Real.exp (-Real.log (1 / δ)) * Real.exp (Real.log (1 / δ) / 2) :=
            congrArg₂ (· * ·) hδ_eq (congrArg Real.exp harg)
        _ = Real.exp (-Real.log (1 / δ) + Real.log (1 / δ) / 2) := (Real.exp_add _ _).symm
        _ = Real.exp (-(Real.log (1 / δ) / 2)) := by congr 1; ring
    rw [hprod, Real.exp_neg]
    have hlin : Real.log (1 / δ) / 2 ≤ Real.exp (Real.log (1 / δ) / 2) := by
      have h := Real.add_one_le_exp (Real.log (1 / δ) / 2); linarith
    have hinv := inv_anti₀ (by positivity : 0 < Real.log (1 / δ) / 2) hlin
    calc (Real.exp (Real.log (1 / δ) / 2))⁻¹ ≤ (Real.log (1 / δ) / 2)⁻¹ := hinv
      _ = 2 * (Real.log (1 / δ))⁻¹ := by field_simp [hlog_pos.ne']
  have hq_le : L * k ^ 2 * ‖η‖ / (2 * Real.pi * s) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hqN_le : (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N ≤ (Real.log (1 / δ))⁻¹ := by
    have hinv_pos : 0 < (Real.log (1 / δ))⁻¹ := inv_pos.mpr hlog_pos
    have hinv_le1 : (Real.log (1 / δ))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hlog_pos]; linarith
    calc (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)) ^ N
        ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) hq_le N
      _ ≤ (Real.log (1 / δ))⁻¹ :=
          pow_optimalTruncOrder_le (by norm_num) (by norm_num) hinv_pos hinv_le1
  have hrem_le : L ^ (d + 1) * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) ≤
      (2 * c * R * L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ := by
    calc L ^ (d + 1) * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)
        ≤ L ^ (d + 1) * k ^ 2 * M ^ 2 / (Real.pi * s) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
      _ = (L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) * s⁻¹ := by field_simp [hpi.ne', hs_pos.ne']
      _ = (2 * c * R * L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ := by
          rw [hinv_s]; ring
  constructor
  · have htri : ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde - 𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ) =
        ((k ^ 2 : ℝ) : ℂ)⁻¹ *
          (T_tilde - cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL) +
        (((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL -
          𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ)) := by ring
    rw [htri]
    have h1 : ‖((k ^ 2 : ℝ) : ℂ)⁻¹ *
        (T_tilde - cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL)‖ ≤
          2 * (k ^ 2)⁻¹ * (Real.log (1 / δ))⁻¹ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk2_pos]
      calc (k ^ 2)⁻¹ * ‖T_tilde - cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL‖
          ≤ (k ^ 2)⁻¹ * (δ * Real.exp (c * R * s)) :=
            mul_le_mul_of_nonneg_left hnoise (by positivity)
        _ ≤ (k ^ 2)⁻¹ * (2 * (Real.log (1 / δ))⁻¹) :=
            mul_le_mul_of_nonneg_left hexp_noise (by positivity)
        _ = 2 * (k ^ 2)⁻¹ * (Real.log (1 / δ))⁻¹ := by ring
    have h2 := (norm_cgoScatteringTransformTruncND_sub_fourier_le hd N hX hR hXsub hk η ξ hs_pos
      hRL hs_big).trans hrem_le
    calc ‖((k ^ 2 : ℝ) : ℂ)⁻¹ *
            (T_tilde - cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL) +
          (((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ))‖
        ≤ 2 * (k ^ 2)⁻¹ * (Real.log (1 / δ))⁻¹ +
            (2 * c * R * L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = (2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) *
            (Real.log (1 / δ))⁻¹ := by ring
  · have htr := norm_cgoScatteringTransformND_sub_trunc_le hd N hX hR hXsub k η ξ hs_pos hRL hs_big
    have hfac : L ^ (d + 1) * k ^ 4 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) ≤
        (2 * c * R * L ^ (d + 1) * k ^ 4 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ := by
      calc L ^ (d + 1) * k ^ 4 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)
          ≤ L ^ (d + 1) * k ^ 4 * M ^ 2 / (Real.pi * s) :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
        _ = (L ^ (d + 1) * k ^ 4 * M ^ 2 / Real.pi) * s⁻¹ := by field_simp [hpi.ne', hs_pos.ne']
        _ = (2 * c * R * L ^ (d + 1) * k ^ 4 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ := by
            rw [hinv_s]; ring
    calc ‖cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
            cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL‖
        ≤ ((2 * c * R * L ^ (d + 1) * k ^ 4 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹) *
            (Real.log (1 / δ))⁻¹ :=
          htr.trans (mul_le_mul hfac hqN_le (by positivity) (by positivity))
      _ = (2 * c * R * L ^ (d + 1) * k ^ 4 * M ^ 2 / Real.pi) * (Real.log (1 / δ))⁻¹ ^ 2 := by
          ring

/-- Exact `L²(ℝᵈ)` norm-squared integral identity `‖f‖² = ∫ ‖f x‖²` for any `d : ℕ`. -/
theorem norm_sq_eq_integral_norm_sq_L2Rd {d : ℕ} (f : L2R d) :
    ‖f‖ ^ 2 = ∫ x : Rd d, ‖(f : Rd d → ℂ) x‖ ^ 2 := by
  have h1 : ‖f‖ ^ 2 = RCLike.re (inner ℂ f f) := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f
  rw [h1, L2.inner_def]
  have hint : Integrable (fun x : Rd d => inner ℂ (f x) (f x)) (volume : Measure (Rd d)) :=
    L2.integrable_inner (𝕜 := ℂ) f f
  rw [← integral_re hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

theorem memLp_indicator_closedBall_of_sub_bound_ND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : LInfRd d X)
    {ρ ε : ℝ} (hρ : 0 < ρ) (_hε : 0 ≤ ε) {F_noisy : Rd d → ℂ}
    (hF_meas : AEStronglyMeasurable F_noisy volume)
    (hF_err : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ, ‖F_noisy ζ - 𝓕 (contrastExtND X η) ζ‖ ≤ ε) :
    MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator F_noisy) 2 (volume : Measure (Rd d)) := by
  have hball_meas : MeasurableSet (Metric.closedBall (0 : Rd d) ρ) :=
    isClosed_closedBall.measurableSet
  have hball_fin : volume (Metric.closedBall (0 : Rd d) ρ) < ⊤ := by
    rw [volume_closedBall_Rd d 0 hρ.le]; exact ENNReal.ofReal_lt_top
  have h1 := integrable_contrastExtND hX hR hXsub η
  have h2 := memLp_two_contrastExtND hX hR hXsub η
  have hF_L2 : MemLp (𝓕 (contrastExtND X η)) 2 (volume : Measure (Rd d)) :=
    (Lp.memLp (𝓕 (h2.toLp (contrastExtND X η)) : L2R d)).ae_eq (fourier_ae_eq_L2_Rd h1 h2).symm
  have hconst_mem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator (fun _ : Rd d => ε)) 2
      (volume : Measure (Rd d)) :=
    memLp_indicator_const 2 hball_meas.nullMeasurableSet ε (Or.inr hball_fin.ne)
  have hdom : MemLp (fun ζ : Rd d =>
      (Metric.closedBall (0 : Rd d) ρ).indicator (fun _ => ε) ζ +
        ‖𝓕 (contrastExtND X η) ζ‖) 2 (volume : Measure (Rd d)) := hconst_mem.add hF_L2.norm
  refine hdom.mono' (hF_meas.indicator hball_meas) (Eventually.of_forall fun ζ => ?_)
  by_cases hζ : ζ ∈ Metric.closedBall (0 : Rd d) ρ
  · rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ]
    have hsub := hF_err ζ hζ
    have htri : ‖F_noisy ζ‖ ≤
        ‖F_noisy ζ - 𝓕 (contrastExtND X η) ζ‖ + ‖𝓕 (contrastExtND X η) ζ‖ := by
      have : F_noisy ζ = (F_noisy ζ - 𝓕 (contrastExtND X η) ζ) + 𝓕 (contrastExtND X η) ζ := by ring
      conv_lhs => rw [this]
      exact norm_add_le _ _
    linarith
  · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ, norm_zero, zero_add]
    exact norm_nonneg _

/-- **Explicit Closed-Form Bandlimited `d`-Dim CGO Spatial Reconstruction Operator:**
returns `𝓕⁻(1_{‖ζ‖ ≤ ρ} F_noisy) ∈ L²(ℝᵈ)`. -/
def cgoBandlimitedReconND {d : ℕ} (ρ : ℝ) (F_noisy : Rd d → ℂ)
    (hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator F_noisy) 2
      (volume : Measure (Rd d))) : L2R d :=
  (𝓕⁻ (hmem.toLp ((Metric.closedBall (0 : Rd d) ρ).indicator F_noisy)) : L2R d)

/-- **Bandlimited Plancherel `L²(ℝᵈ)` Stability:**
`‖cgoBandlimitedReconND - P_{B_ρ} η_L2‖₂ ≤ √(unitBallVol d) · ε · ρ^{d/2}`. -/
theorem norm_cgoBandlimitedReconND_sub_spectralProj_le {d : ℕ} {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (η : LInfRd d X) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε) {F_noisy : Rd d → ℂ}
    (hF_meas : AEStronglyMeasurable F_noisy volume)
    (hF_err : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ, ‖F_noisy ζ - 𝓕 (contrastExtND X η) ζ‖ ≤ ε) :
    let hball := isClosed_closedBall (x := (0 : Rd d)) (ε := ρ) |>.measurableSet
    let η_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)
    let hmem := memLp_indicator_closedBall_of_sub_bound_ND hX hR hXsub η hρ hε hF_meas hF_err
    ‖cgoBandlimitedReconND ρ F_noisy hmem -
        spectralProj (Metric.closedBall (0 : Rd d) ρ) hball η_L2‖ ≤
      Real.sqrt (unitBallVol d) * ε * ρ ^ ((d : ℝ) / 2) := by
  dsimp only
  let B := Metric.closedBall (0 : Rd d) ρ
  have hball : MeasurableSet B := isClosed_closedBall.measurableSet
  let h1 := integrable_contrastExtND hX hR hXsub η
  let h2 := memLp_two_contrastExtND hX hR hXsub η
  let η_L2 : L2R d := h2.toLp (contrastExtND X η)
  let hmem := memLp_indicator_closedBall_of_sub_bound_ND hX hR hXsub η hρ hε hF_meas hF_err
  let u : L2R d := cgoBandlimitedReconND ρ F_noisy hmem - spectralProj B hball η_L2
  have hFu : (𝓕 u : L2R d) =
      hmem.toLp (B.indicator F_noisy) - spatialProj B hball (𝓕 η_L2 : L2R d) := by
    dsimp only [u, cgoBandlimitedReconND]
    change (Lp.fourierTransformₗᵢ (Rd d) ℂ)
        ((Lp.fourierTransformₗᵢ (Rd d) ℂ).symm (hmem.toLp (B.indicator F_noisy)) -
          spectralProj B hball η_L2) = _
    rw [map_sub, (Lp.fourierTransformₗᵢ (Rd d) ℂ).apply_symm_apply]
    exact congrArg (hmem.toLp (B.indicator F_noisy) - ·) (fourier_spectralProj B hball η_L2)
  have hnorm_eq : ‖u‖ = ‖(𝓕 u : L2R d)‖ := ((Lp.fourierTransformₗᵢ (Rd d) ℂ).norm_map u).symm
  have hvol_pos : 0 < unitBallVol d := unitBallVol_pos d
  have hFu_sq : ‖(𝓕 u : L2R d)‖ ^ 2 ≤ ε ^ 2 * (unitBallVol d * ρ ^ d) := by
    rw [norm_sq_eq_integral_norm_sq_L2Rd]
    have hpt : ∀ᵐ ζ : Rd d ∂volume,
        ‖((𝓕 u : L2R d) : Rd d → ℂ) ζ‖ ^ 2 ≤ B.indicator (fun _ => ε ^ 2) ζ := by
      have hae_sub := Lp.coeFn_sub (hmem.toLp (B.indicator F_noisy))
        (spatialProj B hball (𝓕 η_L2 : L2R d))
      rw [← hFu] at hae_sub
      filter_upwards [hae_sub, hmem.coeFn_toLp, spatialProj_coeFn B hball (𝓕 η_L2 : L2R d),
        fourier_ae_eq_L2_Rd h1 h2] with ζ hsub hF_toLp hsp hFη
      rw [hsub, Pi.sub_apply, hF_toLp, hsp]
      by_cases hζ : ζ ∈ B
      · rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ, Set.indicator_of_mem hζ, ← hFη]
        exact pow_le_pow_left₀ (norm_nonneg _) (hF_err ζ hζ) 2
      · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ,
          sub_self, norm_zero, zero_pow two_ne_zero]
    have hdom_int : Integrable (B.indicator (fun _ : Rd d => ε ^ 2)) (volume : Measure (Rd d)) := by
      have hfin : volume B < ⊤ := by
        rw [volume_closedBall_Rd d 0 hρ.le]; exact ENNReal.ofReal_lt_top
      exact (integrableOn_const (hs := hfin.ne) (hC := eNorm_ne_top)).integrable_indicator hball
    have hlhs_int : Integrable (fun ζ : Rd d => ‖((𝓕 u : L2R d) : Rd d → ℂ) ζ‖ ^ 2) volume :=
      (Lp.memLp (𝓕 u : L2R d)).norm.integrable_sq
    calc ∫ ζ : Rd d, ‖((𝓕 u : L2R d) : Rd d → ℂ) ζ‖ ^ 2
        ≤ ∫ ζ : Rd d, B.indicator (fun _ : Rd d => ε ^ 2) ζ :=
          integral_mono_ae hlhs_int hdom_int hpt
      _ = (volume B).toReal * ε ^ 2 := by
          rw [integral_indicator_const _ hball, smul_eq_mul, Measure.real]
      _ = ε ^ 2 * (unitBallVol d * ρ ^ d) := by
          rw [volume_closedBall_Rd d 0 hρ.le, ENNReal.toReal_ofReal (by positivity), mul_comm]
  have hrhs_nn : 0 ≤ Real.sqrt (unitBallVol d) * ε * ρ ^ ((d : ℝ) / 2) := by positivity
  have hrhs_sq : (Real.sqrt (unitBallVol d) * ε * ρ ^ ((d : ℝ) / 2)) ^ 2 =
      ε ^ 2 * (unitBallVol d * ρ ^ d) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hvol_pos.le,
      ← Real.rpow_natCast (ρ ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hρ.le]
    have hexp : ((d : ℝ) / 2) * (2 : ℕ) = (d : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
    ring
  rw [hnorm_eq]
  have hsq : ‖(𝓕 u : L2R d)‖ ^ 2 ≤ (Real.sqrt (unitBallVol d) * ε * ρ ^ ((d : ℝ) / 2)) ^ 2 := by
    rw [hrhs_sq]; exact hFu_sq
  nlinarith [norm_nonneg (𝓕 u : L2R d), hrhs_nn]

/-- **Sobolev `H^α(ℝᵈ)` High-Frequency Tail Bound** (`≤ S_H / ρ^α`) for any dimension `d : ℕ`. -/
theorem norm_sub_spectralProj_closedBall_le_of_sobolev_ND {d : ℕ} {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (η : LInfRd d X) {α S_H ρ : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hρ : 0 < ρ)
    (hsob_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    let hball := isClosed_closedBall (x := (0 : Rd d)) (ε := ρ) |>.measurableSet
    let η_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)
    ‖η_L2 - spectralProj (Metric.closedBall (0 : Rd d) ρ) hball η_L2‖ ≤ S_H / ρ ^ α := by
  dsimp only
  let B := Metric.closedBall (0 : Rd d) ρ
  have hball : MeasurableSet B := isClosed_closedBall.measurableSet
  let h1 := integrable_contrastExtND hX hR hXsub η
  let h2 := memLp_two_contrastExtND hX hR hXsub η
  let η_L2 : L2R d := h2.toLp (contrastExtND X η)
  let tail : L2R d := η_L2 - spectralProj B hball η_L2
  have hFtail : (𝓕 tail : L2R d) = (𝓕 η_L2 : L2R d) - spatialProj B hball (𝓕 η_L2 : L2R d) := by
    dsimp only [tail]
    change (Lp.fourierTransformₗᵢ (Rd d) ℂ) (η_L2 - spectralProj B hball η_L2) = _
    rw [map_sub]
    exact congrArg ((𝓕 η_L2 : L2R d) - ·) (fourier_spectralProj B hball η_L2)
  have hnorm_eq : ‖tail‖ = ‖(𝓕 tail : L2R d)‖ :=
    ((Lp.fourierTransformₗᵢ (Rd d) ℂ).norm_map tail).symm
  have htail_sq : ‖(𝓕 tail : L2R d)‖ ^ 2 ≤ (S_H / ρ ^ α) ^ 2 := by
    rw [norm_sq_eq_integral_norm_sq_L2Rd]
    have hpt : ∀ᵐ ζ : Rd d ∂volume,
        ‖((𝓕 tail : L2R d) : Rd d → ℂ) ζ‖ ^ 2 ≤
          ρ ^ (-(2 * α)) * (‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) := by
      have hae_sub := Lp.coeFn_sub (𝓕 η_L2 : L2R d) (spatialProj B hball (𝓕 η_L2 : L2R d))
      rw [← hFtail] at hae_sub
      filter_upwards [hae_sub, spatialProj_coeFn B hball (𝓕 η_L2 : L2R d),
        fourier_ae_eq_L2_Rd h1 h2] with ζ hsub hsp hFη
      rw [hsub, Pi.sub_apply, hsp]
      by_cases hζ : ζ ∈ B
      · rw [Set.indicator_of_mem hζ, sub_self, norm_zero, zero_pow two_ne_zero]; positivity
      · rw [Set.indicator_of_notMem hζ, sub_zero, ← hFη]
        have hgt : ρ < ‖ζ‖ := by
          have : ¬dist ζ (0 : Rd d) ≤ ρ := by simpa [B, Metric.mem_closedBall] using hζ
          rw [dist_zero_right] at this
          linarith
        have hpow_ge : ρ ^ (2 * α) ≤ ‖ζ‖ ^ (2 * α) :=
          Real.rpow_le_rpow hρ.le hgt.le (by positivity)
        have hmul_one : ρ ^ (-(2 * α)) * ρ ^ (2 * α) = 1 := by
          rw [← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero]
        calc ‖𝓕 (contrastExtND X η) ζ‖ ^ 2
            = (ρ ^ (-(2 * α)) * ρ ^ (2 * α)) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 := by
              rw [hmul_one, one_mul]
          _ ≤ (ρ ^ (-(2 * α)) * ‖ζ‖ ^ (2 * α)) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 := by gcongr
          _ = ρ ^ (-(2 * α)) * (‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) := by ring
    have hlhs_int : Integrable (fun ζ : Rd d => ‖((𝓕 tail : L2R d) : Rd d → ℂ) ζ‖ ^ 2) volume :=
      (Lp.memLp (𝓕 tail : L2R d)).norm.integrable_sq
    calc ∫ ζ : Rd d, ‖((𝓕 tail : L2R d) : Rd d → ℂ) ζ‖ ^ 2
        ≤ ∫ ζ : Rd d, ρ ^ (-(2 * α)) * (‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) :=
          integral_mono_ae hlhs_int (hsob_int.const_mul _) hpt
      _ = ρ ^ (-(2 * α)) * ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 :=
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
  nlinarith [norm_nonneg (𝓕 tail : L2R d), hrhs_nn]

/-- Optimal `d`-dimensional spectral-cutoff balancing identity: with `ρ = ε^{-(2 / (2α + d))}`,
`A ε ρ^{d/2} + B / ρ^α = (A + B) ε^{2α / (2α + d)}`. -/
theorem optimal_cutoff_balance_ND (d : ℕ) {A B α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    let ρ := ε ^ (-(2 / (2 * α + (d : ℝ))))
    A * ε * ρ ^ ((d : ℝ) / 2) + B / ρ ^ α = (A + B) * ε ^ (2 * α / (2 * α + (d : ℝ))) := by
  dsimp only
  have hden : (2 * α + (d : ℝ)) ≠ 0 := by positivity
  have h1 : ε * (ε ^ (-(2 / (2 * α + (d : ℝ))))) ^ ((d : ℝ) / 2) =
      ε ^ (2 * α / (2 * α + (d : ℝ))) := by
    rw [← Real.rpow_mul hε.le]
    conv_lhs => arg 1; rw [← Real.rpow_one ε]
    rw [← Real.rpow_add hε]
    congr 1
    field_simp [hden]
    ring
  have h2 : (ε ^ (-(2 / (2 * α + (d : ℝ))))) ^ α = (ε ^ (2 * α / (2 * α + (d : ℝ))))⁻¹ := by
    rw [← Real.rpow_mul hε.le, ← Real.rpow_neg hε.le]
    congr 1
    field_simp [hden]
  rw [mul_assoc A, h1, h2, div_inv_eq_mul]
  ring

/-- **Global Arbitrary-Contrast Direct-Noise `L²(ℝᵈ)` Hölder Stability (`O(δ^{2α/(2α+d)})`,
`d ≥ 3`):** zero Born smallness restriction on `M ≥ 0`! -/
theorem noisy_cgo_direct_L2_holder_stability_ND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {k : ℝ} (hk : k ≠ 0) {M α S_H : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H)
    {η : LInfRd d X} (hη : ‖η‖ ≤ M) {L : ℝ} (hRL : 2 * R < L) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hsob_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {T_tilde : Rd d → ℂ} (hT_meas : AEStronglyMeasurable T_tilde volume)
    (hnoise : ∀ ζ ∈ Metric.closedBall (0 : Rd d) (δ ^ (-(2 / (2 * α + (d : ℝ))))),
      ‖T_tilde ((2 * Real.pi) • ζ) -
        cgoScatteringTransformTruncND hd (directTruncOrder δ) hX hR hXsub k η
          ((2 * Real.pi) • ζ) (directNoiseSchedule L k M δ) hRL‖ ≤ δ) :
    let ρ := δ ^ (-(2 / (2 * α + (d : ℝ))))
    let F_noisy : Rd d → ℂ := fun ζ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
    let η_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)
    ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator F_noisy) 2
        (volume : Measure (Rd d)),
      ‖cgoBandlimitedReconND ρ F_noisy hmem - η_L2‖ ≤
        (Real.sqrt (unitBallVol d) * ((k ^ 2)⁻¹ + L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) + S_H) *
          δ ^ (2 * α / (2 * α + (d : ℝ))) := by
  dsimp only
  let ρ : ℝ := δ ^ (-(2 / (2 * α + (d : ℝ))))
  let F_noisy : Rd d → ℂ := fun ζ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
  let C_F : ℝ := (k ^ 2)⁻¹ + L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi
  let ε : ℝ := C_F * δ
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hδ0 _
  have hL : 0 < L := by linarith
  have hC_F_nn : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hε : 0 ≤ ε := mul_nonneg hC_F_nn hδ0.le
  have hF_meas : AEStronglyMeasurable F_noisy volume :=
    aestronglyMeasurable_const.mul
      (hT_meas.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul (volume : Measure (Rd d)) (by positivity)))
  have hF_err : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ,
      ‖F_noisy ζ - 𝓕 (contrastExtND X η) ζ‖ ≤ ε := by
    intro ζ hζ
    have h1 := (noisy_cgo_direct_fourier_linear_stability_ND hd hX hR hXsub hk hM hη
      ((2 * Real.pi) • ζ) hRL hδ0 hδ1 (hnoise ζ hζ)).1
    have hcancel : (2 * Real.pi)⁻¹ • (2 * Real.pi) • ζ = ζ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    simpa only [hcancel] using h1
  let hmem := memLp_indicator_closedBall_of_sub_bound_ND hX hR hXsub η hρ hε hF_meas hF_err
  refine ⟨hmem, ?_⟩
  let hball := isClosed_closedBall (x := (0 : Rd d)) (ε := ρ) |>.measurableSet
  let η_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)
  let Pη : L2R d := spectralProj (Metric.closedBall (0 : Rd d) ρ) hball η_L2
  have hsplit : cgoBandlimitedReconND ρ F_noisy hmem - η_L2 =
      (cgoBandlimitedReconND ρ F_noisy hmem - Pη) - (η_L2 - Pη) := by abel
  rw [hsplit]
  have hband := norm_cgoBandlimitedReconND_sub_spectralProj_le hX hR hXsub η hρ hε hF_meas hF_err
  have htail := norm_sub_spectralProj_closedBall_le_of_sobolev_ND hX hR hXsub η hα hSH hρ
    hsob_int hsob_le
  have hbal := optimal_cutoff_balance_ND d (A := Real.sqrt (unitBallVol d) * C_F) (B := S_H)
    hα hδ0
  calc ‖(cgoBandlimitedReconND ρ F_noisy hmem - Pη) - (η_L2 - Pη)‖
      ≤ ‖cgoBandlimitedReconND ρ F_noisy hmem - Pη‖ + ‖η_L2 - Pη‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (unitBallVol d) * ε * ρ ^ ((d : ℝ) / 2) + S_H / ρ ^ α :=
        add_le_add hband htail
    _ = Real.sqrt (unitBallVol d) * C_F * δ * ρ ^ ((d : ℝ) / 2) + S_H / ρ ^ α := by
        dsimp only [ε]; ring
    _ = (Real.sqrt (unitBallVol d) * C_F + S_H) * δ ^ (2 * α / (2 * α + (d : ℝ))) := hbal

/-- **Global Arbitrary-Contrast Alessandrini–Novikov Logarithmic `L²(ℝᵈ)` Spatial Stability
(`O((log(1/δ))^{-(2α/(2α+d))})`, ALL `d ≥ 3`):**
For EVERY dimension `d ≥ 3`, EVERY contrast bound `M ≥ 0` (**zero Born smallness!**), EVERY
Sobolev order `α > 0`, and EVERY exterior noise amplification `c > 0`, achieves the exact
`d`-dimensional Alessandrini–Novikov logarithmic rate at double-logarithmic depth
`O(log log(1/δ))`. -/
theorem noisy_cgo_alessandrini_L2_log_stability_ND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {k : ℝ} (hk : k ≠ 0) {M α S_H : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H)
    {η : LInfRd d X} (hη : ‖η‖ ≤ M) {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ_le : δ ≤ alessandriniThreshold L k M c R)
    (hsob_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {T_tilde : Rd d → ℂ} (hT_meas : AEStronglyMeasurable T_tilde volume)
    (hnoise : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ((Real.log (1 / δ)) ^ (2 / (2 * α + (d : ℝ)))),
      ‖T_tilde ((2 * Real.pi) • ζ) -
        cgoScatteringTransformTruncND hd (alessandriniTruncOrder δ) hX hR hXsub k η
          ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ) hRL‖ ≤
        δ * Real.exp (c * R * alessandriniSchedule c R δ)) :
    let ρ := (Real.log (1 / δ)) ^ (2 / (2 * α + (d : ℝ)))
    let F_noisy : Rd d → ℂ := fun ζ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
    let η_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)
    ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator F_noisy) 2
        (volume : Measure (Rd d)),
      ‖cgoBandlimitedReconND ρ F_noisy hmem - η_L2‖ ≤
        (Real.sqrt (unitBallVol d) *
          (2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) + S_H) *
          (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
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
  let ρ : ℝ := (Real.log (1 / δ)) ^ (2 / (2 * α + (d : ℝ)))
  have hρ_eq : ρ = ε₀ ^ (-(2 / (2 * α + (d : ℝ)))) := by
    dsimp only [ρ, ε₀]
    rw [Real.inv_rpow hlog_pos.le, Real.rpow_neg hlog_pos.le, inv_inv]
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hlog_pos _
  let F_noisy : Rd d → ℂ := fun ζ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
  let C_F : ℝ := 2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi
  let ε : ℝ := C_F * ε₀
  have hC_F_nn : 0 ≤ C_F := by dsimp only [C_F]; positivity
  have hε : 0 ≤ ε := mul_nonneg hC_F_nn hε₀.le
  have hF_meas : AEStronglyMeasurable F_noisy volume :=
    aestronglyMeasurable_const.mul
      (hT_meas.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul (volume : Measure (Rd d)) (by positivity)))
  have hF_err : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ,
      ‖F_noisy ζ - 𝓕 (contrastExtND X η) ζ‖ ≤ ε := by
    intro ζ hζ
    have h1 := (noisy_cgo_alessandrini_fourier_stability_ND hd hX hR hXsub hk hM hη
      ((2 * Real.pi) • ζ) hRL hc hδ0 hδ_le (hnoise ζ hζ)).1
    have hcancel : (2 * Real.pi)⁻¹ • (2 * Real.pi) • ζ = ζ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    simpa only [hcancel] using h1
  let hmem := memLp_indicator_closedBall_of_sub_bound_ND hX hR hXsub η hρ hε hF_meas hF_err
  refine ⟨hmem, ?_⟩
  let hball := isClosed_closedBall (x := (0 : Rd d)) (ε := ρ) |>.measurableSet
  let η_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)
  let Pη : L2R d := spectralProj (Metric.closedBall (0 : Rd d) ρ) hball η_L2
  have hsplit : cgoBandlimitedReconND ρ F_noisy hmem - η_L2 =
      (cgoBandlimitedReconND ρ F_noisy hmem - Pη) - (η_L2 - Pη) := by abel
  rw [hsplit]
  have hband := norm_cgoBandlimitedReconND_sub_spectralProj_le hX hR hXsub η hρ hε hF_meas hF_err
  have htail := norm_sub_spectralProj_closedBall_le_of_sobolev_ND hX hR hXsub η hα hSH hρ
    hsob_int hsob_le
  have hbal := optimal_cutoff_balance_ND d (A := Real.sqrt (unitBallVol d) * C_F) (B := S_H)
    hα hε₀
  have hpow_eq : ε₀ ^ (2 * α / (2 * α + (d : ℝ))) =
      (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    dsimp only [ε₀]
    rw [Real.inv_rpow hlog_pos.le, Real.rpow_neg hlog_pos.le]
  calc ‖(cgoBandlimitedReconND ρ F_noisy hmem - Pη) - (η_L2 - Pη)‖
      ≤ ‖cgoBandlimitedReconND ρ F_noisy hmem - Pη‖ + ‖η_L2 - Pη‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (unitBallVol d) * ε * ρ ^ ((d : ℝ) / 2) + S_H / ρ ^ α :=
        add_le_add hband htail
    _ = Real.sqrt (unitBallVol d) * C_F * ε₀ *
          (ε₀ ^ (-(2 / (2 * α + (d : ℝ))))) ^ ((d : ℝ) / 2) +
          S_H / (ε₀ ^ (-(2 / (2 * α + (d : ℝ))))) ^ α := by
        rw [← hρ_eq]; dsimp only [ε]; ring
    _ = (Real.sqrt (unitBallVol d) * C_F + S_H) * ε₀ ^ (2 * α / (2 * α + (d : ℝ))) := hbal
    _ = (Real.sqrt (unitBallVol d) * C_F + S_H) *
          (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by rw [hpow_eq]

end NoisyStabilityND

/-! ### Section 5: Constructive smooth `C_c^∞(B_1 ⊂ ℝᵈ)` witness & Grand `d ≥ 3` Capstone -/

section SmoothWitnessAndGrandCapstoneND

private theorem integrable_rpow_mul_norm_sq_schwartz_ND {d : ℕ} (f : 𝓢(Rd d, ℂ)) {α : ℝ}
    (hα : 0 ≤ α) :
    Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖f ζ‖ ^ 2) (volume : Measure (Rd d)) := by
  let m : ℕ := Nat.ceil (2 * α)
  let C₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  have hC₀_nn : 0 ≤ C₀ := apply_nonneg _ _
  have hdom : Integrable (fun ζ : Rd d => C₀ * (‖f ζ‖ + ‖ζ‖ ^ m * ‖f ζ‖))
      (volume : Measure (Rd d)) := by
    have h0 : Integrable (fun ζ : Rd d => ‖f ζ‖) volume := by
      simpa using f.integrable_pow_mul volume 0
    have hm : Integrable (fun ζ : Rd d => ‖ζ‖ ^ m * ‖f ζ‖) volume := f.integrable_pow_mul volume m
    exact (h0.add hm).const_mul C₀
  have hmeas : AEStronglyMeasurable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖f ζ‖ ^ 2) volume :=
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

/-- **Constructive Smooth `C_c^∞(B_1 ⊂ ℝᵈ)` Arbitrary-Amplitude `H^α` Witness (`d ≥ 3`):**
For EVERY dimension `d ≥ 3`, EVERY `k ≠ 0`, EVERY arbitrarily large contrast norm bound `B > 0`,
and EVERY Sobolev smoothness order `α > 0`, constructs an explicit smooth bump `η₀ ∈ L^∞(B_1)`
with `B < ‖η₀_L2‖`, finite `H^α(ℝᵈ)` Sobolev energy `≤ S_H²`, AND full Alessandrini
`O((log(1/δ))^{-(2α/(2α+d))})` `L²(ℝᵈ)` recovery under `δ exp(c s)` noise! -/
theorem exists_smooth_sobolev_alessandrini_witness_ND {d : ℕ} (hd : 3 ≤ d) {k : ℝ} (hk : k ≠ 0)
    {B α : ℝ} (hB : 0 < B) (hα : 0 < α) :
    let X : Set (Rd d) := Metric.closedBall (0 : Rd d) 1
    let hX : MeasurableSet X := isClosed_closedBall.measurableSet
    ∃ (η₀ : LInfRd d X) (S_H : ℝ), 0 ≤ S_H ∧
      B < ‖(memLp_two_contrastExtND hX zero_lt_one Subset.rfl η₀).toLp (contrastExtND X η₀)‖ ∧
      Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₀) ζ‖ ^ 2) volume ∧
      (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₀) ζ‖ ^ 2 ≤ S_H ^ 2) ∧
      (∀ {L c δ : ℝ} (hL : 2 < L), 0 < c → 0 < δ →
        δ ≤ alessandriniThreshold L k ‖η₀‖ c 1 →
        ∀ {T_tilde : Rd d → ℂ}, AEStronglyMeasurable T_tilde volume →
        (∀ ζ ∈ Metric.closedBall (0 : Rd d) ((Real.log (1 / δ)) ^ (2 / (2 * α + (d : ℝ)))),
          ‖T_tilde ((2 * Real.pi) • ζ) -
            cgoScatteringTransformTruncND hd (alessandriniTruncOrder δ) hX zero_lt_one Subset.rfl
              k η₀ ((2 * Real.pi) • ζ) (alessandriniSchedule c 1 δ)
              (by linarith : 2 * (1 : ℝ) < L)‖ ≤
            δ * Real.exp (c * 1 * alessandriniSchedule c 1 δ)) →
        let ρ := (Real.log (1 / δ)) ^ (2 / (2 * α + (d : ℝ)))
        let F_noisy : Rd d → ℂ := fun ζ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
        let η_L2 : L2R d :=
          (memLp_two_contrastExtND hX zero_lt_one Subset.rfl η₀).toLp (contrastExtND X η₀)
        ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator F_noisy) 2
            (volume : Measure (Rd d)),
          ‖cgoBandlimitedReconND ρ F_noisy hmem - η_L2‖ ≤
            (Real.sqrt (unitBallVol d) *
              (2 * (k ^ 2)⁻¹ + 2 * c * 1 * L ^ (d + 1) * k ^ 2 * ‖η₀‖ ^ 2 / Real.pi) + S_H) *
              (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + (d : ℝ))))) := by
  dsimp only
  let X : Set (Rd d) := Metric.closedBall (0 : Rd d) 1
  let hX : MeasurableSet X := isClosed_closedBall.measurableSet
  let bump : ContDiffBump (0 : Rd d) :=
    { rIn := 1 / 2
      rOut := 1
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hvol_pos : 0 < unitBallVol d * (1 / 2 : ℝ) ^ d :=
    mul_pos (unitBallVol_pos d) (by positivity)
  have hsqrt_pos : 0 < Real.sqrt (unitBallVol d * (1 / 2 : ℝ) ^ d) :=
    Real.sqrt_pos.mpr hvol_pos
  let A : ℝ := B / Real.sqrt (unitBallVol d * (1 / 2 : ℝ) ^ d) + 1
  have hA_pos : 0 < A := by positivity
  let fC : Rd d → ℂ := fun x => ((A * bump x : ℝ) : ℂ)
  have hfC_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) fC :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul bump.contDiff)
  have hfC_supp : HasCompactSupport fC :=
    (bump.hasCompactSupport.mul_left).comp_left (g := Complex.ofRealCLM) rfl
  let ψ : 𝓢(Rd d, ℂ) := hfC_supp.toSchwartzMap hfC_contDiff
  have hfC_zero_compl : ∀ x : Rd d, x ∉ X → fC x = 0 := fun x hx => by
    have hnot_ball : x ∉ Metric.ball (0 : Rd d) bump.rOut := fun hb =>
      hx (Metric.ball_subset_closedBall hb)
    have hnot_supp : x ∉ Function.support bump := by rwa [bump.support_eq]
    have hb0 : bump x = 0 := Function.notMem_support.mp hnot_supp
    simp [fC, hb0]
  have hfC_memInf : MemLp fC ∞ ((volume : Measure (Rd d)).restrict X) := by
    refine memLp_top_of_bound hfC_contDiff.continuous.aestronglyMeasurable A
      (Eventually.of_forall fun x => ?_)
    dsimp only [fC]
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hA_pos.le bump.nonneg)]
    calc A * bump x ≤ A * 1 := mul_le_mul_of_nonneg_left bump.le_one hA_pos.le
      _ = A := mul_one A
  let η₀ : LInfRd d X := hfC_memInf.toLp fC
  have hη₀_ext : contrastExtND X η₀ =ᵐ[volume] fC := by
    have hae := (ae_restrict_iff' hX).mp hfC_memInf.coeFn_toLp
    filter_upwards [hae] with x hx
    by_cases hxX : x ∈ X
    · rw [contrastExtND, Set.indicator_of_mem hxX, hx hxX]
    · rw [contrastExtND, Set.indicator_of_notMem hxX, hfC_zero_compl x hxX]
  have hF_eq : ∀ ζ : Rd d, 𝓕 (contrastExtND X η₀) ζ = (𝓕 ψ : 𝓢(Rd d, ℂ)) ζ := fun ζ => by
    change 𝓕 (contrastExtND X η₀) ζ = 𝓕 (ψ : Rd d → ℂ) ζ
    rw [Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae ?_
    filter_upwards [hη₀_ext] with x hx
    rw [hx]; rfl
  have hsob_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₀) ζ‖ ^ 2)
      volume := by
    refine (integrable_rpow_mul_norm_sq_schwartz_ND (𝓕 ψ) hα.le).congr
      (Eventually.of_forall fun ζ => ?_)
    dsimp only
    rw [hF_eq ζ]
  let S_H : ℝ := Real.sqrt (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₀) ζ‖ ^ 2)
  have hS_H_nn : 0 ≤ S_H := Real.sqrt_nonneg _
  have hsob_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₀) ζ‖ ^ 2 ≤ S_H ^ 2 := by
    rw [Real.sq_sqrt (integral_nonneg fun _ => by positivity)]
  have hnorm_ge : A * Real.sqrt (unitBallVol d * (1 / 2 : ℝ) ^ d) ≤
      ‖(memLp_two_contrastExtND hX zero_lt_one Subset.rfl η₀).toLp (contrastExtND X η₀)‖ := by
    let u : L2R d :=
      (memLp_two_contrastExtND hX zero_lt_one Subset.rfl η₀).toLp (contrastExtND X η₀)
    have hu_sq : (A * Real.sqrt (unitBallVol d * (1 / 2 : ℝ) ^ d)) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [norm_sq_eq_integral_norm_sq_L2Rd]
      let B_half := Metric.closedBall (0 : Rd d) (1 / 2)
      have hB_half : MeasurableSet B_half := isClosed_closedBall.measurableSet
      have hvol_half : volume B_half = ENNReal.ofReal (unitBallVol d * (1 / 2 : ℝ) ^ d) :=
        volume_closedBall_Rd d 0 (by norm_num)
      have hpt : ∀ᵐ x : Rd d ∂volume,
          B_half.indicator (fun _ : Rd d => A ^ 2) x ≤ ‖(u : Rd d → ℂ) x‖ ^ 2 := by
        filter_upwards [(memLp_two_contrastExtND hX zero_lt_one Subset.rfl η₀).coeFn_toLp,
          hη₀_ext] with x hx1 hx2
        rw [hx1, hx2]
        by_cases hx : x ∈ B_half
        · rw [Set.indicator_of_mem hx]
          have hb1 : bump x = 1 := bump.one_of_mem_closedBall hx
          simp [fC, hb1]
        · rw [Set.indicator_of_notMem hx]; positivity
      have hB_int : Integrable (B_half.indicator (fun _ : Rd d => A ^ 2)) volume := by
        have hfin : volume B_half < ⊤ := by rw [hvol_half]; exact ENNReal.ofReal_lt_top
        exact (integrableOn_const (hs := hfin.ne) (hC := eNorm_ne_top)).integrable_indicator hB_half
      have hu_int : Integrable (fun x : Rd d => ‖(u : Rd d → ℂ) x‖ ^ 2) volume :=
        (Lp.memLp u).norm.integrable_sq
      calc (A * Real.sqrt (unitBallVol d * (1 / 2 : ℝ) ^ d)) ^ 2
          = (volume B_half).toReal * A ^ 2 := by
            rw [hvol_half, ENNReal.toReal_ofReal hvol_pos.le, mul_pow,
              Real.sq_sqrt hvol_pos.le, mul_comm]
        _ = ∫ x : Rd d, B_half.indicator (fun _ : Rd d => A ^ 2) x := by
            rw [integral_indicator_const _ hB_half, smul_eq_mul, Measure.real]
        _ ≤ ∫ x : Rd d, ‖(u : Rd d → ℂ) x‖ ^ 2 := integral_mono_ae hB_int hu_int hpt
    nlinarith [norm_nonneg u, mul_nonneg hA_pos.le hsqrt_pos.le]
  have hB_lt : B <
      ‖(memLp_two_contrastExtND hX zero_lt_one Subset.rfl η₀).toLp (contrastExtND X η₀)‖ := by
    have hA_gt : B < A * Real.sqrt (unitBallVol d * (1 / 2 : ℝ) ^ d) := by
      dsimp only [A]
      rw [add_mul, div_mul_cancel₀ _ hsqrt_pos.ne', one_mul]
      linarith
    exact hA_gt.trans_le hnorm_ge
  refine ⟨η₀, S_H, hS_H_nn, hB_lt, hsob_int, hsob_le, ?_⟩
  intro L c δ hL hc hδ0 hδ_le T_tilde hT_meas hnoise
  exact noisy_cgo_alessandrini_L2_log_stability_ND hd hX zero_lt_one Subset.rfl hk
    (norm_nonneg η₀) hα hS_H_nn le_rfl (by linarith : 2 * (1 : ℝ) < L) hc hδ0 hδ_le
    hsob_int hsob_le hT_meas hnoise

/-- **Grand Higher-Dimensional Capstone — Arbitrary-Contrast `d ≥ 3` Faddeev–Hähner CGO
Inversion, Sylvester–Uhlmann Global Uniqueness, & Alessandrini–Novikov Stability:**
Simultaneously certifies for **EVERY** dimension `d ≥ 3`, EVERY nonzero wavenumber `k ≠ 0`, EVERY
arbitrarily large contrast bound `M ≥ 0` (**zero Born smallness!**), and EVERY Sobolev order
`α > 0`:
1. Classical `d`-dimensional Helmholtz PDE `(Δ + k²) e^{i ζ_j · x} = 0` everywhere on `ℝᵈ`;
2. Exact `O(s⁻¹)` closed-form arbitrary-contrast Fourier recovery & global `d`-dim Sylvester–
   Uhlmann uniqueness across all of `L^∞(X)`;
3. Direct-noise `O(δ)` Fourier stability & Alessandrini `O((log(1/δ))⁻¹)` Fourier stability under
   exponentially-amplified `exp(c R s)` exterior noise at double-logarithmic depth;
4. Constructive smooth `C_c^∞(B_1 ⊂ ℝᵈ)` arbitrary-amplitude `H^α(ℝᵈ)` witness achieving exact
   Alessandrini `O((log(1/δ))^{-(2α/(2α+d))})` `L²(ℝᵈ)` spatial stability. -/
theorem faddeev_cgo_ND_grand_capstone {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0)
    {M B α : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hα : 0 < α) {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c) :
    -- (1) Classical d-dim Helmholtz PDE for both CGO plane waves
    (∀ (ξ : Rd d) (s : ℝ) (x : Rd d),
      Δ (cgoPlaneWaveND (cgoVec1ND hd ξ k s)) x +
        (k : ℂ) ^ 2 * cgoPlaneWaveND (cgoVec1ND hd ξ k s) x = 0 ∧
      Δ (cgoPlaneWaveND (cgoVec2ND hd ξ k s)) x +
        (k : ℂ) ^ 2 * cgoPlaneWaveND (cgoVec2ND hd ξ k s) x = 0) ∧
    -- (2) Arbitrary-contrast closed-form Fourier recovery & global Sylvester–Uhlmann uniqueness
    (∀ η : LInfRd d X, ∀ ξ : Rd d, Tendsto (fun s : ℝ =>
        ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL)
      atTop (𝓝 (𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ)))) ∧
    (∀ η₁ η₂ : LInfRd d X,
      (∀ ξ : Rd d, ∀ᶠ s in atTop,
        cgoScatteringTransformND hd hX hR hXsub k η₁ ξ s hRL =
          cgoScatteringTransformND hd hX hR hXsub k η₂ ξ s hRL) → η₁ = η₂) ∧
    -- (3) Alessandrini O((log(1/δ))⁻¹) Fourier stability under exp(c R s) noise
    (∀ (η : LInfRd d X), ‖η‖ ≤ M → ∀ (ξ : Rd d) {δ : ℝ}, 0 < δ →
      δ ≤ alessandriniThreshold L k M c R →
      ∀ {T_tilde : ℂ},
        ‖T_tilde - cgoScatteringTransformTruncND hd (alessandriniTruncOrder δ) hX hR hXsub k η ξ
            (alessandriniSchedule c R δ) hRL‖ ≤
          δ * Real.exp (c * R * alessandriniSchedule c R δ) →
        ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde - 𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
          (2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) *
            (Real.log (1 / δ))⁻¹) ∧
    -- (4) Constructive smooth C_c^∞(B_1 ⊂ ℝᵈ) arbitrary-amplitude H^α witness
    (let X₁ : Set (Rd d) := Metric.closedBall (0 : Rd d) 1
      let hX₁ : MeasurableSet X₁ := isClosed_closedBall.measurableSet
      ∃ (η₀ : LInfRd d X₁) (S_H : ℝ), 0 ≤ S_H ∧
        B < ‖(memLp_two_contrastExtND hX₁ zero_lt_one Subset.rfl η₀).toLp
            (contrastExtND X₁ η₀)‖ ∧
        Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X₁ η₀) ζ‖ ^ 2) volume ∧
        (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X₁ η₀) ζ‖ ^ 2 ≤ S_H ^ 2)) := by
  refine ⟨fun ξ s x => ⟨helmholtz_cgoPlaneWaveND_cgoVec1 hd ξ k s x,
      helmholtz_cgoPlaneWaveND_cgoVec2 hd ξ k s x⟩,
    fun η ξ => tendsto_cgoScatteringTransformND_eq_fourier hd hX hR hXsub hk η ξ hRL,
    fun η₁ η₂ hdata => sylvester_uhlmann_global_uniqueness_ND hd hX hR hXsub hk hRL hdata,
    fun η hη ξ {δ} hδ0 hδle {T_tilde} hnoise =>
      (noisy_cgo_alessandrini_fourier_stability_ND hd hX hR hXsub hk hM hη ξ hRL hc hδ0 hδle
        hnoise).1, ?_⟩
  obtain ⟨η₀, S_H, hSH, hB_lt, hint, hsob, -⟩ :=
    exists_smooth_sobolev_alessandrini_witness_ND hd hk hB hα
  exact ⟨η₀, S_H, hSH, hB_lt, hint, hsob⟩

end SmoothWitnessAndGrandCapstoneND

end MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
