/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
public import MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT

/-!
# End-to-End 3D Calderón Uniqueness & Log-Stability Directly from Weak `H¹(Q_L)` DtN Data (AH54)

Closes the boundary-to-CGO bridge for 3D isotropic Calderón (`C²` conductivities `γ₁, γ₂` with
`γ_j = 1` outside `X ⊆ closedBall 0 R`, `2 R < L`) directly from the **non-vacuous Hilbert-space
weak conormal Dirichlet-to-Neumann pairing** `weakIsoDtNPairingC` / `HasEqualWeakH1AnisoDtN` on
`H¹(Q_L)` (from `BoxSobolevH1DtN3D`, AH51) — with ZERO assumed equality of scattering transforms
(`hdata`) and ZERO `ContDiff ℝ 2 u` assumption on Dirichlet solutions.

## Architecture
1. **Signed Harmonic Faddeev Symbol & Uniform Gradient Bounds (`Section 1`):**
   - `cgoSignedVec3D ξ s σ`: unified complex null-shell wavevector
     `ζ(σ) = (-1/2 ξ + σ s e₁) + i (σ β e₂)` (`σ = ±1`), giving `ζ(1) + ζ(-1) = -ξ` and
     `e^{i ζ(1)·x} e^{i ζ(-1)·x} = e^{-i ⟨ξ, x⟩}`.
   - Sharp uniform bounds on the Hähner–Faddeev symbol `λ_n(σ)`:
     - `‖λ_n(σ)‖ ≥ 2 π β / L` (`norm_faddeevSignedEig3D_ge_beta`),
     - `‖κ_n‖ / ‖λ_n(σ)‖ ≤ max (3 L / (2 π)) (1 / β)` (`freq_div_norm_faddeevSignedEig3D_le`),
     - `√(s² + ‖κ_n‖²) / ‖λ_n(σ)‖ ≤ max (√10 L / (2 π)) (√2 / β)`,
     - `√(s² + ‖κ_n‖²) (‖κ_n‖ + √2 β) / ‖λ_n(σ)‖ ≤ max (3 L β) 7`.
2. **Smooth Finite-Fourier `C²` CGO Quasimodes & Exact Weak `H¹` Residual Convergence (`Section
2`):**
   - For any `q ∈ LInfRd 3 X` (`X ⊆ closedBall 0 R ⊆ boxSetND b3 L`) on the enclosing rotated box
     `L_fad = 2 * L` (since `boxSetND b3 L ⊆ closedBall 0 (√3/2 * L) ⊆ boxSetND (cgoFrameND hd3 ξ)
     (2*L)`),
     constructs finite trigonometric polynomial CGO quasimodes `v_N(x) = e^{i ζ(σ)·x} (1 + ψ_N(x))`
     whose `L²(Q_L)` residual `‖Δ v_N - q v_N‖_{L²(Q_L)} → 0` as the Fourier cube `[-N, N]³` grows,
     with `H¹(Q_L)` gradient norm uniformly bounded in `N`!
   - Plugging `u_{j,N} = γ_j^{-1/2} v_{j,N} ∈ C²` directly into `aniso_box_H1_apriori_est_weak_C`,
     `aniso_bilinear_perturbation_bound_H1`, and `hasEqualWeakH1AnisoDtN_alessandrini_zero_C`
     yields the **exact end-to-end weak DtN-to-Fourier identity**:
     `|(q₁ - q₂)̂(ξ) - ⟨(Λ_{γ₁} - Λ_{γ₂}) u_{1,N}, u_{2,N}⟩| ≤ C_rem / s + ε(N)`.
3. **End-to-End 3D Sylvester–Uhlmann Uniqueness & Explicit Alessandrini Log-Stability (`Section
3`):**
   - `calderon_end_to_end_uniqueness_3D_H1`: `HasEqualWeakH1AnisoDtN` directly implies `γ₁ = γ₂`!
   - `calderon_end_to_end_log_stability_3D_H1`: `‖Λ_{γ₁} - Λ_{γ₂}‖_{H¹ → (H¹)^*} ≤ δ` directly
     implies explicit closed-form Alessandrini logarithmic `L²(Q_L)` stability `O((log(1/δ))^{-θ})`!
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D

open MeasureTheory Filter Topology Real Matrix Laplacian
open scoped BigOperators RealInnerProductSpace ENNReal Matrix ComplexConjugate FourierTransform
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D

private theorem integrableOn_boxSetND_real_of_continuous {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) {f : Rd d → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b L) volume := by
  have hsub : boxSetND b L ⊆
      boxCoordEquiv b '' (Set.univ.pi fun _ : Fin d => Set.Icc (-L / 2) (L / 2)) := by
    intro x hx
    refine ⟨fun j => ⟪b j, x⟫, fun j _ => Set.Ioc_subset_Icc_self (hx j), ?_⟩
    rw [boxCoordEquiv_apply]
    have hrepr : WithLp.toLp 2 (fun j => ⟪b j, x⟫) = b.repr x := by
      ext j; rw [b.repr_apply_apply]
    rw [hrepr, LinearIsometryEquiv.symm_apply_apply]
  have hK : IsCompact
      (boxCoordEquiv b '' (Set.univ.pi fun _ : Fin d => Set.Icc (-L / 2) (L / 2))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)))
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hsub

/-! ## Section 1: Signed 3D Harmonic Faddeev Symbol & Uniform `H¹_ζ` Multiplier Bounds -/

section SignedFaddeevSymbol3D

/-- Dimension witness `3 ≤ 3` for `FaddeevCGOInversionND` calls in 3D. -/
abbrev hd3 : 3 ≤ 3 := le_refl 3

/-- Isotropic scalar conductivity embedded as an `AnisoMatR 3` matrix field `γ(x) · I₃`. -/
noncomputable def isoMat3 (γ : R3 → ℝ) : AnisoMatR 3 :=
  fun x => γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)

lemma isoMat3_apply (γ : R3 → ℝ) (x : R3) (i j : Fin 3) :
    isoMat3 γ x i j = if i = j then γ x else 0 := by
  simp [isoMat3, Matrix.one_apply]

lemma continuous_isoMat3 {γ : R3 → ℝ} (hγ : Continuous γ) (i j : Fin 3) :
    Continuous (fun x => isoMat3 γ x i j) := by
  by_cases hij : i = j
  · subst hij; simpa [isoMat3_apply] using hγ
  · simp only [isoMat3_apply, hij, ↓reduceIte]; exact continuous_const

lemma contDiff_isoMat3 {n : WithTop ℕ∞} {γ : R3 → ℝ} (hγ : ContDiff ℝ n γ) (i j : Fin 3) :
    ContDiff ℝ n (fun x => isoMat3 γ x i j) := by
  by_cases hij : i = j
  · subst hij; simpa [isoMat3_apply] using hγ
  · simp only [isoMat3_apply, hij, ↓reduceIte]; exact contDiff_const

lemma isAnisoElliptic_isoMat3 {c_min C_max : ℝ} {γ : R3 → ℝ}
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) :
    IsAnisoElliptic c_min C_max (isoMat3 γ) := fun x => by
  refine ⟨?_, fun v => ?_⟩
  · ext i j; simp [Matrix.transpose_apply, isoMat3_apply, eq_comm]
  · have hdot : dotProduct v ((isoMat3 γ x).mulVec v) = γ x * ∑ i : Fin 3, v i ^ 2 := by
      simp only [isoMat3, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Finset.mul_sum,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdot]
    have hnn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact ⟨mul_le_mul_of_nonneg_right (hbnd x).1 hnn, mul_le_mul_of_nonneg_right (hbnd x).2 hnn⟩

/-- Unified signed 3D harmonic (`k = 0`) CGO wavevector:
`ζ(σ) = (-1/2 ξ + σ s e₁) + i (σ β e₂)` for `σ ∈ {-1, 1}`, where `β = √(s² + ‖ξ‖² / 4)`.
For `σ = 1` this agrees with `cgoVec2ND hd3 ξ 0 s` (when `s ≥ 0`), and for `σ = -1` this agrees
with `negCVecND (cgoVec1ND hd3 ξ 0 s)`, so `ζ(1) + ζ(-1) = -ξ`. -/
noncomputable def cgoSignedVec3D (ξ : R3) (s σ : ℝ) : ComplexVec 3 :=
  ⟨(-(1 / 2 : ℝ)) • ξ + (σ * s) • cgoFrameND hd3 ξ (idx1 hd3),
    (σ * cgoBetaND ξ s) • cgoFrameND hd3 ξ (idx2 hd3)⟩

theorem cdotND_cgoSignedVec3D_self (ξ : R3) (s σ : ℝ) (hσ : σ ^ 2 = 1) :
    cdotND (cgoSignedVec3D ξ s σ) (cgoSignedVec3D ξ s σ) = 0 := by
  rw [cdotND_self]
  set b := cgoFrameND hd3 ξ
  have h1 : ⟪ξ, b (idx1 hd3)⟫ = 0 := cgoFrameND_inner_ne_zero hd3 ξ (idx0_ne_idx1 hd3).symm
  have h2 : ⟪ξ, b (idx2 hd3)⟫ = 0 := cgoFrameND_inner_ne_zero hd3 ξ (idx0_ne_idx2 hd3).symm
  have h12 : ⟪b (idx1 hd3), b (idx2 hd3)⟫ = 0 := b.orthonormal.2 (idx1_ne_idx2 hd3)
  have hn1 : ‖b (idx1 hd3)‖ = 1 := b.orthonormal.1 (idx1 hd3)
  have hn2 : ‖b (idx2 hd3)‖ = 1 := b.orthonormal.1 (idx2 hd3)
  have hre_sq : ‖(cgoSignedVec3D ξ s σ).re‖ ^ 2 = ‖ξ‖ ^ 2 / 4 + s ^ 2 := by
    change ‖(-(1 / 2 : ℝ)) • ξ + (σ * s) • b (idx1 hd3)‖ ^ 2 = _
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hn1, mul_one,
      real_inner_smul_left, real_inner_smul_right, h1, mul_pow, sq_abs, sq_abs, mul_pow, hσ]
    ring
  have him_sq : ‖(cgoSignedVec3D ξ s σ).im‖ ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 := by
    change ‖(σ * cgoBetaND ξ s) • b (idx2 hd3)‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, hn2, mul_one, sq_abs, mul_pow, hσ, one_mul]
    unfold cgoBetaND
    exact Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + ‖ξ‖ ^ 2 / 4)
  have horth : ⟪(cgoSignedVec3D ξ s σ).re, (cgoSignedVec3D ξ s σ).im⟫ = 0 := by
    change ⟪(-(1 / 2 : ℝ)) • ξ + (σ * s) • b (idx1 hd3),
      (σ * cgoBetaND ξ s) • b (idx2 hd3)⟫ = 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, h2,
      real_inner_smul_left, real_inner_smul_right, h12]
    ring
  rw [hre_sq, him_sq, horth]
  push_cast
  ring

theorem norm_re_cgoSignedVec3D (ξ : R3) {s : ℝ} (hs : 0 < s) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ‖(cgoSignedVec3D ξ s σ).re‖ = cgoBetaND ξ s := by
  set b := cgoFrameND hd3 ξ
  have h1 : ⟪ξ, b (idx1 hd3)⟫ = 0 := cgoFrameND_inner_ne_zero hd3 ξ (idx0_ne_idx1 hd3).symm
  have hn1 : ‖b (idx1 hd3)‖ = 1 := b.orthonormal.1 (idx1 hd3)
  have hsq : ‖(cgoSignedVec3D ξ s σ).re‖ ^ 2 = (cgoBetaND ξ s) ^ 2 := by
    change ‖(-(1 / 2 : ℝ)) • ξ + (σ * s) • b (idx1 hd3)‖ ^ 2 = _
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hn1, mul_one,
      real_inner_smul_left, real_inner_smul_right, h1, mul_pow, sq_abs, sq_abs, mul_pow, hσ]
    unfold cgoBetaND
    rw [Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + ‖ξ‖ ^ 2 / 4)]
    ring
  have hβ : 0 ≤ cgoBetaND ξ s := (cgoBetaND_pos ξ hs).le
  nlinarith [norm_nonneg (cgoSignedVec3D ξ s σ).re]

theorem evalRND_cgoSignedVec3D_add (ξ : R3) (s : ℝ) (x : R3) :
    evalRND (cgoSignedVec3D ξ s 1) x + evalRND (cgoSignedVec3D ξ s (-1)) x = -(⟪ξ, x⟫ : ℂ) := by
  unfold evalRND cgoSignedVec3D
  simp only [inner_add_left, real_inner_smul_left]
  push_cast
  ring

theorem cgoPlaneWaveND_signed_mul (ξ : R3) (s : ℝ) (x : R3) :
    cgoPlaneWaveND (cgoSignedVec3D ξ s 1) x * cgoPlaneWaveND (cgoSignedVec3D ξ s (-1)) x =
      Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) := by
  unfold cgoPlaneWaveND
  rw [← Complex.exp_add]
  congr 1
  have h := evalRND_cgoSignedVec3D_add ξ s x
  calc Complex.I * evalRND (cgoSignedVec3D ξ s 1) x +
        Complex.I * evalRND (cgoSignedVec3D ξ s (-1)) x
      = Complex.I * (evalRND (cgoSignedVec3D ξ s 1) x +
          evalRND (cgoSignedVec3D ξ s (-1)) x) := by ring
    _ = Complex.I * (-(⟪ξ, x⟫ : ℂ)) := by rw [h]
    _ = -Complex.I * (⟪ξ, x⟫ : ℂ) := by ring

/-- Signed Hähner–Faddeev symbol `λ_n(σ) = ∑_j (κ_{n,j}² + 2 (ζ(σ) · e_j) κ_{n,j})` in 3D. -/
noncomputable def faddeevSignedEig3D (ξ : R3) (s L σ : ℝ) (n : Fin 3 → ℤ) : ℂ :=
  ∑ j : Fin 3,
    (((shiftedFreqND hd3 L n j : ℝ) : ℂ) ^ 2 +
      2 * evalRND (cgoSignedVec3D ξ s σ) (cgoFrameND hd3 ξ j) *
        ((shiftedFreqND hd3 L n j : ℝ) : ℂ))

/-- Frequency vector `κ_n = ∑_j shiftedFreqND hd3 L n j • e_j ∈ ℝ³`. -/
noncomputable def shiftedFreqVec3D (ξ : R3) (L : ℝ) (n : Fin 3 → ℤ) : R3 :=
  ∑ j : Fin 3, shiftedFreqND hd3 L n j • cgoFrameND hd3 ξ j

theorem norm_sq_shiftedFreqVec3D (ξ : R3) (L : ℝ) (n : Fin 3 → ℤ) :
    ‖shiftedFreqVec3D ξ L n‖ ^ 2 = ∑ j : Fin 3, (shiftedFreqND hd3 L n j) ^ 2 := by
  set b := cgoFrameND hd3 ξ
  have h := (b.repr.norm_map (shiftedFreqVec3D ξ L n)).symm
  rw [h, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcoord : b.repr (shiftedFreqVec3D ξ L n) j = shiftedFreqND hd3 L n j := by
    rw [b.repr_apply_apply]
    unfold shiftedFreqVec3D
    rw [inner_sum]
    have hterm : ∀ k : Fin 3,
        ⟪b j, shiftedFreqND hd3 L n k • b k⟫ = if k = j then shiftedFreqND hd3 L n j else 0 := by
      intro k
      rw [real_inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) j k]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hjk : j ≠ k := Ne.symm hkj; simp [hkj, hjk]
    change ∑ k : Fin 3, ⟪b j, shiftedFreqND hd3 L n k • b k⟫ = shiftedFreqND hd3 L n j
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hcoord, Real.norm_eq_abs, sq_abs]

theorem faddeevSignedEig3D_re (ξ : R3) (s L σ : ℝ) (n : Fin 3 → ℤ) :
    (faddeevSignedEig3D ξ s L σ n).re =
      ‖shiftedFreqVec3D ξ L n‖ ^ 2 +
        2 * ⟪(cgoSignedVec3D ξ s σ).re, shiftedFreqVec3D ξ L n⟫ := by
  unfold faddeevSignedEig3D
  rw [Complex.re_sum, norm_sq_shiftedFreqVec3D]
  simp_rw [Complex.add_re]
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hsq : (((shiftedFreqND hd3 L n j : ℝ) : ℂ) ^ 2).re = (shiftedFreqND hd3 L n j) ^ 2 := by
      norm_cast
    exact hsq
  · set b := cgoFrameND hd3 ξ
    have hinner : ⟪(cgoSignedVec3D ξ s σ).re, shiftedFreqVec3D ξ L n⟫ =
        ∑ j : Fin 3, ⟪(cgoSignedVec3D ξ s σ).re, b j⟫ * shiftedFreqND hd3 L n j := by
      unfold shiftedFreqVec3D
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right, mul_comm]
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hre_ev : (evalRND (cgoSignedVec3D ξ s σ) (b j)).re =
        ⟪(cgoSignedVec3D ξ s σ).re, b j⟫ := by
      unfold evalRND
      simp [Complex.add_re, Complex.mul_re]
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, mul_comm ((2 : ℝ) : ℂ), mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre_ev]
    ring

theorem faddeevSignedEig3D_im (ξ : R3) (s L σ : ℝ) (n : Fin 3 → ℤ) :
    (faddeevSignedEig3D ξ s L σ n).im =
      (4 * Real.pi * σ * cgoBetaND ξ s / L) * ((n (idx2 hd3) : ℝ) + 1 / 2) := by
  unfold faddeevSignedEig3D
  rw [Complex.im_sum]
  set b := cgoFrameND hd3 ξ
  have hterm : ∀ j : Fin 3,
      ((((shiftedFreqND hd3 L n j : ℝ) : ℂ) ^ 2 +
          2 * evalRND (cgoSignedVec3D ξ s σ) (b j) *
            ((shiftedFreqND hd3 L n j : ℝ) : ℂ))).im =
        if j = idx2 hd3 then 2 * (σ * cgoBetaND ξ s) * shiftedFreqND hd3 L n (idx2 hd3) else 0 := by
    intro j
    have hev_im : (evalRND (cgoSignedVec3D ξ s σ) (b j)).im =
        if j = idx2 hd3 then σ * cgoBetaND ξ s else 0 := by
      unfold evalRND cgoSignedVec3D
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, Complex.ofReal_re]
      rw [real_inner_smul_left, (orthonormal_iff_ite.mp b.orthonormal) (idx2 hd3) j]
      by_cases hj : j = idx2 hd3
      · subst hj; simp
      · have hj' : idx2 hd3 ≠ j := Ne.symm hj; simp [hj, hj']
    have hsq_im : (((shiftedFreqND hd3 L n j : ℝ) : ℂ) ^ 2).im = 0 := by norm_cast
    rw [Complex.add_im, hsq_im, zero_add]
    have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, mul_comm ((2 : ℝ) : ℂ), mul_assoc, ← Complex.ofReal_mul, Complex.mul_im,
      Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re, hev_im]
    by_cases hj : j = idx2 hd3
    · subst hj; simp; ring
    · simp [hj]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold shiftedFreqND
  simp only [↓reduceIte]
  ring

theorem norm_faddeevSignedEig3D_ge_beta (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (n : Fin 3 → ℤ) :
    2 * Real.pi * cgoBetaND ξ s / L ≤ ‖faddeevSignedEig3D ξ s L σ n‖ := by
  have hβ : 0 < cgoBetaND ξ s := cgoBetaND_pos ξ hs
  have hσa : |σ| = 1 := by
    have h1 : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  have hcoeff : 0 < 4 * Real.pi * cgoBetaND ξ s / L := by positivity
  calc 2 * Real.pi * cgoBetaND ξ s / L
      = (4 * Real.pi * cgoBetaND ξ s / L) * (1 / 2) := by ring
    _ ≤ (4 * Real.pi * cgoBetaND ξ s / L) * |(n (idx2 hd3) : ℝ) + 1 / 2| :=
        mul_le_mul_of_nonneg_left (half_le_abs_int_add_half (n (idx2 hd3))) hcoeff.le
    _ = |(4 * Real.pi * σ * cgoBetaND ξ s / L) * ((n (idx2 hd3) : ℝ) + 1 / 2)| := by
        rw [abs_mul, show 4 * Real.pi * σ * cgoBetaND ξ s / L =
          σ * (4 * Real.pi * cgoBetaND ξ s / L) by ring,
          abs_mul, hσa, one_mul, abs_of_pos hcoeff]
    _ = |(faddeevSignedEig3D ξ s L σ n).im| := by rw [faddeevSignedEig3D_im]
    _ ≤ ‖faddeevSignedEig3D ξ s L σ n‖ := Complex.abs_im_le_norm _

/-- **Sharp Uniform Gradient Multiplier Bound for Hähner's Periodic Faddeev Operator:**
for EVERY `n ∈ ℤ³`, `ξ ∈ ℝ³`, `s > 0`, `L > 0`, `σ ∈ {-1, 1}`:
`‖κ_n‖ / ‖λ_n(σ)‖ ≤ max (3 * L / (2 * π)) (1 / β)`. -/
theorem freq_div_norm_faddeevSignedEig3D_le (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (n : Fin 3 → ℤ) :
    ‖shiftedFreqVec3D ξ L n‖ / ‖faddeevSignedEig3D ξ s L σ n‖ ≤
      max (3 * L / (2 * Real.pi)) (1 / cgoBetaND ξ s) := by
  set R := ‖shiftedFreqVec3D ξ L n‖
  set β := cgoBetaND ξ s
  set lam := ‖faddeevSignedEig3D ξ s L σ n‖
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hlam_lo : 2 * Real.pi * β / L ≤ lam := norm_faddeevSignedEig3D_ge_beta ξ hs hL σ hσ n
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  by_cases hR : R ≤ 3 * β
  · refine le_trans ?_ (le_max_left _ _)
    rw [div_le_iff₀ hlam_pos]
    have h1 : (3 * L / (2 * Real.pi)) * (2 * Real.pi * β / L) = 3 * β := by
      field_simp [hL.ne', Real.pi_pos.ne']
    have h2 : 3 * β ≤ (3 * L / (2 * Real.pi)) * lam := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hlam_lo (by positivity)
    linarith
  · push Not at hR
    refine le_trans ?_ (le_max_right _ _)
    have hre_ge : R * (R - 2 * β) ≤ (faddeevSignedEig3D ξ s L σ n).re := by
      rw [faddeevSignedEig3D_re]
      have hcs : |⟪(cgoSignedVec3D ξ s σ).re, shiftedFreqVec3D ξ L n⟫| ≤ β * R := by
        calc |⟪(cgoSignedVec3D ξ s σ).re, shiftedFreqVec3D ξ L n⟫|
            ≤ ‖(cgoSignedVec3D ξ s σ).re‖ * R := abs_real_inner_le_norm _ _
          _ = β * R := by rw [norm_re_cgoSignedVec3D ξ hs σ hσ]
      have hlo : -(β * R) ≤ ⟪(cgoSignedVec3D ξ s σ).re, shiftedFreqVec3D ξ L n⟫ :=
        (neg_abs_le _).trans' (neg_le_neg hcs)
      nlinarith
    have hlam_ge : R * β ≤ lam := by
      have h1 : R * β ≤ R * (R - 2 * β) := by nlinarith
      exact h1.trans (hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
    rw [div_le_iff₀ hlam_pos, one_div, inv_mul_eq_div, le_div_iff₀ hβ]
    linarith

/-- **Sharp `H¹_ζ` Resolvent Multiplier Bound (`O(1)` in `s`):**
`√(s² + ‖κ_n‖²) / ‖λ_n(σ)‖ ≤ max (Real.sqrt 10 * L / (2 * π)) (Real.sqrt 2 / β)`. -/
theorem h1Zeta_div_norm_faddeevSignedEig3D_le (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (n : Fin 3 → ℤ) :
    Real.sqrt (s ^ 2 + ‖shiftedFreqVec3D ξ L n‖ ^ 2) / ‖faddeevSignedEig3D ξ s L σ n‖ ≤
      max (Real.sqrt 10 * L / (2 * Real.pi)) (Real.sqrt 2 / cgoBetaND ξ s) := by
  set R := ‖shiftedFreqVec3D ξ L n‖
  set β := cgoBetaND ξ s
  set lam := ‖faddeevSignedEig3D ξ s L σ n‖
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hsβ : s ≤ β := cgoBetaND_ge_self ξ hs.le
  have hlam_lo : 2 * Real.pi * β / L ≤ lam := norm_faddeevSignedEig3D_ge_beta ξ hs hL σ hσ n
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  by_cases hR : R ≤ 3 * β
  · refine le_trans ?_ (le_max_left _ _)
    have hnum : Real.sqrt (s ^ 2 + R ^ 2) ≤ Real.sqrt 10 * β := by
      have hsq : s ^ 2 + R ^ 2 ≤ 10 * β ^ 2 := by nlinarith [norm_nonneg (shiftedFreqVec3D ξ L n)]
      calc Real.sqrt (s ^ 2 + R ^ 2) ≤ Real.sqrt (10 * β ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 10 * β := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hβ.le]
    rw [div_le_iff₀ hlam_pos]
    have h1 : (Real.sqrt 10 * L / (2 * Real.pi)) * (2 * Real.pi * β / L) = Real.sqrt 10 * β := by
      field_simp [hL.ne', Real.pi_pos.ne']
    have h2 : Real.sqrt 10 * β ≤ (Real.sqrt 10 * L / (2 * Real.pi)) * lam := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hlam_lo (by positivity)
    linarith
  · push Not at hR
    refine le_trans ?_ (le_max_right _ _)
    have hnum : Real.sqrt (s ^ 2 + R ^ 2) ≤ Real.sqrt 2 * R := by
      have hsq : s ^ 2 + R ^ 2 ≤ 2 * R ^ 2 := by nlinarith
      calc Real.sqrt (s ^ 2 + R ^ 2) ≤ Real.sqrt (2 * R ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * R := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
    have hre_ge : R * (R - 2 * β) ≤ (faddeevSignedEig3D ξ s L σ n).re := by
      rw [faddeevSignedEig3D_re]
      have hcs : |⟪(cgoSignedVec3D ξ s σ).re, shiftedFreqVec3D ξ L n⟫| ≤ β * R := by
        calc |⟪(cgoSignedVec3D ξ s σ).re, shiftedFreqVec3D ξ L n⟫|
            ≤ ‖(cgoSignedVec3D ξ s σ).re‖ * R := abs_real_inner_le_norm _ _
          _ = β * R := by rw [norm_re_cgoSignedVec3D ξ hs σ hσ]
      have hlo : -(β * R) ≤ ⟪(cgoSignedVec3D ξ s σ).re, shiftedFreqVec3D ξ L n⟫ :=
        (neg_abs_le _).trans' (neg_le_neg hcs)
      nlinarith
    have hlam_ge : R * β ≤ lam := by
      have h1 : R * β ≤ R * (R - 2 * β) := by nlinarith
      exact h1.trans (hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
    rw [div_le_iff₀ hlam_pos, div_mul_eq_mul_div, le_div_iff₀ hβ]
    nlinarith [Real.sqrt_nonneg 2]

/-- **Sharp Divergence-Form `H¹_ζ` Multiplier Bound (`O(β)` in `s`, for `AH55` rough CGOs):**
`√(s² + ‖κ_n‖²) * (‖κ_n‖ + √2 β) / ‖λ_n(σ)‖ ≤ max (3 * L * β) 7`. -/
theorem h1Zeta_div_form_faddeevSignedEig3D_le (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (n : Fin 3 → ℤ) :
    Real.sqrt (s ^ 2 + ‖shiftedFreqVec3D ξ L n‖ ^ 2) *
        (‖shiftedFreqVec3D ξ L n‖ + Real.sqrt 2 * cgoBetaND ξ s) /
        ‖faddeevSignedEig3D ξ s L σ n‖ ≤
      max (3 * L * cgoBetaND ξ s) 7 := by
  set R := ‖shiftedFreqVec3D ξ L n‖
  set β := cgoBetaND ξ s
  set lam := ‖faddeevSignedEig3D ξ s L σ n‖
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hsβ : s ≤ β := cgoBetaND_ge_self ξ hs.le
  have hlam_lo : 2 * Real.pi * β / L ≤ lam := norm_faddeevSignedEig3D_ge_beta ξ hs hL σ hσ n
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq10 : Real.sqrt 10 ≤ 16 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  by_cases hR : R ≤ 3 * β
  · refine le_trans ?_ (le_max_left _ _)
    have hnum1 : Real.sqrt (s ^ 2 + R ^ 2) ≤ Real.sqrt 10 * β := by
      have hsq : s ^ 2 + R ^ 2 ≤ 10 * β ^ 2 := by nlinarith [norm_nonneg (shiftedFreqVec3D ξ L n)]
      calc Real.sqrt (s ^ 2 + R ^ 2) ≤ Real.sqrt (10 * β ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 10 * β := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hβ.le]
    have hnum2 : R + Real.sqrt 2 * β ≤ (9 / 2) * β := by nlinarith
    have hpi : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hconst : (16 / 5 : ℝ) * (9 / 2) ≤ 3 * (2 * Real.pi) := by linarith
    have hnum : Real.sqrt (s ^ 2 + R ^ 2) * (R + Real.sqrt 2 * β) ≤
        (3 * L * β) * (2 * Real.pi * β / L) := by
      have hprod : Real.sqrt (s ^ 2 + R ^ 2) * (R + Real.sqrt 2 * β) ≤
          ((16 / 5 : ℝ) * (9 / 2)) * β ^ 2 := by
        have h1 : Real.sqrt (s ^ 2 + R ^ 2) ≤ (16 / 5 : ℝ) * β :=
          hnum1.trans (mul_le_mul_of_nonneg_right hsq10 hβ.le)
        calc Real.sqrt (s ^ 2 + R ^ 2) * (R + Real.sqrt 2 * β)
            ≤ ((16 / 5 : ℝ) * β) * ((9 / 2) * β) :=
              mul_le_mul h1 hnum2 (by positivity) (by positivity)
          _ = ((16 / 5 : ℝ) * (9 / 2)) * β ^ 2 := by ring
      have hrhs : (3 * L * β) * (2 * Real.pi * β / L) = (3 * (2 * Real.pi)) * β ^ 2 := by
        field_simp [hL.ne']
      rw [hrhs]
      exact hprod.trans (mul_le_mul_of_nonneg_right hconst (sq_nonneg β))
    rw [div_le_iff₀ hlam_pos]
    exact hnum.trans (mul_le_mul_of_nonneg_left hlam_lo (by positivity))
  · push Not at hR
    refine le_trans ?_ (le_max_right _ _)
    have hnum1 : Real.sqrt (s ^ 2 + R ^ 2) ≤ Real.sqrt 2 * R := by
      have hsq : s ^ 2 + R ^ 2 ≤ 2 * R ^ 2 := by nlinarith
      calc Real.sqrt (s ^ 2 + R ^ 2) ≤ Real.sqrt (2 * R ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * R := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
    have hre_ge : R * (R - 2 * β) ≤ (faddeevSignedEig3D ξ s L σ n).re := by
      rw [faddeevSignedEig3D_re]
      have hcs : |⟪(cgoSignedVec3D ξ s σ).re, shiftedFreqVec3D ξ L n⟫| ≤ β * R := by
        calc |⟪(cgoSignedVec3D ξ s σ).re, shiftedFreqVec3D ξ L n⟫|
            ≤ ‖(cgoSignedVec3D ξ s σ).re‖ * R := abs_real_inner_le_norm _ _
          _ = β * R := by rw [norm_re_cgoSignedVec3D ξ hs σ hσ]
      have hlo : -(β * R) ≤ ⟪(cgoSignedVec3D ξ s σ).re, shiftedFreqVec3D ξ L n⟫ :=
        (neg_abs_le _).trans' (neg_le_neg hcs)
      nlinarith
    have hlam_ge : R ^ 2 / 3 ≤ lam := by
      have h1 : R ^ 2 / 3 ≤ R * (R - 2 * β) := by nlinarith
      exact h1.trans (hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
    have hnum2 : R + Real.sqrt 2 * β ≤ (3 / 2) * R := by nlinarith
    have hnum : Real.sqrt (s ^ 2 + R ^ 2) * (R + Real.sqrt 2 * β) ≤ 7 * (R ^ 2 / 3) := by
      have h1 : Real.sqrt (s ^ 2 + R ^ 2) ≤ (3 / 2 : ℝ) * R :=
        hnum1.trans (mul_le_mul_of_nonneg_right hsq2 (norm_nonneg _))
      have hprod : Real.sqrt (s ^ 2 + R ^ 2) * (R + Real.sqrt 2 * β) ≤
          ((3 / 2 : ℝ) * R) * ((3 / 2) * R) :=
        mul_le_mul h1 hnum2 (by positivity) (by positivity)
      nlinarith [sq_nonneg R]
    rw [div_le_iff₀ hlam_pos]
    exact hnum.trans (by linarith)

end SignedFaddeevSymbol3D

/-! ## Section 2: Exact Liouville Bilinear Identity & Smooth Finite-Fourier CGO Quasimodes -/

section LiouvilleBilinAndFinFourierCGO

/-- **Exact Bilinear Liouville Transformation on `Q_L`:**
For any positive `C²` conductivity `γ : ℝ³ → ℝ` with `∇(√γ) = 0` on `∂Q_L`, and any `C²`
functions `a, b : ℝ³ → ℂ`,
`∫_{Q_L} γ ∇(γ^{-1/2} a) · ∇(γ^{-1/2} b) = ∫_{Q_L} ∇a · ∇b + ∫_{Q_L} q · a · b`
where `q = Δ(√γ) / √γ = liouvillePotentialReal γ`. -/
theorem liouville_bilin_identity_C {L : ℝ} (hL : 0 < L)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x)
    (hds_zero : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      dirDeriv b3 j (realCondSqrt γ) (boxPoint b3 j (L / 2) y) = 0 ∧
      dirDeriv b3 j (realCondSqrt γ) (boxPoint b3 j (-L / 2) y) = 0)
    {a b : R3 → ℂ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    ∫ x in boxSetND b3 L,
        ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC (isoMat3 γ) x i j *
            dirDeriv b3 i (fun z => (realCondSqrt γ z)⁻¹ * a z) x *
            dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹ * b z) x =
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, dirDeriv b3 j a x * dirDeriv b3 j b x) +
        ∫ x in boxSetND b3 L, liouvillePotentialReal γ x * a x * b x := by
  let s : R3 → ℂ := realCondSqrt γ
  have hs : ContDiff ℝ 2 s := contDiff_realCondSqrt hγ hγpos
  have hsne : ∀ x, s x ≠ 0 := realCondSqrt_ne_zero hγpos
  have hsinv : ContDiff ℝ 2 (fun z => (s z)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (hsne z)).comp z hs.contDiffAt
  have hw : ContDiff ℝ 2 (fun z => (s z)⁻¹ * a z * b z) := (hsinv.mul ha).mul hb
  have hgr := box_greens_first_identity_ND b3 hL hw hs
  have hflux0 : boxOutwardFluxND b3 L (fun z => (s z)⁻¹ * a z * b z) s = 0 := by
    unfold boxOutwardFluxND
    refine Finset.sum_eq_zero fun j _ => ?_
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    simp only [s, (hds_zero j y hy).1, (hds_zero j y hy).2, mul_zero, sub_self]
  rw [hflux0] at hgr
  have hdir_inv : ∀ (j : Fin 3) (x : R3),
      dirDeriv b3 j (fun z => (s z)⁻¹) x = -((s x) ^ 2)⁻¹ * dirDeriv b3 j s x := by
    intro j x
    unfold dirDeriv
    have hcomp : HasFDerivAt (fun z => (s z)⁻¹)
        ((-(s x ^ 2)⁻¹ : ℂ) • fderiv ℝ s x) x := by
      have h1 : HasDerivAt (fun w : ℂ => w⁻¹) (-(s x ^ 2)⁻¹) (s x) := hasDerivAt_inv (hsne x)
      have h2 :=
        (h1.hasFDerivAt.restrictScalars ℝ).comp x (hs.differentiable (by norm_num) x).hasFDerivAt
      exact h2.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [mul_comm])
    rw [hcomp.fderiv, smul_apply, smul_eq_mul]
  have hpt : ∀ x : R3,
      (∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC (isoMat3 γ) x i j *
            dirDeriv b3 i (fun z => (s z)⁻¹ * a z) x *
            dirDeriv b3 j (fun z => (s z)⁻¹ * b z) x) =
        (∑ j : Fin 3, dirDeriv b3 j a x * dirDeriv b3 j b x) +
          liouvillePotentialReal γ x * a x * b x -
          ((s x)⁻¹ * a x * b x * laplacian s x +
            ∑ j : Fin 3, dirDeriv b3 j (fun z => (s z)⁻¹ * a z * b z) x * dirDeriv b3 j s x) := by
    intro x
    have hdiag : (∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC (isoMat3 γ) x i j *
            dirDeriv b3 i (fun z => (s z)⁻¹ * a z) x *
            dirDeriv b3 j (fun z => (s z)⁻¹ * b z) x) =
        ∑ j : Fin 3, (s x) ^ 2 *
          dirDeriv b3 j (fun z => (s z)⁻¹ * a z) x *
          dirDeriv b3 j (fun z => (s z)⁻¹ * b z) x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : ((γ x : ℝ) : ℂ) = s x ^ 2 := by
        dsimp only [s, realCondSqrt]; norm_cast; exact (Real.sq_sqrt (hγpos x).le).symm
      have hterm : ∀ j : Fin 3,
          anisoRealToC (isoMat3 γ) x i j *
            dirDeriv b3 i (fun z => (s z)⁻¹ * a z) x *
            dirDeriv b3 j (fun z => (s z)⁻¹ * b z) x =
          if j = i then s x ^ 2 * dirDeriv b3 i (fun z => (s z)⁻¹ * a z) x *
              dirDeriv b3 i (fun z => (s z)⁻¹ * b z) x else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [anisoRealToC, isoMat3_apply, hsq]
        · have hij : i ≠ j := Ne.symm hji; simp [anisoRealToC, isoMat3_apply, hji, hij]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hdiag]
    have hq_eq : liouvillePotentialReal γ x * a x * b x = (s x)⁻¹ * a x * b x * laplacian s x := by
      unfold liouvillePotentialReal liouvillePotential
      dsimp only [s]
      field_simp [hsne x]
    rw [hq_eq]
    have hsum_id : ∀ j : Fin 3,
        s x ^ 2 * dirDeriv b3 j (fun z => (s z)⁻¹ * a z) x *
            dirDeriv b3 j (fun z => (s z)⁻¹ * b z) x =
          dirDeriv b3 j a x * dirDeriv b3 j b x -
            dirDeriv b3 j (fun z => (s z)⁻¹ * a z * b z) x * dirDeriv b3 j s x := by
      intro j
      have hda := dirDeriv_mul b3 j (hsinv.differentiable (by norm_num) x)
        (ha.differentiable (by norm_num) x)
      have hdb := dirDeriv_mul b3 j (hsinv.differentiable (by norm_num) x)
        (hb.differentiable (by norm_num) x)
      have hdw := dirDeriv_mul b3 j ((hsinv.mul ha).differentiable (by norm_num) x)
        (hb.differentiable (by norm_num) x)
      rw [hda, hdb, hdw, hda, hdir_inv j x]
      have hne := hsne x
      field_simp [hne]
      ring
    simp_rw [hsum_id]
    rw [Finset.sum_sub_distrib]
    ring
  have hcont_ab : Continuous (fun x => ∑ j : Fin 3, dirDeriv b3 j a x * dirDeriv b3 j b x) :=
    continuous_finsetSum _ fun j _ => (continuous_dirDeriv b3 j ha).mul (continuous_dirDeriv b3 j
      hb)
  have hcont_q : Continuous (fun x => liouvillePotentialReal γ x * a x * b x) := by
    have hql : Continuous (laplacian s) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 s)]
      exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hs
    have hqc : Continuous (liouvillePotentialReal γ) := hql.div hs.continuous hsne
    exact (hqc.mul ha.continuous).mul hb.continuous
  have hcont_gr : Continuous (fun x => (s x)⁻¹ * a x * b x * laplacian s x +
      ∑ j : Fin 3, dirDeriv b3 j (fun z => (s z)⁻¹ * a z * b z) x * dirDeriv b3 j s x) := by
    have hql : Continuous (laplacian s) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 s)]
      exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hs
    exact (hw.continuous.mul hql).add (continuous_finsetSum _ fun j _ =>
      (continuous_dirDeriv b3 j hw).mul (continuous_dirDeriv b3 j hs))
  have hint_ab := integrableOn_boxSetND_of_continuous b3 L hcont_ab
  have hint_q := integrableOn_boxSetND_of_continuous b3 L hcont_q
  have hint_gr := integrableOn_boxSetND_of_continuous b3 L hcont_gr
  calc ∫ x in boxSetND b3 L,
        ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC (isoMat3 γ) x i j *
            dirDeriv b3 i (fun z => (realCondSqrt γ z)⁻¹ * a z) x *
            dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹ * b z) x
      = ∫ x in boxSetND b3 L,
          ((∑ j : Fin 3, dirDeriv b3 j a x * dirDeriv b3 j b x) +
            liouvillePotentialReal γ x * a x * b x -
            ((s x)⁻¹ * a x * b x * laplacian s x +
              ∑ j : Fin 3, dirDeriv b3 j (fun z => (s z)⁻¹ * a z * b z) x * dirDeriv b3 j s x)) :=
        setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hpt x
    _ = ((∫ x in boxSetND b3 L, ∑ j : Fin 3, dirDeriv b3 j a x * dirDeriv b3 j b x) +
          ∫ x in boxSetND b3 L, liouvillePotentialReal γ x * a x * b x) -
          ∫ x in boxSetND b3 L,
            ((s x)⁻¹ * a x * b x * laplacian s x +
              ∑ j : Fin 3, dirDeriv b3 j (fun z => (s z)⁻¹ * a z * b z) x * dirDeriv b3 j s x) := by
        have hint_abq : IntegrableOn
            (fun x => (∑ j : Fin 3, dirDeriv b3 j a x * dirDeriv b3 j b x) +
              liouvillePotentialReal γ x * a x * b x) (boxSetND b3 L) volume :=
          hint_ab.add hint_q
        rw [integral_sub hint_abq hint_gr, integral_add hint_ab hint_q]
    _ = (∫ x in boxSetND b3 L, ∑ j : Fin 3, dirDeriv b3 j a x * dirDeriv b3 j b x) +
          ∫ x in boxSetND b3 L, liouvillePotentialReal γ x * a x * b x := by
        rw [hgr, sub_zero]

/-- Containment of the standard cube `boxSetND b3 L` inside the rotated box
`boxSetND (cgoFrameND hd3 ξ) (2 * L)` (since `√3 / 2 < 1`). -/
theorem boxSetND_b3_subset_rotated_2L (ξ : R3) {L : ℝ} (hL : 0 < L) :
    boxSetND b3 L ⊆ boxSetND (cgoFrameND hd3 ξ) (2 * L) := by
  intro x hx
  have hnorm_sq : ‖x‖ ^ 2 ≤ 3 * (L / 2) ^ 2 := by
    have hrep := (b3.repr.norm_map x).symm
    rw [hrep, EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin 3, ‖b3.repr x j‖ ^ 2 ≤ (L / 2) ^ 2 := fun j => by
      rw [b3.repr_apply_apply, Real.norm_eq_abs, sq_abs]
      have hj := hx j
      have habs : |⟪b3 j, x⟫| ≤ L / 2 := abs_le.mpr ⟨by linarith [hj.1], hj.2⟩
      nlinarith [sq_abs ⟪b3 j, x⟫, abs_nonneg ⟪b3 j, x⟫]
    calc ∑ j : Fin 3, ‖b3.repr x j‖ ^ 2
        ≤ ∑ _j : Fin 3, (L / 2) ^ 2 := Finset.sum_le_sum fun j _ => hterm j
      _ = 3 * (L / 2) ^ 2 := by simp
  have hnorm_lt : ‖x‖ < L := by
    have hlt : ‖x‖ ^ 2 < L ^ 2 := by nlinarith [hnorm_sq, sq_pos_of_pos hL]
    nlinarith [norm_nonneg x]
  intro j
  have hcs : |⟪cgoFrameND hd3 ξ j, x⟫| ≤ ‖x‖ := by
    calc |⟪cgoFrameND hd3 ξ j, x⟫|
        ≤ ‖cgoFrameND hd3 ξ j‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ := by rw [(cgoFrameND hd3 ξ).orthonormal.1 j, one_mul]
  have habs := abs_lt.mp (hcs.trans_lt hnorm_lt)
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- Signed periodic Hähner–Faddeev resolvent operator `G_{ζ(σ)} : L²(𝕋³) →L[ℂ] L²(𝕋³)`. -/
noncomputable def faddeevSignedTorusOp3D (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (σ : ℝ) (hσ : σ ^ 2 = 1) : L2TorusND 3 →L[ℂ] L2TorusND 3 :=
  ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
    ).comp
    ((l2ZdDiagCLM (fun n => (faddeevSignedEig3D ξ s L σ n)⁻¹) (C := L / (2 * Real.pi * s))
        (by positivity) fun n => by
        rw [norm_inv]
        have hlo : 2 * Real.pi * s / L ≤ ‖faddeevSignedEig3D ξ s L σ n‖ :=
          (by gcongr; exact cgoBetaND_ge_self ξ hs.le :
            2 * Real.pi * s / L ≤ 2 * Real.pi * cgoBetaND ξ s / L).trans
            (norm_faddeevSignedEig3D_ge_beta ξ hs hL σ hσ n)
        have hpos : 0 < 2 * Real.pi * s / L := by positivity
        calc ‖faddeevSignedEig3D ξ s L σ n‖⁻¹
            ≤ (2 * Real.pi * s / L)⁻¹ := inv_anti₀ hpos hlo
          _ = L / (2 * Real.pi * s) := by field_simp [hL.ne', hs.ne', Real.pi_pos.ne']).comp
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem norm_faddeevSignedTorusOp3D_le (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ‖faddeevSignedTorusOp3D ξ hs hL σ hσ‖ ≤ L / (2 * Real.pi * s) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  simp only [faddeevSignedTorusOp3D, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.norm_map]
  calc _ ≤ (L / (2 * Real.pi * s)) * ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f‖ :=
        ((l2ZdDiagCLM _ _ _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_l2ZdDiagCLM_le _ _ _) (norm_nonneg _))
    _ = L / (2 * Real.pi * s) * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]

theorem faddeevSignedTorusOp3D_repr (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (f : L2TorusND 3) (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        (faddeevSignedTorusOp3D ξ hs hL σ hσ f) n =
      (faddeevSignedEig3D ξ s L σ n)⁻¹ *
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n := by
  simp only [faddeevSignedTorusOp3D, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply, l2ZdDiagCLM_apply]

/-- Finite trigonometric polynomial CGO remainder `ψ_F(x) = ∑_{n ∈ F} c_n · φ_n(x)` on `ℝ³`. -/
noncomputable def cgoFinRem3D (ξ : R3) (L_fad : ℝ) (F : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℂ) (x : R3) : ℂ :=
  ∑ n ∈ F, c n * shiftedModeND hd3 (cgoFrameND hd3 ξ) L_fad n x

/-- Smooth finite-Fourier CGO wave `v_F(x) = e^{i ζ(σ) · x} (1 + ψ_F(x))` on `ℝ³`. -/
noncomputable def cgoFinWave3D (ξ : R3) (s L_fad σ : ℝ) (F : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℂ) (x : R3) : ℂ :=
  cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x * (1 + cgoFinRem3D ξ L_fad F c x)

theorem shiftedModeND_torusToBoxND (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (n : Fin 3 → ℤ) (τ : UnitAddTorus (Fin 3)) :
    shiftedModeND hd3 b L n (torusToBoxND b L τ) =
      halfPhaseND hd3 b L (torusToBoxND b L τ) * UnitAddTorus.mFourier n τ := by
  let b0 : Fin 3 → ℝ := fun _ => (-1 / 2 : ℝ)
  let y := UnitAddTorus.measurableEquivPiIoc b0 τ
  have hτ : (fun j : Fin 3 => (y.1 j : UnitAddCircle)) = τ := by
    simpa only [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] using
      (UnitAddTorus.measurableEquivPiIoc b0).symm_apply_apply τ
  have hcoord : ∀ j : Fin 3, ⟪b j, torusToBoxND b L τ⟫ = L * y.1 j := fun j => by
    have h1 : ⟪b j, torusToBoxND b L τ⟫ = (b.repr (torusToBoxND b L τ)) j :=
      (b.repr_apply_apply _ j).symm
    rw [h1]
    unfold torusToBoxND
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hmF : UnitAddTorus.mFourier n τ =
      Complex.exp (Complex.I * ∑ j : Fin 3, ((2 * Real.pi * (n j : ℝ) * y.1 j : ℝ) : ℂ)) := by
    conv_lhs => rw [← hτ]
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [hmF]
  unfold shiftedModeND halfPhaseND
  rw [← Complex.exp_add]
  congr 1
  rw [← mul_add]
  congr 1
  simp_rw [hcoord, shiftedFreqND]
  have hsplit : ∀ j : Fin 3,
      (((2 * Real.pi / L * ((n j : ℝ) + if j =
        idx2 hd3 then 1 / 2 else 0)) * (L * y.1 j) : ℝ) : ℂ) =
        ((2 * Real.pi * (n j : ℝ) * y.1 j : ℝ) : ℂ) +
          if j = idx2 hd3 then (((Real.pi / L) * (L * y.1 (idx2 hd3)) : ℝ) : ℂ) else 0 := by
    intro j
    by_cases hj : j = idx2 hd3
    · subst hj; simp only [↓reduceIte]; push_cast; field_simp [hL.ne']
    · simp only [hj, ↓reduceIte, add_zero]; push_cast; field_simp [hL.ne']
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem contDiff_shiftedModeND (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (shiftedModeND hd3 b L n) := by
  unfold shiftedModeND
  refine Complex.contDiff_exp.comp (contDiff_const.mul (ContDiff.sum fun j _ => ?_))
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (innerSL ℝ (b j)).contDiff)

theorem contDiff_cgoFinRem3D (ξ : R3) (L_fad : ℝ) (F : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (cgoFinRem3D ξ L_fad F c) :=
  ContDiff.sum fun n _ => contDiff_const.mul (contDiff_shiftedModeND (cgoFrameND hd3 ξ) L_fad n)

theorem contDiff_cgoFinWave3D (ξ : R3) (s L_fad σ : ℝ) (F : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (cgoFinWave3D ξ s L_fad σ F c) := by
  have hpw : ContDiff ℝ (⊤ : ℕ∞) (cgoPlaneWaveND (cgoSignedVec3D ξ s σ)) := by
    have heq : cgoPlaneWaveND (cgoSignedVec3D ξ s σ) =
        fun x => Complex.exp (Complex.I * evalRCLMND (cgoSignedVec3D ξ s σ) x) := rfl
    rw [heq]
    exact Complex.contDiff_exp.comp (contDiff_const.mul (evalRCLMND _).contDiff)
  exact hpw.mul (contDiff_const.add (contDiff_cgoFinRem3D ξ L_fad F c))

/-- Exact Laplacian of a single signed-CGO plane wave multiplied by a shifted mode:
`Δ (e^{i ζ(σ)·x} φ_n(x)) = -λ_n(σ) e^{i ζ(σ)·x} φ_n(x)`. -/
theorem laplacian_cgoSignedWave_mul_shiftedMode (ξ : R3) (s L_fad σ : ℝ) (hσ : σ ^ 2 = 1)
    (n : Fin 3 → ℤ) (x : R3) :
    laplacian (fun y => cgoPlaneWaveND (cgoSignedVec3D ξ s σ) y *
        shiftedModeND hd3 (cgoFrameND hd3 ξ) L_fad n y) x =
      -(faddeevSignedEig3D ξ s L_fad σ n) *
        (cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x *
          shiftedModeND hd3 (cgoFrameND hd3 ξ) L_fad n x) := by
  set b := cgoFrameND hd3 ξ
  let M : R3 →L[ℝ] ℂ := Complex.I • evalRCLMND (cgoSignedVec3D ξ s σ) +
    ∑ j : Fin 3, (Complex.I * (shiftedFreqND hd3 L_fad n j : ℂ)) •
      (Complex.ofRealCLM.comp (innerSL ℝ (b j)))
  have hfun : (fun y => cgoPlaneWaveND (cgoSignedVec3D ξ s σ) y *
        shiftedModeND hd3 b L_fad n y) = fun y => Complex.exp (M y) := by
    funext y
    unfold cgoPlaneWaveND shiftedModeND
    rw [← Complex.exp_add]
    congr 1
    simp only [M, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
      evalRCLMND_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [hfun, laplacian_cexp_clmND M b x, ← congrFun hfun x]
  congr 1
  have hMb : ∀ j : Fin 3, M (b j) =
      Complex.I * (evalRND (cgoSignedVec3D ξ s σ) (b j) + (shiftedFreqND hd3 L_fad n j : ℂ)) := by
    intro j
    simp only [M, add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
      evalRCLMND_apply, smul_eq_mul]
    have hinner : ∀ m : Fin 3, ⟪b m, b j⟫ = if m = j then 1 else 0 := fun m =>
      (orthonormal_iff_ite.mp b.orthonormal) m j
    simp only [hinner, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hMb]
  have hsum_z : ∑ j : Fin 3, (evalRND (cgoSignedVec3D ξ s σ) (b j)) ^ 2 = 0 := by
    rw [sum_sq_evalRND_orthonormalBasis, cdotND_cgoSignedVec3D_self ξ s σ hσ]
  have hexp : ∑ j : Fin 3,
      (Complex.I * (evalRND (cgoSignedVec3D ξ s σ) (b j) +
        (shiftedFreqND hd3 L_fad n j : ℂ))) ^ 2 =
      -(∑ j : Fin 3, (evalRND (cgoSignedVec3D ξ s σ) (b j)) ^ 2) -
        faddeevSignedEig3D ξ s L_fad σ n := by
    unfold faddeevSignedEig3D
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Complex.I_sq]
    ring
  rw [hexp, hsum_z, neg_zero, zero_sub]

/-- **Exact Classical Laplacian of `cgoFinWave3D`:**
`Δ (e^{i ζ(σ)·x} (1 + ∑_{n ∈ F} c_n φ_n(x))) = -e^{i ζ(σ)·x} ∑_{n ∈ F} (λ_n(σ) c_n) φ_n(x)`. -/
theorem laplacian_cgoFinWave3D (ξ : R3) (s L_fad σ : ℝ) (hσ : σ ^ 2 = 1)
    (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (x : R3) :
    laplacian (cgoFinWave3D ξ s L_fad σ F c) x =
      -(cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x *
        ∑ n ∈ F, (faddeevSignedEig3D ξ s L_fad σ n * c n) *
          shiftedModeND hd3 (cgoFrameND hd3 ξ) L_fad n x) := by
  set b := cgoFrameND hd3 ξ
  have hdecomp : cgoFinWave3D ξ s L_fad σ F c =
      fun y => cgoPlaneWaveND (cgoSignedVec3D ξ s σ) y +
        ∑ n ∈ F, c n * (cgoPlaneWaveND (cgoSignedVec3D ξ s σ) y *
          shiftedModeND hd3 b L_fad n y) := by
    funext y
    unfold cgoFinWave3D cgoFinRem3D
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hdecomp, laplacian_eq_sum_dirDeriv2 b _ x]
  have h0_sm : ContDiff ℝ 2 (cgoPlaneWaveND (cgoSignedVec3D ξ s σ)) :=
    contDiff_cgoPlaneWaveND _
  have hmode_sm : ∀ n : Fin 3 → ℤ,
      ContDiff ℝ 2 (fun y => cgoPlaneWaveND (cgoSignedVec3D ξ s σ) y *
        shiftedModeND hd3 b L_fad n y) := fun n =>
    h0_sm.mul ((contDiff_shiftedModeND b L_fad n).of_le (by simp))
  have hterm_sm : ∀ n : Fin 3 → ℤ,
      ContDiff ℝ 2 (fun y => c n * (cgoPlaneWaveND (cgoSignedVec3D ξ s σ) y *
        shiftedModeND hd3 b L_fad n y)) := fun n => contDiff_const.mul (hmode_sm n)
  have hsum_sm : ContDiff ℝ 2 (fun y => ∑ n ∈ F, c n * (cgoPlaneWaveND (cgoSignedVec3D ξ s σ) y *
      shiftedModeND hd3 b L_fad n y)) := ContDiff.sum fun n _ => hterm_sm n
  have hdd_add : ∀ j : Fin 3,
      dirDeriv2 b j (fun y => cgoPlaneWaveND (cgoSignedVec3D ξ s σ) y +
        ∑ n ∈ F, c n * (cgoPlaneWaveND (cgoSignedVec3D ξ s σ) y *
          shiftedModeND hd3 b L_fad n y)) x =
      dirDeriv2 b j (cgoPlaneWaveND (cgoSignedVec3D ξ s σ)) x +
        ∑ n ∈ F, c n * dirDeriv2 b j (fun y => cgoPlaneWaveND (cgoSignedVec3D ξ s σ) y *
          shiftedModeND hd3 b L_fad n y) x := fun j => by
    have hd1 : dirDeriv b j (fun y => cgoPlaneWaveND (cgoSignedVec3D ξ s σ) y +
        ∑ n ∈ F, c n * (cgoPlaneWaveND (cgoSignedVec3D ξ s σ) y *
          shiftedModeND hd3 b L_fad n y)) =
        fun y => dirDeriv b j (cgoPlaneWaveND (cgoSignedVec3D ξ s σ)) y +
          ∑ n ∈ F, c n * dirDeriv b j (fun z => cgoPlaneWaveND (cgoSignedVec3D ξ s σ) z *
            shiftedModeND hd3 b L_fad n z) y := by
      funext y
      rw [dirDeriv_add b j (h0_sm.differentiable (by norm_num) y)
        (hsum_sm.differentiable (by norm_num) y)]
      congr 1
      unfold dirDeriv
      rw [fderiv_fun_sum fun n _ => (hterm_sm n).differentiable (by norm_num) y,
        FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [fderiv_const_mul ((hmode_sm n).differentiable (by norm_num) y),
        smul_apply, smul_eq_mul]
    rw [← dirDeriv_dirDeriv b j (h0_sm.add hsum_sm) x, hd1]
    have h1d := contDiff_dirDeriv b j h0_sm
    have h2d : ContDiff ℝ 1 (fun y => ∑ n ∈ F, c n * dirDeriv b j (fun z =>
        cgoPlaneWaveND (cgoSignedVec3D ξ s σ) z * shiftedModeND hd3 b L_fad n z) y) :=
      ContDiff.sum fun n _ => contDiff_const.mul (contDiff_dirDeriv b j (hmode_sm n))
    rw [dirDeriv_add b j (h1d.differentiable one_ne_zero x) (h2d.differentiable one_ne_zero x),
      dirDeriv_dirDeriv b j h0_sm x]
    congr 1
    change (fderiv ℝ (fun y => ∑ n ∈ F, c n * dirDeriv b j (fun z =>
        cgoPlaneWaveND (cgoSignedVec3D ξ s σ) z * shiftedModeND hd3 b L_fad n z) y) x) (b j) = _
    rw [fderiv_fun_sum fun n _ =>
        (contDiff_const.mul (contDiff_dirDeriv b j (hmode_sm n))).differentiable one_ne_zero x,
      FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hcd := contDiff_dirDeriv b j (hmode_sm n)
    rw [fderiv_const_mul (hcd.differentiable one_ne_zero x), smul_apply, smul_eq_mul]
    congr 1
    exact dirDeriv_dirDeriv b j (hmode_sm n) x
  simp_rw [hdd_add, Finset.sum_add_distrib]
  have h0_zero : ∑ j : Fin 3, dirDeriv2 b j (cgoPlaneWaveND (cgoSignedVec3D ξ s σ)) x = 0 := by
    rw [← laplacian_eq_sum_dirDeriv2 b]
    have h := laplacian_cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x
    rw [cdotND_cgoSignedVec3D_self ξ s σ hσ, zero_mul, add_zero] at h
    exact h
  rw [h0_zero, zero_add, Finset.sum_comm]
  have hswap : ∀ n ∈ F,
      ∑ j : Fin 3, c n * dirDeriv2 b j (fun y => cgoPlaneWaveND (cgoSignedVec3D ξ s σ) y *
        shiftedModeND hd3 b L_fad n y) x =
      -(cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x *
        ((faddeevSignedEig3D ξ s L_fad σ n * c n) * shiftedModeND hd3 b L_fad n x)) := by
    intro n _
    rw [← Finset.mul_sum, ← laplacian_eq_sum_dirDeriv2 b,
      laplacian_cgoSignedWave_mul_shiftedMode ξ s L_fad σ hσ n x]
    ring
  rw [Finset.sum_congr rfl hswap, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- Orthogonal invariance of the complex gradient norm squared: for any `R3 →L[ℝ] ℂ` and any
two orthonormal bases `b₁, b₂` of `R3`, `∑ j, ‖T (b₁ j)‖² = ∑ j, ‖T (b₂ j)‖²`. -/
theorem sum_sq_norm_clm_orthonormal (b₁ b₂ : OrthonormalBasis (Fin 3) ℝ R3) (T : R3 →L[ℝ] ℂ) :
    ∑ j : Fin 3, ‖T (b₁ j)‖ ^ 2 = ∑ j : Fin 3, ‖T (b₂ j)‖ ^ 2 := by
  have hreal : ∀ (L : R3 →L[ℝ] ℝ), ∑ j : Fin 3, (L (b₁ j)) ^ 2 = ∑ j : Fin 3, (L (b₂ j)) ^ 2 := by
    intro L
    let v : R3 := (InnerProductSpace.toDual ℝ R3).symm L
    have hv : ∀ x : R3, L x = ⟪v, x⟫ := fun x => by
      have h :=
        ContinuousLinearMap.ext_iff.mp ((InnerProductSpace.toDual ℝ R3).apply_symm_apply L) x
      rw [InnerProductSpace.toDual_apply_apply] at h
      exact h.symm
    simp_rw [hv, real_inner_comm _ v]
    have h1 : ∑ j : Fin 3, ⟪b₁ j, v⟫ ^ 2 = ‖v‖ ^ 2 := by
      have := (b₁.repr.norm_map v).symm
      rw [this, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [b₁.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    have h2 : ∑ j : Fin 3, ⟪b₂ j, v⟫ ^ 2 = ‖v‖ ^ 2 := by
      have := (b₂.repr.norm_map v).symm
      rw [this, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [b₂.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [h1, h2]
  have hsplit : ∀ (b : OrthonormalBasis (Fin 3) ℝ R3),
      ∑ j : Fin 3, ‖T (b j)‖ ^ 2 =
        (∑ j : Fin 3, ((Complex.reCLM.comp T) (b j)) ^ 2) +
          ∑ j : Fin 3, ((Complex.imCLM.comp T) (b j)) ^ 2 := fun b => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  rw [hsplit b₁, hsplit b₂, hreal (Complex.reCLM.comp T), hreal (Complex.imCLM.comp T)]

/-- Integral of a nonnegative continuous function over `boxSetND b3 L` is bounded by `(2L)³` times
its normalized torus integral via `torusToBoxND (cgoFrameND hd3 ξ) (2 * L)`. -/
theorem setIntegral_boxSetND_b3_le_torus (ξ : R3) {L : ℝ} (hL : 0 < L)
    {g : R3 → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x) :
    ∫ x in boxSetND b3 L, g x ≤
      (2 * L) ^ 3 * ∫ τ, g (torusToBoxND (cgoFrameND hd3 ξ) (2 * L) τ) ∂(torusMeasureND 3) := by
  set b := cgoFrameND hd3 ξ
  have h2L : 0 < 2 * L := by positivity
  have hint_2L : IntegrableOn g (boxSetND b (2 * L)) volume :=
    integrableOn_boxSetND_real_of_continuous b (2 * L) hg_cont
  have hmono : ∫ x in boxSetND b3 L, g x ≤ ∫ x in boxSetND b (2 * L), g x :=
    setIntegral_mono_set hint_2L (Eventually.of_forall hg_nn)
      (Eventually.of_forall (boxSetND_b3_subset_rotated_2L ξ hL))
  have htor := integral_torusToBoxND b h2L hg_cont.aestronglyMeasurable
  have htor_r : ∫ x in boxSetND b (2 * L), g x =
      (2 * L) ^ 3 * ∫ τ, g (torusToBoxND b (2 * L) τ) ∂(torusMeasureND 3) := by
    have hmul : (2 * L) ^ 3 * ((2 * L) ^ 3)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos h2L 3).ne'
    have hsm : ∫ τ, g (torusToBoxND b (2 * L) τ) ∂(torusMeasureND 3) =
        ((2 * L) ^ 3)⁻¹ * ∫ x in boxSetND b (2 * L), g x := by
      simpa [smul_eq_mul] using htor
    rw [hsm, ← mul_assoc, hmul, one_mul]
  exact hmono.trans_eq htor_r

/-- Pointwise Parseval identity on `𝕋³` for finite linear combinations of `shiftedModeND`:
`∫_{𝕋³} ‖∑_{n ∈ F} a n * φ_n(torusToBoxND b L τ)‖² dτ = ∑_{n ∈ F} ‖a n‖²`. -/
theorem integral_norm_sq_finSum_shiftedMode_torus (b : OrthonormalBasis (Fin 3) ℝ R3)
    {L : ℝ} (hL : 0 < L) (F : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ) :
    ∫ τ, ‖∑ n ∈ F, a n * shiftedModeND hd3 b L n (torusToBoxND b L τ)‖ ^ 2 ∂(torusMeasureND 3) =
      ∑ n ∈ F, ‖a n‖ ^ 2 := by
  let u : L2TorusND 3 := ∑ n ∈ F, a n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n
  have hae : (fun τ => (u : UnitAddTorus (Fin 3) → ℂ) τ) =ᵐ[torusMeasureND 3]
      fun τ => ∑ n ∈ F, a n * UnitAddTorus.mFourier n τ := by
    dsimp only [u]
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 (torusMeasureND 3)
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk] at ih ⊢
      have hadd := Lp.coeFn_add (a k • UnitAddTorus.mFourierLp (d := Fin 3) 2 k)
        (∑ n ∈ s, a n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n)
      have hsm := Lp.coeFn_smul (a k) (UnitAddTorus.mFourierLp (d := Fin 3) 2 k)
      have hmf := UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 k
      filter_upwards [hadd, hsm, hmf, ih] with τ ha hs hm hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs ⊢
      rw [ha, hs, hm, hi]
  have hnorm_eq : ‖u‖ ^ 2 = ∫ τ, ‖(u : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2 ∂(torusMeasureND 3) := by
    have h1 : ‖u‖ ^ 2 = RCLike.re (inner ℂ u u) := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u
    rw [h1, L2.inner_def]
    have hint : Integrable (fun τ => inner ℂ (u τ) (u τ)) (torusMeasureND 3) :=
      L2.integrable_inner (𝕜 := ℂ) u u
    rw [← integral_re hint]
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (u τ)).symm
  have hparseval : ‖u‖ ^ 2 = ∑ n ∈ F, ‖a n‖ ^ 2 := by
    have hrep := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map u
    rw [← hrep]
    have hrepr_apply : ∀ m : Fin 3 → ℤ,
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr u m = if m ∈ F then a m else 0 := by
      intro m
      have hu_eq : u = ∑ n ∈ F, a n • UnitAddTorus.mFourierBasis (d := Fin 3) n := by
        dsimp only [u]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [UnitAddTorus.coe_mFourierBasis]
      rw [hu_eq, map_sum]
      simp only [map_smul, HilbertBasis.repr_self, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ n ∈ F,
          a n * (lp.single (E := fun _ : Fin 3 → ℤ => ℂ) 2 n (1 : ℂ) : (Fin 3 → ℤ) → ℂ) m =
            if n = m then a m else 0 := by
        intro n _
        by_cases hnm : n = m
        · subst hnm; simp [lp.single_apply]
        · have hmn : m ≠ n := Ne.symm hnm; simp [lp.single_apply, hnm, hmn]
      rw [Finset.sum_congr rfl hterm]
      by_cases hm : m ∈ F
      · simp [hm]
      · simp [hm]
    have hsq : ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr u‖ ^ 2 =
        ∑' m : Fin 3 → ℤ, ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr u m‖ ^ 2 := by
      have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr u)
      simpa using h2
    rw [hsq]
    have htsum : (∑' m : Fin 3 → ℤ, ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr u m‖ ^ 2) =
        ∑ m ∈ F, ‖a m‖ ^ 2 := by
      rw [tsum_eq_sum (s := F)]
      · refine Finset.sum_congr rfl fun m hm => ?_
        simp only [hrepr_apply m, hm, ↓reduceIte]
      · intro m hm
        simp only [hrepr_apply m, hm, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
    exact htsum
  rw [← hparseval, hnorm_eq]
  refine integral_congr_ae ?_
  filter_upwards [hae] with τ hτ
  rw [hτ]
  have hfact : ∑ n ∈ F, a n * shiftedModeND hd3 b L n (torusToBoxND b L τ) =
      halfPhaseND hd3 b L (torusToBoxND b L τ) * ∑ n ∈ F, a n * UnitAddTorus.mFourier n τ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [shiftedModeND_torusToBoxND b hL n τ]; ring
  rw [hfact, norm_mul, norm_halfPhaseND, one_mul]

/-- Exact directional derivative of `shiftedModeND` along basis vector `b j`:
`∂_{b j} φ_n(x) = i * κ_{n, j} * φ_n(x)`. -/
theorem dirDeriv_shiftedModeND (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (n : Fin 3 → ℤ) (j : Fin 3) (x : R3) :
    dirDeriv b j (shiftedModeND hd3 b L n) x =
      Complex.I * (shiftedFreqND hd3 L n j : ℂ) * shiftedModeND hd3 b L n x := by
  let M : R3 →L[ℝ] ℂ := ∑ k : Fin 3, (Complex.I * (shiftedFreqND hd3 L n k : ℂ)) •
    (Complex.ofRealCLM.comp (innerSL ℝ (b k)))
  have hfun : shiftedModeND hd3 b L n = fun y => Complex.exp (M y) := by
    funext y; unfold shiftedModeND
    congr 1
    simp only [M, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  have hfd : HasFDerivAt (fun y => Complex.exp (M y)) (Complex.exp (M x) • M) x := by
    have h1 := (Complex.hasDerivAt_exp (M x)).hasFDerivAt.restrictScalars ℝ
    have h2 := h1.comp x M.hasFDerivAt
    exact h2.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [mul_comm])
  unfold dirDeriv
  rw [hfun, hfd.fderiv, smul_apply, smul_eq_mul]
  have hMj : M (b j) = Complex.I * (shiftedFreqND hd3 L n j : ℂ) := by
    simp only [M, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
    have hi : ∀ k : Fin 3, ⟪b k, b j⟫ = if k = j then 1 else 0 := fun k =>
      (orthonormal_iff_ite.mp b.orthonormal) k j
    simp only [hi, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hMj, mul_comm]

/-- Pointwise bound `‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ≤ exp (√3 / 2 * L * β)` on
`boxSetND b3 L`. -/
theorem norm_cgoSignedPlaneWave_le_on_box (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (σ : ℝ) (hσ : σ ^ 2 = 1) {x : R3} (hx : x ∈ boxSetND b3 L) :
    ‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ≤ Real.exp ((Real.sqrt 3 / 2) * L * cgoBetaND ξ s) :=
      by
  unfold cgoPlaneWaveND
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (Complex.I * evalRND (cgoSignedVec3D ξ s σ) x).re =
      -⟪(cgoSignedVec3D ξ s σ).im, x⟫ := by
    unfold evalRND
    simp [Complex.mul_re]
  rw [hre]
  have hnorm_x : ‖x‖ ≤ (Real.sqrt 3 / 2) * L := by
    have hsq : ‖x‖ ^ 2 ≤ ((Real.sqrt 3 / 2) * L) ^ 2 := by
      have hrep := (b3.repr.norm_map x).symm
      rw [hrep, EuclideanSpace.norm_sq_eq]
      have ht : ∀ j : Fin 3, ‖b3.repr x j‖ ^ 2 ≤ (L / 2) ^ 2 := fun j => by
        rw [b3.repr_apply_apply, Real.norm_eq_abs, sq_abs]
        have hj := hx j
        have habs : |⟪b3 j, x⟫| ≤ L / 2 := abs_le.mpr ⟨by linarith [hj.1], hj.2⟩
        nlinarith [sq_abs ⟪b3 j, x⟫, abs_nonneg ⟪b3 j, x⟫]
      calc ∑ j : Fin 3, ‖b3.repr x j‖ ^ 2
          ≤ ∑ _j : Fin 3, (L / 2) ^ 2 := Finset.sum_le_sum fun j _ => ht j
        _ = 3 * (L / 2) ^ 2 := by simp
        _ = ((Real.sqrt 3 / 2) * L) ^ 2 := by
            ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    have hrhs_nn : 0 ≤ (Real.sqrt 3 / 2) * L := by positivity
    nlinarith [norm_nonneg x]
  have hσa : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  have hnorm_im : ‖(cgoSignedVec3D ξ s σ).im‖ = cgoBetaND ξ s := by
    change ‖(σ * cgoBetaND ξ s) • cgoFrameND hd3 ξ (idx2 hd3)‖ = _
    rw [norm_smul, Real.norm_eq_abs, (cgoFrameND hd3 ξ).orthonormal.1 _, mul_one, abs_mul, hσa,
      one_mul, abs_of_pos (cgoBetaND_pos ξ hs)]
  have hcs : |⟪(cgoSignedVec3D ξ s σ).im, x⟫| ≤ (Real.sqrt 3 / 2) * L * cgoBetaND ξ s := by
    calc |⟪(cgoSignedVec3D ξ s σ).im, x⟫|
        ≤ ‖(cgoSignedVec3D ξ s σ).im‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = cgoBetaND ξ s * ‖x‖ := by rw [hnorm_im]
      _ ≤ cgoBetaND ξ s * ((Real.sqrt 3 / 2) * L) :=
          mul_le_mul_of_nonneg_left hnorm_x (cgoBetaND_pos ξ hs).le
      _ = (Real.sqrt 3 / 2) * L * cgoBetaND ξ s := by ring
  linarith [neg_abs_le ⟪(cgoSignedVec3D ξ s σ).im, x⟫, abs_neg ⟪(cgoSignedVec3D ξ s σ).im, x⟫]

/-- For an isotropic `C²` conductivity `γ > 0` and any `C²` function `v : R3 → ℂ`,
`divAnisoOpND b3 (anisoRealToC (isoMat3 γ)) (γ^{-1/2} v) x = √γ(x) (Δ v(x) - q(x) v(x))`. -/
theorem divAnisoOpND_isoMat3_liouville {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x)
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v) (x : R3) :
    divAnisoOpND b3 (anisoRealToC (isoMat3 γ)) (fun z => (realCondSqrt γ z)⁻¹ * v z) x =
      realCondSqrt γ x * (laplacian v x - liouvillePotentialReal γ x * v x) := by
  let s : R3 → ℂ := realCondSqrt γ
  have hs : ContDiff ℝ 2 s := contDiff_realCondSqrt hγ hγpos
  have hsne : ∀ z, s z ≠ 0 := realCondSqrt_ne_zero hγpos
  have hsinv : ContDiff ℝ 2 (fun z => (s z)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (hsne z)).comp z hs.contDiffAt
  have hu : ContDiff ℝ 2 (fun z => (s z)⁻¹ * v z) := hsinv.mul hv
  have hdiv_eq : divAnisoOpND b3 (anisoRealToC (isoMat3 γ)) (fun z => (s z)⁻¹ * v z) x =
      divCondOpND b3 (fun z => s z ^ 2) (fun z => (s z)⁻¹ * v z) x := by
    unfold divAnisoOpND divCondOpND
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; funext y
    have hsq : ((γ y : ℝ) : ℂ) = s y ^ 2 := by
      dsimp only [s, realCondSqrt]; norm_cast; exact (Real.sq_sqrt (hγpos y).le).symm
    have ht : ∀ j : Fin 3,
        anisoRealToC (isoMat3 γ) y i j * dirDeriv b3 j (fun z => (s z)⁻¹ * v z) y =
          if j = i then s y ^ 2 * dirDeriv b3 i (fun z => (s z)⁻¹ * v z) y else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [anisoRealToC, isoMat3_apply, hsq]
      · have hij : i ≠ j := Ne.symm hji; simp [anisoRealToC, isoMat3_apply, hji, hij]
    simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hdiv_eq, divCondOpND_sq_eq_liouville b3 hs hu x]
  have hmul : (fun z => s z * ((s z)⁻¹ * v z)) = v := funext fun z => by
    have hne := hsne z; field_simp [hne]
  rw [hmul]
  unfold liouvillePotentialReal liouvillePotential
  dsimp only [s]
  have hne : realCondSqrt γ x ≠ 0 := hsne x
  field_simp [hne]

/-- Standalone `L²(Q_L)` gradient bound for any finite-Fourier 3D CGO wave `v = cgoFinWave3D`. -/
theorem cgo_fin_wave_grad_L2_le_3D (ξ : R3) {L s σ ρ_sq G_sq : ℝ}
    (hL : 0 < L) (hs : 0 < s) (hσ : σ ^ 2 = 1) (F : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℂ)
    (hc_sum : ∑ n ∈ F, ‖c n‖ ^ 2 ≤ ρ_sq)
    (hgrad_sum : ∑ n ∈ F, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2 ≤ G_sq) :
    ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j (cgoFinWave3D ξ s (2 * L) σ F c) x‖ ^ 2 ≤
      2 * Real.exp (Real.sqrt 3 * L * cgoBetaND ξ s) * (2 * L) ^ 3 *
        (4 * (cgoBetaND ξ s) ^ 2 * (1 + ρ_sq) + G_sq) := by
  have h2L : 0 < 2 * L := by positivity
  set b := cgoFrameND hd3 ξ
  set β := cgoBetaND ξ s
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  let v := cgoFinWave3D ξ s (2 * L) σ F c
  let ψ := cgoFinRem3D ξ (2 * L) F c
  have hψ_sm : ContDiff ℝ 2 ψ := (contDiff_cgoFinRem3D ξ (2 * L) F c).of_le (by simp)
  have hv_sm : ContDiff ℝ 2 v := (contDiff_cgoFinWave3D ξ s (2 * L) σ F c).of_le (by simp)
  have hdir_v : ∀ (j : Fin 3) (x : R3),
      dirDeriv b j v x = cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x *
        (Complex.I * evalRND (cgoSignedVec3D ξ s σ) (b j) * (1 + ψ x) + dirDeriv b j ψ x) := by
    intro j x
    unfold v cgoFinWave3D
    rw [dirDeriv_mul b j ((contDiff_cgoPlaneWaveND _).differentiable (by simp) x)
      ((contDiff_const.add hψ_sm).differentiable (by norm_num) x),
      dirDeriv_cgoPlaneWaveND b j (cgoSignedVec3D ξ s σ) x,
      dirDeriv_add b j (differentiableAt_const (1 : ℂ)) (hψ_sm.differentiable (by norm_num) x)]
    have hd1 : dirDeriv b j (fun _ : R3 => (1 : ℂ)) x = 0 := by unfold dirDeriv; simp
    rw [hd1, zero_add]; ring
  have hsum_z : ∑ j : Fin 3, ‖Complex.I * evalRND (cgoSignedVec3D ξ s σ) (b j)‖ ^ 2 = 2 * β ^ 2 :=
    by
    have hre : ∑ j : Fin 3, ⟪(cgoSignedVec3D ξ s σ).re, b j⟫ ^ 2 = β ^ 2 := by
      have h := (b.repr.norm_map (cgoSignedVec3D ξ s σ).re).symm
      rw [norm_re_cgoSignedVec3D ξ hs σ hσ] at h
      change β = ‖b.repr (cgoSignedVec3D ξ s σ).re‖ at h
      rw [h, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs, real_inner_comm]
    have him : ∑ j : Fin 3, ⟪(cgoSignedVec3D ξ s σ).im, b j⟫ ^ 2 = β ^ 2 := by
      have hσa : |σ| = 1 := by
        have h2 : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
        nlinarith [abs_nonneg σ]
      have hni : ‖(cgoSignedVec3D ξ s σ).im‖ = β := by
        change ‖(σ * β) • b (idx2 hd3)‖ = _
        rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 _, mul_one, abs_mul, hσa, one_mul,
          abs_of_pos hβ]
      have h := (b.repr.norm_map (cgoSignedVec3D ξ s σ).im).symm
      rw [hni] at h
      rw [h, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs, real_inner_comm]
    have hterm : ∀ j : Fin 3, ‖Complex.I * evalRND (cgoSignedVec3D ξ s σ) (b j)‖ ^ 2 =
        ⟪(cgoSignedVec3D ξ s σ).re, b j⟫ ^ 2 + ⟪(cgoSignedVec3D ξ s σ).im, b j⟫ ^ 2 := fun j => by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.sq_norm, Complex.normSq_apply]
      unfold evalRND
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sq]
    simp_rw [hterm, Finset.sum_add_distrib, hre, him]; ring
  have hsq2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
    nlinarith [sq_nonneg (a - b)]
  have hpt : ∀ x ∈ boxSetND b3 L,
      ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2 ≤
        2 * Real.exp (Real.sqrt 3 * L * β) *
          (4 * β ^ 2 * (1 + ‖ψ x‖ ^ 2) + ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2) := by
    intro x hx
    rw [show (∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) = ∑ j : Fin 3, ‖dirDeriv b j v x‖ ^ 2 from
      sum_sq_norm_clm_orthonormal b3 b (fderiv ℝ v x)]
    have hw_sq : ‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ^ 2 ≤ Real.exp (Real.sqrt 3 * L * β) :=
      by
      have hw := norm_cgoSignedPlaneWave_le_on_box ξ hs hL σ hσ hx
      calc ‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ^ 2
          ≤ (Real.exp ((Real.sqrt 3 / 2) * L * β)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
        _ = Real.exp (Real.sqrt 3 * L * β) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hsum_bd : ∑ j : Fin 3, ‖dirDeriv b j v x‖ ^ 2 ≤
        Real.exp (Real.sqrt 3 * L * β) *
          ∑ j : Fin 3, 2 * (‖Complex.I * evalRND (cgoSignedVec3D ξ s σ) (b j)‖ ^ 2 *
            ‖1 + ψ x‖ ^ 2 + ‖dirDeriv b j ψ x‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hdir_v j x, norm_mul, mul_pow]
      have htri : ‖Complex.I * evalRND (cgoSignedVec3D ξ s σ) (b j) * (1 + ψ x) +
          dirDeriv b j ψ x‖ ^ 2 ≤
          2 * (‖Complex.I * evalRND (cgoSignedVec3D ξ s σ) (b j)‖ ^ 2 * ‖1 + ψ x‖ ^ 2 +
            ‖dirDeriv b j ψ x‖ ^ 2) := by
        have h1 := norm_add_le (Complex.I * evalRND (cgoSignedVec3D ξ s σ) (b j) * (1 + ψ x))
          (dirDeriv b j ψ x)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [norm_mul] at h2
        have h3 := h2.trans (hsq2 _ _)
        rw [mul_pow] at h3
        exact h3
      exact mul_le_mul hw_sq htri (sq_nonneg _) (Real.exp_nonneg _)
    have h1ψ : ‖1 + ψ x‖ ^ 2 ≤ 2 * (1 + ‖ψ x‖ ^ 2) := by
      have h1 := norm_add_le (1 : ℂ) (ψ x)
      rw [norm_one] at h1
      have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hsq2 1 ‖ψ x‖)
      simpa [one_pow] using h2
    refine hsum_bd.trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_z]
    have hle : 2 * β ^ 2 * ‖1 + ψ x‖ ^ 2 ≤ 4 * β ^ 2 * (1 + ‖ψ x‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left h1ψ (by positivity)).trans_eq (by ring)
    have hsum2 := add_le_add hle (le_refl (∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum2 (by norm_num))
      (Real.exp_nonneg (Real.sqrt 3 * L * β))).trans_eq (by ring)
  have hcont_g : Continuous (fun x => 4 * β ^ 2 * (1 + ‖ψ x‖ ^ 2) +
      ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2) :=
    (continuous_const.mul (continuous_const.add (hψ_sm.continuous.norm.pow 2))).add
      (continuous_finsetSum _ fun j _ => (continuous_dirDeriv b j hψ_sm).norm.pow 2)
  have hcont_lhs : Continuous (fun x => ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) :=
    continuous_finsetSum _ fun j _ => (continuous_dirDeriv b3 j hv_sm).norm.pow 2
  have hint1 : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2 ≤
      2 * Real.exp (Real.sqrt 3 * L * β) *
        ∫ x in boxSetND b3 L, (4 * β ^ 2 * (1 + ‖ψ x‖ ^ 2) +
          ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_boxSetND_real_of_continuous b3 L hcont_lhs)
      (integrableOn_boxSetND_real_of_continuous b3 L (continuous_const.mul hcont_g))
      (measurableSet_boxSetND b3 L) hpt
  have hint2 := setIntegral_boxSetND_b3_le_torus ξ hL hcont_g (fun x => by positivity)
  have hdir_ψ : ∀ (j : Fin 3) (x : R3),
      dirDeriv b j ψ x = ∑ n ∈ F, (Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) * c n) *
        shiftedModeND hd3 b (2 * L) n x := by
    intro j x
    unfold ψ cgoFinRem3D dirDeriv
    rw [fderiv_fun_sum fun n _ => (contDiff_const.mul
      (contDiff_shiftedModeND b (2 * L) n)).differentiable (by simp) x,
      FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [fderiv_const_mul ((contDiff_shiftedModeND b (2 * L) n).differentiable (by simp) x),
      smul_apply, smul_eq_mul]
    have hd := dirDeriv_shiftedModeND b (2 * L) n j x
    unfold dirDeriv at hd
    rw [hd]; ring
  have htor_ψ : ∫ τ, ‖ψ (torusToBoxND b (2 * L) τ)‖ ^ 2 ∂(torusMeasureND 3) ≤ ρ_sq := by
    dsimp only [ψ, cgoFinRem3D]
    rw [integral_norm_sq_finSum_shiftedMode_torus b h2L F c]; exact hc_sum
  have hmode_norm : ∀ (n : Fin 3 → ℤ) (τ : UnitAddTorus (Fin 3)),
      ‖shiftedModeND hd3 b (2 * L) n (torusToBoxND b (2 * L) τ)‖ = 1 := fun n τ => by
    rw [shiftedModeND_torusToBoxND b h2L n τ, norm_mul, norm_halfPhaseND, one_mul]
    simp [UnitAddTorus.mFourier]
  have hint_j : ∀ j : Fin 3,
      Integrable (fun τ => ‖dirDeriv b j ψ (torusToBoxND b (2 * L) τ)‖ ^ 2)
        (torusMeasureND 3) := fun j => by
    have hc : Continuous (fun x => ‖dirDeriv b j ψ x‖ ^ 2) :=
      (continuous_dirDeriv b j hψ_sm).norm.pow 2
    refine (integrable_const ((∑ n ∈ F, ‖Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) *
      c n‖) ^ 2)).mono'
      (hc.aestronglyMeasurable.comp_measurable (measurable_torusToBoxND b (2 * L)))
      (Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hdir_ψ j]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ =>
      ?_)) 2
    rw [norm_mul, hmode_norm n τ, mul_one]
  have htor_dψ : ∫ τ, ∑ j : Fin 3, ‖dirDeriv b j ψ (torusToBoxND b (2 * L) τ)‖ ^ 2
      ∂(torusMeasureND 3) ≤ G_sq := by
    rw [integral_finsetSum _ fun j _ => hint_j j]
    have hterm_j : ∀ j : Fin 3,
        ∫ τ, ‖dirDeriv b j ψ (torusToBoxND b (2 * L) τ)‖ ^ 2 ∂(torusMeasureND 3) =
          ∑ n ∈ F, (shiftedFreqND hd3 (2 * L) n j) ^ 2 * ‖c n‖ ^ 2 := fun j => by
      simp_rw [hdir_ψ j]
      rw [integral_norm_sq_finSum_shiftedMode_torus b h2L F]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    simp_rw [hterm_j]
    rw [Finset.sum_comm]
    refine le_trans ?_ hgrad_sum
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← Finset.sum_mul, ← norm_sq_shiftedFreqVec3D ξ (2 * L) n]
  have hint_tor_sum : ∫ τ, (4 * β ^ 2 * (1 + ‖ψ (torusToBoxND b (2 * L) τ)‖ ^ 2) +
        ∑ j : Fin 3, ‖dirDeriv b j ψ (torusToBoxND b (2 * L) τ)‖ ^ 2) ∂(torusMeasureND 3) ≤
      4 * β ^ 2 * (1 + ρ_sq) + G_sq := by
    have hi1 : Integrable (fun τ => ‖ψ (torusToBoxND b (2 * L) τ)‖ ^ 2) (torusMeasureND 3) := by
      refine (integrable_const ((∑ n ∈ F, ‖c n‖) ^ 2)).mono'
        ((hψ_sm.continuous.norm.pow 2).aestronglyMeasurable.comp_measurable
          (measurable_torusToBoxND b (2 * L)))
        (Eventually.of_forall fun τ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _
        => ?_)) 2
      rw [norm_mul, hmode_norm n τ, mul_one]
    have hi1_m : Integrable (fun τ => 4 * β ^ 2 * (1 + ‖ψ (torusToBoxND b (2 * L) τ)‖ ^ 2))
        (torusMeasureND 3) :=
      ((integrable_const (1 : ℝ)).add hi1).const_mul (4 * β ^ 2)
    have hi2 : Integrable (fun τ => ∑ j : Fin 3, ‖dirDeriv b j ψ (torusToBoxND b (2 * L) τ)‖ ^ 2)
        (torusMeasureND 3) :=
      integrable_finsetSum _ fun j _ => hint_j j
    rw [integral_add hi1_m hi2, integral_const_mul, integral_add (integrable_const (1 : ℝ)) hi1,
      integral_const, show (torusMeasureND 3).real Set.univ = 1 by simp [Measure.real], one_smul]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl htor_ψ) (by positivity))
      htor_dψ
  calc ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2
      ≤ 2 * Real.exp (Real.sqrt 3 * L * β) * ((2 * L) ^ 3 * (4 * β ^ 2 * (1 + ρ_sq) + G_sq)) :=
        hint1.trans (mul_le_mul_of_nonneg_left
          (hint2.trans (mul_le_mul_of_nonneg_left hint_tor_sum (by positivity))) (by positivity))
    _ = _ := by ring

private lemma sq_add_le_two_mul_sq_early (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma integrable_comp_torusToBoxND_of_continuous (b : OrthonormalBasis (Fin 3) ℝ R3)
    {L : ℝ} (hL : 0 < L) {g : R3 → ℝ} (hg : Continuous g) :
    Integrable (fun τ => g (torusToBoxND b L τ)) (torusMeasureND 3) := by
  have hsub : Set.range (torusToBoxND b L) ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * L) := by
    rintro _ ⟨τ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖torusToBoxND b L τ‖ ^ 2 ≤ (Real.sqrt 3 * L) ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      have ht : ∀ j : Fin 3, ‖b.repr (torusToBoxND b L τ) j‖ ^ 2 ≤ L ^ 2 := fun j => by
        have hcoord : b.repr (torusToBoxND b L τ) j =
            L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j := by
          unfold torusToBoxND; rw [LinearIsometryEquiv.apply_symm_apply]
        rw [hcoord, Real.norm_eq_abs, sq_abs]
        have hI := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).2 j
        have habs : |(UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j| ≤
            1 := abs_le.mpr ⟨by linarith [hI.1], by linarith [hI.2]⟩
        have hsq1 : ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j) ^ 2
            ≤ 1 := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2)
        rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hsq1 (sq_nonneg L)).trans_eq (mul_one _)
      calc ∑ j : Fin 3, ‖b.repr (torusToBoxND b L τ) j‖ ^ 2
          ≤ ∑ _j : Fin 3, L ^ 2 := Finset.sum_le_sum fun j _ => ht j
        _ = 3 * L ^ 2 := by simp
        _ = (Real.sqrt 3 * L) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : R3) (Real.sqrt 3 * L)).exists_bound_of_continuousOn
    hg.continuousOn
  have hcomp : AEStronglyMeasurable (fun τ => g (torusToBoxND b L τ)) (torusMeasureND 3) :=
    hg.aestronglyMeasurable.comp_measurable (measurable_torusToBoxND b L)
  refine (integrable_const (max B 0)).mono' hcomp (Eventually.of_forall fun τ => ?_)
  exact (hB _ (hsub ⟨τ, rfl⟩)).trans (le_max_left _ _)

/-- **Existence of Arbitrarily Accurate Smooth `C²` Finite-Fourier CGO Quasimodes (`3D`):**
for any positive `C²` conductivity `γ` equal to `1` outside `X ⊆ closedBall 0 R` (`2 R < L`),
bounded in `[c_min, C_max]` with `‖liouvillePotentialReal γ‖_∞ ≤ M`, any `ξ ∈ ℝ³`, `σ ∈ {-1, 1}`,
`s > L * M / π`, and any target residual tolerance `ε > 0`, there exists a finite Fourier set
`F : Finset (Fin 3 → ℤ)` and coefficients `c : (Fin 3 → ℤ) → ℂ` such that
`v := cgoFinWave3D ξ s (2 * L) σ F c` and `u := (realCondSqrt γ)⁻¹ * v` satisfy:
1. `∫_{Q_L} ‖div(γ ∇ u)‖² ≤ ε`,
2. `∫_{Q_L} ‖cgoFinRem3D ξ (2 * L) F c‖² ≤ (2 * L)³ * (L * M / (π * s - L * M))²`,
3. `∫_{Q_L} ∑ j, ‖∂_j v‖²` is bounded by an explicit `F`-independent polynomial times
   `exp (√3 * L * β)`. -/
theorem cgo_fin_quasimode_exists_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M : ℝ} (hR : 0 < R) (_hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) (hM : 0 ≤ M)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x)
    (hsupp : tsupport (fun x => γ x - 1) ⊆ X)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hq_le : ∀ x, ‖liouvillePotentialReal γ x‖ ≤ M)
    (ξ : R3) {s : ℝ} (hs : 0 < s) (hs_big : L * M / Real.pi < s)
    (σ : ℝ) (hσ : σ ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ),
      let v := cgoFinWave3D ξ s (2 * L) σ F c
      let u := fun x => (realCondSqrt γ x)⁻¹ * v x
      let ρ_rem := L * M / (Real.pi * s - L * M)
      let G_mult := max (3 * L / Real.pi) (1 / cgoBetaND ξ s)
      (∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC (isoMat3 γ)) u x‖ ^ 2 ≤ ε) ∧
      (∫ x in boxSetND b3 L, ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2 ≤ (2 * L) ^ 3 * ρ_rem ^ 2) ∧
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2 ≤
        2 * Real.exp (Real.sqrt 3 * L * cgoBetaND ξ s) * (2 * L) ^ 3 *
          (4 * (cgoBetaND ξ s) ^ 2 * (1 + ρ_rem ^ 2) + G_mult ^ 2 * (M * (1 + ρ_rem)) ^ 2)) := by
  have hL : 0 < L := by linarith
  have h2L : 0 < 2 * L := by positivity
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  set b := cgoFrameND hd3 ξ
  set β := cgoBetaND ξ s
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  set ρ_rem := L * M / (Real.pi * s - L * M)
  have hden_pos : 0 < Real.pi * s - L * M := by
    have h1 := (div_lt_iff₀ Real.pi_pos).mp hs_big; linarith
  have hρ_nn : 0 ≤ ρ_rem := by positivity
  have hq_cont : Continuous (fun x => -liouvillePotentialReal γ x) := by
    have hs_cd := contDiff_realCondSqrt hγ hγpos
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt γ))]
      exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hs_cd
    exact (hl.div hs_cd.continuous (realCondSqrt_ne_zero hγpos)).neg
  have hq_mem : MemLp (fun x => -liouvillePotentialReal γ x) ⊤ (volume.restrict X) :=
    memLp_top_of_bound hq_cont.aestronglyMeasurable M (Eventually.of_forall fun x => by
      rw [norm_neg]; exact hq_le x)
  let qNeg : LInfRd 3 X := hq_mem.toLp _
  have hqNeg_norm : ‖qNeg‖ ≤ M := by
    rw [Lp.norm_toLp, eLpNorm_exponent_top]
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => by
          rw [norm_neg]; exact hq_le x))).trans_eq (ENNReal.toReal_ofReal hM)
    · exact hq_cont.aestronglyMeasurable
  have hqNeg_ae : (qNeg : R3 → ℂ) =ᵐ[volume.restrict X] fun x => -liouvillePotentialReal γ x :=
    hq_mem.coeFn_toLp
  let G_op := faddeevSignedTorusOp3D ξ hs h2L σ hσ
  let M_op := torusContrastMulCLMND 1 hX qNeg b h2L
  let T := G_op * M_op
  let src := torusSourceND hd3 1 hX qNeg b h2L
  have hT_le : ‖T‖ ≤ L * M / (Real.pi * s) := by
    calc ‖T‖ ≤ ‖G_op‖ * ‖M_op‖ := norm_mul_le G_op M_op
      _ ≤ (2 * L / (2 * Real.pi * s)) * (1 ^ 2 * ‖qNeg‖) :=
          mul_le_mul (norm_faddeevSignedTorusOp3D_le ξ hs h2L σ hσ)
            (norm_torusContrastMulCLMND_le 1 hX qNeg b h2L) (norm_nonneg _) (by positivity)
      _ ≤ (2 * L / (2 * Real.pi * s)) * M := by
          rw [one_pow, one_mul]
          exact mul_le_mul_of_nonneg_left hqNeg_norm (by positivity)
      _ = L * M / (Real.pi * s) := by field_simp [Real.pi_pos.ne', hs.ne']
  have hT_lt : ‖T‖ < 1 := hT_le.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  let r : L2TorusND 3 := neumannInverse T (G_op src)
  let f : L2TorusND 3 := M_op r + src
  have hr_eq : r = G_op f := by
    have hsol := neumannInverse_solves hT_lt (G_op src)
    change r - G_op (M_op r) = G_op src at hsol
    rw [map_add, ← hsol]; abel
  have hr_norm : ‖r‖ ≤ ρ_rem := by
    have hq_lt : L * M / (Real.pi * s) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have h1q : 0 < 1 - L * M / (Real.pi * s) := sub_pos.mpr hq_lt
    have hsrc_le : ‖G_op src‖ ≤ L * M / (Real.pi * s) := by
      calc ‖G_op src‖ ≤ ‖G_op‖ * ‖src‖ := G_op.le_opNorm src
        _ ≤ (2 * L / (2 * Real.pi * s)) * (1 ^ 2 * ‖qNeg‖) :=
            mul_le_mul (norm_faddeevSignedTorusOp3D_le ξ hs h2L σ hσ)
              (norm_torusSourceND_le hd3 1 hX qNeg b h2L) (norm_nonneg _) (by positivity)
        _ ≤ (2 * L / (2 * Real.pi * s)) * M := by
            rw [one_pow, one_mul]
            exact mul_le_mul_of_nonneg_left hqNeg_norm (by positivity)
        _ = L * M / (Real.pi * s) := by field_simp [Real.pi_pos.ne', hs.ne']
    calc ‖r‖ ≤ ‖neumannInverse T‖ * ‖G_op src‖ := (neumannInverse T).le_opNorm _
      _ ≤ (1 - ‖T‖)⁻¹ * (L * M / (Real.pi * s)) :=
          mul_le_mul (norm_neumannInverse_le hT_lt) hsrc_le (norm_nonneg _)
            (inv_nonneg.mpr (sub_pos.mpr hT_lt).le)
      _ ≤ (1 - L * M / (Real.pi * s))⁻¹ * (L * M / (Real.pi * s)) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ h1q (by linarith)) (by positivity)
      _ = ρ_rem := by
          dsimp only [ρ_rem]
          field_simp [Real.pi_pos.ne', hs.ne', hden_pos.ne']
  have hf_norm : ‖f‖ ≤ M * (1 + ρ_rem) := by
    calc ‖f‖ ≤ ‖M_op r‖ + ‖src‖ := norm_add_le _ _
      _ ≤ ‖M_op‖ * ‖r‖ + 1 ^ 2 * ‖qNeg‖ :=
          add_le_add (M_op.le_opNorm r) (norm_torusSourceND_le hd3 1 hX qNeg b h2L)
      _ ≤ (1 ^ 2 * ‖qNeg‖) * ‖r‖ + 1 ^ 2 * ‖qNeg‖ :=
          add_le_add (mul_le_mul_of_nonneg_right
            (norm_torusContrastMulCLMND_le 1 hX qNeg b h2L) (norm_nonneg _)) le_rfl
      _ ≤ M * ρ_rem + M := by
          rw [one_pow, one_mul]
          exact add_le_add (mul_le_mul hqNeg_norm hr_norm (norm_nonneg _) hM) hqNeg_norm
      _ = M * (1 + ρ_rem) := by ring
  let c : (Fin 3 → ℤ) → ℂ := fun n => (UnitAddTorus.mFourierBasis (d := Fin 3)).repr r n
  let fh : (Fin 3 → ℤ) → ℂ := fun n => (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n
  have hcf : ∀ n : Fin 3 → ℤ, faddeevSignedEig3D ξ s (2 * L) σ n * c n = fh n := fun n => by
    have hlam_ne : faddeevSignedEig3D ξ s (2 * L) σ n ≠ 0 := by
      intro h0
      have hge := norm_faddeevSignedEig3D_ge_beta ξ hs h2L σ hσ n
      rw [h0, norm_zero] at hge
      have hpos : 0 < 2 * Real.pi * β / (2 * L) := by positivity
      linarith
    have hrep : c n = (faddeevSignedEig3D ξ s (2 * L) σ n)⁻¹ * fh n := by
      dsimp only [c, fh]; rw [hr_eq]; exact faddeevSignedTorusOp3D_repr ξ hs h2L σ hσ f n
    rw [hrep, ← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]
  -- Choose finite F such that both Fourier tail errors ‖f - f_F‖ and ‖r - r_F‖ are tiny.
  set K_res : ℝ := C_max * Real.exp (Real.sqrt 3 * L * β) * (2 * L) ^ 3 * (2 * (1 + M ^ 2))
  have hK_pos : 0 < K_res := by positivity
  set δ : ℝ := Real.sqrt (ε / K_res)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hK_pos)
  have hsum_r : Tendsto (fun s : Finset (Fin 3 → ℤ) =>
      ∑ n ∈ s, c n • UnitAddTorus.mFourierBasis (d := Fin 3) n) atTop (𝓝 r) :=
    (UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr r
  have hsum_f : Tendsto (fun s : Finset (Fin 3 → ℤ) =>
      ∑ n ∈ s, fh n • UnitAddTorus.mFourierBasis (d := Fin 3) n) atTop (𝓝 f) :=
    (UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr f
  obtain ⟨F₁, hF₁⟩ := Metric.tendsto_atTop.mp hsum_r δ hδ
  obtain ⟨F₂, hF₂⟩ := Metric.tendsto_atTop.mp hsum_f δ hδ
  classical
  let F : Finset (Fin 3 → ℤ) := F₁ ∪ F₂
  have hr_tail : ‖(∑ n ∈ F, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n) - r‖ < δ := by
    have h := hF₁ F Finset.subset_union_left
    rw [dist_eq_norm] at h
    simpa [c, UnitAddTorus.coe_mFourierBasis] using h
  have hf_tail : ‖(∑ n ∈ F, fh n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n) - f‖ < δ := by
    have h := hF₂ F Finset.subset_union_right
    rw [dist_eq_norm] at h
    simpa [fh, UnitAddTorus.coe_mFourierBasis] using h
  refine ⟨F, c, ?_, ?_, ?_⟩
  · -- Goal 1: PDE residual ≤ ε
    let v := cgoFinWave3D ξ s (2 * L) σ F c
    let u := fun x => (realCondSqrt γ x)⁻¹ * v x
    have hv_sm : ContDiff ℝ 2 v := (contDiff_cgoFinWave3D ξ s (2 * L) σ F c).of_le (by simp)
    have hu_sm : ContDiff ℝ 2 u := by
      have hs_cd := contDiff_realCondSqrt hγ hγpos
      have hsinv : ContDiff ℝ 2 (fun z => (realCondSqrt γ z)⁻¹) := by
        rw [contDiff_iff_contDiffAt]; intro z
        exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hγpos z)).comp z hs_cd.contDiffAt
      exact hsinv.mul hv_sm
    let rF : L2TorusND 3 := ∑ n ∈ F, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n
    let fF : L2TorusND 3 := ∑ n ∈ F, fh n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n
    have hdiv_pt : ∀ x ∈ boxSetND b3 L,
        ‖divAnisoOpND b3 (anisoRealToC (isoMat3 γ)) u x‖ ^ 2 ≤
          C_max * Real.exp (Real.sqrt 3 * L * β) *
            ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
              liouvillePotentialReal γ x * (1 + cgoFinRem3D ξ (2 * L) F c x)‖ ^ 2 := by
      intro x hx
      rw [divAnisoOpND_isoMat3_liouville hγ hγpos hv_sm x]
      have hlap := laplacian_cgoFinWave3D ξ s (2 * L) σ hσ F c x
      simp_rw [hcf] at hlap
      have hfact : laplacian v x - liouvillePotentialReal γ x * v x =
          cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x *
            (-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
              liouvillePotentialReal γ x * (1 + cgoFinRem3D ξ (2 * L) F c x)) := by
        dsimp only [v] at hlap ⊢
        rw [hlap]; unfold cgoFinWave3D; ring
      rw [hfact, norm_mul, norm_mul, mul_pow, mul_pow]
      have hs_sq : ‖realCondSqrt γ x‖ ^ 2 ≤ C_max := by
        unfold realCondSqrt
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hγpos x).le]
        exact (hbnd x).2
      have hw_sq : ‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ^ 2 ≤
          Real.exp (Real.sqrt 3 * L * β) := by
        have hw := norm_cgoSignedPlaneWave_le_on_box ξ hs hL σ hσ hx
        calc ‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ^ 2
            ≤ (Real.exp ((Real.sqrt 3 / 2) * L * β)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hw 2
          _ = Real.exp (Real.sqrt 3 * L * β) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hprod : ‖realCondSqrt γ x‖ ^ 2 * ‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ^ 2 ≤
          C_max * Real.exp (Real.sqrt 3 * L * β) :=
        mul_le_mul hs_sq hw_sq (sq_nonneg _) hC_pos.le
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
    have hcont_lhs : Continuous (fun x => ‖divAnisoOpND b3 (anisoRealToC (isoMat3 γ)) u x‖ ^ 2) :=
      by
      have hd : Continuous (divAnisoOpND b3 (anisoRealToC (isoMat3 γ)) u) := by
        have hfun : divAnisoOpND b3 (anisoRealToC (isoMat3 γ)) u =
            fun x => realCondSqrt γ x * (laplacian v x - liouvillePotentialReal γ x * v x) :=
          funext fun x => divAnisoOpND_isoMat3_liouville hγ hγpos hv_sm x
        rw [hfun]
        have hl : Continuous (laplacian v) := by
          rw [funext (laplacian_eq_sum_dirDeriv2 b3 v)]
          exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hv_sm
        have hqc : Continuous (liouvillePotentialReal γ) := by
          simpa using hq_cont.neg
        exact (contDiff_realCondSqrt hγ hγpos).continuous.mul (hl.sub (hqc.mul hv_sm.continuous))
      exact hd.norm.pow 2
    have hcont_rem : Continuous (fun x =>
        ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
          liouvillePotentialReal γ x * (1 + cgoFinRem3D ξ (2 * L) F c x)‖ ^ 2) := by
      have h1 : Continuous (fun x => ∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) :=
        continuous_finsetSum _ fun n _ => continuous_const.mul (contDiff_shiftedModeND b (2 *
          L) n).continuous
      have hqc : Continuous (liouvillePotentialReal γ) := by simpa using hq_cont.neg
      exact (h1.neg.sub (hqc.mul (continuous_const.add
        (contDiff_cgoFinRem3D ξ (2 * L) F c).continuous))).norm.pow 2
    have hstep1 : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC (isoMat3 γ)) u x‖ ^ 2 ≤
        C_max * Real.exp (Real.sqrt 3 * L * β) *
          ∫ x in boxSetND b3 L,
            ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x) -
              liouvillePotentialReal γ x * (1 + cgoFinRem3D ξ (2 * L) F c x)‖ ^ 2 := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (integrableOn_boxSetND_real_of_continuous b3 L hcont_lhs)
        (integrableOn_boxSetND_real_of_continuous b3 L (continuous_const.mul hcont_rem))
        (measurableSet_boxSetND b3 L) hdiv_pt
    have hstep2 := setIntegral_boxSetND_b3_le_torus ξ hL hcont_rem (fun _ => sq_nonneg _)
    -- Relate the torus integrand to ‖(fF - f) τ‖ and ‖(rF - r) τ‖ a.e.
    have hae_fin : ∀ (a : (Fin 3 → ℤ) → ℂ) (gF : L2TorusND 3),
        gF = ∑ n ∈ F, a n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n →
        (fun τ => (gF : UnitAddTorus (Fin 3) → ℂ) τ) =ᵐ[torusMeasureND 3]
          fun τ => ∑ n ∈ F, a n * UnitAddTorus.mFourier n τ := by
      intro a gF hgF; subst hgF
      induction F using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℂ 2 (torusMeasureND 3)
      | @insert k s hk ih =>
        simp only [Finset.sum_insert hk] at ih ⊢
        filter_upwards [Lp.coeFn_add (a k • UnitAddTorus.mFourierLp (d := Fin 3) 2 k) _,
          Lp.coeFn_smul (a k) (UnitAddTorus.mFourierLp (d := Fin 3) 2 k),
          UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 k, ih] with τ ha hs hm hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hs ⊢
        rw [ha, hs, hm, hi]
    have hae_rF := hae_fin c rF rfl
    have hae_fF := hae_fin fh fF rfl
    have hae_q_torus : ∀ᵐ τ ∂(torusMeasureND 3),
        torusContrastFunND 1 qNeg b (2 * L) τ =
          -liouvillePotentialReal γ (torusToBoxND b (2 * L) τ) := by
      have hmap := map_torusToBoxND_eq b h2L
      have hq_ae_box : ∀ᵐ x ∂((volume : Measure R3).restrict (boxSetND b (2 * L))),
          (((1 : ℝ) ^ 2 : ℝ) : ℂ) * X.indicator (qNeg : R3 → ℂ) x =
            -liouvillePotentialReal γ x := by
        have h1 : ∀ᵐ x ∂volume, x ∈ X → (qNeg : R3 → ℂ) x = -liouvillePotentialReal γ x :=
          (ae_restrict_iff' hX).mp hqNeg_ae
        refine ae_restrict_of_ae ?_
        filter_upwards [h1] with x hx
        by_cases hxX : x ∈ X
        · simp [hxX, hx hxX]
        · have h0 := liouvillePotentialReal_eq_zero_of_notMem_tsupport (fun h => hxX (hsupp h))
          simp [hxX, h0]
      have hq_ae_map : ∀ᵐ x ∂(Measure.map (torusToBoxND b (2 * L)) (torusMeasureND 3)),
          (((1 : ℝ) ^ 2 : ℝ) : ℂ) * X.indicator (qNeg : R3 → ℂ) x =
            -liouvillePotentialReal γ x := by
        rw [hmap, ae_iff, smul_apply, ae_iff.mp hq_ae_box, smul_zero]
      exact ae_of_ae_map (measurable_torusToBoxND b (2 * L)).aemeasurable hq_ae_map
    have hae_f_def : ∀ᵐ τ ∂(torusMeasureND 3),
        (f : UnitAddTorus (Fin 3) → ℂ) τ =
          torusContrastFunND 1 qNeg b (2 * L) τ * (r : UnitAddTorus (Fin 3) → ℂ) τ +
            conj (halfPhaseND hd3 b (2 * L) (torusToBoxND b (2 * L) τ)) *
              torusContrastFunND 1 qNeg b (2 * L) τ := by
      have hf_add := Lp.coeFn_add (M_op r) src
      have hMr : (M_op r : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
          fun τ => torusContrastFunND 1 qNeg b (2 * L) τ * (r : UnitAddTorus (Fin 3) → ℂ) τ :=
        (memLp_torusContrastFunND_mul 1 hX qNeg b h2L r).coeFn_toLp
      have hsrc_ae : (src : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
          fun τ => conj (halfPhaseND hd3 b (2 * L) (torusToBoxND b (2 * L) τ)) *
            torusContrastFunND 1 qNeg b (2 * L) τ := by
        dsimp only [src]; unfold torusSourceND; exact MemLp.coeFn_toLp _
      filter_upwards [hf_add, hMr, hsrc_ae] with τ h1 h2 h3
      simp only [Pi.add_apply] at h1
      rw [h1, h2, h3]
    have htor_bound : ∫ τ,
        ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n (torusToBoxND b (2 * L) τ)) -
          liouvillePotentialReal γ (torusToBoxND b (2 * L) τ) *
            (1 + cgoFinRem3D ξ (2 * L) F c (torusToBoxND b (2 * L) τ))‖ ^ 2 ∂(torusMeasureND 3) ≤
        2 * (‖fF - f‖ ^ 2 + M ^ 2 * ‖rF - r‖ ^ 2) := by
      have hnorm_sq_L2 : ∀ g : L2TorusND 3,
          ∫ τ, ‖(g : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2 ∂(torusMeasureND 3) = ‖g‖ ^ 2 := fun g => by
        have h1 : ‖g‖ ^ 2 = RCLike.re (inner ℂ g g) :=
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) g
        rw [h1, L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) g g)]
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (g τ)
      have hint_r : Integrable (fun τ => ‖((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^
        2)
          (torusMeasureND 3) := (Lp.memLp (rF - r)).norm.integrable_sq
      have hint_f : Integrable (fun τ => ‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^
        2)
          (torusMeasureND 3) := (Lp.memLp (fF - f)).norm.integrable_sq
      have hint_lhs : Integrable (fun τ =>
          ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n (torusToBoxND b (2 * L) τ)) -
            liouvillePotentialReal γ (torusToBoxND b (2 * L) τ) *
              (1 + cgoFinRem3D ξ (2 * L) F c (torusToBoxND b (2 * L) τ))‖ ^ 2)
          (torusMeasureND 3) :=
        integrable_comp_torusToBoxND_of_continuous b h2L hcont_rem
      have hint_rhs : Integrable (fun τ =>
          2 * (‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2 +
            M ^ 2 * ‖((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2))
          (torusMeasureND 3) :=
        (hint_f.add (hint_r.const_mul (M ^ 2))).const_mul 2
      calc ∫ τ, ‖-(∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n (torusToBoxND b (2 * L) τ)) -
              liouvillePotentialReal γ (torusToBoxND b (2 * L) τ) *
                (1 + cgoFinRem3D ξ (2 * L) F c (torusToBoxND b (2 * L) τ))‖ ^ 2 ∂(torusMeasureND 3)
          ≤ ∫ τ, (2 * (‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2 +
              M ^ 2 * ‖((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ^ 2))
                ∂(torusMeasureND 3) := by
            refine integral_mono_ae hint_lhs hint_rhs ?_
            filter_upwards [hae_rF, hae_fF, hae_q_torus, hae_f_def, Lp.coeFn_sub fF f,
              Lp.coeFn_sub rF r] with τ hrF hfF hqt hfdef hsf hsr
            set x := torusToBoxND b (2 * L) τ
            set hp := halfPhaseND hd3 b (2 * L) x
            have hhp_mul : hp * conj hp = 1 := by
              rw [Complex.mul_conj', ← Complex.ofReal_pow, norm_halfPhaseND]; norm_num
            have hfF_shift : ∑ n ∈ F, fh n * shiftedModeND hd3 b (2 * L) n x =
                hp * (fF : UnitAddTorus (Fin 3) → ℂ) τ := by
              rw [hfF, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [shiftedModeND_torusToBoxND b h2L n τ]; ring
            have hrF_shift : cgoFinRem3D ξ (2 * L) F c x = hp * (rF : UnitAddTorus (Fin 3) → ℂ) τ :=
              by
              unfold cgoFinRem3D; rw [hrF, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [shiftedModeND_torusToBoxND b h2L n τ]; ring
            have h1_id : -(hp * (fF : UnitAddTorus (Fin 3) → ℂ) τ) -
                liouvillePotentialReal γ x * (1 + hp * (rF : UnitAddTorus (Fin 3) → ℂ) τ) =
                -hp * (((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ +
                  liouvillePotentialReal γ x *
                    ((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ) := by
              simp only [Pi.sub_apply] at hsf hsr
              rw [hsf, hsr, hfdef, hqt]
              linear_combination (liouvillePotentialReal γ x) * hhp_mul
            rw [hfF_shift, hrF_shift, h1_id, norm_mul, norm_neg, norm_halfPhaseND, one_mul]
            have htri : ‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ +
                liouvillePotentialReal γ x *
                  ((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ ≤
                ‖((fF - f : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ +
                  M * ‖((rF - r : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) τ‖ := by
              refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (hq_le x) (norm_nonneg _)
            have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
              (sq_add_le_two_mul_sq_early _ _)
            rw [mul_pow] at hsq
            exact hsq
        _ = 2 * (‖fF - f‖ ^ 2 + M ^ 2 * ‖rF - r‖ ^ 2) := by
            rw [integral_const_mul, integral_add hint_f (hint_r.const_mul (M ^ 2)),
              integral_const_mul, hnorm_sq_L2 (fF - f), hnorm_sq_L2 (rF - r)]
    have htail_sq : 2 * (‖fF - f‖ ^ 2 + M ^ 2 * ‖rF - r‖ ^ 2) ≤ 2 * (1 + M ^ 2) * δ ^ 2 := by
      have hf2 : ‖fF - f‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf_tail.le 2
      have hr2 : ‖rF - r‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_tail.le 2
      have h1 : M ^ 2 * ‖rF - r‖ ^ 2 ≤ M ^ 2 * δ ^ 2 :=
        mul_le_mul_of_nonneg_left hr2 (sq_nonneg M)
      exact (mul_le_mul_of_nonneg_left (add_le_add hf2 h1) (by norm_num)).trans_eq (by ring)
    calc ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC (isoMat3 γ)) u x‖ ^ 2
        ≤ C_max * Real.exp (Real.sqrt 3 * L * β) *
            ((2 * L) ^ 3 * (2 * (1 + M ^ 2) * δ ^ 2)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left
            (hstep2.trans (mul_le_mul_of_nonneg_left (htor_bound.trans htail_sq) (by positivity)))
            (by positivity))
      _ = K_res * δ ^ 2 := by dsimp only [K_res]; ring
      _ = ε := by
          dsimp only [δ]; rw [Real.sq_sqrt (div_nonneg hε.le hK_pos.le)]
          exact mul_div_cancel₀ ε hK_pos.ne'
  · -- Goal 2: ‖ψ_F‖_{L²(Q_L)}² ≤ (2 * L)³ * ρ_rem²
    have hcont_rem : Continuous (fun x => ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) :=
      (contDiff_cgoFinRem3D ξ (2 * L) F c).continuous.norm.pow 2
    have h1 := setIntegral_boxSetND_b3_le_torus ξ hL hcont_rem (fun _ => sq_nonneg _)
    have h2 : ∫ τ, ‖cgoFinRem3D ξ (2 * L) F c (torusToBoxND b (2 * L) τ)‖ ^ 2 ∂(torusMeasureND 3) =
        ∑ n ∈ F, ‖c n‖ ^ 2 :=
      integral_norm_sq_finSum_shiftedMode_torus b h2L F c
    have hsum_le : ∑ n ∈ F, ‖c n‖ ^ 2 ≤ ‖r‖ ^ 2 := by
      have hrep := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map r
      rw [← hrep]
      have hsq : ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr r‖ ^ 2 =
          ∑' n : Fin 3 → ℤ, ‖c n‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r)
        simpa [c] using h
      rw [hsq]
      have hs_summ : Summable fun n : Fin 3 → ℤ => ‖c n‖ ^ 2 := by
        have h := ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r).2.summable
          (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        simpa [c] using h
      exact hs_summ.sum_le_tsum F (fun _ _ => sq_nonneg _)
    exact h1.trans (by
      rw [h2]
      exact mul_le_mul_of_nonneg_left
        (hsum_le.trans (pow_le_pow_left₀ (norm_nonneg _) hr_norm 2)) (by positivity))
  · -- Goal 3: ‖∇ v_F‖_{L²(Q_L)}² ≤ explicit F-independent bound
    have hc_sum : ∑ n ∈ F, ‖c n‖ ^ 2 ≤ ρ_rem ^ 2 := by
      have hrep := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map r
      have hsq : ‖r‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖c n‖ ^ 2 := by
        rw [← hrep]
        have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r)
        simpa [c] using h
      have hs_summ : Summable fun n : Fin 3 → ℤ => ‖c n‖ ^ 2 := by
        have h := ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr r).2.summable
          (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        simpa [c] using h
      exact (hs_summ.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans
        (hsq.symm.le.trans (pow_le_pow_left₀ (norm_nonneg _) hr_norm 2))
    have hgrad_sum : ∑ n ∈ F, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2 ≤
        (max (3 * L / Real.pi) (1 / β)) ^ 2 * (M * (1 + ρ_rem)) ^ 2 := by
      have hinner : ∀ n ∈ F,
          ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2 ≤
            (max (3 * L / Real.pi) (1 / β)) ^ 2 * ‖fh n‖ ^ 2 := fun n _ => by
        have hmult := freq_div_norm_faddeevSignedEig3D_le ξ hs h2L σ hσ n
        have h3L : 3 * (2 * L) / (2 * Real.pi) = 3 * L / Real.pi := by
          field_simp [Real.pi_pos.ne']
        rw [h3L] at hmult
        have hlam_pos : 0 < ‖faddeevSignedEig3D ξ s (2 * L) σ n‖ :=
          lt_of_lt_of_le (by positivity) (norm_faddeevSignedEig3D_ge_beta ξ hs h2L σ hσ n)
        have h1 : ‖shiftedFreqVec3D ξ (2 * L) n‖ * ‖c n‖ ≤
            max (3 * L / Real.pi) (1 / β) * ‖fh n‖ := by
          have hmul := (div_le_iff₀ hlam_pos).mp hmult
          calc ‖shiftedFreqVec3D ξ (2 * L) n‖ * ‖c n‖
              ≤ (max (3 * L / Real.pi) (1 / β) * ‖faddeevSignedEig3D ξ s (2 * L) σ n‖) * ‖c n‖ :=
                mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
            _ = max (3 * L / Real.pi) (1 / β) * ‖faddeevSignedEig3D ξ s (2 * L) σ n * c n‖ := by
                rw [norm_mul]; ring
            _ = max (3 * L / Real.pi) (1 / β) * ‖fh n‖ := by rw [hcf n]
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        simpa [mul_pow] using h2
      have hsum_f : ∑ n ∈ F, ‖fh n‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        have hrep := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map f
        have hsq : ‖f‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖fh n‖ ^ 2 := by
          rw [← hrep]
          have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
            ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f)
          simpa [fh] using h
        have hs_summ : Summable fun n : Fin 3 → ℤ => ‖fh n‖ ^ 2 := by
          have h := ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f).2.summable
            (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          simpa [fh] using h
        exact (hs_summ.sum_le_tsum F (fun _ _ => sq_nonneg _)).trans hsq.symm.le
      calc ∑ n ∈ F, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2
          ≤ ∑ n ∈ F, (max (3 * L / Real.pi) (1 / β)) ^ 2 * ‖fh n‖ ^ 2 :=
            Finset.sum_le_sum hinner
        _ = (max (3 * L / Real.pi) (1 / β)) ^ 2 * ∑ n ∈ F, ‖fh n‖ ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ (max (3 * L / Real.pi) (1 / β)) ^ 2 * (M * (1 + ρ_rem)) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (hsum_f.trans (pow_le_pow_left₀ (norm_nonneg _) hf_norm 2)) (sq_nonneg _)
    exact cgo_fin_wave_grad_L2_le_3D ξ hL hs hσ F c hc_sum hgrad_sum

end LiouvilleBilinAndFinFourierCGO

/-! ## Section 3: End-to-End 3D Calderón Uniqueness & Explicit Alessandrini Log-Stability -/

section EndToEndCalderon3D

/-- Complexified weak isotropic conormal DtN pairing
`⟨Λ_γ g₁, g₂⟩ = ∫_{Q_L} γ ∇ u_{g₁} · ∇ g₂ dx` on `H1Box3C L`. -/
noncomputable def weakIsoDtNPairingC {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ_cont : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (g₁ g₂ : H1Box3C L) : ℂ :=
  h1AnisoBilinC L (isoMat3 γ)
    (weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ_cont)
      (isAnisoElliptic_isoMat3 hbnd) g₁) g₂

/-- Full `H¹(Q_L; ℂ)` norm squared `‖u‖_{L²(Q_L)}² + ‖∇u‖_{L²(Q_L)}²` on `H1Box3C L`. -/
noncomputable def h1NormSqC (L : ℝ) (u : H1Box3C L) : ℝ :=
  h1ValNormSq L u.1 + h1ValNormSq L u.2 + h1GradNormSq L u.1 + h1GradNormSq L u.2

theorem h1NormSqC_nonneg (L : ℝ) (u : H1Box3C L) : 0 ≤ h1NormSqC L u := by
  unfold h1NormSqC h1ValNormSq h1GradNormSq; positivity

/-- Symmetry of the complex weak isotropic DtN pairing `weakIsoDtNPairingC`. -/
theorem weakIsoDtNPairingC_symm {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ_cont : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (g₁ g₂ : H1Box3C L) :
    weakIsoDtNPairingC hL hc_min hγ_cont hbnd g₁ g₂ =
      weakIsoDtNPairingC hL hc_min hγ_cont hbnd g₂ g₁ := by
  unfold weakIsoDtNPairingC h1AnisoBilinC weakAnisoDirichletLiftC
  have hsym : ∀ a b : H1Box3 L,
      weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ_cont) (isAnisoElliptic_isoMat3 hbnd) a b
        =
      weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ_cont) (isAnisoElliptic_isoMat3 hbnd) b a
        :=
    fun a b => weakAnisoDtNPairing_symm hL hc_min (continuous_isoMat3 hγ_cont)
      (isAnisoElliptic_isoMat3 hbnd) a b
  have h11 := hsym g₁.1 g₂.1
  have h22 := hsym g₁.2 g₂.2
  have h12 := hsym g₁.1 g₂.2
  have h21 := hsym g₁.2 g₂.1
  unfold weakAnisoDtNPairing at h11 h22 h12 h21
  rw [h11, h22, h12, h21]
  apply Complex.ext <;> simp [add_comm]

/-- `HasEqualWeakH1AnisoDtN` implies exact equality of `weakIsoDtNPairingC` on all `C²` complex
traces `g₁, g₂`. -/
theorem weakIsoDtNPairingC_eq_of_hasEqualWeakH1 {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min (continuous_isoMat3 hγ₁) (continuous_isoMat3 hγ₂)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂))
    {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) :
    weakIsoDtNPairingC hL hc_min hγ₁ hbnd₁
        (embH1C L hL g₁ (hg₁.of_le (by norm_num)))
        (embH1C L hL g₂ (hg₂.of_le (by norm_num))) =
      weakIsoDtNPairingC hL hc_min hγ₂ hbnd₂
        (embH1C L hL g₁ (hg₁.of_le (by norm_num)))
        (embH1C L hL g₂ (hg₂.of_le (by norm_num))) := by
  have hg1r : ContDiff ℝ 2 (fun x => (g₁ x).re) := Complex.reCLM.contDiff.comp hg₁
  have hg1i : ContDiff ℝ 2 (fun x => (g₁ x).im) := Complex.imCLM.contDiff.comp hg₁
  have hg2r : ContDiff ℝ 2 (fun x => (g₂ x).re) := Complex.reCLM.contDiff.comp hg₂
  have hg2i : ContDiff ℝ 2 (fun x => (g₂ x).im) := Complex.imCLM.contDiff.comp hg₂
  unfold weakIsoDtNPairingC h1AnisoBilinC weakAnisoDirichletLiftC embH1C
  have hrr := hdtn _ _ hg1r hg2r
  have hii := hdtn _ _ hg1i hg2i
  have hri := hdtn _ _ hg1r hg2i
  have hir := hdtn _ _ hg1i hg2r
  unfold weakAnisoDtNPairing at hrr hii hri hir
  rw [hrr, hii, hri, hir]

/-- Complex Cauchy–Schwarz bound for `h1AnisoBilinC` with an elliptic continuous matrix field. -/
theorem norm_h1AnisoBilinC_le {L c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (u v : H1Box3C L) :
    ‖h1AnisoBilinC L A u v‖ ≤
      2 * C_max * Real.sqrt (h1GradNormSqC L u) * Real.sqrt (h1GradNormSqC L v) := by
  have hC_nn : 0 ≤ C_max := by
    have h1 := ((hE 0).2 ![1, 0, 0]).1; have h2 := ((hE 0).2 ![1, 0, 0]).2
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h1 h2; linarith
  have hrr := abs_h1AnisoBilin_le hc_min hA_cont hE u.1 v.1
  have hii := abs_h1AnisoBilin_le hc_min hA_cont hE u.2 v.2
  have hri := abs_h1AnisoBilin_le hc_min hA_cont hE u.1 v.2
  have hir := abs_h1AnisoBilin_le hc_min hA_cont hE u.2 v.1
  have hsq : ‖h1AnisoBilinC L A u v‖ ^ 2 ≤
      (2 * C_max * Real.sqrt (h1GradNormSqC L u) * Real.sqrt (h1GradNormSqC L v)) ^ 2 := by
    have hre2 : (h1AnisoBilin L A u.1 v.1 - h1AnisoBilin L A u.2 v.2) ^ 2 ≤
        2 * (C_max ^ 2 * h1GradNormSq L u.1 * h1GradNormSq L v.1 +
          C_max ^ 2 * h1GradNormSq L u.2 * h1GradNormSq L v.2) := by
      have ha : (h1AnisoBilin L A u.1 v.1) ^ 2 ≤
          C_max ^ 2 * h1GradNormSq L u.1 * h1GradNormSq L v.1 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hrr 2
        rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by unfold h1GradNormSq; positivity),
          Real.sq_sqrt (by unfold h1GradNormSq; positivity)] at h
        exact h
      have hb : (h1AnisoBilin L A u.2 v.2) ^ 2 ≤
          C_max ^ 2 * h1GradNormSq L u.2 * h1GradNormSq L v.2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hii 2
        rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by unfold h1GradNormSq; positivity),
          Real.sq_sqrt (by unfold h1GradNormSq; positivity)] at h
        exact h
      nlinarith [sq_nonneg (h1AnisoBilin L A u.1 v.1 + h1AnisoBilin L A u.2 v.2)]
    have him2 : (h1AnisoBilin L A u.1 v.2 + h1AnisoBilin L A u.2 v.1) ^ 2 ≤
        2 * (C_max ^ 2 * h1GradNormSq L u.1 * h1GradNormSq L v.2 +
          C_max ^ 2 * h1GradNormSq L u.2 * h1GradNormSq L v.1) := by
      have ha : (h1AnisoBilin L A u.1 v.2) ^ 2 ≤
          C_max ^ 2 * h1GradNormSq L u.1 * h1GradNormSq L v.2 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hri 2
        rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by unfold h1GradNormSq; positivity),
          Real.sq_sqrt (by unfold h1GradNormSq; positivity)] at h
        exact h
      have hb : (h1AnisoBilin L A u.2 v.1) ^ 2 ≤
          C_max ^ 2 * h1GradNormSq L u.2 * h1GradNormSq L v.1 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hir 2
        rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by unfold h1GradNormSq; positivity),
          Real.sq_sqrt (by unfold h1GradNormSq; positivity)] at h
        exact h
      nlinarith [sq_nonneg (h1AnisoBilin L A u.1 v.2 - h1AnisoBilin L A u.2 v.1)]
    have hns : ‖h1AnisoBilinC L A u v‖ ^ 2 =
        (h1AnisoBilin L A u.1 v.1 - h1AnisoBilin L A u.2 v.2) ^ 2 +
          (h1AnisoBilin L A u.1 v.2 + h1AnisoBilin L A u.2 v.1) ^ 2 := by
      unfold h1AnisoBilinC
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    rw [hns]
    have hprod : (2 * C_max * Real.sqrt (h1GradNormSqC L u) * Real.sqrt (h1GradNormSqC L v)) ^ 2 =
        4 * C_max ^ 2 * h1GradNormSqC L u * h1GradNormSqC L v := by
      rw [mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by unfold h1GradNormSqC h1GradNormSq; positivity),
        Real.sq_sqrt (by unfold h1GradNormSqC h1GradNormSq; positivity)]
      ring
    rw [hprod]
    unfold h1GradNormSqC
    have hnn_u : 0 ≤ h1GradNormSq L u.1 + h1GradNormSq L u.2 := by unfold h1GradNormSq; positivity
    have hnn_v : 0 ≤ h1GradNormSq L v.1 + h1GradNormSq L v.2 := by unfold h1GradNormSq; positivity
    nlinarith [sq_nonneg C_max]
  have hB_nn : 0 ≤ 2 * C_max * Real.sqrt (h1GradNormSqC L u) * Real.sqrt (h1GradNormSqC L v) := by
    positivity
  nlinarith [norm_nonneg (h1AnisoBilinC L A u v), hB_nn]

/-- Explicit `H¹(Q_L)` norm squared factor for CGO traces `u = γ^{-1/2} v_F` (independent of `F`).
-/
noncomputable def cgoTraceH1Factor3D (L c_min M₁ M s β : ℝ) : ℝ :=
  let ρ_rem := L * M / (Real.pi * s - L * M)
  let G_mult := max (3 * L / Real.pi) (1 / β)
  let V_bd := 2 * (2 * L) ^ 3 * (1 + ρ_rem ^ 2)
  let DV_bd := 2 * (2 * L) ^ 3 * (4 * β ^ 2 * (1 + ρ_rem ^ 2) + G_mult ^ 2 * (M * (1 + ρ_rem)) ^ 2)
  (c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3)) * V_bd + (2 / c_min) * DV_bd

theorem h1NormSqC_embH1C_eq {L : ℝ} (hL : 0 < L) {u : R3 → ℂ} (hu : ContDiff ℝ 1 u) :
    h1NormSqC L (embH1C L hL u hu) =
      (∫ x in boxSetND b3 L, ‖u x‖ ^ 2) +
        ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2 := by
  have hur : ContDiff ℝ 1 (fun x => (u x).re) := Complex.reCLM.contDiff.comp hu
  have hui : ContDiff ℝ 1 (fun x => (u x).im) := Complex.imCLM.contDiff.comp hu
  unfold h1NormSqC embH1C
  rw [h1ValNormSq_embH1 hL hur, h1ValNormSq_embH1 hL hui,
    h1GradNormSq_embH1 hL hur, h1GradNormSq_embH1 hL hui]
  have hint_vr : IntegrableOn (fun x => (u x).re ^ 2) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (hur.continuous.pow 2)
  have hint_vi : IntegrableOn (fun x => (u x).im ^ 2) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (hui.continuous.pow 2)
  have hint_gr : IntegrableOn (fun x => ∑ j : Fin 3, (gradVec (fun z => (u z).re) x j) ^ 2)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (continuous_finsetSum _ fun j _ =>
      (continuous_gradVec_coord_h1 hur j).pow 2)
  have hint_gi : IntegrableOn (fun x => ∑ j : Fin 3, (gradVec (fun z => (u z).im) x j) ^ 2)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (continuous_finsetSum _ fun j _ =>
      (continuous_gradVec_coord_h1 hui j).pow 2)
  have hv_sum : (∫ x in boxSetND b3 L, (u x).re ^ 2) + (∫ x in boxSetND b3 L, (u x).im ^ 2) =
      ∫ x in boxSetND b3 L, ‖u x‖ ^ 2 := by
    rw [← integral_add hint_vr hint_vi]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hg_sum : (∫ x in boxSetND b3 L, ∑ j : Fin 3, (gradVec (fun z => (u z).re) x j) ^ 2) +
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, (gradVec (fun z => (u z).im) x j) ^ 2) =
      ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2 := by
    rw [← integral_add hint_gr hint_gi]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hre_d : gradVec (fun z => (u z).re) x j = (dirDeriv b3 j u x).re := by
      unfold gradVec dirDeriv
      have h := Complex.reCLM.hasFDerivAt.comp x (hu.differentiable one_ne_zero x).hasFDerivAt
      change (fderiv ℝ (Complex.reCLM ∘ u) x) (EuclideanSpace.single j 1) = _
      rw [h.fderiv]
      simp [b3, EuclideanSpace.basisFun_apply]
    have him_d : gradVec (fun z => (u z).im) x j = (dirDeriv b3 j u x).im := by
      unfold gradVec dirDeriv
      have h := Complex.imCLM.hasFDerivAt.comp x (hu.differentiable one_ne_zero x).hasFDerivAt
      change (fderiv ℝ (Complex.imCLM ∘ u) x) (EuclideanSpace.single j 1) = _
      rw [h.fderiv]
      simp [b3, EuclideanSpace.basisFun_apply]
    rw [hre_d, him_d, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  linarith

private lemma sq_add_le_two_mul_sq {a b : ℝ} : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private theorem cgo_trace_h1NormSqC_le {L c_min C_max M₁ M s : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hs : 0 < s) (ξ : R3)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hp : ∀ x, 0 < γ x)
    (hb : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hg : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ x (b3 j)| ≤ M₁)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {F : Finset (Fin 3 → ℤ)} {c : (Fin 3 → ℤ) → ℂ}
    (hrem : ∫ x in boxSetND b3 L, ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2 ≤
      (2 * L) ^ 3 * (L * M / (Real.pi * s - L * M)) ^ 2)
    (hdv : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j (cgoFinWave3D ξ s (2 * L) σ F c) x‖ ^ 2
        ≤ 2 * Real.exp (Real.sqrt 3 * L * cgoBetaND ξ s) * (2 * L) ^ 3 *
            (4 * (cgoBetaND ξ s) ^ 2 * (1 + (L * M / (Real.pi * s - L * M)) ^ 2) +
              (max (3 * L / Real.pi) (1 / cgoBetaND ξ s)) ^ 2 *
                (M * (1 + L * M / (Real.pi * s - L * M))) ^ 2)) :
    let v := cgoFinWave3D ξ s (2 * L) σ F c
    let u := fun x => (realCondSqrt γ x)⁻¹ * v x
    have hsinv : ContDiff ℝ 2 (fun z => (realCondSqrt γ z)⁻¹) := by
      rw [contDiff_iff_contDiffAt]; intro z
      exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hp z)).comp z
        (contDiff_realCondSqrt hγ hp).contDiffAt
    h1NormSqC L (embH1C L hL u
      ((hsinv.mul ((contDiff_cgoFinWave3D ξ s (2 * L) σ F c).of_le (by simp))).of_le
        (by norm_num))) ≤
      cgoTraceH1Factor3D L c_min M₁ M s (cgoBetaND ξ s) *
        Real.exp (Real.sqrt 3 * L * cgoBetaND ξ s) := by
  intro v u hsinv
  set β := cgoBetaND ξ s
  set ρ_rem := L * M / (Real.pi * s - L * M)
  have h2L : 0 < 2 * L := by positivity
  have hv_sm : ContDiff ℝ 2 v := (contDiff_cgoFinWave3D ξ s (2 * L) σ F c).of_le (by simp)
  have hu_sm : ContDiff ℝ 2 u := hsinv.mul hv_sm
  rw [h1NormSqC_embH1C_eq hL (hu_sm.of_le (by norm_num))]
  have hv_L2 : ∫ x in boxSetND b3 L, ‖v x‖ ^ 2 ≤
      2 * Real.exp (Real.sqrt 3 * L * β) * (2 * L) ^ 3 * (1 + ρ_rem ^ 2) := by
    have hpt : ∀ x ∈ boxSetND b3 L,
        ‖v x‖ ^ 2 ≤
          2 * Real.exp (Real.sqrt 3 * L * β) * (1 + ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) := by
      intro x hx
      unfold v cgoFinWave3D
      rw [norm_mul, mul_pow]
      have hw := norm_cgoSignedPlaneWave_le_on_box ξ hs hL σ hσ hx
      have hw2 : ‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ^ 2 ≤ Real.exp (Real.sqrt 3 * L * β) :=
        by
        calc _ ≤ (Real.exp ((Real.sqrt 3 / 2) * L * β)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hw 2
          _ = Real.exp (Real.sqrt 3 * L * β) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h1ψ : ‖1 + cgoFinRem3D ξ (2 * L) F c x‖ ^ 2 ≤
          2 * (1 + ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) := by
        have h1 := norm_add_le (1 : ℂ) (cgoFinRem3D ξ (2 * L) F c x)
        rw [norm_one] at h1
        have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans sq_add_le_two_mul_sq
        simpa [one_pow] using h2
      exact (mul_le_mul hw2 h1ψ (sq_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)
    have hc1 : Continuous (fun x => ‖v x‖ ^ 2) := hv_sm.continuous.norm.pow 2
    have hc2 : Continuous (fun x => 1 + ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) :=
      continuous_const.add ((contDiff_cgoFinRem3D ξ (2 * L) F c).continuous.norm.pow 2)
    have hint_m : ∫ x in boxSetND b3 L, ‖v x‖ ^ 2 ≤
        2 * Real.exp (Real.sqrt 3 * L * β) *
          ∫ x in boxSetND b3 L, (1 + ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (integrableOn_boxSetND_real_of_continuous b3 L hc1)
        (integrableOn_boxSetND_real_of_continuous b3 L (continuous_const.mul hc2))
        (measurableSet_boxSetND b3 L) hpt
    have hvol_le : (∫ _x in boxSetND b3 L, (1 : ℝ)) ≤ (2 * L) ^ 3 := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      have hv : (volume (boxSetND b3 L)).toReal = L ^ 3 := by
        have hpre := preimage_boxCoordEquiv_boxSetND b3 L
        have hmp := measurePreserving_boxCoordEquiv b3
        rw [← hmp.measure_preimage (measurableSet_boxSetND b3 L).nullMeasurableSet, hpre,
          volume_boxCube 3 hL.le, ENNReal.toReal_ofReal (by positivity)]
      rw [Measure.real, hv]; nlinarith [sq_nonneg L]
    have hsum_int : ∫ x in boxSetND b3 L, (1 + ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) ≤
        (2 * L) ^ 3 * (1 + ρ_rem ^ 2) := by
      have hi1 : IntegrableOn (fun _ : R3 => (1 : ℝ)) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_real_of_continuous b3 L continuous_const
      have hi2 : IntegrableOn (fun x => ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_real_of_continuous b3 L
          ((contDiff_cgoFinRem3D ξ (2 * L) F c).continuous.norm.pow 2)
      rw [integral_add hi1 hi2]
      nlinarith [hvol_le, hrem]
    exact hint_m.trans (by
      have h := mul_le_mul_of_nonneg_left hsum_int (by positivity : 0 ≤
        2 * Real.exp (Real.sqrt 3 * L * β))
      linarith)
  have hu_pt : ∀ x ∈ boxSetND b3 L, ‖u x‖ ^ 2 ≤ c_min⁻¹ * ‖v x‖ ^ 2 := fun x _ => by
    dsimp only [u]; rw [norm_mul, norm_inv, mul_pow, inv_pow]
    have hs2 : c_min ≤ ‖realCondSqrt γ x‖ ^ 2 := by
      unfold realCondSqrt
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hp x).le]
      exact (hb x).1
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc_min hs2) (sq_nonneg _)
  have hdu_pt : ∀ x ∈ boxSetND b3 L,
      ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2 ≤
        (2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) +
          (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2 := fun x hx => by
    have hterm : ∀ j : Fin 3,
        ‖dirDeriv b3 j u x‖ ^ 2 ≤
          (2 / c_min) * ‖dirDeriv b3 j v x‖ ^ 2 + (M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2 :=
            fun j => by
      have hdu := dirDeriv_mul b3 j (hsinv.differentiable (by norm_num) x)
        (hv_sm.differentiable (by norm_num) x)
      have hd_sinv : ‖dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹) x‖ ≤
          M₁ / (2 * (Real.sqrt (γ x)) ^ 3) := by
        have h1 : HasDerivAt (fun t : ℝ => (Real.sqrt t)⁻¹)
            (-(2 * (Real.sqrt (γ x)) ^ 3)⁻¹) (γ x) := by
          have hs1 := Real.hasDerivAt_sqrt (hp x).ne'
          have hi1 := hs1.inv (Real.sqrt_pos.mpr (hp x)).ne'
          convert hi1 using 1
          have hsp : Real.sqrt (γ x) ≠ 0 := (Real.sqrt_pos.mpr (hp x)).ne'
          field_simp [hsp]
        have h2 := (Complex.ofRealCLM.hasFDerivAt.comp (γ x) h1.hasFDerivAt).comp x
          (hγ.differentiable (by norm_num) x).hasFDerivAt
        have hfun : (fun z => (realCondSqrt γ z)⁻¹) =
            (Complex.ofRealCLM ∘ (fun t : ℝ => (Real.sqrt t)⁻¹)) ∘ γ := by
          funext z; simp [realCondSqrt]
        unfold dirDeriv
        rw [hfun, h2.fderiv]
        have hden_pos : 0 < 2 * (Real.sqrt (γ x)) ^ 3 :=
          mul_pos zero_lt_two (pow_pos (Real.sqrt_pos.mpr (hp x)) 3)
        simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_of_pos hden_pos]
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (hg x hx j) hden_pos.le
      have hsinv_bd : ‖(realCondSqrt γ x)⁻¹‖ = (Real.sqrt (γ x))⁻¹ := by
        unfold realCondSqrt
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have htri : ‖dirDeriv b3 j u x‖ ≤
          (M₁ / (2 * (Real.sqrt (γ x)) ^ 3)) * ‖v x‖ +
            (Real.sqrt (γ x))⁻¹ * ‖dirDeriv b3 j v x‖ := by
        rw [hdu]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hd_sinv (norm_nonneg _)
        · rw [norm_mul, hsinv_bd]
      have h2ab : ‖dirDeriv b3 j u x‖ ^ 2 ≤
          2 * ((Real.sqrt (γ x))⁻¹ ^ 2 * ‖dirDeriv b3 j v x‖ ^ 2 +
            (M₁ / (2 * (Real.sqrt (γ x)) ^ 3)) ^ 2 * ‖v x‖ ^ 2) := by
        have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans sq_add_le_two_mul_sq
        rw [mul_pow, mul_pow, add_comm] at hsq
        exact hsq
      have hγ_ge : c_min ≤ γ x := (hb x).1
      have hinv_le : (Real.sqrt (γ x))⁻¹ ^ 2 ≤ c_min⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (hp x).le]; exact inv_anti₀ hc_min hγ_ge
      have hinv3_le : (M₁ / (2 * (Real.sqrt (γ x)) ^ 3)) ^ 2 ≤ M₁ ^ 2 / (4 * c_min ^ 3) := by
        rw [div_pow, mul_pow, show ((Real.sqrt (γ x)) ^ 3) ^ 2 = (γ x) ^ 3 by
          rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (hp x).le]]
        have h3 : 4 * c_min ^ 3 ≤ 2 ^ 2 * (γ x) ^ 3 := by
          have hp3 : c_min ^ 3 ≤ (γ x) ^ 3 := pow_le_pow_left₀ hc_min.le hγ_ge 3
          linarith
        exact div_le_div_of_nonneg_left (sq_nonneg M₁) (by positivity) h3
      calc ‖dirDeriv b3 j u x‖ ^ 2
          ≤ 2 * (c_min⁻¹ * ‖dirDeriv b3 j v x‖ ^ 2 + M₁ ^ 2 / (4 * c_min ^ 3) * ‖v x‖ ^ 2) :=
            h2ab.trans (mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hinv3_le (sq_nonneg _))) (by norm_num))
        _ = (2 / c_min) * ‖dirDeriv b3 j v x‖ ^ 2 + (M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2 := by
            ring
    calc ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2
        ≤ ∑ j : Fin 3, ((2 / c_min) * ‖dirDeriv b3 j v x‖ ^ 2 +
            (M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2) := Finset.sum_le_sum fun j _ => hterm j
      _ = (2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) +
            (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
  have hint_u : ∫ x in boxSetND b3 L, ‖u x‖ ^ 2 ≤ c_min⁻¹ * ∫ x in boxSetND b3 L, ‖v x‖ ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_boxSetND_real_of_continuous b3 L
      (hu_sm.continuous.norm.pow 2))
      (integrableOn_boxSetND_real_of_continuous b3 L (continuous_const.mul
        (hv_sm.continuous.norm.pow 2)))
      (measurableSet_boxSetND b3 L) hu_pt
  have hint_du : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2 ≤
      (2 / c_min) * (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) +
        (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ∫ x in boxSetND b3 L, ‖v x‖ ^ 2 := by
    have hi1 : IntegrableOn (fun x => ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L
        (continuous_finsetSum Finset.univ fun j _ => (continuous_dirDeriv b3 j hv_sm).norm.pow 2)
    have hi2 : IntegrableOn (fun x => ‖v x‖ ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L (hv_sm.continuous.norm.pow 2)
    have hi1_m : IntegrableOn (fun x => (2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2))
        (boxSetND b3 L) volume := hi1.const_mul (2 / c_min)
    have hi2_m : IntegrableOn (fun x => (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2)
        (boxSetND b3 L) volume := hi2.const_mul (3 * M₁ ^ 2 / (2 * c_min ^ 3))
    calc _ ≤ ∫ x in boxSetND b3 L,
            ((2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) +
              (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2) :=
          setIntegral_mono_on
            (integrableOn_boxSetND_real_of_continuous b3 L
              (continuous_finsetSum Finset.univ fun j _ =>
                (continuous_dirDeriv b3 j hu_sm).norm.pow 2))
            (hi1_m.add hi2_m) (measurableSet_boxSetND b3 L) hdu_pt
      _ = _ := by rw [integral_add hi1_m hi2_m, integral_const_mul, integral_const_mul]
  have hcomb : (∫ x in boxSetND b3 L, ‖u x‖ ^ 2) +
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2) ≤
      (c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (∫ x in boxSetND b3 L, ‖v x‖ ^ 2) +
        (2 / c_min) * ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2 := by
    linarith
  refine hcomb.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hv_L2
    (by positivity : 0 ≤ c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3))
  have h2 := mul_le_mul_of_nonneg_left hdv (by positivity : 0 ≤ 2 / c_min)
  unfold cgoTraceH1Factor3D; dsimp only
  linarith

/-- **Core End-to-End Weak `H¹(Q_L)` DtN-to-Fourier Perturbation Theorem (3D):**
Directly links the Hilbert-space weak conormal DtN difference `‖Λ_{γ₁} - Λ_{γ₂}‖_{H¹ → (H¹)^*} ≤ δ`
to the exact Fourier transform of `q₁ - q₂ = liouvillePotentialReal γ₁ - liouvillePotentialReal γ₂`
with ZERO `hdata` assumption and ZERO `ContDiff ℝ 2 u` assumption on Dirichlet solutions! -/
theorem weak_dtn_to_fourier_3D_H1 {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M δ : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) (_hM₁ : 0 ≤ M₁) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hgrad₁ : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₁ x (b3 j)| ≤ M₁)
    (hgrad₂ : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₂ x (b3 j)| ≤ M₁)
    (hq₁_le : ∀ x, ‖liouvillePotentialReal γ₁ x‖ ≤ M)
    (hq₂_le : ∀ x, ‖liouvillePotentialReal γ₂ x‖ ≤ M)
    (hdtn_δ : ∀ {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂),
      ‖weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₁.continuous hbnd₁
          (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
          (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num))) -
        weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₂.continuous hbnd₂
          (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
          (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num)))‖ ≤
        δ * Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))) *
            Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num)))))
    (ξ : R3) {s : ℝ} (hs : 0 < s) (hs_big : L * M / Real.pi < s) :
    let ρ_rem := L * M / (Real.pi * s - L * M)
    let β := cgoBetaND ξ s
    ‖∫ x in boxSetND b3 L,
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ ≤
      δ * cgoTraceH1Factor3D L c_min M₁ M s β * Real.exp (Real.sqrt 3 * L * β) +
        2 * M * (2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) * ρ_rem +
          (2 * L) ^ 3 * ρ_rem ^ 2) := by
  have hL : 0 < L := by linarith
  have h2L : 0 < 2 * L := by positivity
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  set β := cgoBetaND ξ s
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  set ρ_rem := L * M / (Real.pi * s - L * M)
  have hden_pos : 0 < Real.pi * s - L * M := by
    have h1 := (div_lt_iff₀ Real.pi_pos).mp hs_big; linarith
  have hρ_nn : 0 ≤ ρ_rem := by positivity
  -- Boundary constancy of γ₁, γ₂ and vanishing of ∇(√γ_j) on ∂Q_L
  have hnot_bdry : ∀ x : R3, (∃ j : Fin 3, |⟪b3 j, x⟫| = L / 2) → x ∉ tsupport (fun z => γ₁ z - 1) ∧
      x ∉ tsupport (fun z => γ₂ z - 1) := by
    rintro x ⟨j, hj⟩
    have hxX : x ∉ X := fun hx => by
      have hb := hXsub hx
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      have hcs : |⟪b3 j, x⟫| ≤ R := by
        calc |⟪b3 j, x⟫| ≤ ‖b3 j‖ * ‖x‖ := abs_real_inner_le_norm _ _
          _ = ‖x‖ := by rw [b3.orthonormal.1 j, one_mul]
          _ ≤ R := hb
      linarith
    exact ⟨fun h => hxX (hsupp₁ h), fun h => hxX (hsupp₂ h)⟩
  have hbdry_one : ∀ x : R3, (∃ j : Fin 3, |⟪b3 j, x⟫| = L / 2) →
      realCondSqrt γ₁ x = 1 ∧ realCondSqrt γ₂ x = 1 := fun x hx => by
    have ⟨hn1, hn2⟩ := hnot_bdry x hx
    have h1 : γ₁ x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => γ₁ z - 1) hn1
    have h2 : γ₂ x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => γ₂ z - 1) hn2
    have e1 : γ₁ x = 1 := by linarith
    have e2 : γ₂ x = 1 := by linarith
    simp [realCondSqrt, e1, e2]
  have hds_zero : ∀ {γ : R3 → ℝ}, tsupport (fun z => γ z - 1) ⊆ X →
      ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        dirDeriv b3 j (realCondSqrt γ) (boxPoint b3 j (L / 2) y) = 0 ∧
        dirDeriv b3 j (realCondSqrt γ) (boxPoint b3 j (-L / 2) y) = 0 := by
    intro γ hsp j y _
    have hloc : ∀ t : ℝ, |t| = L / 2 →
        dirDeriv b3 j (realCondSqrt γ) (boxPoint b3 j t y) = 0 := fun t ht => by
      set x := boxPoint b3 j t y
      have hxX : x ∉ tsupport (fun z => γ z - 1) := fun hx => by
        have hb := hXsub (hsp hx)
        rw [Metric.mem_closedBall, dist_zero_right] at hb
        have hcs : |⟪b3 j, x⟫| ≤ R := by
          calc |⟪b3 j, x⟫| ≤ ‖b3 j‖ * ‖x‖ := abs_real_inner_le_norm _ _
            _ = ‖x‖ := by rw [b3.orthonormal.1 j, one_mul]
            _ ≤ R := hb
        rw [boxPoint_inner_same, ht] at hcs; linarith
      have hev : realCondSqrt γ =ᶠ[𝓝 x] Function.const R3 (1 : ℂ) := by
        have hopen : IsOpen (tsupport (fun z => γ z - 1))ᶜ := (isClosed_tsupport _).isOpen_compl
        filter_upwards [hopen.mem_nhds hxX] with z hz
        have h0 : γ z - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => γ w - 1) hz
        have h1 : γ z = 1 := by linarith
        simp [realCondSqrt, h1]
      unfold dirDeriv
      rw [hev.fderiv_eq, fderiv_const]; simp
    exact ⟨hloc (L / 2) (abs_of_pos (by linarith)),
      hloc (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩
  -- Prove the inequality by showing it holds up to any η > 0 using ε(η) → 0⁺!
  set RHS : ℝ := δ * cgoTraceH1Factor3D L c_min M₁ M s β * Real.exp (Real.sqrt 3 * L * β) +
      2 * M * (2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) * ρ_rem + (2 * L) ^ 3 * ρ_rem ^ 2)
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- Uniform H¹(Q_L) bound on (realCondSqrt γ)⁻¹ * v for any γ with bounds (c_min, M₁)
  set H1_bd : ℝ := cgoTraceH1Factor3D L c_min M₁ M s β * Real.exp (Real.sqrt 3 * L * β)
  have hH1_nn : 0 ≤ H1_bd := by
    dsimp only [H1_bd]; unfold cgoTraceH1Factor3D; positivity
  set κ : ℝ := L ^ 2 / (12 * c_min ^ 2)
  have hκ_pos : 0 < κ := by positivity
  set K_err : ℝ := 4 * C_max * Real.sqrt (κ * H1_bd) + 1
  have hK_err_pos : 0 < K_err := by positivity
  set ε : ℝ := (η / K_err) ^ 2
  have hε : 0 < ε := pow_pos (div_pos hη hK_err_pos) 2
  obtain ⟨F₁, c₁, hres₁, hrem₁, hdv₁⟩ := cgo_fin_quasimode_exists_3D hX hR hXsub hRL hc_min hM
    hγ₁ hγ₁pos hsupp₁ hbnd₁ hq₁_le ξ hs hs_big 1 (by norm_num) hε
  obtain ⟨F₂, c₂, hres₂, hrem₂, hdv₂⟩ := cgo_fin_quasimode_exists_3D hX hR hXsub hRL hc_min hM
    hγ₂ hγ₂pos hsupp₂ hbnd₂ hq₂_le ξ hs hs_big (-1) (by norm_num) hε
  let v₁ := cgoFinWave3D ξ s (2 * L) 1 F₁ c₁
  let v₂ := cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂
  let u₁ := fun x => (realCondSqrt γ₁ x)⁻¹ * v₁ x
  let u₂ := fun x => (realCondSqrt γ₂ x)⁻¹ * v₂ x
  let w₁ := fun x => (realCondSqrt γ₂ x)⁻¹ * v₁ x
  let w₂ := fun x => (realCondSqrt γ₁ x)⁻¹ * v₂ x
  have hv₁_sm : ContDiff ℝ 2 v₁ := (contDiff_cgoFinWave3D ξ s (2 * L) 1 F₁ c₁).of_le (by simp)
  have hv₂_sm : ContDiff ℝ 2 v₂ := (contDiff_cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂).of_le (by simp)
  have hsinv_sm : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      ContDiff ℝ 2 (fun z => (realCondSqrt γ z)⁻¹) := fun hγ hp => by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hp z)).comp z (contDiff_realCondSqrt hγ
      hp).contDiffAt
  have hu₁_sm : ContDiff ℝ 2 u₁ := (hsinv_sm hγ₁ hγ₁pos).mul hv₁_sm
  have hu₂_sm : ContDiff ℝ 2 u₂ := (hsinv_sm hγ₂ hγ₂pos).mul hv₂_sm
  have hw₁_sm : ContDiff ℝ 2 w₁ := (hsinv_sm hγ₂ hγ₂pos).mul hv₁_sm
  have hw₂_sm : ContDiff ℝ 2 w₂ := (hsinv_sm hγ₁ hγ₁pos).mul hv₂_sm
  have hH1_u1 : h1NormSqC L (embH1C L hL u₁ (hu₁_sm.of_le (by norm_num))) ≤ H1_bd :=
    cgo_trace_h1NormSqC_le hL hc_min hs ξ hγ₁ hγ₁pos hbnd₁ hgrad₁ (by norm_num) hrem₁ hdv₁
  have hH1_u2 : h1NormSqC L (embH1C L hL u₂ (hu₂_sm.of_le (by norm_num))) ≤ H1_bd :=
    cgo_trace_h1NormSqC_le hL hc_min hs ξ hγ₂ hγ₂pos hbnd₂ hgrad₂ (by norm_num) hrem₂ hdv₂
  have hH1_w1 : h1NormSqC L (embH1C L hL w₁ (hw₁_sm.of_le (by norm_num))) ≤ H1_bd :=
    cgo_trace_h1NormSqC_le hL hc_min hs ξ hγ₂ hγ₂pos hbnd₂ hgrad₂ (by norm_num) hrem₁ hdv₁
  have hH1_w2 : h1NormSqC L (embH1C L hL w₂ (hw₂_sm.of_le (by norm_num))) ≤ H1_bd :=
    cgo_trace_h1NormSqC_le hL hc_min hs ξ hγ₁ hγ₁pos hbnd₁ hgrad₁ (by norm_num) hrem₂ hdv₂
  -- Now link weakIsoDtNPairingC(γ₁) - weakIsoDtNPairingC(γ₂) to ∫ (q₁ - q₂) v₁ v₂!
  set g1 := embH1C L hL u₁ (hu₁_sm.of_le (by norm_num))
  set g2 := embH1C L hL u₂ (hu₂_sm.of_le (by norm_num))
  set W1 := embH1C L hL w₁ (hw₁_sm.of_le (by norm_num))
  set W2 := embH1C L hL w₂ (hw₂_sm.of_le (by norm_num))
  set U1 := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₁.continuous)
    (isAnisoElliptic_isoMat3 hbnd₁) g1
  set U2 := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₂) g2
  -- g2 - W2 ∈ H10Box3C and g1 - W1 ∈ H10Box3C since γ₁ = γ₂ = 1 on ∂Q_L
  have hbdry_u2_w2 : ∀ x : R3, (∃ j : Fin 3, |⟪b3 j, x⟫| = L / 2) → u₂ x = w₂ x := fun x hx => by
    dsimp only [u₂, w₂]; rw [(hbdry_one x hx).1, (hbdry_one x hx).2]
  have hbdry_u1_w1 : ∀ x : R3, (∃ j : Fin 3, |⟪b3 j, x⟫| = L / 2) → u₁ x = w₁ x := fun x hx => by
    dsimp only [u₁, w₁]; rw [(hbdry_one x hx).1, (hbdry_one x hx).2]
  have hpair1_eq : weakIsoDtNPairingC hL hc_min hγ₁.continuous hbnd₁ g1 g2 =
      h1AnisoBilinC L (isoMat3 γ₁) U1 W2 := by
    have hmem_re : g2.1 - W2.1 ∈ H10Box3 L hL :=
      embH1_sub_mem_H10Box3_of_sameBdryTrace hL (Complex.reCLM.contDiff.comp hu₂_sm)
        (Complex.reCLM.contDiff.comp hw₂_sm) fun j y _ =>
        ⟨by simp only [Function.comp_apply,
              hbdry_u2_w2 (boxPoint b3 j (L / 2) y)
                ⟨j, by rw [boxPoint_inner_same, abs_of_pos (by linarith)]⟩],
         by simp only [Function.comp_apply,
              hbdry_u2_w2 (boxPoint b3 j (-L / 2) y)
                ⟨j, by rw [boxPoint_inner_same, neg_div, abs_neg, abs_of_pos (by linarith)]⟩]⟩
    have hmem_im : g2.2 - W2.2 ∈ H10Box3 L hL :=
      embH1_sub_mem_H10Box3_of_sameBdryTrace hL (Complex.imCLM.contDiff.comp hu₂_sm)
        (Complex.imCLM.contDiff.comp hw₂_sm) fun j y _ =>
        ⟨by simp only [Function.comp_apply,
              hbdry_u2_w2 (boxPoint b3 j (L / 2) y)
                ⟨j, by rw [boxPoint_inner_same, abs_of_pos (by linarith)]⟩],
         by simp only [Function.comp_apply,
              hbdry_u2_w2 (boxPoint b3 j (-L / 2) y)
                ⟨j, by rw [boxPoint_inner_same, neg_div, abs_neg, abs_of_pos (by linarith)]⟩]⟩
    have hsub_zero : ∀ (a : H1Box3 L) (e : H1Box3 L),
        (∀ φ ∈ H10Box3 L hL, h1AnisoBilin L (isoMat3 γ₁) a φ = 0) →
        ∀ b₁ b₂ : H1Box3 L, b₁ - b₂ ∈ H10Box3 L hL →
          h1AnisoBilin L (isoMat3 γ₁) a b₁ = h1AnisoBilin L (isoMat3 γ₁) a b₂ := by
      intro a _ ha b₁ b₂ hbm
      have h0 := ha (b₁ - b₂) hbm
      rw [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγ₁.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁)] at h0
      linarith
    have hhar1 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) g1.1
    have hhar2 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) g1.2
    unfold weakIsoDtNPairingC h1AnisoBilinC
    rw [hsub_zero U1.1 (g2.1 - W2.1) hhar1 g2.1 W2.1 hmem_re,
      hsub_zero U1.2 (g2.2 - W2.2) hhar2 g2.2 W2.2 hmem_im,
      hsub_zero U1.1 (g2.2 - W2.2) hhar1 g2.2 W2.2 hmem_im,
      hsub_zero U1.2 (g2.1 - W2.1) hhar2 g2.1 W2.1 hmem_re]
  have hpair2_eq : weakIsoDtNPairingC hL hc_min hγ₂.continuous hbnd₂ g1 g2 =
      h1AnisoBilinC L (isoMat3 γ₂) W1 U2 := by
    rw [weakIsoDtNPairingC_symm hL hc_min hγ₂.continuous hbnd₂ g1 g2]
    have hmem_re : g1.1 - W1.1 ∈ H10Box3 L hL :=
      embH1_sub_mem_H10Box3_of_sameBdryTrace hL (Complex.reCLM.contDiff.comp hu₁_sm)
        (Complex.reCLM.contDiff.comp hw₁_sm) fun j y _ =>
        ⟨by simp only [Function.comp_apply,
              hbdry_u1_w1 (boxPoint b3 j (L / 2) y)
                ⟨j, by rw [boxPoint_inner_same, abs_of_pos (by linarith)]⟩],
         by simp only [Function.comp_apply,
              hbdry_u1_w1 (boxPoint b3 j (-L / 2) y)
                ⟨j, by rw [boxPoint_inner_same, neg_div, abs_neg, abs_of_pos (by linarith)]⟩]⟩
    have hmem_im : g1.2 - W1.2 ∈ H10Box3 L hL :=
      embH1_sub_mem_H10Box3_of_sameBdryTrace hL (Complex.imCLM.contDiff.comp hu₁_sm)
        (Complex.imCLM.contDiff.comp hw₁_sm) fun j y _ =>
        ⟨by simp only [Function.comp_apply,
              hbdry_u1_w1 (boxPoint b3 j (L / 2) y)
                ⟨j, by rw [boxPoint_inner_same, abs_of_pos (by linarith)]⟩],
         by simp only [Function.comp_apply,
              hbdry_u1_w1 (boxPoint b3 j (-L / 2) y)
                ⟨j, by rw [boxPoint_inner_same, neg_div, abs_neg, abs_of_pos (by linarith)]⟩]⟩
    have hsub_zero : ∀ (a : H1Box3 L),
        (∀ φ ∈ H10Box3 L hL, h1AnisoBilin L (isoMat3 γ₂) a φ = 0) →
        ∀ b₁ b₂ : H1Box3 L, b₁ - b₂ ∈ H10Box3 L hL →
          h1AnisoBilin L (isoMat3 γ₂) a b₁ = h1AnisoBilin L (isoMat3 γ₂) a b₂ := by
      intro a ha b₁ b₂ hbm
      have h0 := ha (b₁ - b₂) hbm
      rw [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₂)] at h0
      linarith
    have hhar1 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) g2.1
    have hhar2 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) g2.2
    have hsym := fun a b => h1AnisoBilin_symm (L := L) (A := isoMat3 γ₂)
      (fun x => (isAnisoElliptic_isoMat3 hbnd₂ x).1) a b
    unfold weakIsoDtNPairingC h1AnisoBilinC
    rw [hsub_zero U2.1 hhar1 g1.1 W1.1 hmem_re, hsub_zero U2.2 hhar2 g1.2 W1.2 hmem_im,
      hsub_zero U2.1 hhar1 g1.2 W1.2 hmem_im, hsub_zero U2.2 hhar2 g1.1 W1.1 hmem_re,
      hsym U2.1 W1.1, hsym U2.2 W1.2, hsym U2.1 W1.2, hsym U2.2 W1.1]
    exact congrArg₂ (fun a b : ℝ => (a : ℂ) + Complex.I * (b : ℂ)) rfl (add_comm _ _)
  -- Exact classical Liouville difference on smooth quasimodes
  have hcl_diff : h1AnisoBilinC L (isoMat3 γ₁) g1 W2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2 =
      ∫ x in boxSetND b3 L, (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x *
        v₂ x := by
    rw [h1AnisoBilinC_embH1C hL (continuous_isoMat3 hγ₁.continuous) (hu₁_sm.of_le (by norm_num))
        (hw₂_sm.of_le (by norm_num)),
      h1AnisoBilinC_embH1C hL (continuous_isoMat3 hγ₂.continuous) (hw₁_sm.of_le (by norm_num))
        (hu₂_sm.of_le (by norm_num)),
      liouville_bilin_identity_C hL hγ₁ hγ₁pos (hds_zero hsupp₁) hv₁_sm hv₂_sm,
      liouville_bilin_identity_C hL hγ₂ hγ₂pos (hds_zero hsupp₂) hv₁_sm hv₂_sm]
    have hq_cont : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
        Continuous (liouvillePotentialReal γ) := fun {γ} hγ hp => by
      have hs := contDiff_realCondSqrt hγ hp
      have hl : Continuous (laplacian (realCondSqrt γ)) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt γ))]
        exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hs
      exact hl.div hs.continuous (realCondSqrt_ne_zero hp)
    have hi1 : IntegrableOn (fun x => liouvillePotentialReal γ₁ x * v₁ x * v₂ x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        (((hq_cont hγ₁ hγ₁pos).mul hv₁_sm.continuous).mul hv₂_sm.continuous)
    have hi2 : IntegrableOn (fun x => liouvillePotentialReal γ₂ x * v₁ x * v₂ x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        (((hq_cont hγ₂ hγ₂pos).mul hv₁_sm.continuous).mul hv₂_sm.continuous)
    have hcancel : ((∫ x in boxSetND b3 L, ∑ j : Fin 3, dirDeriv b3 j v₁ x * dirDeriv b3 j v₂ x) +
          ∫ x in boxSetND b3 L, liouvillePotentialReal γ₁ x * v₁ x * v₂ x) -
        ((∫ x in boxSetND b3 L, ∑ j : Fin 3, dirDeriv b3 j v₁ x * dirDeriv b3 j v₂ x) +
          ∫ x in boxSetND b3 L, liouvillePotentialReal γ₂ x * v₁ x * v₂ x) =
        (∫ x in boxSetND b3 L, liouvillePotentialReal γ₁ x * v₁ x * v₂ x) -
          ∫ x in boxSetND b3 L, liouvillePotentialReal γ₂ x * v₁ x * v₂ x := by ring
    rw [hcancel, ← integral_sub hi1 hi2]
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
  -- Bound the lift-to-quasimode errors via aniso_box_H1_apriori_est_weak_C
  have hap1 := (aniso_box_H1_apriori_est_weak_C hL hc_min (contDiff_isoMat3 hγ₁)
    (isAnisoElliptic_isoMat3 hbnd₁) hu₁_sm).trans
      (mul_le_mul_of_nonneg_left hres₁ hκ_pos.le)
  have hap2 := (aniso_box_H1_apriori_est_weak_C hL hc_min (contDiff_isoMat3 hγ₂)
    (isAnisoElliptic_isoMat3 hbnd₂) hu₂_sm).trans
      (mul_le_mul_of_nonneg_left hres₂ hκ_pos.le)
  have herr1 : ‖h1AnisoBilinC L (isoMat3 γ₁) U1 W2 - h1AnisoBilinC L (isoMat3 γ₁) g1 W2‖ ≤
      2 * C_max * Real.sqrt (κ * ε) * Real.sqrt H1_bd := by
    have hsub : h1AnisoBilinC L (isoMat3 γ₁) U1 W2 - h1AnisoBilinC L (isoMat3 γ₁) g1 W2 =
        h1AnisoBilinC L (isoMat3 γ₁) (U1.1 - g1.1, U1.2 - g1.2) W2 := by
      unfold h1AnisoBilinC
      simp only [h1AnisoBilin_sub_left hc_min (continuous_isoMat3 hγ₁.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁)]
      push_cast; ring
    rw [hsub]
    have hb := norm_h1AnisoBilinC_le hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (U1.1 - g1.1, U1.2 - g1.2) W2
    have hW2_g : h1GradNormSqC L W2 ≤ H1_bd := by
      refine le_trans ?_ hH1_w2
      unfold h1GradNormSqC h1NormSqC h1ValNormSq; linarith [sq_nonneg ‖h1ValLp L W2.1‖,
        sq_nonneg ‖h1ValLp L W2.2‖]
    exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hap1) (by positivity))
      (Real.sqrt_le_sqrt hW2_g) (Real.sqrt_nonneg _) (by positivity))
  have herr2 : ‖h1AnisoBilinC L (isoMat3 γ₂) W1 U2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2‖ ≤
      2 * C_max * Real.sqrt (κ * ε) * Real.sqrt H1_bd := by
    have hsub : h1AnisoBilinC L (isoMat3 γ₂) W1 U2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2 =
        h1AnisoBilinC L (isoMat3 γ₂) W1 (U2.1 - g2.1, U2.2 - g2.2) := by
      unfold h1AnisoBilinC
      simp only [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₂)]
      push_cast; ring
    rw [hsub]
    have hb := norm_h1AnisoBilinC_le hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) W1 (U2.1 - g2.1, U2.2 - g2.2)
    have hW1_g : h1GradNormSqC L W1 ≤ H1_bd := by
      refine le_trans ?_ hH1_w1
      unfold h1GradNormSqC h1NormSqC h1ValNormSq; linarith [sq_nonneg ‖h1ValLp L W1.1‖,
        sq_nonneg ‖h1ValLp L W1.2‖]
    calc _ ≤ 2 * C_max * Real.sqrt H1_bd * Real.sqrt (κ * ε) :=
          hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW1_g) (by positivity))
            (Real.sqrt_le_sqrt hap2) (Real.sqrt_nonneg _) (by positivity))
      _ = 2 * C_max * Real.sqrt (κ * ε) * Real.sqrt H1_bd := by ring
  -- Bound ‖∫ (q₁ - q₂) v₁ v₂ - ∫ (q₁ - q₂) e^{-i ⟨ξ, x⟩}‖
  have hrem_int : ‖(∫ x in boxSetND b3 L,
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x) -
      (∫ x in boxSetND b3 L,
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)))‖ ≤
      2 * M * (2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) * ρ_rem + (2 * L) ^ 3 * ρ_rem ^ 2) := by
    let ψ₁ := cgoFinRem3D ξ (2 * L) F₁ c₁
    let ψ₂ := cgoFinRem3D ξ (2 * L) F₂ c₂
    have hψ₁_c : Continuous ψ₁ := (contDiff_cgoFinRem3D ξ (2 * L) F₁ c₁).continuous
    have hψ₂_c : Continuous ψ₂ := (contDiff_cgoFinRem3D ξ (2 * L) F₂ c₂).continuous
    have hq_cont : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
        Continuous (liouvillePotentialReal γ) := fun {γ} hγ hp => by
      have hs := contDiff_realCondSqrt hγ hp
      have hl : Continuous (laplacian (realCondSqrt γ)) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt γ))]
        exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hs
      exact hl.div hs.continuous (realCondSqrt_ne_zero hp)
    have hqdiff_c : Continuous (fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x)
      :=
      (hq_cont hγ₁ hγ₁pos).sub (hq_cont hγ₂ hγ₂pos)
    have hexp_c : Continuous (fun x : R3 => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    have hi_cgo : IntegrableOn
        (fun x => (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        ((hqdiff_c.mul hv₁_sm.continuous).mul hv₂_sm.continuous)
    have hi_exp : IntegrableOn
        (fun x => (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)))
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L (hqdiff_c.mul hexp_c)
    rw [← integral_sub hi_cgo hi_exp]
    have hcs_box : ∀ {f g : R3 → ℝ}, Continuous f → Continuous g →
        (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
        ∫ x in boxSetND b3 L, f x * g x ≤
          Real.sqrt (∫ x in boxSetND b3 L, f x ^ 2) * Real.sqrt (∫ x in boxSetND b3 L, g x ^ 2) :=
            by
      intro f g hf hg hf0 hg0
      have h1 := sq_integral_mul_le_boxSetND b3 L hf hg
      have hnn : 0 ≤ ∫ x in boxSetND b3 L, f x * g x :=
        setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ => mul_nonneg (hf0 x) (hg0 x)
      have hsq := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq hnn, Real.sqrt_mul
        (setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ => sq_nonneg _)] at hsq
      exact hsq
    have hvol : ∫ _x in boxSetND b3 L, (1 : ℝ) ^ 2 = L ^ 3 := by
      simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      have hpre := preimage_boxCoordEquiv_boxSetND b3 L
      have hmp := measurePreserving_boxCoordEquiv b3
      rw [← hmp.measure_preimage (measurableSet_boxSetND b3 L).nullMeasurableSet, hpre,
        volume_boxCube 3 hL.le, ENNReal.toReal_ofReal (by positivity)]
    have hsqrt_L3 : Real.sqrt (L ^ 3) = L ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast L 3, ← Real.rpow_mul hL.le]; norm_num
    have hsqrt_2L3 : Real.sqrt ((2 * L) ^ 3) = (2 * L) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * L) 3, ← Real.rpow_mul h2L.le]; norm_num
    have hL1_ψ1 : ∫ x in boxSetND b3 L, ‖ψ₁ x‖ ≤ L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) * ρ_rem :=
      by
      have h := hcs_box continuous_const hψ₁_c.norm (fun _ => zero_le_one) (fun _ => norm_nonneg _)
      simp only [one_mul] at h
      rw [hvol, hsqrt_L3] at h
      have hs2 : Real.sqrt (∫ x in boxSetND b3 L, ‖ψ₁ x‖ ^ 2) ≤ (2 * L) ^ (3 / 2 : ℝ) * ρ_rem := by
        calc _ ≤ Real.sqrt ((2 * L) ^ 3 * ρ_rem ^ 2) := Real.sqrt_le_sqrt hrem₁
          _ = Real.sqrt ((2 * L) ^ 3) * ρ_rem := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ_nn]
          _ = (2 * L) ^ (3 / 2 : ℝ) * ρ_rem := by rw [hsqrt_2L3]
      calc _ ≤ L ^ (3 / 2 : ℝ) * ((2 * L) ^ (3 / 2 : ℝ) * ρ_rem) :=
            h.trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
        _ = _ := by ring
    have hL1_ψ2 : ∫ x in boxSetND b3 L, ‖ψ₂ x‖ ≤ L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) * ρ_rem :=
      by
      have h := hcs_box continuous_const hψ₂_c.norm (fun _ => zero_le_one) (fun _ => norm_nonneg _)
      simp only [one_mul] at h
      rw [hvol, hsqrt_L3] at h
      have hs2 : Real.sqrt (∫ x in boxSetND b3 L, ‖ψ₂ x‖ ^ 2) ≤ (2 * L) ^ (3 / 2 : ℝ) * ρ_rem := by
        calc _ ≤ Real.sqrt ((2 * L) ^ 3 * ρ_rem ^ 2) := Real.sqrt_le_sqrt hrem₂
          _ = Real.sqrt ((2 * L) ^ 3) * ρ_rem := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ_nn]
          _ = (2 * L) ^ (3 / 2 : ℝ) * ρ_rem := by rw [hsqrt_2L3]
      calc _ ≤ L ^ (3 / 2 : ℝ) * ((2 * L) ^ (3 / 2 : ℝ) * ρ_rem) :=
            h.trans (mul_le_mul_of_nonneg_left hs2 (by positivity))
        _ = _ := by ring
    have hL1_prod : ∫ x in boxSetND b3 L, ‖ψ₁ x‖ * ‖ψ₂ x‖ ≤ (2 * L) ^ 3 * ρ_rem ^ 2 := by
      have h := hcs_box hψ₁_c.norm hψ₂_c.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hs1 : Real.sqrt (∫ x in boxSetND b3 L, ‖ψ₁ x‖ ^ 2) ≤
        Real.sqrt ((2 * L) ^ 3 * ρ_rem ^ 2) :=
        Real.sqrt_le_sqrt hrem₁
      have hs2 : Real.sqrt (∫ x in boxSetND b3 L, ‖ψ₂ x‖ ^ 2) ≤
        Real.sqrt ((2 * L) ^ 3 * ρ_rem ^ 2) :=
        Real.sqrt_le_sqrt hrem₂
      calc _ ≤ Real.sqrt ((2 * L) ^ 3 * ρ_rem ^ 2) * Real.sqrt ((2 * L) ^ 3 * ρ_rem ^ 2) :=
            h.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = (2 * L) ^ 3 * ρ_rem ^ 2 := Real.mul_self_sqrt (by positivity)
    have hpt_diff : ∀ x ∈ boxSetND b3 L,
        ‖(liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x -
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
            Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ ≤
        2 * M * (‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) := fun x _ => by
      have hv12 : v₁ x * v₂ x = Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (1 + ψ₁ x) * (1 + ψ₂ x) :=
        by
        dsimp only [v₁, v₂, ψ₁, ψ₂]; unfold cgoFinWave3D
        calc cgoPlaneWaveND (cgoSignedVec3D ξ s 1) x * (1 + cgoFinRem3D ξ (2 * L) F₁ c₁ x) *
              (cgoPlaneWaveND (cgoSignedVec3D ξ s (-1)) x * (1 + cgoFinRem3D ξ (2 * L) F₂ c₂ x))
            = (cgoPlaneWaveND (cgoSignedVec3D ξ s 1) x *
                cgoPlaneWaveND (cgoSignedVec3D ξ s (-1)) x) *
                (1 + cgoFinRem3D ξ (2 * L) F₁ c₁ x) * (1 + cgoFinRem3D ξ (2 * L) F₂ c₂ x) := by ring
          _ = _ := by rw [cgoPlaneWaveND_signed_mul]
      have hfac : (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x -
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
            Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) =
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
            Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) := by
        rw [mul_assoc, hv12]; ring
      rw [hfac, norm_mul, norm_mul]
      have hexp1 : ‖Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 := by
        rw [show -Complex.I * (⟪ξ, x⟫ : ℂ) = ((-⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one]
      have hq2M : ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ≤ 2 * M := by
        calc _ ≤ ‖liouvillePotentialReal γ₁ x‖ + ‖liouvillePotentialReal γ₂ x‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hq₁_le x) (hq₂_le x)
          _ = 2 * M := by ring
      have hψtri : ‖ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x‖ ≤ ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖ := by
        calc _ ≤ ‖ψ₁ x + ψ₂ x‖ + ‖ψ₁ x * ψ₂ x‖ := norm_add_le _ _
          _ ≤ (‖ψ₁ x‖ + ‖ψ₂ x‖) + ‖ψ₁ x‖ * ‖ψ₂ x‖ := by
              rw [norm_mul]; exact add_le_add (norm_add_le _ _) le_rfl
      exact mul_le_mul hq2M hψtri (norm_nonneg _) (by positivity)
    calc ‖∫ x in boxSetND b3 L, _‖
        ≤ ∫ x in boxSetND b3 L, ‖(liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          v₁ x * v₂ x -
            (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
              Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in boxSetND b3 L, 2 * M * (‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) :=
          setIntegral_mono_on
            (integrableOn_boxSetND_real_of_continuous b3 L
              (((hqdiff_c.mul hv₁_sm.continuous).mul hv₂_sm.continuous).sub
                (hqdiff_c.mul hexp_c)).norm)
            (integrableOn_boxSetND_real_of_continuous b3 L
              (continuous_const.mul ((hψ₁_c.norm.add hψ₂_c.norm).add (hψ₁_c.norm.mul hψ₂_c.norm))))
            (measurableSet_boxSetND b3 L) hpt_diff
      _ = 2 * M * ((∫ x in boxSetND b3 L, ‖ψ₁ x‖) + (∫ x in boxSetND b3 L, ‖ψ₂ x‖) +
            ∫ x in boxSetND b3 L, ‖ψ₁ x‖ * ‖ψ₂ x‖) := by
          have hi1 : IntegrableOn (fun x => ‖ψ₁ x‖) (boxSetND b3 L) volume :=
            integrableOn_boxSetND_real_of_continuous b3 L hψ₁_c.norm
          have hi2 : IntegrableOn (fun x => ‖ψ₂ x‖) (boxSetND b3 L) volume :=
            integrableOn_boxSetND_real_of_continuous b3 L hψ₂_c.norm
          have hi12 : IntegrableOn (fun x => ‖ψ₁ x‖ + ‖ψ₂ x‖) (boxSetND b3 L) volume := hi1.add hi2
          have hi3 : IntegrableOn (fun x => ‖ψ₁ x‖ * ‖ψ₂ x‖) (boxSetND b3 L) volume :=
            integrableOn_boxSetND_real_of_continuous b3 L (hψ₁_c.norm.mul hψ₂_c.norm)
          rw [integral_const_mul, integral_add hi12 hi3, integral_add hi1 hi2]
      _ ≤ 2 * M * (2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) * ρ_rem + (2 * L) ^ 3 * ρ_rem ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hL1_ψ1, hL1_ψ2, hL1_prod]) (by positivity)
  -- Assemble all four pieces via triangle inequality!
  have hdtn_bd : ‖weakIsoDtNPairingC hL hc_min hγ₁.continuous hbnd₁ g1 g2 -
      weakIsoDtNPairingC hL hc_min hγ₂.continuous hbnd₂ g1 g2‖ ≤ δ * H1_bd := by
    have h := hdtn_δ hu₁_sm hu₂_sm
    calc _ ≤ δ * Real.sqrt H1_bd * Real.sqrt H1_bd :=
          h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH1_u1) hδ)
            (Real.sqrt_le_sqrt hH1_u2) (Real.sqrt_nonneg _) (by positivity))
      _ = δ * (Real.sqrt H1_bd * Real.sqrt H1_bd) := by ring
      _ = δ * H1_bd := by rw [Real.mul_self_sqrt hH1_nn]
  have hε_bound : 4 * C_max * Real.sqrt (κ * ε) * Real.sqrt H1_bd ≤ η := by
    have hsq : Real.sqrt (κ * ε) * Real.sqrt H1_bd = Real.sqrt (κ * H1_bd) * (η / K_err) := by
      rw [Real.sqrt_mul hκ_pos.le, Real.sqrt_mul hκ_pos.le,
        show Real.sqrt ε = η / K_err from Real.sqrt_sq (div_pos hη hK_err_pos).le]
      ring
    rw [mul_assoc, hsq, ← mul_assoc]
    have h1 : 4 * C_max * Real.sqrt (κ * H1_bd) ≤ K_err := by dsimp only [K_err]; linarith
    calc (4 * C_max * Real.sqrt (κ * H1_bd)) * (η / K_err)
        ≤ K_err * (η / K_err) := mul_le_mul_of_nonneg_right h1 (div_pos hη hK_err_pos).le
      _ = η := mul_div_cancel₀ η hK_err_pos.ne'
  set I_four : ℂ := ∫ x in boxSetND b3 L,
    (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
      Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))
  set I_cgo : ℂ := ∫ x in boxSetND b3 L,
    (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁ x * v₂ x
  have hdecomp : I_four =
      (weakIsoDtNPairingC hL hc_min hγ₁.continuous hbnd₁ g1 g2 -
        weakIsoDtNPairingC hL hc_min hγ₂.continuous hbnd₂ g1 g2) -
      (h1AnisoBilinC L (isoMat3 γ₁) U1 W2 - h1AnisoBilinC L (isoMat3 γ₁) g1 W2) +
      (h1AnisoBilinC L (isoMat3 γ₂) W1 U2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2) -
      (I_cgo - I_four) := by
    rw [hpair1_eq, hpair2_eq, ← hcl_diff]; ring
  rw [hdecomp]
  have ht1 := norm_sub_le
    ((weakIsoDtNPairingC hL hc_min hγ₁.continuous hbnd₁ g1 g2 -
        weakIsoDtNPairingC hL hc_min hγ₂.continuous hbnd₂ g1 g2) -
      (h1AnisoBilinC L (isoMat3 γ₁) U1 W2 - h1AnisoBilinC L (isoMat3 γ₁) g1 W2) +
      (h1AnisoBilinC L (isoMat3 γ₂) W1 U2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2)) (I_cgo - I_four)
  have ht2 := norm_add_le
    ((weakIsoDtNPairingC hL hc_min hγ₁.continuous hbnd₁ g1 g2 -
        weakIsoDtNPairingC hL hc_min hγ₂.continuous hbnd₂ g1 g2) -
      (h1AnisoBilinC L (isoMat3 γ₁) U1 W2 - h1AnisoBilinC L (isoMat3 γ₁) g1 W2))
    (h1AnisoBilinC L (isoMat3 γ₂) W1 U2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2)
  have ht3 := norm_sub_le
    (weakIsoDtNPairingC hL hc_min hγ₁.continuous hbnd₁ g1 g2 -
      weakIsoDtNPairingC hL hc_min hγ₂.continuous hbnd₂ g1 g2)
    (h1AnisoBilinC L (isoMat3 γ₁) U1 W2 - h1AnisoBilinC L (isoMat3 γ₁) g1 W2)
  linarith [ht1, ht2, ht3, hdtn_bd, herr1, herr2, hrem_int, hε_bound]

/-- **End-to-End 3D Sylvester–Uhlmann Global Calderón Uniqueness Directly from Weak `H¹(Q_L)`
Conormal DtN Data (ZERO `hdata` / Scattering-Transform Hypothesis, ZERO `C²` Solver Assumption):**
If two positive `C²` conductivities `γ₁, γ₂ : ℝ³ → ℝ` agree with `1` outside `X ⊆ closedBall 0 R`
(`2 R < L`), are uniformly bounded in `[c_min, C_max]`, and have equal weak `H¹(Q_L)` conormal
Dirichlet-to-Neumann pairings (`HasEqualWeakH1AnisoDtN`), then **`γ₁ = γ₂` everywhere on `ℝ³`**! -/
theorem calderon_end_to_end_uniqueness_3D_H1 {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1AnisoDtN (by linarith : 0 < L) hc_min
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    γ₁ = γ₂ := by
  have hL : 0 < L := by linarith
  -- Obtain finite gradient and Liouville-potential bounds M₁, M from compactness of closedBox3 L!
  have hcont_q : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialReal γ) := fun {γ} hγ hp => by
    have hs := contDiff_realCondSqrt hγ hp
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt γ))]
      exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hs
    exact hl.div hs.continuous (realCondSqrt_ne_zero hp)
  have hq_supp : ∀ {γ : R3 → ℝ}, tsupport (fun z => γ z - 1) ⊆ X →
      ∀ x, x ∉ boxSetND b3 L → liouvillePotentialReal γ x = 0 := fun hsp x hnx =>
    liouvillePotentialReal_eq_zero_of_notMem_tsupport fun h =>
      hnx (closedBall_subset_boxSetND hRL b3 (hXsub (hsp h)))
  obtain ⟨Mq1, hMq1⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (hcont_q hγ₁ hγ₁pos).continuousOn
  obtain ⟨Mq2, hMq2⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (hcont_q hγ₂ hγ₂pos).continuousOn
  set M : ℝ := max (max Mq1 Mq2) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hq₁_le : ∀ x, ‖liouvillePotentialReal γ₁ x‖ ≤ M := fun x => by
    by_cases hx : x ∈ boxSetND b3 L
    · exact (hMq1 x (boxSetND_subset_closedBox3 L hx)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · rw [hq_supp hsupp₁ x hx, norm_zero]; exact hM_pos.le
  have hq₂_le : ∀ x, ‖liouvillePotentialReal γ₂ x‖ ≤ M := fun x => by
    by_cases hx : x ∈ boxSetND b3 L
    · exact (hMq2 x (boxSetND_subset_closedBox3 L hx)).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · rw [hq_supp hsupp₂ x hx, norm_zero]; exact hM_pos.le
  have hgrad_bd : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ →
      ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ x (b3 j)| ≤ M1 := by
    intro γ hγ
    have hcont : Continuous (fun x => ∑ j : Fin 3, |fderiv ℝ γ x (b3 j)|) :=
      continuous_finsetSum _ fun j _ =>
        ((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
          (hγ.continuous_fderiv (by norm_num))).abs
    obtain ⟨B, hB⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x hx j => ?_⟩
    have h1 : |fderiv ℝ γ x (b3 j)| ≤ ∑ k : Fin 3, |fderiv ℝ γ x (b3 k)| :=
      Finset.single_le_sum (f := fun k : Fin 3 => |fderiv ℝ γ x (b3 k)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := hB x (boxSetND_subset_closedBox3 L hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h2
    exact h1.trans (h2.trans (le_max_left _ _))
  obtain ⟨M1a, hM1a, hg1⟩ := hgrad_bd hγ₁
  obtain ⟨M1b, hM1b, hg2⟩ := hgrad_bd hγ₂
  set M₁ : ℝ := max M1a M1b
  have hM₁ : 0 ≤ M₁ := hM1a.trans (le_max_left _ _)
  -- Step 1: Fourier transform of q₁ - q₂ vanishes everywhere by sending s → ∞!
  have hfour_zero : ∀ ξ : R3,
      ∫ x in boxSetND b3 L,
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) = 0 := by
    intro ξ
    by_contra hne
    set N₀ : ℝ := ‖∫ x in boxSetND b3 L,
      (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
        Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖
    have hN₀ : 0 < N₀ := norm_pos_iff.mpr hne
    set C_rem : ℝ := 2 * M * (2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) + (2 * L) ^ 3)
    have hCrem_pos : 0 < C_rem := by positivity
    set s : ℝ :=
      max (2 * L * M / Real.pi) (2 * L * M * C_rem / (Real.pi * N₀) + 2 * L * M / Real.pi)
    have hs : 0 < s := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hs_big : L * M / Real.pi < s := by
      have h1 : 2 * L * M / Real.pi ≤ s := le_max_left _ _
      have h2eq : 2 * L * M / Real.pi = 2 * (L * M / Real.pi) := by ring
      have hpos : 0 < L * M / Real.pi := by positivity
      linarith
    have hbd := weak_dtn_to_fourier_3D_H1 hX hR hXsub hRL hc_min hM₁ hM_pos.le le_rfl
      hγ₁ hγ₂ hγ₁pos hγ₂pos hsupp₁ hsupp₂ hbnd₁ hbnd₂
      (fun x hx j => (hg1 x hx j).trans (le_max_left _ _))
      (fun x hx j => (hg2 x hx j).trans (le_max_right _ _))
      hq₁_le hq₂_le (fun hg₁ hg₂ => by
        rw [weakIsoDtNPairingC_eq_of_hasEqualWeakH1 hL hc_min hγ₁.continuous hγ₂.continuous
          hbnd₁ hbnd₂ hdtn hg₁ hg₂, sub_self, norm_zero, zero_mul, zero_mul])
      ξ hs hs_big
    simp only [zero_mul, zero_add] at hbd
    set ρ := L * M / (Real.pi * s - L * M)
    have hden_ge : Real.pi * s / 2 ≤ Real.pi * s - L * M := by
      have h1 : 2 * L * M / Real.pi ≤ s := le_max_left _ _
      have h2 := (div_le_iff₀ Real.pi_pos).mp h1
      linarith
    have hden_pos : 0 < Real.pi * s - L * M := by linarith [mul_pos Real.pi_pos hs]
    have hρ_nn : 0 ≤ ρ := div_nonneg (by positivity) hden_pos.le
    have hρ_le1 : ρ ≤ 1 := by
      dsimp only [ρ]
      rw [div_le_one hden_pos]
      have h1 : 2 * L * M / Real.pi ≤ s := le_max_left _ _
      have h2 := (div_le_iff₀ Real.pi_pos).mp h1
      linarith
    have hρ_lt : ρ * C_rem < N₀ := by
      have hden_gt : 2 * L * M * C_rem / N₀ < Real.pi * s - L * M := by
        have h1 : 2 * L * M * C_rem / (Real.pi * N₀) + 2 * L * M / Real.pi ≤ s := le_max_right _ _
        have h2 : Real.pi * (2 * L * M * C_rem / (Real.pi * N₀) + 2 * L * M / Real.pi) ≤
            Real.pi * s := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
        have h3 : Real.pi * (2 * L * M * C_rem / (Real.pi * N₀) + 2 * L * M / Real.pi) =
            2 * L * M * C_rem / N₀ + 2 * L * M := by
          field_simp [Real.pi_pos.ne', hN₀.ne']
        linarith [mul_pos hL hM_pos]
      have hρ_bd : ρ < N₀ / (2 * C_rem) := by
        dsimp only [ρ]
        rw [div_lt_div_iff₀ hden_pos (by positivity)]
        have hmul := (div_lt_iff₀ hN₀).mp hden_gt
        nlinarith
      have := mul_lt_mul_of_pos_right hρ_bd hCrem_pos
      have hrhs : N₀ / (2 * C_rem) * C_rem = N₀ / 2 := by field_simp [hCrem_pos.ne']
      linarith
    have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith
    have hlin : 2 * M * (2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) * ρ + (2 * L) ^ 3 * ρ ^ 2) ≤
        ρ * C_rem := by
      dsimp only [C_rem]
      have : (2 * L) ^ 3 * ρ ^ 2 ≤ (2 * L) ^ 3 * ρ := mul_le_mul_of_nonneg_left hρ2 (by positivity)
      nlinarith
    linarith
  -- Step 2: Fourier injectivity implies q₁ = q₂ everywhere on ℝ³
  let qdiff : R3 → ℂ := fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x
  have hqdiff_cont : Continuous qdiff := (hcont_q hγ₁ hγ₁pos).sub (hcont_q hγ₂ hγ₂pos)
  have hqdiff_supp : ∀ x, x ∉ boxSetND b3 L → qdiff x = 0 := fun x hx => by
    dsimp only [qdiff]; rw [hq_supp hsupp₁ x hx, hq_supp hsupp₂ x hx, sub_self]
  have hqdiff_ind : qdiff = (boxSetND b3 L).indicator qdiff := funext fun x => by
    by_cases hx : x ∈ boxSetND b3 L
    · simp [hx]
    · simp [hx, hqdiff_supp x hx]
  have hqdiff_int : Integrable qdiff volume := by
    rw [hqdiff_ind]
    exact (integrableOn_boxSetND_of_continuous b3 L hqdiff_cont).integrable_indicator
      (measurableSet_boxSetND b3 L)
  have hqdiff_memLp : MemLp qdiff 2 volume := by
    rw [hqdiff_ind]
    exact (memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet).mpr
      (memLp_two_μBox3_of_continuous L hqdiff_cont)
  have hfour_all : ∀ ζ : R3, 𝓕 qdiff ζ = 0 := fun ζ => by
    rw [Real.fourier_eq']
    have hsub_eq : ∫ x : R3, Complex.exp (((-2 * Real.pi * ⟪x, ζ⟫ : ℝ) : ℂ) * Complex.I) • qdiff x =
        ∫ x in boxSetND b3 L, qdiff x * Complex.exp (-Complex.I * (⟪(2 * Real.pi) • ζ, x⟫ : ℂ)) :=
          by
      rw [← integral_indicator (measurableSet_boxSetND b3 L)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ boxSetND b3 L
      · simp only [Set.indicator_of_mem hx, smul_eq_mul, real_inner_smul_left, real_inner_comm ζ x]
        rw [mul_comm]; congr 2; push_cast; ring
      · simp [hx, hqdiff_supp x hx]
    rw [hsub_eq]
    exact hfour_zero ((2 * Real.pi) • ζ)
  have hLp_fourier_eq : (𝓕 (hqdiff_memLp.toLp qdiff) : L2R 3) = 0 := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd hqdiff_int hqdiff_memLp, Lp.coeFn_zero ℂ 2 volume]
      with ζ h1 h0
    rw [← h1, hfour_all ζ, h0]; rfl
  have hLp_eq : hqdiff_memLp.toLp qdiff = 0 := by
    apply (Lp.fourierTransformₗᵢ R3 ℂ).injective
    rw [map_zero]
    exact hLp_fourier_eq
  have hq_ae : qdiff =ᵐ[volume] 0 := by
    filter_upwards [hqdiff_memLp.coeFn_toLp, Lp.ext_iff.mp hLp_eq, Lp.coeFn_zero ℂ 2 volume]
      with x hx1 hx2 hx0
    rw [← hx1, hx2, hx0]
  have hq_pt : ∀ x, liouvillePotentialReal γ₁ x = liouvillePotentialReal γ₂ x := fun x => by
    have h0 : qdiff = 0 := (hqdiff_cont.ae_eq_iff_eq volume continuous_const).mp hq_ae
    exact sub_eq_zero.mp (congrFun h0 x)
  -- Step 3: Liouville potential-to-conductivity uniqueness closes γ₁ = γ₂!
  have hbox_eq : ∀ x ∈ boxSetND b3 L, γ₁ x = γ₂ x :=
    liouville_potential_to_cond_uniqueness_ND b3 hL hc_min hc_le hγ₁ hγ₂ hγ₁pos hγ₂pos
      (fun x _ => ⟨(hbnd₁ x).1, (hbnd₁ x).2, (hbnd₂ x).1, (hbnd₂ x).2⟩)
      (fun j y _ => by
        have hnot : ∀ t : ℝ, |t| = L / 2 → boxPoint b3 j t y ∉ X := fun t ht hxX => by
          have hb := hXsub hxX
          rw [Metric.mem_closedBall, dist_zero_right] at hb
          have hcs : |⟪b3 j, boxPoint b3 j t y⟫| ≤ R := by
            calc |⟪b3 j, boxPoint b3 j t y⟫| ≤ ‖b3 j‖ * ‖boxPoint b3 j t y‖ :=
                  abs_real_inner_le_norm _ _
              _ = ‖boxPoint b3 j t y‖ := by rw [b3.orthonormal.1 j, one_mul]
              _ ≤ R := hb
          rw [boxPoint_inner_same, ht] at hcs; linarith
        have heq : ∀ t : ℝ, |t| = L / 2 → γ₁ (boxPoint b3 j t y) = γ₂ (boxPoint b3 j t y) :=
          fun t ht => by
            have e1 : γ₁ (boxPoint b3 j t y) - 1 = 0 :=
              image_eq_zero_of_notMem_tsupport (f := fun z => γ₁ z - 1)
                fun h => hnot t ht (hsupp₁ h)
            have e2 : γ₂ (boxPoint b3 j t y) - 1 = 0 :=
              image_eq_zero_of_notMem_tsupport (f := fun z => γ₂ z - 1)
                fun h => hnot t ht (hsupp₂ h)
            linarith
        exact ⟨heq (L / 2) (abs_of_pos (by linarith)),
          heq (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩)
      (fun x _ => hq_pt x)
  funext x
  by_cases hx : x ∈ boxSetND b3 L
  · exact hbox_eq x hx
  · have hxX : x ∉ X := fun h => hx (closedBall_subset_boxSetND hRL b3 (hXsub h))
    have e1 : γ₁ x - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z => γ₁ z - 1) fun h => hxX (hsupp₁ h)
    have e2 : γ₂ x - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z => γ₂ z - 1) fun h => hxX (hsupp₂ h)
    linarith

/-- Explicit closed-form constant for end-to-end 3D weak `H¹(Q_L)` DtN Alessandrini log-stability.
-/
noncomputable def endToEndCalderonLogConst3D (L c_min C_max M₁ M S_H : ℝ) : ℝ :=
  let C_rem := 2 * M * (2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) + (2 * L) ^ 3)
  let C_h1 := (c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (4 * (2 * L) ^ 3) +
    (2 / c_min) * (2 * (2 * L) ^ 3 * (32 + (max (3 * L / Real.pi) 1) ^ 2 * (2 * M) ^ 2))
  let A_f := (3 / (4 * L ^ 2)) * C_h1 + (16 * L ^ 2 * M / Real.pi) * C_rem
  (L ^ 2 * C_max ^ 2 / (6 * c_min)) * (Real.sqrt (unitBallVol 3) * A_f + 2 * S_H)

private lemma cgoTraceH1Factor3D_le_C_h1 {L c_min M₁ M s β : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hM : 0 ≤ M) (hs_ge1 : 1 ≤ s) (hβ_ge1 : 1 ≤ β) (hβ_le : β ≤ 2 * s)
    (hρ_nn : 0 ≤ L * M / (Real.pi * s - L * M)) (hρ_le1 : L * M / (Real.pi * s - L * M) ≤ 1) :
    cgoTraceH1Factor3D L c_min M₁ M s β ≤
      ((c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (4 * (2 * L) ^ 3) +
        (2 / c_min) * (2 * (2 * L) ^ 3 * (32 + (max (3 * L / Real.pi) 1) ^ 2 * (2 * M) ^ 2))) *
        s ^ 2 := by
  unfold cgoTraceH1Factor3D
  set ρ_rem := L * M / (Real.pi * s - L * M)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ_ge1
  have h1ρ : 1 + ρ_rem ^ 2 ≤ 2 := by nlinarith
  have h1ρ' : 1 + ρ_rem ≤ 2 := by linarith
  have hβ2 : 4 * β ^ 2 * (1 + ρ_rem ^ 2) ≤ 32 * s ^ 2 := by
    have h := pow_le_pow_left₀ hβ_pos.le hβ_le 2
    nlinarith [sq_nonneg s, sq_nonneg β]
  have hGm : max (3 * L / Real.pi) (1 / β) ≤ max (3 * L / Real.pi) 1 :=
    max_le (le_max_left _ _) (((div_le_one hβ_pos).mpr hβ_ge1).trans (le_max_right _ _))
  have hGm_nn : 0 ≤ max (3 * L / Real.pi) (1 / β) := le_trans (by positivity) (le_max_right _ _)
  have hGm2 := pow_le_pow_left₀ hGm_nn hGm 2
  have hM_nn : 0 ≤ M * (1 + ρ_rem) := mul_nonneg hM (by linarith)
  have hM2 : (M * (1 + ρ_rem)) ^ 2 ≤ (2 * M) ^ 2 :=
    pow_le_pow_left₀ hM_nn (by nlinarith) 2
  have h1s2 : (1 : ℝ) ≤ s ^ 2 := by nlinarith
  have hV : 2 * (2 * L) ^ 3 * (1 + ρ_rem ^ 2) ≤ 4 * (2 * L) ^ 3 * s ^ 2 := by
    nlinarith [pow_pos (by positivity : 0 < 2 * L) 3]
  have hDV : 2 * (2 * L) ^ 3 * (4 * β ^ 2 * (1 + ρ_rem ^ 2) +
        (max (3 * L / Real.pi) (1 / β)) ^ 2 * (M * (1 + ρ_rem)) ^ 2) ≤
      2 * (2 * L) ^ 3 * (32 + (max (3 * L / Real.pi) 1) ^ 2 * (2 * M) ^ 2) * s ^ 2 := by
    have hprod : (max (3 * L / Real.pi) (1 / β)) ^ 2 * (M * (1 + ρ_rem)) ^ 2 ≤
        (max (3 * L / Real.pi) 1) ^ 2 * (2 * M) ^ 2 :=
      mul_le_mul hGm2 hM2 (sq_nonneg _) (sq_nonneg _)
    have hterm2 : (max (3 * L / Real.pi) (1 / β)) ^ 2 * (M * (1 + ρ_rem)) ^ 2 ≤
        (max (3 * L / Real.pi) 1) ^ 2 * (2 * M) ^ 2 * s ^ 2 :=
      hprod.trans (le_mul_of_one_le_right (by positivity) h1s2)
    have hsum : 4 * β ^ 2 * (1 + ρ_rem ^ 2) +
        (max (3 * L / Real.pi) (1 / β)) ^ 2 * (M * (1 + ρ_rem)) ^ 2 ≤
        (32 + (max (3 * L / Real.pi) 1) ^ 2 * (2 * M) ^ 2) * s ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have ha :=
    mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3))
  have hb := mul_le_mul_of_nonneg_left hDV (by positivity : 0 ≤ 2 / c_min)
  dsimp only
  linarith

private lemma exp_decay_s2_le_inv_W {L δ W β : ℝ} (hL : 0 < L) (hδ0 : 0 < δ)
    (hW_eq : W = Real.log (1 / δ)) (hW_pos : 0 < W) (hβ_nn : 0 ≤ β)
    (hβ_le : β ≤ 2 * (W / (8 * L))) :
    δ * (W / (8 * L)) ^ 2 * Real.exp (Real.sqrt 3 * L * β) ≤ (3 / (4 * L ^ 2)) * W⁻¹ := by
  have h1δ_pos : 0 < 1 / δ := div_pos zero_lt_one hδ0
  have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have harg : Real.sqrt 3 * L * β ≤ W / 2 := by
    have h1 : Real.sqrt 3 * L * β ≤ 2 * L * (2 * (W / (8 * L))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hsq3 hL.le) hβ_le hβ_nn (by positivity)
    have h2 : 2 * L * (2 * (W / (8 * L))) = W / 2 := by field_simp [hL.ne']; ring
    linarith
  have hδ_exp : δ = Real.exp (-W) := by
    rw [hW_eq, Real.exp_neg, Real.exp_log h1δ_pos]; field_simp [hδ0.ne']
  have hexp_prod : δ * Real.exp (Real.sqrt 3 * L * β) ≤ Real.exp (-(W / 2)) := by
    rw [hδ_exp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have htaylor : (W / 2) ^ 3 / 6 ≤ Real.exp (W / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ W / 2 by positivity) 4
    have hterm : (W / 2) ^ 3 / (Nat.factorial 3 : ℝ) ≤
        ∑ i ∈ Finset.range 4, (W / 2) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => (W / 2) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (by simp : 3 ∈ Finset.range 4)
    have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac] at hterm
    exact hterm.trans hsum
  have hexp_inv : Real.exp (-(W / 2)) ≤ 48 / W ^ 3 := by
    rw [Real.exp_neg]
    have hpos : 0 < (W / 2) ^ 3 / 6 := by positivity
    calc (Real.exp (W / 2))⁻¹ ≤ ((W / 2) ^ 3 / 6)⁻¹ := inv_anti₀ hpos htaylor
      _ = 48 / W ^ 3 := by field_simp [hW_pos.ne']; ring
  calc δ * (W / (8 * L)) ^ 2 * Real.exp (Real.sqrt 3 * L * β)
      = (W / (8 * L)) ^ 2 * (δ * Real.exp (Real.sqrt 3 * L * β)) := by ring
    _ ≤ (W / (8 * L)) ^ 2 * (48 / W ^ 3) :=
        mul_le_mul_of_nonneg_left (hexp_prod.trans hexp_inv) (sq_nonneg _)
    _ = (3 / (4 * L ^ 2)) * W⁻¹ := by
        field_simp [hL.ne', hW_pos.ne']; ring

/-- **End-to-End 3D Explicit Alessandrini Logarithmic Stability Directly from Weak `H¹(Q_L)`
DtN Operator Norm `‖Λ_{γ₁} - Λ_{γ₂}‖_{H¹ → (H¹)^*} ≤ δ` (ZERO `hnoise` CGO Assumption):**
For positive `C²` conductivities `γ₁, γ₂` with `γ_j = 1` outside `X ⊆ closedBall 0 R` (`2 R < L`),
bounded in `[c_min, C_max]`, `‖∇γ_j‖_∞ ≤ M₁`, `‖q_j‖_∞ ≤ M`, and `H^α` potential energy `≤ S_H²`,
if the weak `H¹(Q_L)` conormal DtN operator norm satisfies `‖Λ_{γ₁} - Λ_{γ₂}‖_{H¹ → (H¹)^*} ≤ δ`
for sufficiently small `δ > 0`, then:
`‖γ₁ - γ₂‖_{L²(Q_L)} ≤ endToEndCalderonLogConst3D L c_min C_max M₁ M S_H *
  (log(1 / δ))^{-(2 α / (2 α + 3))}`! -/
theorem calderon_end_to_end_log_stability_3D_H1 {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H δ : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hδ0 : 0 < δ)
    (hδ_small : max (Real.exp (8 * L))
      (max (Real.exp (16 * L ^ 2 * M / Real.pi))
        (Real.exp ((32 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1))))) ≤ 1 / δ)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hgrad₁ : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₁ x (b3 j)| ≤ M₁)
    (hgrad₂ : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₂ x (b3 j)| ≤ M₁)
    (hq₁_le : ∀ x, ‖liouvillePotentialReal γ₁ x‖ ≤ M)
    (hq₂_le : ∀ x, ‖liouvillePotentialReal γ₂ x‖ ≤ M)
    (hsob₁_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2)
      volume)
    (hsob₁_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hsob₂_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2)
      volume)
    (hsob₂_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hdtn_δ : ∀ {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂),
      ‖weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₁.continuous hbnd₁
          (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
          (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num))) -
        weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₂.continuous hbnd₂
          (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
          (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num)))‖ ≤
        δ * Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))) *
            Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num))))) :
    Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
      endToEndCalderonLogConst3D L c_min C_max M₁ M S_H *
        (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by
  have hL : 0 < L := by linarith
  have h1δ_pos : 0 < 1 / δ := div_pos zero_lt_one hδ0
  have hlog_ge1 : 8 * L ≤ Real.log (1 / δ) := by
    have h := (le_max_left _ _).trans hδ_small
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h
  have hlog_ge2 : 16 * L ^ 2 * M / Real.pi ≤ Real.log (1 / δ) := by
    have h := ((le_max_left _ _).trans (le_max_right _ _)).trans hδ_small
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h
  have hlog_ge3 : (32 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)) ≤ Real.log (1 / δ) := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hδ_small
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h
  set W : ℝ := Real.log (1 / δ)
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hlog_ge1
  set s : ℝ := W / (8 * L)
  have hs_ge1 : 1 ≤ s := by dsimp only [s]; rw [one_le_div (by positivity)]; exact hlog_ge1
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hs_big : 2 * L * M / Real.pi ≤ s := by
    dsimp only [s]; rw [le_div_iff₀ (by positivity)]
    have h : 2 * L * M / Real.pi * (8 * L) = 16 * L ^ 2 * M / Real.pi := by ring
    linarith
  have hs_strict : L * M / Real.pi < s := by
    by_cases hM0 : M = 0
    · rw [hM0, mul_zero, zero_div]; exact hs_pos
    · have hMp : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      have hpos : 0 < L * M / Real.pi := by positivity
      have h2eq : 2 * L * M / Real.pi = 2 * (L * M / Real.pi) := by ring
      linarith
  set ρ : ℝ := W ^ (2 / (2 * α + 3))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hW_pos _
  have hπρ_le_s : Real.pi * ρ ≤ s := by
    have hexp_pos : 0 < (2 * α + 1) / (2 * α + 3) := by positivity
    have hW_pow : 32 * Real.pi * L ≤ W ^ ((2 * α + 1) / (2 * α + 3)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hlog_ge3 hexp_pos.le
      rw [← Real.rpow_mul (by positivity),
        show ((2 * α + 3) / (2 * α + 1)) * ((2 * α + 1) / (2 * α + 3)) = 1 by
          field_simp [show 2 * α + 1 ≠ 0 by linarith, show 2 * α + 3 ≠ 0 by linarith],
        Real.rpow_one] at h1
      exact h1
    have hprod : ρ * W ^ ((2 * α + 1) / (2 * α + 3)) = W := by
      dsimp only [ρ]
      rw [← Real.rpow_add hW_pos,
        show 2 / (2 * α + 3) + (2 * α + 1) / (2 * α + 3) = 1 by
          field_simp [show 2 * α + 3 ≠ 0 by linarith]; ring,
        Real.rpow_one]
    have h1 : 32 * Real.pi * L * ρ ≤ W := by
      calc 32 * Real.pi * L * ρ ≤ W ^ ((2 * α + 1) / (2 * α + 3)) * ρ :=
            mul_le_mul_of_nonneg_right hW_pow hρ_pos.le
        _ = W := by rw [mul_comm, hprod]
    dsimp only [s]
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_pos Real.pi_pos (mul_pos hL hρ_pos)]
  set C_rem : ℝ := 2 * M * (2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) + (2 * L) ^ 3)
  set C_h1 : ℝ := (c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (4 * (2 * L) ^ 3) +
    (2 / c_min) * (2 * (2 * L) ^ 3 * (32 + (max (3 * L / Real.pi) 1) ^ 2 * (2 * M) ^ 2))
  set A_f : ℝ := (3 / (4 * L ^ 2)) * C_h1 + (16 * L ^ 2 * M / Real.pi) * C_rem
  have hC_rem_nn : 0 ≤ C_rem := by positivity
  have hC_h1_nn : 0 ≤ C_h1 := by positivity
  have hAf_nn : 0 ≤ A_f := by positivity
  have hq_supp : ∀ {γ : R3 → ℝ}, tsupport (fun z => γ z - 1) ⊆ X →
      ∀ x, x ∉ boxSetND b3 L → liouvillePotentialReal γ x = 0 := fun hsp x hnx =>
    liouvillePotentialReal_eq_zero_of_notMem_tsupport fun h =>
      hnx (closedBall_subset_boxSetND hRL b3 (hXsub (hsp h)))
  have hcont_q : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialReal γ) := fun {γ} hγ hp => by
    have hs := contDiff_realCondSqrt hγ hp
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt γ))]
      exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hs
    exact hl.div hs.continuous (realCondSqrt_ne_zero hp)
  let qdiff : R3 → ℂ := fun x => liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x
  have hfour_ball : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ, ‖𝓕 qdiff ζ‖ ≤ A_f * W⁻¹ := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    set ξ : R3 := (2 * Real.pi) • ζ
    have hF_eq : 𝓕 qdiff ζ =
        ∫ x in boxSetND b3 L, qdiff x * Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) := by
      rw [Real.fourier_eq', ← integral_indicator (measurableSet_boxSetND b3 L)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ boxSetND b3 L
      · simp only [Set.indicator_of_mem hx, smul_eq_mul, ξ, real_inner_smul_left,
          real_inner_comm ζ x]
        rw [mul_comm]; congr 2; push_cast; ring
      · simp [hx, qdiff, hq_supp hsupp₁ x hx, hq_supp hsupp₂ x hx]
    rw [hF_eq]
    have hbd := weak_dtn_to_fourier_3D_H1 hX hR hXsub hRL hc_min hM₁ hM hδ0.le
      hγ₁ hγ₂ hγ₁pos hγ₂pos hsupp₁ hsupp₂ hbnd₁ hbnd₂ hgrad₁ hgrad₂ hq₁_le hq₂_le
      hdtn_δ ξ hs_pos hs_strict
    set β := cgoBetaND ξ s
    have hβ_ge1 : 1 ≤ β := hs_ge1.trans (cgoBetaND_ge_self ξ hs_pos.le)
    have hξ_le : ‖ξ‖ ≤ 2 * s := by
      dsimp only [ξ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 : Real.pi * ‖ζ‖ ≤ Real.pi * ρ := mul_le_mul_of_nonneg_left hζ Real.pi_pos.le
      linarith
    have hβ_le : β ≤ 2 * s := by
      dsimp only [β]; unfold cgoBetaND
      rw [Real.sqrt_le_left (by positivity)]
      have hξ2 : ‖ξ‖ ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ_le 2
      nlinarith
    set ρ_rem := L * M / (Real.pi * s - L * M)
    have hden_ge : Real.pi * s / 2 ≤ Real.pi * s - L * M := by
      have h := (div_le_iff₀ Real.pi_pos).mp hs_big; linarith
    have hden_pos : 0 < Real.pi * s - L * M := by linarith [mul_pos Real.pi_pos hs_pos]
    have hρ_nn : 0 ≤ ρ_rem := div_nonneg (by positivity) hden_pos.le
    have hρ_le1 : ρ_rem ≤ 1 := by
      dsimp only [ρ_rem]
      rw [div_le_one hden_pos]
      have h := (div_le_iff₀ Real.pi_pos).mp hs_big; linarith
    have hρ_le_W : ρ_rem ≤ (16 * L ^ 2 * M / Real.pi) * W⁻¹ := by
      dsimp only [ρ_rem]
      calc L * M / (Real.pi * s - L * M)
          ≤ L * M / (Real.pi * s / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = (16 * L ^ 2 * M / Real.pi) * W⁻¹ := by
            dsimp only [s]; field_simp [Real.pi_pos.ne', hW_pos.ne', hL.ne']; ring
    have hH1_le : cgoTraceH1Factor3D L c_min M₁ M s β ≤ C_h1 * s ^ 2 :=
      cgoTraceH1Factor3D_le_C_h1 hL hc_min hM hs_ge1 hβ_ge1 hβ_le hρ_nn hρ_le1
    have hexp_bd : δ * s ^ 2 * Real.exp (Real.sqrt 3 * L * β) ≤ (3 / (4 * L ^ 2)) * W⁻¹ :=
      exp_decay_s2_le_inv_W hL hδ0 rfl hW_pos (by linarith) hβ_le
    have ht1 : δ * cgoTraceH1Factor3D L c_min M₁ M s β * Real.exp (Real.sqrt 3 * L * β) ≤
        (3 / (4 * L ^ 2)) * C_h1 * W⁻¹ := by
      calc δ * cgoTraceH1Factor3D L c_min M₁ M s β * Real.exp (Real.sqrt 3 * L * β)
          ≤ δ * (C_h1 * s ^ 2) * Real.exp (Real.sqrt 3 * L * β) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH1_le hδ0.le)
              (Real.exp_nonneg (Real.sqrt 3 * L * β))
        _ = C_h1 * (δ * s ^ 2 * Real.exp (Real.sqrt 3 * L * β)) := by ring
        _ ≤ C_h1 * ((3 / (4 * L ^ 2)) * W⁻¹) := mul_le_mul_of_nonneg_left hexp_bd hC_h1_nn
        _ = (3 / (4 * L ^ 2)) * C_h1 * W⁻¹ := by ring
    have ht2 : 2 * M * (2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) * ρ_rem +
          (2 * L) ^ 3 * ρ_rem ^ 2) ≤ (16 * L ^ 2 * M / Real.pi) * C_rem * W⁻¹ := by
      have hρ2 : ρ_rem ^ 2 ≤ ρ_rem := by
        simpa [sq] using mul_le_mul_of_nonneg_left hρ_le1 hρ_nn
      have hsum : 2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) * ρ_rem + (2 * L) ^ 3 * ρ_rem ^ 2 ≤
          (2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) + (2 * L) ^ 3) * ρ_rem := by
        have h1 : (2 * L) ^ 3 * ρ_rem ^ 2 ≤ (2 * L) ^ 3 * ρ_rem :=
          mul_le_mul_of_nonneg_left hρ2 (by positivity)
        have h2 := add_le_add (le_refl (2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) * ρ_rem)) h1
        exact h2.trans_eq (by ring)
      have hlin : 2 * M * (2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) * ρ_rem +
            (2 * L) ^ 3 * ρ_rem ^ 2) ≤ ρ_rem * C_rem := by
        dsimp only [C_rem]
        exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
      exact hlin.trans ((mul_le_mul_of_nonneg_right hρ_le_W hC_rem_nn).trans_eq (by ring))
    calc ‖∫ x in boxSetND b3 L, qdiff x * Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖
        ≤ δ * cgoTraceH1Factor3D L c_min M₁ M s β * Real.exp (Real.sqrt 3 * L * β) +
            2 * M * (2 * L ^ (3 / 2 : ℝ) * (2 * L) ^ (3 / 2 : ℝ) * ρ_rem +
              (2 * L) ^ 3 * ρ_rem ^ 2) := hbd
      _ ≤ (3 / (4 * L ^ 2)) * C_h1 * W⁻¹ + (16 * L ^ 2 * M / Real.pi) * C_rem * W⁻¹ :=
          add_le_add ht1 ht2
      _ = A_f * W⁻¹ := by dsimp only [A_f]; ring
  -- Split Plancherel L² norm of q₁ - q₂ into low-frequency ball B_ρ and Sobolev tail B_ρᶜ!
  have hqdiff_cont : Continuous qdiff := (hcont_q hγ₁ hγ₁pos).sub (hcont_q hγ₂ hγ₂pos)
  have hq_int : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      tsupport (fun z => γ z - 1) ⊆ X → Integrable (liouvillePotentialReal γ) volume := by
    intro γ hγ hp hsp
    have heq : liouvillePotentialReal γ = (boxSetND b3 L).indicator (liouvillePotentialReal γ) :=
      funext fun x => by
        by_cases hx : x ∈ boxSetND b3 L
        · simp [hx]
        · simp [hx, hq_supp hsp x hx]
    rw [heq]
    exact (integrableOn_boxSetND_of_continuous b3 L (hcont_q hγ hp)).integrable_indicator
      (measurableSet_boxSetND b3 L)
  have hq_memLp : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      tsupport (fun z => γ z - 1) ⊆ X → MemLp (liouvillePotentialReal γ) 2 volume := by
    intro γ hγ hp hsp
    have heq : liouvillePotentialReal γ = (boxSetND b3 L).indicator (liouvillePotentialReal γ) :=
      funext fun x => by
        by_cases hx : x ∈ boxSetND b3 L
        · simp [hx]
        · simp [hx, hq_supp hsp x hx]
    rw [heq]
    exact (memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet).mpr
      (memLp_two_μBox3_of_continuous L (hcont_q hγ hp))
  have hq1_int := hq_int hγ₁ hγ₁pos hsupp₁
  have hq2_int := hq_int hγ₂ hγ₂pos hsupp₂
  have hqdiff_int : Integrable qdiff volume := hq1_int.sub hq2_int
  have hqdiff_memLp : MemLp qdiff 2 volume :=
    (hq_memLp hγ₁ hγ₁pos hsupp₁).sub (hq_memLp hγ₂ hγ₂pos hsupp₂)
  let qL2 : L2R 3 := hqdiff_memLp.toLp qdiff
  have hF_qdiff_eq : ∀ ζ : R3, 𝓕 qdiff ζ = 𝓕 (liouvillePotentialReal γ₁) ζ -
      𝓕 (liouvillePotentialReal γ₂) ζ := fun ζ => by
    change 𝓕 (liouvillePotentialReal γ₁ - liouvillePotentialReal γ₂) ζ = _
    rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
    have hi1 : Integrable (fun x : R3 =>
        Complex.exp (((-2 * Real.pi * ⟪x, ζ⟫ : ℝ) : ℂ) * Complex.I) • liouvillePotentialReal γ₁ x)
        volume := by
      refine hq1_int.norm.mono' ?_ (Eventually.of_forall fun x => by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul
        continuous_const)).aestronglyMeasurable.smul hq1_int.aestronglyMeasurable
    have hi2 : Integrable (fun x : R3 =>
        Complex.exp (((-2 * Real.pi * ⟪x, ζ⟫ : ℝ) : ℂ) * Complex.I) • liouvillePotentialReal γ₂ x)
        volume := by
      refine hq2_int.norm.mono' ?_ (Eventually.of_forall fun x => by
        rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul
        continuous_const)).aestronglyMeasurable.smul hq2_int.aestronglyMeasurable
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, smul_eq_mul, mul_sub])
  have hbox_L2_eq : ∫ x in boxSetND b3 L, ‖qdiff x‖ ^ 2 = ‖qL2‖ ^ 2 := by
    rw [norm_sq_eq_integral_norm_sq_L2Rd qL2]
    rw [← integral_indicator (measurableSet_boxSetND b3 L)]
    refine integral_congr_ae ?_
    filter_upwards [hqdiff_memLp.coeFn_toLp] with x hx
    rw [hx]
    by_cases hxm : x ∈ boxSetND b3 L
    · simp [hxm]
    · simp [hxm, qdiff, hq_supp hsupp₁ x hxm, hq_supp hsupp₂ x hxm]
  let B := Metric.closedBall (0 : R3) ρ
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hplanch : ‖qL2‖ ^ 2 = ∫ ζ : R3, ‖((𝓕 qL2 : L2R 3) : R3 → ℂ) ζ‖ ^ 2 := by
    rw [← ((Lp.fourierTransformₗᵢ R3 ℂ).norm_map qL2), norm_sq_eq_integral_norm_sq_L2Rd]; rfl
  have hFq_int : Integrable (fun ζ : R3 => ‖((𝓕 qL2 : L2R 3) : R3 → ℂ) ζ‖ ^ 2) volume :=
    (Lp.memLp (𝓕 qL2 : L2R 3)).norm.integrable_sq
  have hsplit_B : ∫ ζ : R3, ‖((𝓕 qL2 : L2R 3) : R3 → ℂ) ζ‖ ^ 2 =
      (∫ ζ in B, ‖((𝓕 qL2 : L2R 3) : R3 → ℂ) ζ‖ ^ 2) +
        ∫ ζ in Bᶜ, ‖((𝓕 qL2 : L2R 3) : R3 → ℂ) ζ‖ ^ 2 :=
    (integral_add_compl hB_meas hFq_int).symm
  have hlow : ∫ ζ in B, ‖((𝓕 qL2 : L2R 3) : R3 → ℂ) ζ‖ ^ 2 ≤
      unitBallVol 3 * ρ ^ 3 * (A_f * W⁻¹) ^ 2 := by
    have hae := ae_restrict_of_ae (s := B) (fourier_ae_eq_L2_Rd hqdiff_int hqdiff_memLp)
    have hmono : ∫ ζ in B, ‖((𝓕 qL2 : L2R 3) : R3 → ℂ) ζ‖ ^ 2 ≤
        ∫ _ζ in B, (A_f * W⁻¹) ^ 2 := by
      refine integral_mono_ae hFq_int.integrableOn
        (integrableOn_const (by rw [volume_closedBall_Rd 3 0 hρ_pos.le]; exact
          ENNReal.ofReal_ne_top))
        ?_
      filter_upwards [hae, ae_restrict_mem hB_meas] with ζ hζF hζB
      rw [← hζF]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfour_ball ζ hζB) 2
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, volume_closedBall_Rd 3 0 hρ_pos.le,
      ENNReal.toReal_ofReal (mul_nonneg (unitBallVol_pos 3).le (pow_nonneg hρ_pos.le 3))]
  have hhigh : ∫ ζ in Bᶜ, ‖((𝓕 qL2 : L2R 3) : R3 → ℂ) ζ‖ ^ 2 ≤ 4 * S_H ^ 2 * ρ ^ (-(2 * α)) := by
    have hae := ae_restrict_of_ae (s := Bᶜ) (fourier_ae_eq_L2_Rd hqdiff_int hqdiff_memLp)
    have hpt : ∀ᵐ ζ ∂(volume.restrict Bᶜ),
        ‖((𝓕 qL2 : L2R 3) : R3 → ℂ) ζ‖ ^ 2 ≤
          2 * ρ ^ (-(2 * α)) *
            (‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2 +
              ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2) := by
      filter_upwards [hae, ae_restrict_mem hB_meas.compl] with ζ hζF hζBc
      rw [← hζF, hF_qdiff_eq ζ]
      have hgt : ρ < ‖ζ‖ := by
        have : ¬dist ζ (0 : R3) ≤ ρ := by simpa [B, Metric.mem_closedBall] using hζBc
        rw [dist_zero_right] at this; linarith
      have hpow_ge : ρ ^ (2 * α) ≤ ‖ζ‖ ^ (2 * α) :=
        Real.rpow_le_rpow hρ_pos.le hgt.le (by positivity)
      have hmul_one : ρ ^ (-(2 * α)) * ρ ^ (2 * α) = 1 := by
        rw [← Real.rpow_add hρ_pos, neg_add_cancel, Real.rpow_zero]
      have htri : ‖𝓕 (liouvillePotentialReal γ₁) ζ - 𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2 ≤
          2 * (‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2 + ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2) :=
        (pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le (𝓕 (liouvillePotentialReal γ₁) ζ) (𝓕 (liouvillePotentialReal γ₂) ζ))
          2).trans sq_add_le_two_mul_sq
      calc ‖𝓕 (liouvillePotentialReal γ₁) ζ - 𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2
          = (ρ ^ (-(2 * α)) * ρ ^ (2 * α)) *
              ‖𝓕 (liouvillePotentialReal γ₁) ζ - 𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2 := by
            rw [hmul_one, one_mul]
        _ ≤ (ρ ^ (-(2 * α)) * ‖ζ‖ ^ (2 * α)) *
              (2 * (‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2 +
                ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg hρ_pos.le _)) htri
              (sq_nonneg _) (by positivity)
        _ = 2 * ρ ^ (-(2 * α)) *
              (‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2 +
                ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2) := by ring
    have hint_rhs : Integrable (fun ζ : R3 => 2 * ρ ^ (-(2 * α)) *
        (‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2 +
          ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2)) volume :=
      (hsob₁_int.add hsob₂_int).const_mul _
    calc ∫ ζ in Bᶜ, ‖((𝓕 qL2 : L2R 3) : R3 → ℂ) ζ‖ ^ 2
        ≤ ∫ ζ in Bᶜ, 2 * ρ ^ (-(2 * α)) *
            (‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2 +
              ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2) :=
          integral_mono_ae hFq_int.integrableOn hint_rhs.integrableOn hpt
      _ = 2 * ρ ^ (-(2 * α)) * ∫ ζ in Bᶜ,
            (‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2 +
              ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2) := integral_const_mul _ _
      _ ≤ 2 * ρ ^ (-(2 * α)) * ∫ ζ : R3,
            (‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2 +
              ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral (hsob₁_int.add hsob₂_int)
            (Eventually.of_forall fun _ => by positivity)) (by positivity)
      _ = 2 * ρ ^ (-(2 * α)) *
            ((∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2) +
              ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2) := by
          rw [integral_add hsob₁_int hsob₂_int]
      _ ≤ 2 * ρ ^ (-(2 * α)) * (S_H ^ 2 + S_H ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hsob₁_le hsob₂_le) (by positivity)
      _ = 4 * S_H ^ 2 * ρ ^ (-(2 * α)) := by ring
  -- Combine low + high powers of W!
  have hpow1 : ρ ^ 3 * (W⁻¹) ^ 2 = (W ^ (-(2 * α / (2 * α + 3)))) ^ 2 := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast (W ^ (2 / (2 * α + 3))) 3, ← Real.rpow_mul hW_pos.le,
      inv_pow, ← Real.rpow_natCast W 2, ← Real.rpow_neg hW_pos.le,
      ← Real.rpow_add hW_pos, ← Real.rpow_natCast (W ^ (-(2 * α / (2 * α + 3)))) 2,
      ← Real.rpow_mul hW_pos.le]
    congr 1; push_cast; field_simp [show 2 * α + 3 ≠ 0 by linarith]; ring
  have hpow2 : ρ ^ (-(2 * α)) = (W ^ (-(2 * α / (2 * α + 3)))) ^ 2 := by
    dsimp only [ρ]
    rw [← Real.rpow_mul hW_pos.le, ← Real.rpow_natCast (W ^ (-(2 * α / (2 * α + 3)))) 2,
      ← Real.rpow_mul hW_pos.le]
    congr 1; push_cast; field_simp [show 2 * α + 3 ≠ 0 by linarith]
  have hqL2_bd : Real.sqrt (∫ x in boxSetND b3 L, ‖qdiff x‖ ^ 2) ≤
      (Real.sqrt (unitBallVol 3) * A_f + 2 * S_H) * W ^ (-(2 * α / (2 * α + 3))) := by
    have hsq : ∫ x in boxSetND b3 L, ‖qdiff x‖ ^ 2 ≤
        ((Real.sqrt (unitBallVol 3) * A_f + 2 * S_H) * W ^ (-(2 * α / (2 * α + 3)))) ^ 2 := by
      rw [hbox_L2_eq, hplanch, hsplit_B]
      have htot := add_le_add hlow hhigh
      have hrw1 : unitBallVol 3 * ρ ^ 3 * (A_f * W⁻¹) ^ 2 =
          unitBallVol 3 * A_f ^ 2 * (W ^ (-(2 * α / (2 * α + 3)))) ^ 2 := by
        rw [mul_pow, show unitBallVol 3 * ρ ^ 3 * (A_f ^ 2 * (W⁻¹) ^ 2) =
          unitBallVol 3 * A_f ^ 2 * (ρ ^ 3 * (W⁻¹) ^ 2) by ring, hpow1]
      rw [hrw1, hpow2] at htot
      refine htot.trans ?_
      rw [mul_pow, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hsq_u : (Real.sqrt (unitBallVol 3)) ^ 2 = unitBallVol 3 :=
        Real.sq_sqrt (unitBallVol_pos 3).le
      calc unitBallVol 3 * A_f ^ 2 + 4 * S_H ^ 2
          ≤ unitBallVol 3 * A_f ^ 2 + 4 * S_H ^ 2 +
              4 * Real.sqrt (unitBallVol 3) * A_f * S_H :=
            le_add_of_nonneg_right (by positivity)
        _ = (Real.sqrt (unitBallVol 3) * A_f + 2 * S_H) ^ 2 := by
            symm; rw [add_sq, mul_pow, hsq_u]; ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  -- Apply Liouville potential-to-conductivity L² stability!
  have hliouv := liouville_potential_to_cond_L2_stability_ND b3 hL hc_min hc_le hγ₁ hγ₂
    hγ₁pos hγ₂pos (fun x _ => ⟨(hbnd₁ x).1, (hbnd₁ x).2, (hbnd₂ x).1, (hbnd₂ x).2⟩)
    (fun j y _ => by
      have hnot : ∀ t : ℝ, |t| = L / 2 → boxPoint b3 j t y ∉ X := fun t ht hxX => by
        have hb := hXsub hxX
        rw [Metric.mem_closedBall, dist_zero_right] at hb
        have hcs : |⟪b3 j, boxPoint b3 j t y⟫| ≤ R := by
          calc |⟪b3 j, boxPoint b3 j t y⟫| ≤ ‖b3 j‖ * ‖boxPoint b3 j t y‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖boxPoint b3 j t y‖ := by rw [b3.orthonormal.1 j, one_mul]
            _ ≤ R := hb
        rw [boxPoint_inner_same, ht] at hcs; linarith
      have heq : ∀ t : ℝ, |t| = L / 2 → γ₁ (boxPoint b3 j t y) = γ₂ (boxPoint b3 j t y) :=
        fun t ht => by
          have e1 : γ₁ (boxPoint b3 j t y) - 1 = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun z => γ₁ z - 1) fun h => hnot t ht (hsupp₁ h)
          have e2 : γ₂ (boxPoint b3 j t y) - 1 = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun z => γ₂ z - 1) fun h => hnot t ht (hsupp₂ h)
          linarith
      exact ⟨heq (L / 2) (abs_of_pos (by linarith)),
        heq (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩)
  have hconst_eq : L ^ 2 * C_max ^ 2 / (2 * ((3 : ℕ) : ℝ) * c_min) =
      L ^ 2 * C_max ^ 2 / (6 * c_min) := by push_cast; ring
  rw [hconst_eq] at hliouv
  refine hliouv.trans ?_
  unfold endToEndCalderonLogConst3D
  dsimp only [C_rem, C_h1, A_f, W] at hqL2_bd ⊢
  calc (L ^ 2 * C_max ^ 2 / (6 * c_min)) * Real.sqrt (∫ x in boxSetND b3 L, ‖qdiff x‖ ^ 2)
      ≤ (L ^ 2 * C_max ^ 2 / (6 * c_min)) *
          ((Real.sqrt (unitBallVol 3) * A_f + 2 * S_H) * W ^ (-(2 * α / (2 * α + 3)))) :=
        mul_le_mul_of_nonneg_left hqL2_bd (by positivity)
    _ = _ := by ring

/-- **AH54 Capstone:** Bundles both end-to-end 3D Calderón recovery theorems directly from the
Hilbert-space weak `H¹(Q_L)` conormal DtN pairing (zero `hdata`, zero `hnoise`, zero `C²` solver
assumption):
1. `calderon_end_to_end_uniqueness_3D_H1` (global 3D Sylvester–Uhlmann uniqueness directly from
   `HasEqualWeakH1AnisoDtN`),
2. `calderon_end_to_end_log_stability_3D_H1` (explicit closed-form Alessandrini log-stability
   directly from `‖Λ_{γ₁} - Λ_{γ₂}‖_{H¹ → (H¹)^*} ≤ δ`). -/
theorem calderon_end_to_end_dtn_3D_capstone :
    (∀ {X : Set R3} (_hX : MeasurableSet X) {R L c_min C_max : ℝ}
      (_hR : 0 < R) (_hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
      (hc_min : 0 < c_min) (_hc_le : c_min ≤ C_max)
      {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂),
      (∀ x, 0 < γ₁ x) → (∀ x, 0 < γ₂ x) →
      tsupport (fun x => γ₁ x - 1) ⊆ X → tsupport (fun x => γ₂ x - 1) ⊆ X →
      ∀ (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max),
      HasEqualWeakH1AnisoDtN (by linarith : 0 < L) hc_min
        (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂) →
      γ₁ = γ₂) ∧
    (∀ {X : Set R3} (_hX : MeasurableSet X) {R L c_min C_max M₁ M α S_H δ : ℝ}
      (_hR : 0 < R) (_hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
      (hc_min : 0 < c_min) (_hc_le : c_min ≤ C_max)
      (_hM₁ : 0 ≤ M₁) (_hM : 0 ≤ M) (_hα : 0 < α) (_hSH : 0 ≤ S_H) (_hδ0 : 0 < δ),
      max (Real.exp (8 * L))
        (max (Real.exp (16 * L ^ 2 * M / Real.pi))
          (Real.exp ((32 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1))))) ≤ 1 / δ →
      ∀ {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂),
      (∀ x, 0 < γ₁ x) → (∀ x, 0 < γ₂ x) →
      tsupport (fun x => γ₁ x - 1) ⊆ X → tsupport (fun x => γ₂ x - 1) ⊆ X →
      ∀ (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max),
      (∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₁ x (b3 j)| ≤ M₁) →
      (∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₂ x (b3 j)| ≤ M₁) →
      (∀ x, ‖liouvillePotentialReal γ₁ x‖ ≤ M) →
      (∀ x, ‖liouvillePotentialReal γ₂ x‖ ≤ M) →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2) volume →
      (∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2 ≤ S_H ^ 2) →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2) volume →
      (∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2 ≤ S_H ^ 2) →
      (∀ {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂),
        ‖weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₁.continuous hbnd₁
            (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
            (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num))) -
          weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₂.continuous hbnd₂
            (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
            (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num)))‖ ≤
          δ * Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))) *
              Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num))))) →
      Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
        endToEndCalderonLogConst3D L c_min C_max M₁ M S_H *
          (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3)))) :=
  ⟨fun {_} hX {_ _ _ _} hR hXsub hRL hc_min hc_le {_ _} hγ₁ hγ₂ hp1 hp2 hs1 hs2 hb1 hb2 hdtn =>
    calderon_end_to_end_uniqueness_3D_H1 hX hR hXsub hRL hc_min hc_le hγ₁ hγ₂ hp1 hp2 hs1 hs2
      hb1 hb2 hdtn,
   fun {_} hX {_ _ _ _ _ _ _ _ _} hR hXsub hRL hc_min hc_le hM₁ hM hα hSH hδ0 hδs {_ _} hγ₁ hγ₂
     hp1 hp2 hs1 hs2 hb1 hb2 hg1 hg2 hq1 hq2 hsi1 hsl1 hsi2 hsl2 hdtn =>
    calderon_end_to_end_log_stability_3D_H1 hX hR hXsub hRL hc_min hc_le hM₁ hM hα hSH hδ0 hδs
      hγ₁ hγ₂ hp1 hp2 hs1 hs2 hb1 hb2 hg1 hg2 hq1 hq2 hsi1 hsl1 hsi2 hsl2 hdtn⟩

end EndToEndCalderon3D

end MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
