/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.NumberTheory.ZetaValues
public import MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D
public import MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D

/-!
# Linearized Calderón Problem in 3D: Sharp Stability Constants (AH20)

Addresses the 3D (`d ≥ 3`) gap left open by Hilbert–Schmidt analyses in 2D
(Garde–Hirvensalo 2025; Garde–Hyvönen 2026), using pure Cartesian polynomial and
CGO identities (no spherical-harmonic or Wigner-3j machinery).

## Main results
1. **`BallHarmonicDipoleSharpStability`:**
   * Homogeneous harmonic polynomials `harmMode d hd ℓ x = (x₀ + i x₁)^ℓ` in every
     dimension `d ≥ 2`, proved harmonic via Cartesian `dirDeriv`
     (`harmMode_laplacian_eq_zero`), with exact radial scaling (`harmMode_homog`),
     boundary DtN eigenvalue `ℓ` (`harmMode_radial_deriv`), and radial ball integral
     `1 / (2ℓ + d)` (`radial_ball_to_sphere_sq`).
   * Sharp 3D dipole-current `H^{1/2}` ratio `dipoleHhalfRatio ℓ = (2ℓ + 3) / (2ℓ + 1)`
     lying in `(1, 3]`, strictly decreasing, attaining `3` at `ℓ = 0`, converging to `1`.
   * Explicit `d ≥ 2` generalization and `L² → L²` failure witness
     (`ball_harmonic_L2_to_L2_failure`).
2. **`RadialHilbertSchmidtDivergenceAndWeightedSharp`:**
   * 3D radial Hilbert–Schmidt divergence `∑_{n=1}^N (2n + 1) / n² → ∞`
     (`radialHS3D_not_summable`, `tendsto_radialHS3D_atTop`), contrasted with the
     convergent 2D series `∑ 1 / n² = π² / 6` (`radialHS2D_hasSum_zeta_two`).
   * Verified `K = 0` weighted constant comparison `√(8 / π) < π² / 6`
     (`sqrt_eight_div_pi_lt_zeta_two`).
   * Sharp `K = 1` 3D radial `2 × 2` Gram matrix lower bound with exact determinant
     `1 / 240`, exact smallest eigenvalue `(32 - √964) / 120`, and rational bound `1 / 128`
     (`radial_K1_gram_matrix_lower_bound`).
3. **`Calderon3DBoxExplicitLogStability`:**
   * Exact harmonic linearized Calderón CGO pair `ζ₁, ζ₂ = (1/2) ξ ± i (‖ξ‖/2) e₂`
     with `ζ₁ · ζ₁ = ζ₂ · ζ₂ = 0`, `ζ₁ + ζ₂ = ξ`, `ζ₁ · ζ₂ = ‖ξ‖² / 2`.
   * Harmonicity under `divCondOpND b 1`, exact Fourier recovery identity connecting
     to `CalderonLiouvilleEIT.box_cond_alessandrini_identity_ND`, and explicit-constant
     operator-norm `H^α` log-stability achieving the optimal exponent `-α`
     (`linearized_calderon_3d_opt_log_stability`).
4. **Capstone:** `linearized_calderon_3d_sharp_stability_capstone`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability

open MeasureTheory FourierTransform Filter Topology Metric Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D
open MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D

/-! ### Section 1: Ball harmonic dipole sharp stability (Cartesian, `d ≥ 2` and 3D) -/

section BallHarmonicDipoleSharpStability

/-- Homogeneous harmonic Cartesian mode `(x₀ + i x₁)^ℓ` in dimension `d ≥ 2`. -/
def harmMode (d : ℕ) (hd : 2 ≤ d) (ℓ : ℕ) (x : Rd d) : ℂ :=
  ((x ⟨0, by omega⟩ : ℂ) + Complex.I * (x ⟨1, by omega⟩ : ℂ)) ^ ℓ

private theorem dirDeriv_eq_deriv_line {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    {f : Rd d → ℂ} {x : Rd d} (hf : DifferentiableAt ℝ f x) :
    dirDeriv b j f x = deriv (fun t : ℝ => f (x + t • b j)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • b j) (b j) 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (b j)).const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • b j) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  have hcomp := hfx.comp_hasDerivAt 0 hline
  change HasDerivAt (fun t : ℝ => f (x + t • b j)) ((fderiv ℝ f x) (b j)) 0 at hcomp
  simpa [dirDeriv, zero_smul, add_zero] using hcomp.deriv.symm

private theorem hasDerivAt_complex_pow {g : ℝ → ℂ} {g' : ℂ} {t₀ : ℝ}
    (hg : HasDerivAt g g' t₀) (ℓ : ℕ) :
    HasDerivAt (fun t : ℝ => g t ^ ℓ) ((ℓ : ℂ) * g t₀ ^ (ℓ - 1) * g') t₀ := by
  induction ℓ with
  | zero => simpa using hasDerivAt_const t₀ (1 : ℂ)
  | succ n ih =>
    have hmul := ih.mul hg
    have heq : (fun t : ℝ => g t ^ (n + 1)) = fun t => g t ^ n * g t := by ext t; ring
    rw [heq]
    refine hmul.congr_deriv ?_
    cases n with
    | zero => simp
    | succ m => push_cast; ring

/-- Smoothness of `harmMode`. -/
theorem contDiff_harmMode {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (harmMode d hd ℓ) := by
  have hc0 : ContDiff ℝ n (fun x : Rd d => (x ⟨0, by omega⟩ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by omega⟩ : Fin d)).contDiff
  have hc1 : ContDiff ℝ n (fun x : Rd d => (x ⟨1, by omega⟩ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (⟨1, by omega⟩ : Fin d)).contDiff
  exact (hc0.add (contDiff_const.mul hc1)).pow ℓ

/-- First directional derivative of `harmMode` along the standard basis `EuclideanSpace.basisFun`.
-/
theorem dirDeriv_harmMode {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) (j : Fin d) (x : Rd d) :
    dirDeriv (EuclideanSpace.basisFun (Fin d) ℝ) j (harmMode d hd ℓ) x =
      (ℓ : ℂ) * harmMode d hd (ℓ - 1) x *
        (if j.val = 0 then 1 else if j.val = 1 then Complex.I else 0) := by
  rw [dirDeriv_eq_deriv_line _ j ((contDiff_harmMode hd ℓ 1).differentiable (by norm_num) x)]
  let c0 : ℂ := (x ⟨0, by omega⟩ : ℂ) + Complex.I * (x ⟨1, by omega⟩ : ℂ)
  let α : ℂ := if j.val = 0 then 1 else if j.val = 1 then Complex.I else 0
  have hg : (fun t : ℝ => harmMode d hd ℓ (x + t • (EuclideanSpace.basisFun (Fin d) ℝ) j)) =
      fun t : ℝ => (c0 + α * (t : ℂ)) ^ ℓ := by
    ext t
    dsimp [harmMode, c0, α]
    have he0 : x.ofLp ⟨0, by omega⟩ +
        t * ((EuclideanSpace.basisFun (Fin d) ℝ) j).ofLp ⟨0, by omega⟩ =
        x.ofLp ⟨0, by omega⟩ + if j.val = 0 then t else 0 := by
      simp [EuclideanSpace.basisFun_apply, Fin.ext_iff, eq_comm]
    have he1 : x.ofLp ⟨1, by omega⟩ +
        t * ((EuclideanSpace.basisFun (Fin d) ℝ) j).ofLp ⟨1, by omega⟩ =
        x.ofLp ⟨1, by omega⟩ + if j.val = 1 then t else 0 := by
      simp [EuclideanSpace.basisFun_apply, Fin.ext_iff, eq_comm]
    rw [he0, he1]
    split_ifs with h0 h1
    · omega
    · push_cast; ring
    · push_cast; ring
    · push_cast; ring
  rw [hg]
  have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ => c0 + α * (t : ℂ)) α 0 := by
    simpa [mul_one] using (hof.const_mul α).const_add c0
  have hpow := hasDerivAt_complex_pow hlin ℓ
  simpa [harmMode, c0, α, mul_comm, mul_left_comm, mul_assoc] using hpow.deriv

/-- **Cartesian harmonicity:** `Δ((x₀ + i x₁)^ℓ) = 0` in every dimension `d ≥ 2`. -/
theorem harmMode_laplacian_eq_zero {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) (x : Rd d) :
    ∑ j : Fin d,
      dirDeriv (EuclideanSpace.basisFun (Fin d) ℝ) j
        (dirDeriv (EuclideanSpace.basisFun (Fin d) ℝ) j (harmMode d hd ℓ)) x = 0 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hterm : ∀ j : Fin d,
      dirDeriv b j (dirDeriv b j (harmMode d hd ℓ)) x =
        (ℓ : ℂ) * ((ℓ - 1 : ℕ) : ℂ) * harmMode d hd (ℓ - 2) x *
          (if j.val = 0 then 1 else if j.val = 1 then -1 else 0) := by
    intro j
    have heq : dirDeriv b j (harmMode d hd ℓ) =
        fun y => ((ℓ : ℂ) * (if j.val = 0 then 1 else if j.val = 1 then Complex.I else 0)) *
          harmMode d hd (ℓ - 1) y := by
      ext y; rw [dirDeriv_harmMode]; ring
    rw [heq, dirDeriv_const_mul b j _
        ((contDiff_harmMode hd (ℓ - 1) 2).differentiable (by norm_num) x),
      dirDeriv_harmMode]
    have hsub : ℓ - 1 - 1 = ℓ - 2 := Nat.sub_sub ℓ 1 1
    rw [hsub]
    split_ifs
    · ring
    · calc (ℓ : ℂ) * Complex.I * (((ℓ - 1 : ℕ) : ℂ) * harmMode d hd (ℓ - 2) x * Complex.I)
          = (ℓ : ℂ) * ((ℓ - 1 : ℕ) : ℂ) * harmMode d hd (ℓ - 2) x * (Complex.I ^ 2) := by ring
        _ = (ℓ : ℂ) * ((ℓ - 1 : ℕ) : ℂ) * harmMode d hd (ℓ - 2) x * (-1) := by
            rw [Complex.I_sq]
    · ring
  have hsum_eq : ∑ j : Fin d, dirDeriv b j (dirDeriv b j (harmMode d hd ℓ)) x =
      ((ℓ : ℂ) * ((ℓ - 1 : ℕ) : ℂ) * harmMode d hd (ℓ - 2) x) *
        ∑ j : Fin d, (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hterm j
  change ∑ j : Fin d, dirDeriv b j (dirDeriv b j (harmMode d hd ℓ)) x = 0
  rw [hsum_eq]
  have hsum : (∑ j : Fin d, (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0)) = 0 := by
    have h0 : (⟨0, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
    have h1 : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
    have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin d) (⟨1, by omega⟩ : Fin d) hne]
    · simp
    · intro c _ ⟨hc0, hc1⟩
      have hc0' : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
      have hc1' : c.val ≠ 1 := fun h => hc1 (Fin.ext h)
      simp [hc0', hc1']
    · intro h; exact (h h0).elim
    · intro h; exact (h h1).elim
  rw [hsum, mul_zero]

/-- Exact homogeneity `harmMode d hd ℓ (r • x) = r^ℓ * harmMode d hd ℓ x`. -/
theorem harmMode_homog {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) (r : ℝ) (x : Rd d) :
    harmMode d hd ℓ (r • x) = (r : ℂ) ^ ℓ * harmMode d hd ℓ x := by
  unfold harmMode
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [← mul_pow]
  congr 1; ring

/-- Exact boundary DtN eigenvalue `∂_r harmMode |_{r = 1} = ℓ * harmMode`. -/
theorem harmMode_radial_deriv {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) (x : Rd d) :
    deriv (fun r : ℝ => harmMode d hd ℓ (r • x)) 1 = (ℓ : ℂ) * harmMode d hd ℓ x := by
  have heq : (fun r : ℝ => harmMode d hd ℓ (r • x)) =
      fun r : ℝ => (r : ℂ) ^ ℓ * harmMode d hd ℓ x := funext fun r => harmMode_homog hd ℓ r x
  rw [heq]
  have hof : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 1 := Complex.ofRealCLM.hasDerivAt
  have hd1 : HasDerivAt (fun r : ℝ => (r : ℂ) ^ ℓ) ((ℓ : ℂ) * (1 : ℂ) ^ (ℓ - 1)) 1 := by
    simpa [mul_one] using hasDerivAt_complex_pow hof ℓ
  simpa using (hd1.mul_const (harmMode d hd ℓ x)).deriv

/-- Exact radial unit-ball integral `∫_0^1 r^{2ℓ + d - 1} dr = 1 / (2ℓ + d)`. -/
theorem radial_ball_to_sphere_sq {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) :
    ∫ r in (0 : ℝ)..1, r ^ (2 * ℓ + d - 1) = 1 / (2 * (ℓ : ℝ) + (d : ℝ)) := by
  rw [integral_pow]
  have hsub : 2 * ℓ + d - 1 + 1 = 2 * ℓ + d := Nat.sub_add_cancel (by omega)
  rw [hsub, one_pow, zero_pow (by omega), sub_zero, ← Nat.cast_add_one, hsub]
  push_cast
  rfl

/-- Exact radial Dirichlet-energy integral `∫_0^1 r^{2ℓ + d - 3} dr = 1 / (2ℓ + d - 2)`. -/
theorem radial_grad_energy_sq {d : ℕ} (hd : 3 ≤ d) (ℓ : ℕ) :
    ∫ r in (0 : ℝ)..1, r ^ (2 * ℓ + d - 3) = 1 / (2 * (ℓ : ℝ) + (d : ℝ) - 2) := by
  rw [integral_pow]
  have hsub : 2 * ℓ + d - 3 + 1 = 2 * ℓ + d - 2 := by omega
  rw [hsub, one_pow, zero_pow (by omega), sub_zero, ← Nat.cast_add_one, hsub]
  have hcast : ((2 * ℓ + d - 2 : ℕ) : ℝ) = 2 * (ℓ : ℝ) + (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]

/-- Sharp 3D dipole-current `H^{1/2}` stability ratio `(2ℓ + 3) / (2ℓ + 1)` on degree-`ℓ`
homogeneous modes (equal to the ratio of radial Dirichlet integral to radial `L²` integral). -/
def dipoleHhalfRatio (ℓ : ℕ) : ℝ := (2 * (ℓ : ℝ) + 3) / (2 * (ℓ : ℝ) + 1)

/-- The ratio `dipoleHhalfRatio ℓ` equals the exact quotient of 3D radial integrals. -/
theorem dipoleHhalfRatio_eq_integral_ratio (ℓ : ℕ) :
    (∫ r in (0 : ℝ)..1, r ^ (2 * ℓ + 3 - 3)) / (∫ r in (0 : ℝ)..1, r ^ (2 * ℓ + 3 - 1)) =
      dipoleHhalfRatio ℓ := by
  rw [radial_grad_energy_sq (by norm_num : 3 ≤ 3) ℓ,
    radial_ball_to_sphere_sq (by norm_num : 2 ≤ 3) ℓ]
  unfold dipoleHhalfRatio
  have h1 : 2 * (ℓ : ℝ) + 3 - 2 = 2 * (ℓ : ℝ) + 1 := by ring
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, h1]
  have ha : 2 * (ℓ : ℝ) + 1 ≠ 0 := by positivity
  have hb : 2 * (ℓ : ℝ) + 3 ≠ 0 := by positivity
  field_simp [ha, hb]

/-- Sharp 3D bounds: `1 < dipoleHhalfRatio ℓ ≤ 3` for all `ℓ`, sharp value `3` at `ℓ = 0`,
strictly decreasing in `ℓ`, and limit `1` as `ℓ → ∞`. -/
theorem dipoleHhalfRatio_sharp_bounds :
    dipoleHhalfRatio 0 = 3 ∧
    (∀ ℓ : ℕ, 1 < dipoleHhalfRatio ℓ ∧ dipoleHhalfRatio ℓ ≤ 3) ∧
    StrictAnti dipoleHhalfRatio ∧
    Tendsto dipoleHhalfRatio atTop (𝓝 1) := by
  refine ⟨by unfold dipoleHhalfRatio; norm_num, ?_, ?_, ?_⟩
  · intro ℓ
    unfold dipoleHhalfRatio
    have hd : 0 < 2 * (ℓ : ℝ) + 1 := by positivity
    constructor
    · rw [lt_div_iff₀ hd]; linarith
    · rw [div_le_iff₀ hd]; linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  · intro a b hab
    unfold dipoleHhalfRatio
    have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    have hda : 0 < 2 * (a : ℝ) + 1 := by positivity
    have hdb : 0 < 2 * (b : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ hdb hda]
    nlinarith
  · have heq : dipoleHhalfRatio = fun ℓ : ℕ => 1 + 2 / (2 * (ℓ : ℝ) + 1) := by
      ext ℓ; unfold dipoleHhalfRatio
      have hd : 2 * (ℓ : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hd]; ring
    rw [heq]
    have hlin : Tendsto (fun ℓ : ℕ => 2 * (ℓ : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
    have hzero : Tendsto (fun ℓ : ℕ => 2 / (2 * (ℓ : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlin
    simpa using tendsto_const_nhds.add hzero

/-- General `d ≥ 3` sharp bound: `1 < (2ℓ + d) / (2ℓ + d - 2) ≤ d / (d - 2)`. -/
theorem dipoleHhalfRatioND_bounds {d : ℕ} (hd : 3 ≤ d) (ℓ : ℕ) :
    1 < (2 * (ℓ : ℝ) + (d : ℝ)) / (2 * (ℓ : ℝ) + (d : ℝ) - 2) ∧
      (2 * (ℓ : ℝ) + (d : ℝ)) / (2 * (ℓ : ℝ) + (d : ℝ) - 2) ≤ (d : ℝ) / ((d : ℝ) - 2) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hden : 0 < 2 * (ℓ : ℝ) + (d : ℝ) - 2 := by linarith
  have hden0 : 0 < (d : ℝ) - 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hden]; linarith
  · rw [div_le_div_iff₀ hden hden0]; nlinarith

/-- Sharp `d = 2` bound for `ℓ ≥ 1`: `1 < (2ℓ + 2) / (2ℓ) ≤ 2`. -/
theorem dipoleHhalfRatio2D_bounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    1 < (2 * (ℓ : ℝ) + 2) / (2 * (ℓ : ℝ)) ∧
      (2 * (ℓ : ℝ) + 2) / (2 * (ℓ : ℝ)) ≤ 2 := by
  have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hd : 0 < 2 * (ℓ : ℝ) := by linarith
  constructor
  · rw [lt_div_iff₀ hd]; linarith
  · rw [div_le_iff₀ hd]; linarith

/-- **Failure of uniform `L² → L²` stability in every dimension `d ≥ 2`:**
the DtN amplification factor `ℓ * √(2ℓ + d)` is unbounded as `ℓ → ∞`, and the normalized
ball-to-boundary ratio `1 / √(2ℓ + d)` vanishes. -/
theorem ball_harmonic_L2_to_L2_failure {d : ℕ} (hd : 2 ≤ d) :
    (∀ C : ℝ, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ C < (ℓ : ℝ) * Real.sqrt (2 * (ℓ : ℝ) + (d : ℝ))) ∧
    Tendsto (fun ℓ : ℕ => 1 / Real.sqrt (2 * (ℓ : ℝ) + (d : ℝ))) atTop (𝓝 0) := by
  constructor
  · intro C
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
    refine ⟨n + 1, by omega, ?_⟩
    have hsqrt : 1 ≤ Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) + (d : ℝ)) := by
      rw [Real.one_le_sqrt]; push_cast
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hC : C < ((n + 1 : ℕ) : ℝ) := by
      have : max C 0 < (n : ℝ) := hn
      push_cast; linarith [le_max_left C 0]
    nlinarith [mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg (α := ℝ) (n + 1))]
  · have hlin : Tendsto (fun ℓ : ℕ => 2 * (ℓ : ℝ) + (d : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlin)

end BallHarmonicDipoleSharpStability

/-! ### Section 2: 3D radial Hilbert–Schmidt divergence and weighted sharp constants -/

section RadialHilbertSchmidtDivergenceAndWeightedSharp

/-- Partial sum `∑_{n=1}^N (2n + 1) / n²` of the 3D radial Hilbert–Schmidt norm squared. -/
def radialHS3DPartialSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (2 * (n : ℝ) + 1) / (n : ℝ) ^ 2

/-- **3D radial Hilbert–Schmidt divergence:** `∑ (2n + 1) / n²` fails to be summable
(explaining why 2D HS-norm stability fails in 3D). -/
theorem radialHS3D_not_summable :
    ¬ Summable (fun n : ℕ => (2 * (n : ℝ) + 1) / (n : ℝ) ^ 2) := by
  intro hs
  have hle : ∀ n : ℕ, (1 : ℝ) / (n : ℝ) ≤ (2 * (n : ℝ) + 1) / (n : ℝ) ^ 2 := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_div_iff₀ hn' (pow_pos hn' 2)]
      nlinarith
  have hharm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle hs
  exact Real.not_summable_one_div_natCast hharm

/-- The partial sums `∑_{n=1}^N (2n + 1) / n²` diverge to `+∞`. -/
theorem tendsto_radialHS3D_atTop : Tendsto radialHS3DPartialSum atTop atTop := by
  have hle : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
      radialHS3DPartialSum N := by
    intro N
    unfold radialHS3DPartialSum
    have heq : ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro b hb; rw [Finset.mem_Icc] at hb
        exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
    rw [heq]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    rw [div_le_div_iff₀ hn' (pow_pos hn' 2)]
    nlinarith
  refine tendsto_atTop_mono hle ?_
  simpa only [Nat.cast_add, Nat.cast_one] using Real.tendsto_sum_range_one_div_nat_succ_atTop

/-- Convergent 2D radial Hilbert–Schmidt sum `∑_{n=1}^∞ 1 / n² = π² / 6`. -/
theorem radialHS2D_hasSum_zeta_two :
    HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) :=
  hasSum_zeta_two

/-- Verified `K = 0` constant comparison `√(8 / π) < π² / 6` (since `288 < π⁵`). -/
theorem sqrt_eight_div_pi_lt_zeta_two :
    Real.sqrt (8 / Real.pi) < Real.pi ^ 2 / 6 := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi0 : 0 < Real.pi := by linarith
  have hrhs_nn : 0 < Real.pi ^ 2 / 6 := by positivity
  rw [Real.sqrt_lt' hrhs_nn]
  rw [div_lt_iff₀ hpi0]
  have h5 : (3.14 : ℝ) ^ 5 < Real.pi ^ 5 := pow_lt_pow_left₀ hpi (by norm_num) (by norm_num)
  have hnum : (288 : ℝ) < (3.14 : ℝ) ^ 5 := by norm_num
  have hprod : (Real.pi ^ 2 / 6) ^ 2 * Real.pi = Real.pi ^ 5 / 36 := by ring
  rw [hprod]
  linarith

/-- 3D radial `K = 1` moment Gram matrix on `span{1, r}` with weight `r² dr` over `[0, 1]`. -/
def radialK1Gram (a b : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, r ^ 2 * (a + b * r) ^ 2

/-- Closed-form evaluation `∫_0^1 r² (a + b r)² dr = a²/3 + a b/2 + b²/5`. -/
theorem radialK1Gram_eq (a b : ℝ) :
    radialK1Gram a b = a ^ 2 / 3 + a * b / 2 + b ^ 2 / 5 := by
  unfold radialK1Gram
  have heq : (fun r : ℝ => r ^ 2 * (a + b * r) ^ 2) =
      fun r : ℝ => a ^ 2 * r ^ 2 + (2 * a * b) * r ^ 3 + b ^ 2 * r ^ 4 := by
    ext r; ring
  rw [heq]
  have hi2 : IntervalIntegrable (fun r : ℝ => a ^ 2 * r ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun r : ℝ => (2 * a * b) * r ^ 3) volume 0 1 :=
    (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1
  have hi4 : IntervalIntegrable (fun r : ℝ => b ^ 2 * r ^ 4) volume 0 1 :=
    (continuous_const.mul (continuous_pow 4)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi2.add hi3) hi4, intervalIntegral.integral_add hi2 hi3]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num; ring

/-- **Sharp `K = 1` 3D radial `2 × 2` Gram matrix lower bound:**
determinant `1/240`, smallest eigenvalue `(32 - √964) / 120`, and explicit rational bound
`(a² + b²) / 128 ≤ radialK1Gram a b` for all `a, b ∈ ℝ`. -/
theorem radial_K1_gram_matrix_lower_bound :
    (1 / 3 : ℝ) * (1 / 5) - (1 / 4) * (1 / 4) = 1 / 240 ∧
    (0 : ℝ) < (32 - Real.sqrt 964) / 120 ∧
    (∀ a b : ℝ,
      ((32 - Real.sqrt 964) / 120) * (a ^ 2 + b ^ 2) ≤ radialK1Gram a b) ∧
    (∀ a b : ℝ, (a ^ 2 + b ^ 2) / 128 ≤ radialK1Gram a b) := by
  have hdet : (1 / 3 : ℝ) * (1 / 5) - (1 / 4) * (1 / 4) = 1 / 240 := by norm_num
  have hlam_pos : (0 : ℝ) < (32 - Real.sqrt 964) / 120 := by
    have hsq : Real.sqrt 964 < 32 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hlam_sharp : ∀ a b : ℝ,
      ((32 - Real.sqrt 964) / 120) * (a ^ 2 + b ^ 2) ≤ radialK1Gram a b := by
    intro a b
    rw [radialK1Gram_eq]
    set lam := (32 - Real.sqrt 964) / 120
    have hsq964 : Real.sqrt 964 ^ 2 = 964 := Real.sq_sqrt (by norm_num)
    have htr : 1 / 3 - lam + (1 / 5 - lam) = Real.sqrt 964 / 60 := by dsimp [lam]; ring
    have hA : 0 < 1 / 3 - lam := by
      dsimp [lam]; linarith [Real.sqrt_nonneg 964]
    have hdet0 : (1 / 3 - lam) * (1 / 5 - lam) = (1 / 4 : ℝ) ^ 2 := by
      dsimp [lam]
      nlinarith [hsq964]
    have hquad : (1 / 3 - lam) * (a ^ 2 / 3 + a * b / 2 + b ^ 2 / 5 - lam * (a ^ 2 + b ^ 2)) =
        ((1 / 3 - lam) * a + (1 / 4) * b) ^ 2 := by
      nlinarith [hdet0]
    nlinarith [sq_nonneg ((1 / 3 - lam) * a + (1 / 4) * b)]
  have h128 : (1 / 128 : ℝ) ≤ (32 - Real.sqrt 964) / 120 := by
    have hsq : Real.sqrt 964 ≤ 32 - 120 / 128 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    linarith
  refine ⟨hdet, hlam_pos, hlam_sharp, fun a b => ?_⟩
  have := mul_le_mul_of_nonneg_right h128 (add_nonneg (sq_nonneg a) (sq_nonneg b))
  linarith [hlam_sharp a b]

end RadialHilbertSchmidtDivergenceAndWeightedSharp

/-! ### Section 3: 3D Calderón box explicit operator-norm `H^α` log-stability -/

section Calderon3DBoxExplicitLogStability

/-- First harmonic Calderón CGO vector `ζ₁ = (1/2) ξ + i (‖ξ‖/2) e₂` (`d ≥ 3`). -/
def caldVec1ND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) : ComplexVec d :=
  cgoVec1ND hd ξ 0 0

/-- Second harmonic Calderón CGO vector `ζ₂ = (1/2) ξ - i (‖ξ‖/2) e₂ = -cgoVec2ND ξ 0 0` (`d ≥ 3`).
-/
def caldVec2ND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) : ComplexVec d :=
  negCVecND (cgoVec2ND hd ξ 0 0)

/-- Exact null-shell identities `ζ₁ · ζ₁ = ζ₂ · ζ₂ = 0`. -/
theorem caldVec_null_ND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) :
    cdotND (caldVec1ND hd ξ) (caldVec1ND hd ξ) = 0 ∧
      cdotND (caldVec2ND hd ξ) (caldVec2ND hd ξ) = 0 := by
  constructor
  · simpa [caldVec1ND] using cdotND_cgoVec1ND_self hd ξ 0 0
  · have hneg : cdotND (negCVecND (cgoVec2ND hd ξ 0 0)) (negCVecND (cgoVec2ND hd ξ 0 0)) =
        cdotND (cgoVec2ND hd ξ 0 0) (cgoVec2ND hd ξ 0 0) := by
      simp [cdotND, negCVecND]
    rw [caldVec2ND, hneg]
    simpa using cdotND_cgoVec2ND_self hd ξ 0 0

/-- Exact sum identity `evalRND ζ₁ x + evalRND ζ₂ x = ⟪ξ, x⟫`. -/
theorem evalRND_caldVec_add {d : ℕ} (hd : 3 ≤ d) (ξ x : Rd d) :
    evalRND (caldVec1ND hd ξ) x + evalRND (caldVec2ND hd ξ) x = (⟪ξ, x⟫ : ℂ) := by
  unfold caldVec1ND caldVec2ND negCVecND evalRND cgoVec1ND cgoVec2ND
  simp only [cgoAlpha, zero_pow two_ne_zero, Real.sqrt_zero, zero_smul, add_zero,
    inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  push_cast; ring

/-- Exact pairing identity `ζ₁ · ζ₂ = ‖ξ‖² / 2`. -/
theorem cdotND_caldVec1_caldVec2 {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) :
    cdotND (caldVec1ND hd ξ) (caldVec2ND hd ξ) = ((‖ξ‖ ^ 2 / 2 : ℝ) : ℂ) := by
  unfold caldVec1ND caldVec2ND negCVecND cgoVec1ND cgoVec2ND cdotND
  simp only [cgoAlpha, cgoBetaND, zero_pow two_ne_zero, zero_add, Real.sqrt_zero, zero_smul,
    add_zero, inner_neg_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    (cgoFrameND hd ξ).orthonormal.1 (idx2 hd), one_pow, mul_one]
  have hsq : Real.sqrt (‖ξ‖ ^ 2 / 4) ^ 2 = ‖ξ‖ ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hsub : Real.sqrt (‖ξ‖ ^ 2 / 4) * Real.sqrt (‖ξ‖ ^ 2 / 4) = ‖ξ‖ ^ 2 / 4 := by
    rw [← sq]; exact hsq
  have horth : ⟪ξ, (cgoFrameND hd ξ) (idx2 hd)⟫ = 0 :=
    cgoFrameND_inner_ne_zero hd ξ (idx0_ne_idx2 hd).symm
  have horth' : ⟪(cgoFrameND hd ξ) (idx2 hd), ξ⟫ = 0 := by rw [real_inner_comm]; exact horth
  rw [horth, horth']
  push_cast; rw [show (Real.sqrt (‖ξ‖ ^ 2 / 4) : ℂ) * (Real.sqrt (‖ξ‖ ^ 2 / 4) : ℂ) =
      ((‖ξ‖ ^ 2 / 4 : ℝ) : ℂ) by exact_mod_cast hsub]
  push_cast; ring

/-- Exact directional derivative of `x ↦ exp(-i evalRND ζ x)`. -/
theorem dirDeriv_cgoExpNeg {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    (ζ : ComplexVec d) (x : Rd d) :
    dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x =
      (-Complex.I * evalRND ζ (b j)) * Complex.exp (-Complex.I * evalRND ζ x) := by
  have hdiff : DifferentiableAt ℝ (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x := by
    have hre : ContDiff ℝ 1 (fun y : Rd d => (⟪ζ.re, y⟫ : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (innerSL ℝ ζ.re).contDiff
    have him : ContDiff ℝ 1 (fun y : Rd d => (⟪ζ.im, y⟫ : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (innerSL ℝ ζ.im).contDiff
    exact (Complex.contDiff_exp.comp
      (contDiff_const.mul (hre.add (contDiff_const.mul him)))).differentiable (by norm_num) x
  rw [dirDeriv_eq_deriv_line b j hdiff]
  let g : ℝ → ℂ := fun t => -Complex.I * evalRND ζ (x + t • b j)
  have hg_eq : g = fun t : ℝ =>
      -Complex.I * evalRND ζ x + (-Complex.I * evalRND ζ (b j)) * (t : ℂ) := by
    ext t; dsimp [g, evalRND]
    simp only [inner_add_right, inner_smul_right]
    push_cast; ring
  have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hg : HasDerivAt g (-Complex.I * evalRND ζ (b j)) 0 := by
    rw [hg_eq]
    simpa [mul_one] using
      (hof.const_mul (-Complex.I * evalRND ζ (b j))).const_add (-Complex.I * evalRND ζ x)
  have hexp := hg.cexp
  simpa [g, zero_smul, add_zero, mul_comm] using hexp.deriv

/-- Exact coordinate sum `∑ j, evalRND ζ₁ (b j) * evalRND ζ₂ (b j) = cdotND ζ₁ ζ₂`. -/
theorem sum_evalRND_mul_eq_cdotND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (ζ₁ ζ₂ : ComplexVec d) :
    ∑ j : Fin d, evalRND ζ₁ (b j) * evalRND ζ₂ (b j) = cdotND ζ₁ ζ₂ := by
  unfold evalRND cdotND
  have hp : ∀ u v : Rd d, ∑ j : Fin d, (⟪u, b j⟫ : ℂ) * (⟪v, b j⟫ : ℂ) = (⟪u, v⟫ : ℂ) := by
    intro u v
    have h := b.sum_inner_mul_inner u v
    have h' : ∑ j : Fin d, ⟪u, b j⟫ * ⟪v, b j⟫ = ⟪u, v⟫ := by
      simpa only [real_inner_comm (b _) v] using h
    exact_mod_cast h'
  calc ∑ j : Fin d, ((⟪ζ₁.re, b j⟫ : ℂ) + Complex.I * (⟪ζ₁.im, b j⟫ : ℂ)) *
          ((⟪ζ₂.re, b j⟫ : ℂ) + Complex.I * (⟪ζ₂.im, b j⟫ : ℂ))
      = ∑ j : Fin d, (((⟪ζ₁.re, b j⟫ : ℂ) * (⟪ζ₂.re, b j⟫ : ℂ) -
            (⟪ζ₁.im, b j⟫ : ℂ) * (⟪ζ₂.im, b j⟫ : ℂ)) +
          Complex.I * ((⟪ζ₁.re, b j⟫ : ℂ) * (⟪ζ₂.im, b j⟫ : ℂ) +
            (⟪ζ₁.im, b j⟫ : ℂ) * (⟪ζ₂.re, b j⟫ : ℂ))) :=
        Finset.sum_congr rfl fun j _ => by
          calc _ = (⟪ζ₁.re, b j⟫ : ℂ) * (⟪ζ₂.re, b j⟫ : ℂ) +
                  Complex.I ^ 2 * ((⟪ζ₁.im, b j⟫ : ℂ) * (⟪ζ₂.im, b j⟫ : ℂ)) +
                  Complex.I * ((⟪ζ₁.re, b j⟫ : ℂ) * (⟪ζ₂.im, b j⟫ : ℂ) +
                    (⟪ζ₁.im, b j⟫ : ℂ) * (⟪ζ₂.re, b j⟫ : ℂ)) := by ring
            _ = _ := by rw [Complex.I_sq]; ring
    _ = ((∑ j : Fin d, (⟪ζ₁.re, b j⟫ : ℂ) * (⟪ζ₂.re, b j⟫ : ℂ)) -
          (∑ j : Fin d, (⟪ζ₁.im, b j⟫ : ℂ) * (⟪ζ₂.im, b j⟫ : ℂ))) +
        Complex.I * ((∑ j : Fin d, (⟪ζ₁.re, b j⟫ : ℂ) * (⟪ζ₂.im, b j⟫ : ℂ)) +
          (∑ j : Fin d, (⟪ζ₁.im, b j⟫ : ℂ) * (⟪ζ₂.re, b j⟫ : ℂ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_add_distrib]
    _ = _ := by rw [hp, hp, hp, hp]; push_cast; ring

/-- Every null-shell exponential `x ↦ exp(-i evalRND ζ x)` satisfies `∇·(1 ∇u) = 0`. -/
theorem divCondOpND_one_cgoExpNeg_eq_zero {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {ζ : ComplexVec d} (hnull : cdotND ζ ζ = 0) (x : Rd d) :
    divCondOpND b (fun _ => 1) (fun y => Complex.exp (-Complex.I * evalRND ζ y)) x = 0 := by
  have hd_u : ∀ j : Fin d,
      dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND ζ y)) =
        fun y => (-Complex.I * evalRND ζ (b j)) * Complex.exp (-Complex.I * evalRND ζ y) :=
    fun j => funext fun y => dirDeriv_cgoExpNeg b j ζ y
  have hd_exp : Differentiable ℝ (fun y => Complex.exp (-Complex.I * evalRND ζ y)) := by
    have hre : ContDiff ℝ 1 (fun y : Rd d => (⟪ζ.re, y⟫ : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (innerSL ℝ ζ.re).contDiff
    have him : ContDiff ℝ 1 (fun y : Rd d => (⟪ζ.im, y⟫ : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (innerSL ℝ ζ.im).contDiff
    exact (Complex.contDiff_exp.comp
      (contDiff_const.mul (hre.add (contDiff_const.mul him)))).differentiable (by norm_num)
  unfold divCondOpND
  have hterm : ∀ j : Fin d,
      dirDeriv b j (fun y => (1 : ℂ) * dirDeriv b j
        (fun z => Complex.exp (-Complex.I * evalRND ζ z)) y) x =
      -(evalRND ζ (b j) * evalRND ζ (b j)) * Complex.exp (-Complex.I * evalRND ζ x) := by
    intro j
    simp only [one_mul, hd_u j]
    rw [dirDeriv_const_mul b j _ (hd_exp x), dirDeriv_cgoExpNeg]
    calc (-Complex.I * evalRND ζ (b j)) *
            ((-Complex.I * evalRND ζ (b j)) * Complex.exp (-Complex.I * evalRND ζ x))
        = (Complex.I ^ 2) * (evalRND ζ (b j) * evalRND ζ (b j)) *
            Complex.exp (-Complex.I * evalRND ζ x) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib,
    sum_evalRND_mul_eq_cdotND b ζ ζ, hnull, neg_zero, zero_mul]

/-- **Linearized Calderón CGO Fourier Recovery Identity (`d ≥ 3`):**
on the box `Q_L(b)` (`b = cgoFrameND hd ξ`), the linearized Alessandrini pairing on the
harmonic CGO pair `u₁ = e^{-i ζ₁·x}`, `u₂ = e^{-i ζ₂·x}` equals
`-(‖ξ‖² / 2) * 𝓕 (1_{Q_L} δγ) ((2π)⁻¹ • ξ)`. -/
theorem linearized_calderon_fourier_eq_ND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (L : ℝ)
    (δγ : Rd d → ℂ) :
    ∫ x in boxSetND (cgoFrameND hd ξ) L,
        δγ x * ∑ j : Fin d,
          dirDeriv (cgoFrameND hd ξ) j
            (fun y => Complex.exp (-Complex.I * evalRND (caldVec1ND hd ξ) y)) x *
          dirDeriv (cgoFrameND hd ξ) j
            (fun y => Complex.exp (-Complex.I * evalRND (caldVec2ND hd ξ) y)) x =
      -((‖ξ‖ ^ 2 / 2 : ℝ) : ℂ) *
        𝓕 ((boxSetND (cgoFrameND hd ξ) L).indicator δγ) ((2 * Real.pi)⁻¹ • ξ) := by
  let b := cgoFrameND hd ξ
  have hpoint : ∀ x : Rd d,
      δγ x * ∑ j : Fin d,
          dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND (caldVec1ND hd ξ) y)) x *
          dirDeriv b j (fun y => Complex.exp (-Complex.I * evalRND (caldVec2ND hd ξ) y)) x =
        -((‖ξ‖ ^ 2 / 2 : ℝ) : ℂ) *
          (Real.fourierChar (-⟪x, (2 * Real.pi)⁻¹ • ξ⟫) • δγ x) := by
    intro x
    simp_rw [dirDeriv_cgoExpNeg b _ _ x]
    have hsum : ∑ j : Fin d,
        ((-Complex.I * evalRND (caldVec1ND hd ξ) (b j)) *
          Complex.exp (-Complex.I * evalRND (caldVec1ND hd ξ) x)) *
        ((-Complex.I * evalRND (caldVec2ND hd ξ) (b j)) *
          Complex.exp (-Complex.I * evalRND (caldVec2ND hd ξ) x)) =
        -(cdotND (caldVec1ND hd ξ) (caldVec2ND hd ξ)) *
          Complex.exp (-Complex.I * (evalRND (caldVec1ND hd ξ) x +
            evalRND (caldVec2ND hd ξ) x)) := by
      have hrw : ∀ j : Fin d,
          ((-Complex.I * evalRND (caldVec1ND hd ξ) (b j)) *
            Complex.exp (-Complex.I * evalRND (caldVec1ND hd ξ) x)) *
          ((-Complex.I * evalRND (caldVec2ND hd ξ) (b j)) *
            Complex.exp (-Complex.I * evalRND (caldVec2ND hd ξ) x)) =
          (evalRND (caldVec1ND hd ξ) (b j) * evalRND (caldVec2ND hd ξ) (b j)) *
            ((Complex.I ^ 2) *
              (Complex.exp (-Complex.I * evalRND (caldVec1ND hd ξ) x) *
                Complex.exp (-Complex.I * evalRND (caldVec2ND hd ξ) x))) := fun j => by ring
      simp_rw [hrw, ← Finset.sum_mul, sum_evalRND_mul_eq_cdotND b, Complex.I_sq, ← Complex.exp_add]
      rw [show -Complex.I * evalRND (caldVec1ND hd ξ) x +
          -Complex.I * evalRND (caldVec2ND hd ξ) x =
          -Complex.I * (evalRND (caldVec1ND hd ξ) x + evalRND (caldVec2ND hd ξ) x) by ring]
      ring
    rw [hsum, cdotND_caldVec1_caldVec2 hd ξ, evalRND_caldVec_add hd ξ x,
      Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    have hexp : Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) =
        Complex.exp (↑(2 * Real.pi * (-⟪x, (2 * Real.pi)⁻¹ • ξ⟫)) * Complex.I) := by
      congr 1
      rw [real_inner_smul_right, real_inner_comm x ξ]
      push_cast; field_simp [Real.pi_pos.ne']
    rw [hexp]
    push_cast; ring
  rw [Real.fourier_eq, ← integral_const_mul]
  symm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := boxSetND b L) fun x hx => by
    rw [Set.indicator_of_notMem hx, smul_zero, mul_zero]]
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x hx => ?_
  rw [Set.indicator_of_mem hx, ← hpoint x]

/-- **Sharp linearized 3D Calderón operator-norm `H^α` log-stability (exponent `-α`):**
if for a compactly supported `δγ ∈ LInfR3 X` (`X ⊆ closedBall 0 R`, `2R < L`) the linearized
Calderón CGO pairing on the box `Q_L` satisfies the operator-norm bound
`‖Λ'(1)(δγ)[u₁, u₂]‖ ≤ δ_op * L³ * (‖ξ‖² / 2) * exp (L * ‖ξ‖ / 2)` for all `ξ ∈ ℝ³`
(the exact `‖∇u₁‖_{L²} ‖∇u₂‖_{L²}` bound of the harmonic CGO pair on `Q_L`), and `δγ` has
`H^α` norm `≤ S_H`, then for all `0 < δ_op < 1`,
`‖1_X δγ‖_{L²(ℝ³)} ≤ C_lin * (log (1 / δ_op))^{-α}` — matching the optimal `-α` exponent! -/
def caldLinLogConst (L : ℝ) (α S_H : ℝ) : ℝ :=
  Real.sqrt (4 * Real.pi / 3) * L ^ 3 *
      (Nat.factorial (Nat.ceil (α + 3 / 2)) : ℝ) * (2 : ℝ) ^ (Nat.ceil (α + 3 / 2)) *
      (2 * Real.pi * L) ^ (-(3 / 2 : ℝ)) +
    S_H * (2 * Real.pi * L) ^ α

theorem linearized_calderon_3d_opt_log_stability {X : Set R3} (hX : MeasurableSet X)
    {R L α S_H δ_op : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hα : 0 < α) (hSH : 0 ≤ S_H) (hδ0 : 0 < δ_op)
    (hδ1 : δ_op ≤ Real.exp (-1))
    (δγ : LInfR3 X)
    (hpair : ∀ ξ : R3,
      ‖∫ x in boxSetND (cgoFrameND (by norm_num : 3 ≤ 3) ξ) L,
          contrastExt X δγ x * ∑ j : Fin 3,
            dirDeriv (cgoFrameND (by norm_num : 3 ≤ 3) ξ) j
              (fun y => Complex.exp (-Complex.I *
                evalRND (caldVec1ND (by norm_num : 3 ≤ 3) ξ) y)) x *
            dirDeriv (cgoFrameND (by norm_num : 3 ≤ 3) ξ) j
              (fun y => Complex.exp (-Complex.I *
                evalRND (caldVec2ND (by norm_num : 3 ≤ 3) ξ) y)) x‖ ≤
        δ_op * L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2))
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X δγ) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X δγ) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ‖(memLp_two_contrastExt hX hR hXsub δγ).toLp (contrastExt X δγ)‖ ≤
      caldLinLogConst L α S_H * (Real.log δ_op⁻¹) ^ (-α) := by
  have hL : 0 < L := by linarith
  have h2πL : 0 < 2 * Real.pi * L := mul_pos (mul_pos two_pos Real.pi_pos) hL
  obtain ⟨ℓ, hℓdef⟩ : ∃ x : ℝ, x = Real.log δ_op⁻¹ := ⟨_, rfl⟩
  have hℓ_ge : 1 ≤ ℓ := by
    rw [hℓdef]
    have h1 : Real.exp 1 ≤ δ_op⁻¹ := by
      have := inv_anti₀ hδ0 hδ1
      rwa [← Real.exp_neg, neg_neg] at this
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log δ_op⁻¹ := Real.log_le_log (Real.exp_pos 1) h1
  have hℓ_pos : 0 < ℓ := by linarith
  obtain ⟨ρ, hρdef⟩ : ∃ x : ℝ, x = ℓ / (2 * Real.pi * L) := ⟨_, rfl⟩
  have hρ_pos : 0 < ρ := by rw [hρdef]; exact div_pos hℓ_pos h2πL
  have hF_bd : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ,
      ‖𝓕 (contrastExt X δγ) ζ‖ ≤ L ^ 3 * Real.exp (-(ℓ / 2)) := by
    intro ζ hζ
    by_cases hζ0 : ζ = 0
    · subst hζ0
      -- Continuity of `𝓕 (contrastExt X δγ)` gives the bound at `0` from `t → 0⁺`
      have hcont : Continuous (𝓕 (contrastExt X δγ)) := by
        have hint : Integrable (contrastExt X δγ) volume := by
          have hfin : volume X ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
          have : IsFiniteMeasure ((volume : Measure R3).restrict X) :=
            isFiniteMeasure_restrict.mpr hfin
          exact (integrable_indicator_iff hX).mpr ((Lp.memLp δγ).integrable le_top)
        change Continuous (fun w : R3 => 𝓕 (contrastExt X δγ) w)
        simp_rw [Real.fourier_eq]
        exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hint
      have hpos_bd : ∀ t : ℝ, 0 < t → t ≤ ρ →
          ‖𝓕 (contrastExt X δγ) (t • EuclideanSpace.single 0 1)‖ ≤
            L ^ 3 * Real.exp (-(ℓ / 2)) := by
        intro t ht htρ
        set ζt : R3 := t • EuclideanSpace.single 0 1
        set ξ : R3 := (2 * Real.pi) • ζt
        have hξ_pos : 0 < ‖ξ‖ := by
          dsimp [ξ, ζt]
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg ht.le]
          simp [Real.pi_pos, ht]
        have hξ_le : ‖ξ‖ ≤ 2 * Real.pi * ρ := by
          dsimp [ξ, ζt]
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg ht.le]
          have hs1 : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : R3)‖ = 1 := by
            rw [← EuclideanSpace.basisFun_apply]
            exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
          rw [hs1, mul_one]
          exact mul_le_mul_of_nonneg_left htρ (by positivity)
        have hbox : X ⊆ boxSetND (cgoFrameND (by norm_num : 3 ≤ 3) ξ) L :=
          hXsub.trans (closedBall_subset_boxSetND hRL _)
        have hind : (boxSetND (cgoFrameND (by norm_num : 3 ≤ 3) ξ) L).indicator
            (contrastExt X δγ) = contrastExt X δγ := by
          ext x; by_cases hx : x ∈ X
          · simp [Set.indicator_of_mem (hbox hx)]
          · simp [contrastExt, Set.indicator_of_notMem hx]
        have hid := linearized_calderon_fourier_eq_ND (by norm_num : 3 ≤ 3) ξ L (contrastExt X δγ)
        rw [hind, show (2 * Real.pi)⁻¹ • ξ = ζt by
          dsimp [ξ]; rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]] at hid
        have hbd := hpair ξ
        rw [hid, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hbd
        have hcancel : ‖𝓕 (contrastExt X δγ) ζt‖ ≤
            δ_op * L ^ 3 * Real.exp (L * ‖ξ‖ / 2) := by
          have hc_pos : 0 < ‖ξ‖ ^ 2 / 2 := by positivity
          nlinarith
        refine hcancel.trans ?_
        have hδ_eq : δ_op = Real.exp (-ℓ) := by
          rw [hℓdef, Real.exp_neg, Real.exp_log (inv_pos.mpr hδ0), inv_inv]
        rw [hδ_eq]
        calc Real.exp (-ℓ) * L ^ 3 * Real.exp (L * ‖ξ‖ / 2)
            = L ^ 3 * Real.exp (L * ‖ξ‖ / 2 - ℓ) := by
              rw [mul_right_comm, ← Real.exp_add]; ring_nf
          _ ≤ L ^ 3 * Real.exp (-(ℓ / 2)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have : L * ‖ξ‖ / 2 ≤ ℓ / 2 := by
                have h1 : L * ‖ξ‖ / 2 ≤ L * (2 * Real.pi * ρ) / 2 := by
                  have := mul_le_mul_of_nonneg_left hξ_le hL.le; linarith
                have h2 : L * (2 * Real.pi * ρ) / 2 = ℓ / 2 := by
                  rw [hρdef]; field_simp [Real.pi_pos.ne', hL.ne']
                linarith
              linarith
      have htend : Tendsto (fun n : ℕ => ‖𝓕 (contrastExt X δγ)
          ((ρ / (n + 1 : ℕ)) • EuclideanSpace.single 0 1)‖) atTop
          (𝓝 ‖𝓕 (contrastExt X δγ) 0‖) := by
        have hseq : Tendsto (fun n : ℕ => (ρ / (n + 1 : ℕ)) • (EuclideanSpace.single 0 1 : R3))
            atTop (𝓝 0) := by
          have h0 : Tendsto (fun n : ℕ => ρ / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          simpa using h0.smul_const (EuclideanSpace.single 0 1 : R3)
        exact (hcont.norm.tendsto 0).comp hseq
      exact le_of_tendsto htend (Eventually.of_forall fun n =>
        hpos_bd (ρ / (n + 1 : ℕ)) (by positivity)
          (div_le_self hρ_pos.le (by exact_mod_cast Nat.succ_pos n)))
    · set ξ : R3 := (2 * Real.pi) • ζ
      have hζ_norm : ‖ζ‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
      have hξ_pos : 0 < ‖ξ‖ := by
        dsimp [ξ]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_pos (by positivity) (norm_pos_iff.mpr hζ0)
      have hξ_le : ‖ξ‖ ≤ 2 * Real.pi * ρ := by
        dsimp [ξ]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hζ_norm (by positivity)
      have hbox : X ⊆ boxSetND (cgoFrameND (by norm_num : 3 ≤ 3) ξ) L :=
        hXsub.trans (closedBall_subset_boxSetND hRL _)
      have hind : (boxSetND (cgoFrameND (by norm_num : 3 ≤ 3) ξ) L).indicator
          (contrastExt X δγ) = contrastExt X δγ := by
        ext x; by_cases hx : x ∈ X
        · simp [Set.indicator_of_mem (hbox hx)]
        · simp [contrastExt, Set.indicator_of_notMem hx]
      have hid := linearized_calderon_fourier_eq_ND (by norm_num : 3 ≤ 3) ξ L (contrastExt X δγ)
      rw [hind, show (2 * Real.pi)⁻¹ • ξ = ζ by
        dsimp [ξ]; rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]] at hid
      have hbd := hpair ξ
      rw [hid, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hbd
      have hcancel : ‖𝓕 (contrastExt X δγ) ζ‖ ≤ δ_op * L ^ 3 * Real.exp (L * ‖ξ‖ / 2) := by
        have hc_pos : 0 < ‖ξ‖ ^ 2 / 2 := by positivity
        nlinarith
      refine hcancel.trans ?_
      have hδ_eq : δ_op = Real.exp (-ℓ) := by
        rw [hℓdef, Real.exp_neg, Real.exp_log (inv_pos.mpr hδ0), inv_inv]
      rw [hδ_eq]
      calc Real.exp (-ℓ) * L ^ 3 * Real.exp (L * ‖ξ‖ / 2)
          = L ^ 3 * Real.exp (L * ‖ξ‖ / 2 - ℓ) := by
            rw [mul_right_comm, ← Real.exp_add]; ring_nf
        _ ≤ L ^ 3 * Real.exp (-(ℓ / 2)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have h1 : L * ‖ξ‖ / 2 ≤ L * (2 * Real.pi * ρ) / 2 := by
              have := mul_le_mul_of_nonneg_left hξ_le hL.le; linarith
            have h2 : L * (2 * Real.pi * ρ) / 2 = ℓ / 2 := by
              rw [hρdef]; field_simp [Real.pi_pos.ne', hL.ne']
            linarith
  have hball := norm_contrastL2_le_of_fourier_ball hX hR hXsub δγ hα hSH hρ_pos
    (by positivity) hF_bd hsob_int hsob_le
  set N : ℕ := Nat.ceil (α + 3 / 2)
  have hN_ge : α + 3 / 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hexp_bd : Real.exp (-(ℓ / 2)) ≤ (Nat.factorial N : ℝ) * (2 : ℝ) ^ N / ℓ ^ N := by
    have h1 := exp_neg_le_factorial_div_pow N (half_pos hℓ_pos)
    refine h1.trans_eq ?_
    rw [div_pow, div_div_eq_mul_div]
  have hlow : Real.sqrt (4 * Real.pi / 3) * (L ^ 3 * Real.exp (-(ℓ / 2))) * ρ ^ ((3 : ℝ) / 2) ≤
      Real.sqrt (4 * Real.pi / 3) * L ^ 3 * (Nat.factorial N : ℝ) * (2 : ℝ) ^ N *
        (2 * Real.pi * L) ^ (-(3 / 2 : ℝ)) * ℓ ^ (-α) := by
    have hρ_eq : ρ ^ ((3 : ℝ) / 2) = ℓ ^ ((3 : ℝ) / 2) * (2 * Real.pi * L) ^ (-(3 / 2 : ℝ)) := by
      rw [hρdef, Real.div_rpow hℓ_pos.le h2πL.le, div_eq_mul_inv, ← Real.rpow_neg h2πL.le]
    have hℓ_pow : ℓ ^ ((3 : ℝ) / 2) / ℓ ^ N ≤ ℓ ^ (-α) := by
      rw [← Real.rpow_natCast ℓ N, ← Real.rpow_sub hℓ_pos]
      exact Real.rpow_le_rpow_of_exponent_le hℓ_ge (by linarith)
    rw [hρ_eq]
    calc Real.sqrt (4 * Real.pi / 3) * (L ^ 3 * Real.exp (-(ℓ / 2))) *
            (ℓ ^ ((3 : ℝ) / 2) * (2 * Real.pi * L) ^ (-(3 / 2 : ℝ)))
        ≤ Real.sqrt (4 * Real.pi / 3) *
            (L ^ 3 * ((Nat.factorial N : ℝ) * (2 : ℝ) ^ N / ℓ ^ N)) *
            (ℓ ^ ((3 : ℝ) / 2) * (2 * Real.pi * L) ^ (-(3 / 2 : ℝ))) := by
          have := mul_le_mul_of_nonneg_left hexp_bd (pow_nonneg hL.le 3)
          have := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg (4 * Real.pi / 3))
          exact mul_le_mul_of_nonneg_right this
            (mul_nonneg (Real.rpow_nonneg hℓ_pos.le _) (Real.rpow_nonneg h2πL.le _))
      _ = Real.sqrt (4 * Real.pi / 3) * L ^ 3 * (Nat.factorial N : ℝ) * (2 : ℝ) ^ N *
            (2 * Real.pi * L) ^ (-(3 / 2 : ℝ)) * (ℓ ^ ((3 : ℝ) / 2) / ℓ ^ N) := by ring
      _ ≤ Real.sqrt (4 * Real.pi / 3) * L ^ 3 * (Nat.factorial N : ℝ) * (2 : ℝ) ^ N *
            (2 * Real.pi * L) ^ (-(3 / 2 : ℝ)) * ℓ ^ (-α) :=
          mul_le_mul_of_nonneg_left hℓ_pow (by positivity)
  have htail : S_H / ρ ^ α = S_H * (2 * Real.pi * L) ^ α * ℓ ^ (-α) := by
    rw [hρdef, Real.div_rpow hℓ_pos.le h2πL.le α, div_div_eq_mul_div, div_eq_mul_inv,
      ← Real.rpow_neg hℓ_pos.le]
  have htot := hball.trans (add_le_add hlow htail.le)
  rw [hℓdef] at htot
  refine htot.trans_eq ?_
  rw [caldLinLogConst]
  change _ = (Real.sqrt (4 * Real.pi / 3) * L ^ 3 * (Nat.factorial N : ℝ) * (2 : ℝ) ^ N *
      (2 * Real.pi * L) ^ (-(3 / 2 : ℝ)) + S_H * (2 * Real.pi * L) ^ α) *
      (Real.log δ_op⁻¹) ^ (-α)
  ring

end Calderon3DBoxExplicitLogStability

/-! ### Section 4: AH20 Capstone -/

/-- **AH20 Capstone (`linearized_calderon_3d_sharp_stability_capstone`):**
1. Pure Cartesian harmonicity `Δ((x₀ + i x₁)^ℓ) = 0` for `d ≥ 2`.
2. Sharp 3D dipole-current `H^{1/2}` constant `(2ℓ + 3) / (2ℓ + 1) ∈ (1, 3]`, equal to `3` at
   `ℓ = 0`, strictly decreasing, tending to `1`, plus `L² → L²` failure as `ℓ → ∞`.
3. 3D radial Hilbert–Schmidt divergence `∑ (2n + 1) / n² → ∞` contrasted with 2D `π² / 6`,
   `K = 0` comparison `√(8 / π) < π² / 6`, and sharp `K = 1` `2 × 2` Gram bound `1 / 128`.
4. Exact linearized Calderón harmonic CGO Fourier identity on `Q_L` (`d ≥ 3`). -/
theorem linearized_calderon_3d_sharp_stability_capstone :
    (∀ (d : ℕ) (hd : 2 ≤ d) (ℓ : ℕ) (x : Rd d),
      ∑ j : Fin d,
        dirDeriv (EuclideanSpace.basisFun (Fin d) ℝ) j
          (dirDeriv (EuclideanSpace.basisFun (Fin d) ℝ) j (harmMode d hd ℓ)) x = 0) ∧
    (dipoleHhalfRatio 0 = 3 ∧
      (∀ ℓ : ℕ, 1 < dipoleHhalfRatio ℓ ∧ dipoleHhalfRatio ℓ ≤ 3) ∧
      StrictAnti dipoleHhalfRatio ∧
      Tendsto dipoleHhalfRatio atTop (𝓝 1)) ∧
    (∀ C : ℝ, ∃ ℓ : ℕ, 1 ≤ ℓ ∧ C < (ℓ : ℝ) * Real.sqrt (2 * (ℓ : ℝ) + 3)) ∧
    (¬ Summable (fun n : ℕ => (2 * (n : ℝ) + 1) / (n : ℝ) ^ 2) ∧
      Tendsto radialHS3DPartialSum atTop atTop ∧
      HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) ∧
      Real.sqrt (8 / Real.pi) < Real.pi ^ 2 / 6) ∧
    (∀ a b : ℝ, (a ^ 2 + b ^ 2) / 128 ≤ radialK1Gram a b) ∧
    (∀ (d : ℕ) (hd : 3 ≤ d) (ξ : Rd d) (L : ℝ) (δγ : Rd d → ℂ),
      ∫ x in boxSetND (cgoFrameND hd ξ) L,
          δγ x * ∑ j : Fin d,
            dirDeriv (cgoFrameND hd ξ) j
              (fun y => Complex.exp (-Complex.I * evalRND (caldVec1ND hd ξ) y)) x *
            dirDeriv (cgoFrameND hd ξ) j
              (fun y => Complex.exp (-Complex.I * evalRND (caldVec2ND hd ξ) y)) x =
        -((‖ξ‖ ^ 2 / 2 : ℝ) : ℂ) *
          𝓕 ((boxSetND (cgoFrameND hd ξ) L).indicator δγ) ((2 * Real.pi)⁻¹ • ξ)) ∧
    (∀ {X : Set R3} (hX : MeasurableSet X) {R L α S_H δ_op : ℝ} (hR : 0 < R)
      (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L) (hα : 0 < α)
      (hSH : 0 ≤ S_H) (hδ0 : 0 < δ_op) (hδ1 : δ_op ≤ Real.exp (-1)) (δγ : LInfR3 X),
      (∀ ξ : R3,
        ‖∫ x in boxSetND (cgoFrameND (by norm_num : 3 ≤ 3) ξ) L,
            contrastExt X δγ x * ∑ j : Fin 3,
              dirDeriv (cgoFrameND (by norm_num : 3 ≤ 3) ξ) j
                (fun y => Complex.exp (-Complex.I *
                  evalRND (caldVec1ND (by norm_num : 3 ≤ 3) ξ) y)) x *
              dirDeriv (cgoFrameND (by norm_num : 3 ≤ 3) ξ) j
                (fun y => Complex.exp (-Complex.I *
                  evalRND (caldVec2ND (by norm_num : 3 ≤ 3) ξ) y)) x‖ ≤
          δ_op * L ^ 3 * (‖ξ‖ ^ 2 / 2) * Real.exp (L * ‖ξ‖ / 2)) →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X δγ) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X δγ) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ‖(memLp_two_contrastExt hX hR hXsub δγ).toLp (contrastExt X δγ)‖ ≤
        caldLinLogConst L α S_H * (Real.log δ_op⁻¹) ^ (-α)) :=
  ⟨fun _ hd ℓ x => harmMode_laplacian_eq_zero hd ℓ x,
   dipoleHhalfRatio_sharp_bounds,
   (ball_harmonic_L2_to_L2_failure (by norm_num : 2 ≤ 3)).1,
   ⟨radialHS3D_not_summable, tendsto_radialHS3D_atTop, radialHS2D_hasSum_zeta_two,
     sqrt_eight_div_pi_lt_zeta_two⟩,
   radial_K1_gram_matrix_lower_bound.2.2.2,
   fun _ hd ξ L δγ => linearized_calderon_fourier_eq_ND hd ξ L δγ,
   fun hX _ _ _ _ _ hR hXsub hRL hα hSH hδ0 hδ1 δγ hpair hint hle =>
     linearized_calderon_3d_opt_log_stability hX hR hXsub hRL hα hSH hδ0 hδ1 δγ hpair hint hle⟩

end MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability
