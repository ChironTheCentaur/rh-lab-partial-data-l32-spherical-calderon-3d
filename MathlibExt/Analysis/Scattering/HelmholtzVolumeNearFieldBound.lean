/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum

/-!
# Near-field bound for a Helmholtz volume potential from its spectral factor

Rung R2c-2a of the far-to-near-field estimate in the noisy diffraction tomography line. Rung R2c-1
(`HelmholtzVolumeAngularSpectrum`) wrote a volume potential above the support of its source as

  `W(x) = ∫ G_k(x - y) f(y) dy = ∫_{ℝ²} e^{2πi⟨ξ, x'⟩} e^{-x₃ t(ξ)}/(2 t(ξ)) f̂(ξ) dξ`,

`f = 0` on `{y₃ > a}`, `x₃ ≥ a + d`. Here the frequency integral is split at `|ξ| = K ≥ k/π`:

* low frequencies `|ξ| ≤ K` (the propagating disc `2π|ξ| ≤ k` and an evanescent band): if
  `|f̂| ≤ E` there, they contribute at most `E ∫ B_d`;
* high frequencies `|ξ| > K`: the Paley–Wiener bound `|f̂(ξ)| ≤ e^{a√(4π²|ξ|²-k²)} ‖f‖₁` against the
  evanescent decay `e^{-x₃√(4π²|ξ|²-k²)}` leaves `e^{-π d K/2} ‖f‖₁ ∫ B_{d/2}`,

where `B_s(ξ) = e^{-s√((4π²|ξ|²-k²)₊)} / (2√|4π²|ξ|²-k²|)` is the integrable dominating function of
rung R2b-4. So `E → 0` (small far-field data, rung R2c-2b) and `K → ∞` give `W(x) → 0`, with an
explicit modulus once `E(K, ε)` is known.

## Main results

* `helmholtzBoundRadial_le_tail`: `B_s(r) ≤ e^{-π s K/2} B_{s/2}(r)` for `r > K ≥ k/π`, `s > 0`.
* `norm_integral_helmholtzGreen3D_mul_le`: the split near-field bound
  `|W(x)| ≤ E ∫ B_d + e^{-π d K/2} ‖f‖₁ ∫ B_{d/2}`, for `0 ≤ a`.

## Not in this file

The low-frequency bound `E` from noisy far-field data (rung R2c-2b), gradients, and the rotation
that puts a point of the shell `2R + 1 ≤ |x| ≤ 2R + 2` on the `x₃` axis.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound

open MeasureTheory Set _root_.Complex Filter Topology Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum

/-- **Evanescent tail:** for `r > K ≥ k/π` and `s > 0`, `B_s(r) ≤ e^{-π s K/2} B_{s/2}(r)`. -/
theorem helmholtzBoundRadial_le_tail {k s K r : ℝ} (hk : 0 < k) (hs : 0 < s)
    (hK : k / Real.pi ≤ K) (hr : K < r) :
    helmholtzBoundRadial k s r ≤
      Real.exp (-(Real.pi * s * K / 2)) * helmholtzBoundRadial k (s / 2) r := by
  have hπ := Real.pi_pos
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hkr : k < Real.pi * r := by
    have : k ≤ Real.pi * K := by rwa [div_le_iff₀ hπ, mul_comm] at hK
    nlinarith
  have hsq : Real.pi * r ≤ Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) := by
    rw [← Real.sqrt_sq (by nlinarith : 0 ≤ Real.pi * r)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  unfold helmholtzBoundRadial
  rw [abs_of_pos hs, abs_of_pos (by positivity : 0 < s / 2), mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h3 : Real.pi * K ≤ Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hs.le]

/-- **Split near-field bound:** for `k > 0`, `f ∈ L¹(ℝ³)` vanishing on `{y₃ > a}` with `0 ≤ a`,
`x₃ ≥ a + d`, `d > 0`, `K ≥ k/π` and `|f̂(ξ)| ≤ E` on `|ξ| ≤ K`,
`|∫ G_k(x - y) f(y) dy| ≤ E ∫ B_d + e^{-π d K/2} ‖f‖₁ ∫ B_{d/2}`. -/
theorem norm_integral_helmholtzGreen3D_mul_le {k : ℝ} (hk : 0 < k) {f : R3 → ℂ}
    (hf : Integrable f) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hsupp : ∀ y : R3, a < y 2 → f y = 0)
    {x : R3} (hx : a + d ≤ x 2) {K E : ℝ} (hK : k / Real.pi ≤ K)
    (hE : ∀ ξ : R2, ‖ξ‖ ≤ K → ‖spectralFactor k f ξ‖ ≤ E) :
    ‖∫ y : R3, helmholtzGreen3D k (x - y) * f y‖ ≤
      E * (∫ ξ : R2, helmholtzBoundRadial k d ‖ξ‖) +
        Real.exp (-(Real.pi * d * K / 2)) * (∫ y : R3, ‖f y‖) *
          ∫ ξ : R2, helmholtzBoundRadial k (d / 2) ‖ξ‖ := by
  have hπ := Real.pi_pos
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0 (by simpa using hK0))
  have hx0 : 0 ≤ x 2 := by linarith
  have hL : 0 ≤ ∫ y : R3, ‖f y‖ := integral_nonneg fun _ => norm_nonneg _
  have hB : ∀ s r, 0 ≤ helmholtzBoundRadial k s r := fun s r => by
    unfold helmholtzBoundRadial; positivity
  rw [integral_helmholtzGreen3D_mul_eq hk hf hd hsupp hx]
  set C := Real.exp (-(Real.pi * d * K / 2)) * ∫ y : R3, ‖f y‖ with hC
  have hC0 : 0 ≤ C := by positivity
  have hint : Integrable (fun ξ : R2 => E * helmholtzBoundRadial k d ‖ξ‖ +
      C * helmholtzBoundRadial k (d / 2) ‖ξ‖) :=
    ((integrable_helmholtzBound hk hd.ne').const_mul E).add
      ((integrable_helmholtzBound hk (by positivity : d / 2 ≠ 0)).const_mul C)
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun ξ => ?_)).trans
    (le_of_eq ?_)
  · have hA : Complex.exp (-((x 2 : ℝ) : ℂ) * rate0 k ξ) / (2 * rate0 k ξ) =
        angularSpectrum0 k (x 2) ξ := by
      rw [angularSpectrum0, abs_of_nonneg hx0]
    rw [hA, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_angularSpectrum0]
    rcases le_or_gt ‖ξ‖ K with hξ | hξ
    · have h1 := helmholtzBoundRadial_le_of_le (k := k) hd.le
        (by rw [abs_of_nonneg hx0]; linarith) ‖ξ‖
      have h2 := hE ξ hξ
      have := mul_nonneg hC0 (hB (d / 2) ‖ξ‖)
      calc helmholtzBoundRadial k (x 2) ‖ξ‖ * ‖spectralFactor k f ξ‖
          ≤ helmholtzBoundRadial k d ‖ξ‖ * E :=
            mul_le_mul h1 h2 (norm_nonneg _) (hB _ _)
        _ ≤ _ := by linarith [mul_comm E (helmholtzBoundRadial k d ‖ξ‖)]
    · have hPW := norm_spectralFactor_le k hf hsupp ξ
      set S := Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) with hS
      have hS0 : 0 ≤ S := Real.sqrt_nonneg _
      -- `B_{x₃} e^{aS} ≤ B_d`
      have hmove : helmholtzBoundRadial k (x 2) ‖ξ‖ * Real.exp (a * S) ≤
          helmholtzBoundRadial k d ‖ξ‖ := by
        unfold helmholtzBoundRadial
        rw [← hS, abs_of_nonneg hx0, abs_of_pos hd, div_mul_eq_mul_div, ← Real.exp_add]
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith
      have htail := helmholtzBoundRadial_le_tail hk hd hK hξ
      have := mul_nonneg hE0 (hB d ‖ξ‖)
      calc helmholtzBoundRadial k (x 2) ‖ξ‖ * ‖spectralFactor k f ξ‖
          ≤ helmholtzBoundRadial k (x 2) ‖ξ‖ * (Real.exp (a * S) * ∫ y : R3, ‖f y‖) :=
            mul_le_mul_of_nonneg_left hPW (hB _ _)
        _ = helmholtzBoundRadial k (x 2) ‖ξ‖ * Real.exp (a * S) * ∫ y : R3, ‖f y‖ := by ring
        _ ≤ helmholtzBoundRadial k d ‖ξ‖ * ∫ y : R3, ‖f y‖ :=
            mul_le_mul_of_nonneg_right hmove hL
        _ ≤ Real.exp (-(Real.pi * d * K / 2)) * helmholtzBoundRadial k (d / 2) ‖ξ‖ *
              ∫ y : R3, ‖f y‖ :=
            mul_le_mul_of_nonneg_right htail hL
        _ = C * helmholtzBoundRadial k (d / 2) ‖ξ‖ := by rw [hC]; ring
        _ ≤ _ := by linarith
  · rw [integral_add ((integrable_helmholtzBound hk hd.ne').const_mul E)
      ((integrable_helmholtzBound hk (by positivity : d / 2 ≠ 0)).const_mul C),
      integral_const_mul, integral_const_mul]

end MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound
