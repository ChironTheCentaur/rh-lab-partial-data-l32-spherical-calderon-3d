/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Algebra.Field.GeomSum
public import MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND

/-!
# Finite-Sample 2D DFT Closed-Form Real-Sphere `S^{d-1}` → `L²(ℝᵈ)` Reconstruction (`∀ d ≥ 3`)

Track A Central Spine **Step 16**: upgrades Step 15's continuous `[0, 2π]²` Fourier-integral
reconstructor to a **PURELY FINITE-SAMPLE 2D DISCRETE FOURIER TRANSFORM (DFT) RECONSTRUCTION
OPERATOR** `dftRealSphereClosedFormReconND : L2R d` requiring:
- **ZERO continuous integrals over `S^{d-1}`** — only finite point evaluations of `A_noisy` on a
  uniform `(3 N₁ + 1) × (3 N₂ + 1)` spherical detector grid
  `φ_j = 2π j / M₁`, `θ_ℓ = 2π ℓ / M₂`!
- **ZERO `IntervalIntegrable` hypotheses on `A_noisy`** — works for ANY arbitrary noisy measurement
  array `A_noisy : Rd d → ℝ → ℝ → ℂ` with pointwise error `≤ δ` at the discrete sensor grid!
- **EXPLICIT `O(log(1 / δ))` ANGULAR SAMPLE COMPLEXITY** — total detector count per spatial
  frequency `M₁(δ) · M₂(δ) ≤ C_samp · log(1 / δ)`!
- **EXACT MANDACHE-OPTIMAL LOGARITHMIC `L²(ℝᵈ)` ERROR RATE**
  `‖ℛ_DFT(A_noisy) - η_L2‖_{L²(ℝᵈ)} ≤ C_DFT · (log(1 / δ))^{-(α / (2α + d))} → 0` for every
  dimension `d ≥ 3` and every arbitrarily strong `H^α` contrast `η ∈ L^∞(X) ∩ H^α(ℝᵈ)`!

## Architecture

1. **Discrete Root-of-Unity Orthogonality, Exact Poisson Aliasing & 1D/2D DFT Analytic
   Continuation (`Section 1`):**
   - `dftCoeff1D`, `dftExtrap1D`, `dftCoeff2D`, `dftExtrap2D`: pure finite-sum 1D & 2D DFT
     extrapolators on `φ_j = 2π j / M₁`, `θ_ℓ = 2π ℓ / M₂`.
   - `dft_orthogonality`: `(M⁻¹) ∑_{j=0}^{M-1} exp(2π i r j / M) = 1_{M ∣ r}`.
   - `hasSum_dftCoeff1D_aliasing`: exact Poisson aliasing series
     `dftCoeff1D M f m = ∑'_{r : M ∣ (r - m)} c_r(f)` for every `2π`-periodic entire function `f`.
   - `norm_dftExtrap1D_sub_le`: at the oversampling grid `M = 3 N + 1`, proves the explicit
     finite-sample error law
     `‖dftExtrap1D (3 N + 1) N g z - f z‖ ≤ (2 N + 1) δ e^{N H₀} + 6 M · 2^{-N}`
     with ZERO integrability assumptions on `g`!
   - `dftExtrap2D_eq_iterated` & `norm_dftExtrap2D_sub_le`: unconditional finite-sum factorization
     and 2D noisy discrete-grid analytic continuation error law.

2. **Finite-Sample 2D DFT Real-Sphere `L²(ℝᵈ)` Reconstruction & `O(log(1/δ))` Sample Complexity
   (`Section 2`):**
   - `dftRealSphereFourierEstND`, `dftRealSphereClosedFormReconND`, `dftGrid1ND`, `dftGrid2ND`,
     `dftSampleComplexityConstND`, `dftReconLogConstND`.
   - `dftRealSphere_angular_sample_complexity_le`: proves total sensor count
     `((dftGrid1ND R k δ * dftGrid2ND R k δ : ℕ) : ℝ) ≤ dftSampleComplexityConstND R k * log(1/δ)`.
   - `norm_dftRealSphereFourierEstND_sub_fourier_le`, `dftRealSphereClosedFormReconND_log_rate`,
     and `dftRealSphereClosedFormReconND_tendsto_zero`: proves the Mandache-optimal
     `O((log(1/δ))^{-(α / (2α + d))})` reconstruction rate from ONLY `O(log(1/δ))` discrete real
     `S^{d-1}` detector samples across all `d ≥ 3`!

3. **Finite-Sample Constructive Nonlinear Diffraction Tomography Capstone (`Section 3`):**
   - `discrete_dft_realSphere_nonlinear_tomography_capstone_ND`: unifies (1) finite-sample 2D DFT
     closed-form `L²(ℝᵈ)` reconstruction at `O((log(1/δ))^{-α/(2α+d)})` with `O(log(1/δ))` sensor
     angles, (2) zero-noise convergence, (3) limited-aperture real-patch stability (Step 14),
     (4) sub-Born doubly-exponential Gauss–Newton refinement & `O(δ)` noisy floor (Step 13), and
     (5) sharp Mandache no-Hölder optimality lower bound (Step 8).
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND

open MeasureTheory
open scoped Real Topology FourierTransform ComplexOrder BigOperators
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.InverseBornSeries

/-!
## Section 1: Discrete Root-of-Unity Orthogonality, Poisson Aliasing & 1D/2D DFT Extrapolation
-/

/-- Uniform angular sample node `x_j = 2π j / M_grid` on `[0, 2π)`. -/
noncomputable def dftNode (M_grid j : ℕ) : ℝ :=
  2 * Real.pi * (j : ℝ) / (M_grid : ℝ)

/-- Pure finite-sum 1D Discrete Fourier Transform coefficient on `M_grid` uniform nodes
`M_grid⁻¹ ∑_{j=0}^{M_grid - 1} g(2π j / M_grid) · e^{-i m (2π j / M_grid)}`. -/
noncomputable def dftCoeff1D (M_grid : ℕ) (g : ℝ → ℂ) (m : ℤ) : ℂ :=
  (M_grid : ℂ)⁻¹ * ∑ j ∈ Finset.range M_grid,
    g (dftNode M_grid j) * Complex.exp (-Complex.I * (m : ℂ) * ((dftNode M_grid j : ℝ) : ℂ))

/-- Pure finite-sum 1D DFT analytic-continuation extrapolator
`∑_{|m| ≤ N} dftCoeff1D M_grid g m · e^{i m z}`. -/
noncomputable def dftExtrap1D (M_grid N : ℕ) (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    dftCoeff1D M_grid g m * Complex.exp (Complex.I * (m : ℂ) * z)

/-- Pure finite-sum 2D Discrete Fourier Transform coefficient on an `M₁ × M₂` spherical grid. -/
noncomputable def dftCoeff2D (M₁ M₂ : ℕ) (G : ℝ → ℝ → ℂ) (m n : ℤ) : ℂ :=
  dftCoeff1D M₁ (fun φ => dftCoeff1D M₂ (fun θ => G φ θ) n) m

/-- Pure finite-sum 2D DFT analytic-continuation extrapolator
`∑_{|m| ≤ N₁} ∑_{|n| ≤ N₂} dftCoeff2D M₁ M₂ G m n · e^{i m φ₀} · e^{i n θ₀}`. -/
noncomputable def dftExtrap2D (M₁ M₂ N₁ N₂ : ℕ) (G : ℝ → ℝ → ℂ) (φ₀ θ₀ : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ),
    ∑ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ),
      dftCoeff2D M₁ M₂ G m n *
        Complex.exp (Complex.I * (m : ℂ) * φ₀) * Complex.exp (Complex.I * (n : ℂ) * θ₀)

/-- **Discrete Root-of-Unity Orthogonality:**
for every `M_grid > 0` and `r : ℤ`,
`M_grid⁻¹ ∑_{j=0}^{M_grid - 1} exp(i r · 2π j / M_grid) = if (M_grid : ℤ) ∣ r then 1 else 0`. -/
theorem dft_orthogonality {M_grid : ℕ} (hM : 0 < M_grid) (r : ℤ) :
    (M_grid : ℂ)⁻¹ * ∑ j ∈ Finset.range M_grid,
      Complex.exp (Complex.I * (r : ℂ) * ((dftNode M_grid j : ℝ) : ℂ)) =
    if (M_grid : ℤ) ∣ r then 1 else 0 := by
  have hM_ne : (M_grid : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let ω : ℂ := Complex.exp (Complex.I * (r : ℂ) * (((2 * Real.pi / (M_grid : ℝ) : ℝ) : ℂ)))
  have hpow : ∀ j : ℕ, ω ^ j =
      Complex.exp (Complex.I * (r : ℂ) * ((dftNode M_grid j : ℝ) : ℂ)) := fun j => by
    dsimp only [ω, dftNode]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum_eq : ∑ j ∈ Finset.range M_grid,
      Complex.exp (Complex.I * (r : ℂ) * ((dftNode M_grid j : ℝ) : ℂ)) =
      ∑ j ∈ Finset.range M_grid, ω ^ j :=
    Finset.sum_congr rfl fun j _ => (hpow j).symm
  rw [hsum_eq]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hω1 : ω = 1 := by
      dsimp only [ω]
      have hexp : Complex.I * (((M_grid : ℤ) * q : ℤ) : ℂ) *
          (((2 * Real.pi / (M_grid : ℝ) : ℝ) : ℂ)) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hM_ne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    simp only [hω1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hM_ne
  · have hω_ne : ω ≠ 1 := by
      intro hω1
      rcases Complex.exp_eq_one_iff.mp hω1 with ⟨q, hq⟩
      have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
        exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
      have hrew : Complex.I * (r : ℂ) * (((2 * Real.pi / (M_grid : ℝ) : ℝ) : ℂ)) =
          ((r : ℂ) / (M_grid : ℂ)) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hrew] at hq
      have hdiv : (r : ℂ) / (M_grid : ℂ) = (q : ℂ) := mul_right_cancel₀ h2piI_ne hq
      have hrc : (r : ℂ) = (((M_grid : ℤ) * q : ℤ) : ℂ) := by
        have h1 : (r : ℂ) = (q : ℂ) * (M_grid : ℂ) := (div_eq_iff hM_ne).mp hdiv
        rw [h1]
        push_cast
        ring
      have hr : r = (M_grid : ℤ) * q := Int.cast_injective hrc
      exact hdvd ⟨q, hr⟩
    have hωM : ω ^ M_grid = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have hexp : (M_grid : ℂ) * (Complex.I * (r : ℂ) *
          (((2 * Real.pi / (M_grid : ℝ) : ℝ) : ℂ))) =
          (r : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hM_ne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hω_ne M_grid, hωM, sub_self, zero_div, mul_zero]

/-- **Exact Poisson Aliasing Formula for 1D DFT Coefficients:**
for every `2π`-periodic entire function `f : ℂ → ℂ` bounded on `|Im z| ≤ H` (`0 < H`) and every
grid size `M_grid > 0`,
$$\mathrm{dftCoeff1D}(M_{\mathrm{grid}}, f|_{\mathbb{R}}, m)
  = \sum_{\substack{r \in \mathbb{Z} \\ M_{\mathrm{grid}} \mid (r - m)}} c_r(f|_{\mathbb{R}}).$$ -/
theorem hasSum_dftCoeff1D_aliasing {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ z : ℂ, f (z + ((2 * Real.pi : ℝ) : ℂ)) = f z)
    {H M : ℝ} (hH : 0 < H) (hM : 0 ≤ M) (hstrip : ∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ M)
    {M_grid : ℕ} (hMg : 0 < M_grid) (m : ℤ) :
    HasSum
      (fun r : ℤ => if (M_grid : ℤ) ∣ (r - m) then
        realFourierCoeff1D (fun x : ℝ => f (x : ℂ)) r else 0)
      (dftCoeff1D M_grid (fun x : ℝ => f (x : ℂ)) m) := by
  have hj_sum : ∀ j ∈ Finset.range M_grid,
      HasSum (fun r : ℤ =>
        realFourierCoeff1D (fun x : ℝ => f (x : ℂ)) r *
          Complex.exp (Complex.I * (r : ℂ) * ((dftNode M_grid j : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (m : ℂ) * ((dftNode M_grid j : ℝ) : ℂ)))
        (f ((dftNode M_grid j : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (m : ℂ) * ((dftNode M_grid j : ℝ) : ℂ))) := fun j _ => by
    have h0 := hasSum_fourier_complex_of_periodic_entire hf hper hH hM hstrip
      (z := ((dftNode M_grid j : ℝ) : ℂ)) (by rw [Complex.ofReal_im, abs_zero]; exact hH)
    exact h0.mul_right _
  have htot := (hasSum_sum hj_sum).mul_left (M_grid : ℂ)⁻¹
  refine htot.congr_fun fun r => ?_
  have hfact : (M_grid : ℂ)⁻¹ * ∑ j ∈ Finset.range M_grid,
      realFourierCoeff1D (fun x : ℝ => f (x : ℂ)) r *
        Complex.exp (Complex.I * (r : ℂ) * ((dftNode M_grid j : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * ((dftNode M_grid j : ℝ) : ℂ)) =
      realFourierCoeff1D (fun x : ℝ => f (x : ℂ)) r *
        ((M_grid : ℂ)⁻¹ * ∑ j ∈ Finset.range M_grid,
          Complex.exp (Complex.I * ((r - m : ℤ) : ℂ) * ((dftNode M_grid j : ℝ) : ℂ))) := by
    have hterm : ∀ j ∈ Finset.range M_grid,
        realFourierCoeff1D (fun x : ℝ => f (x : ℂ)) r *
          Complex.exp (Complex.I * (r : ℂ) * ((dftNode M_grid j : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (m : ℂ) * ((dftNode M_grid j : ℝ) : ℂ)) =
        realFourierCoeff1D (fun x : ℝ => f (x : ℂ)) r *
          Complex.exp (Complex.I * ((r - m : ℤ) : ℂ) * ((dftNode M_grid j : ℝ) : ℂ)) := by
      intro j _
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  rw [hfact, dft_orthogonality hMg (r - m)]
  split_ifs <;> simp

private theorem summable_int_rpow_natAbs_dft {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℤ => r ^ m.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_geometric_of_lt_one hr0 hr1
  · simpa [Int.natAbs_neg] using summable_geometric_of_lt_one hr0 hr1

private theorem tsum_int_tail_geom_le_dft {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑' m : ℤ, if m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℝ) else r ^ m.natAbs) ≤
      2 * r ^ (K + 1) / (1 - r) := by
  let g : ℤ → ℝ := fun m => if m ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then 0 else r ^ m.natAbs
  have hpos_sum : HasSum (fun n : ℕ => g (n : ℤ)) (r ^ (K + 1) * (1 - r)⁻¹) := by
    have hgeom : HasSum (fun k : ℕ => g ((k + (K + 1) : ℕ) : ℤ)) (r ^ (K + 1) * (1 - r)⁻¹) := by
      have heq : (fun k : ℕ => g ((k + (K + 1) : ℕ) : ℤ)) = fun k : ℕ => r ^ (K + 1) * r ^ k := by
        ext k
        dsimp only [g]
        have hnot : ((k + (K + 1) : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
          simp only [Finset.mem_Icc, not_and, not_le]
          intro _; omega
        simp only [hnot, ↓reduceIte, Int.natAbs_natCast, pow_add]
        ring
      rw [heq]
      exact (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ (K + 1))
    have hfin : ∑ i ∈ Finset.range (K + 1), g (i : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      dsimp only [g]
      have hmem : (i : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
        simp only [Finset.mem_Icc]; have := Finset.mem_range.mp hi; omega
      simp only [hmem, ↓reduceIte]
    have hgeom' : HasSum (fun k : ℕ => g ((k + (K + 1) : ℕ) : ℤ))
        (r ^ (K + 1) * (1 - r)⁻¹ - ∑ i ∈ Finset.range (K + 1), g (i : ℤ)) := by
      rw [hfin, sub_zero]; exact hgeom
    exact (hasSum_nat_add_iff' (K + 1) (f := fun n : ℕ => g (n : ℤ))).mp hgeom'
  have hneg_sum : HasSum (fun n : ℕ => g (-((n : ℤ) + 1))) (r ^ (K + 1) * (1 - r)⁻¹) := by
    have hgeom : HasSum (fun k : ℕ => g (-(((k + K : ℕ) : ℤ) + 1)))
        (r ^ (K + 1) * (1 - r)⁻¹) := by
      have heq : (fun k : ℕ => g (-(((k + K : ℕ) : ℤ) + 1))) =
          fun k : ℕ => r ^ (K + 1) * r ^ k := by
        ext k
        dsimp only [g]
        have hnot : -(((k + K : ℕ) : ℤ) + 1) ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
          simp only [Finset.mem_Icc, not_and, not_le]; omega
        simp only [hnot, ↓reduceIte]
        have hna : (-(((k + K : ℕ) : ℤ) + 1)).natAbs = (K + 1) + k := by omega
        rw [hna, pow_add]
      rw [heq]
      exact (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ (K + 1))
    have hfin : ∑ i ∈ Finset.range K, g (-((i : ℤ) + 1)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      dsimp only [g]
      have hmem : -((i : ℤ) + 1) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
        simp only [Finset.mem_Icc]; have := Finset.mem_range.mp hi; omega
      simp only [hmem, ↓reduceIte]
    have hgeom' : HasSum (fun k : ℕ => g (-(((k + K : ℕ) : ℤ) + 1)))
        (r ^ (K + 1) * (1 - r)⁻¹ - ∑ i ∈ Finset.range K, g (-((i : ℤ) + 1))) := by
      rw [hfin, sub_zero]; exact hgeom
    exact (hasSum_nat_add_iff' K (f := fun n : ℕ => g (-((n : ℤ) + 1)))).mp hgeom'
  let s : Set ℤ := {m : ℤ | 0 ≤ m}
  let e₁ : ℕ ≃ s :=
    { toFun := fun n => ⟨(n : ℤ), Int.natCast_nonneg n⟩
      invFun := fun x => x.1.toNat
      left_inv := fun n => by simp
      right_inv := fun x => Subtype.ext (Int.toNat_of_nonneg x.2) }
  let e₂ : ℕ ≃ (sᶜ : Set ℤ) :=
    { toFun := fun n => ⟨-((n : ℤ) + 1), by change ¬(0 ≤ -((n : ℤ) + 1)); omega⟩
      invFun := fun x => (-x.1 - 1).toNat
      left_inv := fun n => by dsimp only; omega
      right_inv := fun x => by
        apply Subtype.ext; have hx : ¬(0 ≤ x.1) := x.2; dsimp only; omega }
  have hs_pos : HasSum (g ∘ (↑) : s → ℝ) (r ^ (K + 1) * (1 - r)⁻¹) :=
    (e₁.hasSum_iff).mp hpos_sum
  have hs_neg : HasSum (g ∘ (↑) : (sᶜ : Set ℤ) → ℝ) (r ^ (K + 1) * (1 - r)⁻¹) :=
    (e₂.hasSum_iff).mp hneg_sum
  have htot : HasSum g (r ^ (K + 1) * (1 - r)⁻¹ + r ^ (K + 1) * (1 - r)⁻¹) :=
    hs_pos.add_compl hs_neg
  rw [htot.tsum_eq]
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have heq : r ^ (K + 1) * (1 - r)⁻¹ + r ^ (K + 1) * (1 - r)⁻¹ = 2 * r ^ (K + 1) / (1 - r) := by
    field_simp [h1mr.ne']; ring
  exact heq.le

private theorem tsum_int_tail_half_le (K : ℕ) :
    (∑' r : ℤ, if r ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℝ) else (1 / 2 : ℝ) ^ r.natAbs) ≤
      2 * (1 / 2 : ℝ) ^ K := by
  have h := tsum_int_tail_geom_le_dft (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) K
  have hsimp : 2 * (1 / 2 : ℝ) ^ (K + 1) / (1 - (1 / 2 : ℝ)) = 2 * (1 / 2 : ℝ) ^ K := by
    rw [pow_succ]; ring
  rwa [hsimp] at h

private theorem two_mul_add_one_le_two_pow_dft (N : ℕ) :
    2 * (N : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ N := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast [pow_succ]
    linarith

private theorem two_mul_add_one_mul_three_pow_le_dft (N : ℕ) :
    (2 * (N : ℝ) + 1) * Real.exp ((N : ℝ) * Real.log 3) ≤ 2 * (2 : ℝ) ^ (3 * N) := by
  have h3 : Real.exp ((N : ℝ) * Real.log 3) = (3 : ℝ) ^ N := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  rw [h3]
  have h3le4 : (3 : ℝ) ^ N ≤ (4 : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
  have h4eq : (4 : ℝ) ^ N = (2 : ℝ) ^ (2 * N) := by rw [pow_mul]; norm_num
  calc (2 * (N : ℝ) + 1) * (3 : ℝ) ^ N
      ≤ (2 * (2 : ℝ) ^ N) * (4 : ℝ) ^ N :=
        mul_le_mul (two_mul_add_one_le_two_pow_dft N) h3le4 (by positivity) (by positivity)
    _ = 2 * ((2 : ℝ) ^ N * (2 : ℝ) ^ (2 * N)) := by rw [h4eq]; ring
    _ = 2 * (2 : ℝ) ^ (3 * N) := by rw [← pow_add, show N + 2 * N = 3 * N by omega]

private theorem log_three_le_two_dft : Real.log 3 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [Real.add_one_le_exp (2 : ℝ)]

private theorem one_half_pow_le_exp_neg_half_dft (N : ℕ) :
    (1 / 2 : ℝ) ^ N ≤ Real.exp (-((N : ℝ) / 2)) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have heq : (1 / 2 : ℝ) ^ N = Real.exp (-((N : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ← inv_pow, ← one_div]
  rw [heq]
  exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) N])

/-- **1D Finite-Sample DFT Noisy Analytic-Continuation Error Law (ZERO Integrability Required!):**
for any `2π`-periodic entire `f : ℂ → ℂ` bounded by `M` on `|Im z| ≤ H₀ + log 2` (`0 ≤ H₀`), and
ANY arbitrary function `g : ℝ → ℂ` with pointwise error
`‖g (2π j / (3 N + 1)) - f (2π j / (3 N + 1))‖ ≤ δ` on the `3 N + 1` grid nodes `0 ≤ j < 3 N + 1`:
$$\|\mathrm{dftExtrap1D}(3 N + 1, N, g, z) - f(z)\|
  \le (2 N + 1) \delta e^{N H_0} + 6 M \cdot 2^{-N}$$
at every complex point `z ∈ ℂ` with `|Im z| ≤ H₀`! -/
theorem norm_dftExtrap1D_sub_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hper : ∀ z : ℂ, f (z + ((2 * Real.pi : ℝ) : ℂ)) = f z)
    {H₀ M δ : ℝ} (hH₀ : 0 ≤ H₀) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hstrip : ∀ z : ℂ, |z.im| ≤ H₀ + Real.log 2 → ‖f z‖ ≤ M)
    {g : ℝ → ℂ} (N : ℕ)
    (hnoise : ∀ j ∈ Finset.range (3 * N + 1),
      ‖g (dftNode (3 * N + 1) j) - f ((dftNode (3 * N + 1) j : ℝ) : ℂ)‖ ≤ δ)
    {z : ℂ} (hz : |z.im| ≤ H₀) :
    ‖dftExtrap1D (3 * N + 1) N g z - f z‖ ≤
      (2 * (N : ℝ) + 1) * δ * Real.exp ((N : ℝ) * H₀) + 6 * M * (1 / 2 : ℝ) ^ N := by
  let M_grid : ℕ := 3 * N + 1
  have hMg : 0 < M_grid := Nat.succ_pos _
  let fR : ℝ → ℂ := fun x => f (x : ℂ)
  let I_N : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hcard : (I_N.card : ℝ) = 2 * (N : ℝ) + 1 := by
    have hc : I_N.card = 2 * N + 1 := by dsimp only [I_N]; rw [Int.card_Icc]; omega
    exact_mod_cast hc
  have hexp_m : ∀ m ∈ I_N, ‖Complex.exp (Complex.I * (m : ℂ) * z)‖ ≤ Real.exp ((N : ℝ) * H₀) := by
    intro m hm
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (Complex.I * (m : ℂ) * z).re = -(m : ℝ) * z.im := by simp [mul_assoc]
    rw [hre]
    have hm_le : |(m : ℝ)| ≤ (N : ℝ) := by
      have hm' := Finset.mem_Icc.mp hm
      rw [abs_le]
      exact ⟨by exact_mod_cast hm'.1, by exact_mod_cast hm'.2⟩
    calc -(m : ℝ) * z.im ≤ |-(m : ℝ) * z.im| := le_abs_self _
      _ = |(m : ℝ)| * |z.im| := by rw [abs_mul, abs_neg]
      _ ≤ (N : ℝ) * H₀ := mul_le_mul hm_le hz (abs_nonneg _) (Nat.cast_nonneg N)
  -- Part A: finite-sample noise propagation `≤ (2 N + 1) δ exp(N H₀)`.
  have hnoise_sum : ‖dftExtrap1D M_grid N g z - dftExtrap1D M_grid N fR z‖ ≤
      (2 * (N : ℝ) + 1) * δ * Real.exp ((N : ℝ) * H₀) := by
    unfold dftExtrap1D
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ m ∈ I_N,
        ‖dftCoeff1D M_grid g m * Complex.exp (Complex.I * (m : ℂ) * z) -
          dftCoeff1D M_grid fR m * Complex.exp (Complex.I * (m : ℂ) * z)‖ ≤
          δ * Real.exp ((N : ℝ) * H₀) := by
      intro m hm
      rw [← sub_mul, norm_mul]
      have hcoeff : ‖dftCoeff1D M_grid g m - dftCoeff1D M_grid fR m‖ ≤ δ := by
        unfold dftCoeff1D
        rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
        have hsum_le : ‖∑ j ∈ Finset.range M_grid,
            (g (dftNode M_grid j) *
                Complex.exp (-Complex.I * (m : ℂ) * ((dftNode M_grid j : ℝ) : ℂ)) -
              fR (dftNode M_grid j) *
                Complex.exp (-Complex.I * (m : ℂ) * ((dftNode M_grid j : ℝ) : ℂ)))‖ ≤
            (M_grid : ℝ) * δ := by
          calc ‖∑ j ∈ Finset.range M_grid, _‖
              ≤ ∑ j ∈ Finset.range M_grid, ‖(g (dftNode M_grid j) - fR (dftNode M_grid j)) *
                  Complex.exp (-Complex.I * (m : ℂ) * ((dftNode M_grid j : ℝ) : ℂ))‖ := by
                refine (norm_sum_le _ _).trans_eq ?_
                refine Finset.sum_congr rfl fun j _ => by rw [sub_mul]
            _ ≤ ∑ _j ∈ Finset.range M_grid, δ := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [norm_mul, Complex.norm_exp]
                have hre : (-Complex.I * (m : ℂ) * ((dftNode M_grid j : ℝ) : ℂ)).re = 0 := by
                  simp [mul_assoc]
                rw [hre, Real.exp_zero, mul_one]
                exact hnoise j hj
            _ = (M_grid : ℝ) * δ := by simp [nsmul_eq_mul]
        calc (M_grid : ℝ)⁻¹ * ‖∑ j ∈ Finset.range M_grid, _‖
            ≤ (M_grid : ℝ)⁻¹ * ((M_grid : ℝ) * δ) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = δ := by
              have hMg_ne : (M_grid : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMg.ne'
              field_simp [hMg_ne]
      exact mul_le_mul hcoeff (hexp_m m hm) (norm_nonneg _) hδ
    calc ‖∑ m ∈ I_N, (dftCoeff1D M_grid g m * Complex.exp (Complex.I * (m : ℂ) * z) -
          dftCoeff1D M_grid fR m * Complex.exp (Complex.I * (m : ℂ) * z))‖
        ≤ ∑ m ∈ I_N, ‖dftCoeff1D M_grid g m * Complex.exp (Complex.I * (m : ℂ) * z) -
          dftCoeff1D M_grid fR m * Complex.exp (Complex.I * (m : ℂ) * z)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ I_N, (δ * Real.exp ((N : ℝ) * H₀)) := Finset.sum_le_sum hterm
      _ = (I_N.card : ℝ) * (δ * Real.exp ((N : ℝ) * H₀)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (N : ℝ) + 1) * δ * Real.exp ((N : ℝ) * H₀) := by rw [hcard]; ring
  -- Part B: exact Poisson aliasing bound `≤ 4 * M * (1 / 2) ^ N`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH_pos : 0 < H₀ + Real.log 2 := by linarith
  have halias_sum : ‖dftExtrap1D M_grid N fR z - truncFourierExtrap1D N fR z‖ ≤
      4 * M * (1 / 2 : ℝ) ^ N := by
    unfold dftExtrap1D truncFourierExtrap1D
    rw [← Finset.sum_sub_distrib]
    let I_2N : Finset ℤ := Finset.Icc (-(2 * N : ℤ)) (2 * N : ℤ)
    have hmode : ∀ m ∈ I_N,
        ‖(dftCoeff1D M_grid fR m - realFourierCoeff1D fR m) *
          Complex.exp (Complex.I * (m : ℂ) * z)‖ ≤ 2 * M * (1 / 2 : ℝ) ^ (2 * N) := by
      intro m hm
      have hm_le : |(m : ℤ)| ≤ (N : ℤ) := by
        have hm' := Finset.mem_Icc.mp hm
        exact abs_le.mpr hm'
      have halias := hasSum_dftCoeff1D_aliasing hf hper hH_pos hM hstrip hMg m
      have hself : HasSum (fun r : ℤ => if r = m then realFourierCoeff1D fR m else 0)
          (realFourierCoeff1D fR m) := hasSum_ite_eq m (realFourierCoeff1D fR m)
      let aliasTerm : ℤ → ℂ := fun r =>
        if (M_grid : ℤ) ∣ (r - m) ∧ r ≠ m then realFourierCoeff1D fR r else 0
      have halias_sub : HasSum aliasTerm (dftCoeff1D M_grid fR m - realFourierCoeff1D fR m) := by
        have hsub := halias.sub hself
        refine hsub.congr_fun fun r => ?_
        dsimp only [aliasTerm, fR]
        by_cases hrm : r = m
        · subst hrm
          simp
        · by_cases hd : (M_grid : ℤ) ∣ (r - m)
          · simp [hrm, hd]
          · simp [hrm, hd]
      have hbound_r : ∀ r : ℤ, ‖aliasTerm r * Complex.exp (Complex.I * (m : ℂ) * z)‖ ≤
          M * (if r ∈ I_2N then (0 : ℝ) else (1 / 2 : ℝ) ^ r.natAbs) := fun r => by
        dsimp only [aliasTerm]
        by_cases hcond : (M_grid : ℤ) ∣ (r - m) ∧ r ≠ m
        · have hr_not : r ∉ I_2N := by
            intro hr_in
            have hr_le : |r| ≤ (2 * N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hr_in)
            have hdiff_ne : r - m ≠ 0 := sub_ne_zero.mpr hcond.2
            have hdiff_ge : (M_grid : ℤ) ≤ |r - m| := by
              rcases hcond.1 with ⟨q, hq⟩
              have hq0 : q ≠ 0 := by intro h0; subst h0; rw [mul_zero] at hq; exact hdiff_ne hq
              have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
              calc (M_grid : ℤ) = (M_grid : ℤ) * 1 := by ring
                _ ≤ (M_grid : ℤ) * |q| := mul_le_mul_of_nonneg_left hq1 (Int.natCast_nonneg _)
                _ = |(M_grid : ℤ) * q| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
                _ = |r - m| := by rw [hq]
            have hdiff_le : |r - m| ≤ |r| + |m| := abs_sub r m
            dsimp only [M_grid] at hdiff_ge
            omega
          have hr_geN : (N : ℝ) ≤ |(r : ℝ)| := by
            have hr_gt : (2 * N : ℤ) < |r| := by
              by_contra hle
              exact hr_not (Finset.mem_Icc.mpr (abs_le.mp (not_lt.mp hle)))
            have h1 : (N : ℤ) ≤ |r| := by omega
            exact_mod_cast h1
          have hite1 : (if (M_grid : ℤ) ∣ r - m ∧ r ≠ m then realFourierCoeff1D fR r else 0) =
              realFourierCoeff1D fR r := by split_ifs; rfl
          have hite2 : (if r ∈ I_2N then (0 : ℝ) else (1 / 2 : ℝ) ^ r.natAbs) =
              (1 / 2 : ℝ) ^ r.natAbs := by split_ifs; rfl
          rw [hite1, hite2]
          rw [norm_mul]
          have hc := norm_realFourierCoeff1D_le_of_strip hf hper hH_pos.le hM hstrip r
          have hhalf : Real.exp (-|(r : ℝ)| * Real.log 2) = (1 / 2 : ℝ) ^ r.natAbs := by
            have habs : |(r : ℝ)| = (r.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            rw [habs, neg_mul, Real.exp_neg, Real.exp_nat_mul,
              Real.exp_log (by norm_num : (0 : ℝ) < 2), ← inv_pow, ← one_div]
          have hexp_cancel : Real.exp (-|(r : ℝ)| * (H₀ + Real.log 2)) * Real.exp ((N : ℝ) * H₀) ≤
              (1 / 2 : ℝ) ^ r.natAbs := by
            rw [← Real.exp_add]
            have hle : -|(r : ℝ)| * (H₀ + Real.log 2) + (N : ℝ) * H₀ ≤
                -|(r : ℝ)| * Real.log 2 := by nlinarith
            exact (Real.exp_le_exp.mpr hle).trans_eq hhalf
          calc ‖realFourierCoeff1D fR r‖ * ‖Complex.exp (Complex.I * (m : ℂ) * z)‖
              ≤ (M * Real.exp (-|(r : ℝ)| * (H₀ + Real.log 2))) * Real.exp ((N : ℝ) * H₀) :=
                mul_le_mul hc (hexp_m m hm) (norm_nonneg _) (by positivity)
            _ = M * (Real.exp (-|(r : ℝ)| * (H₀ + Real.log 2)) * Real.exp ((N : ℝ) * H₀)) := by
                ring
            _ ≤ M * (1 / 2 : ℝ) ^ r.natAbs := mul_le_mul_of_nonneg_left hexp_cancel hM
        · simp only [hcond, ↓reduceIte, zero_mul, norm_zero]
          split_ifs <;> positivity
      have hdom_sum : Summable (fun r : ℤ =>
          M * (if r ∈ I_2N then (0 : ℝ) else (1 / 2 : ℝ) ^ r.natAbs)) := by
        refine (Summable.of_nonneg_of_le (fun r => by split_ifs <;> positivity) (fun r => by
          split_ifs
          · positivity
          · exact le_rfl)
          (summable_int_rpow_natAbs_dft (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))).mul_left M
      have hterm_norm_sum : Summable (fun r : ℤ =>
          ‖aliasTerm r * Complex.exp (Complex.I * (m : ℂ) * z)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound_r hdom_sum
      have hmul_sum := halias_sub.mul_right (Complex.exp (Complex.I * (m : ℂ) * z))
      have htail2N : (∑' r : ℤ, if r ∈ I_2N then (0 : ℝ) else (1 / 2 : ℝ) ^ r.natAbs) ≤
          2 * (1 / 2 : ℝ) ^ (2 * N) := by
        have hI2N : I_2N = Finset.Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ) := by
          dsimp only [I_2N]; push_cast; rfl
        rw [hI2N]
        exact tsum_int_tail_half_le (2 * N)
      rw [← hmul_sum.tsum_eq]
      calc ‖∑' r : ℤ, aliasTerm r * Complex.exp (Complex.I * (m : ℂ) * z)‖
          ≤ ∑' r : ℤ, ‖aliasTerm r * Complex.exp (Complex.I * (m : ℂ) * z)‖ :=
            norm_tsum_le_tsum_norm hterm_norm_sum
        _ ≤ ∑' r : ℤ, M * (if r ∈ I_2N then (0 : ℝ) else (1 / 2 : ℝ) ^ r.natAbs) :=
            hterm_norm_sum.tsum_le_tsum hbound_r hdom_sum
        _ = M * ∑' r : ℤ, (if r ∈ I_2N then (0 : ℝ) else (1 / 2 : ℝ) ^ r.natAbs) := tsum_mul_left
        _ ≤ M * (2 * (1 / 2 : ℝ) ^ (2 * N)) := mul_le_mul_of_nonneg_left htail2N hM
        _ = 2 * M * (1 / 2 : ℝ) ^ (2 * N) := by ring
    have hcard_mul : (2 * (N : ℝ) + 1) * (1 / 2 : ℝ) ^ (2 * N) ≤ 2 * (1 / 2 : ℝ) ^ N := by
      have h2N : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (2 * N) = (1 / 2 : ℝ) ^ N := by
        rw [show 2 * N = N + N by omega, pow_add, ← mul_assoc, ← mul_pow]
        norm_num
      calc (2 * (N : ℝ) + 1) * (1 / 2 : ℝ) ^ (2 * N)
          ≤ (2 * (2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ (2 * N) := by
            gcongr; exact two_mul_add_one_le_two_pow_dft N
        _ = 2 * ((2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (2 * N)) := by ring
        _ = 2 * (1 / 2 : ℝ) ^ N := by rw [h2N]
    calc ‖∑ m ∈ I_N, (dftCoeff1D M_grid fR m * Complex.exp (Complex.I * (m : ℂ) * z) -
          realFourierCoeff1D fR m * Complex.exp (Complex.I * (m : ℂ) * z))‖
        ≤ ∑ m ∈ I_N, ‖(dftCoeff1D M_grid fR m - realFourierCoeff1D fR m) *
          Complex.exp (Complex.I * (m : ℂ) * z)‖ := by
          refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun m _ => by rw [sub_mul]
      _ ≤ ∑ _m ∈ I_N, (2 * M * (1 / 2 : ℝ) ^ (2 * N)) := Finset.sum_le_sum hmode
      _ = (2 * (N : ℝ) + 1) * (2 * M * (1 / 2 : ℝ) ^ (2 * N)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = 2 * M * ((2 * (N : ℝ) + 1) * (1 / 2 : ℝ) ^ (2 * N)) := by ring
      _ ≤ 2 * M * (2 * (1 / 2 : ℝ) ^ N) := mul_le_mul_of_nonneg_left hcard_mul (by positivity)
      _ = 4 * M * (1 / 2 : ℝ) ^ N := by ring
  -- Part C: continuous Fourier truncation tail `≤ 2 * M * (1 / 2) ^ N` (Step 15 at `δ = 0`).
  have htrunc_le : ‖truncFourierExtrap1D N fR z - f z‖ ≤ 2 * M * (1 / 2 : ℝ) ^ N := by
    have hfR_int : IntervalIntegrable fR volume 0 (2 * Real.pi) :=
      (hf.continuous.comp Complex.continuous_ofReal).intervalIntegrable _ _
    have h0 := norm_truncFourierExtrap1D_sub_le hf hper hH₀ hM le_rfl hstrip hfR_int
      (fun x _ => by simp [fR]) N hz
    simpa only [mul_zero, zero_mul, zero_add] using h0
  calc ‖dftExtrap1D M_grid N g z - f z‖
      = ‖(dftExtrap1D M_grid N g z - dftExtrap1D M_grid N fR z) +
          (dftExtrap1D M_grid N fR z - truncFourierExtrap1D N fR z) +
          (truncFourierExtrap1D N fR z - f z)‖ := by ring_nf
    _ ≤ ‖dftExtrap1D M_grid N g z - dftExtrap1D M_grid N fR z‖ +
          ‖dftExtrap1D M_grid N fR z - truncFourierExtrap1D N fR z‖ +
          ‖truncFourierExtrap1D N fR z - f z‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2 * (N : ℝ) + 1) * δ * Real.exp ((N : ℝ) * H₀) +
          4 * M * (1 / 2 : ℝ) ^ N + 2 * M * (1 / 2 : ℝ) ^ N :=
        add_le_add (add_le_add hnoise_sum halias_sum) htrunc_le
    _ = (2 * (N : ℝ) + 1) * δ * Real.exp ((N : ℝ) * H₀) + 6 * M * (1 / 2 : ℝ) ^ N := by ring

/-- **Unconditional Finite-Sum Factorization of the 2D DFT Extrapolator:**
holds for EVERY function `G : ℝ → ℝ → ℂ` with ZERO integrability or measurability assumptions! -/
theorem dftExtrap2D_eq_iterated (M₁ M₂ N₁ N₂ : ℕ) (G : ℝ → ℝ → ℂ) (φ₀ θ₀ : ℂ) :
    dftExtrap2D M₁ M₂ N₁ N₂ G φ₀ θ₀ =
      dftExtrap1D M₁ N₁ (fun φ => dftExtrap1D M₂ N₂ (fun θ => G φ θ) θ₀) φ₀ := by
  unfold dftExtrap2D dftExtrap1D dftCoeff2D dftCoeff1D
  refine Finset.sum_congr rfl fun m _ => ?_
  have hinner : ∀ j ∈ Finset.range M₁,
      (∑ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ),
          ((M₂ : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range M₂,
            G (dftNode M₁ j) (dftNode M₂ ℓ) *
              Complex.exp (-Complex.I * (n : ℂ) * ((dftNode M₂ ℓ : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (n : ℂ) * θ₀)) *
        Complex.exp (-Complex.I * (m : ℂ) * ((dftNode M₁ j : ℝ) : ℂ)) =
      ∑ n ∈ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ),
        (((M₂ : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range M₂,
          G (dftNode M₁ j) (dftNode M₂ ℓ) *
            Complex.exp (-Complex.I * (n : ℂ) * ((dftNode M₂ ℓ : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * (m : ℂ) * ((dftNode M₁ j : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (n : ℂ) * θ₀) := fun j _ => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_mul]
  ring

/-- **2D Finite-Sample DFT Noisy Analytic-Continuation Error Law (ZERO Integrability Required!):**
using ONLY the `(3 N₁ + 1) × (3 N₂ + 1)` discrete grid evaluations of `G`,
$$\|\mathrm{dftExtrap2D}(3 N_1+1, 3 N_2+1, N_1, N_2, G, \varphi_0, \theta_0)
  - F(\varphi_0, \theta_0)\|
  \le (2 N_1 + 1) \bigl((2 N_2 + 1) \delta e^{N_2 H_2} + 6 M \cdot 2^{-N_2}\bigr) e^{N_1 H_1}
    + 6 M \cdot 2^{-N_1}.$$ -/
theorem norm_dftExtrap2D_sub_le {F : ℂ → ℂ → ℂ}
    (hF₁ : ∀ θ : ℂ, Differentiable ℂ (fun φ => F φ θ))
    (hF₂ : ∀ φ : ℂ, Differentiable ℂ (fun θ => F φ θ))
    (hper₁ : ∀ φ θ : ℂ, F (φ + ((2 * Real.pi : ℝ) : ℂ)) θ = F φ θ)
    (hper₂ : ∀ φ θ : ℂ, F φ (θ + ((2 * Real.pi : ℝ) : ℂ)) = F φ θ)
    {H₁ H₂ M δ : ℝ} (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hstrip : ∀ φ θ : ℂ, |φ.im| ≤ H₁ + Real.log 2 → |θ.im| ≤ H₂ + Real.log 2 → ‖F φ θ‖ ≤ M)
    {G : ℝ → ℝ → ℂ} (N₁ N₂ : ℕ)
    (hnoise : ∀ j ∈ Finset.range (3 * N₁ + 1), ∀ ℓ ∈ Finset.range (3 * N₂ + 1),
      ‖G (dftNode (3 * N₁ + 1) j) (dftNode (3 * N₂ + 1) ℓ) -
        F ((dftNode (3 * N₁ + 1) j : ℝ) : ℂ) ((dftNode (3 * N₂ + 1) ℓ : ℝ) : ℂ)‖ ≤ δ)
    {φ₀ θ₀ : ℂ} (hφ₀ : |φ₀.im| ≤ H₁) (hθ₀ : |θ₀.im| ≤ H₂) :
    ‖dftExtrap2D (3 * N₁ + 1) (3 * N₂ + 1) N₁ N₂ G φ₀ θ₀ - F φ₀ θ₀‖ ≤
      (2 * (N₁ : ℝ) + 1) *
        ((2 * (N₂ : ℝ) + 1) * δ * Real.exp ((N₂ : ℝ) * H₂) + 6 * M * (1 / 2 : ℝ) ^ N₂) *
          Real.exp ((N₁ : ℝ) * H₁) +
      6 * M * (1 / 2 : ℝ) ^ N₁ := by
  rw [dftExtrap2D_eq_iterated]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ₁ : ℝ := (2 * (N₂ : ℝ) + 1) * δ * Real.exp ((N₂ : ℝ) * H₂) + 6 * M * (1 / 2 : ℝ) ^ N₂
  have hδ₁_nn : 0 ≤ δ₁ := by dsimp only [δ₁]; positivity
  have hinner : ∀ j ∈ Finset.range (3 * N₁ + 1),
      ‖dftExtrap1D (3 * N₂ + 1) N₂ (fun θ => G (dftNode (3 * N₁ + 1) j) θ) θ₀ -
        F ((dftNode (3 * N₁ + 1) j : ℝ) : ℂ) θ₀‖ ≤ δ₁ := fun j hj => by
    have hstrip_θ : ∀ θ : ℂ, |θ.im| ≤ H₂ + Real.log 2 →
        ‖F ((dftNode (3 * N₁ + 1) j : ℝ) : ℂ) θ‖ ≤ M := fun θ hθ =>
      hstrip ((dftNode (3 * N₁ + 1) j : ℝ) : ℂ) θ (by rw [Complex.ofReal_im, abs_zero]; linarith) hθ
    exact norm_dftExtrap1D_sub_le (hF₂ ((dftNode (3 * N₁ + 1) j : ℝ) : ℂ))
      (hper₂ ((dftNode (3 * N₁ + 1) j : ℝ) : ℂ)) hH₂ hM hδ hstrip_θ N₂ (hnoise j hj) hθ₀
  have hstrip_φ : ∀ φ : ℂ, |φ.im| ≤ H₁ + Real.log 2 → ‖F φ θ₀‖ ≤ M := fun φ hφ =>
    hstrip φ θ₀ hφ (by linarith)
  exact norm_dftExtrap1D_sub_le (hF₁ θ₀) (fun φ => hper₁ φ θ₀)
    hH₁ hM hδ₁_nn hstrip_φ N₁ hinner hφ₀

/-!
## Section 2: Finite-Sample 2D DFT Real-Sphere `L²(ℝᵈ)` Reconstruction & `O(log(1/δ))` Complexity
-/

/-- Explicit finite-sample 2D DFT Fourier estimator built solely from discrete point samples
`A_noisy ζ (dftNode (3 N₁ + 1) j) (dftNode (3 N₂ + 1) ℓ)` on `S^{d-1}`! -/
noncomputable def dftRealSphereFourierEstND {d : ℕ} (_hd : 3 ≤ d) (k s : ℝ) (N₁ N₂ : ℕ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) (ζ : Rd d) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ)⁻¹ *
    dftExtrap2D (3 * N₁ + 1) (3 * N₂ + 1) N₁ N₂ (A_noisy ζ)
      (cgoPhiND ((2 * Real.pi) • ζ) s) (cgoTheta k s)

/-- Explicit finite-sample 2D DFT closed-form nonlinear reconstruction operator
`ℛ_DFT(A_noisy) : L²(ℝᵈ)` using ONLY discrete sensor samples on `S^{d-1}`. -/
noncomputable def dftRealSphereClosedFormReconND {d : ℕ} (hd : 3 ≤ d) (k s ρ : ℝ) (N₁ N₂ : ℕ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
      (dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy)) 2 (volume : Measure (Rd d))) : L2R d :=
  cgoBandlimitedReconND ρ (dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy) hmem

/-- Azimuthal discrete sensor count `M₁(δ) := 3 N₁(δ) + 1`. -/
noncomputable def dftGrid1ND (R k δ : ℝ) : ℕ :=
  3 * realSphereReconOrder1ND R k δ + 1

/-- Polar discrete sensor count `M₂(δ) := 3 N₂(δ) + 1 = 12 N₁(δ) + 1`. -/
noncomputable def dftGrid2ND (R k δ : ℝ) : ℕ :=
  3 * realSphereReconOrder2ND R k δ + 1

/-- Explicit `O(log(1/δ))` angular sample-complexity prefactor
`C_samp(R, k) := (3 (148 R + 3) + 1) (12 (148 R + 3) + 1) / (2 c_recon(R, k))`. -/
noncomputable def dftSampleComplexityConstND (R k : ℝ) : ℝ :=
  (3 * (148 * R + 3) + 1) * (12 * (148 * R + 3) + 1) / (2 * realSphereReconRateConst R k)

/-- **Explicit `O(log(1/δ))` Angular Sample Complexity on `S^{d-1}`:**
for every `0 < δ ≤ realSphereReconLogThresholdND R k L M_η`, the total number of discrete real
detector angles `M₁(δ) · M₂(δ)` on `S^{d-1}` per spatial frequency `ζ` grows only
**logarithmically** in `1 / δ`:
$$M_1(\delta) \cdot M_2(\delta) \le C_{\mathrm{samp}}(R, k) \cdot \log(1 / \delta).$$ -/
theorem dftRealSphere_angular_sample_complexity_le {R k L M_η δ : ℝ} (hR : 0 < R) (hk : k ≠ 0)
    (_hM_η : 0 ≤ M_η) (hδ_pos : 0 < δ) (hδ_le : δ ≤ realSphereReconLogThresholdND R k L M_η) :
    ((dftGrid1ND R k δ * dftGrid2ND R k δ : ℕ) : ℝ) ≤
      dftSampleComplexityConstND R k * Real.log (1 / δ) := by
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  set c_recon : ℝ := realSphereReconRateConst R k
  have hcrecon_pos : 0 < c_recon := by dsimp only [c_recon, realSphereReconRateConst]; positivity
  set s_min : ℝ := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  have hs_min_pos : 0 < s_min := lt_of_lt_of_le Real.pi_pos (le_max_right _ _)
  have hlog_ge : 2 * c_recon * s_min ^ 2 ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ_pos hδ_le
    dsimp only [realSphereReconLogThresholdND] at h1
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (by positivity) hlog_ge
  set s : ℝ := realSphereReconScaleND R k δ
  have hs_ge_smin : s_min ≤ s := by
    dsimp only [s, realSphereReconScaleND]
    rw [Real.le_sqrt hs_min_pos.le (by positivity), le_div_iff₀ (by positivity)]
    linarith
  have hpi_le_s : Real.pi ≤ s := (le_max_right _ _).trans hs_ge_smin
  have hs_ge1 : 1 ≤ s := le_trans (by linarith [Real.pi_gt_three]) hpi_le_s
  have hs_sq : s ^ 2 = Real.log (1 / δ) / (2 * c_recon) := Real.sq_sqrt (by positivity)
  set N₁ : ℕ := realSphereReconOrder1ND R k δ
  have hN1_le : (N₁ : ℝ) ≤ (148 * R + 3) * s := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (148 * R + 2) * s)
    dsimp only [N₁, realSphereReconOrder1ND]
    nlinarith
  have hM1_le : (dftGrid1ND R k δ : ℝ) ≤ (3 * (148 * R + 3) + 1) * s := by
    dsimp only [dftGrid1ND]
    push_cast
    nlinarith
  have hM2_le : (dftGrid2ND R k δ : ℝ) ≤ (12 * (148 * R + 3) + 1) * s := by
    dsimp only [dftGrid2ND, realSphereReconOrder2ND]
    push_cast
    nlinarith
  rw [Nat.cast_mul]
  calc (dftGrid1ND R k δ : ℝ) * (dftGrid2ND R k δ : ℝ)
      ≤ ((3 * (148 * R + 3) + 1) * s) * ((12 * (148 * R + 3) + 1) * s) :=
        mul_le_mul hM1_le hM2_le (Nat.cast_nonneg _) (by positivity)
    _ = (3 * (148 * R + 3) + 1) * (12 * (148 * R + 3) + 1) * s ^ 2 := by ring
    _ = (3 * (148 * R + 3) + 1) * (12 * (148 * R + 3) + 1) *
          (Real.log (1 / δ) / (2 * c_recon)) := by rw [hs_sq]
    _ = dftSampleComplexityConstND R k * Real.log (1 / δ) := by
        unfold dftSampleComplexityConstND
        dsimp only [c_recon]
        ring

/-- Explicit closed-form logarithmic reconstruction constant `C_DFT` (independent of `δ`) for the
finite-sample 2D DFT real-sphere reconstruction operator (`∀ d ≥ 3`). -/
noncomputable def dftReconLogConstND (d : ℕ) (X : Set (Rd d)) (R k L M_η α S_H : ℝ) : ℝ :=
  let c_recon := realSphereReconRateConst R k
  let s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  let C_amp := k ^ 2 * Real.sqrt (volume X).toReal * M_η *
    (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))
  let C_F := (k ^ 2)⁻¹ * (1 / (c_recon * s_min) + 18 * C_amp) +
    L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi
  (Real.sqrt (unitBallVol d) * (C_F / Real.pi) + S_H) *
    (Real.pi * Real.sqrt (2 * c_recon)) ^ (2 * α / (2 * α + (d : ℝ)))

/-- **Pointwise Uniform Fourier Ball Accuracy of the Finite-Sample 2D DFT Real-Sphere Extrapolator
(`∀ d ≥ 3`, ZERO Integrability Hypotheses on `A_noisy`!):** -/
theorem norm_dftRealSphereFourierEstND_sub_fourier_le {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {M_η : ℝ} (hM_η : 0 ≤ M_η) (hη : ‖η‖ ≤ M_η)
    {s ρ δ : ℝ} (hks : |k| ≤ s) (hs_double : L * k ^ 2 * M_η / Real.pi ≤ s)
    (hpi_le_s : Real.pi ≤ s) (hρs : Real.pi * ρ ≤ s) (hδ : 0 ≤ δ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    {ζ : Rd d} (hζ : ζ ∈ Metric.closedBall (0 : Rd d) ρ)
    (hnoise :
      let N₁ := Nat.ceil ((148 * R + 2) * s)
      let N₂ := 4 * N₁
      ∀ j ∈ Finset.range (3 * N₁ + 1), ∀ ℓ ∈ Finset.range (3 * N₂ + 1),
        ‖A_noisy ζ (dftNode (3 * N₁ + 1) j) (dftNode (3 * N₂ + 1) ℓ) -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η
              (lt_of_lt_of_le Real.pi_pos hpi_le_s) hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ))
              (dftNode (3 * N₁ + 1) j) (dftNode (3 * N₂ + 1) ℓ))‖ ≤ δ) :
    let N₁ := Nat.ceil ((148 * R + 2) * s)
    let N₂ := 4 * N₁
    let C_amp := k ^ 2 * Real.sqrt (volume X).toReal * M_η *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))
    ‖dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy ζ - 𝓕 (contrastExtND X η) ζ‖ ≤
      (k ^ 2)⁻¹ * (δ * Real.exp (realSphereReconRateConst R k * s ^ 2) + 18 * C_amp / s) +
        L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := by
  intro N₁ N₂ C_amp
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hs_pos : 0 < s := lt_of_lt_of_le Real.pi_pos hpi_le_s
  have hs_ge1 : 1 ≤ s := le_trans (by linarith [Real.pi_gt_three]) hpi_le_s
  have hL : 0 < L := by linarith
  set ξ : Rd d := (2 * Real.pi) • ζ
  set b := cgoFrameND hd ξ
  set u := cgoWavefieldL2ND hd hX hR hXsub ξ k η hs_pos hRL
  set φ₀ : ℂ := cgoPhiND ξ s
  set θ₀ : ℂ := cgoTheta k s
  have hξ_le : ‖ξ‖ ≤ 2 * s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hζ_le : ‖ζ‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    calc 2 * Real.pi * ‖ζ‖ ≤ 2 * Real.pi * ρ := by gcongr
      _ = 2 * (Real.pi * ρ) := by ring
      _ ≤ 2 * s := by linarith
  have hφ₀_im : |φ₀.im| ≤ Real.log 3 := by
    rw [abs_of_nonneg (cgoPhiND_im_nonneg ξ hs_pos)]
    exact cgoPhiND_im_le_log_three hs_pos hξ_le
  have hθ₀_im : |θ₀.im| ≤ Real.log (3 * s / |k|) := by
    rw [abs_of_nonneg (cgoTheta_im_nonneg hk hs_pos)]
    exact cgoTheta_im_le_log_three_mul hk hks
  have hH₁_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h3sk_ge1 : 1 ≤ 3 * s / |k| := by rw [one_le_div hk_pos]; linarith
  have hH₂_nn : 0 ≤ Real.log (3 * s / |k|) := Real.log_nonneg h3sk_ge1
  have hβ_le : cgoBetaND ξ s ≤ 2 * s := by
    unfold cgoBetaND; rw [Real.sqrt_le_left (by positivity)]; nlinarith [norm_nonneg ξ]
  have hs_double_η : L * k ^ 2 * ‖η‖ / Real.pi ≤ s := by
    calc L * k ^ 2 * ‖η‖ / Real.pi ≤ L * k ^ 2 * M_η / Real.pi := by gcongr
      _ ≤ s := hs_double
  have hu_le : ‖u‖ ≤ Real.exp (2 * R * s) *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) := by
    have hu0 := norm_cgoWavefieldL2ND_le hd hX hR hXsub ξ k η hs_pos hRL hs_double_η
    have hexp : Real.exp (cgoBetaND ξ s * R) ≤ Real.exp (2 * R * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact hu0.trans (mul_le_mul_of_nonneg_right hexp (by positivity))
  let F : ℂ → ℂ → ℂ := fun φ θ => scatteringAmpComplexND k η u (sphereComplexMapND hd b φ θ)
  have hF₁ : ∀ θ : ℂ, Differentiable ℂ (fun φ => F φ θ) :=
    fun θ => differentiable_scatteringAmpComplexND_phi hd k hX hR hXsub η u b θ
  have hF₂ : ∀ φ : ℂ, Differentiable ℂ (fun θ => F φ θ) :=
    fun φ => differentiable_scatteringAmpComplexND_theta hd k hX hR hXsub η u b φ
  have hper₁ : ∀ φ θ : ℂ, F (φ + ((2 * Real.pi : ℝ) : ℂ)) θ = F φ θ := fun φ θ => by
    dsimp only [F]; rw [sphereComplexMapND_add_two_pi_phi]
  have hper₂ : ∀ φ θ : ℂ, F φ (θ + ((2 * Real.pi : ℝ) : ℂ)) = F φ θ := fun φ θ => by
    dsimp only [F]; rw [sphereComplexMapND_add_two_pi_theta]
  have hC_amp_nn : 0 ≤ C_amp := by dsimp only [C_amp]; positivity
  let M_strip : ℝ := C_amp * Real.exp (74 * R * s)
  have hM_strip_nn : 0 ≤ M_strip := by dsimp only [M_strip]; positivity
  have hstrip : ∀ φ θ : ℂ, |φ.im| ≤ Real.log 3 + Real.log 2 →
      |θ.im| ≤ Real.log (3 * s / |k|) + Real.log 2 → ‖F φ θ‖ ≤ M_strip := by
    intro φ θ hφ hθ
    have hamp := norm_scatteringAmpComplexND_le k hX hR hXsub η u (sphereComplexMapND hd b φ θ)
    have him_le : |k| * R * ‖(sphereComplexMapND hd b φ θ).im‖ ≤ 72 * R * s := by
      have hsp := norm_sphereComplexMapND_im_le hd b φ θ
      have hexp_sum : Real.exp (|φ.im| + |θ.im|) ≤ 36 * s / |k| := by
        have hsum_le := add_le_add hφ hθ
        have heq_exp : Real.exp
            ((Real.log 3 + Real.log 2) + (Real.log (3 * s / |k|) + Real.log 2)) =
            36 * s / |k| := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add,
            Real.exp_log (by norm_num : (0 : ℝ) < 3),
            Real.exp_log (by norm_num : (0 : ℝ) < 2),
            Real.exp_log (by positivity : (0 : ℝ) < 3 * s / |k|)]
          ring
        exact (Real.exp_le_exp.mpr hsum_le).trans_eq heq_exp
      calc |k| * R * ‖(sphereComplexMapND hd b φ θ).im‖
          ≤ |k| * R * (2 * Real.exp (|φ.im| + |θ.im|)) := by gcongr
        _ ≤ |k| * R * (2 * (36 * s / |k|)) := by gcongr
        _ = 72 * R * s := by field_simp [hk_pos.ne']; ring
    have hexp_amp := Real.exp_le_exp.mpr him_le
    calc ‖F φ θ‖
        ≤ k ^ 2 * Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖ *
            Real.exp (|k| * R * ‖(sphereComplexMapND hd b φ θ).im‖) := hamp
      _ ≤ k ^ 2 * Real.sqrt (volume X).toReal * M_η *
            (Real.exp (2 * R * s) * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))) *
            Real.exp (72 * R * s) := by gcongr
      _ = C_amp * (Real.exp (2 * R * s) * Real.exp (72 * R * s)) := by dsimp only [C_amp]; ring
      _ = M_strip := by dsimp only [M_strip]; rw [← Real.exp_add]; congr 2; ring
  have hnoise_F : ∀ j ∈ Finset.range (3 * N₁ + 1), ∀ ℓ ∈ Finset.range (3 * N₂ + 1),
      ‖A_noisy ζ (dftNode (3 * N₁ + 1) j) (dftNode (3 * N₂ + 1) ℓ) -
        F ((dftNode (3 * N₁ + 1) j : ℝ) : ℂ) ((dftNode (3 * N₂ + 1) ℓ : ℝ) : ℂ)‖ ≤ δ :=
    fun j hj ℓ hℓ => by
      dsimp only [F]
      rw [sphereComplexMapND_ofReal hd b, scatteringAmpComplexND_real k hX]
      exact hnoise j hj ℓ hℓ
  have h2D := norm_dftExtrap2D_sub_le hF₁ hF₂ hper₁ hper₂ hH₁_nn hH₂_nn hM_strip_nn hδ
    hstrip N₁ N₂ hnoise_F hφ₀_im hθ₀_im
  -- Tail + aliasing combination `≤ 18 * C_amp / s`.
  have hN1_ge : (148 * R + 2) * s ≤ (N₁ : ℝ) := Nat.le_ceil _
  have hN1_le : (N₁ : ℝ) ≤ (148 * R + 3) * s := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (148 * R + 2) * s)
    dsimp only [N₁]; nlinarith
  have htail_comb : (2 * (N₁ : ℝ) + 1) * (6 * M_strip * (1 / 2 : ℝ) ^ N₂) *
      Real.exp ((N₁ : ℝ) * Real.log 3) + 6 * M_strip * (1 / 2 : ℝ) ^ N₁ ≤ 18 * C_amp / s := by
    have hcross : (2 * (N₁ : ℝ) + 1) * Real.exp ((N₁ : ℝ) * Real.log 3) * (1 / 2 : ℝ) ^ N₂ ≤
        2 * (1 / 2 : ℝ) ^ N₁ := by
      have h1 := two_mul_add_one_mul_three_pow_le_dft N₁
      have h2 : (2 : ℝ) ^ (3 * N₁) * (1 / 2 : ℝ) ^ (4 * N₁) = (1 / 2 : ℝ) ^ N₁ := by
        rw [show 4 * N₁ = 3 * N₁ + N₁ by omega, pow_add, ← mul_assoc, ← mul_pow]; norm_num
      dsimp only [N₂]
      calc (2 * (N₁ : ℝ) + 1) * Real.exp ((N₁ : ℝ) * Real.log 3) * (1 / 2 : ℝ) ^ (4 * N₁)
          ≤ (2 * (2 : ℝ) ^ (3 * N₁)) * (1 / 2 : ℝ) ^ (4 * N₁) := by gcongr
        _ = 2 * ((2 : ℝ) ^ (3 * N₁) * (1 / 2 : ℝ) ^ (4 * N₁)) := by ring
        _ = 2 * (1 / 2 : ℝ) ^ N₁ := by rw [h2]
    have hhalf_s : Real.exp (74 * R * s) * (1 / 2 : ℝ) ^ N₁ ≤ 1 / s := by
      have hdec := one_half_pow_le_exp_neg_half_dft N₁
      have hinv_exp : Real.exp (-s) ≤ 1 / s := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ hs_pos (by linarith [Real.add_one_le_exp s])
      calc Real.exp (74 * R * s) * (1 / 2 : ℝ) ^ N₁
          ≤ Real.exp (74 * R * s) * Real.exp (-((N₁ : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hdec (Real.exp_pos _).le
        _ = Real.exp (74 * R * s + -((N₁ : ℝ) / 2)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 1 / s := hinv_exp
    calc (2 * (N₁ : ℝ) + 1) * (6 * M_strip * (1 / 2 : ℝ) ^ N₂) *
            Real.exp ((N₁ : ℝ) * Real.log 3) + 6 * M_strip * (1 / 2 : ℝ) ^ N₁
        = 6 * M_strip * ((2 * (N₁ : ℝ) + 1) * Real.exp ((N₁ : ℝ) * Real.log 3) *
            (1 / 2 : ℝ) ^ N₂) + 6 * M_strip * (1 / 2 : ℝ) ^ N₁ := by ring
      _ ≤ 6 * M_strip * (2 * (1 / 2 : ℝ) ^ N₁) + 6 * M_strip * (1 / 2 : ℝ) ^ N₁ := by gcongr
      _ = 18 * C_amp * (Real.exp (74 * R * s) * (1 / 2 : ℝ) ^ N₁) := by
          dsimp only [M_strip]; ring
      _ ≤ 18 * C_amp * (1 / s) := by gcongr
      _ = 18 * C_amp / s := by ring
  -- Noise amplification bound `≤ δ * exp (c_recon * s²)`.
  have hnoise_comb : (2 * (N₁ : ℝ) + 1) * ((2 * (N₂ : ℝ) + 1) * δ *
      Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|))) * Real.exp ((N₁ : ℝ) * Real.log 3) ≤
      δ * Real.exp (realSphereReconRateConst R k * s ^ 2) := by
    have h1 : 2 * (N₁ : ℝ) + 1 ≤ Real.exp (2 * (N₁ : ℝ)) := by
      linarith [Real.add_one_le_exp (2 * (N₁ : ℝ))]
    have h2 : 2 * (N₂ : ℝ) + 1 ≤ Real.exp (8 * (N₁ : ℝ)) := by
      have hN2_cast : (N₂ : ℝ) = 4 * (N₁ : ℝ) := by dsimp only [N₂]; push_cast; ring
      rw [hN2_cast]; linarith [Real.add_one_le_exp (8 * (N₁ : ℝ))]
    have h3 : Real.exp ((N₁ : ℝ) * Real.log 3) ≤ Real.exp (2 * (N₁ : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left log_three_le_two_dft (Nat.cast_nonneg N₁)
      exact Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|)) ≤
        Real.exp (12 * (N₁ : ℝ) * (s / |k|)) := by
      have hN2_cast : (N₂ : ℝ) = 4 * (N₁ : ℝ) := by dsimp only [N₂]; push_cast; ring
      rw [hN2_cast]
      have hlog_le : Real.log (3 * s / |k|) ≤ 3 * s / |k| := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 3 * s / |k|)]
      apply Real.exp_le_exp.mpr
      calc 4 * (N₁ : ℝ) * Real.log (3 * s / |k|)
          ≤ 4 * (N₁ : ℝ) * (3 * s / |k|) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 12 * (N₁ : ℝ) * (s / |k|) := by ring
    have hs_div_k_ge1 : 1 ≤ s / |k| := (one_le_div hk_pos).mpr hks
    have hexp_sum_le : 2 * (N₁ : ℝ) + 8 * (N₁ : ℝ) + 2 * (N₁ : ℝ) + 12 * (N₁ : ℝ) * (s / |k|) ≤
        realSphereReconRateConst R k * s ^ 2 := by
      have h12 : 12 * (N₁ : ℝ) ≤ 12 * (N₁ : ℝ) * (s / |k|) := by
        simpa using mul_le_mul_of_nonneg_left hs_div_k_ge1 (by positivity : 0 ≤ 12 * (N₁ : ℝ))
      calc 2 * (N₁ : ℝ) + 8 * (N₁ : ℝ) + 2 * (N₁ : ℝ) + 12 * (N₁ : ℝ) * (s / |k|)
          = 12 * (N₁ : ℝ) + 12 * (N₁ : ℝ) * (s / |k|) := by ring
        _ ≤ 12 * (N₁ : ℝ) * (s / |k|) + 12 * (N₁ : ℝ) * (s / |k|) := by linarith
        _ = 24 * (N₁ : ℝ) * (s / |k|) := by ring
        _ ≤ 24 * ((148 * R + 3) * s) * (s / |k|) := by gcongr
        _ = realSphereReconRateConst R k * s ^ 2 := by unfold realSphereReconRateConst; ring
    have hprod_le : (2 * (N₁ : ℝ) + 1) * (2 * (N₂ : ℝ) + 1) *
        Real.exp ((N₁ : ℝ) * Real.log 3) * Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|)) ≤
        Real.exp (realSphereReconRateConst R k * s ^ 2) := by
      calc (2 * (N₁ : ℝ) + 1) * (2 * (N₂ : ℝ) + 1) *
              Real.exp ((N₁ : ℝ) * Real.log 3) * Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|))
          ≤ Real.exp (2 * (N₁ : ℝ)) * Real.exp (8 * (N₁ : ℝ)) *
              Real.exp (2 * (N₁ : ℝ)) * Real.exp (12 * (N₁ : ℝ) * (s / |k|)) := by gcongr
        _ = Real.exp (2 * (N₁ : ℝ) + 8 * (N₁ : ℝ) + 2 * (N₁ : ℝ) +
              12 * (N₁ : ℝ) * (s / |k|)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        _ ≤ Real.exp (realSphereReconRateConst R k * s ^ 2) := Real.exp_le_exp.mpr hexp_sum_le
    calc (2 * (N₁ : ℝ) + 1) * ((2 * (N₂ : ℝ) + 1) * δ *
            Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|))) * Real.exp ((N₁ : ℝ) * Real.log 3)
        = δ * ((2 * (N₁ : ℝ) + 1) * (2 * (N₂ : ℝ) + 1) *
            Real.exp ((N₁ : ℝ) * Real.log 3) * Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|))) := by
            ring
      _ ≤ δ * Real.exp (realSphereReconRateConst R k * s ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_le hδ
  have hamp_err : ‖dftExtrap2D (3 * N₁ + 1) (3 * N₂ + 1) N₁ N₂ (A_noisy ζ) φ₀ θ₀ - F φ₀ θ₀‖ ≤
      δ * Real.exp (realSphereReconRateConst R k * s ^ 2) + 18 * C_amp / s := by
    have hsplit : (2 * (N₁ : ℝ) + 1) *
        ((2 * (N₂ : ℝ) + 1) * δ * Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|)) +
          6 * M_strip * (1 / 2 : ℝ) ^ N₂) * Real.exp ((N₁ : ℝ) * Real.log 3) +
        6 * M_strip * (1 / 2 : ℝ) ^ N₁ =
        (2 * (N₁ : ℝ) + 1) * ((2 * (N₂ : ℝ) + 1) * δ *
          Real.exp ((N₂ : ℝ) * Real.log (3 * s / |k|))) * Real.exp ((N₁ : ℝ) * Real.log 3) +
        ((2 * (N₁ : ℝ) + 1) * (6 * M_strip * (1 / 2 : ℝ) ^ N₂) *
          Real.exp ((N₁ : ℝ) * Real.log 3) + 6 * M_strip * (1 / 2 : ℝ) ^ N₁) := by ring
    linarith [h2D, hsplit, hnoise_comb, htail_comb]
  -- Combine with CGO-transform-to-Fourier approximation error.
  have hF_eq_cgo : F φ₀ θ₀ = cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL := by
    dsimp only [F, φ₀, θ₀, u, b]
    exact scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND hd hX hR hXsub hk η ξ
      hs_pos hRL
  have hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s := by
    have h1 : L * k ^ 2 * ‖η‖ / (2 * Real.pi) = (L * k ^ 2 * ‖η‖ / Real.pi) / 2 := by ring
    rw [h1]; linarith
  have hcgo_err : ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
      𝓕 (contrastExtND X η) ζ‖ ≤ L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := by
    have hζ_eq : (2 * Real.pi)⁻¹ • ξ = ζ := by
      dsimp only [ξ]
      rw [smul_smul, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul]
    have h0 := norm_cgoScatteringTransformND_sub_fourier_le hd hX hR hXsub hk η ξ hs_pos hRL hs_big
    rw [hζ_eq] at h0
    have hden_ge : Real.pi * s ≤ 2 * Real.pi * s - L * k ^ 2 * ‖η‖ := by
      have hLk := (div_le_iff₀ Real.pi_pos).mp hs_double_η
      linarith
    have hnum_le : L ^ (d + 1) * k ^ 2 * ‖η‖ ^ 2 ≤ L ^ (d + 1) * k ^ 2 * M_η ^ 2 := by gcongr
    exact h0.trans (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge)
  have htri : dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy ζ - 𝓕 (contrastExtND X η) ζ =
      ((k ^ 2 : ℝ) : ℂ)⁻¹ *
          (dftExtrap2D (3 * N₁ + 1) (3 * N₂ + 1) N₁ N₂ (A_noisy ζ) φ₀ θ₀ - F φ₀ θ₀) +
        (((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
          𝓕 (contrastExtND X η) ζ) := by
    unfold dftRealSphereFourierEstND
    rw [← hF_eq_cgo]
    ring
  rw [htri]
  calc ‖((k ^ 2 : ℝ) : ℂ)⁻¹ *
            (dftExtrap2D (3 * N₁ + 1) (3 * N₂ + 1) N₁ N₂ (A_noisy ζ) φ₀ θ₀ - F φ₀ θ₀) +
          (((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExtND X η) ζ)‖
      ≤ ‖((k ^ 2 : ℝ) : ℂ)⁻¹ *
            (dftExtrap2D (3 * N₁ + 1) (3 * N₂ + 1) N₁ N₂ (A_noisy ζ) φ₀ θ₀ - F φ₀ θ₀)‖ +
          ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExtND X η) ζ‖ := norm_add_le _ _
    _ = (k ^ 2)⁻¹ *
            ‖dftExtrap2D (3 * N₁ + 1) (3 * N₂ + 1) N₁ N₂ (A_noisy ζ) φ₀ θ₀ - F φ₀ θ₀‖ +
          ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExtND X η) ζ‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk2_pos]
    _ ≤ (k ^ 2)⁻¹ * (δ * Real.exp (realSphereReconRateConst R k * s ^ 2) + 18 * C_amp / s) +
          L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) :=
        add_le_add (mul_le_mul_of_nonneg_left hamp_err (by positivity)) hcgo_err

/-- **EXPLICIT FINITE-SAMPLE 2D DFT REAL-SPHERE `S^{d-1}` → `L²(ℝᵈ)` LOGARITHMIC
RECONSTRUCTION THEOREM (`∀ d ≥ 3`, ZERO Integrability Assumptions on `A_noisy`!):**
using ONLY `M₁(δ) · M₂(δ) ≤ C_samp · log(1 / δ)` discrete real `S^{d-1}` detector samples of any
arbitrarily strong `H^α` contrast `η ∈ L^∞(X) ∩ H^α(ℝᵈ)`, the pure finite-sum 2D DFT
reconstruction operator `dftRealSphereClosedFormReconND` achieves:
$$\|\mathcal{R}_{\mathrm{DFT}}(A_{\mathrm{noisy}}) - \eta_{L^2}\|_{L^2(\mathbb{R}^d)}
  \le C_{\mathrm{DFT}} \cdot \bigl(\log(1 / \delta)\bigr)^{-\frac{\alpha}{2\alpha + d}}.$$ -/
theorem dftRealSphereClosedFormReconND_log_rate {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hη : ‖η‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ realSphereReconLogThresholdND R k L M_η)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hF_meas : AEStronglyMeasurable
      (dftRealSphereFourierEstND hd k (realSphereReconScaleND R k δ)
        (realSphereReconOrder1ND R k δ) (realSphereReconOrder2ND R k δ) A_noisy) volume)
    (hnoise : ∀ (hs : 0 < realSphereReconScaleND R k δ),
      ∀ ζ ∈ Metric.closedBall (0 : Rd d) (realSphereReconCutoffND d R k α δ),
      ∀ j ∈ Finset.range (dftGrid1ND R k δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k δ),
        ‖A_noisy ζ (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ) -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ))
              (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ))‖ ≤ δ) :
    let s := realSphereReconScaleND R k δ
    let N₁ := realSphereReconOrder1ND R k δ
    let N₂ := realSphereReconOrder2ND R k δ
    let ρ := realSphereReconCutoffND d R k α δ
    let η_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)
    ((dftGrid1ND R k δ * dftGrid2ND R k δ : ℕ) : ℝ) ≤
      dftSampleComplexityConstND R k * Real.log (1 / δ) ∧
    ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
        (dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy)) 2 (volume : Measure (Rd d)),
      ‖dftRealSphereClosedFormReconND hd k s ρ N₁ N₂ A_noisy hmem - η_L2‖ ≤
        dftReconLogConstND d X R k L M_η α S_H *
          (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
  intro s N₁ N₂ ρ η_L2
  refine ⟨dftRealSphere_angular_sample_complexity_le hR hk hM_η hδ_pos hδ_le, ?_⟩
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hL : 0 < L := by linarith
  set c_recon : ℝ := realSphereReconRateConst R k
  have hcrecon_pos : 0 < c_recon := by dsimp only [c_recon, realSphereReconRateConst]; positivity
  set s_min : ℝ := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  have hs_min_pos : 0 < s_min := lt_of_lt_of_le Real.pi_pos (le_max_right _ _)
  have hlog_ge : 2 * c_recon * s_min ^ 2 ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ_pos hδ_le
    dsimp only [realSphereReconLogThresholdND] at h1
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (by positivity) hlog_ge
  have hs_ge_smin : s_min ≤ s := by
    dsimp only [s, realSphereReconScaleND]
    rw [Real.le_sqrt hs_min_pos.le (by positivity), le_div_iff₀ (by positivity)]
    linarith
  have hks : |k| ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs_ge_smin)
  have hs_double : L * k ^ 2 * M_η / Real.pi ≤ s :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hs_ge_smin)
  have hpi_le_s : Real.pi ≤ s := (le_max_right _ _).trans hs_ge_smin
  have hs_pos : 0 < s := lt_of_lt_of_le Real.pi_pos hpi_le_s
  have hs_sq : s ^ 2 = Real.log (1 / δ) / (2 * c_recon) := Real.sq_sqrt (by positivity)
  have hs_div_pi_ge : 1 ≤ s / Real.pi := (one_le_div Real.pi_pos).mpr hpi_le_s
  have hs_div_pi_pos : 0 < s / Real.pi := lt_of_lt_of_le zero_lt_one hs_div_pi_ge
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hs_div_pi_pos _
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_pos : 0 < 2 * α + (d : ℝ) := by linarith
  have hexp_le1 : 2 / (2 * α + (d : ℝ)) ≤ 1 := by rw [div_le_one hden_pos]; linarith
  have hρs : Real.pi * ρ ≤ s := by
    have hρ_le : ρ ≤ s / Real.pi :=
      (Real.rpow_le_rpow_of_exponent_le hs_div_pi_ge hexp_le1).trans_eq (Real.rpow_one _)
    have := mul_le_mul_of_nonneg_left hρ_le Real.pi_pos.le
    rwa [mul_div_cancel₀ _ Real.pi_pos.ne'] at this
  have hδ_exp : δ * Real.exp (c_recon * s ^ 2) ≤ 1 / (c_recon * s_min * s) := by
    have hc : c_recon * s ^ 2 = Real.log (1 / δ) / 2 := by
      rw [hs_sq]; field_simp [hcrecon_pos.ne']
    have hprod : δ * Real.exp (c_recon * s ^ 2) = (Real.exp (c_recon * s ^ 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_log hδ_pos, ← Real.exp_add]
      congr 1; rw [hc, one_div, Real.log_inv]; ring
    rw [hprod, one_div]
    apply inv_anti₀ (by positivity)
    calc c_recon * s_min * s ≤ c_recon * s * s := by gcongr
      _ = c_recon * s ^ 2 := by ring
      _ ≤ c_recon * s ^ 2 + 1 := by linarith
      _ ≤ Real.exp (c_recon * s ^ 2) := Real.add_one_le_exp _
  set C_amp : ℝ := k ^ 2 * Real.sqrt (volume X).toReal * M_η *
    (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))
  set C_F : ℝ := (k ^ 2)⁻¹ * (1 / (c_recon * s_min) + 18 * C_amp) +
    L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi
  have hF_err : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ,
      ‖dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy ζ - 𝓕 (contrastExtND X η) ζ‖ ≤ C_F / s := by
    intro ζ hζ
    have hpt := norm_dftRealSphereFourierEstND_sub_fourier_le hd hX hR hXsub hk hRL η hM_η hη
      hks hs_double hpi_le_s hρs hδ_pos.le A_noisy hζ (hnoise hs_pos ζ hζ)
    calc ‖dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy ζ - 𝓕 (contrastExtND X η) ζ‖
        ≤ (k ^ 2)⁻¹ * (δ * Real.exp (c_recon * s ^ 2) + 18 * C_amp / s) +
            L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := hpt
      _ ≤ (k ^ 2)⁻¹ * (1 / (c_recon * s_min * s) + 18 * C_amp / s) +
            L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := by gcongr
      _ = C_F / s := by dsimp only [C_F]; field_simp [hs_pos.ne', Real.pi_pos.ne']
  let hmem := memLp_indicator_closedBall_of_sub_bound_ND hX hR hXsub η hρ_pos
    (by positivity : 0 ≤ C_F / s) hF_meas hF_err
  refine ⟨hmem, ?_⟩
  let B := Metric.closedBall (0 : Rd d) ρ
  have hball : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hband := norm_cgoBandlimitedReconND_sub_spectralProj_le hX hR hXsub η hρ_pos
    (by positivity : 0 ≤ C_F / s) hF_meas hF_err
  have htail := norm_sub_spectralProj_closedBall_le_of_sobolev_ND hX hR hXsub η hα hSH hρ_pos
    hsob_int hsob_le
  have hL2_tri : ‖dftRealSphereClosedFormReconND hd k s ρ N₁ N₂ A_noisy hmem - η_L2‖ ≤
      Real.sqrt (unitBallVol d) * (C_F / s) * ρ ^ ((d : ℝ) / 2) + S_H / ρ ^ α := by
    have hsplit : dftRealSphereClosedFormReconND hd k s ρ N₁ N₂ A_noisy hmem - η_L2 =
        (cgoBandlimitedReconND ρ (dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy) hmem -
          spectralProj B hball η_L2) - (η_L2 - spectralProj B hball η_L2) := by
      unfold dftRealSphereClosedFormReconND; abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add hband htail)
  have hρ_pow_d : (s / Real.pi)⁻¹ * ρ ^ ((d : ℝ) / 2) =
      (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    dsimp only [ρ, realSphereReconCutoffND]
    rw [← Real.rpow_mul hs_div_pi_pos.le, ← Real.rpow_neg_one (s / Real.pi),
      ← Real.rpow_add hs_div_pi_pos]
    congr 1; field_simp [hden_pos.ne']; ring
  have hρ_pow_α : (ρ ^ α)⁻¹ = (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    dsimp only [ρ, realSphereReconCutoffND]
    rw [← Real.rpow_mul hs_div_pi_pos.le, ← Real.rpow_neg hs_div_pi_pos.le]
    congr 1; field_simp [hden_pos.ne']
  have hpow_comb : Real.sqrt (unitBallVol d) * (C_F / s) * ρ ^ ((d : ℝ) / 2) + S_H / ρ ^ α =
      (Real.sqrt (unitBallVol d) * (C_F / Real.pi) + S_H) *
        (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    have h1 : Real.sqrt (unitBallVol d) * (C_F / s) * ρ ^ ((d : ℝ) / 2) =
        Real.sqrt (unitBallVol d) * (C_F / Real.pi) *
          ((s / Real.pi)⁻¹ * ρ ^ ((d : ℝ) / 2)) := by
      field_simp [Real.pi_pos.ne', hs_pos.ne']
    have h2 : S_H / ρ ^ α = S_H * (ρ ^ α)⁻¹ := div_eq_mul_inv S_H (ρ ^ α)
    rw [h1, hρ_pow_d, h2, hρ_pow_α]; ring
  have hs_pow : (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) =
      (Real.pi * Real.sqrt (2 * c_recon)) ^ (2 * α / (2 * α + (d : ℝ))) *
        (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
    have hs_fact : s / Real.pi =
        (Real.log (1 / δ)) ^ ((1 : ℝ) / 2) * (Real.pi * Real.sqrt (2 * c_recon))⁻¹ := by
      dsimp only [s, realSphereReconScaleND, c_recon]
      rw [Real.sqrt_div hlog_pos.le, Real.sqrt_eq_rpow]
      field_simp [Real.pi_pos.ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < 2 * realSphereReconRateConst R k)).ne']
    rw [hs_fact, Real.mul_rpow (Real.rpow_nonneg hlog_pos.le _) (by positivity),
      ← Real.rpow_mul hlog_pos.le, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
    congr 2; field_simp [hden_pos.ne']
  calc ‖dftRealSphereClosedFormReconND hd k s ρ N₁ N₂ A_noisy hmem - η_L2‖
      ≤ Real.sqrt (unitBallVol d) * (C_F / s) * ρ ^ ((d : ℝ) / 2) + S_H / ρ ^ α := hL2_tri
    _ = (Real.sqrt (unitBallVol d) * (C_F / Real.pi) + S_H) *
          (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := hpow_comb
    _ = dftReconLogConstND d X R k L M_η α S_H *
          (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) := by
        rw [hs_pow]
        dsimp only [dftReconLogConstND, c_recon, s_min, C_amp, C_F]
        ring

/-- **Zero-Noise Convergence of the Finite-Sample 2D DFT Logarithmic Error Bound:**
`C_DFT * (log (1 / δ)) ^ (-(α / (2α + d))) → 0` as `δ → 0⁺`. -/
theorem dftRealSphereClosedFormReconND_tendsto_zero (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H : ℝ) (hα : 0 < α) :
    Filter.Tendsto
      (fun δ : ℝ => dftReconLogConstND d X R k L M_η α S_H *
        (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hexp_pos : 0 < α / (2 * α + (d : ℝ)) := by positivity
  have hinv_top : Filter.Tendsto (fun δ : ℝ => (1 : ℝ) / δ) (𝓝[>] (0 : ℝ)) Filter.atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Filter.Tendsto (fun δ : ℝ => Real.log (1 / δ)) (𝓝[>] (0 : ℝ)) Filter.atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  have hrpow_zero : Filter.Tendsto
      (fun δ : ℝ => (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_rpow_neg_atTop hexp_pos).comp hlog_top
  simpa only [mul_zero] using hrpow_zero.const_mul (dftReconLogConstND d X R k L M_η α S_H)

/-!
## Section 3: Finite-Sample Constructive Nonlinear Diffraction Tomography Capstone (`∀ d ≥ 3`)
-/

/-- **FINITE-SAMPLE 2D DFT CONSTRUCTIVE NONLINEAR DIFFRACTION TOMOGRAPHY CAPSTONE (`∀ d ≥ 3`):**
unifies:
1. **Finite-Sample 2D DFT Closed-Form Real-Sphere `L²(ℝᵈ)` Reconstruction + `O(log(1/δ))` Sample
   Complexity (Step 16):** pure finite-sum 2D DFT reconstruction from ONLY
   `M₁(δ) · M₂(δ) ≤ C_samp · log(1/δ)` discrete detector samples on `S^{d-1}` (ZERO integrability
   hypotheses on `A_noisy`, ZERO Born smallness!) achieving `O((log(1/δ))^{-(α / (2α + d))}) → 0`.
2. **Arbitrary Limited-Aperture Real-Patch Logarithmic Stability (Step 14).**
3. **Sub-Born Doubly-Exponential Gauss–Newton Refinement & `O(δ)` Noisy Floor (Step 13).**
4. **Sharp Mandache No-Hölder Optimality Lower Bound (Step 8).** -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem discrete_dft_realSphere_nonlinear_tomography_capstone_ND {d : ℕ}
    {ι : Type*} [Fintype ι] (hd : 3 ≤ d)
    (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ))
    (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (η η₁ η₂ : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η)
    (hη : ‖η‖ ≤ M_η) (hη₁ : ‖η₁‖ ≤ M_η) (hη₂ : ‖η₂‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hsob₁_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2) volume)
    (hsob₁_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hsob₂_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2) volume)
    (hsob₂_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_recon : δ ≤ realSphereReconLogThresholdND R k L M_η)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hF_meas : AEStronglyMeasurable
      (dftRealSphereFourierEstND hd k (realSphereReconScaleND R k δ)
        (realSphereReconOrder1ND R k δ) (realSphereReconOrder2ND R k δ) A_noisy) volume)
    (hnoise : ∀ (hs : 0 < realSphereReconScaleND R k δ),
      ∀ ζ ∈ Metric.closedBall (0 : Rd d) (realSphereReconCutoffND d R k α δ),
      ∀ j ∈ Finset.range (dftGrid1ND R k δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k δ),
        ‖A_noisy ζ (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ) -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ))
              (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ))‖ ≤ δ)
    {φ₁ φ₂ θ₁ θ₂ δ_p : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hδp_pos : 0 < δ_p) (hδp_le : δ_p ≤ limitedApertureLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂)
    (hpatch :
      let c_pw := 164 * R / |k|
      let N := patchTotalOrder φ₁ φ₂ θ₁ θ₂
      let s := Real.sqrt (Real.log (1 / δ_p) / ((2 : ℝ) ^ (N + 1) * c_pw))
      let ρ := (s / Real.pi) ^ (2 / (2 * α + (d : ℝ)))
      ∀ (hs : 0 < s), ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ,
        ∀ φ ∈ Set.Icc φ₁ φ₂, ∀ θ ∈ Set.Icc θ₁ θ₂,
          ‖scatteringAmpRealND k η₁
                (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₁ hs hRL)
                (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ) -
            scatteringAmpRealND k η₂
                (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₂ hs hRL)
                (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ_p) :
    let s := realSphereReconScaleND R k δ
    let N₁ := realSphereReconOrder1ND R k δ
    let N₂ := realSphereReconOrder2ND R k δ
    let ρ := realSphereReconCutoffND d R k α δ
    let η_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)
    let η₁_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η₁).toLp (contrastExtND X η₁)
    let η₂_L2 : L2R d := (memLp_two_contrastExtND hX hR hXsub η₂).toLp (contrastExtND X η₂)
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
    (((dftGrid1ND R k δ * dftGrid2ND R k δ : ℕ) : ℝ) ≤
        dftSampleComplexityConstND R k * Real.log (1 / δ) ∧
      ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
          (dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy)) 2 (volume : Measure (Rd d)),
        ‖dftRealSphereClosedFormReconND hd k s ρ N₁ N₂ A_noisy hmem - η_L2‖ ≤
          dftReconLogConstND d X R k L M_η α S_H *
            (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))) ∧
    Filter.Tendsto
      (fun δ' : ℝ => dftReconLogConstND d X R k L M_η α S_H *
        (Real.log (1 / δ')) ^ (-(α / (2 * α + (d : ℝ)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
    (‖η₁_L2 - η₂_L2‖ ≤
      limitedApertureLogStabilityConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
        (Real.log (1 / δ_p)) ^ (-(α / (2 * α + (d : ℝ))))) ∧
    (∃ R_b : ℝ, 0 < R_b ∧
      (∀ η_star : SupportedL2 X hX, ‖η_star‖ ≤ R_b / 2 →
        (∀ n : ℕ, ‖lsGaussNewtonIter S K (S.forwardMap η_star) 0 n - η_star‖ ≤
          ‖η_star‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
        Filter.Tendsto (lsGaussNewtonIter S K (S.forwardMap η_star) 0)
          Filter.atTop (𝓝 η_star)) ∧
      (∀ (η_star : SupportedL2 X hX) (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
        ‖η_star‖ ≤ R_b / 2 → 0 ≤ δ_gn →
        4 * (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹) * δ_gn ≤ R_b / 2 →
        ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn →
        ∀ n : ℕ, ‖lsGaussNewtonIter S K ϕ_δ 0 n - η_star‖ ≤
          (1 / 2 : ℝ) ^ n * ‖η_star‖ +
            4 * (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹) * δ_gn)) ∧
    (∀ (ℛ : (Rd d → Rd d → ℂ) → L2R d) {C γ : ℝ}, 0 ≤ C → 0 < γ →
      ¬ (∀ M : ℝ, max (2 * |k| / Real.pi + 1) 1 ≤ M →
        ∀ δ' : ℝ, (∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
            ‖bornFarFieldND k
              (contrastExtND (Metric.closedBall (0 : Rd d) R)
                (modulatedBumpLInfND (by omega : 1 ≤ d) hR α M)) ω θ‖ ≤ δ') →
          max ‖ℛ (bornFarFieldND k 0) - 0‖
              ‖ℛ (bornFarFieldND k 0) -
                modulatedBumpL2ND (by omega : 1 ≤ d) hR α M‖ ≤ C * δ' ^ γ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact dftRealSphereClosedFormReconND_log_rate hd hX hR hXsub hk hRL η hM_η hη hα hSH
      hsob_int hsob_le hδ_pos hδ_recon A_noisy hF_meas hnoise
  · exact dftRealSphereClosedFormReconND_tendsto_zero d X R k L M_η α S_H hα
  · exact limited_aperture_patch_to_L2_log_rate_ND hd hX hR hXsub hk hRL η₁ η₂ hM_η hη₁ hη₂
      hα hSH hsob₁_int hsob₁_le hsob₂_int hsob₂_le hφ hθ hδp_pos hδp_le hpatch
  · exact multiAngle_rieszND_gaussNewton_quadratic_convergence (by omega : 1 ≤ d) k_v θ_v
      hαr0 hαrd hR hX Y hY hXsub hnorm hα1
  · exact (no_holder_stability_for_compact_farField_ND (by omega : 1 ≤ d) k hR hα).choose_spec.2.2.2

end MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
