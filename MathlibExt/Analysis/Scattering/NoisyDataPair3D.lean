/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D

/-!
# Complex-wave pairings from noisy far-field data (rung NS-1)

`NovikovDataOnlyReconstruction3D` reads every complex-wave pairing
`cwPair μ' μ = ∫_X e^{iμ'·y} η U₀(e^{iμ·})` off the far-field pattern as
`dataPair k A μ' μ = (4π/k²) lim_N dataSum k μ' μ N A`, for **exact** data. With noisy data
`A_δ`, `‖A_δ - A_η‖ ≤ δ` on `S² × S²`, the limit `N → ∞` is useless: the Jacobi–Anger weights grow
like `e^{N τ}`, so the noise is amplified without bound. This file stops the sum at an explicit
`N(δ)` and bounds the error.

* `qMass k μ N = ∑_j ‖qWt k μ N j‖` (total weight of one side of the rule) and `qMass_le`:
  `qMass ≤ (2N + 1) e^{N τ(μ)}`, `τ(μ) = log((|Re μ| + |Im μ|)/k)` (`= 1` for real `μ`).
* `norm_dataSum_sub_le`: **the data sum is Lipschitz in the data on `S² × S²`**,
  `‖dataSum N A - dataSum N A'‖ ≤ qMass μ' N · qMass μ N · δ` if `‖A - A'‖ ≤ δ` at unit pairs.
* `norm_dataSum_farFieldData_sub_le`: the **finite-`N`** error for exact data,
  `‖dataSum N A_η - (k²/4π) cwPair‖ ≤ (k²/4π) exactPairErr N`, with
  `exactPairErr N = ‖P‖ ‖U₀‖ |X| (qErr' e^{|Im μ| R} + (e^{|Im μ'| R} + qErr') qErr)`
  (`P = pairCLM η`, `U₀ = physTotalCLM`; `qErr` is the explicit Jacobi–Anger bound).
* `noisyPair k A μ' μ N = (4π/k²) dataSum k μ' μ N A` and
  `norm_noisyPair_sub_cwPair_le`:
  `‖noisyPair A_δ N - cwPair‖ ≤ (4π/k²) qMass' qMass δ + exactPairErr N`.
* `noisyCut k μ' μ δ = ⌊log(1/δ) / (2c)⌋₊`, `c = τ(μ') + τ(μ) + 1`, and the headline
  `norm_noisyPair_noisyCut_sub_cwPair_le`: for `0 < δ ≤ 1`,
  `‖noisyPair A_δ (noisyCut δ) - cwPair‖ ≤ (4π/k²) · 64 · δ^{1/4} + exactPairErr (noisyCut δ)`.
  The noise term is **uniform in `μ, μ'`**; the direction dependence sits in `exactPairErr`, which
  is small only once `N(δ)` exceeds `ρ = R(|Re μ| + |Im μ|)/2` (exponential instability of the
  continuation to complex directions, as expected).
* `tendsto_noisyPairBound`: that bound depends on `δ` only (not on the noisy data) and tends to `0`
  as `δ → 0⁺`, so `noisyPair A_δ (noisyCut δ) → cwPair` uniformly over all data within `δ`.

## Scope

One pairing at a time (fixed `μ', μ`); no uniformity over the unbounded set of face directions
that the `h`-equation integrates over, and no statement about the `h`-equation itself. Those are
the next rungs (plan: `dt-closure-map/noisy-reconstruction/SCOPE.md` in the project folder). The
constants `‖pairCLM η‖ ≤ ‖η‖_∞` and `‖physTotalCLM‖` (a resolvent norm) are kept as they are;
their a-priori bounds are separate work (`PassiveResolventBound3D`, explicit-`Λ` line).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyDataPair3D

open MeasureTheory Filter Topology Metric Set Finset
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
open MathlibExt.Analysis.Scattering.NovikovHEquation3D
open MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D

variable {X : Set R3}

/-! ### Section 1: the data sum is Lipschitz in the data -/

section Lipschitz

/-- Total weight of one side of the quadrature rule. -/
def qMass (k : ℝ) (μ : ComplexVec3) (N : ℕ) : ℝ :=
  ∑ j ∈ qSet μ N, ‖qWt k μ N j‖

theorem qMass_nonneg (k : ℝ) (μ : ComplexVec3) (N : ℕ) : 0 ≤ qMass k μ N :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- **Weight mass:** `qMass ≤ (2N + 1) e^{N τ(μ)}`. -/
theorem qMass_le {k : ℝ} (hk : 0 < k) {μ : ComplexVec3} (hμ : cdot μ μ = (k : ℂ) ^ 2)
    (N : ℕ) : qMass k μ N ≤ (2 * N + 1) * Real.exp (N * cgoTau μ k) := by
  have hτ := cgoTau_nonneg hk hμ
  have h1 : (1 : ℝ) ≤ (2 * N + 1) * Real.exp (N * cgoTau μ k) := by
    have he : 1 ≤ Real.exp (N * cgoTau μ k) := Real.one_le_exp (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  unfold qMass
  by_cases him : μ.im = 0
  · simp only [qSet, qWt, him, ↓reduceIte, Finset.sum_singleton, norm_one]
    exact h1
  · simp only [qSet, qWt, him, ↓reduceIte]
    have hM : 0 < 2 * N + 1 := by omega
    calc ∑ j ∈ range (2 * N + 1), ‖quadWeight (2 * N + 1) N (cgoTau μ k) j‖
        ≤ ∑ _j ∈ range (2 * N + 1),
            ((2 * N + 1 : ℕ) : ℝ)⁻¹ * ((2 * N + 1) * Real.exp (N * cgoTau μ k)) :=
          Finset.sum_le_sum fun j _ => norm_quadWeight_le hM hτ j
      _ = (2 * N + 1) * Real.exp (N * cgoTau μ k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ (by positivity), one_mul]

/-- **The data sum is Lipschitz in the data on `S² × S²`.** -/
theorem norm_dataSum_sub_le {k : ℝ} (hk : 0 < k) {μ' μ : ComplexVec3}
    (hμ' : cdot μ' μ' = (k : ℂ) ^ 2) (hμ : cdot μ μ = (k : ℂ) ^ 2) {A A' : R3 → R3 → ℂ} {δ : ℝ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - A' ω θ‖ ≤ δ) (N : ℕ) :
    ‖dataSum k μ' μ N A - dataSum k μ' μ N A'‖ ≤ qMass k μ' N * qMass k μ N * δ := by
  unfold dataSum qMass
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ i ∈ qSet μ' N, (∑ j ∈ qSet μ N,
          qWt k μ' N i * qWt k μ N j * A (-qDir k μ' N i) (qDir k μ N j) -
        ∑ j ∈ qSet μ N, qWt k μ' N i * qWt k μ N j * A' (-qDir k μ' N i) (qDir k μ N j))‖
      ≤ ∑ i ∈ qSet μ' N, ∑ j ∈ qSet μ N, ‖qWt k μ' N i‖ * ‖qWt k μ N j‖ * δ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [← mul_sub, norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left (hA _ _ ?_ (qDir_unit hk hμ N j)) (by positivity)
        rw [norm_neg]
        exact qDir_unit hk hμ' N i
    _ = (∑ i ∈ qSet μ' N, ‖qWt k μ' N i‖) * (∑ j ∈ qSet μ N, ‖qWt k μ N j‖) * δ := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]

end Lipschitz

/-! ### Section 2: finite-`N` error for exact data, and the noisy pairing -/

section Noisy

/-- The finite-`N` error bound for exact data (constants `cP = ‖pairCLM η‖`,
`cU = ‖physTotalCLM‖`). -/
def exactPairErr (k R : ℝ) (X : Set R3) (cP cU : ℝ) (μ' μ : ComplexVec3) (N : ℕ) : ℝ :=
  cP * cU * (sqrtVol X ^ 2 * (qErr k R μ' N * Real.exp (‖μ.im‖ * R) +
    (Real.exp (‖μ'.im‖ * R) + qErr k R μ' N) * qErr k R μ N))

theorem exactPairErr_nonneg (k R : ℝ) (X : Set R3) {cP cU : ℝ} (hP : 0 ≤ cP) (hU : 0 ≤ cU)
    (μ' μ : ComplexVec3) (N : ℕ) : 0 ≤ exactPairErr k R X cP cU μ' μ N := by
  unfold exactPairErr
  have := qErr_nonneg k R μ' N
  have := qErr_nonneg k R μ N
  positivity

/-- `exactPairErr → 0` along any cut `N(t) → ∞`. -/
theorem tendsto_exactPairErr (k R : ℝ) (X : Set R3) (cP cU : ℝ) (μ' μ : ComplexVec3)
    {ι : Type*} {l : Filter ι} {Nf : ι → ℕ} (hN : Tendsto Nf l atTop) :
    Tendsto (fun t => exactPairErr k R X cP cU μ' μ (Nf t)) l (𝓝 0) := by
  have hE := (tendsto_qErr k R μ).comp hN
  have hE' := (tendsto_qErr k R μ').comp hN
  have := (((hE'.mul_const (Real.exp (‖μ.im‖ * R))).add
    ((hE'.const_add (Real.exp (‖μ'.im‖ * R))).mul hE)).const_mul (sqrtVol X ^ 2)).const_mul
      (cP * cU)
  simpa [exactPairErr, Function.comp_def] using this

/-- **Finite-`N` error for exact data.** -/
theorem norm_dataSum_farFieldData_sub_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {μ' μ : ComplexVec3} (hμ' : cdot μ' μ' = (k : ℂ) ^ 2) (hμ : cdot μ μ = (k : ℂ) ^ 2)
    (N : ℕ) :
    ‖dataSum k μ' μ N (farFieldData k hX hR hXsub η) -
        ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * cwPair k hX hR hXsub η μ' μ‖ ≤
      k ^ 2 / (4 * Real.pi) * exactPairErr k R X ‖pairCLM η‖
        ‖physTotalCLM k hX hR hXsub η hunit‖ μ' μ N := by
  have hc : (0 : ℝ) ≤ k ^ 2 / (4 * Real.pi) := by positivity
  have h := norm_smul_bilin_sub_le (pairCLM η) (physTotalCLM k hX hR hXsub η hunit) hc
    (sqrtVol_nonneg X) (qErr_nonneg k R μ' N)
    (norm_cgoPlaneWaveL2_sub_qHerglotzL2_le hk hX hXsub hμ' N)
    (norm_cgoPlaneWaveL2_sub_qHerglotzL2_le hk hX hXsub hμ N)
    (norm_cgoPlaneWaveL2_le hX hXsub μ) (norm_cgoPlaneWaveL2_le hX hXsub μ')
  rw [norm_sub_rev, cwPair, wavePair_eq_pairCLM hX hR hXsub η hunit,
    ← qHerglotz_pairing_eq_dataSum k hX hR hXsub η hunit μ' μ N]
  refine h.trans (le_of_eq ?_)
  unfold exactPairErr
  ring

/-- The truncated pairing `(4π/k²) dataSum k μ' μ N A`. -/
def noisyPair (k : ℝ) (A : R3 → R3 → ℂ) (μ' μ : ComplexVec3) (N : ℕ) : ℂ :=
  ((4 * Real.pi / k ^ 2 : ℝ) : ℂ) * dataSum k μ' μ N A

/-- **Noisy pairing error at a fixed cut `N`.** -/
theorem norm_noisyPair_sub_cwPair_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {μ' μ : ComplexVec3} (hμ' : cdot μ' μ' = (k : ℂ) ^ 2) (hμ : cdot μ μ = (k : ℂ) ^ 2)
    {A : R3 → R3 → ℂ} {δ : ℝ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    (N : ℕ) :
    ‖noisyPair k A μ' μ N - cwPair k hX hR hXsub η μ' μ‖ ≤
      4 * Real.pi / k ^ 2 * (qMass k μ' N * qMass k μ N * δ) +
        exactPairErr k R X ‖pairCLM η‖ ‖physTotalCLM k hX hR hXsub η hunit‖ μ' μ N := by
  have hc : (0 : ℝ) ≤ 4 * Real.pi / k ^ 2 := by positivity
  have hcc : (4 * Real.pi / k ^ 2) * (k ^ 2 / (4 * Real.pi)) = 1 := by field_simp
  have hcc' : ((4 * Real.pi / k ^ 2 : ℝ) : ℂ) * ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hcc, Complex.ofReal_one]
  have h1 := norm_dataSum_sub_le hk hμ' hμ hA N
  have h2 := norm_dataSum_farFieldData_sub_le hk hX hR hXsub η hunit hμ' hμ N
  have hsplit : noisyPair k A μ' μ N - cwPair k hX hR hXsub η μ' μ =
      ((4 * Real.pi / k ^ 2 : ℝ) : ℂ) *
          (dataSum k μ' μ N A - dataSum k μ' μ N (farFieldData k hX hR hXsub η)) +
        ((4 * Real.pi / k ^ 2 : ℝ) : ℂ) *
          (dataSum k μ' μ N (farFieldData k hX hR hXsub η) -
            ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * cwPair k hX hR hXsub η μ' μ) := by
    unfold noisyPair
    linear_combination (cwPair k hX hR hXsub η μ' μ) * hcc'
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have h2' : 4 * Real.pi / k ^ 2 *
      ‖dataSum k μ' μ N (farFieldData k hX hR hXsub η) -
        ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * cwPair k hX hR hXsub η μ' μ‖ ≤
      exactPairErr k R X ‖pairCLM η‖ ‖physTotalCLM k hX hR hXsub η hunit‖ μ' μ N := by
    refine (mul_le_mul_of_nonneg_left h2 hc).trans (le_of_eq ?_)
    rw [← mul_assoc, hcc, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hc) h2'

end Noisy

/-! ### Section 3: the cut `N(δ)` and the Hölder noise term -/

section Cut

/-- The exponent `c = τ(μ') + τ(μ) + 1` of the cut. -/
def cutExp (k : ℝ) (μ' μ : ComplexVec3) : ℝ := cgoTau μ' k + cgoTau μ k + 1

/-- **The cut** `N(δ) = ⌊log(1/δ) / (2c)⌋₊`. -/
def noisyCut (k : ℝ) (μ' μ : ComplexVec3) (δ : ℝ) : ℕ :=
  ⌊Real.log δ⁻¹ / (2 * cutExp k μ' μ)⌋₊

theorem one_le_cutExp {k : ℝ} (hk : 0 < k) {μ' μ : ComplexVec3}
    (hμ' : cdot μ' μ' = (k : ℂ) ^ 2) (hμ : cdot μ μ = (k : ℂ) ^ 2) : 1 ≤ cutExp k μ' μ := by
  unfold cutExp
  linarith [cgoTau_nonneg hk hμ', cgoTau_nonneg hk hμ]

/-- Pure real step: `(2N + 1)² e^{-u/2} ≤ 64 e^{-u/4}` when `N ≤ u/(2c)`, `c ≥ 1`, `u ≥ 0`. -/
theorem sq_mul_exp_le {u c n : ℝ} (hu : 0 ≤ u) (hc : 1 ≤ c) (hn0 : 0 ≤ n)
    (hn : n ≤ u / (2 * c)) :
    (2 * n + 1) ^ 2 * Real.exp (-(u / 2)) ≤ 64 * Real.exp (-(u / 4)) := by
  have hc0 : 0 < c := by linarith
  have h2n : 2 * n + 1 ≤ u + 1 := by
    have h1 : 2 * n ≤ u / c := by
      have := mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2)
      calc 2 * n ≤ 2 * (u / (2 * c)) := this
        _ = u / c := by field_simp
    have h2 : u / c ≤ u := div_le_self hu hc
    linarith
  have hexp : u + 1 ≤ 8 * Real.exp (u / 8) := by
    have := Real.add_one_le_exp (u / 8)
    linarith
  have hpos : 0 ≤ 2 * n + 1 := by linarith
  have hsq : (2 * n + 1) ^ 2 ≤ 64 * Real.exp (u / 4) := by
    have h := pow_le_pow_left₀ hpos (h2n.trans hexp) 2
    calc (2 * n + 1) ^ 2 ≤ (8 * Real.exp (u / 8)) ^ 2 := h
      _ = 64 * Real.exp (u / 4) := by
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
          ring_nf
  calc (2 * n + 1) ^ 2 * Real.exp (-(u / 2))
      ≤ 64 * Real.exp (u / 4) * Real.exp (-(u / 2)) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = 64 * Real.exp (-(u / 4)) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

/-- **The noise term at the cut:** `qMass' qMass δ ≤ 64 δ^{1/4}` for `0 < δ ≤ 1`,
uniformly in the directions. -/
theorem qMass_mul_qMass_noisyCut_le {k : ℝ} (hk : 0 < k) {μ' μ : ComplexVec3}
    (hμ' : cdot μ' μ' = (k : ℂ) ^ 2) (hμ : cdot μ μ = (k : ℂ) ^ 2) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    qMass k μ' (noisyCut k μ' μ δ) * qMass k μ (noisyCut k μ' μ δ) * δ ≤
      64 * δ ^ (1 / 4 : ℝ) := by
  obtain ⟨u, hu⟩ : ∃ u, u = Real.log δ⁻¹ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact Real.log_nonneg (one_le_inv₀ hδ |>.mpr hδ1)
  have hδu : δ = Real.exp (-u) := by
    rw [hu, Real.log_inv, neg_neg, Real.exp_log hδ]
  have hc := one_le_cutExp hk hμ' hμ
  obtain ⟨n, hn⟩ : ∃ n, n = noisyCut k μ' μ δ := ⟨_, rfl⟩
  rw [← hn]
  have hnle : (n : ℝ) ≤ u / (2 * cutExp k μ' μ) := by
    rw [hn, noisyCut, ← hu]
    exact Nat.floor_le (by positivity)
  have hτ' := cgoTau_nonneg hk hμ'
  have hτ := cgoTau_nonneg hk hμ
  have hm' := qMass_le hk hμ' n
  have hm := qMass_le hk hμ n
  have hexp : Real.exp (n * cgoTau μ' k) * Real.exp (n * cgoTau μ k) ≤ Real.exp (u / 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hc0 : 0 < cutExp k μ' μ := by linarith
    have : (n : ℝ) * cutExp k μ' μ ≤ u / 2 := by
      have := mul_le_mul_of_nonneg_right hnle hc0.le
      calc (n : ℝ) * cutExp k μ' μ ≤ u / (2 * cutExp k μ' μ) * cutExp k μ' μ := this
        _ = u / 2 := by field_simp
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (n : ℝ) * cgoTau μ' k + n * cgoTau μ k ≤ n * cutExp k μ' μ := by
          unfold cutExp
          nlinarith
      _ ≤ u / 2 := this
  have hrpow : δ ^ (1 / 4 : ℝ) = Real.exp (-(u / 4)) := by
    rw [hδu, ← Real.exp_mul]
    ring_nf
  rw [hrpow]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hkey := sq_mul_exp_le hu0 hc hn0 hnle
  have hmm : qMass k μ' n * qMass k μ n ≤ (2 * n + 1) ^ 2 * Real.exp (u / 2) := by
    calc qMass k μ' n * qMass k μ n
        ≤ ((2 * n + 1) * Real.exp (n * cgoTau μ' k)) *
            ((2 * n + 1) * Real.exp (n * cgoTau μ k)) :=
          mul_le_mul hm' hm (qMass_nonneg k μ n) (by positivity)
      _ = (2 * n + 1) ^ 2 * (Real.exp (n * cgoTau μ' k) * Real.exp (n * cgoTau μ k)) := by ring
      _ ≤ (2 * n + 1) ^ 2 * Real.exp (u / 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  calc qMass k μ' n * qMass k μ n * δ ≤ (2 * n + 1) ^ 2 * Real.exp (u / 2) * δ :=
        mul_le_mul_of_nonneg_right hmm hδ.le
    _ = (2 * n + 1) ^ 2 * Real.exp (-(u / 2)) := by
        rw [hδu, mul_assoc, ← Real.exp_add]
        ring_nf
    _ ≤ 64 * Real.exp (-(u / 4)) := hkey

/-- `N(δ) → ∞` as `δ → 0⁺`. -/
theorem tendsto_noisyCut {k : ℝ} (hk : 0 < k) {μ' μ : ComplexVec3}
    (hμ' : cdot μ' μ' = (k : ℂ) ^ 2) (hμ : cdot μ μ = (k : ℂ) ^ 2) :
    Tendsto (noisyCut k μ' μ) (𝓝[>] 0) atTop := by
  have hc : 0 < 2 * cutExp k μ' μ := by linarith [one_le_cutExp hk hμ' hμ]
  have hlog : Tendsto (fun δ : ℝ => Real.log δ⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  exact tendsto_nat_floor_atTop.comp (hlog.atTop_div_const hc)

/-- **Noisy complex-wave pairing, explicit.** For data `A` within `δ ∈ (0, 1]` of the far field of
`η` on `S² × S²`, the truncated pairing at the cut `N(δ)` satisfies
`‖noisyPair A N(δ) - cwPair μ' μ‖ ≤ (4π/k²) · 64 δ^{1/4} + exactPairErr N(δ)`. -/
theorem norm_noisyPair_noisyCut_sub_cwPair_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {μ' μ : ComplexVec3} (hμ' : cdot μ' μ' = (k : ℂ) ^ 2) (hμ : cdot μ μ = (k : ℂ) ^ 2)
    {A : R3 → R3 → ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ‖noisyPair k A μ' μ (noisyCut k μ' μ δ) - cwPair k hX hR hXsub η μ' μ‖ ≤
      4 * Real.pi / k ^ 2 * (64 * δ ^ (1 / 4 : ℝ)) +
        exactPairErr k R X ‖pairCLM η‖ ‖physTotalCLM k hX hR hXsub η hunit‖ μ' μ
          (noisyCut k μ' μ δ) := by
  have hc : (0 : ℝ) ≤ 4 * Real.pi / k ^ 2 := by positivity
  refine (norm_noisyPair_sub_cwPair_le hk hX hR hXsub η hunit hμ' hμ hA _).trans ?_
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left (qMass_mul_qMass_noisyCut_le hk hμ' hμ hδ hδ1) hc) _

/-- **Convergence, uniform over the data.** The bound of
`norm_noisyPair_noisyCut_sub_cwPair_le` (which depends on `δ` only, not on the noisy data `A`)
tends to `0` as `δ → 0⁺`. -/
theorem tendsto_noisyPairBound {k : ℝ} (hk : 0 < k) (R : ℝ) (X : Set R3) (cP cU : ℝ)
    {μ' μ : ComplexVec3} (hμ' : cdot μ' μ' = (k : ℂ) ^ 2) (hμ : cdot μ μ = (k : ℂ) ^ 2) :
    Tendsto (fun δ : ℝ => 4 * Real.pi / k ^ 2 * (64 * δ ^ (1 / 4 : ℝ)) +
        exactPairErr k R X cP cU μ' μ (noisyCut k μ' μ δ)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun δ : ℝ => δ ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_exactPairErr k R X cP cU μ' μ (tendsto_noisyCut hk hμ' hμ)
  simpa using ((h1.const_mul 64).const_mul (4 * Real.pi / k ^ 2)).add h2

end Cut

end MathlibExt.Analysis.Scattering.NoisyDataPair3D
