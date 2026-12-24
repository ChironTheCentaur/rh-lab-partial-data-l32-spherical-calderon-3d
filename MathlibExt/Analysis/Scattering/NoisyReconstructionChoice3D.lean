/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D

/-!
# The noisy data-only reconstruction with parameters chosen from `δ` (rung NS-5c)

`NoisyReconstructionAdmissible3D` (NS-5a) bounds the data-only reconstruction `dataRecon` for every
CGO size `s`, face cut `Ξ` and noise level `δ`; `NoisyFaceConstantsExplicit3D` (NS-5b) writes the
face constants of that bound as closed forms in `s`. This file chooses the parameters from `δ`:

`t(δ) = (log 1/δ)^{1/3}`, `s = t(δ)`, `Ξ = t(δ)²`, `G = trueHBound(s, Ξ)`, `N = N_S(δ)` (NS-2),

and proves that the resulting error bound `ω(δ)` (an explicit closed form) tends to `0` as `δ → 0⁺`,
for cutoff cubes `a > 10R`.

## Why `a > 10R` and `Ξ = s²`

The face tails beyond `Ξ` decay like `e^{-π(a - 2R)Ξ/4}` while the a-priori bound `G` of the
true `h` on the ball `|ξ| ≤ Ξ` grows like `e^{2πRΞ}`; their product decays iff
`π(a - 2R)/4 > 2πR`, i.e. `a > 10R`. With `Ξ = s²` the net decay `e^{-γ s²}`,
`γ = π(a - 2R)/4 - 2πR > 0`, beats every
`e^{Ks}` coming from the CGO size, so no constant has to be tracked in the choice. The noise
amplification is at most `e^{K s²} = e^{K (log 1/δ)^{2/3}}`, beaten by `δ^{1/4}` and by the
quadrature decay `e^{-N}`, `N ≈ log(1/δ)/log log(1/δ)`.

## Main results

* `ExpQ` and its closure lemmas: eventually `0 ≤ f t ≤ C e^{K t}`.
* `omegaSX`: the NS-5a bound with the face constants replaced by the NS-5b closed forms;
  `norm_dataRecon_sub_fourier_le_omegaSX`: the reconstruction error is at most `omegaSX`.
* `omega`: the explicit rate `ω(δ) = omegaSX(t(δ), t(δ)², δ)`.
* `norm_dataRecon_sub_fourier_le_omega` (**headline**): for every passive `‖η‖_∞ ≤ M` and
  measurable data `A` within `δ` of the far field, once `t(δ) ≥ t₀` (explicit):
  `|dataRecon_δ(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ ω(δ)`.
* `tendsto_omega` (**headline**): `ω(δ) → 0` as `δ → 0⁺` (`a > 10R`).

## Scope

The rate is dominated by the exact-data term `L⁴k²M²/(2πs - Lk²M) ≈ (log 1/δ)^{-1/3}`; no claim of
optimality (Mandache: log type is optimal; this is log type with exponent `1/3`). This is a
formalization of known mathematics (Isaev–Novikov, Novikov), not a new stability estimate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Laplacian FourierTransform

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
open MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D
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
open MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D
open MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature
open MathlibExt.Analysis.Scattering.NoisyDataPair3D
open MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D
open MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D
open MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D
open MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D

/-! ### Section 1: functions of at most exponential type -/

section ExpType

/-- `f` is eventually nonnegative and at most `C e^{K t}`. -/
def ExpQ (f : ℝ → ℝ) : Prop :=
  ∃ C K : ℝ, ∀ᶠ t in atTop, 0 ≤ f t ∧ f t ≤ C * Real.exp (K * t)

theorem mul_exp_le_abs {C K K' t : ℝ} (ht : 0 ≤ t) (hK : K ≤ K') :
    C * Real.exp (K * t) ≤ |C| * Real.exp (K' * t) := by
  have h1 : Real.exp (K * t) ≤ Real.exp (K' * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK ht)
  calc C * Real.exp (K * t) ≤ |C| * Real.exp (K * t) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * Real.exp (K' * t) := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)

theorem expQ_const {c : ℝ} (hc : 0 ≤ c) : ExpQ fun _ => c :=
  ⟨c, 0, Eventually.of_forall fun t => ⟨hc, by simp⟩⟩

theorem expQ_exp_affine (α β : ℝ) : ExpQ fun t => Real.exp (α * t + β) :=
  ⟨Real.exp β, α, Eventually.of_forall fun t =>
    ⟨(Real.exp_pos _).le, le_of_eq (by rw [← Real.exp_add, add_comm])⟩⟩

theorem expQ_add {f g : ℝ → ℝ} (hf : ExpQ f) (hg : ExpQ g) : ExpQ fun t => f t + g t := by
  obtain ⟨C1, K1, h1⟩ := hf
  obtain ⟨C2, K2, h2⟩ := hg
  refine ⟨|C1| + |C2|, |K1| + |K2|, ?_⟩
  filter_upwards [h1, h2, eventually_ge_atTop 0] with t a b ht
  refine ⟨add_nonneg a.1 b.1, ?_⟩
  have e1 := mul_exp_le_abs (C := C1) ht (show K1 ≤ |K1| + |K2| by
    linarith [le_abs_self K1, abs_nonneg K2])
  have e2 := mul_exp_le_abs (C := C2) ht (show K2 ≤ |K1| + |K2| by
    linarith [le_abs_self K2, abs_nonneg K1])
  linarith [a.2, b.2]

theorem expQ_mul {f g : ℝ → ℝ} (hf : ExpQ f) (hg : ExpQ g) : ExpQ fun t => f t * g t := by
  obtain ⟨C1, K1, h1⟩ := hf
  obtain ⟨C2, K2, h2⟩ := hg
  refine ⟨|C1| * |C2|, |K1| + |K2|, ?_⟩
  filter_upwards [h1, h2, eventually_ge_atTop 0] with t a b ht
  refine ⟨mul_nonneg a.1 b.1, ?_⟩
  have e1 := (a.2).trans (mul_exp_le_abs (C := C1) ht (le_abs_self K1))
  have e2 := (b.2).trans (mul_exp_le_abs (C := C2) ht (le_abs_self K2))
  calc f t * g t ≤ (|C1| * Real.exp (|K1| * t)) * (|C2| * Real.exp (|K2| * t)) :=
        mul_le_mul e1 e2 b.1 (a.1.trans e1)
    _ = |C1| * |C2| * Real.exp ((|K1| + |K2|) * t) := by
        rw [add_mul, Real.exp_add]; ring

theorem expQ_mono {f g : ℝ → ℝ} (hg : ExpQ g) (hfg : ∀ᶠ t in atTop, 0 ≤ f t ∧ f t ≤ g t) :
    ExpQ f := by
  obtain ⟨C, K, h⟩ := hg
  exact ⟨C, K, by filter_upwards [h, hfg] with t a b using ⟨b.1, b.2.trans a.2⟩⟩

/-- **An exponential-type function times `e^{-γ t²}` tends to `0`.** -/
theorem expQ_tendsto_mul_exp_neg_sq {f : ℝ → ℝ} (hf : ExpQ f) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t => f t * Real.exp (-(γ * t ^ 2))) atTop (𝓝 0) := by
  obtain ⟨C, K, h⟩ := hf
  have hlim : Tendsto (fun t => |C| * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul |C|
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [h] with t a using mul_nonneg a.1 (Real.exp_pos _).le
  · filter_upwards [h, eventually_ge_atTop ((|K| + 1) / γ), eventually_ge_atTop 0]
      with t a ht ht0
    have h1 : f t ≤ |C| * Real.exp (|K| * t) := a.2.trans (mul_exp_le_abs ht0 (le_abs_self K))
    have h2 : |K| * t - γ * t ^ 2 ≤ -t := by
      have : |K| + 1 ≤ γ * t := by rwa [div_le_iff₀ hγ, mul_comm] at ht
      nlinarith
    calc f t * Real.exp (-(γ * t ^ 2)) ≤ |C| * Real.exp (|K| * t) * Real.exp (-(γ * t ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = |C| * Real.exp (|K| * t - γ * t ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ |C| * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (abs_nonneg C)

/-- `x² ≤ e^{2x}` for `x ≥ 0`. -/
theorem sq_le_exp_two_mul {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ Real.exp (2 * x) := by
  have h := Real.add_one_le_exp x
  have h2 : x ^ 2 ≤ Real.exp x ^ 2 := pow_le_pow_left₀ hx (by linarith) 2
  rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at h2

end ExpType

/-! ### Section 2: the explicit bound at parameters `s, Ξ` -/

section Bound

/-- The tolerance `trueResid` with the face constants replaced by their closed forms. -/
def trueResidS (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) (L r Cχ : ℝ) (ξ₀ : R3)
    (s Ξ εn : ℝ) : ℝ :=
  εn * (2 + (k ^ 2 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ) * faceMassS k ξ₀ L r a R Cχ s) +
    k ^ 2 * M * physTotalBound k hR M X * sqrtVol X ^ 2 * Real.exp (2 * Real.pi * R * Ξ) *
      trueHConst R L M X (cgoVec2 ξ₀ k s) * faceTailS k ξ₀ L r a R Cχ s Ξ

/-- **The explicit error bound at parameters `s, Ξ` and noise level `δ`**: the NS-5a bound with
`faceMassBound`, `faceTail` replaced by the closed forms `faceMassS`, `faceTailS`. -/
def omegaSX (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) (L r Cχ : ℝ) (ξ₀ : R3)
    (s Ξ δ : ℝ) : ℝ :=
  reconErrBound k L s M (sqrtVol X) (Real.exp (‖(cgoVec1Neg ξ₀ k s).im‖ * R))
    (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R)) (invConst R (cgoVec2 ξ₀ k s) (faddeevQM k L s M))
    (faceMassS k ξ₀ L r a R Cχ s) (faceTailS k ξ₀ L r a R Cχ s Ξ) (physTotalBound k hR M X)
    (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ)
    (trueResidS k a R hR M X L r Cχ ξ₀ s Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
    (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)

/-- `reconErrBound` is monotone in the face mass `F`, the face tail `T` and the tolerance `ε`. -/
theorem reconErrBound_mono {k L s M v e₁ e₂ κ F T Λ εn ε G F' T' ε' : ℝ} (hM : 0 ≤ M)
    (hv : 0 ≤ v) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hκ : 0 ≤ κ) (hF : 0 ≤ F) (hT : 0 ≤ T)
    (hΛ : 0 ≤ Λ) (hεn : 0 ≤ εn) (hε : 0 ≤ ε) (hG : 0 ≤ G) (hFF : F ≤ F') (hTT : T ≤ T')
    (hεε : ε ≤ ε') :
    reconErrBound k L s M v e₁ e₂ κ F T Λ εn ε G ≤
      reconErrBound k L s M v e₁ e₂ κ F' T' Λ εn ε' G := by
  have hF' := hF.trans hFF
  have hε' := hε.trans hεε
  unfold reconErrBound
  gcongr

theorem invConst_nonneg_of_lt_one (R : ℝ) (ζ : ComplexVec3) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    0 ≤ invConst R ζ q := by
  unfold invConst
  have : 0 < 1 - q := by linarith
  positivity

/-- **The reconstruction error is at most the explicit `omegaSX`.** Hypotheses as in NS-5a, plus a
bound `Cχ` for `|Δχ|` and `|∂_j χ|`. -/
theorem norm_dataRecon_sub_fourier_le_omegaSX {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 ≤ M) (η : LInfR3 X) (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im)
    (hηM : ‖η‖ ≤ M) (ξ₀ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ‖dataRecon k a hL χ ξ₀ hs Ξ (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)
          (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
          (uniformCut k (dirBound k Ξ ξ₀ s) δ) A -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      omegaSX k a R hR M X L r Cχ ξ₀ s Ξ δ := by
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by unfold dirBound; positivity
  have hεn := noiseErr_nonneg hk hR hM X hS0 hδ.le
  have hsbig : L * k ^ 2 * M / (2 * Real.pi) < s := lt_of_threshold hL hs le_rfl hsM
  have hq0 : 0 ≤ faddeevQM k L s M := by unfold faddeevQM; positivity
  have hq1 := faddeevQM_lt_one hs hsbig
  have hFM := faceMassBound_le_faceMassS hk ξ₀ hs hL hr.le hrL.le hχs hΔ hD hR.le hRa
  have hFT := faceTail_le_faceTailS hk ξ₀ hs hL hr.le hrL.le hχs hΔ hD hR.le hRa Ξ
  have hF0 := faceMassBound_nonneg hk (admissible_cgoVec2 ξ₀ k hs) hL hr hrL hχ hχc hχs hR.le hRa
  have hT0 := faceTail_nonneg hk.le hRa (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ
  have hG0 := trueHBound_nonneg R L hM X (cgoVec2 ξ₀ k s) Ξ
  have hCh := trueHConst_nonneg R L hM X (cgoVec2 ξ₀ k s)
  have hΛ := physTotalBound_nonneg hk hR hM X
  have hv := sqrtVol_nonneg X
  have hres0 := trueResid_nonneg hk hR hRa hM X hL hr hrL hχ hχc hχs ξ₀ hs Ξ hεn
  refine (norm_dataRecon_sub_fourier_le_uncond hk hX hR hXsub hM η hp hηM ξ₀ hs hL hRL hsM hr hrL
    hχ hχc hχs hχa hRa hΞ hAm hδ hδ1 hA).trans ?_
  unfold omegaSX
  refine reconErrBound_mono hM hv (Real.exp_pos _).le (Real.exp_pos _).le
    (invConst_nonneg_of_lt_one R _ hq0 hq1) hF0 hT0 hΛ hεn hres0 hG0 hFM hFT ?_
  unfold trueResid trueResidS
  have hE := (Real.exp_pos (2 * Real.pi * R * Ξ)).le
  gcongr

end Bound

/-! ### Section 3: the choice `s = t(δ)`, `Ξ = t(δ)²` -/

section Choice

/-- **The parameter** `t(δ) = (log 1/δ)^{1/3}`: the reconstruction uses `s = t(δ)`, `Ξ = t(δ)²`. -/
def choiceT (δ : ℝ) : ℝ := Real.log δ⁻¹ ^ (1 / 3 : ℝ)

/-- **The explicit rate** `ω(δ) = omegaSX(t(δ), t(δ)², δ)`. -/
def omega (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) (L r Cχ : ℝ) (ξ₀ : R3) (δ : ℝ) : ℝ :=
  omegaSX k a R hR M X L r Cχ ξ₀ (choiceT δ) (choiceT δ ^ 2) δ

/-- The explicit threshold on `t(δ)`: `t ≥ max(1, L k² M/π, k/π)` (so `s ≥ L k² M/π`, `Ξ ≥ k/π`). -/
def choiceT₀ (k L M : ℝ) : ℝ := max 1 (max (L * k ^ 2 * M / Real.pi) (k / Real.pi))

theorem one_le_choiceT₀ (k L M : ℝ) : 1 ≤ choiceT₀ k L M := le_max_left _ _

/-- **HEADLINE (NS-5c), explicit bound.** For a passive contrast `‖η‖_∞ ≤ M` on `X ⊆ B̄(0,R)`,
measurable data `A` within `δ ∈ (0, 1]` of the far field, and `t(δ) ≥ choiceT₀` (i.e.
`δ ≤ exp(-choiceT₀³)`): the data-only reconstruction with `s = t(δ)`, `Ξ = t(δ)²`, the uniform cut,
`G = trueHBound` and `ε = trueResid(noiseErr)` satisfies
`|dataRecon(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ ω(δ)`. -/
theorem norm_dataRecon_sub_fourier_le_omega {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 ≤ M) (η : LInfR3 X) (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im)
    (hηM : ‖η‖ ≤ M) (ξ₀ : R3) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r)
    (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (ht : choiceT₀ k L M ≤ choiceT δ)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ∃ hs : 0 < choiceT δ,
      ‖dataRecon k a hL χ ξ₀ hs (choiceT δ ^ 2)
          (trueHBound R L M X (cgoVec2 ξ₀ k (choiceT δ)) (choiceT δ ^ 2))
          (trueResid k a R hR M X hL χ ξ₀ hs (choiceT δ ^ 2)
            (noiseErr k R hR M X (dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ)) δ))
          (uniformCut k (dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ)) δ) A -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      omega k a R hR M X L r Cχ ξ₀ δ := by
  have h1 : 1 ≤ choiceT δ := (one_le_choiceT₀ k L M).trans ht
  have hs : 0 < choiceT δ := by linarith
  refine ⟨hs, ?_⟩
  have hsM : L * k ^ 2 * M / Real.pi ≤ choiceT δ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have hkπ : k / Real.pi ≤ choiceT δ := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have hΞ : k / Real.pi ≤ choiceT δ ^ 2 := hkπ.trans (by nlinarith)
  exact norm_dataRecon_sub_fourier_le_omegaSX hk hX hR hXsub hM η hp hηM ξ₀ hs hL hRL hsM hr hrL
    hχ hχc hχs hχa hRa hΔ hD hΞ hAm hδ hδ1 hA

end Choice

/-! ### Section 4: `ω(δ) → 0` -/

section Limit

/-- **Splitting the bound** into a noise part, a face-tail part and the exact-data rate. With
`G = Ch E`, `T = D Tp`, `E ≥ 1`, `E D = X₀`, `D ≤ X₀`:
`reconErrBound ≤ εn (E Ψ) + Φ X₀ + L⁴k²M²/(2πs - Lk²M)`. -/
theorem reconErrBound_le_split {k L s M v e₁ e₂ κ F Λ εn Ch E D Tp X₀ : ℝ} (hM : 0 ≤ M)
    (hv : 0 ≤ v) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hκ : 0 ≤ κ) (hF : 0 ≤ F) (hΛ : 0 ≤ Λ)
    (hεn : 0 ≤ εn) (_hCh : 0 ≤ Ch) (hTp : 0 ≤ Tp) (hE : 1 ≤ E) (hED : E * D = X₀)
    (hD : D ≤ X₀) :
    reconErrBound k L s M v e₁ e₂ κ F (D * Tp) Λ εn
        (εn * (2 + (k ^ 2 * (Ch * E)) * F) + k ^ 2 * M * Λ * v ^ 2 * E * Ch * (D * Tp))
        (Ch * E) ≤
      εn * (E * ((1 + k ^ 2 * Ch * F) +
          M * (v * e₁) * (κ * (k ^ 2 * v * ((3 + 2 * (k ^ 2 * Ch * F)) * F))))) +
        M * (v * e₁) * (κ * (k ^ 2 * v * (k ^ 2 * M * Λ * v ^ 2 * Ch * Tp * F +
          M * v * (Λ * (v * (e₂ + k ^ 2 * Ch * F))) * Tp))) * X₀ +
        L ^ 4 * k ^ 2 * M ^ 2 / (2 * Real.pi * s - L * k ^ 2 * M) := by
  have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
  have key : reconErrBound k L s M v e₁ e₂ κ F (D * Tp) Λ εn
        (εn * (2 + (k ^ 2 * (Ch * E)) * F) + k ^ 2 * M * Λ * v ^ 2 * E * Ch * (D * Tp))
        (Ch * E) =
      εn * ((1 + k ^ 2 * (Ch * E) * F) +
          M * (v * e₁) * (κ * (k ^ 2 * v * ((3 + 2 * (k ^ 2 * (Ch * E) * F)) * F)))) +
        M * (v * e₁) * (κ * (k ^ 2 * v * (k ^ 2 * M * Λ * v ^ 2 * Ch * Tp * F * (E * D) +
          M * v * (Λ * (v * e₂)) * Tp * D + M * v * (Λ * (v * (k ^ 2 * Ch * F))) * Tp * (E * D)))) +
        L ^ 4 * k ^ 2 * M ^ 2 / (2 * Real.pi * s - L * k ^ 2 * M) := by
    unfold reconErrBound; ring
  rw [key, hED]
  have hc : 0 ≤ M * (v * e₁) * (κ * (k ^ 2 * v)) := by positivity
  have hP : (1 + k ^ 2 * (Ch * E) * F) +
        M * (v * e₁) * (κ * (k ^ 2 * v * ((3 + 2 * (k ^ 2 * (Ch * E) * F)) * F))) ≤
      E * ((1 + k ^ 2 * Ch * F) +
        M * (v * e₁) * (κ * (k ^ 2 * v * ((3 + 2 * (k ^ 2 * Ch * F)) * F)))) := by
    have e : E * ((1 + k ^ 2 * Ch * F) +
          M * (v * e₁) * (κ * (k ^ 2 * v * ((3 + 2 * (k ^ 2 * Ch * F)) * F)))) -
        ((1 + k ^ 2 * (Ch * E) * F) +
          M * (v * e₁) * (κ * (k ^ 2 * v * ((3 + 2 * (k ^ 2 * (Ch * E) * F)) * F)))) =
        (E - 1) * (1 + 3 * (M * (v * e₁) * (κ * (k ^ 2 * v)) * F)) := by ring
    have : 0 ≤ (E - 1) * (1 + 3 * (M * (v * e₁) * (κ * (k ^ 2 * v)) * F)) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have hW : M * (v * e₁) * (κ * (k ^ 2 * v * (k ^ 2 * M * Λ * v ^ 2 * Ch * Tp * F * X₀ +
          M * v * (Λ * (v * e₂)) * Tp * D + M * v * (Λ * (v * (k ^ 2 * Ch * F))) * Tp * X₀))) ≤
      M * (v * e₁) * (κ * (k ^ 2 * v * (k ^ 2 * M * Λ * v ^ 2 * Ch * Tp * F +
          M * v * (Λ * (v * (e₂ + k ^ 2 * Ch * F))) * Tp))) * X₀ := by
    have e : M * (v * e₁) * (κ * (k ^ 2 * v * (k ^ 2 * M * Λ * v ^ 2 * Ch * Tp * F +
          M * v * (Λ * (v * (e₂ + k ^ 2 * Ch * F))) * Tp))) * X₀ -
        M * (v * e₁) * (κ * (k ^ 2 * v * (k ^ 2 * M * Λ * v ^ 2 * Ch * Tp * F * X₀ +
          M * v * (Λ * (v * e₂)) * Tp * D + M * v * (Λ * (v * (k ^ 2 * Ch * F))) * Tp * X₀))) =
        (M * (v * e₁) * (κ * (k ^ 2 * v))) * (M * v * (Λ * (v * e₂)) * Tp) * (X₀ - D) := by ring
    have : 0 ≤ (M * (v * e₁) * (κ * (k ^ 2 * v))) * (M * v * (Λ * (v * e₂)) * Tp) * (X₀ - D) :=
      mul_nonneg (mul_nonneg hc (by positivity)) (by linarith)
    linarith
  have := mul_le_mul_of_nonneg_left hP hεn
  linarith

/-- The decay rate `γ = π(a - 2R)/4 - 2πR` of the face tails against `G`; positive iff `a > 10R`. -/
def tailRate (a R : ℝ) : ℝ := Real.pi * (a - 2 * R) / 4 - 2 * Real.pi * R

theorem tailRate_pos {a R : ℝ} (h10 : 10 * R < a) : 0 < tailRate a R := by
  unfold tailRate
  have := Real.pi_pos
  nlinarith

/-- The noise coefficient `Ψ(t)` (the factor of `εn e^{2πRt²}`). -/
def noiseCoeff (k a R : ℝ) (_hR : 0 < R) (M : ℝ) (X : Set R3) (L r Cχ : ℝ) (ξ₀ : R3) (t : ℝ) :
    ℝ :=
  (1 + k ^ 2 * trueHConst R L M X (cgoVec2 ξ₀ k t) * faceMassS k ξ₀ L r a R Cχ t) +
    M * (sqrtVol X * Real.exp (‖(cgoVec1Neg ξ₀ k t).im‖ * R)) *
      (invConst R (cgoVec2 ξ₀ k t) (faddeevQM k L t M) * (k ^ 2 * sqrtVol X *
        ((3 + 2 * (k ^ 2 * trueHConst R L M X (cgoVec2 ξ₀ k t) * faceMassS k ξ₀ L r a R Cχ t)) *
          faceMassS k ξ₀ L r a R Cχ t)))

/-- The face-tail coefficient `Φ(t)` (the factor of `e^{-γt²}`). -/
def tailCoeff (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) (L r Cχ : ℝ) (ξ₀ : R3) (t : ℝ) :
    ℝ :=
  M * (sqrtVol X * Real.exp (‖(cgoVec1Neg ξ₀ k t).im‖ * R)) *
    (invConst R (cgoVec2 ξ₀ k t) (faddeevQM k L t M) * (k ^ 2 * sqrtVol X *
      (k ^ 2 * M * physTotalBound k hR M X * sqrtVol X ^ 2 * trueHConst R L M X (cgoVec2 ξ₀ k t) *
          faceTailPre k ξ₀ L r a R Cχ t * faceMassS k ξ₀ L r a R Cχ t +
        M * sqrtVol X * (physTotalBound k hR M X * (sqrtVol X *
          (Real.exp (‖(cgoVec2 ξ₀ k t).im‖ * R) +
            k ^ 2 * trueHConst R L M X (cgoVec2 ξ₀ k t) * faceMassS k ξ₀ L r a R Cχ t))) *
          faceTailPre k ξ₀ L r a R Cχ t)))

/-- **`omegaSX` at `Ξ = t²` splits** into noise, tail and exact-data parts. -/
theorem omegaSX_le_split {k : ℝ} (hk : 0 < k) {a R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M)
    (X : Set R3) {L : ℝ} (hL : 0 < L) {r : ℝ} (_hr : 0 ≤ r) {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (ξ₀ : R3)
    (hRa : 2 * R < a) {t : ℝ} (ht : 0 < t) (htM : L * k ^ 2 * M / Real.pi ≤ t) {δ : ℝ}
    (hδ : 0 < δ) :
    omegaSX k a R hR M X L r Cχ ξ₀ t (t ^ 2) δ ≤
      noiseErr k R hR M X (dirBound k (t ^ 2) ξ₀ t) δ *
          (Real.exp (2 * Real.pi * R * t ^ 2) * noiseCoeff k a R hR M X L r Cχ ξ₀ t) +
        tailCoeff k a R hR M X L r Cχ ξ₀ t * Real.exp (-(tailRate a R * t ^ 2)) +
        L ^ 4 * k ^ 2 * M ^ 2 / (2 * Real.pi * t - L * k ^ 2 * M) := by
  have ha : 0 < a := by linarith
  have hS0 : 0 ≤ dirBound k (t ^ 2) ξ₀ t := by unfold dirBound; positivity
  have hsbig : L * k ^ 2 * M / (2 * Real.pi) < t := lt_of_threshold hL ht le_rfl htM
  have hq0 : 0 ≤ faddeevQM k L t M := by unfold faddeevQM; positivity
  have hq1 := faddeevQM_lt_one ht hsbig
  have hkm := kerMassS_nonneg hk.le ξ₀ (r := r) hL ha ht
  have hd : 0 < a - 2 * R := by linarith
  have hπ := Real.pi_pos
  have I1 := integral_helmholtzBoundRadial_nonneg k (a - 2 * R)
  have I2 := integral_helmholtzBoundRadial_nonneg k ((a - 2 * R) / 2)
  have I3 := integral_helmholtzBoundRadial_nonneg k ((a - 2 * R) / 4)
  have hF : 0 ≤ faceMassS k ξ₀ L r a R Cχ t := by unfold faceMassS; positivity
  have hTp : 0 ≤ faceTailPre k ξ₀ L r a R Cχ t := by unfold faceTailPre; positivity
  have hE : 1 ≤ Real.exp (2 * Real.pi * R * t ^ 2) := Real.one_le_exp (by positivity)
  have hED : Real.exp (2 * Real.pi * R * t ^ 2) * Real.exp (-(Real.pi * (a - 2 * R) * t ^ 2 / 4)) =
      Real.exp (-(tailRate a R * t ^ 2)) := by
    rw [← Real.exp_add]; unfold tailRate; ring_nf
  have hD : Real.exp (-(Real.pi * (a - 2 * R) * t ^ 2 / 4)) ≤ Real.exp (-(tailRate a R * t ^ 2)) :=
    Real.exp_le_exp.mpr (by
      have : 0 ≤ Real.pi * R * t ^ 2 := by positivity
      unfold tailRate; nlinarith)
  exact reconErrBound_le_split hM (sqrtVol_nonneg X) (Real.exp_pos _).le (Real.exp_pos _).le
    (invConst_nonneg_of_lt_one R _ hq0 hq1) hF (physTotalBound_nonneg hk hR hM X)
    (noiseErr_nonneg hk hR hM X hS0 hδ.le) (trueHConst_nonneg R L hM X _) hTp hE hED hD

/-- `omegaSX ≥ 0` above the threshold. -/
theorem omegaSX_nonneg {k : ℝ} (hk : 0 < k) {a R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M)
    (X : Set R3) {L : ℝ} (hL : 0 < L) {r : ℝ} (_hr : 0 ≤ r) {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (ξ₀ : R3)
    (hRa : 2 * R < a) {t : ℝ} (ht : 0 < t) (htM : L * k ^ 2 * M / Real.pi ≤ t) {Ξ δ : ℝ}
    (hΞ : 0 ≤ Ξ) (hδ : 0 < δ) : 0 ≤ omegaSX k a R hR M X L r Cχ ξ₀ t Ξ δ := by
  have ha : 0 < a := by linarith
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ t := by unfold dirBound; positivity
  have hsbig : L * k ^ 2 * M / (2 * Real.pi) < t := lt_of_threshold hL ht le_rfl htM
  have hq0 : 0 ≤ faddeevQM k L t M := by unfold faddeevQM; positivity
  have hq1 := faddeevQM_lt_one ht hsbig
  have hκ := invConst_nonneg_of_lt_one R (cgoVec2 ξ₀ k t) hq0 hq1
  have hkm := kerMassS_nonneg hk.le ξ₀ (r := r) hL ha ht
  have hd : 0 < a - 2 * R := by linarith
  have hπ := Real.pi_pos
  have I1 := integral_helmholtzBoundRadial_nonneg k (a - 2 * R)
  have I2 := integral_helmholtzBoundRadial_nonneg k ((a - 2 * R) / 2)
  have I3 := integral_helmholtzBoundRadial_nonneg k ((a - 2 * R) / 4)
  have hF : 0 ≤ faceMassS k ξ₀ L r a R Cχ t := by unfold faceMassS; positivity
  have hTp : 0 ≤ faceTailPre k ξ₀ L r a R Cχ t := by unfold faceTailPre; positivity
  have hT : 0 ≤ faceTailS k ξ₀ L r a R Cχ t Ξ := by unfold faceTailS; positivity
  have hεn := noiseErr_nonneg hk hR hM X hS0 hδ.le
  have hG := trueHBound_nonneg R L hM X (cgoVec2 ξ₀ k t) Ξ
  have hCh := trueHConst_nonneg R L hM X (cgoVec2 ξ₀ k t)
  have hΛ := physTotalBound_nonneg hk hR hM X
  have hv := sqrtVol_nonneg X
  have hres : 0 ≤ trueResidS k a R hR M X L r Cχ ξ₀ t Ξ
      (noiseErr k R hR M X (dirBound k Ξ ξ₀ t) δ) := by unfold trueResidS; positivity
  have hpos : 0 < 2 * Real.pi * t - L * k ^ 2 * M := by
    rw [div_lt_iff₀ (by positivity)] at hsbig; linarith
  have hex : 0 ≤ L ^ 4 * k ^ 2 * M ^ 2 / (2 * Real.pi * t - L * k ^ 2 * M) :=
    div_nonneg (by positivity) hpos.le
  unfold omegaSX reconErrBound
  have := (Real.exp_pos (‖(cgoVec1Neg ξ₀ k t).im‖ * R)).le
  have := (Real.exp_pos (‖(cgoVec2 ξ₀ k t).im‖ * R)).le
  refine add_nonneg (add_nonneg ?_ ?_) hex <;> positivity

/-! #### Exponential type of the `t`-dependent constants -/

theorem expQ_exp_im_cgoVec (R : ℝ) (hR : 0 ≤ R) (ξ₀ : R3) (_k : ℝ)
    (f : ℝ → ComplexVec3) (hf : ∀ t, 0 ≤ t → ‖(f t).im‖ ≤ t + ‖ξ₀‖ / 2) :
    ExpQ fun t => Real.exp (‖(f t).im‖ * R) := by
  refine expQ_mono (expQ_exp_affine R (R * (‖ξ₀‖ / 2))) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
  have := mul_le_mul_of_nonneg_right (hf t ht) hR
  linarith

theorem expQ_e1 (R : ℝ) (hR : 0 ≤ R) (ξ₀ : R3) (k : ℝ) :
    ExpQ fun t => Real.exp (‖(cgoVec1Neg ξ₀ k t).im‖ * R) :=
  expQ_exp_im_cgoVec R hR ξ₀ k _ fun t ht => by rw [norm_im_cgoVec1Neg]; exact cgoBeta_le ξ₀ ht

theorem expQ_e2 (R : ℝ) (hR : 0 ≤ R) (ξ₀ : R3) (k : ℝ) :
    ExpQ fun t => Real.exp (‖(cgoVec2 ξ₀ k t).im‖ * R) :=
  expQ_exp_im_cgoVec R hR ξ₀ k _ fun t ht => by rw [norm_im_cgoVec2]; exact cgoBeta_le ξ₀ ht

theorem expQ_invConst {k : ℝ} {R : ℝ} (hR : 0 ≤ R) {M : ℝ} (hM : 0 ≤ M) {L : ℝ} (hL : 0 < L)
    (ξ₀ : R3) : ExpQ fun t => invConst R (cgoVec2 ξ₀ k t) (faddeevQM k L t M) := by
  have h := expQ_add (expQ_const (zero_le_one' ℝ)) (expQ_exp_affine (2 * R) (R * ‖ξ₀‖))
  refine expQ_mono h ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (L * k ^ 2 * M / Real.pi)]
    with t ht htM
  have hπ := Real.pi_pos
  have hq0 : 0 ≤ faddeevQM k L t M := by unfold faddeevQM; positivity
  have hq : faddeevQM k L t M ≤ 1 / 2 := by
    unfold faddeevQM
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hπ] at htM
    linarith
  have hqq : faddeevQM k L t M / (1 - faddeevQM k L t M) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hqq0 : 0 ≤ faddeevQM k L t M / (1 - faddeevQM k L t M) := div_nonneg hq0 (by linarith)
  have hb : 2 * R * ‖(cgoVec2 ξ₀ k t).im‖ ≤ 2 * R * t + R * ‖ξ₀‖ := by
    rw [norm_im_cgoVec2]
    have := mul_le_mul_of_nonneg_left (cgoBeta_le ξ₀ ht.le) (by positivity : 0 ≤ 2 * R)
    linarith
  unfold invConst
  refine ⟨by positivity, ?_⟩
  have := Real.exp_le_exp.mpr hb
  have := Real.exp_pos (2 * R * ‖(cgoVec2 ξ₀ k t).im‖)
  nlinarith

theorem expQ_kerMassS {k : ℝ} (hk : 0 ≤ k) (ξ₀ : R3) {L r a : ℝ} (hL : 0 < L) (_hr : 0 ≤ r)
    (ha : 0 < a) : ExpQ fun t => kerMassS k ξ₀ L r a t := by
  have hπ := Real.pi_pos
  have hZ := kernelZ_nonneg
  have hV : 0 ≤ (volume (ball (0 : R3) r)).toReal / (4 * Real.pi * a) := by positivity
  have h1 := expQ_exp_affine r (r * (‖ξ₀‖ / 2))
  have h2a := expQ_mul (expQ_const (by positivity : 0 ≤ 4 * L ^ 3 / Real.pi ^ 3))
    (expQ_exp_affine 4 (2 * (‖ξ₀‖ + k)))
  have h2 := expQ_add (expQ_const (by positivity : 0 ≤ 4 * L ^ 2 / Real.pi ^ 2))
    (expQ_add h2a (expQ_const (by positivity : 0 ≤ L / Real.pi)))
  have h3 := expQ_add (expQ_mul (expQ_mul h1 h2) (expQ_const hZ)) (expQ_const hV)
  refine expQ_mono h3 ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : 0 < t := by linarith
  refine ⟨kerMassS_nonneg hk ξ₀ hL ha ht0, ?_⟩
  unfold kerMassS
  have hx : 0 ≤ ‖ξ₀‖ + 2 * t + k := by positivity
  have hsq := sq_le_exp_two_mul hx
  have e1 : 4 * (‖ξ₀‖ + 2 * t + k) ^ 2 * L ^ 3 / (Real.pi ^ 3 * t) ≤
      4 * L ^ 3 / Real.pi ^ 3 * Real.exp (4 * t + 2 * (‖ξ₀‖ + k)) := by
    have e : Real.exp (4 * t + 2 * (‖ξ₀‖ + k)) = Real.exp (2 * (‖ξ₀‖ + 2 * t + k)) := by ring_nf
    rw [e, div_le_iff₀ (by positivity)]
    have : 4 * L ^ 3 / Real.pi ^ 3 * Real.exp (2 * (‖ξ₀‖ + 2 * t + k)) * (Real.pi ^ 3 * t) =
        4 * L ^ 3 * Real.exp (2 * (‖ξ₀‖ + 2 * t + k)) * t := by field_simp
    rw [this]
    have hL3 : 0 ≤ 4 * L ^ 3 := by positivity
    calc 4 * (‖ξ₀‖ + 2 * t + k) ^ 2 * L ^ 3 = 4 * L ^ 3 * (‖ξ₀‖ + 2 * t + k) ^ 2 := by ring
      _ ≤ 4 * L ^ 3 * Real.exp (2 * (‖ξ₀‖ + 2 * t + k)) := mul_le_mul_of_nonneg_left hsq hL3
      _ ≤ 4 * L ^ 3 * Real.exp (2 * (‖ξ₀‖ + 2 * t + k)) * t :=
          le_mul_of_one_le_right (by positivity) ht
  have e2 : L / (Real.pi * t) ≤ L / Real.pi := by
    gcongr; nlinarith
  have hE1 := (Real.exp_pos (r * t + r * (‖ξ₀‖ / 2))).le
  have hE := Real.exp_pos (r * (t + ‖ξ₀‖ / 2))
  rw [show r * (t + ‖ξ₀‖ / 2) = r * t + r * (‖ξ₀‖ / 2) by ring]
  have hmid : 4 * L ^ 2 / Real.pi ^ 2 + 4 * (‖ξ₀‖ + 2 * t + k) ^ 2 * L ^ 3 / (Real.pi ^ 3 * t) +
      L / (Real.pi * t) ≤ 4 * L ^ 2 / Real.pi ^ 2 +
        (4 * L ^ 3 / Real.pi ^ 3 * Real.exp (4 * t + 2 * (‖ξ₀‖ + k)) + L / Real.pi) := by linarith
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid hE1) hZ) le_rfl

theorem expQ_trueHConst (R : ℝ) (hR : 0 ≤ R) (L : ℝ) {M : ℝ} (hM : 0 ≤ M) (X : Set R3)
    (ξ₀ : R3) (k : ℝ) : ExpQ fun t => trueHConst R L M X (cgoVec2 ξ₀ k t) := by
  have hv := sqrtVol_nonneg X
  have hc : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) + Real.sqrt (L ^ 3) := by positivity
  have h := expQ_mul (expQ_mul (expQ_const (mul_nonneg hM hv)) (expQ_e2 R hR ξ₀ k))
    (expQ_const hc)
  refine expQ_mono h (Eventually.of_forall fun t => ⟨trueHConst_nonneg R L hM X _, le_of_eq ?_⟩)
  unfold trueHConst cgoWaveConst
  ring

theorem expQ_faceMassS {k : ℝ} (hk : 0 < k) (ξ₀ : R3) {L r a R Cχ : ℝ} (hL : 0 < L) (hr : 0 ≤ r)
    (hRa : 2 * R < a) (hR : 0 ≤ R) (hCχ : 0 ≤ Cχ) : ExpQ fun t => faceMassS k ξ₀ L r a R Cχ t := by
  have ha : 0 < a := by linarith
  have hd : 0 < a - 2 * R := by linarith
  have hπ := Real.pi_pos
  have I1 := integral_helmholtzBoundRadial_nonneg k (a - 2 * R)
  have I2 := integral_helmholtzBoundRadial_nonneg k ((a - 2 * R) / 2)
  have hc : 0 ≤ (1 + 6 * |k|) * (∫ ξ : R2, helmholtzBoundRadial k (a - 2 * R) ‖ξ‖) +
      24 * Real.pi * ((2 / (a - 2 * R) + k) / (2 * Real.pi)) *
        (∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 2) ‖ξ‖) := by positivity
  have h := expQ_mul (expQ_mul (expQ_const (by norm_num : (0 : ℝ) ≤ 6)) (expQ_mul
    (expQ_const hCχ) (expQ_kerMassS hk.le ξ₀ hL hr ha))) (expQ_const hc)
  refine expQ_mono h ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have := kerMassS_nonneg hk.le ξ₀ (r := r) hL ha ht
  refine ⟨by unfold faceMassS; positivity, le_of_eq ?_⟩
  unfold faceMassS; ring

theorem expQ_faceTailPre {k : ℝ} (hk : 0 < k) (ξ₀ : R3) {L r a R Cχ : ℝ} (hL : 0 < L)
    (hr : 0 ≤ r) (hRa : 2 * R < a) (hR : 0 ≤ R) (hCχ : 0 ≤ Cχ) :
    ExpQ fun t => faceTailPre k ξ₀ L r a R Cχ t := by
  have ha : 0 < a := by linarith
  have hd : 0 < a - 2 * R := by linarith
  have hπ := Real.pi_pos
  have I3 := integral_helmholtzBoundRadial_nonneg k ((a - 2 * R) / 4)
  have hc : 0 ≤ ((1 + 6 * |k|) + 24 * Real.pi * ((2 / (a - 2 * R) + k) / (2 * Real.pi))) *
      ∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 4) ‖ξ‖ := by positivity
  have h := expQ_mul (expQ_mul (expQ_const (by norm_num : (0 : ℝ) ≤ 6)) (expQ_mul
    (expQ_const hCχ) (expQ_kerMassS hk.le ξ₀ hL hr ha))) (expQ_const hc)
  refine expQ_mono h ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have := kerMassS_nonneg hk.le ξ₀ (r := r) hL ha ht
  refine ⟨by unfold faceTailPre; positivity, le_of_eq ?_⟩
  unfold faceTailPre; ring

theorem expQ_noiseCoeff {k : ℝ} (hk : 0 < k) {a R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M)
    (X : Set R3) {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r) {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (ξ₀ : R3)
    (hRa : 2 * R < a) : ExpQ fun t => noiseCoeff k a R hR M X L r Cχ ξ₀ t := by
  have hv := sqrtVol_nonneg X
  have hCh := expQ_trueHConst R hR.le L hM X ξ₀ k
  have hF := expQ_faceMassS hk ξ₀ hL hr hRa hR.le hCχ
  have hk2 : (0 : ℝ) ≤ k ^ 2 := sq_nonneg k
  have hChF := expQ_mul (expQ_mul (expQ_const hk2) hCh) hF
  have hE1 := expQ_mul (expQ_const hM) (expQ_mul (expQ_const hv) (expQ_e1 R hR.le ξ₀ k))
  have hIn := expQ_mul (expQ_add (expQ_const (by norm_num : (0 : ℝ) ≤ 3))
    (expQ_mul (expQ_const (by norm_num : (0 : ℝ) ≤ 2)) hChF)) hF
  have hI := expQ_mul (expQ_invConst (k := k) hR.le hM hL ξ₀)
    (expQ_mul (expQ_const (mul_nonneg hk2 hv)) hIn)
  exact expQ_add (expQ_add (expQ_const zero_le_one) hChF) (expQ_mul hE1 hI)

theorem expQ_tailCoeff {k : ℝ} (hk : 0 < k) {a R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M)
    (X : Set R3) {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r) {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (ξ₀ : R3)
    (hRa : 2 * R < a) : ExpQ fun t => tailCoeff k a R hR M X L r Cχ ξ₀ t := by
  have hv := sqrtVol_nonneg X
  have hΛ := physTotalBound_nonneg hk hR hM X
  have hCh := expQ_trueHConst R hR.le L hM X ξ₀ k
  have hF := expQ_faceMassS hk ξ₀ hL hr hRa hR.le hCχ
  have hTp := expQ_faceTailPre hk ξ₀ hL hr hRa hR.le hCχ
  have hk2 : (0 : ℝ) ≤ k ^ 2 := sq_nonneg k
  have hChF := expQ_mul (expQ_mul (expQ_const hk2) hCh) hF
  have hE1 := expQ_mul (expQ_const hM) (expQ_mul (expQ_const hv) (expQ_e1 R hR.le ξ₀ k))
  have hA := expQ_mul (expQ_mul (expQ_mul (expQ_const (by positivity : (0 : ℝ) ≤
    k ^ 2 * M * physTotalBound k hR M X * sqrtVol X ^ 2)) hCh) hTp) hF
  have hB := expQ_mul (expQ_mul (expQ_const (mul_nonneg hM hv)) (expQ_mul (expQ_const hΛ)
    (expQ_mul (expQ_const hv) (expQ_add (expQ_e2 R hR.le ξ₀ k) hChF)))) hTp
  exact expQ_mul hE1 (expQ_mul (expQ_invConst (k := k) hR.le hM hL ξ₀)
    (expQ_mul (expQ_const (mul_nonneg hk2 hv)) (expQ_add hA hB)))

/-! #### The noise part -/

/-- **`t³/(8 log t + c)` beats `K t²`.** -/
theorem tendsto_sq_sub_cube_div_log (K c : ℝ) (hc : 0 < c) :
    Tendsto (fun t => K * t ^ 2 - t ^ 3 / (8 * Real.log t + c)) atTop atBot := by
  have h1 : Tendsto (fun t => (8 * Real.log t + c) / t) atTop (𝓝 0) := by
    have a1 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul 8
    have a2 : Tendsto (fun t : ℝ => c / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have := a1.add a2
    rw [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [id]
    field_simp
  have h1' : Tendsto (fun t => (8 * Real.log t + c) / t) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with t ht
    have := Real.log_nonneg ht
    exact div_pos (by linarith) (by linarith)
  have h2 : Tendsto (fun t => t / (8 * Real.log t + c)) atTop atTop :=
    h1'.inv_tendsto_nhdsGT_zero.congr fun t => by simp [inv_div]
  have h3 : Tendsto (fun t => t / (8 * Real.log t + c) - K) atTop atTop :=
    tendsto_atTop_add_const_right _ (-K) h2
  have h4 := (tendsto_pow_atTop (two_ne_zero)).atTop_mul_atTop₀ h3
  refine (tendsto_neg_atTop_atBot.comp h4).congr fun t => ?_
  simp only [Function.comp]
  ring

theorem choiceT_pow_three {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : choiceT δ ^ 3 = Real.log δ⁻¹ := by
  have hx : 0 ≤ Real.log δ⁻¹ := Real.log_nonneg ((one_le_inv₀ hδ).mpr hδ1)
  unfold choiceT
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem tendsto_choiceT : Tendsto choiceT (𝓝[>] 0) atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)

/-- `uniformCut ≥ t³/(8 log t + c) - 1` at `S ≤ c₁ t²`, `c = 4 log(c₁/k) + 2`. -/
theorem uniformCut_ge {k : ℝ} (hk : 0 < k) {c₁ S t δ : ℝ} (hkS : k ≤ S) (hSc : S ≤ c₁ * t ^ 2)
    (ht : 1 ≤ t) (_hδ : 0 < δ) (_hδ1 : δ ≤ 1) (hx : Real.log δ⁻¹ = t ^ 3) :
    t ^ 3 / (8 * Real.log t + (4 * Real.log (c₁ / k) + 2)) - 1 ≤ uniformCut k S δ := by
  have hS0 : 0 < S := hk.trans_le hkS
  have hSk : 0 < S / k := div_pos hS0 hk
  have hc₁ : 0 < c₁ := by
    have : 0 < c₁ * t ^ 2 := hS0.trans_le hSc
    exact pos_of_mul_pos_left this (by positivity)
  have hlog : Real.log (S / k) ≤ Real.log (c₁ / k) + 2 * Real.log t := by
    have e : Real.log (c₁ * t ^ 2 / k) = Real.log (c₁ / k) + 2 * Real.log t := by
      rw [show c₁ * t ^ 2 / k = c₁ / k * t ^ 2 by ring, Real.log_mul (by positivity)
        (by positivity), Real.log_pow]
      push_cast; ring
    rw [← e]
    exact Real.log_le_log hSk (div_le_div_of_nonneg_right hSc hk.le)
  have hu := one_le_uniformExp hk hkS
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht
  have h2u : 2 * uniformExp k S ≤ 8 * Real.log t + (4 * Real.log (c₁ / k) + 2) := by
    unfold uniformExp; linarith
  have hfl := Nat.sub_one_lt_floor (Real.log δ⁻¹ / (2 * uniformExp k S))
  unfold uniformCut
  have : t ^ 3 / (8 * Real.log t + (4 * Real.log (c₁ / k) + 2)) ≤
      Real.log δ⁻¹ / (2 * uniformExp k S) := by
    rw [hx]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) h2u
  linarith

/-- The size constant `c₁ = k + 4π + |ξ₀| + 2` (`dirBound(t², t) ≤ c₁ t²` for `t ≥ 1`). -/
def noiseC₁ (k : ℝ) (ξ₀ : R3) : ℝ := k + 4 * Real.pi + ‖ξ₀‖ + 2

/-- The log constant `c = 4 log(c₁/k) + 2` of the uniform cut. -/
def noiseC (k : ℝ) (ξ₀ : R3) : ℝ := 4 * Real.log (noiseC₁ k ξ₀ / k) + 2

/-- The quadrature constant `Q₀ = 4 e^{(kR)²/4}`. -/
def noiseQ₀ (k R : ℝ) : ℝ := 4 * Real.exp ((k * R) ^ 2 / 4)

/-- The constant `C_B = M Λ |X| (2 + Q₀) Q₀ e` of the quadrature part. -/
def noiseCB (k R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) : ℝ :=
  M * physTotalBound k hR M X * sqrtVol X ^ 2 * (2 + noiseQ₀ k R) * noiseQ₀ k R * Real.exp 1

theorem noiseC_pos {k : ℝ} (hk : 0 < k) (ξ₀ : R3) : 0 < noiseC k ξ₀ := by
  have hc₁k : k ≤ noiseC₁ k ξ₀ := by unfold noiseC₁; linarith [norm_nonneg ξ₀, Real.pi_pos]
  have := Real.log_nonneg ((one_le_div hk).mpr hc₁k)
  unfold noiseC; linarith

/-- **The quadrature part past the cut:** for `N ≥ e² RS/2` and `N ≥ RS`,
`pairErrBound ≤ M Λ |X| (2 + Q₀) Q₀ e^{2RS - N}`. -/
theorem pairErrBound_le_exp {k R : ℝ} (hR : 0 < R) (X : Set R3) {M Λ S : ℝ} (hM : 0 ≤ M)
    (hΛ : 0 ≤ Λ) (hS0 : 0 ≤ S) {N : ℕ} (hNρ : Real.exp 2 * (R * S / 2) ≤ N) (hNS : R * S ≤ N) :
    pairErrBound k R X M Λ S S N ≤
      M * Λ * sqrtVol X ^ 2 * (2 + noiseQ₀ k R) * noiseQ₀ k R * Real.exp (2 * (R * S) - N) := by
  have hQ0 : 0 ≤ noiseQ₀ k R := by unfold noiseQ₀; positivity
  set q := qErrBound k R S N with hq
  have hq0 : 0 ≤ q := qErrBound_nonneg k hR.le hS0 N
  have hqb : q ≤ noiseQ₀ k R * Real.exp (R * S - N) := by
    refine (qErrBound_le_exp_neg k hR.le hS0 hNρ).trans ?_
    have hρ : R * S / 2 ≤ Real.exp (R * S / 2) := by
      linarith [Real.add_one_le_exp (R * S / 2)]
    have e : noiseQ₀ k R * Real.exp (R * S - N) =
        4 * Real.exp (R * S / 2) * Real.exp ((k * R) ^ 2 / 4) * Real.exp (R * S / 2) *
          Real.exp (-N) := by
      rw [noiseQ₀, show R * S - N = R * S / 2 + R * S / 2 + -N by ring, Real.exp_add,
        Real.exp_add]
      ring
    rw [e]
    gcongr
  have hqQ : q ≤ noiseQ₀ k R := hqb.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.mpr (by linarith)) hQ0) (mul_one _))
  have hESR : 1 ≤ Real.exp (S * R) := Real.one_le_exp (by positivity)
  have hv := sq_nonneg (sqrtVol X)
  have hMΛ : 0 ≤ M * Λ := mul_nonneg hM hΛ
  have h1 : pairErrBound k R X M Λ S S N ≤
      M * Λ * sqrtVol X ^ 2 * (2 + noiseQ₀ k R) * Real.exp (S * R) * q := by
    unfold pairErrBound
    rw [← hq]
    have h2 : (Real.exp (S * R) + q) * q ≤
        (Real.exp (S * R) + noiseQ₀ k R * Real.exp (S * R)) * q := by
      gcongr; nlinarith
    have h3 : q * Real.exp (S * R) + (Real.exp (S * R) + q) * q ≤
        (2 + noiseQ₀ k R) * Real.exp (S * R) * q := by nlinarith
    calc M * Λ * (sqrtVol X ^ 2 * (q * Real.exp (S * R) + (Real.exp (S * R) + q) * q))
        ≤ M * Λ * (sqrtVol X ^ 2 * ((2 + noiseQ₀ k R) * Real.exp (S * R) * q)) := by gcongr
      _ = _ := by ring
  have hc : 0 ≤ M * Λ * sqrtVol X ^ 2 * (2 + noiseQ₀ k R) * Real.exp (S * R) := by positivity
  refine h1.trans ((mul_le_mul_of_nonneg_left hqb hc).trans (le_of_eq ?_))
  rw [show 2 * (R * S) - N = S * R + (R * S - N) by ring, Real.exp_add]
  ring

/-- **The noise bound at one `δ`**, past the eventual thresholds. -/
theorem noiseErr_choice_mul_exp_le {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ}
    (hM : 0 ≤ M) (X : Set R3) (ξ₀ : R3) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ht1 : 1 ≤ choiceT δ)
    (h1 : Real.exp 2 * R * noiseC₁ k ξ₀ / 2 * choiceT δ ^ 2 -
      choiceT δ ^ 3 / (8 * Real.log (choiceT δ) + noiseC k ξ₀) ≤ -1)
    (h2 : R * noiseC₁ k ξ₀ * choiceT δ ^ 2 -
      choiceT δ ^ 3 / (8 * Real.log (choiceT δ) + noiseC k ξ₀) ≤ -1) :
    noiseErr k R hR M X (dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ)) δ *
        Real.exp (K * choiceT δ ^ 2) ≤
      4 * Real.pi / k ^ 2 * 64 * Real.exp (K * choiceT δ ^ 2 - choiceT δ ^ 3 / 4) +
        noiseCB k R hR M X * Real.exp ((K + 2 * R * noiseC₁ k ξ₀) * choiceT δ ^ 2 -
          choiceT δ ^ 3 / (8 * Real.log (choiceT δ) + noiseC k ξ₀)) := by
  obtain ⟨t, htd⟩ : ∃ t, t = choiceT δ := ⟨_, rfl⟩
  rw [← htd] at h1 h2 ht1 ⊢
  have hxt : Real.log δ⁻¹ = t ^ 3 := by rw [htd, choiceT_pow_three hδ hδ1]
  have ht0 : 0 ≤ t := by linarith
  have hπ := Real.pi_pos
  obtain ⟨S, hSd⟩ : ∃ S, S = dirBound k (t ^ 2) ξ₀ t := ⟨_, rfl⟩
  rw [← hSd]
  have hkS : k ≤ S := by rw [hSd]; exact le_dirBound (by positivity) ξ₀ ht0
  have hSc : S ≤ noiseC₁ k ξ₀ * t ^ 2 := by
    rw [hSd]; unfold dirBound noiseC₁
    have : 1 ≤ t ^ 2 := by nlinarith
    nlinarith [norm_nonneg ξ₀]
  have hS0 : 0 ≤ S := hk.le.trans hkS
  obtain ⟨N, hNd⟩ : ∃ N, N = uniformCut k S δ := ⟨_, rfl⟩
  have hN : t ^ 3 / (8 * Real.log t + noiseC k ξ₀) - 1 ≤ N := by
    rw [hNd]; exact uniformCut_ge hk hkS hSc ht1 hδ hδ1 hxt
  have hRS := mul_le_mul_of_nonneg_left hSc hR.le
  have hNρ : Real.exp 2 * (R * S / 2) ≤ N := by
    have := mul_le_mul_of_nonneg_left hRS (by positivity : 0 ≤ Real.exp 2 / 2)
    nlinarith
  have hNS : R * S ≤ N := by nlinarith
  have hδq : δ ^ (1 / 4 : ℝ) = Real.exp (-(t ^ 3 / 4)) := by
    rw [Real.rpow_def_of_pos hδ, ← hxt, Real.log_inv]; ring_nf
  have hpair := pairErrBound_le_exp (k := k) hR X hM (physTotalBound_nonneg hk hR hM X) hS0 hNρ
    hNS
  unfold noiseErr
  rw [← hNd, hδq, add_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [sub_eq_add_neg, Real.exp_add]; ring
  have hE0 := (Real.exp_pos (K * t ^ 2)).le
  refine (mul_le_mul_of_nonneg_right hpair hE0).trans (le_of_eq_of_le
    (b := noiseCB k R hR M X / Real.exp 1 * Real.exp (2 * (R * S) - N + K * t ^ 2)) ?_ ?_)
  · rw [noiseCB, Real.exp_add]; field_simp
  have hexp : 2 * (R * S) - N + K * t ^ 2 ≤
      1 + ((K + 2 * R * noiseC₁ k ξ₀) * t ^ 2 - t ^ 3 / (8 * Real.log t + noiseC k ξ₀)) := by
    nlinarith
  have hCB : 0 ≤ noiseCB k R hR M X := by
    unfold noiseCB noiseQ₀
    have := physTotalBound_nonneg hk hR hM X
    positivity
  calc noiseCB k R hR M X / Real.exp 1 * Real.exp (2 * (R * S) - N + K * t ^ 2)
      ≤ noiseCB k R hR M X / Real.exp 1 * Real.exp
          (1 + ((K + 2 * R * noiseC₁ k ξ₀) * t ^ 2 - t ^ 3 / (8 * Real.log t + noiseC k ξ₀))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = _ := by rw [Real.exp_add]; field_simp

/-- **The noise amplification at `s = t(δ)`, `Ξ = t(δ)²` vanishes:**
`noiseErr(δ) · e^{K t(δ)²} → 0` as `δ → 0⁺`, for every `K`. -/
theorem tendsto_noiseErr_choice_mul_exp {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ}
    (hM : 0 ≤ M) (X : Set R3) (ξ₀ : R3) (K : ℝ) :
    Tendsto (fun δ => noiseErr k R hR M X (dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ)) δ *
      Real.exp (K * choiceT δ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have hc0 := noiseC_pos hk ξ₀
  have hlimA : Tendsto (fun t => 4 * Real.pi / k ^ 2 * 64 * Real.exp (K * t ^ 2 - t ^ 3 / 4))
      atTop (𝓝 0) := by
    have hA : Tendsto (fun t => K * t ^ 2 - t ^ 3 / 4) atTop atBot := by
      refine tendsto_atBot_mono' atTop ?_ (tendsto_sq_sub_cube_div_log K _ hc0)
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with t ht
      have ht1 : 1 ≤ t := (Real.one_le_exp zero_le_one).trans ht
      have hl : 1 ≤ Real.log t := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) ht
      have : t ^ 3 / (8 * Real.log t + noiseC k ξ₀) ≤ t ^ 3 / 4 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      linarith
    simpa using (Real.tendsto_exp_atBot.comp hA).const_mul (4 * Real.pi / k ^ 2 * 64)
  have hlimB : Tendsto (fun t => noiseCB k R hR M X * Real.exp ((K + 2 * R * noiseC₁ k ξ₀) *
      t ^ 2 - t ^ 3 / (8 * Real.log t + noiseC k ξ₀))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_sq_sub_cube_div_log (K + 2 * R * noiseC₁ k ξ₀) _ hc0)).const_mul
        (noiseCB k R hR M X)
  have ht := tendsto_choiceT
  have e1 := ht.eventually ((tendsto_sq_sub_cube_div_log (Real.exp 2 * R * noiseC₁ k ξ₀ / 2) _
    hc0).eventually (eventually_le_atBot (-1)))
  have e2 := ht.eventually ((tendsto_sq_sub_cube_div_log (R * noiseC₁ k ξ₀) _ hc0).eventually
    (eventually_le_atBot (-1)))
  have e3 := ht.eventually (eventually_ge_atTop 1)
  have e4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 1 := Ioo_mem_nhdsGT (by norm_num)
  have hlim := (hlimA.add hlimB).comp ht
  rw [add_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [e4] with δ hδ
    have hS0 : 0 ≤ dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ) := by
      unfold dirBound
      have : 0 ≤ choiceT δ := Real.rpow_nonneg (Real.log_nonneg ((one_le_inv₀ hδ.1).mpr
        hδ.2.le)) _
      positivity
    exact mul_nonneg (noiseErr_nonneg hk hR hM X hS0 hδ.1.le) (Real.exp_pos _).le
  filter_upwards [e1, e2, e3, e4] with δ h1 h2 ht1 hδ
  exact noiseErr_choice_mul_exp_le hk hR hM X ξ₀ K hδ.1 hδ.2.le ht1 h1 h2

/-- **HEADLINE (NS-5c), the rate tends to zero.** For cutoff cubes `a > 10R`, the explicit rate
`ω(δ)` of `norm_dataRecon_sub_fourier_le_omega` tends to `0` as `δ → 0⁺`. -/
theorem tendsto_omega {k : ℝ} (hk : 0 < k) {a R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M)
    (X : Set R3) {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r) {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (ξ₀ : R3)
    (h10 : 10 * R < a) : Tendsto (omega k a R hR M X L r Cχ ξ₀) (𝓝[>] 0) (𝓝 0) := by
  have hRa : 2 * R < a := by linarith
  have hπ := Real.pi_pos
  have ht := tendsto_choiceT
  obtain ⟨C, K, hΨ⟩ := expQ_noiseCoeff hk hR hM X hL hr hCχ ξ₀ hRa
  have hN := (tendsto_noiseErr_choice_mul_exp hk hR hM X ξ₀ (2 * Real.pi * R + |K|)).const_mul |C|
  have hT := (expQ_tendsto_mul_exp_neg_sq (expQ_tailCoeff hk hR hM X hL hr hCχ ξ₀ hRa)
    (tailRate_pos h10)).comp ht
  have hE : Tendsto (fun t => L ^ 4 * k ^ 2 * M ^ 2 / (2 * Real.pi * t - L * k ^ 2 * M)) atTop
      (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      (tendsto_id.const_mul_atTop (by positivity)))
  have hlim := (hN.add hT).add (hE.comp ht)
  rw [mul_zero, add_zero, add_zero] at hlim
  have e1 := ht.eventually (eventually_ge_atTop (choiceT₀ k L M))
  have e2 := ht.eventually hΨ
  have e4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hthr : ∀ {t : ℝ}, choiceT₀ k L M ≤ t → 1 ≤ t ∧ L * k ^ 2 * M / Real.pi ≤ t := fun h =>
    ⟨(one_le_choiceT₀ k L M).trans h, ((le_max_left _ _).trans (le_max_right _ _)).trans h⟩
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [e1, e4] with δ h1 hδ
    obtain ⟨h1', hM'⟩ := hthr h1
    exact omegaSX_nonneg hk hR hM X hL hr hCχ ξ₀ hRa (by linarith) hM' (by positivity) hδ
  filter_upwards [e1, e2, e4] with δ h1 hΨδ hδ
  obtain ⟨h1', hM'⟩ := hthr h1
  simp only [Function.comp]
  obtain ⟨t, htd⟩ : ∃ t, t = choiceT δ := ⟨_, rfl⟩
  rw [← htd] at h1' hM' hΨδ ⊢
  have ht0 : 0 < t := by linarith
  unfold omega
  rw [← htd]
  refine (omegaSX_le_split hk hR hM X hL hr hCχ ξ₀ hRa ht0 hM' hδ).trans ?_
  have hS0 : 0 ≤ dirBound k (t ^ 2) ξ₀ t := by unfold dirBound; positivity
  have hεn := noiseErr_nonneg hk hR hM X hS0 hδ.le
  have hΨb : Real.exp (2 * Real.pi * R * t ^ 2) * noiseCoeff k a R hR M X L r Cχ ξ₀ t ≤
      |C| * Real.exp ((2 * Real.pi * R + |K|) * t ^ 2) := by
    have h1 := hΨδ.2.trans (mul_exp_le_abs ht0.le (le_abs_self K))
    have h2 : Real.exp (|K| * t) ≤ Real.exp (|K| * t ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg K))
    calc Real.exp (2 * Real.pi * R * t ^ 2) * noiseCoeff k a R hR M X L r Cχ ξ₀ t
        ≤ Real.exp (2 * Real.pi * R * t ^ 2) * (|C| * Real.exp (|K| * t ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg C)))
            (Real.exp_pos _).le
      _ = |C| * Real.exp ((2 * Real.pi * R + |K|) * t ^ 2) := by
          rw [add_mul, Real.exp_add]; ring
  have := mul_le_mul_of_nonneg_left hΨb hεn
  nlinarith

end Limit

end MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D
