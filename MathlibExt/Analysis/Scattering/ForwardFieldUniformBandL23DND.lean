/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND

/-!
# Uniform Resonance-Free Frequency Bands for Non-Passive `L²` Contrasts

`ForwardFieldGenericFrequencyL23DND` proves that EVERY contrast `η ∈ SupportedL2 X hX` (active,
passive or mixed) has a countable, closed set of real resonant frequencies, finite in every
window. That set depends on `η`. This file proves the two uniformity statements that hold:

* **Uniform band over a norm ball.** For every `M ≥ 0` there is an explicit
  `k₀(R, M) = (√(R / 2π) M + 1)^{-1/2} > 0` such that NO contrast with `‖η‖₂ ≤ M` has a real
  resonance in `(-k₀, k₀)` (`realResonanceSet_inter_Ioo_eq_empty_of_norm_le`). The same holds for
  the complex resonances of the continued operator `genOp` in an explicit disc
  (`genResonanceSet_inter_ball_eq_empty_of_norm_le`), via the new bound
  `‖G₀(x - y) η(x)‖_{L²(X × X)} ≤ √(R / 2π) ‖η‖₂` (`norm_leftBaseLp_le`).
  Consequence: plane-wave far-field data at ONE frequency `k ∈ (0, k₀)` determine every contrast
  of the ball, with no exceptional set (`planeWave_farField_uniqueness_uniform_band`).
* **Local uniformity away from the ball's band.** Non-resonance is open jointly in `(k, η)`
  (`isOpen_nonResonant`), so a compact frequency set `K` free of resonances of `η₀` stays free for
  every `η` in an `L²`-ball around `η₀` (`exists_ball_disjoint_realResonanceSet`), and data on
  `K` then determine every contrast of that ball (`planeWave_farField_uniqueness_near`).

## Honest scope

The band must be bounded and must shrink as `M` grows: a homogeneous gain ball has real
resonances (Mostafazadeh–Sarısaman, arXiv:1107.1873; not formalized here). Not attacked: the
optimal `k₀(R, M)`, a bound on the NUMBER of resonances in a window uniform over the ball, and a
uniform statement over the whole ball at frequencies above `k₀`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND
open MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND
open MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D
open MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

/-! ## Section 1: the left Coulomb kernel is bounded by `√(R / 2π) ‖η‖₂` -/

section LeftBaseBound

include hR hXsub in
theorem lintegral_leftBase_sq_le (η : SupportedL2 X hX) :
    ∫⁻ p, ‖leftBase hX η p‖ₑ ^ (2 : ℝ) ∂(volX X).prod (volX X) ≤
      ENNReal.ofReal (R / (2 * Real.pi)) * eLpNorm (η : L2R 3) 2 volume ^ (2 : ℝ) := by
  have hg := aestronglyMeasurable_leftBase hX η
  rw [lintegral_prod _ (hg.aemeasurable.eNorm.pow_const _)]
  set C : ℝ≥0∞ := ENNReal.ofReal (R / (2 * Real.pi))
  calc ∫⁻ x, ∫⁻ y, ‖leftBase hX η (x, y)‖ₑ ^ (2 : ℝ) ∂volX X ∂volX X
      ≤ ∫⁻ x, C * ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) ∂volX X := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hX] with x hx
        have hpt : ∀ y, ‖leftBase hX η (x, y)‖ₑ ^ (2 : ℝ) =
            ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) * ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ) := by
          intro y
          simp only [leftBase, eNorm_mul,
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_comm _ _
        simp only [hpt]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)]
        have hG : ∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ) ∂volX X ≤ C := by
          simpa only [ENNReal.rpow_two] using
            lintegral_eNorm_sq_helmholtzGreen3D_sub_le 0 hX hR hXsub hx
        calc ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) * ∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ) ∂volX X
            ≤ ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) * C := by gcongr
          _ = C * ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) := mul_comm _ _
    _ = C * ∫⁻ x, ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) ∂volX X :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ C * ∫⁻ x, ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) := by
        gcongr
        exact Measure.restrict_le_self
    _ = C * eLpNorm (η : L2R 3) 2 volume ^ (2 : ℝ) := by
        rw [eLpNorm_two_rpow_eq (Lp.aestronglyMeasurable _)]

/-- **The left Coulomb kernel is controlled by the `L²` norm of the contrast:**
`‖G₀(x - y) η(x)‖_{L²(X × X)} ≤ √(R / 2π) ‖η‖₂`. -/
theorem norm_leftBaseLp_le (η : SupportedL2 X hX) :
    ‖leftBaseLp hX hR hXsub η‖ ≤ Real.sqrt (R / (2 * Real.pi)) * ‖η‖ := by
  have hR' : 0 ≤ R / (2 * Real.pi) := by positivity
  have hsq : ‖leftBaseLp hX hR hXsub η‖ ^ 2 ≤ R / (2 * Real.pi) * ‖η‖ ^ 2 := by
    have h1 : ‖leftBaseLp hX hR hXsub η‖ =
        (eLpNorm (leftBase hX η) 2 ((volX X).prod (volX X))).toReal := by
      rw [leftBaseLp, Lp.norm_toLp]
    have h2 : ‖η‖ = (eLpNorm (η : L2R 3) 2 volume).toReal := by
      change ‖(η : L2R 3)‖ = _
      exact Lp.norm_def _
    have hE := lintegral_leftBase_sq_le hX hR hXsub η
    rw [← eLpNorm_two_rpow_eq (aestronglyMeasurable_leftBase hX η)] at hE
    have hfin : ENNReal.ofReal (R / (2 * Real.pi)) * eLpNorm (η : L2R 3) 2 volume ^ (2 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (Lp.eLpNorm_ne_top _))
    have h3 := ENNReal.toReal_mono hfin hE
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR', ← ENNReal.toReal_rpow,
      ← ENNReal.toReal_rpow, ← h1, ← h2] at h3
    simpa only [Real.rpow_two] using h3
  calc ‖leftBaseLp hX hR hXsub η‖ = Real.sqrt (‖leftBaseLp hX hR hXsub η‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (R / (2 * Real.pi) * ‖η‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (R / (2 * Real.pi)) * ‖η‖ := by
        rw [Real.sqrt_mul hR', Real.sqrt_sq (norm_nonneg _)]

end LeftBaseBound

/-! ## Section 2: a resonance-free band uniform over `{‖η‖₂ ≤ M}` -/

section UniformBand

/-- The explicit uniform band radius `k₀(R, M) = (√(R / 2π) M + 1)^{-1/2}`. -/
def uniformBandRadius (R M : ℝ) : ℝ :=
  1 / Real.sqrt (Real.sqrt (R / (2 * Real.pi)) * M + 1)

theorem uniformBandRadius_pos {M : ℝ} (hM : 0 ≤ M) : 0 < uniformBandRadius R M := by
  unfold uniformBandRadius
  have : 0 ≤ Real.sqrt (R / (2 * Real.pi)) * M := mul_nonneg (Real.sqrt_nonneg _) hM
  positivity

theorem sq_mul_lt_one_of_abs_lt {M t : ℝ} (hM : 0 ≤ M) (ht : |t| < uniformBandRadius R M) :
    t ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * M) < 1 := by
  set a := Real.sqrt (R / (2 * Real.pi)) * M
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) hM
  have hr : uniformBandRadius R M ^ 2 = 1 / (a + 1) := by
    rw [uniformBandRadius, div_pow, one_pow, Real.sq_sqrt (by linarith)]
  have ht2 : t ^ 2 < 1 / (a + 1) := by
    rw [← hr, ← sq_abs t]
    exact pow_lt_pow_left₀ ht (abs_nonneg t) two_ne_zero
  rw [lt_div_iff₀ (by linarith)] at ht2
  nlinarith [sq_nonneg t]

variable (η : SupportedL2 X hX)

/-- **Neumann band, uniform in the contrast:** `k² √(R / 2π) M < 1` and `‖η‖₂ ≤ M` force
`1 - V_k(η)` to be invertible on `L^∞(X)`. No sign condition on `η`. -/
theorem isUnit_one_sub_helmholtzVolumeBilin_of_norm_le {M : ℝ} (hη : ‖η‖ ≤ M) {k : ℝ}
    (hk : k ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * M) < 1) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) := by
  refine (Units.oneSub _ ?_).isUnit
  calc ‖helmholtzVolumeBilin k hX hR hXsub η‖
      ≤ ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M :=
        mul_le_mul (norm_helmholtzVolumeBilin_le k hX hR hXsub) hη (norm_nonneg _)
          (by positivity)
    _ = k ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * M) := by ring
    _ < 1 := hk

/-- **Uniform resonance-free band.** No contrast in the ball `‖η‖₂ ≤ M` (active, passive or mixed)
has a real resonant frequency in `(-k₀, k₀)`, `k₀ = uniformBandRadius R M`. -/
theorem realResonanceSet_inter_Ioo_eq_empty_of_norm_le {M : ℝ} (hM : 0 ≤ M) (hη : ‖η‖ ≤ M) :
    realResonanceSet hX hR hXsub η ∩
      Ioo (-uniformBandRadius R M) (uniformBandRadius R M) = ∅ := by
  ext k
  simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
  intro hk hlo hhi
  exact hk (isUnit_one_sub_helmholtzVolumeBilin_of_norm_le hX hR hXsub η hη
    (sq_mul_lt_one_of_abs_lt hM (abs_lt.mpr ⟨hlo, hhi⟩)))

/-- **Uniform resonance-free band, existence form:** for every `M` one band works for the whole
ball `{‖η‖₂ ≤ M}`. -/
theorem exists_uniform_resonanceFree_band (M : ℝ) :
    ∃ k₀ > 0, ∀ η : SupportedL2 X hX, ‖η‖ ≤ M → ∀ k : ℝ, |k| < k₀ →
      IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) := by
  refine ⟨uniformBandRadius R (max M 0), uniformBandRadius_pos (le_max_right M 0),
    fun η hη k hk => isUnit_one_sub_helmholtzVolumeBilin_of_norm_le hX hR hXsub η
      (hη.trans (le_max_left M 0)) (sq_mul_lt_one_of_abs_lt (le_max_right M 0) hk)⟩

/-- **Complex resonances, uniform disc:** `‖w‖² e^{2 R ‖w‖} √(R / 2π) M < 1` and `‖η‖₂ ≤ M`
force `1 - genOp η w` to be invertible on `L²(X)`. -/
theorem isUnit_one_sub_genOp_of_norm_le {M : ℝ} (hη : ‖η‖ ≤ M) {w : ℂ}
    (hw : ‖w‖ ^ 2 * Real.exp (‖w‖ * (2 * R)) * (Real.sqrt (R / (2 * Real.pi)) * M) < 1) :
    IsUnit (1 - genOp hX hR hXsub η w) := by
  refine (Units.oneSub _ ?_).isUnit
  calc ‖genOp hX hR hXsub η w‖
      ≤ ‖w‖ ^ 2 * Real.exp (‖w‖ * (2 * R)) * ‖leftBaseLp hX hR hXsub η‖ :=
        norm_genOp_le hX hR hXsub η w
    _ ≤ ‖w‖ ^ 2 * Real.exp (‖w‖ * (2 * R)) * (Real.sqrt (R / (2 * Real.pi)) * M) := by
        gcongr
        exact (norm_leftBaseLp_le hX hR hXsub η).trans
          (mul_le_mul_of_nonneg_left hη (Real.sqrt_nonneg _))
    _ < 1 := hw

/-- The explicit uniform complex disc radius `min (1 / 2R) (k₀(R, M) / √3)`. -/
def uniformDiscRadius (R M : ℝ) : ℝ :=
  min (1 / (2 * R)) (uniformBandRadius R M / Real.sqrt 3)

/-- **Uniform resonance-free complex disc:** no contrast with `‖η‖₂ ≤ M` has a complex resonance
of `genOp` in the disc of radius `uniformDiscRadius R M` (which is positive). -/
theorem genResonanceSet_inter_ball_eq_empty_of_norm_le {M : ℝ} (hM : 0 ≤ M) (hη : ‖η‖ ≤ M) :
    genResonanceSet hX hR hXsub η ∩ ball 0 (uniformDiscRadius R M) = ∅ := by
  ext w
  simp only [mem_inter_iff, mem_ball, dist_zero_right, mem_empty_iff_false, iff_false, not_and]
  intro hw hlt
  refine hw (isUnit_one_sub_genOp_of_norm_le hX hR hXsub η hη ?_)
  set a := Real.sqrt (R / (2 * Real.pi)) * M
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) hM
  have h1 : ‖w‖ < 1 / (2 * R) := hlt.trans_le (min_le_left _ _)
  have h2 : ‖w‖ < uniformBandRadius R M / Real.sqrt 3 := hlt.trans_le (min_le_right _ _)
  have hexp : Real.exp (‖w‖ * (2 * R)) ≤ 3 := by
    have : ‖w‖ * (2 * R) ≤ 1 := by
      rw [lt_div_iff₀ (by positivity)] at h1
      linarith
    calc Real.exp (‖w‖ * (2 * R)) ≤ Real.exp 1 := Real.exp_le_exp.mpr this
      _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  have h3 : |Real.sqrt 3 * ‖w‖| < uniformBandRadius R M := by
    rw [abs_of_nonneg (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at h2
    linarith
  have h4 := sq_mul_lt_one_of_abs_lt hM h3
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at h4
  calc ‖w‖ ^ 2 * Real.exp (‖w‖ * (2 * R)) * a ≤ ‖w‖ ^ 2 * 3 * a := by gcongr
    _ = 3 * ‖w‖ ^ 2 * a := by ring
    _ < 1 := h4

include hR in
theorem uniformDiscRadius_pos {M : ℝ} (hM : 0 ≤ M) : 0 < uniformDiscRadius R M := by
  unfold uniformDiscRadius
  exact lt_min (by positivity) (div_pos (uniformBandRadius_pos hM) (by positivity))

/-- **Plane-wave uniqueness on the uniform band:** two contrasts of the ball `‖ηᵢ‖₂ ≤ M` with equal
plane-wave far fields at ONE frequency `0 < k < k₀(R, M)` are equal. No exceptional set, no
passivity. -/
theorem planeWave_farField_uniqueness_uniform_band (η₁ η₂ : SupportedL2 X hX) {M : ℝ}
    (hM : 0 ≤ M) (h₁ : ‖η₁‖ ≤ M) (h₂ : ‖η₂‖ ≤ M) {k : ℝ} (hk : 0 < k)
    (hk₀ : k < uniformBandRadius R M) (hdata : SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂) :
    η₁ = η₂ := by
  have habs : |k| < uniformBandRadius R M := by rwa [abs_of_pos hk]
  exact planeWave_farField_uniqueness_L2 hk hX hR hXsub η₁ η₂
    (isUnit_one_sub_helmholtzVolumeBilin_of_norm_le hX hR hXsub η₁ h₁
      (sq_mul_lt_one_of_abs_lt hM habs))
    (isUnit_one_sub_helmholtzVolumeBilin_of_norm_le hX hR hXsub η₂ h₂
      (sq_mul_lt_one_of_abs_lt hM habs)) hdata

end UniformBand

/-! ## Section 3: local uniformity, non-resonance is open in `(k, η)` -/

section Local

/-- `k ↦ V_k` is continuous (main's Lipschitz bound in the wavenumber). -/
theorem continuous_helmholtzVolumeBilin :
    Continuous fun k : ℝ => helmholtzVolumeBilin k hX hR hXsub := by
  rw [continuous_iff_continuousAt]
  intro k₀
  refine (tendsto_iff_norm_sub_tendsto_zero
    (E := SupportedL2 X hX →L[ℂ] LInfR3 X →L[ℂ] LInfR3 X)).mpr ?_
  have hg : Tendsto (fun k : ℝ => (|k ^ 2 - k₀ ^ 2| + k₀ ^ 2 * (2 * R) * |k - k₀|) *
      Real.sqrt (R / (2 * Real.pi))) (𝓝 k₀) (𝓝 0) := by
    have hc : Continuous fun k : ℝ => (|k ^ 2 - k₀ ^ 2| + k₀ ^ 2 * (2 * R) * |k - k₀|) *
        Real.sqrt (R / (2 * Real.pi)) := by fun_prop
    simpa using hc.tendsto k₀
  exact squeeze_zero (fun k => norm_nonneg
      (helmholtzVolumeBilin k hX hR hXsub - helmholtzVolumeBilin k₀ hX hR hXsub))
    (fun k => MultiFrequencyBeyondBornContinuationND.norm_helmholtzVolumeBilin_sub_le k k₀ hX hR
      hXsub) hg

/-- **Non-resonance is open jointly in frequency and contrast.** -/
theorem isOpen_nonResonant :
    IsOpen {p : ℝ × SupportedL2 X hX | IsUnit (1 - helmholtzVolumeBilin p.1 hX hR hXsub p.2)} := by
  have hc : Continuous fun p : ℝ × SupportedL2 X hX => helmholtzVolumeBilin p.1 hX hR hXsub p.2 :=
    ((continuous_helmholtzVolumeBilin hX hR hXsub).comp continuous_fst).clm_apply continuous_snd
  have hc' : Continuous fun p : ℝ × SupportedL2 X hX =>
      (1 : LInfR3 X →L[ℂ] LInfR3 X) - helmholtzVolumeBilin p.1 hX hR hXsub p.2 :=
    continuous_const.sub hc
  exact Units.isOpen.preimage hc'

/-- **Local uniformity.** If a compact frequency set `K` contains no real resonance of `η₀`, then
it contains no real resonance of any contrast `η` in an `L²`-ball around `η₀`. -/
theorem exists_ball_disjoint_realResonanceSet (η₀ : SupportedL2 X hX) {K : Set ℝ}
    (hK : IsCompact K) (h : Disjoint K (realResonanceSet hX hR hXsub η₀)) :
    ∃ δ > 0, ∀ η : SupportedL2 X hX, dist η η₀ < δ →
      Disjoint K (realResonanceSet hX hR hXsub η) := by
  have key : ∀ (η : SupportedL2 X hX) (k : ℝ),
      k ∉ realResonanceSet hX hR hXsub η ↔ IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) :=
    fun _ _ => not_not
  have hsub : K ×ˢ ({η₀} : Set (SupportedL2 X hX)) ⊆
      {p : ℝ × SupportedL2 X hX | IsUnit (1 - helmholtzVolumeBilin p.1 hX hR hXsub p.2)} := by
    rintro ⟨k, η⟩ ⟨hk, hη⟩
    change k ∈ K at hk
    change η = η₀ at hη
    subst hη
    change IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)
    exact (key η k).mp (Set.disjoint_left.mp h hk)
  obtain ⟨u, v, -, hv, hKu, hηv, huv⟩ := generalized_tube_lemma hK isCompact_singleton
    (isOpen_nonResonant hX hR hXsub) hsub
  have hev : v ∈ 𝓝 η₀ := hv.mem_nhds (hηv (mem_singleton η₀))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ, hδ, fun η hη => Set.disjoint_left.mpr fun k hk hres => ?_⟩
  have hηv' : η ∈ v := hball hη
  have hmem : (k, η) ∈ u ×ˢ v := ⟨hKu hk, hηv'⟩
  have hu := huv hmem
  change IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) at hu
  exact (key η k).mpr hu hres

/-- **Locally uniform plane-wave uniqueness.** If a compact set `K ⊆ (0, ∞)` of frequencies
contains no real resonance of `η₀`, there is `δ > 0` such that any two contrasts within `δ` of
`η₀` (in `L²`) with equal plane-wave far fields at some `k ∈ K` are equal. -/
theorem planeWave_farField_uniqueness_near (η₀ : SupportedL2 X hX) {K : Set ℝ}
    (hK : IsCompact K) (hpos : ∀ k ∈ K, 0 < k)
    (h : Disjoint K (realResonanceSet hX hR hXsub η₀)) :
    ∃ δ > 0, ∀ η₁ η₂ : SupportedL2 X hX, dist η₁ η₀ < δ → dist η₂ η₀ < δ →
      ∀ k ∈ K, SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂ → η₁ = η₂ := by
  obtain ⟨δ, hδ, hball⟩ := exists_ball_disjoint_realResonanceSet hX hR hXsub η₀ hK h
  refine ⟨δ, hδ, fun η₁ η₂ h₁ h₂ k hk hdata => ?_⟩
  exact planeWave_farField_uniqueness_L2 (hpos k hk) hX hR hXsub η₁ η₂
    (not_not.mp (Set.disjoint_left.mp (hball η₁ h₁) hk))
    (not_not.mp (Set.disjoint_left.mp (hball η₂ h₂) hk)) hdata

end Local

end MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND
