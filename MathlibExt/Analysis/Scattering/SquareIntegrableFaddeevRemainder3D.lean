/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D
public import MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D

/-!
# The Faddeev CGO remainder of a square-integrable contrast (3D)

Rung 3 of extending plane-wave uniqueness (#747) from bounded to square-integrable contrasts.
`SquareIntegrableCGORemainder3D` solves `r̂ = m · (g + Q r)^` with `ℓ¹` coefficients for any
`Q ∈ L²(𝕋³)` and any small square-summable multiplier `m`; `FaddeevLatticeSum3D` bounds
`Σ ‖λ_n(ζ, b)‖⁻²` uniformly. Here both are instantiated at the data of the CGO construction of
`CGOProductsCompleteness3D`:

* the multiplier is the frame-general Faddeev resolvent symbol `m_n = λ_n(ζ, b)⁻¹`, with
  `C₀² = sup Σ ‖λ_n‖⁻²` (`FaddeevLatticeSum3D`) and `δ = L / (2 π c)` (`norm_inv_faddeevEigG_le`);
* the potential is the torus contrast `Q = k² 1_X η ∘ Q_L` of an `η ∈ L²(ℝ³)`;
* the source is `g = conj(e^{iπ⟨b₂,·⟩/L}) Q`, as in `torusSource`.

## Main results

* `torusContrastL2`, `memLp_torusContrastL2`, `stronglyMeasurable_torusContrastL2`,
  `torusSourceL2`, `norm_torusSourceL2`: the `L²` potential and source on `𝕋³`.
* **`exists_cgoRemainderL2`**: for every `η ∈ L²(ℝ³)`, frame `b` and `L > 0` there are
  `c₀ ≥ 1`, `K₁, K₂ ≥ 0` such that for every `ζ` with `ζ · ζ = k²` that is Faddeev-admissible for
  `b` at a level `c ≥ c₀` there is a unique `r̂ ∈ ℓ¹(ℤ³)` solving the periodic Faddeev equation
  `r = G_{ζ,b}(g + Q r)` in `L²(𝕋³)` (`r` the function with coefficients `r̂`), and
  `‖r̂‖_{ℓ¹} ≤ K₁` (so `|r| ≤ K₁` a.e.), `‖r‖_{L²} ≤ K₂ · L / (2 π c)`.
* **`synthL1_eq_cgoRemainderG`**: for a bounded `η` (and any `L²` representative of it on `X`),
  every such solution equals the Neumann-series remainder `cgoRemainderG` once
  `c > L k² ‖η‖∞ / (2π)`. So the `L²` CGO family extends the bounded one.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D

open MeasureTheory Filter Topology UnitAddTorus
open scoped ENNReal ComplexConjugate

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND
open MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D
open MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D

/-- As in `Mathlib.Analysis.Fourier.AddCircleMulti`, `ℝ / ℤ` carries the normalised Haar
measure. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### Section 1: the torus contrast and source of an `L²` contrast -/

section Contrast

/-- Pullback of `k² 1_X η` to `𝕋³` through the box chart, for `η ∈ L²(ℝ³)`. -/
def torusContrastL2 (k : ℝ) (X : Set R3) (η : Lp ℂ 2 (volume : Measure R3))
    (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (τ : UnitAddTorus (Fin 3)) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) * X.indicator (η : R3 → ℂ) (torusToBox b L τ)

theorem stronglyMeasurable_torusContrastL2 (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : Lp ℂ 2 (volume : Measure R3)) (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) :
    StronglyMeasurable (torusContrastL2 k X η b L) :=
  stronglyMeasurable_const.mul
    (((Lp.stronglyMeasurable η).indicator hX).comp_measurable (measurable_torusToBox b L))

theorem memLp_torusContrastL2 (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : Lp ℂ 2 (volume : Measure R3)) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) : MemLp (torusContrastL2 k X η b L) 2 torusMeasure3 := by
  have h1 : MemLp (X.indicator (η : R3 → ℂ)) 2 (volume : Measure R3) :=
    (Lp.memLp η).indicator hX.nullMeasurableSet
  have h2 : MemLp (X.indicator (η : R3 → ℂ)) 2 (Measure.map (torusToBox b L) torusMeasure3) := by
    rw [map_torusToBox_eq b hL]
    exact (h1.restrict _).smul_measure ENNReal.ofReal_ne_top
  have h3 := (memLp_map_measure_iff h2.aestronglyMeasurable
    (measurable_torusToBox b L).aemeasurable).mp h2
  exact h3.const_mul ((k ^ 2 : ℝ) : ℂ)

/-- The phase-shifted source `conj(e^{iπ⟨b₂,x⟩/L}) Q` as a function on `𝕋³`. -/
def torusSourceFunL2 (k : ℝ) (X : Set R3) (η : Lp ℂ 2 (volume : Measure R3))
    (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (τ : UnitAddTorus (Fin 3)) : ℂ :=
  conj (halfPhase b L (torusToBox b L τ)) * torusContrastL2 k X η b L τ

theorem norm_torusSourceFunL2 (k : ℝ) (X : Set R3) (η : Lp ℂ 2 (volume : Measure R3))
    (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (τ : UnitAddTorus (Fin 3)) :
    ‖torusSourceFunL2 k X η b L τ‖ = ‖torusContrastL2 k X η b L τ‖ := by
  rw [torusSourceFunL2, norm_mul, RCLike.norm_conj, norm_halfPhase, one_mul]

theorem memLp_torusSourceFunL2 (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : Lp ℂ 2 (volume : Measure R3)) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) : MemLp (torusSourceFunL2 k X η b L) 2 torusMeasure3 := by
  have hmeas : AEStronglyMeasurable (torusSourceFunL2 k X η b L) torusMeasure3 :=
    (Complex.continuous_conj.measurable.comp
      ((measurable_halfPhase b L).comp (measurable_torusToBox b L))).aestronglyMeasurable.mul
      (stronglyMeasurable_torusContrastL2 k hX η b L).aestronglyMeasurable
  exact (memLp_torusContrastL2 k hX η b hL).of_le hmeas
    (Eventually.of_forall fun τ => (norm_torusSourceFunL2 k X η b L τ).le)

/-- The source of the periodic Faddeev CGO equation of an `L²` contrast, in `L²(𝕋³)`. -/
def torusSourceL2 (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : Lp ℂ 2 (volume : Measure R3))
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) : L2Torus3 :=
  (memLp_torusSourceFunL2 k hX η b hL).toLp _

theorem norm_torusSourceL2 (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : Lp ℂ 2 (volume : Measure R3)) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) : ‖torusSourceL2 k hX η b hL‖ = l2Norm (torusContrastL2 k X η b L) := by
  rw [torusSourceL2, Lp.norm_toLp, l2Norm,
    eLpNorm_congr_norm_ae (memLp_torusSourceFunL2 k hX η b hL).aestronglyMeasurable
      (memLp_torusContrastL2 k hX η b hL).aestronglyMeasurable
      (Eventually.of_forall (norm_torusSourceFunL2 k X η b L))]

end Contrast

/-! ### Section 2: the Faddeev multiplier -/

section Multiplier

/-- **Uniform square-summability of the Faddeev resolvent symbol.** For fixed `k` and `L > 0`
there is `C₀ ≥ 0` with `Σ ‖λ_n(ζ, b)⁻¹‖² ≤ C₀²` for every frame `b` and every `ζ` with
`ζ · ζ = k²` that is Faddeev-admissible for `b` at a level `c ≥ 1`. -/
theorem exists_tsum_sq_norm_inv_faddeevEigG_le (k : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (c : ℝ),
      FaddeevAdmissible ζ b c → 1 ≤ c → cdot ζ ζ = (k : ℂ) ^ 2 →
      Summable (fun n : Fin 3 → ℤ => ‖(faddeevEigG ζ b L n)⁻¹‖ ^ 2) ∧
        ∑' n : Fin 3 → ℤ, ‖(faddeevEigG ζ b L n)⁻¹‖ ^ 2 ≤ C₀ ^ 2 := by
  obtain ⟨C, hC⟩ := summable_and_tsum_inv_normSq_faddeevEigG_le k hL
  refine ⟨Real.sqrt (max C 0), Real.sqrt_nonneg _, fun ζ b c hadm hc hζ => ?_⟩
  have heq : (fun n : Fin 3 → ℤ => ‖(faddeevEigG ζ b L n)⁻¹‖ ^ 2) =
      fun n => (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ := by
    funext n; rw [norm_inv, inv_pow]
  obtain ⟨hs, hle⟩ := hC ζ b c hadm hc hζ
  rw [heq, Real.sq_sqrt (le_max_right C 0)]
  exact ⟨hs, hle.trans (le_max_left C 0)⟩

/-- `L / (2 π c) ≤ δ₀` once `c ≥ L / (2 π δ₀)`. -/
theorem resolventBound_le {L δ₀ c : ℝ} (hL : 0 < L) (hδ₀ : 0 < δ₀)
    (hc : L / (2 * Real.pi * δ₀) ≤ c) : L / (2 * Real.pi * c) ≤ δ₀ := by
  have hpi := Real.pi_pos
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  rw [div_le_iff₀ (by positivity)] at hc ⊢
  nlinarith

end Multiplier

/-! ### Section 3: the `L²` Faddeev CGO remainder -/

section Remainder

/-- The coefficient form of the periodic Faddeev equation is the equation in `L²(𝕋³)`. -/
theorem synthL1_eq_faddeevTorusOpG_iff {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {c : ℝ} (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (f : L2Torus3) (r : l1Z3) :
    synthL1 r = faddeevTorusOpG ζ b h hL f ↔
      ∀ n, r n = (faddeevEigG ζ b L n)⁻¹ * (mFourierBasis (d := Fin 3)).repr f n := by
  constructor
  · intro hr n
    rw [← faddeevTorusOpG_repr h hL f n, ← hr, repr_synthL1]
  · intro hr
    apply (mFourierBasis (d := Fin 3)).repr.injective
    ext n
    rw [repr_synthL1, faddeevTorusOpG_repr h hL f n, hr n]

/-- **THE FADDEEV CGO REMAINDER OF A SQUARE-INTEGRABLE CONTRAST (3D).** For `η ∈ L²(ℝ³)`,
measurable `X`, a frame `b` and `L > 0` there are `c₀ ≥ 1` and `K₁, K₂ ≥ 0` such that for every
`ζ` with `ζ · ζ = k²` that is Faddeev-admissible for `b` at a level `c ≥ c₀`, the periodic
Faddeev equation `r = G_{ζ,b}(g + Q r)` (`Q = k² 1_X η ∘ Q_L`, `g` the phase-shifted source) has
exactly one solution with `ℓ¹` Fourier coefficients, and that solution satisfies
`‖r̂‖_{ℓ¹} ≤ K₁`, `|r| ≤ K₁` a.e. on `𝕋³` and `‖r‖_{L²} ≤ K₂ · L / (2 π c)`. -/
theorem exists_cgoRemainderL2 (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : Lp ℂ 2 (volume : Measure R3)) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) :
    ∃ c₀ K₁ K₂ : ℝ, 1 ≤ c₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (ζ : ComplexVec3) (c : ℝ) (h : FaddeevAdmissible ζ b c), c₀ ≤ c →
        cdot ζ ζ = (k : ℂ) ^ 2 →
        ∃ r : l1Z3,
          synthL1 r = faddeevTorusOpG ζ b h hL (torusSourceL2 k hX η b hL +
            potMulL1 (torusContrastL2 k X η b L) (memLp_torusContrastL2 k hX η b hL) r) ∧
          ‖r‖ ≤ K₁ ∧
          (∀ᵐ τ ∂torusMeasure3, ‖(synthL1 r : UnitAddTorus (Fin 3) → ℂ) τ‖ ≤ K₁) ∧
          ‖synthL1 r‖ ≤ K₂ * (L / (2 * Real.pi * c)) ∧
          ∀ r' : l1Z3,
            synthL1 r' = faddeevTorusOpG ζ b h hL (torusSourceL2 k hX η b hL +
              potMulL1 (torusContrastL2 k X η b L) (memLp_torusContrastL2 k hX η b hL) r') →
            r' = r := by
  set Q := torusContrastL2 k X η b L with hQdef
  have hQ := memLp_torusContrastL2 k hX η b hL
  have hQm := stronglyMeasurable_torusContrastL2 k hX η b L
  set g := torusSourceL2 k hX η b hL with hgdef
  have hg : ‖g‖ = l2Norm Q := norm_torusSourceL2 k hX η b hL
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_tsum_sq_norm_inv_faddeevEigG_le k hL
  obtain ⟨δ₁, hδ₁, hR2⟩ := exists_bounded_remainder Q hQ hQm hC₀0
  obtain ⟨δ₂, hδ₂, hT2⟩ := exists_delta_norm_iterL1_iterL1_le Q hQ hQm hC₀0
  set δ₀ := min δ₁ δ₂ with hδ₀def
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  set K₁ := 2 * (1 + C₀ * l2Norm Q) * (C₀ * l2Norm Q) with hK₁def
  have hQ0 := l2Norm_nonneg Q
  have hK₁ : 0 ≤ K₁ := by positivity
  refine ⟨max 1 (L / (2 * Real.pi * δ₀)), K₁, l2Norm Q * (1 + K₁), le_max_left _ _, hK₁,
    by positivity, fun ζ c h hc hζ => ?_⟩
  have hc1 : 1 ≤ c := (le_max_left _ _).trans hc
  have hδ : L / (2 * Real.pi * c) ≤ δ₀ := resolventBound_le hL hδ₀ ((le_max_right _ _).trans hc)
  have hδ0 : 0 ≤ L / (2 * Real.pi * c) := resolventBound_nonneg h hL
  obtain ⟨hm, hmC⟩ := hC₀ ζ b c h hc1 hζ
  have hmδ : ∀ n, ‖(faddeevEigG ζ b L n)⁻¹‖ ≤ L / (2 * Real.pi * c) :=
    norm_inv_faddeevEigG_le h hL
  obtain ⟨r, ⟨hr, hr1, hr2⟩, -⟩ := hR2 (fun n => (faddeevEigG ζ b L n)⁻¹) hm hmC hδ0
    (hδ.trans (min_le_left _ _)) hmδ g
  have hT2' := hT2 (fun n => (faddeevEigG ζ b L n)⁻¹) hm hmC hδ0 (hδ.trans (min_le_right _ _))
    hmδ
  have hr1' : ‖r‖ ≤ K₁ := by rw [hg] at hr1; exact hr1
  refine ⟨r, (synthL1_eq_faddeevTorusOpG_iff h hL _ r).mpr hr, hr1', ?_, ?_, ?_⟩
  · filter_upwards [ae_norm_synthL1_le r] with τ hτ
    exact hτ.trans hr1'
  · rw [norm_synthL1]
    calc ‖l1ToL2 r‖ ≤ L / (2 * Real.pi * c) * (‖g‖ + l2Norm Q * ‖r‖) := hr2
      _ ≤ L / (2 * Real.pi * c) * (l2Norm Q + l2Norm Q * K₁) := by
          rw [hg]; gcongr
      _ = l2Norm Q * (1 + K₁) * (L / (2 * Real.pi * c)) := by ring
  · intro r' hr'
    have hr'c := (synthL1_eq_faddeevTorusOpG_iff h hL _ r').mp hr'
    set T := iterL1 Q hQ (fun n => (faddeevEigG ζ b L n)⁻¹) hm hmC hC₀0 with hTdef
    -- the difference solves the homogeneous equation `d = T d`
    have hd : r' - r = 0 + T (r' - r) := by
      ext n
      rw [zero_add, iterL1_apply]
      change r' n - r n = (faddeevEigG ζ b L n)⁻¹ *
        (mFourierBasis (d := Fin 3)).repr (potMulL1 Q hQ (r' - r)) n
      rw [hr'c n, hr n, map_sub, map_add, map_add, map_sub]
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply]
      ring
    have h0 := norm_le_of_fixedPoint Q hQ _ hm hmC hC₀0 hT2' hd
    rw [norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end Remainder

/-! ### Section 4: agreement with the bounded-contrast remainder -/

section Bounded

theorem quasiMeasurePreserving_torusToBox' (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) : QuasiMeasurePreserving (torusToBox b L) torusMeasure3 (volume : Measure R3) :=
  ⟨(measurable_torusToBox b L).aemeasurable, by
    rw [map_torusToBox_eq b hL]
    exact Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous⟩

/-- An `L²` representative of a bounded contrast has the same torus contrast. -/
theorem torusContrastL2_ae_eq (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    (η₂ : Lp ℂ 2 (volume : Measure R3))
    (hη : ∀ᵐ x ∂(volume : Measure R3).restrict X, (η₂ : R3 → ℂ) x = (η : R3 → ℂ) x)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    torusContrastL2 k X η₂ b L =ᵐ[torusMeasure3] torusContrastFun k η b L := by
  have h1 : X.indicator (η₂ : R3 → ℂ) =ᵐ[(volume : Measure R3)] X.indicator (η : R3 → ℂ) := by
    filter_upwards [(ae_restrict_iff' hX).mp hη] with x hx
    by_cases hxX : x ∈ X
    · rw [Set.indicator_of_mem hxX, Set.indicator_of_mem hxX, hx hxX]
    · rw [Set.indicator_of_notMem hxX, Set.indicator_of_notMem hxX]
  filter_upwards [(quasiMeasurePreserving_torusToBox' b hL).ae_eq_comp h1] with τ hτ
  simp only [torusContrastL2, torusContrastFun]
  exact congrArg _ hτ

/-- **The `L²` CGO remainder extends the bounded one.** If `η` is bounded on `X` and `η₂ ∈ L²`
agrees with it a.e. on `X`, every solution with `ℓ¹` coefficients of the `L²` periodic Faddeev
equation is the Neumann-series remainder `cgoRemainderG` once `c > L k² ‖η‖∞ / (2 π)`. -/
theorem synthL1_eq_cgoRemainderG (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    (η₂ : Lp ℂ 2 (volume : Measure R3))
    (hη : ∀ᵐ x ∂(volume : Measure R3).restrict X, (η₂ : R3 → ℂ) x = (η : R3 → ℂ) x)
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ} (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) (hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) (r : l1Z3)
    (hr : synthL1 r = faddeevTorusOpG ζ b h hL (torusSourceL2 k hX η₂ b hL +
      potMulL1 (torusContrastL2 k X η₂ b L) (memLp_torusContrastL2 k hX η₂ b hL) r)) :
    synthL1 r = cgoRemainderG ζ b k hX η h hL := by
  have hQ := torusContrastL2_ae_eq k hX η η₂ hη b hL
  have hS : torusSourceL2 k hX η₂ b hL = torusSource k hX η b hL := by
    apply Lp.ext
    have h3 : (torusSource k hX η b hL : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
        fun τ => conj (halfPhase b L (torusToBox b L τ)) * torusContrastFun k η b L τ := by
      unfold torusSource
      exact MemLp.coeFn_toLp _
    filter_upwards [(memLp_torusSourceFunL2 k hX η₂ b hL).coeFn_toLp, hQ, h3] with τ h1 h2 h3
    rw [torusSourceL2, h1, h3, torusSourceFunL2, h2]
  have hM : potMulL1 (torusContrastL2 k X η₂ b L) (memLp_torusContrastL2 k hX η₂ b hL) r =
      torusContrastMulCLM k hX η b hL (synthL1 r) := by
    apply Lp.ext
    filter_upwards [potMulL1_coeFn _ (memLp_torusContrastL2 k hX η₂ b hL) r, hQ,
      torusContrastMulCLM_coeFn k hX η b hL (synthL1 r)] with τ h1 h2 h3
    rw [h1, h3, h2]
  set T := cgoIterOpG ζ b k hX η h hL with hTdef
  set y := cgoRemainderG ζ b k hX η h hL with hydef
  have hy := cgoRemainderG_solves ζ b k hX η h hL hc_big
  have hT : ‖T‖ < 1 := norm_cgoIterOpG_lt_one ζ b k hX η h hL hc_big
  set x := synthL1 r with hxdef
  have hx : x - T x = faddeevTorusOpG ζ b h hL (torusSource k hX η b hL) := by
    have : T x = faddeevTorusOpG ζ b h hL (torusContrastMulCLM k hX η b hL x) := rfl
    rw [this]
    nth_rewrite 1 [hr]
    rw [hS, hM, map_add]
    abel
  have hdiff : x - y = T (x - y) := by
    have hy' : y - T y = faddeevTorusOpG ζ b h hL (torusSource k hX η b hL) := hy
    rw [map_sub]
    exact (sub_eq_sub_iff_sub_eq_sub).mp (hx.trans hy'.symm)
  have hle : ‖x - y‖ ≤ ‖T‖ * ‖x - y‖ := by
    conv_lhs => rw [hdiff]
    exact T.le_opNorm _
  have h0 : ‖x - y‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

end Bounded

end MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D
