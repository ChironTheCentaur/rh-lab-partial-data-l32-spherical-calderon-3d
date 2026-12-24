/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND

/-!
# Nonlinear 3D Far-Field Asymptotics, Flux Limit, Herglotz Injectivity & a Rellich Lemma

Track Z rung Z3 (builds on Track A Steps 46/48/50 and the Step 46 pointwise far-field bound
`norm_helmholtzVolumeRaw_sub_farField_le`, which is cited, not re-proved).

## Main results

1. **Uniform `O(1/r)` far-field expansion and flux limit (`Section 1`).** For every bounded
   scatterer, every `η` and every `u ∈ L^∞(X)`: `‖r e^{-ikr} uˢ(rω) - A_∞(ω)‖ ≤ C/r` for `r ≥ 2R`
   uniformly in `ω ∈ S²` (`norm_normalizedScattered_sub_le`,
   `tendstoUniformly_normalizedScattered`);
   `lim_{r→∞} ∫_{S²} |r uˢ(rω)|² dσ = ∫_{S²} |A_∞|² dσ` (`tendsto_flux_S2`); the flux vanishes iff
   `A_∞ = 0` σ-a.e. (`tendsto_flux_zero_iff`).
2. **Herglotz injectivity (`Sections 2-3`).** The incident Herglotz wave
   `v_g(x) = ∫_{S²} g(θ) e^{ik⟨x,θ⟩} dσ(θ)` is continuous; if it vanishes on a ball it vanishes on
   `ℝ³` (identity theorem on every complexified line, `herglotzIncident3D_eq_zero_of_ball`); and
   `v_g ≡ 0` forces `g = 0` for `k ≠ 0` (Stone–Weierstrass density of plane waves in `C(S²)`,
   `eq_zero_of_herglotzIncident3D_eq_zero`). Step 50's `L^∞(X)`-valued Bochner integral is `v_g`
   a.e. on `X` (`herglotzIncidentLInf_coeFn`), so the **nonlinear** Herglotz wavefield
   `g ↦ H_g = (1 - G_{k,0} η)⁻¹ v_g` is injective whenever `X` contains a ball
   (`herglotzWavefield3D_injective`, zero Born smallness).
3. **Passive kernel rigidity.** If `Im η > 0` a.e. on `X`, then `‖S g‖ = ‖g‖ ⇒ g = 0`
   (`eq_zero_of_norm_scatteringMatrix3D_eq`, from Step 50's energy identity) and the far-field
   operator is injective (`farFieldOp3D_injective_of_absorbing`).
4. **Rellich's lemma for radiating multipole expansions (`Section 4`).** With Rayleigh's explicit
   spherical Hankel functions `h_l` (`sphHankel1`, `|r h_l(kr)| → 1/k`) and any orthonormal family
   `Y_i` in `L²(S²)`, the exterior expansion `u(r·) = Σ_{i∈s} a_i h_{l_i}(kr) Y_i` has flux at
   infinity exactly `k⁻² Σ|a_i|²` (`tendsto_flux_multipoleField`); flux `→ 0` forces every
   `a_i = 0` and `u ≡ 0` on every exterior sphere (`rellich_multipoleField`).
5. Capstone `rellich_exterior_uniqueness_and_herglotz_3D`.

## Honest scope

* Rellich is proved for **finite** multipole expansions with an abstract orthonormal angular family;
  the spherical harmonics themselves, the Hankel ODE, completeness of the expansion for general
  radiating Helmholtz solutions, and the step "far field `= 0` ⇒ `uˢ ≡ 0` outside `B(0,R)`" for the
  volume potential (unique continuation) are NOT ATTACKED.
* Herglotz injectivity needs `X` to contain a ball (a positive-measure set without interior would
  need real-analytic unique continuation from a measurable set: NOT ATTACKED).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND

open scoped RealInnerProductSpace ComplexConjugate ENNReal NNReal Topology
open MeasureTheory Filter Metric Set
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND

noncomputable section

/-! ## Section 1: Uniform `O(1/r)` far-field expansion on `S²` and the flux limit -/

section FarFieldFlux

/-- Explicit constant of the uniform `O(1/r)` far-field remainder (Step 46 bound times `r`). -/
def farFieldRemConst (k : ℝ) {X : Set R3} {hX : MeasurableSet X} (R : ℝ)
    (η : SupportedL2 X hX) (u : LInfR3 X) : ℝ :=
  k ^ 2 * (2 * R + |k| * R ^ 2) * Real.sqrt (volume X).toReal / (4 * Real.pi) * ‖η‖ * ‖u‖

theorem farFieldRemConst_nonneg (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (η : SupportedL2 X hX) (u : LInfR3 X) :
    0 ≤ farFieldRemConst k R η u := by
  unfold farFieldRemConst; positivity

/-- Uniform bound on the far-field amplitude. -/
def farFieldAmpBound (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) : ℝ :=
  k ^ 2 / (4 * Real.pi) * Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u‖

theorem farFieldAmpBound_nonneg (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) : 0 ≤ farFieldAmpBound k η u := by
  unfold farFieldAmpBound; positivity

/-- The normalized far-field sample `r e^{-ikr} uˢ(r ω)`. -/
def normalizedScattered (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (r : ℝ) (ω : R3) : ℂ :=
  (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) * helmholtzVolumeRaw k η u (r • ω)

theorem norm_normalizedScattered (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (r : ℝ) (ω : R3) :
    ‖normalizedScattered k η u r ω‖ = ‖(r : ℂ) * helmholtzVolumeRaw k η u (r • ω)‖ := by
  unfold normalizedScattered
  rw [norm_mul, norm_mul, norm_mul,
    show -(Complex.I * (k : ℂ) * (r : ℂ)) = ((-(k * r) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Uniform `O(1/r)` far-field expansion** on the unit sphere: for every `r ≥ 2R` and every unit
`ω`, `‖r e^{-ikr} uˢ(rω) - A_∞(ω)‖ ≤ C / r` with `C = farFieldRemConst` independent of `ω`. -/
theorem norm_normalizedScattered_sub_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R r : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1) (hr : 2 * R ≤ r) :
    ‖normalizedScattered k η u r ω - farFieldAmplitude3D k η u ω‖ ≤
      farFieldRemConst k R η u / r := by
  have hr_pos : 0 < r := by linarith
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hexp_inv : Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
      Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hfactor : normalizedScattered k η u r ω - farFieldAmplitude3D k η u ω =
      (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
        (helmholtzVolumeRaw k η u (r • ω) -
          Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) *
            farFieldAmplitude3D k η u ω) := by
    unfold normalizedScattered
    rw [mul_sub]
    congr 1
    calc farFieldAmplitude3D k η u ω
        = ((r : ℂ) * (r : ℂ)⁻¹) *
            (Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) *
              Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))) *
            farFieldAmplitude3D k η u ω := by
          rw [mul_inv_cancel₀ hr_ne, hexp_inv, mul_one, one_mul]
      _ = _ := by rw [div_eq_mul_inv]; ring
  rw [hfactor, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
    show -(Complex.I * (k : ℂ) * (r : ℂ)) = ((-(k * r) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hbd := norm_helmholtzVolumeRaw_sub_farField_le k hR hXsub η u hω hr
  calc r * ‖helmholtzVolumeRaw k η u (r • ω) -
          Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / (r : ℂ) *
            farFieldAmplitude3D k η u ω‖
      ≤ r * (k ^ 2 * (2 * R + |k| * R ^ 2) * Real.sqrt (volume X).toReal /
          (4 * Real.pi * r ^ 2) * ‖η‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hbd hr_pos.le
    _ = farFieldRemConst k R η u / r := by
        unfold farFieldRemConst
        field_simp [hr_pos.ne']

/-- **Uniform far-field limit on `S²`:** `r e^{-ikr} uˢ(r ω) → A_∞(ω)` uniformly in `ω ∈ S²`. -/
theorem tendstoUniformly_normalizedScattered (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    TendstoUniformly (fun (r : ℝ) (ω : S2) => normalizedScattered k η u r (ω : R3))
      (fun ω : S2 => farFieldAmplitude3D k η u (ω : R3)) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Tendsto (fun r : ℝ => farFieldRemConst k R η u / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [(hlim.eventually (gt_mem_nhds hε)), eventually_ge_atTop (2 * R)] with r hr h2
  intro ω
  rw [dist_comm, dist_eq_norm]
  have hω : ‖(ω : R3)‖ = 1 := by simp
  exact (norm_normalizedScattered_sub_le k hR hXsub η u hω h2).trans_lt hr

theorem aestronglyMeasurable_scattered_S2 (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (r : ℝ) :
    AEStronglyMeasurable (fun ω : S2 => helmholtzVolumeRaw k η u (r • (ω : R3))) σS2 := by
  unfold helmholtzVolumeRaw
  refine AEStronglyMeasurable.const_mul ?_ _
  have hρ : AEStronglyMeasurable (fun y : R3 => (η : L2R 3) y * u y)
      ((volume : Measure R3).restrict X) :=
    (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
  have hG : Measurable (fun p : S2 × R3 => helmholtzGreen3D k (r • (p.1 : R3) - p.2)) :=
    (measurable_helmholtzGreen3D k).comp
      ((((continuous_const_smul r).comp continuous_subtype_val).measurable.comp
        measurable_fst).sub measurable_snd)
  exact (hG.aestronglyMeasurable.mul hρ.comp_snd).integral_prod_right'

theorem aestronglyMeasurable_farField_S2 (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    AEStronglyMeasurable (fun ω : S2 => farFieldAmplitude3D k η u (ω : R3)) σS2 := by
  unfold farFieldAmplitude3D
  refine AEStronglyMeasurable.const_mul ?_ _
  have hρ : AEStronglyMeasurable (fun y : R3 => (η : L2R 3) y * u y)
      ((volume : Measure R3).restrict X) :=
    (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
  have hE : Continuous (fun p : S2 × R3 =>
      Complex.exp (-(Complex.I * (k : ℂ) * (⟪p.2, (p.1 : R3)⟫ : ℂ)))) := by fun_prop
  exact (hE.aestronglyMeasurable.mul hρ.comp_snd).integral_prod_right'

/-- **Flux limit:** `lim_{r→∞} ∫_{S²} |r uˢ(r ω)|² dσ(ω) = ∫_{S²} |A_∞(ω)|² dσ(ω)`, for every
bounded scatterer, every `η` and every field `u ∈ L^∞(X)` (no Born smallness). -/
theorem tendsto_flux_S2 (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    Tendsto (fun r : ℝ => ∫ ω : S2, ‖(r : ℂ) * helmholtzVolumeRaw k η u (r • (ω : R3))‖ ^ 2 ∂σS2)
      atTop (𝓝 (∫ ω : S2, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2 ∂σS2)) := by
  set C := farFieldRemConst k R η u
  set M := farFieldAmpBound k η u
  set V := σS2.real Set.univ
  have hC := farFieldRemConst_nonneg k hR η u
  have hM := farFieldAmpBound_nonneg k η u
  have hA_le : ∀ ω : S2, ‖farFieldAmplitude3D k η u (ω : R3)‖ ≤ M := fun ω =>
    norm_farFieldAmplitude3D_le k (ω : R3) hXsub η u
  have hAm := aestronglyMeasurable_farField_S2 k η u
  have hA2 : Integrable (fun ω : S2 => ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2) σS2 :=
    Integrable.of_bound (hAm.norm.pow 2) (M ^ 2) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hA_le ω) 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun r : ℝ => C / r * (2 * M + C / r) * V) atTop (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ => C / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have := (h0.mul ((tendsto_const_nhds (x := 2 * M)).add h0)).mul_const V
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 * R)] with r hr
  have hr_pos : 0 < r := by linarith
  have hpt : ∀ ω : S2, ‖(r : ℂ) * helmholtzVolumeRaw k η u (r • (ω : R3))‖ ≤ M + C / r ∧
      |‖(r : ℂ) * helmholtzVolumeRaw k η u (r • (ω : R3))‖ ^ 2 -
        ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2| ≤ C / r * (2 * M + C / r) := by
    intro ω
    have hω : ‖(ω : R3)‖ = 1 := by simp
    have hd := norm_normalizedScattered_sub_le k hR hXsub η u hω hr
    rw [← norm_normalizedScattered k η u r (ω : R3)]
    set a := ‖normalizedScattered k η u r (ω : R3)‖
    set b := ‖farFieldAmplitude3D k η u (ω : R3)‖
    have hab : |a - b| ≤ C / r := (abs_norm_sub_norm_le _ _).trans hd
    have hb := hA_le ω
    have ha0 : 0 ≤ a := norm_nonneg _
    have hb0 : 0 ≤ b := norm_nonneg _
    have hCr : 0 ≤ C / r := div_nonneg hC hr_pos.le
    have ha : a ≤ M + C / r := by
      have := (abs_le.mp hab).2; linarith
    refine ⟨ha, ?_⟩
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ a + b)]
    exact mul_le_mul hab (by linarith) (by positivity) hCr
  have hfm : AEStronglyMeasurable
      (fun ω : S2 => (r : ℂ) * helmholtzVolumeRaw k η u (r • (ω : R3))) σS2 :=
    (aestronglyMeasurable_scattered_S2 k η u r).const_mul _
  have hf2 : Integrable
      (fun ω : S2 => ‖(r : ℂ) * helmholtzVolumeRaw k η u (r • (ω : R3))‖ ^ 2) σS2 :=
    Integrable.of_bound (hfm.norm.pow 2) ((M + C / r) ^ 2) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hpt ω).1 2)
  rw [← integral_sub hf2 hA2]
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (hpt ω).2

/-- **Far-field half of Rellich's lemma:** the flux at infinity vanishes iff the far-field pattern
vanishes `σ`-a.e. on `S²`. -/
theorem tendsto_flux_zero_iff (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    Tendsto (fun r : ℝ => ∫ ω : S2, ‖(r : ℂ) * helmholtzVolumeRaw k η u (r • (ω : R3))‖ ^ 2 ∂σS2)
        atTop (𝓝 0) ↔
      (fun ω : S2 => farFieldAmplitude3D k η u (ω : R3)) =ᵐ[σS2] 0 := by
  have hT := tendsto_flux_S2 k hR hXsub η u
  have hAm := aestronglyMeasurable_farField_S2 k η u
  have hA2 : Integrable (fun ω : S2 => ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2) σS2 :=
    Integrable.of_bound (hAm.norm.pow 2) (farFieldAmpBound k η u ^ 2)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_farFieldAmplitude3D_le k (ω : R3) hXsub η u) 2)
  have hiff : (∫ ω : S2, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2 ∂σS2) = 0 ↔
      (fun ω : S2 => farFieldAmplitude3D k η u (ω : R3)) =ᵐ[σS2] 0 := by
    rw [integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω => by positivity) hA2]
    constructor <;> intro h <;> filter_upwards [h] with ω hω
    · simpa using hω
    · simp [hω]
  rw [← hiff]
  constructor
  · intro h0; exact tendsto_nhds_unique hT h0
  · intro h0; rwa [h0] at hT

end FarFieldFlux

/-! ## Section 2: The incident Herglotz wave function and its injectivity -/

section HerglotzIncident

theorem integrable_L2S2 (g : L2S2) : Integrable (g : S2 → ℂ) σS2 :=
  (Lp.memLp g).integrable (by norm_num)

/-- The incident Herglotz wave `v_g(x) = ∫_{S²} g(θ) e^{i k ⟨x, θ⟩} dσ(θ)` as a function on `ℝ³`. -/
def herglotzIncident3D (k : ℝ) (g : L2S2) (x : R3) : ℂ :=
  ∫ θ : S2, g θ * planeWaveFun k (θ : R3) x ∂σS2

theorem continuous_planeWaveFun_S2 (k : ℝ) :
    Continuous (fun p : S2 × R3 => planeWaveFun k (p.1 : R3) p.2) := by
  unfold planeWaveFun; fun_prop

theorem norm_herglotzIncident3D_le (k : ℝ) (g : L2S2) (x : R3) :
    ‖herglotzIncident3D k g x‖ ≤ ∫ θ : S2, ‖g θ‖ ∂σS2 := by
  unfold herglotzIncident3D
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [norm_mul, norm_planeWaveFun, mul_one]

theorem continuous_herglotzIncident3D (k : ℝ) (g : L2S2) :
    Continuous (herglotzIncident3D k g) := by
  unfold herglotzIncident3D
  refine continuous_of_dominated (bound := fun θ => ‖g θ‖) (fun x => ?_)
    (fun x => Eventually.of_forall fun θ => ?_) (integrable_L2S2 g).norm
    (Eventually.of_forall fun θ => ?_)
  · exact (Lp.aestronglyMeasurable g).mul
      ((continuous_planeWaveFun_S2 k).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · simp only [norm_mul, norm_planeWaveFun, mul_one, le_refl]
  · exact continuous_const.mul ((continuous_planeWaveFun_S2 k).comp
      (continuous_const.prodMk continuous_id))

/-- Complexified line restriction `z ↦ ∫ g(θ) exp(i k (⟨x₀,θ⟩ + z ⟨v,θ⟩)) dσ(θ)`. -/
def herglotzLine (k : ℝ) (g : L2S2) (x₀ v : R3) (z : ℂ) : ℂ :=
  ∫ θ : S2, g θ *
    Complex.exp (Complex.I * (k : ℂ) * ((⟪x₀, (θ : R3)⟫ : ℂ) + z * (⟪v, (θ : R3)⟫ : ℂ))) ∂σS2

theorem herglotzLine_ofReal (k : ℝ) (g : L2S2) (x₀ v : R3) (t : ℝ) :
    herglotzLine k g x₀ v (t : ℂ) = herglotzIncident3D k g (x₀ + t • v) := by
  unfold herglotzLine herglotzIncident3D planeWaveFun
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  push_cast; ring_nf

theorem abs_inner_S2_le (x : R3) (θ : S2) : |⟪x, (θ : R3)⟫| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm x (θ : R3)
  have hθ : ‖(θ : R3)‖ = 1 := by simp
  rwa [hθ, mul_one] at h

/-- `z ↦ herglotzLine k g x₀ v z` is entire. -/
theorem differentiable_herglotzLine (k : ℝ) (g : L2S2) (x₀ v : R3) :
    Differentiable ℂ (herglotzLine k g x₀ v) := by
  intro z₀
  set c : S2 → ℂ → ℂ := fun θ z =>
    Complex.I * (k : ℂ) * ((⟪x₀, (θ : R3)⟫ : ℂ) + z * (⟪v, (θ : R3)⟫ : ℂ))
  set B : ℝ := Real.exp (|k| * (‖x₀‖ + (‖z₀‖ + 1) * ‖v‖)) * (|k| * ‖v‖)
  have hc_cont : ∀ z, Continuous (fun θ : S2 => c θ z) := fun z => by
    simp only [c]; fun_prop
  have hc_norm : ∀ θ : S2, ∀ z ∈ Metric.ball z₀ 1, ‖c θ z‖ ≤ |k| * (‖x₀‖ + (‖z₀‖ + 1) * ‖v‖) := by
    intro θ z hz
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' z z₀
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    simp only [c, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
    all_goals exact abs_inner_S2_le _ θ
  have hderiv : ∀ θ : S2, ∀ z : ℂ, HasDerivAt (fun z => g θ * Complex.exp (c θ z))
      (g θ * (Complex.exp (c θ z) * (Complex.I * (k : ℂ) * (⟪v, (θ : R3)⟫ : ℂ)))) z := by
    intro θ z
    have h1 : HasDerivAt (fun z => c θ z) (Complex.I * (k : ℂ) * (⟪v, (θ : R3)⟫ : ℂ)) z := by
      simp only [c]
      have := ((hasDerivAt_id z).mul_const ((⟪v, (θ : R3)⟫ : ℂ))).const_add
        ((⟪x₀, (θ : R3)⟫ : ℂ))
      simpa using this.const_mul (Complex.I * (k : ℂ))
    exact (h1.cexp).const_mul (g θ)
  have hEm : ∀ z, AEStronglyMeasurable (fun θ : S2 => g θ * Complex.exp (c θ z)) σS2 :=
    fun z => (Lp.aestronglyMeasurable g).mul
      (Complex.continuous_exp.comp (hc_cont z)).aestronglyMeasurable
  have hexp_le : ∀ θ : S2, ∀ z ∈ Metric.ball z₀ 1,
      ‖Complex.exp (c θ z)‖ ≤ Real.exp (|k| * (‖x₀‖ + (‖z₀‖ + 1) * ‖v‖)) := fun θ z hz =>
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hc_norm θ z hz))
  have hint : Integrable (fun θ : S2 => g θ * Complex.exp (c θ z₀)) σS2 := by
    refine Integrable.mono' ((integrable_L2S2 g).norm.mul_const
      (Real.exp (|k| * (‖x₀‖ + (‖z₀‖ + 1) * ‖v‖)))) (hEm z₀)
      (Eventually.of_forall fun θ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hexp_le θ z₀ (Metric.mem_ball_self one_pos)) (norm_nonneg _)
  have hF'm : AEStronglyMeasurable (fun θ : S2 =>
      g θ * (Complex.exp (c θ z₀) * (Complex.I * (k : ℂ) * (⟪v, (θ : R3)⟫ : ℂ)))) σS2 :=
    (Lp.aestronglyMeasurable g).mul
      ((Complex.continuous_exp.comp (hc_cont z₀)).mul (by fun_prop)).aestronglyMeasurable
  have hbound : ∀ᵐ θ ∂σS2, ∀ z ∈ Metric.ball z₀ 1,
      ‖g θ * (Complex.exp (c θ z) * (Complex.I * (k : ℂ) * (⟪v, (θ : R3)⟫ : ℂ)))‖ ≤
        ‖g θ‖ * B := by
    refine Eventually.of_forall fun θ z hz => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_mul (hexp_le θ z hz)
      (mul_le_mul_of_nonneg_left (abs_inner_S2_le v θ) (abs_nonneg _)) (by positivity)
      (Real.exp_pos _).le
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := σS2)
    (F := fun z θ => g θ * Complex.exp (c θ z))
    (bound := fun θ => ‖g θ‖ * B) (x₀ := z₀) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall hEm) hint hF'm hbound ((integrable_L2S2 g).norm.mul_const B)
    (Eventually.of_forall fun θ z _ => hderiv θ z)
  exact key.2.differentiableAt

/-- **Unique continuation for Herglotz waves:** if `v_g` vanishes on a ball, it vanishes on all of
`ℝ³` (identity theorem along every complexified line through the centre). -/
theorem herglotzIncident3D_eq_zero_of_ball (k : ℝ) (g : L2S2) {x₀ : R3} {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : ∀ y ∈ Metric.ball x₀ ρ, herglotzIncident3D k g y = 0) (x : R3) :
    herglotzIncident3D k g x = 0 := by
  set v := x - x₀
  set f := herglotzLine k g x₀ v
  have hf : AnalyticOnNhd ℂ f Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_herglotzLine k g x₀ v)
  set δ : ℝ := ρ / (‖v‖ + 1)
  have hδ : 0 < δ := by positivity
  have hseq : Tendsto (fun n : ℕ => (((δ / (n + 2) : ℝ)) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp this
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
      positivity
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    refine hseq.frequently (Frequently.of_forall fun n => ?_)
    simp only [f]
    rw [herglotzLine_ofReal]
    apply h0
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have hn : δ / ((n : ℝ) + 2) ≤ δ / 2 := by
      gcongr; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc δ / ((n : ℝ) + 2) * ‖v‖ ≤ δ / 2 * (‖v‖ + 1) := by
          gcongr; linarith [norm_nonneg v]
      _ = ρ / 2 := by simp only [δ]; field_simp
      _ < ρ := by linarith
  have hall := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) hfreq (Set.mem_univ (1 : ℂ))
  have h1 : f ((1 : ℝ) : ℂ) = herglotzIncident3D k g x := by
    simp only [f]; rw [herglotzLine_ofReal, one_smul, add_sub_cancel]
  rw [← h1]; simpa using hall

/-- The plane-wave exponentials `θ ↦ e^{i k ⟨x, θ⟩}` on `S²`. -/
def planeWaveCM (k : ℝ) (x : R3) : C(S2, ℂ) :=
  ⟨fun θ => planeWaveFun k (θ : R3) x,
    (continuous_planeWaveFun_S2 k).comp (continuous_id.prodMk continuous_const)⟩

theorem planeWaveCM_add (k : ℝ) (x y : R3) :
    planeWaveCM k x * planeWaveCM k y = planeWaveCM k (x + y) := by
  ext θ
  simp only [planeWaveCM, ContinuousMap.mul_apply, ContinuousMap.coe_mk, planeWaveFun,
    inner_add_left]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem star_planeWaveCM (k : ℝ) (x : R3) : star (planeWaveCM k x) = planeWaveCM k (-x) := by
  ext θ
  simp only [planeWaveCM, ContinuousMap.star_apply, ContinuousMap.coe_mk, planeWaveFun,
    inner_neg_left]
  rw [RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

theorem one_eq_planeWaveCM_zero (k : ℝ) : (1 : C(S2, ℂ)) = planeWaveCM k 0 := by
  ext θ; simp [planeWaveCM, planeWaveFun]

/-- The span of the plane-wave exponentials is a star subalgebra of `C(S², ℂ)`. -/
def planeWaveStarSubalgebra (k : ℝ) : StarSubalgebra ℂ C(S2, ℂ) where
  carrier := Submodule.span ℂ (Set.range (planeWaveCM k))
  mul_mem' {a b} ha hb := by
    have hab := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at hab
    refine Submodule.span_mono ?_ hab
    rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨x + y, (planeWaveCM_add k x y).symm⟩
  add_mem' := Submodule.add_mem _
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one, one_eq_planeWaveCM_zero k]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
  star_mem' {a} ha := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      rw [star_planeWaveCM]; exact Submodule.subset_span ⟨-y, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

theorem planeWaveStarSubalgebra_separatesPoints {k : ℝ} (hk : k ≠ 0) :
    (planeWaveStarSubalgebra k).SeparatesPoints := by
  intro θ₁ θ₂ hne
  have hd : (θ₁ : R3) - θ₂ ≠ 0 := sub_ne_zero.mpr (Subtype.coe_injective.ne hne)
  have hd2 : 0 < ‖(θ₁ : R3) - θ₂‖ ^ 2 := by positivity
  set x : R3 := (Real.pi / (k * ‖(θ₁ : R3) - θ₂‖ ^ 2)) • ((θ₁ : R3) - θ₂)
  refine ⟨_, ⟨planeWaveCM k x, Submodule.subset_span ⟨x, rfl⟩, rfl⟩, ?_⟩
  simp only [planeWaveCM, ContinuousMap.coe_mk, planeWaveFun]
  intro heq
  have hq : k * ⟪x, (θ₁ : R3)⟫ - k * ⟪x, (θ₂ : R3)⟫ = Real.pi := by
    rw [← mul_sub, ← inner_sub_right]
    simp only [x, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    field_simp
  have h2 : Complex.exp (Complex.I * (k : ℂ) * (⟪x, (θ₁ : R3)⟫ : ℂ) -
      Complex.I * (k : ℂ) * (⟪x, (θ₂ : R3)⟫ : ℂ)) = 1 := by
    rw [Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  have h3 : Complex.I * (k : ℂ) * (⟪x, (θ₁ : R3)⟫ : ℂ) -
      Complex.I * (k : ℂ) * (⟪x, (θ₂ : R3)⟫ : ℂ) = (Real.pi : ℂ) * Complex.I := by
    rw [← hq]; push_cast; ring
  rw [h3, Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- Integration against `g ∈ L²(S²)` as a continuous linear functional on `C(S², ℂ)`. -/
def pairingCLM (g : L2S2) : C(S2, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ => ∫ θ : S2, g θ * φ θ ∂σS2
      map_add' := fun φ ψ => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add
          ((integrable_L2S2 g).mul_bdd φ.continuous.aestronglyMeasurable
            (Eventually.of_forall fun θ => φ.norm_coe_le_norm θ))
          ((integrable_L2S2 g).mul_bdd ψ.continuous.aestronglyMeasurable
            (Eventually.of_forall fun θ => ψ.norm_coe_le_norm θ))
      map_smul' := fun c φ => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← integral_const_mul]; congr 1; ext θ; ring }
    (∫ θ : S2, ‖g θ‖ ∂σS2)
    (fun φ => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∫ θ : S2, g θ * φ θ ∂σS2‖ ≤ ∫ θ : S2, ‖g θ‖ * ‖φ‖ ∂σS2 := by
            refine norm_integral_le_of_norm_le ((integrable_L2S2 g).norm.mul_const _)
              (Eventually.of_forall fun θ => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm θ) (norm_nonneg _)
        _ = (∫ θ : S2, ‖g θ‖ ∂σS2) * ‖φ‖ := integral_mul_const _ _)

theorem pairingCLM_apply (g : L2S2) (φ : C(S2, ℂ)) :
    pairingCLM g φ = ∫ θ : S2, g θ * φ θ ∂σS2 := rfl

/-- **Herglotz injectivity on `ℝ³` (Fourier side):** for `k ≠ 0`, `v_g ≡ 0` on `ℝ³` forces
`g = 0` in `L²(S²)` (Stone–Weierstrass density of plane waves in `C(S²)`). -/
theorem eq_zero_of_herglotzIncident3D_eq_zero {k : ℝ} (hk : k ≠ 0) {g : L2S2}
    (h0 : ∀ x, herglotzIncident3D k g x = 0) : g = 0 := by
  have hA := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (planeWaveStarSubalgebra_separatesPoints hk)
  have hvan : ∀ φ ∈ planeWaveStarSubalgebra k, pairingCLM g φ = 0 := by
    intro φ hφ
    change φ ∈ Submodule.span ℂ (Set.range (planeWaveCM k)) at hφ
    induction hφ using Submodule.span_induction with
    | mem x hx => obtain ⟨y, rfl⟩ := hx; exact h0 y
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  have hall : ∀ φ : C(S2, ℂ), pairingCLM g φ = 0 := by
    intro φ
    have hφ : φ ∈ (planeWaveStarSubalgebra k).topologicalClosure := by rw [hA]; trivial
    have hcl : IsClosed {ψ : C(S2, ℂ) | pairingCLM g ψ = 0} :=
      isClosed_eq (pairingCLM g).continuous continuous_const
    exact closure_minimal (fun ψ hψ => hvan ψ hψ) hcl hφ
  have hd := ContinuousMap.toLp_denseRange ℂ σS2 (p := 2) ℂ (by norm_num)
  have hinner : ∀ y : L2S2, inner ℂ y g = 0 := by
    intro y
    refine hd.induction_on y (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const) (fun φ => ?_)
    rw [MeasureTheory.L2.inner_def]
    have := hall (star φ)
    rw [pairingCLM_apply] at this
    rw [← this]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) σS2 φ] with θ hθ
    rw [hθ, ContinuousMap.star_apply, RCLike.inner_apply]
    rfl
  exact inner_self_eq_zero.mp (hinner g)

/-- **Herglotz injectivity from an open set:** `v_g = 0` on a ball and `k ≠ 0` force `g = 0`. -/
theorem eq_zero_of_herglotzIncident3D_eq_zero_on_ball {k : ℝ} (hk : k ≠ 0) {g : L2S2}
    {x₀ : R3} {ρ : ℝ} (hρ : 0 < ρ) (h0 : ∀ y ∈ Metric.ball x₀ ρ, herglotzIncident3D k g y = 0) :
    g = 0 :=
  eq_zero_of_herglotzIncident3D_eq_zero hk (herglotzIncident3D_eq_zero_of_ball k g hρ h0)

end HerglotzIncident

/-! ## Section 3: The nonlinear Herglotz wavefield — injectivity and passive kernel rigidity -/

section HerglotzNonlinear

theorem ae_norm_le_LInfR3 {X : Set R3} (v : LInfR3 X) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(v : R3 → ℂ) y‖ ≤ ‖v‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have h := ae_le_eLpNormEssSup (f := (v : R3 → ℂ)) (μ := μX)
  filter_upwards [h] with y hy
  have hfin : eLpNormEssSup (v : R3 → ℂ) μX ≠ ⊤ := by
    have hm := (Lp.memLp v).eLpNorm_ne_top
    rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable v)] at hm
  have heq : ‖v‖ = (eLpNormEssSup (v : R3 → ℂ) μX).toReal := by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable v)]
  rw [heq]
  have h2 := ENNReal.toReal_mono hfin hy
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2

/-- Pairing of `L^∞(X)` with a fixed integrable `φ` on `X`, as a continuous linear functional. -/
def linfPairing {X : Set R3} (φ : R3 → ℂ) (hφ : Integrable φ ((volume : Measure R3).restrict X)) :
    LInfR3 X →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun w => ∫ x in X, w x * φ x
      map_add' := fun w₁ w₂ => by
        rw [← integral_add (hφ.bdd_mul (Lp.aestronglyMeasurable w₁) (ae_norm_le_LInfR3 w₁))
          (hφ.bdd_mul (Lp.aestronglyMeasurable w₂) (ae_norm_le_LInfR3 w₂))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add w₁ w₂] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c w => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c w] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    (∫ x in X, ‖φ x‖)
    (fun w => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∫ x in X, w x * φ x‖ ≤ ∫ x in X, ‖w‖ * ‖φ x‖ := by
            refine norm_integral_le_of_norm_le (hφ.norm.const_mul _) ?_
            filter_upwards [ae_norm_le_LInfR3 w] with x hx
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        _ = (∫ x in X, ‖φ x‖) * ‖w‖ := by rw [integral_const_mul, mul_comm])

theorem linfPairing_apply {X : Set R3} (φ : R3 → ℂ)
    (hφ : Integrable φ ((volume : Measure R3).restrict X)) (w : LInfR3 X) :
    linfPairing φ hφ w = ∫ x in X, w x * φ x := rfl

/-- The `L^∞(X)`-valued Bochner integral `∫ g(θ) e^{ik⟨·,θ⟩} dσ(θ)` used by Step 50 is (a.e. on `X`)
the pointwise incident Herglotz wave `v_g`. -/
theorem herglotzIncidentLInf_coeFn (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (g : L2S2) :
    ((∫ θ : S2, g θ • incidentPlaneWave k (θ : R3) X ∂σS2 : LInfR3 X) : R3 → ℂ) =ᵐ[
      (volume : Measure R3).restrict X] herglotzIncident3D k g := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := isFiniteMeasure_restrict.mpr hXfin
  set W : LInfR3 X := ∫ θ : S2, g θ • incidentPlaneWave k (θ : R3) X ∂σS2
  set v := herglotzIncident3D k g
  set G : ℝ := ∫ θ : S2, ‖g θ‖ ∂σS2
  set D : R3 → ℂ := fun x => W x - v x
  set φ : R3 → ℂ := fun x => starRingEnd ℂ (D x)
  have hvc := continuous_herglotzIncident3D k g
  have hDm : AEStronglyMeasurable D ((volume : Measure R3).restrict X) :=
    (Lp.aestronglyMeasurable W).sub hvc.aestronglyMeasurable
  have hD_le : ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖D x‖ ≤ ‖W‖ + G := by
    filter_upwards [ae_norm_le_LInfR3 W] with x hx
    exact (norm_sub_le _ _).trans (add_le_add hx (norm_herglotzIncident3D_le k g x))
  have hφ : Integrable φ ((volume : Measure R3).restrict X) :=
    Integrable.of_bound (hDm.star) (‖W‖ + G) (by
      filter_upwards [hD_le] with x hx; simpa [φ] using hx)
  set T := linfPairing φ hφ
  have hinc_int : Integrable (fun θ : S2 => g θ • incidentPlaneWave k (θ : R3) X) σS2 := by
    refine Integrable.mono' (integrable_L2S2 g).norm
      ((Lp.aestronglyMeasurable g).smul
        ((continuous_incidentPlaneWave_dir k hX hR hXsub).comp
          continuous_subtype_val).aestronglyMeasurable)
      (Eventually.of_forall fun θ => ?_)
    rw [norm_smul]
    calc ‖g θ‖ * ‖incidentPlaneWave k (θ : R3) X‖ ≤ ‖g θ‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_incidentPlaneWave_le_one k _ X) (norm_nonneg _)
      _ = ‖g θ‖ := mul_one _
  have hTinc : ∀ θ : S2, T (incidentPlaneWave k (θ : R3) X) =
      ∫ x in X, planeWaveFun k (θ : R3) x * φ x := by
    intro θ
    rw [linfPairing_apply]
    refine integral_congr_ae ?_
    filter_upwards [incidentPlaneWave_coeFn k (θ : R3) X] with x hx
    rw [hx]
  have hprod : Integrable (Function.uncurry fun (θ : S2) (x : R3) =>
      g θ * planeWaveFun k (θ : R3) x * φ x)
      (σS2.prod ((volume : Measure R3).restrict X)) := by
    refine Integrable.mono' ((integrable_L2S2 g).norm.mul_prod hφ.norm) ?_
      (Eventually.of_forall fun p => ?_)
    · exact ((Lp.aestronglyMeasurable g).comp_fst.mul
        (continuous_planeWaveFun_S2 k).aestronglyMeasurable).mul hφ.1.comp_snd
    · simp only [Function.uncurry, norm_mul, norm_planeWaveFun, mul_one, le_refl]
  have hTW : T W = ∫ x in X, v x * φ x := by
    rw [← ContinuousLinearMap.integral_comp_comm T hinc_int]
    simp_rw [map_smul, smul_eq_mul, hTinc]
    calc ∫ θ : S2, g θ * (∫ x in X, planeWaveFun k (θ : R3) x * φ x) ∂σS2
        = ∫ θ : S2, (∫ x in X, g θ * planeWaveFun k (θ : R3) x * φ x) ∂σS2 := by
          refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
          dsimp only
          rw [← integral_const_mul]; simp only [mul_assoc]
      _ = ∫ x in X, ∫ θ : S2, g θ * planeWaveFun k (θ : R3) x * φ x ∂σS2 :=
          integral_integral_swap hprod
      _ = ∫ x in X, v x * φ x := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [v, herglotzIncident3D]
          rw [integral_mul_const]
  have hzero : ∫ x in X, D x * φ x = 0 := by
    have h1 : ∫ x in X, D x * φ x = T W - ∫ x in X, v x * φ x := by
      rw [linfPairing_apply, ← integral_sub (hφ.bdd_mul (Lp.aestronglyMeasurable W)
        (ae_norm_le_LInfR3 W)) (hφ.bdd_mul hvc.aestronglyMeasurable
          (Eventually.of_forall fun x => norm_herglotzIncident3D_le k g x))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [D]; ring
    rw [h1, hTW, sub_self]
  have hsq : ∫ x in X, ‖D x‖ ^ 2 = 0 := by
    have h2 : (fun x => D x * φ x) = fun x => ((‖D x‖ ^ 2 : ℝ) : ℂ) := by
      ext x; simp only [φ]; rw [Complex.mul_conj', Complex.ofReal_pow]
    rw [h2, integral_complex_ofReal] at hzero
    exact_mod_cast hzero
  have hD2int : Integrable (fun x => ‖D x‖ ^ 2) ((volume : Measure R3).restrict X) :=
    Integrable.of_bound (hDm.norm.pow 2) ((‖W‖ + G) ^ 2) (by
      filter_upwards [hD_le] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  rw [integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => by positivity) hD2int]
    at hsq
  filter_upwards [hsq] with x hx
  have : ‖D x‖ = 0 := by simpa using hx
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- **Injectivity of the nonlinear Herglotz wavefield `g ↦ H_g ∈ L^∞(X)`** for every non-resonant
contrast (`1 - G_{k,0} η` invertible, ZERO Born smallness) whenever `X` contains a ball. -/
theorem herglotzWavefield3D_injective {k : ℝ} (hk : k ≠ 0) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    {x₀ : R3} {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball x₀ ρ ⊆ X) :
    Function.Injective (herglotzWavefield3D k hX hR hXsub η) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  have hLS := herglotzWavefield3D_lippmannSchwinger k hX hR hXsub hunit g
  rw [hg, map_zero, sub_zero] at hLS
  have hW := herglotzIncidentLInf_coeFn k hX hR hXsub g
  rw [← hLS] at hW
  have hv : herglotzIncident3D k g =ᵐ[(volume : Measure R3).restrict X] 0 := by
    filter_upwards [hW, Lp.coeFn_zero ℂ ⊤ ((volume : Measure R3).restrict X)] with x h1 h2
    rw [← h1, h2]
  have hvB : herglotzIncident3D k g =ᵐ[(volume : Measure R3).restrict (Metric.ball x₀ ρ)] 0 :=
    ae_restrict_of_ae_restrict_of_subset hball hv
  have heq := Measure.eqOn_open_of_ae_eq hvB Metric.isOpen_ball
    (continuous_herglotzIncident3D k g).continuousOn continuousOn_const
  exact eq_zero_of_herglotzIncident3D_eq_zero_on_ball hk hρ fun y hy => heq hy

theorem integrable_im_eta_mul_sq {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (H : LInfR3 X) :
    Integrable (fun y => ((η : L2R 3) y).im * ‖H y‖ ^ 2) ((volume : Measure R3).restrict X) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := isFiniteMeasure_restrict.mpr hXfin
  have hη : Integrable (fun y => (η : L2R 3) y) ((volume : Measure R3).restrict X) :=
    ((Lp.memLp (η : L2R 3)).restrict X).integrable (by norm_num)
  refine hη.im.mul_bdd ((Lp.aestronglyMeasurable H).norm.pow 2) (c := ‖H‖ ^ 2) ?_
  filter_upwards [ae_norm_le_LInfR3 H] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hy 2

/-- **Passive kernel rigidity:** in a strictly absorbing medium (`Im η > 0` a.e. on `X`, no
smallness), the scattering matrix has no norm-preserving vector: `‖S g‖ = ‖g‖ ⇒ g = 0`. -/
theorem eq_zero_of_norm_scatteringMatrix3D_eq {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    {x₀ : R3} {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball x₀ ρ ⊆ X)
    (hpos : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 < ((η : L2R 3) y).im)
    {g : L2S2} (hg : ‖scatteringMatrix3D k hX hR hXsub η g‖ = ‖g‖) : g = 0 := by
  set H := herglotzWavefield3D k hX hR hXsub η g
  have hE := scatteringMatrix3D_norm_sq_eq hk hX hR hXsub hunit g
  dsimp only at hE
  rw [hg] at hE
  have hc : 0 < k ^ 3 / (4 * Real.pi ^ 2) := by positivity
  have hI : ∫ y in X, ((η : L2R 3) y).im * ‖H y‖ ^ 2 = 0 := by
    have : k ^ 3 / (4 * Real.pi ^ 2) * (∫ y in X, ((η : L2R 3) y).im * ‖H y‖ ^ 2) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hc.ne'
    · exact h
  rw [integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [hpos] with y hy; exact mul_nonneg hy.le (by positivity))
    (integrable_im_eta_mul_sq hXsub η H)] at hI
  have hH : H = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hI, hpos] with y h1 h2
    have h3 : ‖H y‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h h2.ne'
      · exact h
    simpa using h3
  exact herglotzWavefield3D_injective hk.ne' hX hR hXsub hunit hρ hball (by rw [map_zero]; exact hH)

/-- **Trivial kernel of the far-field operator** in a strictly absorbing medium:
`F g = 0 ⇒ g = 0`, i.e. `F` is injective (no smallness on `η`). -/
theorem farFieldOp3D_injective_of_absorbing {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    {x₀ : R3} {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball x₀ ρ ⊆ X)
    (hpos : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 < ((η : L2R 3) y).im) :
    Function.Injective (farFieldOp3D k hX hR hXsub η) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  refine eq_zero_of_norm_scatteringMatrix3D_eq hk hX hR hXsub hunit hρ hball hpos ?_
  have : scatteringMatrix3D k hX hR hXsub η g = g := by
    simp [scatteringMatrix3D, hg]
  rw [this]

end HerglotzNonlinear

/-! ## Section 4: Rellich's lemma for radiating exterior spherical-Hankel multipole expansions -/

section RellichMultipole

/-- Coefficient `(l+m)! / (m! (l-m)!)` of the spherical Hankel polynomial. -/
def hankelCoeff (l m : ℕ) : ℝ :=
  ((l + m).factorial : ℝ) / ((m.factorial : ℝ) * ((l - m).factorial : ℝ))

/-- The spherical Hankel polynomial `P_l(w) = Σ_{m=0}^{l} i^m (l+m)!/(m!(l-m)!) w^m`, so that
`h_l(z) = (-i)^{l+1} (e^{iz}/z) P_l(1/(2z))`. -/
def hankelPoly (l : ℕ) (w : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (l + 1), Complex.I ^ m * (hankelCoeff l m : ℂ) * w ^ m

/-- **Spherical Hankel function of the first kind** `h_l^{(1)}(z)` for real `z`, in Rayleigh's
explicit closed form `h_l(z) = (-i)^{l+1} (e^{iz}/z) Σ_{m=0}^{l} i^m (l+m)!/(m!(l-m)!) (2z)^{-m}`
(`h_0(z) = -i e^{iz}/z`, `h_1(z) = -(e^{iz}/z)(1 + i/z)`). -/
def sphHankel1 (l : ℕ) (z : ℝ) : ℂ :=
  (-Complex.I) ^ (l + 1) * Complex.exp (Complex.I * z) / z * hankelPoly l (1 / (2 * (z : ℂ)))

theorem sphHankel1_zero (z : ℝ) :
    sphHankel1 0 z = -Complex.I * Complex.exp (Complex.I * z) / z := by
  simp [sphHankel1, hankelPoly, hankelCoeff]

theorem hankelPoly_zero (l : ℕ) : hankelPoly l 0 = 1 := by
  unfold hankelPoly
  rw [Finset.sum_eq_single 0]
  · simp [hankelCoeff, Nat.factorial_ne_zero]
  · intro m _ hm; simp [zero_pow hm]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos l)) h

theorem continuous_hankelPoly (l : ℕ) : Continuous (hankelPoly l) := by
  unfold hankelPoly; fun_prop

theorem norm_mul_sphHankel1 (l : ℕ) {z : ℝ} (hz : z ≠ 0) :
    ‖(z : ℂ) * sphHankel1 l z‖ = ‖hankelPoly l (1 / (2 * (z : ℂ)))‖ := by
  have hz' : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have h1 : (z : ℂ) * sphHankel1 l z = (-Complex.I) ^ (l + 1) * Complex.exp (Complex.I * z) *
      hankelPoly l (1 / (2 * (z : ℂ))) := by
    unfold sphHankel1; field_simp
  rw [h1, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
    show Complex.I * (z : ℂ) = (z : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I,
    one_mul]

/-- **Outgoing `1/r` law:** `|r h_l(k r)| → 1/k` as `r → ∞` (`k > 0`). -/
theorem tendsto_norm_mul_sphHankel1 (l : ℕ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun r : ℝ => ‖(r : ℂ) * sphHankel1 l (k * r)‖) atTop (𝓝 (1 / k)) := by
  have hinv : Tendsto (fun r : ℝ => 1 / (2 * ((k * r : ℝ) : ℂ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ => 1 / (2 * (k * r))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop two_pos (Tendsto.const_mul_atTop hk tendsto_id))
    have := (Complex.continuous_ofReal.tendsto 0).comp h0
    simpa [Function.comp_def] using this
  have hP : Tendsto (fun r : ℝ => ‖hankelPoly l (1 / (2 * ((k * r : ℝ) : ℂ)))‖) atTop (𝓝 1) := by
    have := ((continuous_hankelPoly l).tendsto 0).comp hinv
    rw [hankelPoly_zero] at this
    simpa using this.norm
  have hEq : ∀ᶠ r : ℝ in atTop, ‖(r : ℂ) * sphHankel1 l (k * r)‖ =
      1 / k * ‖hankelPoly l (1 / (2 * ((k * r : ℝ) : ℂ)))‖ := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hkr : k * r ≠ 0 := (mul_pos hk hr).ne'
    rw [← norm_mul_sphHankel1 l hkr]
    have : (r : ℂ) * sphHankel1 l (k * r) =
        ((1 / k : ℝ) : ℂ) * (((k * r : ℝ) : ℂ) * sphHankel1 l (k * r)) := by
      rw [← mul_assoc]; congr 1; push_cast
      rw [one_div, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_mul]
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [tendsto_congr' hEq]
  simpa using hP.const_mul (1 / k)

/-- A finite **radiating exterior multipole expansion** on the spheres `‖x‖ = r`:
`u(r ·) = Σ_{i ∈ s} a_i h_{l_i}(k r) Y_i ∈ L²(S²)`, for an orthonormal family `Y` in `L²(S²)`
(e.g. spherical harmonics). -/
def multipoleField (k : ℝ) {ι : Type*} (s : Finset ι) (l : ι → ℕ) (a : ι → ℂ) (Y : ι → L2S2)
    (r : ℝ) : L2S2 :=
  ∑ i ∈ s, (a i * sphHankel1 (l i) (k * r)) • Y i

theorem norm_sq_L2S2_eq_integral (f : L2S2) : ‖f‖ ^ 2 = ∫ θ : S2, ‖f θ‖ ^ 2 ∂σS2 := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = inner ℂ f f := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [MeasureTheory.L2.inner_def] at h1
  have h2 : (fun θ : S2 => inner ℂ (f θ) (f θ)) = fun θ => ((‖f θ‖ ^ 2 : ℝ) : ℂ) := by
    ext θ; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h2, integral_complex_ofReal] at h1
  exact_mod_cast h1

theorem norm_sq_multipoleField (k : ℝ) {ι : Type*} (s : Finset ι) (l : ι → ℕ) (a : ι → ℂ)
    {Y : ι → L2S2} (hY : Orthonormal ℂ Y) (r : ℝ) :
    ‖(r : ℂ) • multipoleField k s l a Y r‖ ^ 2 =
      ∑ i ∈ s, ‖a i‖ ^ 2 * ‖(r : ℂ) * sphHankel1 (l i) (k * r)‖ ^ 2 := by
  have hsm : (r : ℂ) • multipoleField k s l a Y r =
      ∑ i ∈ s, ((r : ℂ) * (a i * sphHankel1 (l i) (k * r))) • Y i := by
    rw [multipoleField, Finset.smul_sum]; simp only [smul_smul]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), hsm, hY.inner_sum, RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, norm_mul, norm_mul, norm_mul]
  ring

/-- **Exact flux at infinity of a multipole expansion:**
`lim_{r→∞} ∫_{S²} |r u(r ω)|² dσ(ω) = k⁻² Σ_{i∈s} |a_i|²`. -/
theorem tendsto_flux_multipoleField {k : ℝ} (hk : 0 < k) {ι : Type*} (s : Finset ι)
    (l : ι → ℕ) (a : ι → ℂ) {Y : ι → L2S2} (hY : Orthonormal ℂ Y) :
    Tendsto (fun r : ℝ => ∫ θ : S2, ‖((r : ℂ) • multipoleField k s l a Y r) θ‖ ^ 2 ∂σS2)
      atTop (𝓝 ((1 / k) ^ 2 * ∑ i ∈ s, ‖a i‖ ^ 2)) := by
  simp_rw [← norm_sq_L2S2_eq_integral, norm_sq_multipoleField k s l a hY]
  rw [Finset.mul_sum]
  refine tendsto_finsetSum s fun i _ => ?_
  have := ((tendsto_norm_mul_sphHankel1 (l i) hk).pow 2).const_mul (‖a i‖ ^ 2)
  simpa [mul_comm] using this

/-- **Rellich's lemma (finite radiating multipole expansions):** if the flux at infinity
`∫_{S²} |r u(r ω)|²` tends to `0`, then every coefficient vanishes and `u ≡ 0` on every exterior
sphere. -/
theorem rellich_multipoleField {k : ℝ} (hk : 0 < k) {ι : Type*} (s : Finset ι)
    (l : ι → ℕ) (a : ι → ℂ) {Y : ι → L2S2} (hY : Orthonormal ℂ Y)
    (h0 : Tendsto (fun r : ℝ => ∫ θ : S2, ‖((r : ℂ) • multipoleField k s l a Y r) θ‖ ^ 2 ∂σS2)
      atTop (𝓝 0)) :
    (∀ i ∈ s, a i = 0) ∧ ∀ r : ℝ, multipoleField k s l a Y r = 0 := by
  have hlim := tendsto_nhds_unique (tendsto_flux_multipoleField hk s l a hY) h0
  have hsum : ∑ i ∈ s, ‖a i‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp hlim with h | h
    · exact absurd h (by positivity)
    · exact h
  have ha : ∀ i ∈ s, a i = 0 := by
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).mp hsum i hi
    simpa using this
  refine ⟨ha, fun r => ?_⟩
  unfold multipoleField
  exact Finset.sum_eq_zero fun i hi => by rw [ha i hi, zero_mul, zero_smul]

end RellichMultipole

/-! ## Section 5: Nonlinear instances and capstone -/

section Capstone

/-- **Nonlinear plane-wave far field (Step 50 kernel):** for the exact total field
`u_θ = (1 - G_{k,0} η)⁻¹ e^{ik⟨·,θ⟩}`, `r e^{-ikr} uˢ_θ(rω) → A_∞(ω; θ)` uniformly on `S²`. -/
theorem tendstoUniformly_planeWave_farFieldKernel3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (θ : R3) :
    TendstoUniformly (fun (r : ℝ) (ω : S2) =>
        normalizedScattered k η (planeWaveTotalField3D k hX hR hXsub η θ) r (ω : R3))
      (fun ω : S2 => farFieldKernel3D k hX hR hXsub η (ω : R3) θ) atTop :=
  tendstoUniformly_normalizedScattered k hR hXsub η _

/-- **Nonlinear flux limit:** `∫_{S²} |r uˢ_θ(rω)|² dσ(ω) → ∫_{S²} |A_∞(ω; θ)|² dσ(ω)`. -/
theorem tendsto_flux_planeWave_S2 (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (θ : R3) :
    Tendsto (fun r : ℝ => ∫ ω : S2, ‖(r : ℂ) *
        helmholtzVolumeRaw k η (planeWaveTotalField3D k hX hR hXsub η θ) (r • (ω : R3))‖ ^ 2 ∂σS2)
      atTop (𝓝 (∫ ω : S2, ‖farFieldKernel3D k hX hR hXsub η (ω : R3) θ‖ ^ 2 ∂σS2)) :=
  tendsto_flux_S2 k hR hXsub η _

/-- **Z3 capstone.** For every `k > 0`, every bounded `X ⊇ ball x₀ ρ` and every non-resonant
contrast `η` (no Born smallness):
1. uniform `O(1/r)` far-field limit of every nonlinear plane-wave scattered field on `S²`;
2. the flux limit `∫_{S²} |r uˢ_θ|² → ∫_{S²} |A_∞(·; θ)|²`;
3. injectivity of the nonlinear Herglotz wavefield `g ↦ H_g`;
4. for strictly absorbing media (`Im η > 0` a.e. on `X`), `ker F = 0`;
5. Rellich's lemma for every finite radiating spherical-Hankel multipole expansion. -/
theorem rellich_exterior_uniqueness_and_herglotz_3D {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    {x₀ : R3} {ρ : ℝ} (hρ : 0 < ρ) (hball : Metric.ball x₀ ρ ⊆ X) :
    (∀ θ : R3, TendstoUniformly (fun (r : ℝ) (ω : S2) =>
        normalizedScattered k η (planeWaveTotalField3D k hX hR hXsub η θ) r (ω : R3))
      (fun ω : S2 => farFieldKernel3D k hX hR hXsub η (ω : R3) θ) atTop) ∧
    (∀ θ : R3, Tendsto (fun r : ℝ => ∫ ω : S2, ‖(r : ℂ) *
        helmholtzVolumeRaw k η (planeWaveTotalField3D k hX hR hXsub η θ) (r • (ω : R3))‖ ^ 2 ∂σS2)
      atTop (𝓝 (∫ ω : S2, ‖farFieldKernel3D k hX hR hXsub η (ω : R3) θ‖ ^ 2 ∂σS2))) ∧
    Function.Injective (herglotzWavefield3D k hX hR hXsub η) ∧
    ((∀ᵐ y ∂((volume : Measure R3).restrict X), 0 < ((η : L2R 3) y).im) →
      Function.Injective (farFieldOp3D k hX hR hXsub η)) ∧
    (∀ {ι : Type} (s : Finset ι) (l : ι → ℕ) (a : ι → ℂ) (Y : ι → L2S2), Orthonormal ℂ Y →
      Tendsto (fun r : ℝ => ∫ θ : S2, ‖((r : ℂ) • multipoleField k s l a Y r) θ‖ ^ 2 ∂σS2)
        atTop (𝓝 0) → ∀ r : ℝ, multipoleField k s l a Y r = 0) :=
  ⟨fun θ => tendstoUniformly_planeWave_farFieldKernel3D k hX hR hXsub η θ,
    fun θ => tendsto_flux_planeWave_S2 k hX hR hXsub η θ,
    herglotzWavefield3D_injective hk.ne' hX hR hXsub hunit hρ hball,
    fun hpos => farFieldOp3D_injective_of_absorbing hk hX hR hXsub hunit hρ hball hpos,
    fun s l a _ hY h0 => (rellich_multipoleField hk s l a hY h0).2⟩

end Capstone

end

end MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND
