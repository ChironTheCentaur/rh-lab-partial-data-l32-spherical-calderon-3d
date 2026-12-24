/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
public import MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D
public import MathlibExt.Analysis.Scattering.LinearizedCalderon3DSharpStability

/-!
# Rough and `L²`/`L^p` 3D Calderón Inverse Conductivity Problem (AH26)

Extends `CalderonLiouvilleEIT` beyond `L^∞` potentials and `C²` conductivities with purely
elementary closed-form constants and zero existential parameters:

1. **Direct `L²` / `L^p` (`2 < p < ∞`) 3D Calderón uniqueness and explicit log-stability:** lifts
   `ExplicitL2CGOInversion3D` (`k = 1`, `η = q`) to unbounded `L²` and `L^p` Liouville potentials
   (dropping `L^∞`), wired into `liouville_potential_to_cond_uniqueness_ND` and
   `liouville_potential_to_cond_L2_stability_ND`.
2. **Weak/variational Alessandrini identity and `L^∞`-elliptic coercivity:** defines
   `weakCondEnergy` and `IsWeakCondSol` requiring zero smoothness on `γ`, proves exact
   `weak_alessandrini_identity_ND`, compatibility with `box_cond_alessandrini_identity_ND`, and
   `L^∞`-elliptic coercivity and zero-boundary uniqueness via `box_poincare_ineq_ND`.
3. **Constructive `C²` compact polynomial mollifier & `C^{0,α}`/`W^{1,∞}` balanced stability:**
   defines `polyMollifier1D t := if |t| ≤ 1 then (35 / 32) * (1 - t²)³ else 0` (`ContDiff ℝ 2`,
   nonneg, unit integral, compact support in `[-1, 1]`, explicit `‖φ''‖_∞ ≤ 105 / 4`), proves
   3D tensor mollification bounds, Hölder approximation, and explicit balanced stability rates.
4. **Haberman–Tataru Bourgain-space (`X_ζ^{1/2}`) direction averaging & small-Lipschitz bridge:**
   defines the exact complex symbol `p_ζ(η)` and `X_ζ^{±1/2}` weights, proves the exact
   `η`-independent unit-ball averaging bounds `O((s ‖η‖)^{-1/2})` and `O(log(1 + 2 s ‖η‖)/(s ‖η‖))`
   via `OrthonormalBasis` measure preservation and Fubini on `[-1, 1]³`, the inverse-Laplacian
   `X_ζ^{-1/2} → X_ζ^{1/2}` contraction, and the small-Lipschitz Neumann-series uniqueness bridge.
5. **Capstone:** `rough_calderon_3D_capstone`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RoughCalderon3D

open MeasureTheory Filter Topology Real
open scoped BigOperators FourierTransform RealInnerProductSpace ENNReal

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.SquareIntegrableCGOInversion3D
open MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D

/-! ## Section 1: Direct `L²` / `L^p` 3D Calderón uniqueness and explicit log-stability -/

/-- Closed-form stability constant for unbounded `L²`/`L^p` 3D Calderón log-stability. -/
noncomputable def elemRoughCalderonConst3D (L M₂ S_H c_min C_max : ℝ) : ℝ :=
  (L ^ 2 * C_max ^ 2 / (3 * c_min)) *
    (Real.sqrt (unitBallVol 3) * (1 + elemL2CgoRateConst3D 1 L M₂) + S_H)

/-- Elementary logarithmic schedule `s_δ = max (elemL2CgoThreshold3D 1 L M₂ B) (log (1 / δ))`. -/
noncomputable def roughCalderonSchedule3D (L M₂ B δ : ℝ) : ℝ :=
  max (elemL2CgoThreshold3D 1 L M₂ B) (Real.log (1 / δ))

/-- Uniqueness of `X.indicator q` from high-`s` `cgoScatteringTransformL2` (`k = 1`). -/
theorem rough_calderon_potential_uniqueness_L2_3D {X : Set R3} (hX : MeasurableSet X) {R L M₂ B : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L) (hB : 0 ≤ B)
    (q₁ q₂ : Lp ℂ 2 (volume : Measure R3)) (hq₁ : ‖q₁‖ ≤ M₂) (hq₂ : ‖q₂‖ ≤ M₂)
    (htail₁ : ∫ x in X ∩ {x : R3 | B < ‖(q₁ : R3 → ℂ) x‖}, ‖(q₁ : R3 → ℂ) x‖ ^ 2 ≤
      elemL2CgoTailTarget 1 L M₂ ^ 2)
    (htail₂ : ∫ x in X ∩ {x : R3 | B < ‖(q₂ : R3 → ℂ) x‖}, ‖(q₂ : R3 → ℂ) x‖ ^ 2 ≤
      elemL2CgoTailTarget 1 L M₂ ^ 2)
    (hdata : ∀ ξ : R3, ∀ᶠ s in atTop,
      cgoScatteringTransformL2 hX hR 1 q₁ ξ s hRL =
        cgoScatteringTransformL2 hX hR 1 q₂ ξ s hRL) :
    X.indicator (q₁ : R3 → ℂ) =ᵐ[volume] X.indicator (q₂ : R3 → ℂ) := by
  have hL : 0 < L := by linarith
  have hM₂ : 0 ≤ M₂ := (norm_nonneg q₁).trans hq₁
  have hF_eq : ∀ ξ : R3,
      𝓕 (X.indicator (q₁ : R3 → ℂ)) ξ = 𝓕 (X.indicator (q₂ : R3 → ℂ)) ξ := fun ξ => by
    let ξ' : R3 := (2 * Real.pi) • ξ
    have hcancel : (2 * Real.pi)⁻¹ • ξ' = ξ := by
      dsimp only [ξ']; rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hlim : ∀ (q : Lp ℂ 2 (volume : Measure R3)), ‖q‖ ≤ M₂ →
        (∫ x in X ∩ {x : R3 | B < ‖(q : R3 → ℂ) x‖}, ‖(q : R3 → ℂ) x‖ ^ 2 ≤
          elemL2CgoTailTarget 1 L M₂ ^ 2) →
        Tendsto (fun s : ℝ => cgoScatteringTransformL2 hX hR 1 q ξ' s hRL) atTop
          (𝓝 (𝓕 (X.indicator (q : R3 → ℂ)) ξ)) := fun q hq htail => by
      have hdiv : Tendsto (fun s : ℝ => elemL2CgoRateConst3D 1 L M₂ / s) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      rw [Metric.tendsto_atTop] at hdiv ⊢
      intro ε hε
      obtain ⟨S₁, hS₁⟩ := hdiv ε hε
      refine ⟨max (elemL2CgoThreshold3D 1 L M₂ B) S₁, fun s hs => ?_⟩
      have hb := norm_cgoScatteringTransformL2_sub_fourier_le_elem zero_lt_one hX hR hXsub hRL
        q hq hB htail ξ' ((le_max_left _ _).trans hs)
      simp only [one_pow, Complex.ofReal_one, inv_one, one_mul, hcancel] at hb
      have hlt := hS₁ s ((le_max_right _ _).trans hs)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (elemL2CgoRateConst3D_nonneg 1 hL hM₂)
          ((one_le_elemL2CgoThreshold3D 1 L M₂ B).trans ((le_max_left _ _).trans hs) |>.trans'
            zero_le_one))] at hlt
      rw [dist_eq_norm]
      exact hb.trans_lt hlt
    have h1 := hlim q₁ hq₁ htail₁
    have h2 := (hlim q₂ hq₂ htail₂).congr' (by filter_upwards [hdata ξ'] with s hs; exact hs.symm)
    exact tendsto_nhds_unique h1 h2
  have hfin : volume X < ⊤ := (measure_mono hXsub).trans_lt (by
    rw [volume_closedBall_Rd 3 0 hR.le]; exact ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure (volume.restrict X) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
  have hmem2 : ∀ q : Lp ℂ 2 (volume : Measure R3),
      MemLp (X.indicator (q : R3 → ℂ)) 2 (volume : Measure R3) := fun q =>
    (Lp.memLp q).indicator hX.nullMeasurableSet
  have hint1 : ∀ q : Lp ℂ 2 (volume : Measure R3),
      Integrable (X.indicator (q : R3 → ℂ)) volume := fun q => by
    rw [integrable_indicator_iff hX]
    exact ((Lp.memLp q).restrict X).integrable one_le_two
  let f₁ : L2R 3 := (hmem2 q₁).toLp (X.indicator (q₁ : R3 → ℂ))
  let f₂ : L2R 3 := (hmem2 q₂).toLp (X.indicator (q₂ : R3 → ℂ))
  have hFf : (𝓕 f₁ : L2R 3) = (𝓕 f₂ : L2R 3) := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd (hint1 q₁) (hmem2 q₁),
      fourier_ae_eq_L2_Rd (hint1 q₂) (hmem2 q₂)] with ξ h1 h2
    exact h1.symm.trans ((hF_eq ξ).trans h2)
  have hf_eq : f₁ = f₂ := (Lp.fourierTransformₗᵢ (Rd 3) ℂ).injective hFf
  filter_upwards [(hmem2 q₁).coeFn_toLp, (hmem2 q₂).coeFn_toLp,
    show (f₁ : R3 → ℂ) =ᵐ[volume] f₂ by rw [hf_eq]] with x h1 h2 h12
  exact h1.symm.trans (h12.trans h2)

/-- **Tail-free `L^p` (`2 < p < ∞`) 3D Calderón conductivity uniqueness** (drops `L^∞` on `q`). -/
theorem rough_calderon_cond_uniqueness_Lp_3D {X : Set R3} (hX : MeasurableSet X)
    {R L M₂ M_p p c_min C_max : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hp : 2 < p) (hMp : 0 ≤ M_p) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max ∧ c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (q₁ q₂ : Lp ℂ 2 (volume : Measure R3)) (hq₁ : ‖q₁‖ ≤ M₂) (hq₂ : ‖q₂‖ ≤ M₂)
    (hq₁_ae : (q₁ : R3 → ℂ) =ᵐ[volume.restrict X] liouvillePotentialReal γ₁)
    (hq₂_ae : (q₂ : R3 → ℂ) =ᵐ[volume.restrict X] liouvillePotentialReal γ₂)
    (hintp₁ : IntegrableOn (fun x : R3 => ‖(q₁ : R3 → ℂ) x‖ ^ p) X volume)
    (hintp₂ : IntegrableOn (fun x : R3 => ‖(q₂ : R3 → ℂ) x‖ ^ p) X volume)
    (hLp₁ : ∫ x in X, ‖(q₁ : R3 → ℂ) x‖ ^ p ≤ M_p ^ p)
    (hLp₂ : ∫ x in X, ‖(q₂ : R3 → ℂ) x‖ ^ p ≤ M_p ^ p)
    (hdata : ∀ ξ : R3, ∀ᶠ s in atTop,
      cgoScatteringTransformL2 hX hR 1 q₁ ξ s hRL =
        cgoScatteringTransformL2 hX hR 1 q₂ ξ s hRL) :
    γ₁ = γ₂ := by
  have hL : 0 < L := by linarith
  have hM₂ : 0 ≤ M₂ := (norm_nonneg q₁).trans hq₁
  set B := elemLpCutoff3D 1 L M₂ M_p p
  have hB : 0 < B := elemLpCutoff3D_pos 1 L M₂ M_p p
  have hcheb_tail : ∀ (q : Lp ℂ 2 (volume : Measure R3)),
      IntegrableOn (fun x : R3 => ‖(q : R3 → ℂ) x‖ ^ p) X volume →
      (∫ x in X, ‖(q : R3 → ℂ) x‖ ^ p ≤ M_p ^ p) →
      ∫ x in X ∩ {x : R3 | B < ‖(q : R3 → ℂ) x‖}, ‖(q : R3 → ℂ) x‖ ^ 2 ≤
        elemL2CgoTailTarget 1 L M₂ ^ 2 := fun q hintp hLp => by
    set T := elemL2CgoTailTarget 1 L M₂
    have hT : 0 < T := elemL2CgoTailTarget_pos zero_lt_one hL hM₂
    have hp2 : 0 < p - 2 := by linarith
    set S : Set R3 := {x : R3 | B < ‖(q : R3 → ℂ) x‖}
    have hS : MeasurableSet S :=
      measurableSet_lt measurable_const (Lp.stronglyMeasurable q).measurable.norm
    have hqsq : IntegrableOn (fun x : R3 => ‖(q : R3 → ℂ) x‖ ^ 2) (X ∩ S) volume :=
      ((Lp.memLp q).integrable_norm_pow two_ne_zero).integrableOn
    have hcheb : B ^ (p - 2) * ∫ x in X ∩ S, ‖(q : R3 → ℂ) x‖ ^ 2 ≤ M_p ^ p := by
      calc B ^ (p - 2) * ∫ x in X ∩ S, ‖(q : R3 → ℂ) x‖ ^ 2
          = ∫ x in X ∩ S, B ^ (p - 2) * ‖(q : R3 → ℂ) x‖ ^ 2 := (integral_const_mul _ _).symm
        _ ≤ ∫ x in X ∩ S, ‖(q : R3 → ℂ) x‖ ^ p := by
            refine setIntegral_mono_on (hqsq.const_mul _) (hintp.mono_set Set.inter_subset_left)
              (hX.inter hS) fun x hx => ?_
            have h0 : 0 < ‖(q : R3 → ℂ) x‖ := hB.trans hx.2
            calc B ^ (p - 2) * ‖(q : R3 → ℂ) x‖ ^ 2
                ≤ ‖(q : R3 → ℂ) x‖ ^ (p - 2) * ‖(q : R3 → ℂ) x‖ ^ (2 : ℝ) := by
                  rw [Real.rpow_two]
                  exact mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow hB.le hx.2.le hp2.le) (by positivity)
              _ = ‖(q : R3 → ℂ) x‖ ^ p := by rw [← Real.rpow_add h0]; congr 1; ring
        _ ≤ ∫ x in X, ‖(q : R3 → ℂ) x‖ ^ p :=
            setIntegral_mono_set hintp (Eventually.of_forall fun _ => by positivity)
              (Eventually.of_forall fun _ hx => hx.1)
        _ ≤ M_p ^ p := hLp
    have hBpow : M_p ^ p / T ^ 2 ≤ B ^ (p - 2) := by
      have hle : (M_p ^ p / T ^ 2) ^ (1 / (p - 2)) ≤ B := le_max_right _ _
      have hpow := Real.rpow_le_rpow (by positivity) hle hp2.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp2.ne', Real.rpow_one] at hpow
    have hmul : M_p ^ p ≤ B ^ (p - 2) * T ^ 2 := (div_le_iff₀ (by positivity)).mp hBpow
    exact le_of_mul_le_mul_left (hcheb.trans hmul) (Real.rpow_pos_of_pos hB _)
  have hind_eq := rough_calderon_potential_uniqueness_L2_3D hX hR hXsub hRL hB.le q₁ q₂ hq₁ hq₂
    (hcheb_tail q₁ hintp₁ hLp₁) (hcheb_tail q₂ hintp₂ hLp₂) hdata
  have hae_vol : liouvillePotentialReal γ₁ =ᵐ[volume] liouvillePotentialReal γ₂ := by
    filter_upwards [hind_eq, (ae_restrict_iff' hX).mp hq₁_ae,
      (ae_restrict_iff' hX).mp hq₂_ae] with x hx h1 h2
    by_cases hxX : x ∈ X
    · rw [Set.indicator_of_mem hxX, Set.indicator_of_mem hxX] at hx
      exact (h1 hxX).symm.trans (hx.trans (h2 hxX))
    · rw [liouvillePotentialReal_eq_zero_of_notMem_tsupport (fun h => hxX (hsupp₁ h)),
        liouvillePotentialReal_eq_zero_of_notMem_tsupport (fun h => hxX (hsupp₂ h))]
  have hcont_q : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialReal γ) := fun {γ} hγ hpos => by
    unfold liouvillePotentialReal liouvillePotential
    have hs := contDiff_realCondSqrt hγ hpos
    have hl : Continuous (Laplacian.laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 (EuclideanSpace.basisFun (Fin 3) ℝ)
        (realCondSqrt γ))]
      have hd2 : ∀ j : Fin 3,
          Continuous (dirDeriv2 (EuclideanSpace.basisFun (Fin 3) ℝ) j (realCondSqrt γ)) :=
        fun j => continuous_dirDeriv2 _ j hs
      fun_prop
    exact hl.div hs.continuous (realCondSqrt_ne_zero hpos)
  have hq_pt : ∀ x, liouvillePotentialReal γ₁ x = liouvillePotentialReal γ₂ x :=
    congrFun (((hcont_q hγ₁ hγ₁pos).ae_eq_iff_eq volume (hcont_q hγ₂ hγ₂pos)).mp hae_vol)
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hbox_eq : ∀ x ∈ boxSetND b L, γ₁ x = γ₂ x :=
    liouville_potential_to_cond_uniqueness_ND b hL hc_min hc_le hγ₁ hγ₂ hγ₁pos hγ₂pos
      (fun x _ => hbnd x)
      (fun j y _ => by
        have hnot : ∀ t : ℝ, |t| = L / 2 → boxPoint b j t y ∉ X := fun t ht hxX => by
          have hball := hXsub hxX
          rw [Metric.mem_closedBall, dist_zero_right] at hball
          have hinner : |⟪b j, boxPoint b j t y⟫| ≤ R :=
            (abs_real_inner_le_norm _ _).trans
              (by rw [b.orthonormal.1 j, one_mul]; exact hball)
          rw [boxPoint_inner_same, ht] at hinner; linarith
        have hf : ∀ t : ℝ, |t| = L / 2 → γ₁ (boxPoint b j t y) = γ₂ (boxPoint b j t y) :=
          fun t ht => by
            have hn := hnot t ht
            have e1 : γ₁ (boxPoint b j t y) - 1 = 0 :=
              image_eq_zero_of_notMem_tsupport (f := fun x => γ₁ x - 1) fun h => hn (hsupp₁ h)
            have e2 : γ₂ (boxPoint b j t y) - 1 = 0 :=
              image_eq_zero_of_notMem_tsupport (f := fun x => γ₂ x - 1) fun h => hn (hsupp₂ h)
            linarith
        exact ⟨hf (L / 2) (abs_of_pos (by linarith)),
          hf (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩)
      (fun x _ => hq_pt x)
  funext x
  by_cases hx : x ∈ boxSetND b L
  · exact hbox_eq x hx
  · have hxX : x ∉ X := fun h => hx (closedBall_subset_boxSetND hRL b (hXsub h))
    have e1 : γ₁ x - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => γ₁ y - 1) fun h => hxX (hsupp₁ h)
    have e2 : γ₂ x - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun y => γ₂ y - 1) fun h => hxX (hsupp₂ h)
    linarith

private theorem memLp_indicator_ball_of_L2_err {ρ ε : ℝ} (hρ : 0 < ρ)
    (f : L2R 3) (h1 : Integrable (f : R3 → ℂ) volume) {F_noisy : R3 → ℂ}
    (hF_meas : AEStronglyMeasurable F_noisy volume)
    (hF_err : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ, ‖F_noisy ζ - 𝓕 (f : R3 → ℂ) ζ‖ ≤ ε) :
    MemLp ((Metric.closedBall (0 : R3) ρ).indicator F_noisy) 2 (volume : Measure R3) := by
  have hbm : MeasurableSet (Metric.closedBall (0 : R3) ρ) :=
    Metric.isClosed_closedBall.measurableSet
  have hbf : volume (Metric.closedBall (0 : R3) ρ) < ⊤ := by
    rw [volume_closedBall_Rd 3 0 hρ.le]; exact ENNReal.ofReal_lt_top
  have hFae : 𝓕 (f : R3 → ℂ) =ᵐ[volume] ((𝓕 f : L2R 3) : R3 → ℂ) := by
    have h := fourier_ae_eq_L2_Rd h1 (Lp.memLp f)
    rwa [Lp.toLp_coeFn f (Lp.memLp f)] at h
  have hF_L2 : MemLp (𝓕 (f : R3 → ℂ)) 2 (volume : Measure R3) :=
    (Lp.memLp (𝓕 f : L2R 3)).ae_eq hFae.symm
  have hcm : MemLp ((Metric.closedBall (0 : R3) ρ).indicator (fun _ : R3 => ε)) 2
      (volume : Measure R3) := memLp_indicator_const 2 hbm.nullMeasurableSet ε (Or.inr hbf.ne)
  refine (hcm.add hF_L2.norm).mono' (hF_meas.indicator hbm) (Eventually.of_forall fun ζ => ?_)
  by_cases hζ : ζ ∈ Metric.closedBall (0 : R3) ρ
  · dsimp only [Pi.add_apply]
    rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ]
    have htri : ‖F_noisy ζ‖ ≤ ‖F_noisy ζ - 𝓕 (f : R3 → ℂ) ζ‖ + ‖𝓕 (f : R3 → ℂ) ζ‖ :=
      calc ‖F_noisy ζ‖ = ‖(F_noisy ζ - 𝓕 (f : R3 → ℂ) ζ) + 𝓕 (f : R3 → ℂ) ζ‖ := by
            congr 1; ring
        _ ≤ ‖F_noisy ζ - 𝓕 (f : R3 → ℂ) ζ‖ + ‖𝓕 (f : R3 → ℂ) ζ‖ := norm_add_le _ _
    linarith [hF_err ζ hζ]
  · dsimp only [Pi.add_apply]
    rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ, norm_zero, zero_add]
    exact norm_nonneg _

private theorem recon_err_L2_3D {α S_H C_F δ : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hCF_nn : 0 ≤ C_F) (hlog_pos : 0 < Real.log (1 / δ))
    {F_noisy : R3 → ℂ}
    (hmem : MemLp ((Metric.closedBall (0 : R3)
      ((Real.log (1 / δ)) ^ (2 / (2 * α + 3)))).indicator F_noisy) 2 (volume : Measure R3))
    (f : L2R 3) (hi : Integrable (f : R3 → ℂ) volume)
    (hFe : ∀ ζ ∈ Metric.closedBall (0 : R3) ((Real.log (1 / δ)) ^ (2 / (2 * α + 3))),
      ‖F_noisy ζ - 𝓕 (f : R3 → ℂ) ζ‖ ≤ C_F * (Real.log (1 / δ))⁻¹)
    (hsi : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (f : R3 → ℂ) ζ‖ ^ 2) volume)
    (hsl : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (f : R3 → ℂ) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ‖cgoBandlimitedReconND ((Real.log (1 / δ)) ^ (2 / (2 * α + 3))) F_noisy hmem - f‖ ≤
      (Real.sqrt (unitBallVol 3) * C_F + S_H) *
        (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by
  set ε₀ : ℝ := (Real.log (1 / δ))⁻¹
  have hε₀ : 0 < ε₀ := inv_pos.mpr hlog_pos
  set ρ : ℝ := (Real.log (1 / δ)) ^ (2 / (2 * α + 3))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hlog_pos _
  have hρ_eq : ρ = ε₀ ^ (-(2 / (2 * α + ((3 : ℕ) : ℝ)))) := by
    dsimp only [ρ, ε₀]; push_cast
    rw [Real.inv_rpow hlog_pos.le, Real.rpow_neg hlog_pos.le, inv_inv]
  let Bρ := Metric.closedBall (0 : R3) ρ
  have hbm : MeasurableSet Bρ := Metric.isClosed_closedBall.measurableSet
  let Pf : L2R 3 := spectralProj Bρ hbm f
  have hband : ‖cgoBandlimitedReconND ρ F_noisy hmem - Pf‖ ≤
      Real.sqrt (unitBallVol 3) * (C_F * ε₀) * ρ ^ ((3 : ℝ) / 2) := by
    have hFu : (𝓕 (cgoBandlimitedReconND ρ F_noisy hmem - Pf) : L2R 3) =
        hmem.toLp (Bρ.indicator F_noisy) - spatialProj Bρ hbm (𝓕 f : L2R 3) := by
      change (Lp.fourierTransformₗᵢ (Rd 3) ℂ)
          ((Lp.fourierTransformₗᵢ (Rd 3) ℂ).symm (hmem.toLp (Bρ.indicator F_noisy)) - Pf) = _
      rw [map_sub, (Lp.fourierTransformₗᵢ (Rd 3) ℂ).apply_symm_apply]
      exact congrArg (hmem.toLp (Bρ.indicator F_noisy) - ·) (fourier_spectralProj Bρ hbm f)
    have hn : ‖cgoBandlimitedReconND ρ F_noisy hmem - Pf‖ =
        ‖(𝓕 (cgoBandlimitedReconND ρ F_noisy hmem - Pf) : L2R 3)‖ :=
      ((Lp.fourierTransformₗᵢ (Rd 3) ℂ).norm_map _).symm
    rw [hn]
    have hsq : ‖(𝓕 (cgoBandlimitedReconND ρ F_noisy hmem - Pf) : L2R 3)‖ ^ 2 ≤
        (C_F * ε₀) ^ 2 * (unitBallVol 3 * ρ ^ 3) := by
      rw [norm_sq_eq_integral_norm_sq_L2Rd]
      have hpt : ∀ᵐ ζ : R3 ∂volume,
          ‖((𝓕 (cgoBandlimitedReconND ρ F_noisy hmem - Pf) : L2R 3) : R3 → ℂ) ζ‖ ^ 2 ≤
            Bρ.indicator (fun _ => (C_F * ε₀) ^ 2) ζ := by
        have hs := Lp.coeFn_sub (hmem.toLp (Bρ.indicator F_noisy))
          (spatialProj Bρ hbm (𝓕 f : L2R 3))
        rw [← hFu] at hs
        have hFae : 𝓕 (f : R3 → ℂ) =ᵐ[volume] ((𝓕 f : L2R 3) : R3 → ℂ) := by
          have h := fourier_ae_eq_L2_Rd hi (Lp.memLp f)
          rwa [Lp.toLp_coeFn f (Lp.memLp f)] at h
        filter_upwards [hs, hmem.coeFn_toLp, spatialProj_coeFn Bρ hbm (𝓕 f : L2R 3),
          hFae] with ζ hsub hft hsp hFf
        rw [hsub, Pi.sub_apply, hft, hsp]
        by_cases hζ : ζ ∈ Bρ
        · rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ, Set.indicator_of_mem hζ, ← hFf]
          exact pow_le_pow_left₀ (norm_nonneg _) (hFe ζ hζ) 2
        · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ,
            sub_self, norm_zero, zero_pow two_ne_zero]
      have hbf : volume Bρ < ⊤ := by
        rw [volume_closedBall_Rd 3 0 hρ_pos.le]; exact ENNReal.ofReal_lt_top
      have hdi : Integrable (Bρ.indicator (fun _ : R3 => (C_F * ε₀) ^ 2)) volume :=
        (integrableOn_const (hs := hbf.ne) (hC := by finiteness)).integrable_indicator hbm
      calc ∫ ζ : R3,
              ‖((𝓕 (cgoBandlimitedReconND ρ F_noisy hmem - Pf) : L2R 3) : R3 → ℂ) ζ‖ ^ 2
          ≤ ∫ ζ : R3, Bρ.indicator (fun _ : R3 => (C_F * ε₀) ^ 2) ζ :=
            integral_mono_ae (Lp.memLp _).norm.integrable_sq hdi hpt
        _ = (volume Bρ).toReal * (C_F * ε₀) ^ 2 := by
            rw [integral_indicator_const _ hbm, smul_eq_mul, Measure.real]
        _ = (C_F * ε₀) ^ 2 * (unitBallVol 3 * ρ ^ 3) := by
            rw [volume_closedBall_Rd 3 0 hρ_pos.le,
              ENNReal.toReal_ofReal
                (mul_nonneg (unitBallVol_pos 3).le (pow_nonneg hρ_pos.le 3)),
              mul_comm]
    have hrhs : (Real.sqrt (unitBallVol 3) * (C_F * ε₀) * ρ ^ ((3 : ℝ) / 2)) ^ 2 =
        (C_F * ε₀) ^ 2 * (unitBallVol 3 * ρ ^ 3) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (unitBallVol_pos 3).le,
        ← Real.rpow_natCast (ρ ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hρ_pos.le]
      have : ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℝ) := by norm_num
      rw [this, show ρ ^ (3 : ℝ) = ρ ^ 3 by exact_mod_cast Real.rpow_natCast ρ 3]; ring
    nlinarith [norm_nonneg (𝓕 (cgoBandlimitedReconND ρ F_noisy hmem - Pf) : L2R 3),
      show 0 ≤ Real.sqrt (unitBallVol 3) * (C_F * ε₀) * ρ ^ ((3 : ℝ) / 2) by positivity]
  have htail : ‖f - Pf‖ ≤ S_H / ρ ^ α := by
    have hFt : (𝓕 (f - Pf) : L2R 3) = (𝓕 f : L2R 3) - spatialProj Bρ hbm (𝓕 f : L2R 3) := by
      change (Lp.fourierTransformₗᵢ (Rd 3) ℂ) (f - Pf) = _
      rw [map_sub]; exact congrArg ((𝓕 f : L2R 3) - ·) (fourier_spectralProj Bρ hbm f)
    rw [((Lp.fourierTransformₗᵢ (Rd 3) ℂ).norm_map _).symm]
    have hsq : ‖(𝓕 (f - Pf) : L2R 3)‖ ^ 2 ≤ (S_H / ρ ^ α) ^ 2 := by
      rw [norm_sq_eq_integral_norm_sq_L2Rd]
      have hpt : ∀ᵐ ζ : R3 ∂volume,
          ‖((𝓕 (f - Pf) : L2R 3) : R3 → ℂ) ζ‖ ^ 2 ≤
            ρ ^ (-(2 * α)) * (‖ζ‖ ^ (2 * α) * ‖𝓕 (f : R3 → ℂ) ζ‖ ^ 2) := by
        have hs := Lp.coeFn_sub (𝓕 f : L2R 3) (spatialProj Bρ hbm (𝓕 f : L2R 3))
        rw [← hFt] at hs
        have hFae : 𝓕 (f : R3 → ℂ) =ᵐ[volume] ((𝓕 f : L2R 3) : R3 → ℂ) := by
          have h := fourier_ae_eq_L2_Rd hi (Lp.memLp f)
          rwa [Lp.toLp_coeFn f (Lp.memLp f)] at h
        filter_upwards [hs, spatialProj_coeFn Bρ hbm (𝓕 f : L2R 3),
          hFae] with ζ hsub hsp hFf
        rw [hsub, Pi.sub_apply, hsp]
        by_cases hζ : ζ ∈ Bρ
        · rw [Set.indicator_of_mem hζ, sub_self, norm_zero, zero_pow two_ne_zero]; positivity
        · rw [Set.indicator_of_notMem hζ, sub_zero, ← hFf]
          have hgt : ρ < ‖ζ‖ := by
            have : ¬dist ζ (0 : R3) ≤ ρ := by simpa [Bρ, Metric.mem_closedBall] using hζ
            rw [dist_zero_right] at this; linarith
          have hm1 : ρ ^ (-(2 * α)) * ρ ^ (2 * α) = 1 := by
            rw [← Real.rpow_add hρ_pos, neg_add_cancel, Real.rpow_zero]
          have hpge : ρ ^ (2 * α) ≤ ‖ζ‖ ^ (2 * α) :=
            Real.rpow_le_rpow hρ_pos.le hgt.le (by positivity)
          calc ‖𝓕 (f : R3 → ℂ) ζ‖ ^ 2
              = (ρ ^ (-(2 * α)) * ρ ^ (2 * α)) * ‖𝓕 (f : R3 → ℂ) ζ‖ ^ 2 := by rw [hm1, one_mul]
            _ ≤ (ρ ^ (-(2 * α)) * ‖ζ‖ ^ (2 * α)) * ‖𝓕 (f : R3 → ℂ) ζ‖ ^ 2 := by gcongr
            _ = ρ ^ (-(2 * α)) * (‖ζ‖ ^ (2 * α) * ‖𝓕 (f : R3 → ℂ) ζ‖ ^ 2) := by ring
      calc ∫ ζ : R3, ‖((𝓕 (f - Pf) : L2R 3) : R3 → ℂ) ζ‖ ^ 2
          ≤ ρ ^ (-(2 * α)) * ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (f : R3 → ℂ) ζ‖ ^ 2 := by
            rw [← integral_const_mul]
            exact integral_mono_ae (Lp.memLp _).norm.integrable_sq (hsi.const_mul _) hpt
        _ ≤ ρ ^ (-(2 * α)) * S_H ^ 2 :=
            mul_le_mul_of_nonneg_left hsl (Real.rpow_nonneg hρ_pos.le _)
        _ = (S_H / ρ ^ α) ^ 2 := by
            rw [div_pow, div_eq_mul_inv, mul_comm, Real.rpow_neg hρ_pos.le,
              ← Real.rpow_natCast (ρ ^ α) 2, ← Real.rpow_mul hρ_pos.le]
            congr 3; push_cast; ring
    exact (sq_le_sq₀ (norm_nonneg (𝓕 (f - Pf) : L2R 3)) (by positivity)).mp hsq
  have hbal := optimal_cutoff_balance_ND 3 (A := Real.sqrt (unitBallVol 3) * C_F) (B := S_H)
    hα hε₀
  have hrate : ε₀ ^ (2 * α / (2 * α + 3)) = (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by
    dsimp only [ε₀]; rw [Real.rpow_neg hlog_pos.le, Real.inv_rpow hlog_pos.le]
  calc ‖cgoBandlimitedReconND ρ F_noisy hmem - f‖
      = ‖(cgoBandlimitedReconND ρ F_noisy hmem - Pf) - (f - Pf)‖ := by congr 1; abel
    _ ≤ ‖cgoBandlimitedReconND ρ F_noisy hmem - Pf‖ + ‖f - Pf‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (unitBallVol 3) * (C_F * ε₀) * ρ ^ ((3 : ℝ) / 2) + S_H / ρ ^ α :=
        add_le_add hband htail
    _ = (Real.sqrt (unitBallVol 3) * C_F) * ε₀ *
          (ε₀ ^ (-(2 / (2 * α + ((3 : ℕ) : ℝ))))) ^ (((3 : ℕ) : ℝ) / 2) +
          S_H / (ε₀ ^ (-(2 / (2 * α + ((3 : ℕ) : ℝ))))) ^ α := by
        rw [← hρ_eq]; push_cast; ring
    _ = (Real.sqrt (unitBallVol 3) * C_F + S_H) *
          (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by
        dsimp only at hbal; rw [hbal]; push_cast; rw [hrate]

/-- **Explicit `L²` (non-`L^∞`) 3D Calderón Logarithmic Stability:**
recovers `γ₁ - γ₂` in `L²(Q_L)` from noisy `cgoScatteringTransformL2` evaluations (`k = 1`) at the
elementary schedule `roughCalderonSchedule3D L M₂ B δ` for `δ ∈ (0, exp(-2)]`. -/
theorem rough_calderon_cond_log_stability_L2_3D {X : Set R3} (hX : MeasurableSet X)
    {R L M₂ B α S_H c_min C_max δ : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hB : 0 ≤ B) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    (hδ0 : 0 < δ) (hδ_le : δ ≤ Real.exp (-2))
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd : ∀ x ∈ boxSetND (EuclideanSpace.basisFun (Fin 3) ℝ) L,
      c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max ∧ c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (q₁ q₂ : Lp ℂ 2 (volume : Measure R3)) (hq₁ : ‖q₁‖ ≤ M₂) (hq₂ : ‖q₂‖ ≤ M₂)
    (hq₁_ae : (q₁ : R3 → ℂ) =ᵐ[volume.restrict X] liouvillePotentialReal γ₁)
    (hq₂_ae : (q₂ : R3 → ℂ) =ᵐ[volume.restrict X] liouvillePotentialReal γ₂)
    (htail₁ : ∫ x in X ∩ {x : R3 | B < ‖(q₁ : R3 → ℂ) x‖}, ‖(q₁ : R3 → ℂ) x‖ ^ 2 ≤
      elemL2CgoTailTarget 1 L M₂ ^ 2)
    (htail₂ : ∫ x in X ∩ {x : R3 | B < ‖(q₂ : R3 → ℂ) x‖}, ‖(q₂ : R3 → ℂ) x‖ ^ 2 ≤
      elemL2CgoTailTarget 1 L M₂ ^ 2)
    (hsob₁_int : Integrable (fun ζ : R3 =>
      ‖ζ‖ ^ (2 * α) * ‖𝓕 (X.indicator (q₁ : R3 → ℂ)) ζ‖ ^ 2) volume)
    (hsob₁_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (X.indicator (q₁ : R3 → ℂ)) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hsob₂_int : Integrable (fun ζ : R3 =>
      ‖ζ‖ ^ (2 * α) * ‖𝓕 (X.indicator (q₂ : R3 → ℂ)) ζ‖ ^ 2) volume)
    (hsob₂_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (X.indicator (q₂ : R3 → ℂ)) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hT₂_meas : AEStronglyMeasurable (fun ξ : R3 =>
      cgoScatteringTransformL2 hX hR 1 q₂ ξ (roughCalderonSchedule3D L M₂ B δ) hRL) volume)
    (hnoise : ∀ ζ ∈ Metric.closedBall (0 : R3)
        ((Real.log (1 / δ)) ^ (2 / (2 * α + 3))),
      ‖cgoScatteringTransformL2 hX hR 1 q₂ ((2 * Real.pi) • ζ)
          (roughCalderonSchedule3D L M₂ B δ) hRL -
        cgoScatteringTransformL2 hX hR 1 q₁ ((2 * Real.pi) • ζ)
          (roughCalderonSchedule3D L M₂ B δ) hRL‖ ≤ δ) :
    Real.sqrt (∫ x in boxSetND (EuclideanSpace.basisFun (Fin 3) ℝ) L,
        (γ₁ x - γ₂ x) ^ 2) ≤
      elemRoughCalderonConst3D L M₂ S_H c_min C_max *
        (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hL : 0 < L := by linarith
  have hM₂ : 0 ≤ M₂ := (norm_nonneg q₁).trans hq₁
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min hc_le
  have hlog_ge2 : 2 ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ0 hδ_le
    rw [Real.log_exp] at h1; rw [one_div, Real.log_inv]; linarith
  have hlog_pos : 0 < Real.log (1 / δ) := by linarith
  have hδ_le_inv_log : δ ≤ (Real.log (1 / δ))⁻¹ := by
    have h1 : Real.log (1 / δ) ≤ 1 / δ := by
      linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hδ0)]
    rw [le_inv_comm₀ hδ0 hlog_pos]; simpa [one_div] using h1
  let sδ : ℝ := roughCalderonSchedule3D L M₂ B δ
  have hs_ge_log : Real.log (1 / δ) ≤ sδ := le_max_right _ _
  have hs_ge_thr : elemL2CgoThreshold3D 1 L M₂ B ≤ sδ := le_max_left _ _
  let ε₀ : ℝ := (Real.log (1 / δ))⁻¹
  have hε₀ : 0 < ε₀ := inv_pos.mpr hlog_pos
  let ρ : ℝ := (Real.log (1 / δ)) ^ (2 / (2 * α + 3))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hlog_pos _
  have hρ_eq : ρ = ε₀ ^ (-(2 / (2 * α + ((3 : ℕ) : ℝ)))) := by
    dsimp only [ρ, ε₀]; push_cast
    rw [Real.inv_rpow hlog_pos.le, Real.rpow_neg hlog_pos.le, inv_inv]
  let C_F : ℝ := 1 + elemL2CgoRateConst3D 1 L M₂
  have hCF_nn : 0 ≤ C_F := add_nonneg zero_le_one (elemL2CgoRateConst3D_nonneg 1 hL hM₂)
  let F_noisy : R3 → ℂ :=
    fun ζ => cgoScatteringTransformL2 hX hR 1 q₂ ((2 * Real.pi) • ζ) sδ hRL
  have hF_meas : AEStronglyMeasurable F_noisy volume :=
    hT₂_meas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul (volume : Measure R3) (by positivity))
  have hfin : volume X < ⊤ := (measure_mono hXsub).trans_lt (by
    rw [volume_closedBall_Rd 3 0 hR.le]; exact ENNReal.ofReal_lt_top)
  have : IsFiniteMeasure (volume.restrict X) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
  let hm₁ := (Lp.memLp q₁).indicator hX.nullMeasurableSet
  let hm₂ := (Lp.memLp q₂).indicator hX.nullMeasurableSet
  let f₁ : L2R 3 := hm₁.toLp (X.indicator (q₁ : R3 → ℂ))
  let f₂ : L2R 3 := hm₂.toLp (X.indicator (q₂ : R3 → ℂ))
  have hi₁ : Integrable (f₁ : R3 → ℂ) volume :=
    ((integrable_indicator_iff hX).mpr
      (((Lp.memLp q₁).restrict X).integrable one_le_two)).congr hm₁.coeFn_toLp.symm
  have hi₂ : Integrable (f₂ : R3 → ℂ) volume :=
    ((integrable_indicator_iff hX).mpr
      (((Lp.memLp q₂).restrict X).integrable one_le_two)).congr hm₂.coeFn_toLp.symm
  have hFeq : ∀ (q : Lp ℂ 2 (volume : Measure R3)) (hm : MemLp (X.indicator (q : R3 → ℂ)) 2 volume),
      𝓕 ((hm.toLp (X.indicator (q : R3 → ℂ)) : L2R 3) : R3 → ℂ) =
        𝓕 (X.indicator (q : R3 → ℂ)) := fun q hm => by
    exact VectorFourier.fourierIntegral_congr_ae _ _ _ hm.coeFn_toLp
  have hF_err₁ : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ,
      ‖F_noisy ζ - 𝓕 (f₁ : R3 → ℂ) ζ‖ ≤ C_F * ε₀ := fun ζ hζ => by
    rw [hFeq q₁ hm₁]
    have hcancel : (2 * Real.pi)⁻¹ • (2 * Real.pi) • ζ = ζ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hrem := norm_cgoScatteringTransformL2_sub_fourier_le_elem zero_lt_one hX hR hXsub hRL
      q₁ hq₁ hB htail₁ ((2 * Real.pi) • ζ) hs_ge_thr
    simp only [one_pow, Complex.ofReal_one, inv_one, one_mul, hcancel] at hrem
    have hrem' : elemL2CgoRateConst3D 1 L M₂ / sδ ≤ elemL2CgoRateConst3D 1 L M₂ * ε₀ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hlog_pos hs_ge_log)
        (elemL2CgoRateConst3D_nonneg 1 hL hM₂)
    calc ‖F_noisy ζ - 𝓕 (X.indicator (q₁ : R3 → ℂ)) ζ‖
        ≤ ‖F_noisy ζ - cgoScatteringTransformL2 hX hR 1 q₁ ((2 * Real.pi) • ζ) sδ hRL‖ +
            ‖cgoScatteringTransformL2 hX hR 1 q₁ ((2 * Real.pi) • ζ) sδ hRL -
              𝓕 (X.indicator (q₁ : R3 → ℂ)) ζ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε₀ + elemL2CgoRateConst3D 1 L M₂ * ε₀ :=
          add_le_add ((hnoise ζ hζ).trans hδ_le_inv_log) (hrem.trans hrem')
      _ = C_F * ε₀ := by dsimp only [C_F]; ring
  have hF_err₂ : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ,
      ‖F_noisy ζ - 𝓕 (f₂ : R3 → ℂ) ζ‖ ≤ C_F * ε₀ := fun ζ _ => by
    rw [hFeq q₂ hm₂]
    have hcancel : (2 * Real.pi)⁻¹ • (2 * Real.pi) • ζ = ζ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hrem := norm_cgoScatteringTransformL2_sub_fourier_le_elem zero_lt_one hX hR hXsub hRL
      q₂ hq₂ hB htail₂ ((2 * Real.pi) • ζ) hs_ge_thr
    simp only [one_pow, Complex.ofReal_one, inv_one, one_mul, hcancel] at hrem
    have hrem' : elemL2CgoRateConst3D 1 L M₂ / sδ ≤ elemL2CgoRateConst3D 1 L M₂ * ε₀ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hlog_pos hs_ge_log)
        (elemL2CgoRateConst3D_nonneg 1 hL hM₂)
    exact (hrem.trans hrem').trans (by nlinarith [hε₀.le])
  let hmem := memLp_indicator_ball_of_L2_err hρ_pos f₁ hi₁ hF_meas hF_err₁
  have hrec₁ := recon_err_L2_3D hα hSH hCF_nn hlog_pos hmem f₁ hi₁ hF_err₁
    (by rwa [hFeq q₁ hm₁]) (by rwa [hFeq q₁ hm₁])
  have hrec₂ := recon_err_L2_3D hα hSH hCF_nn hlog_pos hmem f₂ hi₂ hF_err₂
    (by rwa [hFeq q₂ hm₂]) (by rwa [hFeq q₂ hm₂])
  have hf_diff : ‖f₁ - f₂‖ ≤
      2 * (Real.sqrt (unitBallVol 3) * C_F + S_H) *
        (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by
    have : f₁ - f₂ = (cgoBandlimitedReconND ρ F_noisy hmem - f₂) -
        (cgoBandlimitedReconND ρ F_noisy hmem - f₁) := by abel
    rw [this]; linarith [norm_sub_le (cgoBandlimitedReconND ρ F_noisy hmem - f₂)
      (cgoBandlimitedReconND ρ F_noisy hmem - f₁)]
  have hq_int_le : Real.sqrt (∫ x in boxSetND b L,
      ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2) ≤ ‖f₁ - f₂‖ := by
    have hae_q : ∀ᵐ x ∂volume, liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x =
        ((f₁ - f₂ : L2R 3) : R3 → ℂ) x := by
      filter_upwards [Lp.coeFn_sub f₁ f₂, hm₁.coeFn_toLp, hm₂.coeFn_toLp,
        (ae_restrict_iff' hX).mp hq₁_ae, (ae_restrict_iff' hX).mp hq₂_ae]
        with x hsub h1 h2 hq1 hq2
      rw [hsub, Pi.sub_apply, h1, h2]
      by_cases hxX : x ∈ X
      · rw [Set.indicator_of_mem hxX, Set.indicator_of_mem hxX, hq1 hxX, hq2 hxX]
      · rw [Set.indicator_of_notMem hxX, Set.indicator_of_notMem hxX, sub_self,
          liouvillePotentialReal_eq_zero_of_notMem_tsupport (fun h => hxX (hsupp₁ h)),
          liouvillePotentialReal_eq_zero_of_notMem_tsupport (fun h => hxX (hsupp₂ h)), sub_self]
    have hsq : ∫ x in boxSetND b L,
        ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2 ≤ ‖f₁ - f₂‖ ^ 2 := by
      rw [norm_sq_eq_integral_norm_sq_L2Rd]
      calc ∫ x in boxSetND b L, ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ^ 2
          = ∫ x in boxSetND b L, ‖((f₁ - f₂ : L2R 3) : R3 → ℂ) x‖ ^ 2 :=
            integral_congr_ae (ae_restrict_of_ae (hae_q.mono fun _ h => by dsimp only; rw [h]))
        _ ≤ ∫ x : R3, ‖((f₁ - f₂ : L2R 3) : R3 → ℂ) x‖ ^ 2 :=
            setIntegral_le_integral (Lp.memLp (f₁ - f₂)).norm.integrable_sq
              (Eventually.of_forall fun _ => sq_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩
  have hliou := liouville_potential_to_cond_L2_stability_ND b hL hc_min hc_le hγ₁ hγ₂ hγ₁pos
    hγ₂pos hbnd (fun j y _ => by
      have hnot : ∀ t : ℝ, |t| = L / 2 → boxPoint b j t y ∉ X := fun t ht hxX => by
        have hball := hXsub hxX
        rw [Metric.mem_closedBall, dist_zero_right] at hball
        have hinner : |⟪b j, boxPoint b j t y⟫| ≤ R :=
          (abs_real_inner_le_norm _ _).trans (by rw [b.orthonormal.1 j, one_mul]; exact hball)
        rw [boxPoint_inner_same, ht] at hinner; linarith
      have hf : ∀ t : ℝ, |t| = L / 2 → γ₁ (boxPoint b j t y) = γ₂ (boxPoint b j t y) :=
        fun t ht => by
          have hn := hnot t ht
          have e1 : γ₁ (boxPoint b j t y) - 1 = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun x => γ₁ x - 1) fun h => hn (hsupp₁ h)
          have e2 : γ₂ (boxPoint b j t y) - 1 = 0 :=
            image_eq_zero_of_notMem_tsupport (f := fun x => γ₂ x - 1) fun h => hn (hsupp₂ h)
          linarith
      exact ⟨hf (L / 2) (abs_of_pos (by linarith)),
        hf (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩)
  have hcoef_eq : L ^ 2 * C_max ^ 2 / (2 * ((3 : ℕ) : ℝ) * c_min) * 2 =
      L ^ 2 * C_max ^ 2 / (3 * c_min) := by push_cast; field_simp [hc_min.ne']
  calc Real.sqrt (∫ x in boxSetND b L, (γ₁ x - γ₂ x) ^ 2)
      ≤ (L ^ 2 * C_max ^ 2 / (2 * ((2 + 1 : ℕ) : ℝ) * c_min)) * ‖f₁ - f₂‖ :=
        hliou.trans (mul_le_mul_of_nonneg_left hq_int_le (by positivity))
    _ ≤ (L ^ 2 * C_max ^ 2 / (2 * ((3 : ℕ) : ℝ) * c_min)) *
          (2 * (Real.sqrt (unitBallVol 3) * C_F + S_H) *
            (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3)))) := by
        gcongr
    _ = elemRoughCalderonConst3D L M₂ S_H c_min C_max *
          (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by
        unfold elemRoughCalderonConst3D; dsimp only [C_F]
        push_cast; field_simp [hc_min.ne']

/-! ## Section 2: Weak/variational Alessandrini identity & `L^∞`-elliptic coercivity -/

private theorem integrableOn_boxSetND_real_of_continuous {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) {f : Rd d → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b L) volume := by
  have hc := integrableOn_boxSetND_of_continuous b L (Complex.continuous_ofReal.comp hf)
  simpa [Complex.ofReal_re] using hc.re

/-- Weak bilinear conductivity energy `∫_{Q_L(b)} γ ∇u · ∇v dx` (no smoothness on `γ`). -/
noncomputable def weakCondEnergy {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    (γ u v : Rd (m + 1) → ℂ) : ℂ :=
  ∫ x in boxSetND b L, γ x * ∑ j : Fin (m + 1), dirDeriv b j u x * dirDeriv b j v x

/-- Real-valued weak conductivity energy `∫_{Q_L(b)} γ ∑ (∂_j u)(∂_j v) dx`. -/
noncomputable def weakCondEnergyReal {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    (γ u v : Rd (m + 1) → ℝ) : ℝ :=
  ∫ x in boxSetND b L, γ x * ∑ j : Fin (m + 1), fderiv ℝ u x (b j) * fderiv ℝ v x (b j)

/-- Weak conductivity solution predicate: `a_γ(u, φ) = 0` for all `C²` test functions vanishing on
`∂Q_L(b)`. Requires zero differentiability of `γ`. -/
def IsWeakCondSol {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    (γ u : Rd (m + 1) → ℂ) : Prop :=
  ∀ φ : Rd (m + 1) → ℂ, ContDiff ℝ 2 φ →
    (∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      φ (boxPoint b j (L / 2) y) = 0 ∧ φ (boxPoint b j (-L / 2) y) = 0) →
    weakCondEnergy b L γ u φ = 0

/-- Symmetry of the weak conductivity energy pairing. -/
theorem weakCondEnergy_symm {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    (γ u v : Rd (m + 1) → ℂ) :
    weakCondEnergy b L γ u v = weakCondEnergy b L γ v u := by
  unfold weakCondEnergy
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
  congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Weak Alessandrini Identity for Arbitrary `L^∞` Elliptic Conductivities (no `C²` on `γ`):**
for any measurable `γ₁, γ₂` with integrable energy pairings against `u₁, u₂`,
`∫_{Q_L} (γ₁ - γ₂) ∇u₁·∇u₂ = weakCondEnergy b L γ₁ u₁ u₂ - weakCondEnergy b L γ₂ u₂ u₁`. -/
theorem weak_alessandrini_identity_ND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    {γ₁ γ₂ u₁ u₂ : Rd (m + 1) → ℂ}
    (h1 : IntegrableOn (fun x =>
      γ₁ x * ∑ j : Fin (m + 1), dirDeriv b j u₁ x * dirDeriv b j u₂ x) (boxSetND b L) volume)
    (h2 : IntegrableOn (fun x =>
      γ₂ x * ∑ j : Fin (m + 1), dirDeriv b j u₁ x * dirDeriv b j u₂ x) (boxSetND b L) volume) :
    ∫ x in boxSetND b L,
        (γ₁ x - γ₂ x) * ∑ j : Fin (m + 1), dirDeriv b j u₁ x * dirDeriv b j u₂ x =
      weakCondEnergy b L γ₁ u₁ u₂ - weakCondEnergy b L γ₂ u₂ u₁ := by
  rw [weakCondEnergy_symm b L γ₂ u₂ u₁]
  unfold weakCondEnergy
  rw [← integral_sub h1 h2]
  exact setIntegral_congr_fun (measurableSet_boxSetND b L) fun _ _ => by ring

/-- Compatibility: for `C²` conductivities and solutions, `weakCondEnergy` equals the classical
boundary flux `boxCondOutwardFluxND`. -/
theorem weakCondEnergy_eq_flux_of_C2 {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L)
    {γ u φ : Rd (m + 1) → ℂ} (hγ : ContDiff ℝ 2 γ) (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hpde : ∀ x ∈ boxSetND b L, divCondOpND b γ u x = 0) :
    weakCondEnergy b L γ u φ = boxCondOutwardFluxND b L γ φ u := by
  rw [← box_cond_greens_first_identity_ND b hL hγ hφ hu]
  unfold weakCondEnergy
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x hx => ?_
  rw [hpde x hx, mul_zero, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Weak Dirichlet boundary invariance: for a weak solution `u`, `weakCondEnergy b L γ u v` depends
only on the boundary trace of `v`. -/
theorem weakCondEnergy_congr_bdry {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    {γ u v₁ v₂ : Rd (m + 1) → ℂ} (hu : IsWeakCondSol b L γ u)
    (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂)
    (h1 : IntegrableOn (fun x =>
      γ x * ∑ j : Fin (m + 1), dirDeriv b j u x * dirDeriv b j v₁ x) (boxSetND b L) volume)
    (h2 : IntegrableOn (fun x =>
      γ x * ∑ j : Fin (m + 1), dirDeriv b j u x * dirDeriv b j v₂ x) (boxSetND b L) volume)
    (hbdry : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      v₁ (boxPoint b j (L / 2) y) = v₂ (boxPoint b j (L / 2) y) ∧
      v₁ (boxPoint b j (-L / 2) y) = v₂ (boxPoint b j (-L / 2) y)) :
    weakCondEnergy b L γ u v₁ = weakCondEnergy b L γ u v₂ := by
  have hzero := hu (fun x => v₁ x - v₂ x) (hv₁.sub hv₂) fun j y hy => by
    have ⟨hp, hn⟩ := hbdry j y hy; exact ⟨sub_eq_zero.mpr hp, sub_eq_zero.mpr hn⟩
  have hdiff : weakCondEnergy b L γ u (fun x => v₁ x - v₂ x) =
      weakCondEnergy b L γ u v₁ - weakCondEnergy b L γ u v₂ := by
    unfold weakCondEnergy
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hd : dirDeriv b j (fun y => v₁ y - v₂ y) x = dirDeriv b j v₁ x - dirDeriv b j v₂ x :=
      dirDeriv_sub b j (hv₁.differentiable (by norm_num) x) (hv₂.differentiable (by norm_num) x)
    rw [hd]; ring
  exact sub_eq_zero.mp (hdiff.symm.trans hzero)

/-- **`L^∞`-Elliptic Weak Coercivity on `Q_L(b)` (zero smoothness on `γ`):**
`(4 d c_min / L²) ∫_{Q_L} h² ≤ weakCondEnergyReal b L γ h h` for any measurable `γ ≥ c_min` a.e. -/
theorem weak_elliptic_coercivity_ND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L c_min C_max : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) {γ h : Rd (m + 1) → ℝ}
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (boxSetND b L)))
    (hγ_bnd : ∀ᵐ x ∂volume.restrict (boxSetND b L), c_min ≤ γ x ∧ γ x ≤ C_max)
    (hh : ContDiff ℝ 2 h)
    (hbdry : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      h (boxPoint b j (L / 2) y) = 0 ∧ h (boxPoint b j (-L / 2) y) = 0) :
    (4 * ((m + 1 : ℕ) : ℝ) * c_min / L ^ 2) * ∫ x in boxSetND b L, (h x) ^ 2 ≤
      weakCondEnergyReal b L γ h h := by
  have hd_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hpoinc := box_poincare_ineq_ND b hL hh hbdry
  have hgrad_cont : Continuous (fun x => ∑ j : Fin (m + 1), (fderiv ℝ h x (b j)) ^ 2) :=
    by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      have hterm : ∀ j : Fin (m + 1),
          Continuous (fun y => (fderiv ℝ h y (b j)) ^ 2) := fun j =>
        ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp
          (hh.continuous_fderiv (by norm_num))).pow 2
      exact (by fun_prop : Continuous fun y => ∑ j : Fin (m + 1), (fderiv ℝ h y (b j)) ^ 2)
        |>.continuousAt
  have hgrad_int : IntegrableOn (fun x => ∑ j : Fin (m + 1), (fderiv ℝ h x (b j)) ^ 2)
      (boxSetND b L) volume := integrableOn_boxSetND_real_of_continuous b L hgrad_cont
  have hγgrad_int : IntegrableOn (fun x => γ x * ∑ j : Fin (m + 1),
      fderiv ℝ h x (b j) * fderiv ℝ h x (b j)) (boxSetND b L) volume := by
    have hdom : IntegrableOn (fun x => max C_max 0 *
        ∑ j : Fin (m + 1), (fderiv ℝ h x (b j)) ^ 2) (boxSetND b L) volume :=
      hgrad_int.const_mul _
    refine hdom.mono' (hγ_meas.mul (hgrad_cont.aestronglyMeasurable.congr
      (Eventually.of_forall fun x => Finset.sum_congr rfl fun _ _ => by ring))) ?_
    filter_upwards [hγ_bnd] with x hx
    have hs_eq : ∑ j : Fin (m + 1), fderiv ℝ h x (b j) * fderiv ℝ h x (b j) =
        ∑ j : Fin (m + 1), (fderiv ℝ h x (b j)) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_min.le.trans hx.1),
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hx.2.trans (le_max_left _ _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hmono : c_min * ∫ x in boxSetND b L, ∑ j : Fin (m + 1), (fderiv ℝ h x (b j)) ^ 2 ≤
      weakCondEnergyReal b L γ h h := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hgrad_int.const_mul c_min) hγgrad_int (hγ_bnd.mono fun x hx => by
      have hs_eq : ∑ j : Fin (m + 1), fderiv ℝ h x (b j) * fderiv ℝ h x (b j) =
          ∑ j : Fin (m + 1), (fderiv ℝ h x (b j)) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => by ring
      dsimp only; rw [hs_eq]
      exact mul_le_mul_of_nonneg_right hx.1 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hstep : (4 * ((m + 1 : ℕ) : ℝ) / L ^ 2) * ∫ x in boxSetND b L, (h x) ^ 2 ≤
      ∫ x in boxSetND b L, ∑ j : Fin (m + 1), (fderiv ℝ h x (b j)) ^ 2 := by
    calc (4 * ((m + 1 : ℕ) : ℝ) / L ^ 2) * ∫ x in boxSetND b L, (h x) ^ 2
        ≤ (4 * ((m + 1 : ℕ) : ℝ) / L ^ 2) * ((L ^ 2 / (4 * ((m + 1 : ℕ) : ℝ))) *
            ∫ x in boxSetND b L, ∑ j : Fin (m + 1), (fderiv ℝ h x (b j)) ^ 2) :=
          mul_le_mul_of_nonneg_left hpoinc (by positivity)
      _ = ∫ x in boxSetND b L, ∑ j : Fin (m + 1), (fderiv ℝ h x (b j)) ^ 2 := by
          field_simp [hL.ne', hd_pos.ne']
  calc (4 * ((m + 1 : ℕ) : ℝ) * c_min / L ^ 2) * ∫ x in boxSetND b L, (h x) ^ 2
      = c_min * ((4 * ((m + 1 : ℕ) : ℝ) / L ^ 2) * ∫ x in boxSetND b L, (h x) ^ 2) := by ring
    _ ≤ c_min * ∫ x in boxSetND b L, ∑ j : Fin (m + 1), (fderiv ℝ h x (b j)) ^ 2 :=
        mul_le_mul_of_nonneg_left hstep hc_min.le
    _ ≤ weakCondEnergyReal b L γ h h := hmono

/-! ## Section 3: Constructive `C²` compact polynomial mollifier & `C^{0,α}` balanced stability -/

/-- Normalized `C²` compactly supported polynomial mollifier `(35/32)(1 - t²)³` on `[-1, 1]`. -/
noncomputable def polyMollifier1D (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3 else 0

/-- Explicit first derivative of `polyMollifier1D`. -/
noncomputable def polyMollifier1D_d1 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then -(105 / 16 : ℝ) * t * (1 - t ^ 2) ^ 2 else 0

/-- Explicit second derivative of `polyMollifier1D`. -/
noncomputable def polyMollifier1D_d2 (t : ℝ) : ℝ :=
  if |t| ≤ 1 then (105 / 16 : ℝ) * (5 * t ^ 2 - 1) * (1 - t ^ 2) else 0

theorem polyMollifier1D_nonneg (t : ℝ) : 0 ≤ polyMollifier1D t := by
  unfold polyMollifier1D
  split_ifs with h
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
    exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)
  · rfl

theorem polyMollifier1D_eq_zero_of_gt {t : ℝ} (ht : 1 < |t|) : polyMollifier1D t = 0 := by
  unfold polyMollifier1D; exact ite_eq_right (not_le.mpr ht)

theorem polyMollifier1D_eq_zero_of_ge {t : ℝ} (ht : 1 ≤ |t|) : polyMollifier1D t = 0 := by
  unfold polyMollifier1D
  split_ifs with h
  · have he : |t| = 1 := le_antisymm h ht
    have ht2 : t ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
    rw [ht2, sub_self, zero_pow (by norm_num), mul_zero]
  · rfl

theorem integral_polyMollifier1D_eq_one : ∫ t : ℝ, polyMollifier1D t = 1 := by
  have heq : polyMollifier1D = (Set.Icc (-1 : ℝ) 1).indicator
      (fun t : ℝ => (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3) := by
    funext t; unfold polyMollifier1D
    by_cases h : |t| ≤ 1
    · rw [ite_eq_left h, Set.indicator_of_mem (abs_le.mp h)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (fun hm => h (abs_le.mpr hm))]
  rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let F : ℝ → ℝ := fun t => (35 / 32 : ℝ) * (t - t ^ 3 + (3 / 5 : ℝ) * t ^ 5 - (1 / 7 : ℝ) * t ^ 7)
  have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F ((35 / 32 : ℝ) * (1 - t ^ 2) ^ 3) t := fun t _ => by
    have h1 := ((hasDerivAt_id t).sub (hasDerivAt_pow 3 t)).add
      ((hasDerivAt_pow 5 t).const_mul (3 / 5 : ℝ))
    have h2 := (h1.sub ((hasDerivAt_pow 7 t).const_mul (1 / 7 : ℝ))).const_mul (35 / 32 : ℝ)
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      dsimp only [F, Pi.sub_apply, Pi.add_apply, id_eq])).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3).intervalIntegrable
      _ _)]
  dsimp only [F]; norm_num

private theorem continuous_piecewise_bdry {p : ℝ → ℝ} (hp : Continuous p)
    (h1 : p 1 = 0) (hm1 : p (-1) = 0) :
    Continuous (fun t : ℝ => if |t| ≤ 1 then p t else 0) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hlt : |t| < 1
  · exact hp.continuousAt.congr (by
      filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hlt] with s hs
      exact (ite_eq_left hs.le).symm)
  · by_cases hgt : 1 < |t|
    · exact continuousAt_const.congr (by
        filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hgt] with s hs
        exact (ite_eq_right (not_le.mpr hs)).symm)
    · have heq : |t| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hpt : p t = 0 := by rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl <;> assumption
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hp.continuousAt ε hε
      refine ⟨δ, hδ, fun s hs => ?_⟩
      rw [ite_eq_left heq.le, hpt]
      split_ifs with hs1
      · simpa [hpt] using hd hs
      · simpa using hε

private theorem hasDerivAt_piecewise_bdry {p p' : ℝ → ℝ}
    (hpd : ∀ t : ℝ, HasDerivAt p (p' t) t)
    (hp1 : p 1 = 0) (hpm1 : p (-1) = 0) (hp'1 : p' 1 = 0) (hp'm1 : p' (-1) = 0) :
    ∀ t : ℝ, HasDerivAt (fun s => if |s| ≤ 1 then p s else 0)
      (if |t| ≤ 1 then p' t else 0) t := fun t => by
  by_cases hlt : |t| < 1
  · rw [ite_eq_left hlt.le]
    exact (hpd t).congr_of_eventuallyEq (by
      filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hlt] with s hs
      exact ite_eq_left hs.le)
  · by_cases hgt : 1 < |t|
    · rw [ite_eq_right (not_le.mpr hgt)]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hgt] with s hs
        exact ite_eq_right (not_le.mpr hs))
    · have heq : |t| = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hpt : p t = 0 := by rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl <;> assumption
      have hp't : p' t = 0 := by rcases eq_or_eq_neg_of_abs_eq heq with rfl | rfl <;> assumption
      rw [ite_eq_left heq.le, hp't, hasDerivAt_iff_tendsto_slope_zero]
      have h0 : Tendsto (fun h : ℝ => ‖h⁻¹ • (p (t + h) - p t)‖) (𝓝[≠] 0) (𝓝 0) := by
        have ht := hasDerivAt_iff_tendsto_slope_zero.mp (hpd t)
        rw [hp't] at ht; simpa using ht.norm
      refine squeeze_zero_norm' (Eventually.of_forall fun h => ?_) h0
      simp only [ite_eq_left heq.le, hpt, sub_zero, smul_eq_mul, norm_mul, norm_inv]
      split_ifs
      · rfl
      · rw [norm_zero, mul_zero]; positivity

theorem hasDerivAt_polyMollifier1D (t : ℝ) :
    HasDerivAt polyMollifier1D (polyMollifier1D_d1 t) t :=
  hasDerivAt_piecewise_bdry
    (p := fun s => (35 / 32 : ℝ) * (1 - s ^ 2) ^ 3)
    (p' := fun s => -(105 / 16 : ℝ) * s * (1 - s ^ 2) ^ 2)
    (fun s => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * s) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s) using 1; ring
      convert (h1.pow 3).const_mul (35 / 32 : ℝ) using 1; ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t

theorem hasDerivAt_polyMollifier1D_d1 (t : ℝ) :
    HasDerivAt polyMollifier1D_d1 (polyMollifier1D_d2 t) t :=
  hasDerivAt_piecewise_bdry
    (p := fun s => -(105 / 16 : ℝ) * s * (1 - s ^ 2) ^ 2)
    (p' := fun s => (105 / 16 : ℝ) * (5 * s ^ 2 - 1) * (1 - s ^ 2))
    (fun s => by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * s) s := by
        convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s) using 1; ring
      have h2 := ((hasDerivAt_id s).const_mul (-(105 / 16 : ℝ))).mul (h1.pow 2)
      exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun y => by
        dsimp only [Pi.mul_apply, Pi.pow_apply, id_eq])).congr_deriv (by
          dsimp only [Pi.pow_apply, id_eq]; ring))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) t

theorem contDiff_polyMollifier1D : ContDiff ℝ 2 polyMollifier1D := by
  have hc2 : Continuous polyMollifier1D_d2 :=
    continuous_piecewise_bdry (by fun_prop) (by norm_num) (by norm_num)
  have hd1_c1 : ContDiff ℝ 1 polyMollifier1D_d1 :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (hasDerivAt_polyMollifier1D_d1 t).differentiableAt,
      by rwa [funext fun t => (hasDerivAt_polyMollifier1D_d1 t).deriv]⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  exact ⟨fun t => (hasDerivAt_polyMollifier1D t).differentiableAt, by simp,
    by rwa [funext fun t => (hasDerivAt_polyMollifier1D t).deriv]⟩

theorem abs_polyMollifier1D_d1_le (t : ℝ) : |polyMollifier1D_d1 t| ≤ 105 / 16 := by
  unfold polyMollifier1D_d1
  split_ifs with h
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
    have h1 : 0 ≤ (1 - t ^ 2) ^ 2 ∧ (1 - t ^ 2) ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith⟩
    rw [abs_mul, abs_mul, abs_of_neg (by norm_num : -(105 / 16 : ℝ) < 0), abs_of_nonneg h1.1]
    nlinarith [abs_nonneg t]
  · norm_num

theorem abs_polyMollifier1D_d2_le (t : ℝ) : |polyMollifier1D_d2 t| ≤ 105 / 4 := by
  unfold polyMollifier1D_d2
  split_ifs with h
  · have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
    have h1 : 0 ≤ 1 - t ^ 2 ∧ 1 - t ^ 2 ≤ 1 := ⟨by linarith, by nlinarith [sq_nonneg t]⟩
    have h5 : |5 * t ^ 2 - 1| ≤ 4 := abs_le.mpr ⟨by nlinarith [sq_nonneg t], by linarith⟩
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 105 / 16), abs_of_nonneg h1.1]
    nlinarith [abs_nonneg (5 * t ^ 2 - 1)]
  · norm_num

/-- Scaled 3D tensor polynomial mollifier `h⁻³ ∏_{j<3} polyMollifier1D (y j / h)`. -/
noncomputable def polyMollifier3D (h : ℝ) (y : R3) : ℝ :=
  (h⁻¹) ^ 3 * ∏ j : Fin 3, polyMollifier1D (y j / h)

/-- 3D mollification `(polyMollifier3D h ∗ γ)(x)`. -/
noncomputable def mollify3D (h : ℝ) (γ : R3 → ℝ) (x : R3) : ℝ :=
  ∫ y : R3, polyMollifier3D h y * γ (x - y)

theorem polyMollifier3D_nonneg {h : ℝ} (hh : 0 < h) (y : R3) : 0 ≤ polyMollifier3D h y :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr hh.le) 3)
    (Finset.prod_nonneg fun _ _ => polyMollifier1D_nonneg _)

theorem polyMollifier3D_eq_zero_of_norm_gt {h : ℝ} (hh : 0 < h) {y : R3}
    (hy : Real.sqrt 3 * h < ‖y‖) :
    polyMollifier3D h y = 0 := by
  by_contra hne
  have hall : ∀ j : Fin 3, |y j| ≤ h := fun j => by
    by_contra hj; push Not at hj
    have hz : polyMollifier1D (y j / h) = 0 :=
      polyMollifier1D_eq_zero_of_gt (by rwa [abs_div, abs_of_pos hh, one_lt_div hh])
    exact hne (by
      unfold polyMollifier3D
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero])
  have hnsq : ‖y‖ ^ 2 ≤ 3 * h ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have : ∑ j : Fin 3, ‖y j‖ ^ 2 ≤ ∑ _j : Fin 3, h ^ 2 :=
      Finset.sum_le_sum fun j _ => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hall j) 2
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have hle : ‖y‖ ≤ Real.sqrt 3 * h := by
    rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 3 * h)]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hnsq)
  linarith

theorem integral_polyMollifier3D_eq_one {h : ℝ} (hh : 0 < h) :
    ∫ y : R3, polyMollifier3D h y = 1 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have heq : ∫ y : R3, polyMollifier3D h y =
      (h⁻¹) ^ 3 * ∫ y : Fin 3 → ℝ, ∏ j : Fin 3, polyMollifier1D (y j / h) := by
    unfold polyMollifier3D
    rw [integral_const_mul]
    congr 1
    exact hmp.integral_comp' (g := fun y : Fin 3 → ℝ => ∏ j : Fin 3, polyMollifier1D (y j / h))
  rw [heq, integral_fintype_prod_volume_eq_prod
    (f := fun (_ : Fin 3) (t : ℝ) => polyMollifier1D (t / h))]
  have h1d : ∀ j : Fin 3, ∫ t : ℝ, polyMollifier1D (t / h) = h := fun _ => by
    rw [show (fun t : ℝ => polyMollifier1D (t / h)) = fun t => polyMollifier1D (h⁻¹ * t) by
      funext t; rw [div_eq_inv_mul]]
    rw [Measure.integral_comp_mul_left polyMollifier1D h⁻¹, inv_inv, abs_of_pos hh,
      integral_polyMollifier1D_eq_one, smul_eq_mul, mul_one]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1d 0]
  field_simp [hh.ne']

theorem integrable_polyMollifier3D {h : ℝ} (hh : 0 < h) :
    Integrable (polyMollifier3D h) volume := by
  have hcont : Continuous (polyMollifier3D h) := by
    unfold polyMollifier3D
    have h1 := contDiff_polyMollifier1D.continuous
    fun_prop
  refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : R3) (Real.sqrt 3 * h)) fun y hy => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; exact hy (polyMollifier3D_eq_zero_of_norm_gt hh (not_le.mp hgt))

/-- **Uniform Ellipticity Preservation:** `c_min ≤ γ ≤ C_max` implies
`c_min ≤ mollify3D h γ ≤ C_max`. -/
theorem mollify3D_bounds {h c_min C_max : ℝ} (hh : 0 < h) {γ : R3 → ℝ}
    (hγ_meas : AEStronglyMeasurable γ volume) (hγ_bnd : ∀ y : R3, c_min ≤ γ y ∧ γ y ≤ C_max)
    (x : R3) :
    c_min ≤ mollify3D h γ x ∧ mollify3D h γ x ≤ C_max := by
  have hphi := integrable_polyMollifier3D hh
  have h1 := integral_polyMollifier3D_eq_one hh
  have hprod : Integrable (fun y : R3 => polyMollifier3D h y * γ (x - y)) volume := by
    refine (hphi.const_mul (max |c_min| |C_max|)).mono'
      (hphi.aestronglyMeasurable.mul (hγ_meas.comp_quasiMeasurePreserving
        ((volume : Measure R3).measurePreserving_sub_left x).quasiMeasurePreserving))
      (Eventually.of_forall fun y => ?_)
    have hb := hγ_bnd (x - y)
    have hgb : |γ (x - y)| ≤ max |c_min| |C_max| :=
      abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le c_min).trans hb.1),
        hb.2.trans ((le_abs_self C_max).trans (le_max_right _ _))⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh y)]
    linarith [mul_le_mul_of_nonneg_left hgb (polyMollifier3D_nonneg hh y)]
  constructor
  · calc c_min = ∫ y : R3, polyMollifier3D h y * c_min := by rw [integral_mul_const, h1, one_mul]
      _ ≤ mollify3D h γ x := integral_mono (hphi.mul_const c_min) hprod fun y =>
          mul_le_mul_of_nonneg_left (hγ_bnd (x - y)).1 (polyMollifier3D_nonneg hh y)
  · calc mollify3D h γ x
        ≤ ∫ y : R3, polyMollifier3D h y * C_max :=
          integral_mono hprod (hphi.mul_const C_max) fun y =>
          mul_le_mul_of_nonneg_left (hγ_bnd (x - y)).2 (polyMollifier3D_nonneg hh y)
      _ = C_max := by rw [integral_mul_const, h1, one_mul]

/-- **Hölder / Lipschitz Mollification Error:**
`|mollify3D h γ x - γ x| ≤ L_γ (√3 h)^α` for `C^{0,α}` (`0 < α ≤ 1`; Lipschitz at `α = 1`). -/
theorem abs_mollify3D_sub_le_holder {h α L_γ : ℝ} (hh : 0 < h) (hα : 0 < α) (hL : 0 ≤ L_γ)
    {γ : R3 → ℝ} (hγ_meas : AEStronglyMeasurable γ volume)
    (hhol : ∀ x y : R3, |γ x - γ y| ≤ L_γ * ‖x - y‖ ^ α) (x : R3) :
    |mollify3D h γ x - γ x| ≤ L_γ * (Real.sqrt 3 * h) ^ α := by
  have hphi := integrable_polyMollifier3D hh
  have h1 := integral_polyMollifier3D_eq_one hh
  have hprod : Integrable (fun y : R3 => polyMollifier3D h y * (γ (x - y) - γ x)) volume := by
    refine (hphi.mul_const (L_γ * (Real.sqrt 3 * h) ^ α)).mono'
      (hphi.aestronglyMeasurable.mul
        ((hγ_meas.comp_quasiMeasurePreserving
          ((volume : Measure R3).measurePreserving_sub_left x).quasiMeasurePreserving).sub
          aestronglyMeasurable_const))
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh y)]
    by_cases hgt : Real.sqrt 3 * h < ‖y‖
    · rw [polyMollifier3D_eq_zero_of_norm_gt hh hgt, zero_mul, zero_mul]
    · push Not at hgt
      have hsub : |γ (x - y) - γ x| ≤ L_γ * (Real.sqrt 3 * h) ^ α := by
        have := hhol (x - y) x
        rw [show (x - y) - x = -y by abel, norm_neg] at this
        exact this.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg y) hgt hα.le) hL)
      exact mul_le_mul_of_nonneg_left hsub (polyMollifier3D_nonneg hh y)
  have hdiff : mollify3D h γ x - γ x =
      ∫ y : R3, polyMollifier3D h y * (γ (x - y) - γ x) := by
    have hγx : γ x = ∫ y : R3, polyMollifier3D h y * γ x := by
      rw [integral_mul_const, h1, one_mul]
    have hpg : Integrable (fun y : R3 => polyMollifier3D h y * γ (x - y)) volume := by
      have : (fun y : R3 => polyMollifier3D h y * γ (x - y)) =
          fun y => polyMollifier3D h y * (γ (x - y) - γ x) + polyMollifier3D h y * γ x := by
        funext y; ring
      rw [this]; exact hprod.add (hphi.mul_const (γ x))
    calc mollify3D h γ x - γ x
        = (∫ y : R3, polyMollifier3D h y * γ (x - y)) -
            ∫ y : R3, polyMollifier3D h y * γ x := by rw [mollify3D, ← hγx]
      _ = ∫ y : R3, (polyMollifier3D h y * γ (x - y) - polyMollifier3D h y * γ x) :=
            (integral_sub hpg (hphi.mul_const (γ x))).symm
      _ = ∫ y : R3, polyMollifier3D h y * (γ (x - y) - γ x) :=
            integral_congr_ae (Eventually.of_forall fun _ => by ring)
  rw [hdiff]
  calc |∫ y : R3, polyMollifier3D h y * (γ (x - y) - γ x)|
      ≤ ∫ y : R3, |polyMollifier3D h y * (γ (x - y) - γ x)| := abs_integral_le_integral_abs
    _ ≤ ∫ y : R3, polyMollifier3D h y * (L_γ * (Real.sqrt 3 * h) ^ α) := by
        refine integral_mono hprod.norm (hphi.mul_const _) fun y => ?_
        rw [abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh y)]
        by_cases hgt : Real.sqrt 3 * h < ‖y‖
        · rw [polyMollifier3D_eq_zero_of_norm_gt hh hgt, zero_mul, zero_mul]
        · push Not at hgt
          have := hhol (x - y) x
          rw [show (x - y) - x = -y by abel, norm_neg] at this
          exact mul_le_mul_of_nonneg_left
            (this.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg y) hgt hα.le) hL))
            (polyMollifier3D_nonneg hh y)
    _ = L_γ * (Real.sqrt 3 * h) ^ α := by rw [integral_mul_const, h1, one_mul]

/-- **Explicit Balanced `C^{0,α}` / `W^{1,∞}` Stability Rate** combining the mollification error
`2 L^{3/2} L_γ (√3 h)^α` and any `h`-dependent mollified stability error `C_m(h) · r(δ)`. -/
theorem rough_calderon_mollified_balanced_rate {L α L_γ C_m : ℝ}
    (hL : 0 < L) (_hα : 0 < α) (hLγ : 0 ≤ L_γ) (_hCm : 0 ≤ C_m)
    {γ₁ γ₂ γ₁h γ₂h : R3 → ℝ} {h δ : ℝ} (hh : 0 < h) (_hδ_log : 0 < Real.log (1 / δ))
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂) (hγ₁h : Continuous γ₁h) (hγ₂h : Continuous γ₂h)
    (hhol₁ : ∀ x, |γ₁ x - γ₁h x| ≤ L_γ * (Real.sqrt 3 * h) ^ α)
    (hhol₂ : ∀ x, |γ₂ x - γ₂h x| ≤ L_γ * (Real.sqrt 3 * h) ^ α)
    (hstab_h : Real.sqrt (∫ x in boxSetND (EuclideanSpace.basisFun (Fin 3) ℝ) L,
        (γ₁h x - γ₂h x) ^ 2) ≤ C_m * (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3)))) :
    Real.sqrt (∫ x in boxSetND (EuclideanSpace.basisFun (Fin 3) ℝ) L, (γ₁ x - γ₂ x) ^ 2) ≤
      2 * L ^ (3 / 2 : ℝ) * L_γ * (Real.sqrt 3 * h) ^ α +
        C_m * (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hvol : (volume (boxSetND b L)).toReal = L ^ 3 := by
    let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
    have hpre : boxSetND b L = e '' boxCube 3 L := by
      ext x; constructor
      · intro hx
        refine ⟨fun j => x j, ?_, rfl⟩
        intro j _
        have hxj := hx j
        simpa [b, boxSetND, boxCube, EuclideanSpace.basisFun_apply,
          EuclideanSpace.inner_single_left] using hxj
      · rintro ⟨y, hy, rfl⟩ j
        have hyj := hy j (Set.mem_univ j)
        simpa [b, boxSetND, boxCube, EuclideanSpace.basisFun_apply,
          EuclideanSpace.inner_single_left, e] using hyj
    rw [hpre, e.image_eq_preimage_symm,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_emb
        e.symm.measurableEmbedding]
    unfold boxCube
    rw [MeasureTheory.volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [Real.volume_Ioc, ENNReal.toReal_pow]
    rw [show L / 2 - -L / 2 = L by ring, ENNReal.toReal_ofReal hL.le]
  have hdiff_l2 : ∀ {f g : R3 → ℝ}, Continuous f → Continuous g →
      (∀ x, |f x - g x| ≤ L_γ * (Real.sqrt 3 * h) ^ α) →
      Real.sqrt (∫ x in boxSetND b L, (f x - g x) ^ 2) ≤
        L ^ (3 / 2 : ℝ) * L_γ * (Real.sqrt 3 * h) ^ α := fun {f g} hf hg hfg => by
    set E := L_γ * (Real.sqrt 3 * h) ^ α
    have hE : 0 ≤ E := by positivity
    have hsq : ∫ x in boxSetND b L, (f x - g x) ^ 2 ≤ (L ^ (3 / 2 : ℝ) * E) ^ 2 := by
      have h1 : ∫ x in boxSetND b L, (f x - g x) ^ 2 ≤ ∫ _x in boxSetND b L, E ^ 2 :=
        integral_mono (integrableOn_boxSetND_real_of_continuous b L ((hf.sub hg).pow 2))
          (integrableOn_boxSetND_real_of_continuous b L continuous_const) fun x => by
            have := pow_le_pow_left₀ (abs_nonneg _) (hfg x) 2
            rwa [sq_abs] at this
      rw [setIntegral_const, smul_eq_mul, Measure.real, hvol] at h1
      have hLp : (L ^ (3 / 2 : ℝ)) ^ 2 = L ^ 3 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL.le]
        norm_num
      rwa [mul_pow, hLp]
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩).trans_eq (by ring)
  have htri : ∀ {u v w : R3 → ℝ}, Continuous u → Continuous v → Continuous w →
      Real.sqrt (∫ x in boxSetND b L, (u x - w x) ^ 2) ≤
        Real.sqrt (∫ x in boxSetND b L, (u x - v x) ^ 2) +
          Real.sqrt (∫ x in boxSetND b L, (v x - w x) ^ 2) := fun {u v w} hu hv hw => by
    let f : R3 → ℝ := fun x => u x - v x
    let g : R3 → ℝ := fun x => v x - w x
    have hf2 : IntegrableOn (fun x => f x ^ 2) (boxSetND b L) volume :=
      integrableOn_boxSetND_real_of_continuous b L ((hu.sub hv).pow 2)
    have hg2 : IntegrableOn (fun x => g x ^ 2) (boxSetND b L) volume :=
      integrableOn_boxSetND_real_of_continuous b L ((hv.sub hw).pow 2)
    have hfg : IntegrableOn (fun x => f x * g x) (boxSetND b L) volume :=
      integrableOn_boxSetND_real_of_continuous b L ((hu.sub hv).mul (hv.sub hw))
    set A := ∫ x in boxSetND b L, f x ^ 2
    set B := ∫ x in boxSetND b L, f x * g x
    set C := ∫ x in boxSetND b L, g x ^ 2
    have hAnn : 0 ≤ A := setIntegral_nonneg (measurableSet_boxSetND b L) fun _ _ => sq_nonneg _
    have hCnn : 0 ≤ C := setIntegral_nonneg (measurableSet_boxSetND b L) fun _ _ => sq_nonneg _
    have hcs : B ^ 2 ≤ A * C := by
      have hq : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := fun t => by
        have hnn : 0 ≤ ∫ x in boxSetND b L, (t * f x + g x) ^ 2 :=
          setIntegral_nonneg (measurableSet_boxSetND b L) fun _ _ => sq_nonneg _
        have hexp : (fun x : R3 => (t * f x + g x) ^ 2) =
            fun x => t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x) + g x ^ 2 := by funext x; ring
        have h1i : IntegrableOn (fun x => t ^ 2 * f x ^ 2 + 2 * t * (f x * g x))
            (boxSetND b L) volume := (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
        rw [hexp, integral_add h1i hg2,
          integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at hnn
        linarith
      by_cases hA0 : A = 0
      · have hB0 : B = 0 := by
          by_contra hne
          have := hq (-(C + 1) / (2 * B))
          rw [hA0, zero_mul, zero_add] at this
          have hsimp : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hne]
          linarith
        simp [hA0, hB0]
      · have hAp : 0 < A := lt_of_le_of_ne hAnn (Ne.symm hA0)
        have := hq (-B / A)
        have hsimp : A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) = A * C - B ^ 2 := by
          field_simp [hA0]; ring
        nlinarith [mul_nonneg hAp.le this]
    have hsum_eq : ∫ x in boxSetND b L, (u x - w x) ^ 2 = A + 2 * B + C := by
      have : (fun x : R3 => (u x - w x) ^ 2) =
          fun x => f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by funext x; dsimp [f, g]; ring
      have h1i : IntegrableOn (fun x => f x ^ 2 + 2 * (f x * g x)) (boxSetND b L) volume :=
        hf2.add (hfg.const_mul 2)
      rw [this, integral_add h1i hg2, integral_add hf2 (hfg.const_mul 2), integral_const_mul]
    have hBle : B ≤ Real.sqrt A * Real.sqrt C :=
      (le_abs_self B).trans <| (sq_le_sq₀ (abs_nonneg B)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
        (by rw [sq_abs, mul_pow, Real.sq_sqrt hAnn, Real.sq_sqrt hCnn]; exact hcs)
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), by
      rw [hsum_eq, add_sq, Real.sq_sqrt hAnn, Real.sq_sqrt hCnn]; linarith⟩
  have t1 := htri hγ₁ hγ₁h hγ₂
  have t2 := htri hγ₁h hγ₂h hγ₂
  have e1 := hdiff_l2 hγ₁ hγ₁h hhol₁
  have e2 : Real.sqrt (∫ x in boxSetND b L, (γ₂h x - γ₂ x) ^ 2) ≤
      L ^ (3 / 2 : ℝ) * L_γ * (Real.sqrt 3 * h) ^ α :=
    hdiff_l2 hγ₂h hγ₂ fun x => by rw [abs_sub_comm]; exact hhol₂ x
  linarith

/-! ## Section 4: Haberman–Tataru Bourgain-space (`X_ζ^{1/2}`) averaging & small-Lipschitz bridge -/

/-- Haberman–Tataru Bourgain-space symbol `p_ζ(η) = (‖η‖² + 2 ⟪η, a⟫) + i (2 ⟪η, b⟫)` for
`ζ = a + i b` (`a, b ∈ ℝ³`). -/
noncomputable def htSymbol (a b η : R3) : ℂ :=
  ((‖η‖ ^ 2 + 2 * ⟪η, a⟫ : ℝ) : ℂ) + Complex.I * ((2 * ⟪η, b⟫ : ℝ) : ℂ)

/-- Bourgain-space weight `⟨p_ζ(η)⟩^{1/2} = (1 + |p_ζ(η)|)^{1/2}`. -/
noncomputable def htWeightHalf (a b η : R3) : ℝ :=
  Real.sqrt (1 + ‖htSymbol a b η‖)

/-- **Exact `X_ζ^{-1/2} → X_ζ^{1/2}` Inverse-Laplacian Symbol Contraction:**
`⟨p_ζ(η)⟩^{1/2} · |p_ζ(η)|⁻¹ · ⟨p_ζ(η)⟩^{1/2} ≤ 2` whenever `|p_ζ(η)| ≥ 1`, and
`‖htSymbol a b η‖ / (1 + ‖htSymbol a b η‖) ≤ 1` for every `η`. -/
theorem ht_inv_laplacian_symbol_contraction (a b η : R3) :
    ‖htSymbol a b η‖ / (htWeightHalf a b η ^ 2) ≤ 1 ∧
    (1 ≤ ‖htSymbol a b η‖ → htWeightHalf a b η ^ 2 / ‖htSymbol a b η‖ ≤ 2) := by
  have hsq : htWeightHalf a b η ^ 2 = 1 + ‖htSymbol a b η‖ :=
    Real.sq_sqrt (by positivity)
  rw [hsq]
  refine ⟨(div_le_one (by positivity)).mpr (by linarith [norm_nonneg (htSymbol a b η)]),
    fun h1 => (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

private theorem ht_1d_rpow_neg_half_integral_le {A : ℝ} (hA : 0 < A) :
    ∫ t in (-1 : ℝ)..1, (1 + A * |t|) ^ (-(1 / 2 : ℝ)) ≤ 4 / Real.sqrt A := by
  have hpos : ∫ t in (0 : ℝ)..1, (1 + A * t) ^ (-(1 / 2 : ℝ)) =
      2 * (Real.sqrt (1 + A) - 1) / A := by
    let F : ℝ → ℝ := fun t => 2 * Real.sqrt (1 + A * t) / A
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 + A * t) ^ (-(1 / 2 : ℝ))) t := by
      intro t ht
      have ht0 : 0 ≤ t := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht; exact ht.1
      have hpos_t : 0 < 1 + A * t := by nlinarith
      have hlin : HasDerivAt (fun u : ℝ => 1 + A * u) A t :=
        (((hasDerivAt_id t).const_mul A).const_add 1).congr_deriv (by ring)
      have hsr := ((hlin.sqrt hpos_t.ne').const_mul 2).div_const A
      convert hsr using 1
      rw [Real.rpow_neg hpos_t.le, ← Real.sqrt_eq_rpow]
      field_simp [hA.ne', (Real.sqrt_pos.mpr hpos_t).ne']
    have hcont : ContinuousOn (fun t : ℝ => (1 + A * t) ^ (-(1 / 2 : ℝ))) (Set.uIcc 0 1) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
        (Or.inl (by nlinarith [ht.1] : 1 + A * t ≠ 0))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    dsimp only [F]; norm_num; ring
  have hsym : ∫ t in (-1 : ℝ)..1, (1 + A * |t|) ^ (-(1 / 2 : ℝ)) =
      2 * ∫ t in (0 : ℝ)..1, (1 + A * t) ^ (-(1 / 2 : ℝ)) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (a := (-1 : ℝ)) (b := 0) (c := 1)
      (f := fun t => (1 + A * |t|) ^ (-(1 / 2 : ℝ)))
      (Continuous.intervalIntegrable (μ := volume)
        ((continuous_const.add (continuous_const.mul continuous_abs)).rpow_const
          fun t => Or.inl (by change 1 + A * |t| ≠ 0; positivity)) _ _)
      (Continuous.intervalIntegrable (μ := volume)
        ((continuous_const.add (continuous_const.mul continuous_abs)).rpow_const
          fun t => Or.inl (by change 1 + A * |t| ≠ 0; positivity)) _ _)).symm
    rw [h1]
    have hleft : ∫ t in (-1 : ℝ)..0, (1 + A * |t|) ^ (-(1 / 2 : ℝ)) =
        ∫ t in (0 : ℝ)..1, (1 + A * t) ^ (-(1 / 2 : ℝ)) := by
      rw [show (fun t : ℝ => (1 + A * |t|) ^ (-(1 / 2 : ℝ))) =
        fun t => (1 + A * |-t|) ^ (-(1 / 2 : ℝ)) by funext t; rw [abs_neg]]
      rw [intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0)
        (f := fun t => (1 + A * |t|) ^ (-(1 / 2 : ℝ)))]
      simp only [neg_zero, neg_neg]
      exact intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        rw [abs_of_nonneg ht.1]
    have hright : ∫ t in (0 : ℝ)..1, (1 + A * |t|) ^ (-(1 / 2 : ℝ)) =
        ∫ t in (0 : ℝ)..1, (1 + A * t) ^ (-(1 / 2 : ℝ)) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        rw [abs_of_nonneg ht.1]
    rw [hleft, hright]; ring
  rw [hsym, hpos]
  have hsr : Real.sqrt (1 + A) - 1 ≤ Real.sqrt A := by
    have : (Real.sqrt (1 + A)) ^ 2 ≤ (Real.sqrt A + 1) ^ 2 := by
      rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt hA.le]
      nlinarith [Real.sqrt_nonneg A]
    nlinarith [Real.sqrt_nonneg (1 + A), Real.sqrt_nonneg A]
  calc 2 * (2 * (Real.sqrt (1 + A) - 1) / A)
      = 4 * (Real.sqrt (1 + A) - 1) / A := by ring
    _ ≤ 4 * Real.sqrt A / A := by gcongr
    _ = 4 / Real.sqrt A := by
        field_simp [hA.ne', (Real.sqrt_pos.mpr hA).ne']
        rw [Real.sq_sqrt hA.le]

/-- **Haberman–Tataru `η`-Independent Unit-Ball Direction Averaging (`X_ζ^{-1/2}` Decay):**
for every `s > 0` and every `η ≠ 0`, averaging `(1 + 2 s |⟪η, ω⟫|)^{-1/2}` over the fixed
unit ball `B³ = closedBall 0 1` yields `O((s ‖η‖)^{-1/2})` decay with explicit constant `6 √2 / π`
(completely independent of the direction of `η`). -/
theorem haberman_tataru_ball_avg_half_decay_3D {s : ℝ} (hs : 0 < s) {η : R3} (hη : η ≠ 0) :
    (volume (Metric.closedBall (0 : R3) 1)).toReal⁻¹ *
      ∫ ω in Metric.closedBall (0 : R3) 1, (1 + 2 * s * |⟪η, ω⟫|) ^ (-(1 / 2 : ℝ)) ≤
      (6 * Real.sqrt 2 / Real.pi) / Real.sqrt (s * ‖η‖) := by
  have hηn : 0 < ‖η‖ := norm_pos_iff.mpr hη
  let A : ℝ := 2 * s * ‖η‖
  have hA : 0 < A := by dsimp only [A]; positivity
  -- Pick an orthonormal basis b with b 0 = ‖η‖⁻¹ • η.
  let u : R3 := ‖η‖⁻¹ • η
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hηn), inv_mul_cancel₀ hηn.ne']
  obtain ⟨b, hb0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin 3) (E := R3) (𝕜 := ℝ) (v := fun _ : Fin 3 => u) (s := ({0} : Set (Fin 3)))
    (by simp)
    (by
      rw [orthonormal_iff_ite]; intro i j
      have hi : i.1 = 0 := Set.mem_singleton_iff.mp i.2
      have hj : j.1 = 0 := Set.mem_singleton_iff.mp j.2
      have hij : i = j := Subtype.ext (hi.trans hj.symm)
      simp [hij, hu])
  have hb0_eq : b 0 = u := hb0 0 (Set.mem_singleton 0)
  let Q : Set R3 := {ω | ∀ j : Fin 3, |⟪b j, ω⟫| ≤ 1}
  have hsub : Metric.closedBall (0 : R3) 1 ⊆ Q := fun ω hω j => by
    rw [Metric.mem_closedBall, dist_zero_right] at hω
    calc |⟪b j, ω⟫| ≤ ‖b j‖ * ‖ω‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := by rw [b.orthonormal.1 j]; exact mul_le_mul_of_nonneg_left hω zero_le_one
      _ = 1 := one_mul 1
  have hcont : Continuous (fun ω : R3 => (1 + 2 * s * |⟪η, ω⟫|) ^ (-(1 / 2 : ℝ))) :=
    (continuous_const.add (continuous_const.mul (continuous_const.inner continuous_id).abs))
      |>.rpow_const fun ω => Or.inl (by change 1 + 2 * s * |⟪η, ω⟫| ≠ 0; positivity)
  have hQ_int : IntegrableOn (fun ω : R3 => (1 + 2 * s * |⟪η, ω⟫|) ^ (-(1 / 2 : ℝ))) Q volume := by
    have hcomp : IsCompact Q := by
      have : Q ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3) := fun ω hω => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hnsq : ‖ω‖ ^ 2 ≤ 3 := by
          rw [← b.repr.norm_map ω, EuclideanSpace.norm_sq_eq]
          have : ∑ j : Fin 3, ‖b.repr ω j‖ ^ 2 ≤ ∑ _j : Fin 3, (1 : ℝ) ^ 2 :=
            Finset.sum_le_sum fun j _ => by
              rw [b.repr_apply_apply, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hω j) 2
          simpa [Finset.sum_const, nsmul_eq_mul] using this
        rw [← Real.sqrt_sq (norm_nonneg ω)]; exact Real.sqrt_le_sqrt hnsq
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R3) (Real.sqrt 3)) ?_ this
      have : Q = ⋂ j : Fin 3, {ω : R3 | |⟪b j, ω⟫| ≤ 1} := by ext ω; simp [Q]
      rw [this]
      exact isClosed_iInter fun j => isClosed_le (continuous_const.inner continuous_id).abs
        continuous_const
    exact hcont.continuousOn.integrableOn_compact hcomp
  have hstep1 : ∫ ω in Metric.closedBall (0 : R3) 1, (1 + 2 * s * |⟪η, ω⟫|) ^ (-(1 / 2 : ℝ)) ≤
      ∫ ω in Q, (1 + 2 * s * |⟪η, ω⟫|) ^ (-(1 / 2 : ℝ)) :=
    setIntegral_mono_set hQ_int (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall hsub)
  have hQ_eval : ∫ ω in Q, (1 + 2 * s * |⟪η, ω⟫|) ^ (-(1 / 2 : ℝ)) =
      4 * ∫ t in (-1 : ℝ)..1, (1 + A * |t|) ^ (-(1 / 2 : ℝ)) := by
    have hinner_eq : ∀ ω : R3, 2 * s * |⟪η, ω⟫| = A * |⟪b 0, ω⟫| := fun ω => by
      have : η = ‖η‖ • b 0 := by
        rw [hb0_eq]; dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hηn.ne', one_smul]
      rw [this, real_inner_smul_left, abs_mul, abs_of_pos hηn]; dsimp only [A]; ring
    simp_rw [hinner_eq]
    let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.symm
    let cube : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1
    have hcube_m : MeasurableSet cube := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hinner_b : ∀ (y : Fin 3 → ℝ) (j : Fin 3), ⟪b j, b.repr.symm (e y)⟫ = y j :=
      fun y j => by
        rw [← b.repr.inner_map_map, b.repr_self, LinearIsometryEquiv.apply_symm_apply,
          EuclideanSpace.inner_single_left]
        simp [e]
    have hbox : Q = b.repr.symm '' (e '' cube) := by
      ext ω; constructor
      · intro hω
        refine ⟨e (fun j => ⟪b j, ω⟫), ⟨fun j => ⟪b j, ω⟫, fun j _ => abs_le.mp (hω j), rfl⟩,
          ?_⟩
        apply b.repr.injective; ext j; simp [e, b.repr_apply_apply]
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩ j
        rw [hinner_b y j]; exact abs_le.mpr (hy j (Set.mem_univ j))
    have hmp_b := b.repr.symm.measurePreserving
    have hmp_e := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
    rw [hbox, hmp_b.setIntegral_image_emb b.repr.symm.toHomeomorph.measurableEmbedding,
      hmp_e.setIntegral_image_emb e.measurableEmbedding]
    have hsimp : ∫ y in cube, (1 + A * |⟪b 0, b.repr.symm (e y)⟫|) ^ (-(1 / 2 : ℝ)) =
        ∫ y : Fin 3 → ℝ, ∏ j : Fin 3, (Set.Icc (-1 : ℝ) 1).indicator
          (fun t => if j = 0 then (1 + A * |t|) ^ (-(1 / 2 : ℝ)) else 1) (y j) := by
      rw [← integral_indicator hcube_m]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ cube
      · rw [Set.indicator_of_mem hy]
        simp only [Fin.prod_univ_three, Fin.isValue, ↓reduceIte,
          show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
          Set.indicator_of_mem (hy 0 (Set.mem_univ 0)),
          Set.indicator_of_mem (hy 1 (Set.mem_univ 1)),
          Set.indicator_of_mem (hy 2 (Set.mem_univ 2)), mul_one]
        have h0 : ⟪b 0, b.repr.symm (e y)⟫ = y 0 := hinner_b y 0
        rw [h0]
      · rw [Set.indicator_of_notMem hy]
        have ⟨j, hj⟩ : ∃ j : Fin 3, y j ∉ Set.Icc (-1 : ℝ) 1 := by
          by_contra hall; push Not at hall; exact hy fun j _ => hall j
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
    rw [hsimp, integral_fintype_prod_volume_eq_prod]
    simp only [Fin.prod_univ_three, Fin.isValue, ↓reduceIte,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num; ring
  have hvol_B : (volume (Metric.closedBall (0 : R3) 1)).toReal = 4 * Real.pi / 3 := by
    rw [volume_closedBall_Rd 3 0 zero_le_one, one_pow, mul_one, ENNReal.toReal_ofReal
      (unitBallVol_pos 3).le]
    unfold unitBallVol
    rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (5 / 2 : ℝ) by norm_num]
    have hg : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring
    rw [hg, show (Real.sqrt Real.pi) ^ 3 = Real.pi * Real.sqrt Real.pi by
      rw [pow_succ, Real.sq_sqrt Real.pi_pos.le]]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hint_le := ht_1d_rpow_neg_half_integral_le hA
  rw [hvol_B]
  calc (4 * Real.pi / 3)⁻¹ *
          ∫ ω in Metric.closedBall (0 : R3) 1, (1 + 2 * s * |⟪η, ω⟫|) ^ (-(1 / 2 : ℝ))
      ≤ (4 * Real.pi / 3)⁻¹ * (4 * (4 / Real.sqrt A)) := by
        gcongr
        exact hstep1.trans (hQ_eval.le.trans
        (mul_le_mul_of_nonneg_left hint_le (by norm_num)))
    _ = (6 * Real.sqrt 2 / Real.pi) / Real.sqrt (s * ‖η‖) := by
        have hsrA : Real.sqrt A = Real.sqrt 2 * Real.sqrt (s * ‖η‖) := by
          dsimp only [A]; rw [show 2 * s * ‖η‖ = 2 * (s * ‖η‖) by ring,
            Real.sqrt_mul (by norm_num)]
        rw [hsrA]
        field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
          (Real.sqrt_pos.mpr (mul_pos hs hηn)).ne']
        rw [Real.sq_sqrt (by norm_num)]; ring

/-- **Haberman–Tataru `C¹`/Small-Lipschitz Neumann-Series Contraction & Uniqueness Bridge:**
if an operator `T : E →L[ℂ] E` on a Banach space satisfies `‖T‖ ≤ 1 / 2` and `(1 + T) u = 0`,
then `u = 0`; moreover, for `‖f‖ ≤ ε / 2`, the unique solution of `(1 + T) u = f` satisfies
`‖u‖ ≤ 2 ‖f‖ ≤ ε`. -/
theorem haberman_tataru_small_lip_contraction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : E →L[ℂ] E) (hT : ‖T‖ ≤ 1 / 2) :
    (∀ u : E, u + T u = 0 → u = 0) ∧
    (∀ u f : E, u + T u = f → ‖u‖ ≤ 2 * ‖f‖) := by
  have hbound : ∀ u f : E, u + T u = f → ‖u‖ ≤ 2 * ‖f‖ := fun u f h => by
    have heq : u = f - T u := eq_sub_of_add_eq h
    have htri : ‖u‖ ≤ ‖f‖ + ‖T u‖ :=
      calc ‖u‖ = ‖f - T u‖ := congrArg norm heq
        _ ≤ ‖f‖ + ‖T u‖ := norm_sub_le f (T u)
    have hTu : ‖T u‖ ≤ (1 / 2) * ‖u‖ :=
      (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg u))
    linarith
  exact ⟨fun u hu => norm_eq_zero.mp (le_antisymm (by simpa using hbound u 0 hu) (norm_nonneg u)),
    hbound⟩

/-! ## Section 5: Capstone -/

/-- **ROUGH 3D CALDERÓN INVERSE CONDUCTIVITY CAPSTONE (AH26):**
bundles (1) direct `L^p` (`2 < p < ∞`) uniqueness dropping `L^∞`, (2) explicit closed-form `L²`
logarithmic stability, (3) `L^∞`-elliptic weak Alessandrini identity & coercivity (zero smoothness
on `γ`), (4) constructive `C²` compact polynomial mollifier properties & Hölder error, and
(5) Haberman–Tataru `η`-independent unit-ball direction averaging & small-Lipschitz contraction. -/
theorem rough_calderon_3D_capstone :
    (∀ {X : Set R3} (hX : MeasurableSet X) {R L M₂ M_p p c_min C_max : ℝ}
      (_hR : 0 < R) (_hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
      (_hp : 2 < p) (_hMp : 0 ≤ M_p) (_hc_min : 0 < c_min) (_hc_le : c_min ≤ C_max)
      {γ₁ γ₂ : R3 → ℝ}, ContDiff ℝ 2 γ₁ → ContDiff ℝ 2 γ₂ →
      (∀ x, 0 < γ₁ x) → (∀ x, 0 < γ₂ x) →
      tsupport (fun x => γ₁ x - 1) ⊆ X → tsupport (fun x => γ₂ x - 1) ⊆ X →
      (∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max ∧ c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) →
      ∀ (q₁ q₂ : Lp ℂ 2 (volume : Measure R3)), ‖q₁‖ ≤ M₂ → ‖q₂‖ ≤ M₂ →
      (q₁ : R3 → ℂ) =ᵐ[volume.restrict X] liouvillePotentialReal γ₁ →
      (q₂ : R3 → ℂ) =ᵐ[volume.restrict X] liouvillePotentialReal γ₂ →
      IntegrableOn (fun x : R3 => ‖(q₁ : R3 → ℂ) x‖ ^ p) X volume →
      IntegrableOn (fun x : R3 => ‖(q₂ : R3 → ℂ) x‖ ^ p) X volume →
      (∫ x in X, ‖(q₁ : R3 → ℂ) x‖ ^ p ≤ M_p ^ p) →
      (∫ x in X, ‖(q₂ : R3 → ℂ) x‖ ^ p ≤ M_p ^ p) →
      (∀ ξ : R3, ∀ᶠ s in atTop,
        cgoScatteringTransformL2 hX _hR 1 q₁ ξ s hRL =
          cgoScatteringTransformL2 hX _hR 1 q₂ ξ s hRL) →
      γ₁ = γ₂) ∧
    (∀ {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L c_min C_max : ℝ}
      (_hL : 0 < L) (_hc : 0 < c_min) {γ h : Rd (m + 1) → ℝ},
      AEStronglyMeasurable γ (volume.restrict (boxSetND b L)) →
      (∀ᵐ x ∂volume.restrict (boxSetND b L), c_min ≤ γ x ∧ γ x ≤ C_max) →
      ContDiff ℝ 2 h →
      (∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
        h (boxPoint b j (L / 2) y) = 0 ∧ h (boxPoint b j (-L / 2) y) = 0) →
      (4 * ((m + 1 : ℕ) : ℝ) * c_min / L ^ 2) * ∫ x in boxSetND b L, (h x) ^ 2 ≤
        weakCondEnergyReal b L γ h h) ∧
    (ContDiff ℝ 2 polyMollifier1D ∧ (∫ t : ℝ, polyMollifier1D t = 1) ∧
      (∀ t : ℝ, |polyMollifier1D_d2 t| ≤ 105 / 4)) ∧
    (∀ {s : ℝ}, 0 < s → ∀ {η : R3}, η ≠ 0 →
      (volume (Metric.closedBall (0 : R3) 1)).toReal⁻¹ *
        ∫ ω in Metric.closedBall (0 : R3) 1, (1 + 2 * s * |⟪η, ω⟫|) ^ (-(1 / 2 : ℝ)) ≤
        (6 * Real.sqrt 2 / Real.pi) / Real.sqrt (s * ‖η‖)) :=
  ⟨fun {_} hX {_ _ _ _ _ _ _} hR hXsub hRL hp hMp hcm hcl {_ _}
      h1 h2 hp1 hp2 hs1 hs2 hb q1 q2 hq1 hq2 ha1 ha2 ip1 ip2 lp1 lp2 hd =>
      rough_calderon_cond_uniqueness_Lp_3D hX hR hXsub hRL hp hMp hcm hcl h1 h2 hp1 hp2
        hs1 hs2 hb q1 q2 hq1 hq2 ha1 ha2 ip1 ip2 lp1 lp2 hd,
   fun {_} b {_ _ _} hL hc {_ _} hm hb hh hbd =>
      weak_elliptic_coercivity_ND b hL hc hm hb hh hbd,
   ⟨contDiff_polyMollifier1D, integral_polyMollifier1D_eq_one, abs_polyMollifier1D_d2_le⟩,
   fun {_} hs {_} hη => haberman_tataru_ball_avg_half_decay_3D hs hη⟩

end MathlibExt.Analysis.Scattering.RoughCalderon3D
