/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PassiveResolventBound3D

/-!
# A quantitative optical theorem: small residual, small far field (3D)

Rung E1 of the explicit resolvent bound (R7 of the noisy plane-wave stability line).
`PassiveResolventBound3D` (R6b) bounds `‖(1 - V_k(η))⁻¹‖` over passive `‖η‖_∞ ≤ M` by a compactness
argument, so the bound `Λ(M)` is not explicit. The qualitative uniqueness behind it has three steps:
energy (a homogeneous solution in a passive medium has zero far field), Rellich (zero far field ⇒
zero field outside the scatterer) and unique continuation. This file makes the FIRST step
quantitative: if `u - V_k(η) u = g` is small, the far field of `u` is small, uniformly on `S²`,
with explicit constants.

## Main results

* `farField_energy_identity`: for EVERY `u ∈ L^∞(X)` (no equation assumed), `k > 0`, with
  `g = u - V_k(η) u`,
  `∫_{S²} |A_∞|² = k (Im ∫_X conj(g) η u - ∫_X (Im η) |u|²)`
  (the optical theorem with a residual; `homogeneous_energy_identity` is the case `g = 0`).
* `integral_farField_sq_le_of_passive`: passive `η` ⇒ `∫_{S²} |A_∞|² ≤ k ‖g‖_∞ ∫_X |η u|`.
* `norm_farFieldAmplitude3D_sub_le`: `A_∞` is Lipschitz on directions,
  `|A_∞(ω) - A_∞(ω')| ≤ (k²/4π) |k| R |ω - ω'| ∫_X |η u|`.
* `toSphere_cap_ge`: a cap `{ω : |ω - ω₀| < r}`, `0 < r ≤ 1`, has surface measure `≥ π r³ / 16`
  (the cone over it contains the ball of radius `r/4` around `ω₀/2`).
* `sq_le_or_pow_five_le_of_lipschitz`: a function on `S²` with Lipschitz constant `Lip` and
  `∫ |F|² ≤ I` satisfies `|F(ω₀)|² ≤ 64 I / π` or `|F(ω₀)|⁵ ≤ 512 Lip³ I / π`.
* **`norm_farFieldAmplitude3D_le_of_passive`**: passive `η`, `‖η‖ ≤ B`, `X ⊆ closedBall 0 R`: for
  every unit `ω`, `|A_∞(ω)|² ≤ 64 I/π` or `|A_∞(ω)|⁵ ≤ 512 Lip³ I/π`, with
  `I = k ‖g‖_∞ ∫_X |η u|` and `Lip = (k²/4π) k R ∫_X |η u|`; in particular `|A_∞(ω)| → 0` as
  `‖g‖_∞ → 0` at a fixed power rate.

## Not in this file

Steps 2 and 3 (quantitative Rellich from the near-field bounds of `HelmholtzVolumeGradientBound`,
and Hähner's torus estimate with a right-hand side) and the assembly into an explicit `Λ(M)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set FourierTransform Metric
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace Pointwise

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
open MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND
open MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND

namespace MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D

/-! ## Section 1: the optical theorem with a residual -/

section Energy

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ}

/-- **Optical theorem with a residual:** for EVERY `k > 0`, EVERY complex `η ∈ SupportedL2 X hX`
and EVERY `u ∈ L^∞(X)`, with `g = u - V_k(η) u`,
`∫_{S²} |A_∞|² = k (Im ∫_X conj(g) η u - ∫_X (Im η) |u|²)`. -/
theorem farField_energy_identity {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X) :
    (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
        ∂((volume : Measure R3).toSphere)) =
      k * ((∫ y in X, starRingEnd ℂ (((u - helmholtzVolumeBilin k hX hR hXsub η u : LInfR3 X) :
          R3 → ℂ) y) * ((η : L2R 3) y * u y)).im -
        ∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) := by
  set S : ℝ := ∫ ω : Metric.sphere (0 : R3) 1,
    ‖𝓕 (scatteredSourceFun 0 0 η u) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2
      ∂((volume : Measure R3).toSphere) with hS
  set V := helmholtzVolumeBilin k hX hR hXsub η u with hV
  have hLHS := (Complex.continuous_im.tendsto _).comp
    (tendsto_damped_radiation_pairing (hX := hX) k hR hXsub η u)
  have hRHS := (tendsto_lorentzian_fourier_sq_limit hk
    (integrable_and_memLp_scatteredSourceFun_zero hXsub η u).1).const_mul (k ^ 2) |>.neg
  have hEq : (fun γ : ℝ => -(k ^ 2 * ∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ *
      ‖𝓕 (scatteredSourceFun 0 0 η u) ξ‖ ^ 2)) =ᶠ[𝓝[>] 0]
      (Complex.im ∘ fun γ : ℝ => ∫ y in X, starRingEnd ℂ (dampedAbsorptionVolumeRaw k γ k η u y) *
        ((η : L2R 3) y * u y)) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact (damped_radiation_pairing_im hk hγ hR hXsub η u).2.symm
  have hpair : (∫ y in X, starRingEnd ℂ ((V : R3 → ℂ) y) * ((η : L2R 3) y * u y)).im =
      -(k ^ 2 * (k / (16 * Real.pi ^ 2) * S)) :=
    tendsto_nhds_unique hLHS (hRHS.congr' hEq)
  -- split `conj(V u) = conj(u) - conj(u - V u)`
  have hsplit : (∫ y in X, starRingEnd ℂ ((V : R3 → ℂ) y) * ((η : L2R 3) y * u y)) =
      (∫ y in X, starRingEnd ℂ (u y) * ((η : L2R 3) y * u y)) -
        ∫ y in X, starRingEnd ℂ (((u - V : LInfR3 X) : R3 → ℂ) y) * ((η : L2R 3) y * u y) := by
    rw [← integral_sub (integrable_conj_mul_eta_mul hXsub η u u)
      (integrable_conj_mul_eta_mul hXsub η u (u - V))]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u V] with y hy
    rw [hy, Pi.sub_apply, map_sub]; ring
  rw [hsplit, Complex.sub_im, im_integral_conj_mul_eta_mul_self hXsub η u] at hpair
  have hpt : ∀ ω : Metric.sphere (0 : R3) 1,
      ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2 =
        (k ^ 4 / (16 * Real.pi ^ 2)) *
          ‖𝓕 (scatteredSourceFun 0 0 η u) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 := fun ω => by
    rw [farFieldAmplitude3D_eq_fourier_zero k (ω : R3) η u, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    congr 1; ring
  simp_rw [hpt]
  rw [integral_const_mul, ← hS]
  have hk0 : k ≠ 0 := hk.ne'
  have hS' : S = -(16 * Real.pi ^ 2 / k ^ 3) *
      ((∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) -
        (∫ y in X, starRingEnd ℂ (((u - V : LInfR3 X) : R3 → ℂ) y) *
          ((η : L2R 3) y * u y)).im) := by
    rw [hpair]; field_simp
  rw [hS']
  field_simp
  ring

/-- **Passive media: small residual, small far field (in `L²(S²)`).** For `0 ≤ Im η` a.e. on `X`,
`∫_{S²} |A_∞|² ≤ k ‖u - V_k(η) u‖_∞ ∫_X |η u|`. -/
theorem integral_farField_sq_le_of_passive {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    (u : LInfR3 X) :
    (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
        ∂((volume : Measure R3).toSphere)) ≤
      k * (‖u - helmholtzVolumeBilin k hX hR hXsub η u‖ * ∫ y in X, ‖(η : L2R 3) y * u y‖) := by
  rw [farField_energy_identity hX hk hR hXsub η u]
  set g := u - helmholtzVolumeBilin k hX hR hXsub η u
  have habs_nn : 0 ≤ ∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hpassive] with y hy
    exact mul_nonneg hy (sq_nonneg _)
  have hbound := norm_integral_conj_mul_eta_mul_sub_le hXsub η u g 0
  have hzero : (∫ y in X, starRingEnd ℂ (((0 : LInfR3 X) : R3 → ℂ) y) * ((η : L2R 3) y * u y)) =
      0 := by
    rw [← integral_zero R3 ℂ]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ ∞ ((volume : Measure R3).restrict X)] with y hy
    rw [hy]; simp
  rw [hzero, sub_zero, sub_zero] at hbound
  have him := (Complex.abs_im_le_norm
    (∫ y in X, starRingEnd ℂ ((g : R3 → ℂ) y) * ((η : L2R 3) y * u y))).trans hbound
  have := (le_abs_self _).trans him
  nlinarith [hk.le]

end Energy

/-! ## Section 2: the far field is Lipschitz in the direction -/

section Lipschitz

variable {X : Set R3} {hX : MeasurableSet X} {R : ℝ}

/-- **Lipschitz bound for the far field in the direction:** for `X ⊆ closedBall 0 R` (with
`0 ≤ R`) and all `ω, ω'`,
`|A_∞(ω) - A_∞(ω')| ≤ (k²/4π) (|k| R |ω - ω'|) ∫_X |η u|`. -/
theorem norm_farFieldAmplitude3D_sub_le (hX' : MeasurableSet X) (k : ℝ)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    (ω ω' : R3) :
    ‖farFieldAmplitude3D k η u ω - farFieldAmplitude3D k η u ω'‖ ≤
      k ^ 2 / (4 * Real.pi) * (|k| * R * ‖ω - ω'‖ * ∫ y in X, ‖(η : L2R 3) y * u y‖) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ := (integrable_eta_mul_u_X hXfin η u).1
  set E : R3 → R3 → ℂ := fun w y => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, w⟫ : ℂ)))
  have hEnorm : ∀ w y, ‖E w y‖ = 1 := fun w y => by
    simp only [E]
    rw [Complex.norm_exp]
    simp
  have hEcont : ∀ w, Continuous (E w) := fun w => by
    simp only [E]; fun_prop
  have hint : ∀ w, Integrable (fun y => E w y * ((η : L2R 3) y * u y))
      ((volume : Measure R3).restrict X) := fun w => by
    refine (hρ.norm.const_mul 1).mono' ((hEcont w).aestronglyMeasurable.mul
      hρ.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, hEnorm]
  have hdiff : farFieldAmplitude3D k η u ω - farFieldAmplitude3D k η u ω' =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ y in X, (E ω y - E ω' y) * ((η : L2R 3) y * u y) := by
    unfold farFieldAmplitude3D
    rw [← mul_sub, ← integral_sub (hint ω) (hint ω')]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [E]; ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ ?_ ?_)
  · refine ((hint ω).sub (hint ω')).norm.congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, sub_mul]
  · exact hρ.norm.const_mul _
  · filter_upwards [ae_restrict_mem hX'] with y hy
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    -- `|e^{-ika} - e^{-ikb}| = |e^{ik(a-b)} - 1| ≤ |k| |a - b|`
    have hfac : E ω y - E ω' y = E ω' y * (Complex.exp (Complex.I *
        ((-(k * (⟪y, ω⟫ - ⟪y, ω'⟫)) : ℝ) : ℂ)) - 1) := by
      simp only [E]
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [hfac, norm_mul, hEnorm, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_mul, ← inner_sub_right]
    have hy' : ‖y‖ ≤ R := by simpa using hXsub hy
    have hin : |⟪y, ω - ω'⟫| ≤ R * ‖ω - ω'‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy' (norm_nonneg _))
    calc |k| * |⟪y, ω - ω'⟫| ≤ |k| * (R * ‖ω - ω'‖) :=
          mul_le_mul_of_nonneg_left hin (abs_nonneg k)
      _ = |k| * R * ‖ω - ω'‖ := by ring

end Lipschitz

/-! ## Section 3: caps on the unit sphere and sup bounds from `L²` bounds -/

section Caps

/-- A point `x` with `|x - ω₀/2| < r/4`, `|ω₀| = 1`, `0 < r ≤ 1`, has `0 < |x| < 1` and
`|x/|x| - ω₀| < r`. -/
theorem mem_cone_of_mem_ball {ω₀ x : R3} (hω₀ : ‖ω₀‖ = 1) {r : ℝ} (hr1 : r ≤ 1)
    (hx : ‖x - (1 / 2 : ℝ) • ω₀‖ < r / 4) :
    0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖‖x‖⁻¹ • x - ω₀‖ < r := by
  have hn : |‖x‖ - 1 / 2| < r / 4 := by
    have h1 := abs_norm_sub_norm_le x ((1 / 2 : ℝ) • ω₀)
    rw [norm_smul, hω₀, Real.norm_of_nonneg (by norm_num), mul_one] at h1
    exact h1.trans_lt hx
  rw [abs_lt] at hn
  have hpos : 0 < ‖x‖ := by linarith
  refine ⟨hpos, by linarith, ?_⟩
  -- `x/|x| - ω₀ = (x/|x| - 2x) + (2x - ω₀)`
  have hsplit : ‖x‖⁻¹ • x - ω₀ = (‖x‖⁻¹ - 2) • x + (2 : ℝ) • (x - (1 / 2 : ℝ) • ω₀) := by
    rw [sub_smul, smul_sub, smul_smul]; norm_num
  rw [hsplit]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 : |‖x‖⁻¹ - 2| * ‖x‖ = |1 - 2 * ‖x‖| := by
    rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos]
    congr 1; field_simp
  rw [h1]
  have h2 : |1 - 2 * ‖x‖| < r / 2 := by rw [abs_lt]; constructor <;> linarith
  linarith

/-- The cap `{ω ∈ S² : |ω - ω₀| < r}`. -/
def cap (ω₀ : R3) (r : ℝ) : Set (Metric.sphere (0 : R3) 1) := {ω | ‖(ω : R3) - ω₀‖ < r}

theorem measurableSet_cap (ω₀ : R3) (r : ℝ) : MeasurableSet (cap ω₀ r) :=
  (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet

/-- **Caps have surface measure at least `π r³/16`** (for `0 < r ≤ 1`). -/
theorem toSphere_cap_ge {ω₀ : R3} (hω₀ : ‖ω₀‖ = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (Real.pi * r ^ 3 / 16) ≤ (volume : Measure R3).toSphere (cap ω₀ r) := by
  rw [Measure.toSphere_apply' _ (measurableSet_cap ω₀ r)]
  have hsub : Metric.ball ((1 / 2 : ℝ) • ω₀) (r / 4) ⊆
      Ioo (0 : ℝ) 1 • ((↑) '' cap ω₀ r : Set R3) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    obtain ⟨h0, h1, hcap⟩ := mem_cone_of_mem_ball hω₀ hr1 hx
    refine ⟨‖x‖, ⟨h0, h1⟩, ‖x‖⁻¹ • x, ⟨⟨‖x‖⁻¹ • x, ?_⟩, hcap, rfl⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · change ‖x‖ • ‖x‖⁻¹ • x = x
      rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  have hvol := volume_ball_R3 ((1 / 2 : ℝ) • ω₀) (by positivity : (0 : ℝ) ≤ r / 4)
  have hdim : ((Module.finrank ℝ R3 : ℕ) : ℝ≥0∞) = 3 := by simp
  rw [hdim]
  calc ENNReal.ofReal (Real.pi * r ^ 3 / 16)
      = 3 * ENNReal.ofReal (4 * Real.pi / 3 * (r / 4) ^ 3) := by
        rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    _ = 3 * volume (Metric.ball ((1 / 2 : ℝ) • ω₀) (r / 4)) := by rw [hvol]
    _ ≤ 3 * volume (Ioo (0 : ℝ) 1 • ((↑) '' cap ω₀ r : Set R3)) := by
        gcongr

/-- **Sup bound from an `L²` bound and a Lipschitz bound on `S²`:** if `F` is continuous,
`|F ω - F ω'| ≤ Lip |ω - ω'|` (`Lip > 0`) and `∫_{S²} |F|² ≤ I`, then for every unit `ω₀`,
`|F ω₀|² ≤ 64 I / π` or `|F ω₀|⁵ ≤ 512 Lip³ I / π`. -/
theorem sq_le_or_pow_five_le_of_lipschitz {F : R3 → ℂ} (hF : Continuous F) {Lip I : ℝ}
    (hLip : 0 < Lip) (hFL : ∀ ω ω' : R3, ‖F ω - F ω'‖ ≤ Lip * ‖ω - ω'‖)
    (hI : (∫ ω : Metric.sphere (0 : R3) 1, ‖F (ω : R3)‖ ^ 2
        ∂((volume : Measure R3).toSphere)) ≤ I)
    {ω₀ : R3} (hω₀ : ‖ω₀‖ = 1) :
    ‖F ω₀‖ ^ 2 ≤ 64 * I / Real.pi ∨ ‖F ω₀‖ ^ 5 ≤ 512 * Lip ^ 3 * I / Real.pi := by
  set m := ‖F ω₀‖ with hm
  rcases (norm_nonneg (F ω₀)).eq_or_lt with h0 | hmpos
  · -- `m = 0`: the first alternative holds since `I ≥ 0`
    left
    have hI0 : 0 ≤ I := (integral_nonneg fun _ => sq_nonneg _).trans hI
    rw [hm, ← h0, zero_pow two_ne_zero]
    exact div_nonneg (by linarith) Real.pi_pos.le
  set r := min 1 (m / (2 * Lip)) with hr
  have hrpos : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrm : Lip * r ≤ m / 2 := by
    have := min_le_right 1 (m / (2 * Lip))
    calc Lip * r ≤ Lip * (m / (2 * Lip)) := mul_le_mul_of_nonneg_left this hLip.le
      _ = m / 2 := by field_simp
  -- on the cap, `|F| ≥ m/2`
  have hcap : ∀ ω ∈ cap ω₀ r, (m / 2) ^ 2 ≤ ‖F (ω : R3)‖ ^ 2 := fun ω hω => by
    have h1 := hFL ω₀ ω
    have h2 : ‖F ω₀‖ - ‖F (ω : R3)‖ ≤ ‖F ω₀ - F ω‖ := norm_sub_norm_le _ _
    have h3 : ‖ω₀ - (ω : R3)‖ < r := by rw [norm_sub_rev]; exact hω
    have h4 : Lip * ‖ω₀ - (ω : R3)‖ ≤ Lip * r := mul_le_mul_of_nonneg_left h3.le hLip.le
    have h5 : m / 2 ≤ ‖F (ω : R3)‖ := by linarith
    exact pow_le_pow_left₀ (by positivity) h5 2
  set σ : Measure (Metric.sphere (0 : R3) 1) := (volume : Measure R3).toSphere
  have hcont : Continuous (fun ω : Metric.sphere (0 : R3) 1 => ‖F (ω : R3)‖ ^ 2) :=
    (hF.comp continuous_subtype_val).norm.pow 2
  have hint : Integrable (fun ω : Metric.sphere (0 : R3) 1 => ‖F (ω : R3)‖ ^ 2) σ := by
    -- bounded on the compact sphere
    obtain ⟨C, hC⟩ := (isCompact_univ (X := Metric.sphere (0 : R3) 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    exact (integrable_const C).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun ω => hC ω (mem_univ _))
  have hlow : (m / 2) ^ 2 * (Real.pi * r ^ 3 / 16) ≤
      ∫ ω : Metric.sphere (0 : R3) 1, ‖F (ω : R3)‖ ^ 2 ∂σ := by
    have hset : (m / 2) ^ 2 * σ.real (cap ω₀ r) ≤ ∫ ω in cap ω₀ r, ‖F (ω : R3)‖ ^ 2 ∂σ := by
      have := setIntegral_ge_of_const_le (measurableSet_cap ω₀ r)
        (measure_ne_top σ _) hcap hint.integrableOn
      rw [smul_eq_mul] at this
      linarith
    have hmeas : Real.pi * r ^ 3 / 16 ≤ σ.real (cap ω₀ r) := by
      have h := toSphere_cap_ge hω₀ hrpos hr1
      rw [measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top σ _)).mp h
    calc (m / 2) ^ 2 * (Real.pi * r ^ 3 / 16) ≤ (m / 2) ^ 2 * σ.real (cap ω₀ r) :=
          mul_le_mul_of_nonneg_left hmeas (by positivity)
      _ ≤ _ := hset
      _ ≤ _ := setIntegral_le_integral hint (Eventually.of_forall fun _ => sq_nonneg _)
  have hmain : Real.pi * m ^ 2 * r ^ 3 ≤ 64 * I := by nlinarith [hlow, hI]
  rcases le_total 1 (m / (2 * Lip)) with hcase | hcase
  · left
    have hr' : r = 1 := min_eq_left hcase
    rw [hr', one_pow, mul_one] at hmain
    rw [le_div_iff₀ Real.pi_pos]; linarith
  · right
    have hr' : r = m / (2 * Lip) := min_eq_right hcase
    rw [hr'] at hmain
    have hL3 : 0 < Lip ^ 3 := by positivity
    rw [le_div_iff₀ Real.pi_pos]
    have : Real.pi * m ^ 2 * (m / (2 * Lip)) ^ 3 * (8 * Lip ^ 3) = Real.pi * m ^ 5 := by
      field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_right hmain (by positivity : (0 : ℝ) ≤ 8 * Lip ^ 3)]

end Caps

/-! ## Section 4: the headline — pointwise far-field bound from the residual -/

section Headline

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ}

/-- The Lipschitz constant of `A_∞` used below: `(k²/4π) k R ∫_X |η u|`. -/
def farFieldLip (k R : ℝ) (S : ℝ) : ℝ := k ^ 2 / (4 * Real.pi) * (k * R * S)

/-- The real-variable core of the headline. -/
theorem pointwise_bound_aux {A : R3 → ℂ} {k R S G : ℝ} (hk : 0 < k) (hR : 0 < R) (hS0 : 0 ≤ S)
    (hG0 : 0 ≤ G)
    (hcont : Continuous A)
    (hLip0 : ∀ ω ω' : R3, ‖A ω - A ω'‖ ≤ k ^ 2 / (4 * Real.pi) * (|k| * R * ‖ω - ω'‖ * S))
    (hI : (∫ ω : Metric.sphere (0 : R3) 1, ‖A (ω : R3)‖ ^ 2
        ∂((volume : Measure R3).toSphere)) ≤ k * (G * S))
    (hzero : S = 0 → ∀ ω, A ω = 0) {ω : R3} (hω : ‖ω‖ = 1) :
    ‖A ω‖ ^ 2 ≤ 64 * (k * (G * S)) / Real.pi ∨
      ‖A ω‖ ^ 5 ≤ 512 * farFieldLip k R S ^ 3 * (k * (G * S)) / Real.pi := by
  have hLipF : ∀ ω ω' : R3, ‖A ω - A ω'‖ ≤ farFieldLip k R S * ‖ω - ω'‖ := fun ω ω' => by
    refine (hLip0 ω ω').trans_eq ?_
    unfold farFieldLip; rw [abs_of_pos hk]; ring
  rcases hS0.eq_or_lt with hS00 | hSpos
  · left
    rw [hzero hS00.symm ω, norm_zero, zero_pow two_ne_zero]
    exact div_nonneg (by positivity) Real.pi_pos.le
  · have hLpos : 0 < farFieldLip k R S := by unfold farFieldLip; positivity
    exact sq_le_or_pow_five_le_of_lipschitz hcont hLpos hLipF hI hω

/-- **Quantitative energy step (rung E1):** for `k > 0`, `X ⊆ closedBall 0 R`, passive `η` and
EVERY `u ∈ L^∞(X)`, with `g = u - V_k(η) u`, `S = ∫_X |η u|` and `I = k ‖g‖_∞ S`: for every unit
`ω`, `|A_∞(ω)|² ≤ 64 I/π` or `|A_∞(ω)|⁵ ≤ 512 Lip³ I/π`, `Lip = farFieldLip k R S`
(when `S = 0` the far field vanishes). -/
theorem norm_farFieldAmplitude3D_le_of_passive {k : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    (u : LInfR3 X) {ω : R3} (hω : ‖ω‖ = 1) :
    ‖farFieldAmplitude3D k η u ω‖ ^ 2 ≤
        64 * (k * (‖u - helmholtzVolumeBilin k hX hR hXsub η u‖ *
          ∫ y in X, ‖(η : L2R 3) y * u y‖)) / Real.pi ∨
      ‖farFieldAmplitude3D k η u ω‖ ^ 5 ≤
        512 * farFieldLip k R (∫ y in X, ‖(η : L2R 3) y * u y‖) ^ 3 *
          (k * (‖u - helmholtzVolumeBilin k hX hR hXsub η u‖ *
            ∫ y in X, ‖(η : L2R 3) y * u y‖)) / Real.pi := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ := (integrable_eta_mul_u_X hXfin η u).1
  refine pointwise_bound_aux hk hR (integral_nonneg fun _ => norm_nonneg _) (norm_nonneg _)
    (continuous_farFieldAmplitude3D k hXsub η u)
    (fun ω ω' => norm_farFieldAmplitude3D_sub_le hX k hXsub η u ω ω')
    (integral_farField_sq_le_of_passive hX hk hR hXsub η hpassive u) (fun hS0 _ => ?_) hω
  have hz : (fun y => (η : L2R 3) y * u y) =ᵐ[(volume : Measure R3).restrict X] 0 := by
    have h := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hρ.norm).mp hS0
    filter_upwards [h] with y hy
    exact norm_eq_zero.mp hy
  unfold farFieldAmplitude3D
  rw [integral_congr_ae (g := fun _ => (0 : ℂ)) ?_, integral_zero, mul_zero]
  filter_upwards [hz] with y hy
  rw [hy, Pi.zero_apply, mul_zero]

end Headline

end MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D
