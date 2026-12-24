/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D

/-!
# AH80 rung 7a: products of spherical CGO solutions are complete (ℝ³)

On the annulus `A = {r₁ ≤ ‖x - p‖ ≤ r₂}` (`sphAnnulus p r₁ r₂`), call `u ∈ L²(A)` a weak solution
of `(-Δ + q) u = 0` (`IsSphWeakSol`) when `∫_A u (-Δχ + qχ) = 0` for every `C²` test function
`χ` compactly supported in the open annulus. Then:

* **`sph_eq_zero_of_products_orthogonal`**: for bounded potentials `q₁, q₂` and a bounded `Q`,
  if `∫_A Q u₁ u₂ = 0` for all weak solutions `u₁` of `q₁` and `u₂` of `q₂`, then `Q = 0` a.e.
  on `A`.
* **`sph_eq_of_products_orthogonal`**: with `Q = q₁ - q₂`, `q₁ = q₂` a.e. on `A`.

Route: for `ξ ∈ ℝ³` take orthonormal `e, w ⊥ ξ` (`exists_orthonormal_perp`) and the rung 6 CGO
solutions `u₁ = e^{τ(ψ_e+iψ_w)} (sphAmp p b_ξ + r₁)` (`b_ξ(y) = e^{i⟨y,ξ⟩}`) and
`u₂ = e^{-τ(ψ_e+iψ_w)} (sphAmp p 1 + r₂)` (rung 6 with `-e, -w`). The exponentials cancel
(`sphExp_mul_neg`), the remainders are `O(1/τ)` in `L²(A)`, so
`∫_A Q ‖x - p‖⁻² e^{i⟨Kx, ξ⟩} dx = 0` (`integral_Q_kAmp_sq_planeWave`). The Kelvin change of
variables (`integral_kelvin_complex`) turns this into the vanishing of the Fourier transform of
`h(y) = ‖y - p‖⁻⁴ (1_A Q)(K y)`, so `h = 0` a.e. (`ae_eq_zero_of_fourier_eq_zero`) and `Q = 0`
a.e. on `A`.

Not here: the partial-data wiring (Kelvin-reflected CGOs on a domain with a spherical
inaccessible part).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalKelvinCGOUniqueness3D

open MeasureTheory Filter Topology Real Laplacian
open scoped RealInnerProductSpace FourierTransform
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
open MathlibExt.Analysis.Scattering.SphericalKelvinNonStationaryPhase3D
open MathlibExt.Analysis.Scattering.SphericalKelvinLCW3D
open MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D
  (kelvin_one_eq_inversion norm_kelvin_one kAmp_kelvin_one abs_det_inversion_fderiv
    integral_kelvin sphCarlemanConst sphCarlemanConst_nonneg ae_ne)
open MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann (e3)

/-! ## Section 1 — Helpers -/

/-- Weak solutions of `(-Δ + q) u = 0` in `L²` of the annulus, tested against `C²` functions
compactly supported in the open annulus. -/
def IsSphWeakSol (p : R3) (r₁ r₂ : ℝ) (q u : R3 → ℂ) : Prop :=
  MemLp u 2 (volume.restrict (sphAnnulus p r₁ r₂)) ∧
    ∀ χ : R3 → ℂ, ContDiff ℝ 2 χ → HasCompactSupport χ → tsupport χ ⊆ sphAnnulusOpen p r₁ r₂ →
      ∫ x in sphAnnulus p r₁ r₂, u x * (-laplacian χ x + q x * χ x) = 0

lemma sphPhase_neg (p e w x : R3) : sphPhase p (-e) (-w) x = -sphPhase p e w x := by
  simp only [sphPhase, kelvinLinWeight_neg]; push_cast; ring

lemma sphExp_mul_neg (p e w : R3) (τ : ℝ) (x : R3) :
    sphExp p e w τ x * sphExp p (-e) (-w) τ x = 1 := by
  rw [sphExp, sphExp, sphPhase_neg, ← Complex.exp_add]
  rw [show (τ : ℂ) * sphPhase p e w x + (τ : ℂ) * -sphPhase p e w x = 0 by ring, Complex.exp_zero]

/-- Change of variables through the unit inversion at `p`, complex-valued. -/
theorem integral_kelvin_complex (p : R3) (g : R3 → ℂ) :
    ∫ x, g x = ∫ y, ((‖y - p‖ ^ 6)⁻¹ : ℝ) • g (kelvin p 1 y) := by
  set inv := EuclideanGeometry.inversion p (1 : ℝ)
  set D : R3 → R3 →L[ℝ] R3 := fun x =>
    (1 / dist x p) ^ 2 • ((ℝ ∙ (x - p))ᗮ.reflection : R3 →L[ℝ] R3)
  have hD : ∀ x ∈ ({p}ᶜ : Set R3), HasFDerivWithinAt inv (D x) {p}ᶜ x := fun x hx =>
    (EuclideanGeometry.hasFDerivAt_inversion (R := (1 : ℝ)) hx).hasFDerivWithinAt
  have hinj : Set.InjOn inv {p}ᶜ :=
    (EuclideanGeometry.inversion_involutive p one_ne_zero).injective.injOn
  have hcompl : ∀ f : R3 → ℂ, ∫ x in ({p}ᶜ : Set R3), f x = ∫ x, f x := fun f => by
    have h : ({p}ᶜ : Set R3) =ᵐ[volume] (Set.univ : Set R3) :=
      ae_eq_univ.2 (by rw [compl_compl]; exact measure_singleton p)
    rw [setIntegral_congr_set h, setIntegral_univ]
  rw [← hcompl, ← inversion_image_compl p,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_singleton p).compl
      hD hinj, ← hcompl]
  refine setIntegral_congr_fun (measurableSet_singleton p).compl fun y hy => ?_
  simp only [D, kelvin_one_eq_inversion, inv]
  rw [abs_det_inversion_fderiv hy]

/-- An orthonormal pair orthogonal to a given vector of `ℝ³`. -/
lemma exists_orthonormal_perp (ξ : R3) :
    ∃ e w : R3, ‖e‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪e, w⟫ = 0 ∧ ⟪ξ, e⟫ = 0 ∧ ⟪ξ, w⟫ = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    exact ⟨e3 0, e3 1, e3.orthonormal.1 0, e3.orthonormal.1 1, e3.orthonormal.2 (by decide),
      by simp, by simp⟩
  · have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨by simp⟩
    have hK : Module.finrank ℝ (ℝ ∙ ξ)ᗮ = 2 := Submodule.finrank_orthogonal_span_singleton hξ
    let b := (stdOrthonormalBasis ℝ (ℝ ∙ ξ)ᗮ).reindex (finCongr hK)
    refine ⟨b 0, b 1, ?_, ?_, ?_, ?_, ?_⟩
    · exact b.orthonormal.1 0
    · exact b.orthonormal.1 1
    · rw [← Submodule.coe_inner]; exact b.orthonormal.2 (by decide)
    · exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b 0).2
    · exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b 1).2

/-- Fourier uniqueness on `L¹ ∩ L²(ℝ³)`. -/
lemma ae_eq_zero_of_fourier_eq_zero {h : R3 → ℂ} (h1 : Integrable h) (h2 : MemLp h 2)
    (h0 : ∀ ζ, 𝓕 h ζ = 0) : h =ᵐ[volume] 0 := by
  have hLp : (𝓕 (h2.toLp h) : Lp ℂ 2 (volume : Measure R3)) = 0 := by
    apply Lp.ext
    filter_upwards [FourierPlancherelL1L2.fourier_toLp_ae_eq h1 h2,
      Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with ζ e1 e2
    rw [e2, e1, h0 ζ]; rfl
  have hz : h2.toLp h = 0 :=
    (Lp.fourierTransformₗᵢ R3 ℂ).injective (by rw [map_zero]; exact hLp)
  filter_upwards [h2.coeFn_toLp, Lp.ext_iff.mp hz, Lp.coeFn_zero ℂ 2 (volume : Measure R3)]
    with x hx1 hx2 hx3
  rw [← hx1, hx2, hx3]

lemma sqrt_le_of_le_four_mul {X K Y τ : ℝ} (hτ : 0 < τ) (hK : 0 ≤ K) (hY : 0 ≤ Y)
    (h : X ≤ (4 * K / τ ^ 2) * Y) : Real.sqrt X ≤ (2 * Real.sqrt K / τ) * Real.sqrt Y := by
  rw [Real.sqrt_le_left (by positivity)]
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hK, Real.sq_sqrt hY]
  ring

lemma kelvin_one_self (p : R3) : kelvin p 1 p = p := by simp [kelvin]

lemma memLp_sphAmp {p : R3} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) {b : R3 → ℂ} (hb : Continuous b) :
    MemLp (sphAmp p b) 2 (volume.restrict (sphAnnulus p r₁ r₂)) := by
  obtain ⟨Cb, hCb⟩ := (isCompact_closedBall p (1 / r₁)).exists_bound_of_continuousOn
    hb.continuousOn
  refine MemLp.of_bound (measurable_sphAmp p hb).aestronglyMeasurable (1 / r₁ * Cb) ?_
  refine (ae_restrict_iff' (measurableSet_sphAnnulus p r₁ r₂)).2
    (Filter.Eventually.of_forall fun x hx => ?_)
  have hk0 : 0 ≤ kAmp p x := inv_nonneg.2 (norm_nonneg _)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb p (Metric.mem_closedBall_self (by positivity)))
  rw [sphAmp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0]
  exact mul_le_mul (kAmp_le hr₁ hx.1) (hCb _ (kelvin_mem_closedBall hr₁ hx.1)) (norm_nonneg _)
    (by positivity)

/-- The rung 6 CGO solutions are weak solutions in the sense of `IsSphWeakSol`. -/
lemma isSphWeakSol_cgo {p e w : R3} (he : ‖e‖ = 1) {r₁ r₂ τ : ℝ} (hr₁ : 0 < r₁) (hτ : 0 ≤ τ)
    {q b r : R3 → ℂ} (hb : Continuous b) (hr : MemLp r 2 (volume.restrict (sphAnnulus p r₁ r₂)))
    (heq : ∀ χ : R3 → ℂ, ContDiff ℝ 2 χ → HasCompactSupport χ →
      tsupport χ ⊆ sphAnnulusOpen p r₁ r₂ →
      ∫ x in sphAnnulus p r₁ r₂,
        sphExp p e w τ x * (sphAmp p b x + r x) * (-laplacian χ x + q x * χ x) = 0) :
    IsSphWeakSol p r₁ r₂ q (fun x => sphExp p e w τ x * (sphAmp p b x + r x)) := by
  refine ⟨?_, heq⟩
  have hsum := (memLp_sphAmp (r₂ := r₂) hr₁ hb).add hr
  refine hsum.of_le_mul (c := Real.exp (τ * (1 / r₁)))
    ((measurable_sphExp p e w τ).aestronglyMeasurable.mul hsum.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' (measurableSet_sphAnnulus p r₁ r₂)).2
    (Filter.Eventually.of_forall fun x hx => ?_)
  rw [norm_mul, norm_sphExp]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (kelvinLinWeight_le he hr₁ hx.1) hτ)

/-- The plane-wave flat amplitude `b_ξ(y) = e^{i⟨y, ξ⟩}`. -/
def planeWave (ξ : R3) (y : R3) : ℂ := Complex.exp (Complex.I * ((⟪y, ξ⟫ : ℝ) : ℂ))

lemma contDiff_planeWave (ξ : R3) : ContDiff ℝ 2 (planeWave ξ) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const))).cexp

lemma norm_planeWave (ξ y : R3) : ‖planeWave ξ y‖ = 1 := by
  rw [planeWave, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

/-! ## Section 2 — The main term vanishes -/

/-- **Main term.** Orthogonality to all products of weak solutions forces
`∫_A Q ‖x - p‖⁻² e^{i⟨Kx, ξ⟩} dx = 0` for every `ξ`. -/
theorem integral_Q_kAmp_sq_planeWave {p : R3} {r₁ r₂ M MQ : ℝ} (hr₁ : 0 < r₁) (hM : 0 ≤ M)
    (hMQ : 0 ≤ MQ) {q₁ q₂ Q : R3 → ℂ}
    (hq₁ : AEStronglyMeasurable q₁ volume) (hq₂ : AEStronglyMeasurable q₂ volume)
    (hq₁_bd : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q₁ x‖ ≤ M)
    (hq₂_bd : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q₂ x‖ ≤ M)
    (hQ : AEStronglyMeasurable Q (volume.restrict (sphAnnulus p r₁ r₂)))
    (hQ_bd : ∀ x ∈ sphAnnulus p r₁ r₂, ‖Q x‖ ≤ MQ)
    (horth : ∀ u₁ u₂, IsSphWeakSol p r₁ r₂ q₁ u₁ → IsSphWeakSol p r₁ r₂ q₂ u₂ →
      ∫ x in sphAnnulus p r₁ r₂, Q x * u₁ x * u₂ x = 0) (ξ : R3) :
    ∫ x in sphAnnulus p r₁ r₂, Q x * ((kAmp p x ^ 2 : ℝ) : ℂ) * planeWave ξ (kelvin p 1 x) = 0 := by
  set A := sphAnnulus p r₁ r₂ with hA_def
  set μ : Measure R3 := volume.restrict A with hμ_def
  have hA : MeasurableSet A := measurableSet_sphAnnulus p r₁ r₂
  obtain ⟨e, w, he, hw, hew, hξe, hξw⟩ := exists_orthonormal_perp ξ
  have he' : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hw' : ‖-w‖ = 1 := by rw [norm_neg, hw]
  have hew' : ⟪-e, -w⟫ = 0 := by rw [inner_neg_left, inner_neg_right, neg_neg, hew]
  set C := sphCarlemanConst p r₁ r₂ with hC_def
  have hC : 0 ≤ C := sphCarlemanConst_nonneg p r₁ r₂
  set T : ℝ := 3 * Real.sqrt 3 * (‖p‖ + 1 / r₁) + 2 * Real.sqrt C * M + 1 with hT_def
  have hT1 : 1 ≤ T := by have : 0 ≤ 3 * Real.sqrt 3 * (‖p‖ + 1 / r₁) := by positivity
                         have : 0 ≤ 2 * Real.sqrt C * M := by positivity
                         linarith
  -- the amplitudes and the τ-independent quantities
  set a₁ : R3 → ℂ := sphAmp p (planeWave ξ) with ha₁
  set a₂ : R3 → ℂ := sphAmp p (fun _ => 1) with ha₂
  have ha₁m : MemLp a₁ 2 μ := memLp_sphAmp hr₁ (contDiff_planeWave ξ).continuous
  have ha₂m : MemLp a₂ 2 μ := memLp_sphAmp hr₁ continuous_const
  have hQa : ∀ {a : R3 → ℂ}, MemLp a 2 μ → MemLp (fun x => Q x * a x) 2 μ := fun {a} ha =>
    ha.of_le_mul (c := MQ) (hQ.mul ha.aestronglyMeasurable)
      ((ae_restrict_iff' hA).2 (Filter.Eventually.of_forall fun x hx => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hQ_bd x hx) (norm_nonneg _)))
  set S₁ := Real.sqrt (∫ x, ‖Q x * a₁ x‖ ^ 2 ∂μ)
  set S₂ := Real.sqrt (∫ x, ‖Q x * a₂ x‖ ^ 2 ∂μ)
  set N₁ := Real.sqrt (∫ x in A, ‖sphCGOSource p q₁ (planeWave ξ) x‖ ^ 2)
  set N₂ := Real.sqrt (∫ x in A, ‖sphCGOSource p q₂ (fun _ => 1) x‖ ^ 2)
  set K : ℝ := 2 * Real.sqrt C * (S₁ * N₂ + S₂ * N₁) + 4 * C * MQ * N₁ * N₂ with hK_def
  set I : ℂ := ∫ x, Q x * a₁ x * a₂ x ∂μ with hI_def
  have hbound : ∀ τ : ℝ, T ≤ τ → ‖I‖ * τ ≤ K := by
    intro τ hτT
    have hτ0 : 0 < τ := lt_of_lt_of_le (by linarith) hτT
    have hτ1 : 1 ≤ τ := hT1.trans hτT
    have hτ : 3 * Real.sqrt 3 * (‖p‖ + 1 / r₁) ≤ τ := by
      have : 0 ≤ 2 * Real.sqrt C * M := by positivity
      linarith
    have hτq : 4 * C * M ^ 2 ≤ τ ^ 2 := by
      have h2 : 2 * Real.sqrt C * M ≤ τ := by
        have : 0 ≤ 3 * Real.sqrt 3 * (‖p‖ + 1 / r₁) := by positivity
        linarith
      have h3 : (2 * Real.sqrt C * M) ^ 2 ≤ τ ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      calc 4 * C * M ^ 2 = (2 * Real.sqrt C * M) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hC]; ring
        _ ≤ τ ^ 2 := h3
    obtain ⟨ρ₁, hρ₁m, hρ₁b, hρ₁e⟩ := sph_cgo_exists he hw hew hr₁ hM hτ hτq hq₁ hq₁_bd
      (contDiff_planeWave ξ) (fun y => flatTransport_planeWave hξe hξw y)
    obtain ⟨ρ₂, hρ₂m, hρ₂b, hρ₂e⟩ := sph_cgo_exists he' hw' hew' hr₁ hM hτ hτq hq₂ hq₂_bd
      contDiff_const (fun y => flatTransport_const (-e) (-w) 1 y)
    have hu₁ := isSphWeakSol_cgo he hr₁ hτ0.le (contDiff_planeWave ξ).continuous hρ₁m hρ₁e
    have hu₂ := isSphWeakSol_cgo he' hr₁ hτ0.le continuous_const hρ₂m hρ₂e
    have h0 := horth _ _ hu₁ hu₂
    have hpt : ∀ x, Q x * (sphExp p e w τ x * (a₁ x + ρ₁ x)) *
        (sphExp p (-e) (-w) τ x * (a₂ x + ρ₂ x)) =
        Q x * a₁ x * a₂ x + (Q x * a₁ x) * ρ₂ x + (Q x * a₂ x) * ρ₁ x +
          (Q x * ρ₁ x) * ρ₂ x := fun x => by
      have h1 := sphExp_mul_neg p e w τ x
      linear_combination (Q x * (a₁ x + ρ₁ x) * (a₂ x + ρ₂ x)) * h1
    replace h0 : ∫ x, (Q x * a₁ x * a₂ x + (Q x * a₁ x) * ρ₂ x + (Q x * a₂ x) * ρ₁ x +
        (Q x * ρ₁ x) * ρ₂ x) ∂μ = 0 := by
      rw [← h0]; exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hpt x).symm)
    have i0 : Integrable (fun x => Q x * a₁ x * a₂ x) μ := (hQa ha₁m).integrable_mul ha₂m
    have i1 : Integrable (fun x => (Q x * a₁ x) * ρ₂ x) μ := (hQa ha₁m).integrable_mul hρ₂m
    have i2 : Integrable (fun x => (Q x * a₂ x) * ρ₁ x) μ := (hQa ha₂m).integrable_mul hρ₁m
    have i3 : Integrable (fun x => (Q x * ρ₁ x) * ρ₂ x) μ := (hQa hρ₁m).integrable_mul hρ₂m
    have e1 := integral_add ((i0.add i1).add i2) i3
    have e2 := integral_add (i0.add i1) i2
    have e3' := integral_add i0 i1
    simp only [Pi.add_apply] at e1 e2 e3'
    rw [e1, e2, e3'] at h0
    have hI : I = -(∫ x, (Q x * a₁ x) * ρ₂ x ∂μ + ∫ x, (Q x * a₂ x) * ρ₁ x ∂μ +
        ∫ x, (Q x * ρ₁ x) * ρ₂ x ∂μ) := by
      rw [hI_def]; linear_combination h0
    -- remainder sizes
    have hR₁ : Real.sqrt (∫ x, ‖ρ₁ x‖ ^ 2 ∂μ) ≤ (2 * Real.sqrt C / τ) * N₁ :=
      sqrt_le_of_le_four_mul hτ0 hC (integral_nonneg fun _ => sq_nonneg _) hρ₁b
    have hR₂ : Real.sqrt (∫ x, ‖ρ₂ x‖ ^ 2 ∂μ) ≤ (2 * Real.sqrt C / τ) * N₂ :=
      sqrt_le_of_le_four_mul hτ0 hC (integral_nonneg fun _ => sq_nonneg _) hρ₂b
    have hQρ : Real.sqrt (∫ x, ‖Q x * ρ₁ x‖ ^ 2 ∂μ) ≤ MQ * Real.sqrt (∫ x, ‖ρ₁ x‖ ^ 2 ∂μ) := by
      rw [← Real.sqrt_sq hMQ, ← Real.sqrt_mul (sq_nonneg _), ← integral_const_mul]
      refine Real.sqrt_le_sqrt (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (((memLp_two_iff_integrable_sq_norm hρ₁m.aestronglyMeasurable).1 hρ₁m).const_mul _) ?_)
      refine (ae_restrict_iff' hA).2 (Filter.Eventually.of_forall fun x hx => ?_)
      dsimp only
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hQ_bd x hx) 2)
        (sq_nonneg _)
    have hN₁ : 0 ≤ N₁ := Real.sqrt_nonneg _
    have hN₂ : 0 ≤ N₂ := Real.sqrt_nonneg _
    have hS₁ : 0 ≤ S₁ := Real.sqrt_nonneg _
    have hS₂ : 0 ≤ S₂ := Real.sqrt_nonneg _
    have hsC : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
    have b1 := norm_integral_mul_le (hQa ha₁m) hρ₂m
    have b2 := norm_integral_mul_le (hQa ha₂m) hρ₁m
    have b3 := norm_integral_mul_le (hQa hρ₁m) hρ₂m
    have hr1n : 0 ≤ Real.sqrt (∫ x, ‖ρ₁ x‖ ^ 2 ∂μ) := Real.sqrt_nonneg _
    have hr2n : 0 ≤ Real.sqrt (∫ x, ‖ρ₂ x‖ ^ 2 ∂μ) := Real.sqrt_nonneg _
    have t1 : ‖∫ x, (Q x * a₁ x) * ρ₂ x ∂μ‖ * τ ≤ 2 * Real.sqrt C * (S₁ * N₂) := by
      have := mul_le_mul_of_nonneg_left hR₂ hS₁
      have h := (b1.trans this)
      calc ‖∫ x, (Q x * a₁ x) * ρ₂ x ∂μ‖ * τ ≤ S₁ * ((2 * Real.sqrt C / τ) * N₂) * τ :=
            mul_le_mul_of_nonneg_right h hτ0.le
        _ = 2 * Real.sqrt C * (S₁ * N₂) := by field_simp
    have t2 : ‖∫ x, (Q x * a₂ x) * ρ₁ x ∂μ‖ * τ ≤ 2 * Real.sqrt C * (S₂ * N₁) := by
      have := mul_le_mul_of_nonneg_left hR₁ hS₂
      have h := (b2.trans this)
      calc ‖∫ x, (Q x * a₂ x) * ρ₁ x ∂μ‖ * τ ≤ S₂ * ((2 * Real.sqrt C / τ) * N₁) * τ :=
            mul_le_mul_of_nonneg_right h hτ0.le
        _ = 2 * Real.sqrt C * (S₂ * N₁) := by field_simp
    have t3 : ‖∫ x, (Q x * ρ₁ x) * ρ₂ x ∂μ‖ * τ ≤ 4 * C * MQ * N₁ * N₂ := by
      have h4 : Real.sqrt (∫ x, ‖Q x * ρ₁ x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖ρ₂ x‖ ^ 2 ∂μ) ≤
          (MQ * ((2 * Real.sqrt C / τ) * N₁)) * ((2 * Real.sqrt C / τ) * N₂) :=
        mul_le_mul (hQρ.trans (mul_le_mul_of_nonneg_left hR₁ hMQ)) hR₂ hr2n (by positivity)
      have h := b3.trans h4
      calc ‖∫ x, (Q x * ρ₁ x) * ρ₂ x ∂μ‖ * τ ≤
            (MQ * ((2 * Real.sqrt C / τ) * N₁)) * ((2 * Real.sqrt C / τ) * N₂) * τ :=
            mul_le_mul_of_nonneg_right h hτ0.le
        _ = 4 * C * MQ * N₁ * N₂ / τ := by
            field_simp
            rw [Real.sq_sqrt hC]; ring
        _ ≤ 4 * C * MQ * N₁ * N₂ := div_le_self (by positivity) hτ1
    rw [hI, norm_neg]
    calc ‖∫ x, (Q x * a₁ x) * ρ₂ x ∂μ + ∫ x, (Q x * a₂ x) * ρ₁ x ∂μ +
          ∫ x, (Q x * ρ₁ x) * ρ₂ x ∂μ‖ * τ ≤
        (‖∫ x, (Q x * a₁ x) * ρ₂ x ∂μ‖ + ‖∫ x, (Q x * a₂ x) * ρ₁ x ∂μ‖ +
          ‖∫ x, (Q x * ρ₁ x) * ρ₂ x ∂μ‖) * τ :=
          mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
            (add_le_add_left (norm_add_le _ _) _)) hτ0.le
      _ ≤ K := by rw [hK_def, add_mul, add_mul]; linarith [t1, t2, t3]
  have hI0 : I = 0 := by
    by_contra hne
    have hpos : 0 < ‖I‖ := norm_pos_iff.2 hne
    have hK0 : 0 ≤ K := (mul_nonneg (norm_nonneg _) (by linarith)).trans (hbound T le_rfl)
    have hKI : 0 ≤ K / ‖I‖ := by positivity
    have h := hbound (T + K / ‖I‖ + 1) (by linarith)
    have : ‖I‖ * (T + K / ‖I‖ + 1) = ‖I‖ * T + K + ‖I‖ := by field_simp
    nlinarith
  rw [← hI0, hI_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [ha₁, ha₂, sphAmp]
  push_cast; ring

/-! ## Section 3 — Fourier inversion through Kelvin -/

lemma memLp_of_bdd_closedBall {p : R3} {h : R3 → ℂ} (hm : AEStronglyMeasurable h volume)
    {c R : ℝ} (hb : ∀ y, ‖h y‖ ≤ c) (hs : ∀ y, h y ≠ 0 → y ∈ Metric.closedBall p R)
    (q : ENNReal) : MemLp h q volume := by
  have hind : (Metric.closedBall p R).indicator h = h :=
    Set.indicator_eq_self.2 fun y hy => hs y hy
  have hB : MeasurableSet (Metric.closedBall p R) := measurableSet_closedBall
  rw [← hind, memLp_indicator_iff_restrict hB.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall p R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  exact MemLp.of_bound hm.restrict c (Filter.Eventually.of_forall hb)

/-- A bounded function on the annulus whose `‖x - p‖⁻²`-weighted integrals against all
`e^{i⟨Kx, ξ⟩}` vanish is zero a.e. on the annulus. -/
theorem ae_eq_zero_of_kelvin_fourier {p : R3} {r₁ r₂ MQ : ℝ} (hr₁ : 0 < r₁)
    {Q : R3 → ℂ} (hQ : AEStronglyMeasurable Q (volume.restrict (sphAnnulus p r₁ r₂)))
    (hQ_bd : ∀ x ∈ sphAnnulus p r₁ r₂, ‖Q x‖ ≤ MQ)
    (h0 : ∀ ξ : R3, ∫ x in sphAnnulus p r₁ r₂,
      Q x * ((kAmp p x ^ 2 : ℝ) : ℂ) * planeWave ξ (kelvin p 1 x) = 0) :
    ∀ᵐ x ∂(volume.restrict (sphAnnulus p r₁ r₂)), Q x = 0 := by
  set A := sphAnnulus p r₁ r₂ with hA_def
  have hA : MeasurableSet A := measurableSet_sphAnnulus p r₁ r₂
  -- a measurable bounded version of `1_A Q`
  set Qt : R3 → ℂ := fun x => if ‖hQ.mk Q x‖ ≤ MQ then hQ.mk Q x else 0 with hQt
  have hQtm : Measurable Qt := by
    refine Measurable.ite ?_ hQ.stronglyMeasurable_mk.measurable measurable_const
    exact measurableSet_le hQ.stronglyMeasurable_mk.measurable.norm measurable_const
  have hQtQ : Qt =ᵐ[volume.restrict A] Q := by
    filter_upwards [hQ.ae_eq_mk.symm, (ae_restrict_iff' hA).2
      (Filter.Eventually.of_forall hQ_bd)] with x hx hb
    simp [hQt, hx, hb]
  set g : R3 → ℂ := A.indicator Qt with hg
  have hgm : Measurable g := hQtm.indicator hA
  have hg_bd : ∀ x, ‖g x‖ ≤ max MQ 0 := fun x => by
    by_cases hx : x ∈ A
    · rw [hg, Set.indicator_of_mem hx, hQt]
      dsimp only
      split_ifs with h2
      · exact h2.trans (le_max_left _ _)
      · simp
    · rw [hg, Set.indicator_of_notMem hx]; simp
  have hg_supp : ∀ x, g x ≠ 0 → x ∈ A := fun x hx => by
    by_contra h; exact hx (Set.indicator_of_notMem h _)
  -- the pulled-back function
  set h : R3 → ℂ := fun y => ((kAmp p y ^ 4 : ℝ) : ℂ) * g (kelvin p 1 y) with hh
  have hhm : Measurable h :=
    (Complex.measurable_ofReal.comp ((measurable_kAmp p).pow_const 4)).mul
      (hgm.comp (measurable_kelvin p 1))
  have hy_of : ∀ y, g (kelvin p 1 y) ≠ 0 → y ≠ p ∧ 1 / r₂ ≤ ‖y - p‖ ∧ ‖y - p‖ ≤ 1 / r₁ := by
    intro y hy
    have hyA := hg_supp _ hy
    have hyp : y ≠ p := by
      rintro rfl
      have := hyA.1
      rw [kelvin_one_self, sub_self, norm_zero] at this; linarith
    have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ (hyA.1.trans hyA.2)
    have hn : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hyp)
    have k1 := hyA.1; have k2 := hyA.2
    rw [norm_kelvin_one hyp] at k1 k2
    refine ⟨hyp, ?_, ?_⟩
    · rw [one_div]; exact (inv_le_comm₀ hn hr₂).1 k2
    · rw [one_div]; exact (le_inv_comm₀ hr₁ hn).1 k1
  have hh_bd : ∀ y, ‖h y‖ ≤ r₂ ^ 4 * max MQ 0 := by
    intro y
    by_cases hy : g (kelvin p 1 y) = 0
    · simp only [hh, hy, mul_zero, norm_zero]
      have : 0 ≤ max MQ 0 := le_max_right _ _
      have hr₂' : 0 ≤ r₂ ^ 4 := by positivity
      positivity
    · obtain ⟨hyp, h1, -⟩ := hy_of y hy
      have hr₂ : 0 < r₂ := by
        by_contra hr; replace hr := not_lt.1 hr
        have := hg_supp _ hy
        have := this.1.trans this.2; linarith
      have hk0 : 0 ≤ kAmp p y := inv_nonneg.2 (norm_nonneg _)
      rw [hh, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hk0 4)]
      refine mul_le_mul (pow_le_pow_left₀ hk0 ?_ 4) (hg_bd _)
        (norm_nonneg _) (by positivity)
      rw [kAmp]; calc ‖y - p‖⁻¹ ≤ (1 / r₂)⁻¹ := inv_anti₀ (by positivity) h1
        _ = r₂ := by rw [one_div, inv_inv]
  have hh_supp : ∀ y, h y ≠ 0 → y ∈ Metric.closedBall p (1 / r₁) := by
    intro y hy
    have hg0 : g (kelvin p 1 y) ≠ 0 := fun h' => hy (by simp only [hh, h', mul_zero])
    rw [Metric.mem_closedBall, dist_eq_norm]; exact (hy_of y hg0).2.2
  have h1 : Integrable h :=
    memLp_one_iff_integrable.1 (memLp_of_bdd_closedBall hhm.aestronglyMeasurable hh_bd hh_supp 1)
  have h2 : MemLp h 2 := memLp_of_bdd_closedBall hhm.aestronglyMeasurable hh_bd hh_supp 2
  -- the Fourier transform of `h` vanishes
  have hF : ∀ ζ, 𝓕 h ζ = 0 := by
    intro ζ
    have hξ := h0 (-(2 * π) • ζ)
    have hset : ∫ x in A, Q x * ((kAmp p x ^ 2 : ℝ) : ℂ) * planeWave (-(2 * π) • ζ)
        (kelvin p 1 x) = ∫ x, g x * ((kAmp p x ^ 2 : ℝ) : ℂ) *
          planeWave (-(2 * π) • ζ) (kelvin p 1 x) := by
      rw [← integral_indicator hA]
      refine integral_congr_ae ?_
      have : ∀ᵐ x ∂volume, x ∈ A → Q x = Qt x := by
        have := (ae_restrict_iff' hA).1 hQtQ
        filter_upwards [this] with x hx hxA using (hx hxA).symm
      filter_upwards [this] with x hx
      by_cases hxA : x ∈ A
      · simp only [Set.indicator_of_mem hxA, hg, hx hxA]
      · simp only [Set.indicator_of_notMem hxA, hg, zero_mul]
    rw [hset, integral_kelvin_complex p] at hξ
    rw [Real.fourier_eq', ← hξ]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne p] with y hy
    rw [kelvin_kelvin one_ne_zero hy, kAmp_kelvin_one hy, planeWave, hh]
    simp only [kAmp, Complex.real_smul, smul_eq_mul, inner_smul_right]
    have hn : ‖y - p‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
    rw [real_inner_comm]
    push_cast
    field_simp
  have hz := ae_eq_zero_of_fourier_eq_zero h1 h2 hF
  -- so `g ∘ K = 0` a.e., hence `∫ ‖g‖ = 0`
  have hgK : ∀ᵐ y ∂volume, ‖g (kelvin p 1 y)‖ = 0 := by
    filter_upwards [hz, ae_ne p] with y hy hyp
    have hk : ((kAmp p y ^ 4 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, kAmp]
      exact pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hyp)))
    have : h y = 0 := hy
    rw [hh] at this
    rw [(mul_eq_zero.1 this).resolve_left hk, norm_zero]
  have hint : ∫ x, ‖g x‖ = 0 := by
    rw [integral_kelvin p]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hgK] with y hy
    simp [hy]
  have hgint : Integrable g := by
    have hgs : ∀ x, g x ≠ 0 → x ∈ Metric.closedBall p r₂ := fun x hx => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact (hg_supp x hx).2
    exact memLp_one_iff_integrable.1
      (memLp_of_bdd_closedBall hgm.aestronglyMeasurable hg_bd hgs 1)
  have hg0 : g =ᵐ[volume] 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg (g x)) hgint.norm).1 hint
    filter_upwards [this] with x hx
    exact norm_eq_zero.1 hx
  filter_upwards [ae_restrict_of_ae hg0, hQtQ, ae_restrict_mem hA] with x hx hxQ hxA
  rw [← hxQ]
  have : g x = Qt x := Set.indicator_of_mem hxA _
  rw [← this, hx]; rfl

/-! ## Section 4 — Uniqueness -/

/-- **AH80 rung 7a.** Products of weak solutions of `(-Δ + q₁) u = 0` and `(-Δ + q₂) u = 0`
on the spherical annulus are complete: a bounded `Q` orthogonal to all of them vanishes a.e. on
the annulus. -/
theorem sph_eq_zero_of_products_orthogonal {p : R3} {r₁ r₂ M MQ : ℝ} (hr₁ : 0 < r₁)
    (hM : 0 ≤ M) (hMQ : 0 ≤ MQ) {q₁ q₂ Q : R3 → ℂ}
    (hq₁ : AEStronglyMeasurable q₁ volume) (hq₂ : AEStronglyMeasurable q₂ volume)
    (hq₁_bd : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q₁ x‖ ≤ M)
    (hq₂_bd : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q₂ x‖ ≤ M)
    (hQ : AEStronglyMeasurable Q (volume.restrict (sphAnnulus p r₁ r₂)))
    (hQ_bd : ∀ x ∈ sphAnnulus p r₁ r₂, ‖Q x‖ ≤ MQ)
    (horth : ∀ u₁ u₂, IsSphWeakSol p r₁ r₂ q₁ u₁ → IsSphWeakSol p r₁ r₂ q₂ u₂ →
      ∫ x in sphAnnulus p r₁ r₂, Q x * u₁ x * u₂ x = 0) :
    ∀ᵐ x ∂(volume.restrict (sphAnnulus p r₁ r₂)), Q x = 0 :=
  ae_eq_zero_of_kelvin_fourier hr₁ hQ hQ_bd fun ξ =>
    integral_Q_kAmp_sq_planeWave hr₁ hM hMQ hq₁ hq₂ hq₁_bd hq₂_bd hQ hQ_bd horth ξ

/-- **AH80 rung 7a, potential form.** If `∫_A (q₁ - q₂) u₁ u₂ = 0` for all weak solutions
`u₁` of `q₁` and `u₂` of `q₂` on the annulus (the Alessandrini identity for equal data), then
`q₁ = q₂` a.e. on the annulus. -/
theorem sph_eq_of_products_orthogonal {p : R3} {r₁ r₂ M : ℝ} (hr₁ : 0 < r₁) (hM : 0 ≤ M)
    {q₁ q₂ : R3 → ℂ}
    (hq₁ : AEStronglyMeasurable q₁ volume) (hq₂ : AEStronglyMeasurable q₂ volume)
    (hq₁_bd : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q₁ x‖ ≤ M)
    (hq₂_bd : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q₂ x‖ ≤ M)
    (horth : ∀ u₁ u₂, IsSphWeakSol p r₁ r₂ q₁ u₁ → IsSphWeakSol p r₁ r₂ q₂ u₂ →
      ∫ x in sphAnnulus p r₁ r₂, (q₁ x - q₂ x) * u₁ x * u₂ x = 0) :
    q₁ =ᵐ[volume.restrict (sphAnnulus p r₁ r₂)] q₂ := by
  have h := sph_eq_zero_of_products_orthogonal (Q := fun x => q₁ x - q₂ x) (MQ := 2 * M) hr₁ hM
    (by positivity) hq₁ hq₂ hq₁_bd hq₂_bd (hq₁.restrict.sub hq₂.restrict)
    (fun x hx => (norm_sub_le _ _).trans (by linarith [hq₁_bd x hx.1 hx.2, hq₂_bd x hx.1 hx.2]))
    horth
  filter_upwards [h] with x hx
  exact sub_eq_zero.1 hx

end MathlibExt.Analysis.Scattering.SphericalKelvinCGOUniqueness3D
