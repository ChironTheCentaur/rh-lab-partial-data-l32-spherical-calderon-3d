/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D
public import MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D

/-!
# AH80 rung 6: CGO solutions for the spherical (Kelvin-linear) weight (ℝ³)

The limiting Carleman weight `ψ_v(x) = ⟨x - p, v⟩ / ‖x - p‖²` (`kelvinLinWeight p v`) is the
pull-back of the linear weight `ℓ_v(y) = ⟨y - p, v⟩` under the unit inversion `K = kelvin p 1`
(`kelvinLinWeight_kelvin_one`). For orthonormal `e, w` put

* `sphPhase p e w = ψ_e + i ψ_w` (the complex phase; eikonal is step 4's `kelvinLin_eikonal`),
* `sphAmp p b = ‖x - p‖⁻¹ · b ∘ K` (Kelvin amplitude of a flat amplitude `b`).

## Transport half
* `laplacian_flatCGO`: flat conjugation `Δ(e^{τλ} b) = e^{τλ} (Δb + 2τ (Db·e + i Db·w))`,
  `λ = ℓ_e + i ℓ_w`, for every `C²` `b` (the `τ²` term vanishes since `(e + i w)·(e + i w) = 0`).
* **`laplacian_sphCGO`**: through the Kelvin transform,
  `Δ(e^{τ(ψ_e + iψ_w)} a)(x) = ‖x - p‖⁻⁵ e^{τ(ψ_e + iψ_w)(x)} (Δb + 2τ(Db·e + i Db·w))(K x)`,
  `a = sphAmp p b`, for `x ≠ p`.
* **`laplacian_sphCGO_of_transport`**: when `b` solves the flat transport equation
  `Db·e + i Db·w = 0` at `K x`, the `τ` term vanishes: the amplitude `a = sphAmp p b` solves the
  spherical transport equation, and `Δ(e^{τρ} a) = ‖x - p‖⁻⁵ e^{τρ} (Δb)∘K` has no power of `τ`.
* `laplacian_sphCGO_one`: `b = 1`, `‖x - p‖⁻¹ e^{τ(ψ_e + iψ_w)}` is exactly harmonic off `p`.

## Remainder half
* **`sph_cgo_rem_exists`**: Hahn–Banach + Riesz from rung 5's `kelvinLin_carleman_estimate`.
  On the annulus `A = {r₁ ≤ ‖x - p‖ ≤ r₂}`, for every `F ∈ L²(A)` there is `r ∈ L²(A)` with
  `‖r‖² ≤ (4C/τ²)‖F‖²` and `(-Δ + q)(e^{τψ_e} r) = e^{τψ_e} F` in the sense of distributions on
  the open annulus.
* **`sph_cgo_exists`**: CGO solutions `u = e^{τ(ψ_e + iψ_w)} (sphAmp p b + r)` of
  `(-Δ + q) u = 0` (distributional, open annulus), `‖r‖²_{L²(A)} ≤ (4C/τ²) ‖G‖²_{L²(A)}`,
  `G = q·sphAmp p b - ‖x - p‖⁻⁵ (Δb)∘K` independent of `τ`, so `‖r‖ = O(1/τ)`.

Not here: rung 7 (uniqueness assembly).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D

open MeasureTheory Filter Topology Real Laplacian
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
open MathlibExt.Analysis.Scattering.SphericalKelvinNonStationaryPhase3D
open MathlibExt.Analysis.Scattering.SphericalKelvinLCW3D
open MathlibExt.Analysis.Scattering.SphericalKelvinCarleman3D
  (kelvin_one_eq_inversion norm_kelvin_one kAmp_kelvin_one kelvinLinWeight_kelvin_one
    laplacian_kelvin_complex sphCarlemanConst sphCarlemanConst_nonneg kelvinLin_carleman_estimate
    eventuallyEq_zero_of_vanish_lt)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN (dirDeriv dirDeriv2)
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann (e3)

/-! ## Section 1 — Phases and amplitudes -/

/-- The flat complex-linear phase `λ(y) = ⟨y - p, e⟩ + i ⟨y - p, w⟩`. -/
def flatPhase (p e w y : R3) : ℂ := ((⟪y - p, e⟫ : ℝ) : ℂ) + Complex.I * ((⟪y - p, w⟫ : ℝ) : ℂ)

/-- The spherical complex phase `ψ_e + i ψ_w`. -/
def sphPhase (p e w x : R3) : ℂ :=
  ((kelvinLinWeight p e x : ℝ) : ℂ) + Complex.I * ((kelvinLinWeight p w x : ℝ) : ℂ)

/-- The Kelvin amplitude of a flat amplitude `b`: `‖x - p‖⁻¹ b(K x)`. -/
def sphAmp (p : R3) (b : R3 → ℂ) (x : R3) : ℂ := ((kAmp p x : ℝ) : ℂ) * b (kelvin p 1 x)

/-- The flat transport operator `Db(y)·e + i Db(y)·w`. -/
def flatTransport (e w : R3) (b : R3 → ℂ) (y : R3) : ℂ :=
  fderiv ℝ b y e + Complex.I * fderiv ℝ b y w

lemma sphPhase_eq_flatPhase_kelvin {p e w x : R3} (hx : x ≠ p) :
    sphPhase p e w x = flatPhase p e w (kelvin p 1 x) := by
  have hk : kelvin p 1 x ≠ p := kelvin_ne one_ne_zero hx
  have h1 := kelvinLinWeight_kelvin_one (e := e) hk
  have h2 := kelvinLinWeight_kelvin_one (e := w) hk
  rw [kelvin_kelvin one_ne_zero hx] at h1 h2
  simp only [sphPhase, flatPhase, h1, h2]

/-- The flat phase as an `ℝ`-linear map plus a constant. -/
def flatCLM (e w : R3) : R3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ e) + Complex.I • Complex.ofRealCLM.comp (innerSL ℝ w)

lemma flatCLM_apply (e w v : R3) :
    flatCLM e w v = ((⟪e, v⟫ : ℝ) : ℂ) + Complex.I * ((⟪w, v⟫ : ℝ) : ℂ) := by
  simp [flatCLM, innerSL_apply_apply]

lemma flatPhase_eq (p e w y : R3) : flatPhase p e w y = flatCLM e w (y - p) := by
  rw [flatCLM_apply, flatPhase, real_inner_comm e, real_inner_comm w]

lemma sum_flatCLM_sq {e w : R3} (hn : ‖e‖ = ‖w‖) (ho : ⟪e, w⟫ = 0) :
    ∑ j : Fin 3, (flatCLM e w (e3 j)) ^ 2 = 0 := by
  have hee := e3.sum_inner_mul_inner e e
  have hww := e3.sum_inner_mul_inner w w
  have hew := e3.sum_inner_mul_inner e w
  simp only [flatCLM_apply]
  have hterm : ∀ j : Fin 3, (((⟪e, e3 j⟫ : ℝ) : ℂ) + Complex.I * ((⟪w, e3 j⟫ : ℝ) : ℂ)) ^ 2 =
      ((⟪e, e3 j⟫ * ⟪e3 j, e⟫ : ℝ) : ℂ) - ((⟪w, e3 j⟫ * ⟪e3 j, w⟫ : ℝ) : ℂ) +
        2 * Complex.I * ((⟪e, e3 j⟫ * ⟪e3 j, w⟫ : ℝ) : ℂ) := fun j => by
    rw [real_inner_comm (e3 j) e, real_inner_comm (e3 j) w]
    push_cast
    ring_nf
    rw [Complex.I_sq]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Complex.ofReal_sum, hee, hww, hew, real_inner_self_eq_norm_sq, hn, ho]
  simp

lemma sum_flatCLM_mul (e w : R3) (D : R3 →L[ℝ] ℂ) :
    ∑ j : Fin 3, flatCLM e w (e3 j) * D (e3 j) = D e + Complex.I * D w := by
  have he : D e = ∑ j : Fin 3, ((⟪e3 j, e⟫ : ℝ) : ℂ) * D (e3 j) := by
    conv_lhs => rw [← e3.sum_repr' e]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Complex.real_smul]
  have hw : D w = ∑ j : Fin 3, ((⟪e3 j, w⟫ : ℝ) : ℂ) * D (e3 j) := by
    conv_lhs => rw [← e3.sum_repr' w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Complex.real_smul]
  rw [he, hw, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [flatCLM_apply, real_inner_comm e, real_inner_comm w]
  ring

/-! ## Section 2 — Transport: flat conjugation and its Kelvin transfer -/

/-- The flat exponential `e^{τλ(y)}`. -/
def flatExp (p e w : R3) (τ : ℝ) (y : R3) : ℂ := Complex.exp ((τ : ℂ) * flatPhase p e w y)

lemma flatExp_eq (p e w : R3) (τ : ℝ) :
    flatExp p e w τ = fun y => Complex.exp (((τ : ℂ) • flatCLM e w) y -
      ((τ : ℂ) • flatCLM e w) p) := by
  funext y
  simp only [flatExp, flatPhase_eq, map_sub, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    mul_sub]

lemma hasFDerivAt_flatExp (p e w : R3) (τ : ℝ) (y : R3) :
    HasFDerivAt (flatExp p e w τ) (flatExp p e w τ y • ((τ : ℂ) • flatCLM e w)) y := by
  rw [flatExp_eq]
  exact (((τ : ℂ) • flatCLM e w).hasFDerivAt.sub_const _).cexp

lemma fderiv_flatExp (p e w : R3) (τ : ℝ) :
    fderiv ℝ (flatExp p e w τ) = fun y => flatExp p e w τ y • ((τ : ℂ) • flatCLM e w) :=
  funext fun y => (hasFDerivAt_flatExp p e w τ y).fderiv

lemma contDiff_flatExp (p e w : R3) (τ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (flatExp p e w τ) := by
  rw [flatExp_eq]
  exact ((((τ : ℂ) • flatCLM e w).contDiff.sub contDiff_const)).cexp

theorem laplacian_flatExp {p e w : R3} (hn : ‖e‖ = ‖w‖) (ho : ⟪e, w⟫ = 0) (τ : ℝ) (y : R3) :
    laplacian (flatExp p e w τ) y = 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e3]
  have hfd : HasFDerivAt (fderiv ℝ (flatExp p e w τ))
      ((flatExp p e w τ y • ((τ : ℂ) • flatCLM e w)).smulRight ((τ : ℂ) • flatCLM e w)) y := by
    rw [fderiv_flatExp]
    exact (hasFDerivAt_flatExp p e w τ y).smul_const ((τ : ℂ) • flatCLM e w)
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    hfd.fderiv, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  have h := sum_flatCLM_sq hn ho
  calc ∑ j : Fin 3, flatExp p e w τ y * ((τ : ℂ) * flatCLM e w (e3 j)) *
        ((τ : ℂ) * flatCLM e w (e3 j))
      = (τ : ℂ) ^ 2 * flatExp p e w τ y * ∑ j : Fin 3, (flatCLM e w (e3 j)) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    _ = 0 := by rw [h, mul_zero]

/-- **Flat conjugation:** `Δ(e^{τλ} b) = e^{τλ} (Δb + 2τ (Db·e + i Db·w))` for orthonormal-type
`e, w` (`‖e‖ = ‖w‖`, `⟨e, w⟩ = 0`): the `τ²` term vanishes. -/
theorem laplacian_flatCGO {p e w : R3} (hn : ‖e‖ = ‖w‖) (ho : ⟪e, w⟫ = 0) (τ : ℝ)
    {b : R3 → ℂ} (hb : ContDiff ℝ 2 b) (y : R3) :
    laplacian (fun z => flatExp p e w τ z * b z) y =
      flatExp p e w τ y * (laplacian b y + 2 * (τ : ℂ) * flatTransport e w b y) := by
  rw [NovikovKernelCutoff3D.laplacian_mul (contDiff_flatExp p e w τ) hb y,
    laplacian_flatExp hn ho τ y]
  have hdir : ∀ j : Fin 3, dirDeriv e3 j (flatExp p e w τ) y =
      flatExp p e w τ y * ((τ : ℂ) * flatCLM e w (e3 j)) := fun j => by
    simp only [dirDeriv, fderiv_flatExp, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hdir]
  have hsum : ∑ j : Fin 3, flatExp p e w τ y * ((τ : ℂ) * flatCLM e w (e3 j)) *
      dirDeriv e3 j b y = flatExp p e w τ y * (τ : ℂ) * flatTransport e w b y := by
    rw [flatTransport, ← sum_flatCLM_mul e w (fderiv ℝ b y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dirDeriv]; ring
  rw [hsum]; ring

/-- The spherical CGO exponential `e^{τ(ψ_e + iψ_w)}`. -/
def sphExp (p e w : R3) (τ : ℝ) (x : R3) : ℂ := Complex.exp ((τ : ℂ) * sphPhase p e w x)

lemma sphExp_eq_flatExp_kelvin {p e w x : R3} (hx : x ≠ p) (τ : ℝ) :
    sphExp p e w τ x = flatExp p e w τ (kelvin p 1 x) := by
  rw [sphExp, flatExp, sphPhase_eq_flatPhase_kelvin hx]

/-- **Spherical conjugation (transport half).** For `x ≠ p`, orthonormal-type `e, w` and a `C²`
flat amplitude `b`:
`Δ(e^{τ(ψ_e+iψ_w)} · sphAmp p b)(x) =
  ‖x - p‖⁻⁵ e^{τ(ψ_e+iψ_w)(x)} (Δb + 2τ (Db·e + i Db·w))(K x)`. -/
theorem laplacian_sphCGO {p e w : R3} (hn : ‖e‖ = ‖w‖) (ho : ⟪e, w⟫ = 0) (τ : ℝ)
    {b : R3 → ℂ} (hb : ContDiff ℝ 2 b) {x : R3} (hx : x ≠ p) :
    laplacian (fun z => sphExp p e w τ z * sphAmp p b z) x =
      ((kAmp p x ^ 5 : ℝ) : ℂ) * sphExp p e w τ x *
        (laplacian b (kelvin p 1 x) + 2 * (τ : ℂ) * flatTransport e w b (kelvin p 1 x)) := by
  set W : R3 → ℂ := fun y => flatExp p e w τ y * b y with hW
  have hev : (fun z => sphExp p e w τ z * sphAmp p b z) =ᶠ[𝓝 x]
      fun z => ((kAmp p z : ℝ) : ℂ) * W (kelvin p 1 z) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    simp only [hW, sphAmp, sphExp_eq_flatExp_kelvin hz]
    ring
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
    laplacian_kelvin_complex hx ((contDiff_flatExp p e w τ).mul hb).contDiffAt,
    laplacian_flatCGO hn ho τ hb, ← sphExp_eq_flatExp_kelvin hx]
  ring

/-- **Spherical transport equation.** If the flat amplitude `b` solves the flat transport
equation `Db·e + i Db·w = 0` at `K x`, the Kelvin amplitude `sphAmp p b` kills the `τ` term:
`Δ(e^{τ(ψ_e+iψ_w)} · sphAmp p b)(x) = ‖x - p‖⁻⁵ e^{τ(ψ_e+iψ_w)(x)} (Δb)(K x)`. -/
theorem laplacian_sphCGO_of_transport {p e w : R3} (hn : ‖e‖ = ‖w‖) (ho : ⟪e, w⟫ = 0) (τ : ℝ)
    {b : R3 → ℂ} (hb : ContDiff ℝ 2 b) {x : R3} (hx : x ≠ p)
    (htr : flatTransport e w b (kelvin p 1 x) = 0) :
    laplacian (fun z => sphExp p e w τ z * sphAmp p b z) x =
      ((kAmp p x ^ 5 : ℝ) : ℂ) * sphExp p e w τ x * laplacian b (kelvin p 1 x) := by
  rw [laplacian_sphCGO hn ho τ hb hx, htr]; ring

lemma flatTransport_const (e w : R3) (c : ℂ) (y : R3) :
    flatTransport e w (fun _ => c) y = 0 := by
  simp [flatTransport]

/-- `b = 1`: `‖x - p‖⁻¹ e^{τ(ψ_e + iψ_w)}` is exactly harmonic off `p`. -/
theorem laplacian_sphCGO_one {p e w : R3} (hn : ‖e‖ = ‖w‖) (ho : ⟪e, w⟫ = 0) (τ : ℝ)
    {x : R3} (hx : x ≠ p) :
    laplacian (fun z => sphExp p e w τ z * sphAmp p (fun _ => 1) z) x = 0 := by
  rw [laplacian_sphCGO_of_transport hn ho τ contDiff_const hx (flatTransport_const e w 1 _)]
  have : laplacian (fun _ : R3 => (1 : ℂ)) (kelvin p 1 x) = 0 := by
    simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e3,
      iteratedFDeriv_const_of_ne (show (2 : ℕ) ≠ 0 by norm_num)]
  rw [this, mul_zero]

/-- Plane-wave amplitudes `b(y) = e^{i⟨y, ξ⟩}` with `ξ ⊥ e, w` solve the flat transport
equation. -/
theorem flatTransport_planeWave {e w ξ : R3} (he : ⟪ξ, e⟫ = 0) (hw : ⟪ξ, w⟫ = 0) (y : R3) :
    flatTransport e w (fun z => Complex.exp (Complex.I * ((⟪z, ξ⟫ : ℝ) : ℂ))) y = 0 := by
  have hL : HasFDerivAt (fun z : R3 => Complex.I * ((⟪z, ξ⟫ : ℝ) : ℂ))
      (Complex.I • Complex.ofRealCLM.comp (innerSL ℝ ξ)) y := by
    have h0 : (fun z : R3 => Complex.I * ((⟪z, ξ⟫ : ℝ) : ℂ)) =
        Complex.I • Complex.ofRealCLM.comp (innerSL ℝ ξ) := by
      funext z; simp [innerSL_apply_apply, real_inner_comm]
    rw [h0]; exact (Complex.I • Complex.ofRealCLM.comp (innerSL ℝ ξ)).hasFDerivAt
  rw [flatTransport, hL.cexp.fderiv]
  simp [innerSL_apply_apply, he, hw]


/-! ## Section 3 — The annulus and `L²` helpers -/

/-- The closed annulus `r₁ ≤ ‖x - p‖ ≤ r₂`. -/
def sphAnnulus (p : R3) (r₁ r₂ : ℝ) : Set R3 := {x | r₁ ≤ ‖x - p‖ ∧ ‖x - p‖ ≤ r₂}

/-- The open annulus `r₁ < ‖x - p‖ < r₂`. -/
def sphAnnulusOpen (p : R3) (r₁ r₂ : ℝ) : Set R3 := {x | r₁ < ‖x - p‖ ∧ ‖x - p‖ < r₂}

lemma isClosed_sphAnnulus (p : R3) (r₁ r₂ : ℝ) : IsClosed (sphAnnulus p r₁ r₂) :=
  (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
    (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)

lemma measurableSet_sphAnnulus (p : R3) (r₁ r₂ : ℝ) : MeasurableSet (sphAnnulus p r₁ r₂) :=
  (isClosed_sphAnnulus p r₁ r₂).measurableSet

lemma sphAnnulusOpen_subset (p : R3) (r₁ r₂ : ℝ) : sphAnnulusOpen p r₁ r₂ ⊆ sphAnnulus p r₁ r₂ :=
  fun _ hx => ⟨hx.1.le, hx.2.le⟩

lemma isOpen_sphAnnulusOpen (p : R3) (r₁ r₂ : ℝ) : IsOpen (sphAnnulusOpen p r₁ r₂) :=
  (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
    (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)

instance isFiniteMeasure_sphAnnulus (p : R3) (r₁ r₂ : ℝ) :
    IsFiniteMeasure (volume.restrict (sphAnnulus p r₁ r₂)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
    (measure_closedBall_lt_top (x := p) (r := r₂))))
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.2

lemma L2_norm_sq_eq {μ : Measure R3} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : R3 → ℂ) x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  have h1 : inner ℂ f f = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [← h1, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only; rw [inner_self_eq_norm_sq_to_K]; simp

lemma L2_inner_eq {μ : Measure R3} (f g : Lp ℂ 2 μ) :
    inner ℂ f g = ∫ x, (g : R3 → ℂ) x * starRingEnd ℂ ((f : R3 → ℂ) x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [RCLike.inner_apply]

lemma memLp_conj {μ : Measure R3} {f : R3 → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x => starRingEnd ℂ (f x)) 2 μ :=
  hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by rw [Complex.norm_conj])

lemma integral_norm_sq_toLp {μ : Measure R3} {f : R3 → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [L2_norm_sq_eq]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hf] with x hx
  rw [hx]

/-- Cauchy–Schwarz for the bilinear `L²` pairing. -/
lemma norm_integral_mul_le {μ : Measure R3} {f g : R3 → ℂ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have hfc := memLp_conj hf
  set fLp := hfc.toLp _
  set gLp := hg.toLp g
  have hinner : inner ℂ fLp gLp = ∫ x, f x * g x ∂μ := by
    rw [L2_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hfc, MemLp.coeFn_toLp hg] with x hfx hgx
    rw [hfx, hgx, starRingEnd_self_apply, mul_comm]
  have hf_norm : ‖fLp‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg fLp), integral_norm_sq_toLp hfc]
    simp_rw [Complex.norm_conj]
  have hg_norm : ‖gLp‖ = Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg gLp), integral_norm_sq_toLp hg]
  rw [← hinner, ← hf_norm, ← hg_norm]
  exact norm_inner_le_norm fLp gLp

/-! ## Section 4 — Remainder: Hahn–Banach from the spherical Carleman estimate -/

lemma kelvinLinWeight_le {p e x : R3} (he : ‖e‖ = 1) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hx : r₁ ≤ ‖x - p‖) : kelvinLinWeight p e x ≤ 1 / r₁ := by
  have hpos : 0 < ‖x - p‖ := lt_of_lt_of_le hr₁ hx
  have h1 : ⟪x - p, e⟫ ≤ ‖x - p‖ := by simpa [he] using real_inner_le_norm (x - p) e
  unfold kelvinLinWeight
  rw [div_le_div_iff₀ (by positivity) hr₁]
  nlinarith

lemma measurable_kelvinLinWeight (p e : R3) : Measurable (kelvinLinWeight p e) := by
  unfold kelvinLinWeight
  exact (((continuous_id.sub continuous_const).inner continuous_const).measurable).div
    (((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).measurable)

lemma contDiffAt_expWeight {p e x : R3} (hx : x ≠ p) (τ : ℝ) :
    ContDiffAt ℝ 2 (fun z => ((Real.exp (τ * kelvinLinWeight p e z) : ℝ) : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul (contDiffAt_kelvinLinWeight hx)))

lemma notMem_tsupport_of_notMem {χ : R3 → ℂ} {p : R3} {r₁ r₂ : ℝ}
    (hs : tsupport χ ⊆ sphAnnulusOpen p r₁ r₂) {x : R3} (hx : x ∉ sphAnnulus p r₁ r₂) :
    x ∉ tsupport χ := fun h => hx (sphAnnulusOpen_subset p r₁ r₂ (hs h))

lemma laplacian_zero_of_notMem {χ : R3 → ℂ} {x : R3} (hx : x ∉ tsupport χ) :
    laplacian χ x = 0 := by
  rw [(InnerProductSpace.laplacian_congr_nhds
    (notMem_tsupport_iff_eventuallyEq.mp hx)).eq_of_nhds]
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e3]

/-- **Distributional remainder for the spherical weight (Hahn–Banach + Riesz).**
On the annulus `A = {r₁ ≤ ‖x - p‖ ≤ r₂}`, with `q` bounded by `M` on `A` and `τ` as in rung 5's
`kelvinLin_carleman_estimate`, every `F ∈ L²(A)` has an `r ∈ L²(A)` with
`‖r‖²_{L²(A)} ≤ (4C/τ²) ‖F‖²_{L²(A)}` (`C = sphCarlemanConst p r₁ r₂`) such that
`U = e^{τψ_e} r` solves `(-Δ + q) U = e^{τψ_e} F` against every `C²` test function compactly
supported in the open annulus. -/
theorem sph_cgo_rem_exists {p e : R3} (he : ‖e‖ = 1) {r₁ r₂ M τ : ℝ}
    (hr₁ : 0 < r₁) (hM : 0 ≤ M)
    (hτ : 3 * Real.sqrt 3 * (‖p‖ + 1 / r₁) ≤ τ)
    (hτq : 4 * sphCarlemanConst p r₁ r₂ * M ^ 2 ≤ τ ^ 2)
    {q F : R3 → ℂ} (hq_meas : AEStronglyMeasurable q volume)
    (hq_bd : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q x‖ ≤ M)
    (hF : MemLp F 2 (volume.restrict (sphAnnulus p r₁ r₂))) :
    ∃ r : R3 → ℂ, MemLp r 2 (volume.restrict (sphAnnulus p r₁ r₂)) ∧
      (∫ x in sphAnnulus p r₁ r₂, ‖r x‖ ^ 2) ≤
        (4 * sphCarlemanConst p r₁ r₂ / τ ^ 2) * ∫ x in sphAnnulus p r₁ r₂, ‖F x‖ ^ 2 ∧
      ∀ χ : R3 → ℂ, ContDiff ℝ 2 χ → HasCompactSupport χ →
        tsupport χ ⊆ sphAnnulusOpen p r₁ r₂ →
        ∫ x in sphAnnulus p r₁ r₂,
            (((Real.exp (τ * kelvinLinWeight p e x) : ℝ) : ℂ) * r x) *
              (-laplacian χ x + q x * χ x) =
          ∫ x in sphAnnulus p r₁ r₂,
            (((Real.exp (τ * kelvinLinWeight p e x) : ℝ) : ℂ) * F x) * χ x := by
  set A := sphAnnulus p r₁ r₂ with hA_def
  set μ : Measure R3 := volume.restrict A with hμ_def
  have hA : MeasurableSet A := measurableSet_sphAnnulus p r₁ r₂
  set K : ℝ := 4 * sphCarlemanConst p r₁ r₂ / τ ^ 2 with hK_def
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have hK : 0 ≤ K := by have := sphCarlemanConst_nonneg p r₁ r₂; positivity
  set E : R3 → ℂ := fun x => ((Real.exp (τ * kelvinLinWeight p e x) : ℝ) : ℂ) with hE_def
  have hE_meas : AEStronglyMeasurable E μ :=
    (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (measurable_kelvinLinWeight p e)))).aestronglyMeasurable
  have hE_bd : ∀ x ∈ A, ‖E x‖ ≤ Real.exp (τ * (1 / r₁)) := fun x hx => by
    simp only [hE_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (kelvinLinWeight_le he hr₁ hx.1) hτ0.le)
  -- the operator on test functions
  let op : (R3 → ℂ) → (R3 → ℂ) := fun χ x => E x * (-laplacian χ x + q x * χ x)
  have hop_zero : ∀ {χ : R3 → ℂ}, tsupport χ ⊆ sphAnnulusOpen p r₁ r₂ →
      ∀ x, x ∉ A → op χ x = 0 := fun {χ} hs x hx => by
    have h1 := notMem_tsupport_of_notMem hs hx
    simp [op, laplacian_zero_of_notMem h1, image_eq_zero_of_notMem_tsupport h1]
  have hq_aesm : AEStronglyMeasurable q μ := hq_meas.restrict
  have hmem_op : ∀ {χ : R3 → ℂ}, ContDiff ℝ 2 χ → HasCompactSupport χ →
      MemLp (op χ) 2 μ := fun {χ} hχ hcs => by
    obtain ⟨C1, hC1⟩ := (NovikovKernelFreeHelmholtz3D.hasCompactSupport_laplacian hcs
      ).exists_bound_of_continuous (NovikovKernelFreeHelmholtz3D.continuous_laplacian hχ)
    obtain ⟨C2, hC2⟩ := hcs.exists_bound_of_continuous hχ.continuous
    refine MemLp.of_bound (hE_meas.mul ((NovikovKernelFreeHelmholtz3D.continuous_laplacian
      hχ).aestronglyMeasurable.neg.add (hq_aesm.mul hχ.continuous.aestronglyMeasurable)))
      (Real.exp (τ * (1 / r₁)) * (C1 + M * C2)) ?_
    refine (ae_restrict_iff' hA).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hqx := hq_bd x hx.1 hx.2
    have hC2' : 0 ≤ C2 := (norm_nonneg _).trans (hC2 x)
    calc ‖op χ x‖ = ‖E x‖ * ‖-laplacian χ x + q x * χ x‖ := norm_mul _ _
      _ ≤ Real.exp (τ * (1 / r₁)) * (C1 + M * C2) := by
        refine mul_le_mul (hE_bd x hx) ?_ (norm_nonneg _) (Real.exp_pos _).le
        calc ‖-laplacian χ x + q x * χ x‖ ≤ ‖laplacian χ x‖ + ‖q x‖ * ‖χ x‖ := by
              refine (norm_add_le _ _).trans ?_; rw [norm_neg, norm_mul]
          _ ≤ C1 + M * C2 := add_le_add (hC1 x) (mul_le_mul hqx (hC2 x) (norm_nonneg _) hM)
  have hmem_Eχ : ∀ {χ : R3 → ℂ}, ContDiff ℝ 2 χ → HasCompactSupport χ →
      MemLp (fun x => E x * χ x) 2 μ := fun {χ} hχ hcs => by
    obtain ⟨C2, hC2⟩ := hcs.exists_bound_of_continuous hχ.continuous
    refine MemLp.of_bound (hE_meas.mul hχ.continuous.aestronglyMeasurable)
      (Real.exp (τ * (1 / r₁)) * C2) ?_
    refine (ae_restrict_iff' hA).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [norm_mul]
    exact mul_le_mul (hE_bd x hx) (hC2 x) (norm_nonneg _) (Real.exp_pos _).le
  -- the Carleman estimate on test functions
  have hcarl : ∀ {χ : R3 → ℂ}, ContDiff ℝ 2 χ → tsupport χ ⊆ sphAnnulusOpen p r₁ r₂ →
      ∫ x, ‖E x * χ x‖ ^ 2 ∂μ ≤ K * ∫ x, ‖op χ x‖ ^ 2 ∂μ := fun {χ} hχ hs => by
    set v : R3 → ℂ := fun x => E x * χ x with hv_def
    have hp_out : p ∉ tsupport χ := fun h => by
      have := (hs h).1; simp at this; linarith
    have hv_cd : ContDiff ℝ 2 v := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hxp : x = p
      · rw [hxp]
        refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp_out] with z hz
        simp [hv_def, hz]
      · exact (contDiffAt_expWeight hxp τ).mul hχ.contDiffAt
    have hv_zero : ∀ x, x ∉ A → v x = 0 := fun x hx => by
      simp [hv_def, image_eq_zero_of_notMem_tsupport (notMem_tsupport_of_notMem hs hx)]
    have hv_in : ∀ x, ‖x - p‖ < r₁ → v x = 0 := fun x hx =>
      hv_zero x fun h => by linarith [h.1]
    have hv_out : ∀ x, r₂ < ‖x - p‖ → v x = 0 := fun x hx =>
      hv_zero x fun h => by linarith [h.2]
    have hc := kelvinLin_carleman_estimate he hr₁ hM hτ hτq hq_meas hq_bd hv_cd hv_in hv_out
    have hcancel : (fun z => ((Real.exp (-τ * kelvinLinWeight p e z) : ℝ) : ℂ) * v z) = χ :=
      funext fun z => by
        simp only [hv_def, hE_def]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
        have h0 : -τ * kelvinLinWeight p e z + τ * kelvinLinWeight p e z = 0 := by ring
        rw [h0, Real.exp_zero, Complex.ofReal_one, one_mul]
    have hcancel_apply := congrFun hcancel
    simp only [hcancel_apply] at hc
    have h1 : ∫ x, ‖E x * χ x‖ ^ 2 ∂μ = ∫ x, ‖v x‖ ^ 2 := by
      rw [hμ_def, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have h0 := hv_zero x hx
      simp only [hv_def] at h0
      simp [h0]
    have h2 : ∫ x, ‖op χ x‖ ^ 2 ∂μ = ∫ x, ‖op χ x‖ ^ 2 := by
      rw [hμ_def, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx; simp [hop_zero hs x hx]
    rw [h1, h2]
    exact hc
  -- Hahn–Banach
  let opLp : ∀ (χ : R3 → ℂ), ContDiff ℝ 2 χ → HasCompactSupport χ → Lp ℂ 2 μ :=
    fun χ hχ hcs => (hmem_op hχ hcs).toLp (op χ)
  have hopLp_norm_sq : ∀ {χ : R3 → ℂ} (hχ : ContDiff ℝ 2 χ) (hcs : HasCompactSupport χ),
      ‖opLp χ hχ hcs‖ ^ 2 = ∫ x, ‖op χ x‖ ^ 2 ∂μ := fun {χ} hχ hcs =>
    integral_norm_sq_toLp (hmem_op hχ hcs)
  have hop_add : ∀ {χ₁ χ₂ : R3 → ℂ} (h₁ : ContDiff ℝ 2 χ₁) (h₂ : ContDiff ℝ 2 χ₂)
      (c₁ : HasCompactSupport χ₁) (c₂ : HasCompactSupport χ₂),
      opLp (χ₁ + χ₂) (h₁.add h₂) (c₁.add c₂) = opLp χ₁ h₁ c₁ + opLp χ₂ h₂ c₂ :=
    fun {χ₁ χ₂} h₁ h₂ c₁ c₂ => by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (hmem_op (χ := χ₁ + χ₂) (h₁.add h₂) (c₁.add c₂)),
      Lp.coeFn_add (opLp χ₁ h₁ c₁) (opLp χ₂ h₂ c₂),
      MemLp.coeFn_toLp (hmem_op h₁ c₁), MemLp.coeFn_toLp (hmem_op h₂ c₂)] with x hx hadd hx1 hx2
    rw [hadd, Pi.add_apply, hx1, hx2]
    refine Eq.trans hx ?_
    change op (χ₁ + χ₂) x = op χ₁ x + op χ₂ x
    simp only [op]
    rw [h₁.contDiffAt.laplacian_add h₂.contDiffAt]
    simp only [Pi.add_apply]
    ring
  have hcs_smul : ∀ (c : ℂ) {χ : R3 → ℂ}, HasCompactSupport χ → HasCompactSupport (c • χ) :=
    fun c χ h => h.smul_left (f := fun _ : R3 => c)
  have hop_smul : ∀ (c : ℂ) {χ : R3 → ℂ} (hχ : ContDiff ℝ 2 χ) (hcs : HasCompactSupport χ),
      opLp (c • χ) (hχ.const_smul c) (hcs_smul c hcs) = c • opLp χ hχ hcs :=
    fun c {χ} hχ hcs => by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (hmem_op (χ := c • χ) (hχ.const_smul c) (hcs_smul c hcs)),
      Lp.coeFn_smul c (opLp χ hχ hcs), MemLp.coeFn_toLp (hmem_op hχ hcs)] with x hx hsm hx1
    rw [hsm, Pi.smul_apply, smul_eq_mul, hx1]
    refine Eq.trans hx ?_
    simp only [op]
    rw [InnerProductSpace.laplacian_smul c hχ.contDiffAt]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  let W : Submodule ℂ (Lp ℂ 2 μ) :=
    { carrier := {f | ∃ (χ : R3 → ℂ) (hχ : ContDiff ℝ 2 χ) (hcs : HasCompactSupport χ),
        tsupport χ ⊆ sphAnnulusOpen p r₁ r₂ ∧ f = opLp χ hχ hcs}
      zero_mem' := by
        refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, ?_⟩
        have h := hop_smul 0 (contDiff_const (c := (0 : ℂ))) HasCompactSupport.zero
        simp only [zero_smul] at h
        convert h.symm using 2
      add_mem' := by
        rintro _ _ ⟨χ₁, h₁, c₁, hs₁, rfl⟩ ⟨χ₂, h₂, c₂, hs₂, rfl⟩
        exact ⟨χ₁ + χ₂, h₁.add h₂, c₁.add c₂,
          (tsupport_add (f := χ₁) (g := χ₂)).trans (Set.union_subset hs₁ hs₂),
          (hop_add h₁ h₂ c₁ c₂).symm⟩
      smul_mem' := by
        rintro c _ ⟨χ, hχ, hcs, hs, rfl⟩
        exact ⟨c • χ, hχ.const_smul c, hcs_smul c hcs,
          (tsupport_smul_subset_right (fun _ => c) χ).trans hs, (hop_smul c hχ hcs).symm⟩ }
  set C_bd : ℝ := Real.sqrt K * Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ) with hC_def
  have hC_nn : 0 ≤ C_bd := by positivity
  let pair : (R3 → ℂ) → ℂ := fun χ => ∫ x, F x * (E x * χ x) ∂μ
  have hpair_bd : ∀ {χ : R3 → ℂ} (hχ : ContDiff ℝ 2 χ) (hcs : HasCompactSupport χ),
      tsupport χ ⊆ sphAnnulusOpen p r₁ r₂ → ‖pair χ‖ ≤ C_bd * ‖opLp χ hχ hcs‖ := by
    intro χ hχ hcs hs
    have hcs' := norm_integral_mul_le hF (hmem_Eχ hχ hcs)
    have hc := hcarl hχ hs
    rw [← hopLp_norm_sq hχ hcs] at hc
    have hsq : Real.sqrt (∫ x, ‖E x * χ x‖ ^ 2 ∂μ) ≤ Real.sqrt K * ‖opLp χ hχ hcs‖ := by
      have h1 := Real.sqrt_le_sqrt hc
      rwa [Real.sqrt_mul hK, Real.sqrt_sq (norm_nonneg _)] at h1
    calc ‖pair χ‖ ≤ Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ) *
          Real.sqrt (∫ x, ‖E x * χ x‖ ^ 2 ∂μ) := hcs'
      _ ≤ Real.sqrt (∫ x, ‖F x‖ ^ 2 ∂μ) * (Real.sqrt K * ‖opLp χ hχ hcs‖) :=
          mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = C_bd * ‖opLp χ hχ hcs‖ := by rw [hC_def]; ring
  have hint : ∀ {χ : R3 → ℂ}, ContDiff ℝ 2 χ → HasCompactSupport χ →
      Integrable (fun x => F x * (E x * χ x)) μ := fun hχ hcs =>
    hF.integrable_mul (hmem_Eχ hχ hcs)
  have hpair_add : ∀ {χ₁ χ₂ : R3 → ℂ}, ContDiff ℝ 2 χ₁ → ContDiff ℝ 2 χ₂ →
      HasCompactSupport χ₁ → HasCompactSupport χ₂ → pair (χ₁ + χ₂) = pair χ₁ + pair χ₂ := by
    intro χ₁ χ₂ h₁ h₂ c₁ c₂
    simp only [pair, Pi.add_apply, mul_add]
    exact integral_add (hint h₁ c₁) (hint h₂ c₂)
  have hpair_smul : ∀ (c : ℂ) (χ : R3 → ℂ), pair (c • χ) = c * pair χ := by
    intro c χ
    simp only [pair, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1; funext x; ring
  have hwell : ∀ {χ₁ χ₂ : R3 → ℂ} (h₁ : ContDiff ℝ 2 χ₁) (h₂ : ContDiff ℝ 2 χ₂)
      (c₁ : HasCompactSupport χ₁) (c₂ : HasCompactSupport χ₂),
      tsupport χ₁ ⊆ sphAnnulusOpen p r₁ r₂ → tsupport χ₂ ⊆ sphAnnulusOpen p r₁ r₂ →
      opLp χ₁ h₁ c₁ = opLp χ₂ h₂ c₂ → pair χ₁ = pair χ₂ := by
    intro χ₁ χ₂ h₁ h₂ c₁ c₂ hs₁ hs₂ heq
    have h₂' : ContDiff ℝ 2 ((-1 : ℂ) • χ₂) := h₂.const_smul (-1 : ℂ)
    have c₂' : HasCompactSupport ((-1 : ℂ) • χ₂) := hcs_smul (-1 : ℂ) c₂
    have hs₂' : tsupport ((-1 : ℂ) • χ₂) ⊆ sphAnnulusOpen p r₁ r₂ :=
      (tsupport_smul_subset_right (fun _ => (-1 : ℂ)) χ₂).trans hs₂
    have hsd : tsupport (χ₁ + (-1 : ℂ) • χ₂) ⊆ sphAnnulusOpen p r₁ r₂ :=
      (tsupport_add (f := χ₁) (g := (-1 : ℂ) • χ₂)).trans (Set.union_subset hs₁ hs₂')
    have hop_d : opLp (χ₁ + (-1 : ℂ) • χ₂) (h₁.add h₂') (c₁.add c₂') = 0 := by
      rw [hop_add h₁ h₂' c₁ c₂', hop_smul (-1 : ℂ) h₂ c₂, heq]; simp
    have h0 := hpair_bd (χ := χ₁ + (-1 : ℂ) • χ₂) (h₁.add h₂') (c₁.add c₂') hsd
    rw [hop_d, norm_zero, mul_zero, norm_le_zero_iff, hpair_add h₁ h₂' c₁ c₂',
      hpair_smul] at h0
    linear_combination h0
  let evalW : W → ℂ := fun f => pair (Classical.choose f.2)
  have hevalW_eq : ∀ (f : W) (χ : R3 → ℂ) (hχ : ContDiff ℝ 2 χ) (hcs : HasCompactSupport χ),
      tsupport χ ⊆ sphAnnulusOpen p r₁ r₂ → f.1 = opLp χ hχ hcs → evalW f = pair χ := by
    intro f χ hχ hcs hs hf
    obtain ⟨hχ0, hcs0, hs0, hf0⟩ := Classical.choose_spec f.2
    exact hwell hχ0 hχ hcs0 hcs hs0 hs (hf0.symm.trans hf)
  let Λ₀ : W →ₗ[ℂ] ℂ :=
    { toFun := evalW
      map_add' := fun f₁ f₂ => by
        obtain ⟨χ₁, h₁, c₁, hs₁, hf₁⟩ := f₁.2
        obtain ⟨χ₂, h₂, c₂, hs₂, hf₂⟩ := f₂.2
        rw [hevalW_eq f₁ χ₁ h₁ c₁ hs₁ hf₁, hevalW_eq f₂ χ₂ h₂ c₂ hs₂ hf₂,
          hevalW_eq (f₁ + f₂) (χ₁ + χ₂) (h₁.add h₂) (c₁.add c₂)
            ((tsupport_add (f := χ₁) (g := χ₂)).trans (Set.union_subset hs₁ hs₂))
            (by change f₁.1 + f₂.1 = _; rw [hf₁, hf₂, hop_add h₁ h₂ c₁ c₂]),
          hpair_add h₁ h₂ c₁ c₂]
      map_smul' := fun c f => by
        obtain ⟨χ, hχ, hcs, hs, hf⟩ := f.2
        rw [RingHom.id_apply, smul_eq_mul, hevalW_eq f χ hχ hcs hs hf,
          hevalW_eq (c • f) (c • χ) (hχ.const_smul c) (hcs_smul c hcs)
            ((tsupport_smul_subset_right (fun _ => c) χ).trans hs)
            (by change c • f.1 = _; rw [hf, hop_smul c hχ hcs]),
          hpair_smul] }
  have hΛ₀_bd : ∀ f : W, ‖Λ₀ f‖ ≤ C_bd * ‖f‖ := fun f => by
    obtain ⟨χ, hχ, hcs, hs, hf⟩ := f.2
    change ‖evalW f‖ ≤ C_bd * ‖f.1‖
    rw [hevalW_eq f χ hχ hcs hs hf, hf]
    exact hpair_bd hχ hcs hs
  let Λ₁ : StrongDual ℂ W := Λ₀.mkContinuous C_bd hΛ₀_bd
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := exists_extension_norm_eq W Λ₁
  let rLp : Lp ℂ 2 μ := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm Λ
  let r : R3 → ℂ := fun x => starRingEnd ℂ ((rLp : R3 → ℂ) x)
  have hr_mem : MemLp r 2 μ := memLp_conj (Lp.memLp rLp)
  refine ⟨r, hr_mem, ?_, ?_⟩
  · have hnorm_r : ∫ x, ‖r x‖ ^ 2 ∂μ = ‖rLp‖ ^ 2 := by
      rw [L2_norm_sq_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [r, Complex.norm_conj]
    have hr_le : ‖rLp‖ ≤ C_bd := by
      have h1 : ‖rLp‖ = ‖Λ‖ := LinearIsometryEquiv.norm_map _ Λ
      rw [h1, hΛ_norm]
      exact Λ₀.mkContinuous_norm_le hC_nn hΛ₀_bd
    rw [hnorm_r]
    calc ‖rLp‖ ^ 2 ≤ C_bd ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_le 2
      _ = K * ∫ x, ‖F x‖ ^ 2 ∂μ := by
          rw [hC_def, mul_pow, Real.sq_sqrt hK,
            Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  · intro χ hχ hcs hs
    have hmemW : opLp χ hχ hcs ∈ W := ⟨χ, hχ, hcs, hs, rfl⟩
    have hpair1 : Λ (opLp χ hχ hcs) = pair χ := by
      have h1 := hΛ_ext ⟨opLp χ hχ hcs, hmemW⟩
      change Λ (opLp χ hχ hcs) = evalW ⟨opLp χ hχ hcs, hmemW⟩ at h1
      rw [h1, hevalW_eq ⟨opLp χ hχ hcs, hmemW⟩ χ hχ hcs hs rfl]
    have hpair2 : Λ (opLp χ hχ hcs) = ∫ x, r x * op χ x ∂μ := by
      have h1 : inner ℂ rLp (opLp χ hχ hcs) = Λ (opLp χ hχ hcs) :=
        InnerProductSpace.toDual_symm_apply
      rw [← h1, L2_inner_eq]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hmem_op hχ hcs)] with x hx
      rw [hx]; simp only [r]; ring
    have heq := hpair2.symm.trans hpair1
    have hL : (fun x => (E x * r x) * (-laplacian χ x + q x * χ x)) =
        fun x => r x * op χ x := funext fun x => by simp only [op]; ring
    have hR : (fun x => (E x * F x) * χ x) = fun x => F x * (E x * χ x) :=
      funext fun x => by ring
    change ∫ x, (E x * r x) * (-laplacian χ x + q x * χ x) ∂μ = ∫ x, (E x * F x) * χ x ∂μ
    rw [hL, hR, heq]

/-! ## Section 5 — CGO solutions -/

/-- The `τ`-independent source left after the eikonal and transport equations:
`G = q · sphAmp p b - ‖x - p‖⁻⁵ (Δb)(K x)`. -/
def sphCGOSource (p : R3) (q b : R3 → ℂ) (x : R3) : ℂ :=
  q x * sphAmp p b x - ((kAmp p x ^ 5 : ℝ) : ℂ) * laplacian b (kelvin p 1 x)

lemma measurable_kAmp (p : R3) : Measurable (kAmp p) := by
  unfold kAmp
  exact (continuous_norm.comp (continuous_id.sub continuous_const)).measurable.inv

lemma measurable_kelvin (p : R3) (R : ℝ) : Measurable (kelvin p R) := by
  unfold kelvin
  exact measurable_const.add ((measurable_const.div
    ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).measurable).smul
    (continuous_id.sub continuous_const).measurable)

lemma measurable_sphExp (p e w : R3) (τ : ℝ) : Measurable (sphExp p e w τ) := by
  unfold sphExp sphPhase
  exact Complex.measurable_exp.comp (measurable_const.mul
    ((Complex.measurable_ofReal.comp (measurable_kelvinLinWeight p e)).add
      (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_kelvinLinWeight p w)))))

lemma measurable_sphAmp (p : R3) {b : R3 → ℂ} (hb : Continuous b) :
    Measurable (sphAmp p b) :=
  (Complex.measurable_ofReal.comp (measurable_kAmp p)).mul
    (hb.measurable.comp (measurable_kelvin p 1))

lemma norm_sphExp {p e w : R3} (τ : ℝ) (x : R3) :
    ‖sphExp p e w τ x‖ = Real.exp (τ * kelvinLinWeight p e x) := by
  rw [sphExp, Complex.norm_exp]
  congr 1
  simp [sphPhase]

lemma sphExp_eq_mul {p e w : R3} (τ : ℝ) (x : R3) :
    sphExp p e w τ x = ((Real.exp (τ * kelvinLinWeight p e x) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((τ * kelvinLinWeight p w x : ℝ) : ℂ)) := by
  rw [sphExp, sphPhase, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma contDiffAt_sphExp {p e w x : R3} (hx : x ≠ p) (τ : ℝ) :
    ContDiffAt ℝ 2 (sphExp p e w τ) x := by
  unfold sphExp sphPhase
  refine (contDiffAt_const.mul ?_).cexp
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_kelvinLinWeight hx)).add
    (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (contDiffAt_kelvinLinWeight hx)))

lemma contDiffAt_sphAmp {p x : R3} (hx : x ≠ p) {b : R3 → ℂ} (hb : ContDiff ℝ 2 b) :
    ContDiffAt ℝ 2 (sphAmp p b) x :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_kAmp hx)).mul
    (hb.contDiffAt.comp x (contDiffAt_kelvin 1 hx))

lemma kAmp_le {p x : R3} {r₁ : ℝ} (hr₁ : 0 < r₁) (hx : r₁ ≤ ‖x - p‖) : kAmp p x ≤ 1 / r₁ := by
  rw [kAmp, one_div]; exact inv_anti₀ hr₁ hx

lemma kelvin_mem_closedBall {p x : R3} {r₁ : ℝ} (hr₁ : 0 < r₁) (hx : r₁ ≤ ‖x - p‖) :
    kelvin p 1 x ∈ Metric.closedBall p (1 / r₁) := by
  have hxp : x ≠ p := fun h => by rw [h, sub_self, norm_zero] at hx; linarith
  rw [Metric.mem_closedBall, dist_eq_norm, norm_kelvin_one hxp, one_div]
  exact inv_anti₀ hr₁ hx

/-- Integration by parts for the smooth part of the CGO: `∫_A f Δχ = ∫_A (Δf) χ` with
`f = e^{τ(ψ_e+iψ_w)} sphAmp p b`, `Δf` given by the transport theorem. -/
theorem integral_sphCGO_mul_laplacian {p e w : R3} (hn : ‖e‖ = ‖w‖) (ho : ⟪e, w⟫ = 0)
    (τ : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) {b : R3 → ℂ} (hb : ContDiff ℝ 2 b)
    (htr : ∀ y, flatTransport e w b y = 0) {χ : R3 → ℂ} (hχ : ContDiff ℝ 2 χ)
    (hcs : HasCompactSupport χ) (hs : tsupport χ ⊆ sphAnnulusOpen p r₁ r₂) :
    ∫ x in sphAnnulus p r₁ r₂, sphExp p e w τ x * sphAmp p b x * laplacian χ x =
      ∫ x in sphAnnulus p r₁ r₂, ((kAmp p x ^ 5 : ℝ) : ℂ) * sphExp p e w τ x *
        laplacian b (kelvin p 1 x) * χ x := by
  set f : R3 → ℂ := fun z => sphExp p e w τ z * sphAmp p b z with hf_def
  let φ : ContDiffBump p := ⟨r₁ / 3, r₁ / 2, by positivity, by linarith⟩
  set E' : R3 → ℂ := fun z => ((1 - φ z : ℝ) : ℂ) * f z with hE'_def
  have hη_cd : ContDiff ℝ 2 (fun z => ((1 - φ z : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub φ.contDiff)
  have hE'_cd : ContDiff ℝ 2 E' := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : dist x p < r₁ / 3
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 hx)] with z hz
      have h1 : φ z = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
      simp [hE'_def, h1]
    · have hxp : x ≠ p := fun h => by
        rw [h, dist_self] at hx; exact hx (by positivity)
      exact hη_cd.contDiffAt.mul ((contDiffAt_sphExp hxp τ).mul (contDiffAt_sphAmp hxp hb))
  have hfar : ∀ x ∈ sphAnnulusOpen p r₁ r₂, E' =ᶠ[𝓝 x] f := fun x hx => by
    have ho' : IsOpen {z : R3 | r₁ / 2 < ‖z - p‖} :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    have hx' : r₁ / 2 < ‖x - p‖ := by linarith [hx.1]
    filter_upwards [ho'.mem_nhds hx'] with z hz
    have h1 : φ z = 0 := φ.zero_of_le_dist (by rw [dist_eq_norm]; exact hz.le)
    simp [hE'_def, h1]
  have hibp := NovikovKernelFreeHelmholtz3D.integral_mul_laplacian_eq hE'_cd hχ hcs
  have hL : ∀ x, E' x * laplacian χ x = f x * laplacian χ x := fun x => by
    by_cases hx : x ∈ tsupport χ
    · rw [(hfar x (hs hx)).eq_of_nhds]
    · rw [laplacian_zero_of_notMem hx, mul_zero, mul_zero]
  have hR : ∀ x, laplacian E' x * χ x =
      ((kAmp p x ^ 5 : ℝ) : ℂ) * sphExp p e w τ x * laplacian b (kelvin p 1 x) * χ x := by
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hxp : x ≠ p := fun h => by
        have := (hs hx).1; rw [h, sub_self, norm_zero] at this; linarith
      rw [(InnerProductSpace.laplacian_congr_nhds (hfar x (hs hx))).eq_of_nhds,
        hf_def, laplacian_sphCGO_of_transport hn ho τ hb hxp (htr _)]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  simp_rw [hL, hR] at hibp
  have hzero : ∀ {g : R3 → ℂ}, (∀ x, x ∉ tsupport χ → g x = 0) →
      ∫ x in sphAnnulus p r₁ r₂, g x = ∫ x, g x := fun {g} hg =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hg x (notMem_tsupport_of_notMem hs hx)
  rw [hzero (fun x hx => by rw [laplacian_zero_of_notMem hx, mul_zero]),
    hzero (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])]
  exact hibp

lemma integrable_of_bdd_on {p : R3} {r₁ r₂ : ℝ} {g : R3 → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (sphAnnulus p r₁ r₂))) (C : ℝ)
    (hC : ∀ x ∈ sphAnnulus p r₁ r₂, ‖g x‖ ≤ C) :
    Integrable g (volume.restrict (sphAnnulus p r₁ r₂)) :=
  memLp_one_iff_integrable.1 (MemLp.of_bound hg C
    ((ae_restrict_iff' (measurableSet_sphAnnulus p r₁ r₂)).2 (Filter.Eventually.of_forall hC)))

/-- **CGO solutions for the spherical weight (AH80 rung 6).** Let `e, w` be orthonormal,
`0 < r₁`, `q` bounded by `M` on the annulus `A = {r₁ ≤ ‖x - p‖ ≤ r₂}`, `τ` as in rung 5, and
`b` a `C²` flat amplitude solving the flat transport equation `Db·e + i Db·w = 0`
(e.g. `b = 1`, or `b(y) = e^{i⟨y,ξ⟩}` with `ξ ⊥ e, w`: `flatTransport_planeWave`). Then there is
`r ∈ L²(A)` with `‖r‖²_{L²(A)} ≤ (4C/τ²) ‖G‖²_{L²(A)}`, `G = sphCGOSource p q b` independent of
`τ`, such that `u = e^{τ(ψ_e + iψ_w)} (sphAmp p b + r)` solves `(-Δ + q) u = 0` against every
`C²` test function compactly supported in the open annulus. -/
theorem sph_cgo_exists {p e w : R3} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪e, w⟫ = 0)
    {r₁ r₂ M τ : ℝ} (hr₁ : 0 < r₁) (hM : 0 ≤ M)
    (hτ : 3 * Real.sqrt 3 * (‖p‖ + 1 / r₁) ≤ τ)
    (hτq : 4 * sphCarlemanConst p r₁ r₂ * M ^ 2 ≤ τ ^ 2)
    {q : R3 → ℂ} (hq_meas : AEStronglyMeasurable q volume)
    (hq_bd : ∀ x, r₁ ≤ ‖x - p‖ → ‖x - p‖ ≤ r₂ → ‖q x‖ ≤ M)
    {b : R3 → ℂ} (hb : ContDiff ℝ 2 b) (htr : ∀ y, flatTransport e w b y = 0) :
    ∃ r : R3 → ℂ, MemLp r 2 (volume.restrict (sphAnnulus p r₁ r₂)) ∧
      (∫ x in sphAnnulus p r₁ r₂, ‖r x‖ ^ 2) ≤
        (4 * sphCarlemanConst p r₁ r₂ / τ ^ 2) *
          ∫ x in sphAnnulus p r₁ r₂, ‖sphCGOSource p q b x‖ ^ 2 ∧
      ∀ χ : R3 → ℂ, ContDiff ℝ 2 χ → HasCompactSupport χ →
        tsupport χ ⊆ sphAnnulusOpen p r₁ r₂ →
        ∫ x in sphAnnulus p r₁ r₂,
            sphExp p e w τ x * (sphAmp p b x + r x) * (-laplacian χ x + q x * χ x) = 0 := by
  set A := sphAnnulus p r₁ r₂ with hA_def
  set μ : Measure R3 := volume.restrict A with hμ_def
  have hA : MeasurableSet A := measurableSet_sphAnnulus p r₁ r₂
  have hn : ‖e‖ = ‖w‖ := by rw [he, hw]
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  -- bounds on the annulus
  obtain ⟨Cb, hCb⟩ := (isCompact_closedBall p (1 / r₁)).exists_bound_of_continuousOn
    hb.continuous.continuousOn
  obtain ⟨Cl, hCl⟩ := (isCompact_closedBall p (1 / r₁)).exists_bound_of_continuousOn
    (NovikovKernelFreeHelmholtz3D.continuous_laplacian hb).continuousOn
  set BE : ℝ := Real.exp (τ * (1 / r₁)) with hBE
  have hE_bd : ∀ x ∈ A, ‖sphExp p e w τ x‖ ≤ BE := fun x hx => by
    rw [norm_sphExp]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (kelvinLinWeight_le he hr₁ hx.1) hτ0.le)
  have hkA : ∀ x ∈ A, 0 ≤ kAmp p x ∧ kAmp p x ≤ 1 / r₁ := fun x hx =>
    ⟨inv_nonneg.2 (norm_nonneg _), kAmp_le hr₁ hx.1⟩
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb p (Metric.mem_closedBall_self (by positivity)))
  have hCl0 : 0 ≤ Cl := (norm_nonneg _).trans (hCl p (Metric.mem_closedBall_self (by positivity)))
  have ha_bd : ∀ x ∈ A, ‖sphAmp p b x‖ ≤ 1 / r₁ * Cb := fun x hx => by
    rw [sphAmp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hkA x hx).1]
    exact mul_le_mul (hkA x hx).2 (hCb _ (kelvin_mem_closedBall hr₁ hx.1)) (norm_nonneg _)
      (by positivity)
  have hlb_bd : ∀ x ∈ A, ‖((kAmp p x ^ 5 : ℝ) : ℂ) * laplacian b (kelvin p 1 x)‖ ≤
      (1 / r₁) ^ 5 * Cl := fun x hx => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hkA x hx).1 5)]
    exact mul_le_mul (pow_le_pow_left₀ (hkA x hx).1 (hkA x hx).2 5)
      (hCl _ (kelvin_mem_closedBall hr₁ hx.1)) (norm_nonneg _) (by positivity)
  set CG : ℝ := M * (1 / r₁ * Cb) + (1 / r₁) ^ 5 * Cl with hCG
  have hG_bd : ∀ x ∈ A, ‖sphCGOSource p q b x‖ ≤ CG := fun x hx => by
    rw [sphCGOSource]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (hlb_bd x hx))
    rw [norm_mul]
    exact mul_le_mul (hq_bd x hx.1 hx.2) (ha_bd x hx) (norm_nonneg _) hM
  have hlapb_meas : Measurable (fun x => laplacian b (kelvin p 1 x)) :=
    (NovikovKernelFreeHelmholtz3D.continuous_laplacian hb).measurable.comp (measurable_kelvin p 1)
  have hG_meas : AEStronglyMeasurable (sphCGOSource p q b) μ :=
    (hq_meas.restrict.mul (measurable_sphAmp p hb.continuous).aestronglyMeasurable).sub
      ((Complex.measurable_ofReal.comp ((measurable_kAmp p).pow_const 5)).mul
        hlapb_meas).aestronglyMeasurable
  -- the remainder source
  set Θ : R3 → ℂ := fun x => Complex.exp (Complex.I * ((τ * kelvinLinWeight p w x : ℝ) : ℂ))
    with hΘ
  have hΘ_norm : ∀ x, ‖Θ x‖ = 1 := fun x => by
    change ‖Complex.exp (Complex.I * ((τ * kelvinLinWeight p w x : ℝ) : ℂ))‖ = 1
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hΘ_meas : Measurable Θ :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (measurable_const.mul (measurable_kelvinLinWeight p w))))
  set F : R3 → ℂ := fun x => -(Θ x * sphCGOSource p q b x) with hF_def
  have hF_mem : MemLp F 2 μ := by
    refine MemLp.of_bound (hΘ_meas.aestronglyMeasurable.mul hG_meas).neg CG ?_
    refine (ae_restrict_iff' hA).2 (Filter.Eventually.of_forall fun x hx => ?_)
    rw [hF_def, norm_neg, norm_mul, hΘ_norm, one_mul]; exact hG_bd x hx
  obtain ⟨r', hr'_mem, hr'_bd, hr'_eq⟩ :=
    sph_cgo_rem_exists he hr₁ hM hτ hτq hq_meas hq_bd hF_mem
  set r : R3 → ℂ := fun x => Complex.exp (-(Complex.I * ((τ * kelvinLinWeight p w x : ℝ) : ℂ))) *
    r' x with hr_def
  have hΘr : ∀ x, Θ x * r x = r' x := fun x => by
    rw [hΘ, hr_def, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hr_norm : ∀ x, ‖r x‖ = ‖r' x‖ := fun x => by
    have h1 : ‖Complex.exp (-(Complex.I * ((τ * kelvinLinWeight p w x : ℝ) : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    change ‖Complex.exp (-(Complex.I * ((τ * kelvinLinWeight p w x : ℝ) : ℂ))) * r' x‖ = _
    rw [norm_mul, h1, one_mul]
  refine ⟨r, ?_, ?_, ?_⟩
  · refine hr'_mem.norm.mono' ?_ (Filter.Eventually.of_forall fun x => by rw [hr_norm])
    exact (Complex.measurable_exp.comp (Complex.measurable_ofReal.comp (measurable_const.mul
      (measurable_kelvinLinWeight p w)) |>.const_mul Complex.I |>.neg)).aestronglyMeasurable.mul
      hr'_mem.aestronglyMeasurable
  · have h1 : ∫ x in A, ‖r x‖ ^ 2 = ∫ x in A, ‖r' x‖ ^ 2 := by simp_rw [hr_norm]
    have h2 : ∫ x in A, ‖F x‖ ^ 2 = ∫ x in A, ‖sphCGOSource p q b x‖ ^ 2 := by
      congr 1; funext x; rw [hF_def, norm_neg, norm_mul, hΘ_norm, one_mul]
    rw [h1, ← h2]; exact hr'_bd
  · intro χ hχ hcs hs
    obtain ⟨C1, hC1⟩ := (NovikovKernelFreeHelmholtz3D.hasCompactSupport_laplacian hcs
      ).exists_bound_of_continuous (NovikovKernelFreeHelmholtz3D.continuous_laplacian hχ)
    obtain ⟨C2, hC2⟩ := hcs.exists_bound_of_continuous hχ.continuous
    have hlapχ_meas : AEStronglyMeasurable (laplacian χ) μ :=
      (NovikovKernelFreeHelmholtz3D.continuous_laplacian hχ).aestronglyMeasurable
    have hχ_meas : AEStronglyMeasurable χ μ := hχ.continuous.aestronglyMeasurable
    have hS_meas : AEStronglyMeasurable (sphExp p e w τ) μ :=
      (measurable_sphExp p e w τ).aestronglyMeasurable
    have ha_meas : AEStronglyMeasurable (sphAmp p b) μ :=
      (measurable_sphAmp p hb.continuous).aestronglyMeasurable
    set E : R3 → ℂ := fun x => ((Real.exp (τ * kelvinLinWeight p e x) : ℝ) : ℂ) with hE_def
    have hsplit : ∀ x, sphExp p e w τ x * (sphAmp p b x + r x) * (-laplacian χ x + q x * χ x) =
        -(sphExp p e w τ x * sphAmp p b x * laplacian χ x) +
          sphExp p e w τ x * sphAmp p b x * q x * χ x +
          (E x * r' x) * (-laplacian χ x + q x * χ x) := fun x => by
      have : sphExp p e w τ x * r x = E x * r' x := by
        rw [sphExp_eq_mul, ← hΘr x, hE_def]; ring
      linear_combination (-laplacian χ x + q x * χ x) * this
    have hI1 : Integrable (fun x => sphExp p e w τ x * sphAmp p b x * laplacian χ x) μ :=
      integrable_of_bdd_on ((hS_meas.mul ha_meas).mul hlapχ_meas) (BE * (1 / r₁ * Cb) * C1)
        fun x hx => by
          rw [norm_mul, norm_mul]
          exact mul_le_mul (mul_le_mul (hE_bd x hx) (ha_bd x hx) (norm_nonneg _)
            (Real.exp_pos _).le) (hC1 x) (norm_nonneg _) (by positivity)
    have hI2 : Integrable (fun x => sphExp p e w τ x * sphAmp p b x * q x * χ x) μ :=
      integrable_of_bdd_on (((hS_meas.mul ha_meas).mul hq_meas.restrict).mul hχ_meas)
        (BE * (1 / r₁ * Cb) * M * C2) fun x hx => by
          rw [norm_mul, norm_mul, norm_mul]
          refine mul_le_mul (mul_le_mul (mul_le_mul (hE_bd x hx) (ha_bd x hx) (norm_nonneg _)
            (Real.exp_pos _).le) (hq_bd x hx.1 hx.2) (norm_nonneg _) (by positivity)) (hC2 x)
            (norm_nonneg _) (by positivity)
    have hEbd : ∀ x ∈ A, ‖E x‖ ≤ BE := fun x hx => by
      change ‖((Real.exp (τ * kelvinLinWeight p e x) : ℝ) : ℂ)‖ ≤ BE
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← norm_sphExp (w := w)]
      exact hE_bd x hx
    have hI3 : Integrable (fun x => (E x * r' x) * (-laplacian χ x + q x * χ x)) μ := by
      have hm : MemLp (fun x => E x * (-laplacian χ x + q x * χ x)) 2 μ := by
        refine MemLp.of_bound ((Complex.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (measurable_kelvinLinWeight p e)))).aestronglyMeasurable.mul
          (hlapχ_meas.neg.add (hq_meas.restrict.mul hχ_meas))) (BE * (C1 + M * C2)) ?_
        refine (ae_restrict_iff' hA).2 (Filter.Eventually.of_forall fun x hx => ?_)
        rw [norm_mul]
        refine mul_le_mul (hEbd x hx) ?_ (norm_nonneg _) (Real.exp_pos _).le
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_mul]
        exact add_le_add (hC1 x) (mul_le_mul (hq_bd x hx.1 hx.2) (hC2 x) (norm_nonneg _) hM)
      have := hr'_mem.integrable_mul hm
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring
    have hI4 : Integrable (fun x => ((kAmp p x ^ 5 : ℝ) : ℂ) * sphExp p e w τ x *
        laplacian b (kelvin p 1 x) * χ x) μ :=
      integrable_of_bdd_on ((((Complex.measurable_ofReal.comp
        ((measurable_kAmp p).pow_const 5)).aestronglyMeasurable.mul hS_meas).mul
        hlapb_meas.aestronglyMeasurable).mul hχ_meas) ((1 / r₁) ^ 5 * Cl * BE * C2)
        fun x hx => by
          have h := hlb_bd x hx
          rw [norm_mul] at h
          rw [norm_mul, norm_mul, norm_mul]
          calc ‖((kAmp p x ^ 5 : ℝ) : ℂ)‖ * ‖sphExp p e w τ x‖ * ‖laplacian b (kelvin p 1 x)‖ *
                ‖χ x‖ = (‖((kAmp p x ^ 5 : ℝ) : ℂ)‖ * ‖laplacian b (kelvin p 1 x)‖) *
                  ‖sphExp p e w τ x‖ * ‖χ x‖ := by ring
            _ ≤ (1 / r₁) ^ 5 * Cl * BE * C2 :=
              mul_le_mul (mul_le_mul h (hE_bd x hx) (norm_nonneg _) (by positivity)) (hC2 x)
                (norm_nonneg _) (by positivity)
    have hrem := hr'_eq χ hχ hcs hs
    have hibp := integral_sphCGO_mul_laplacian hn ho τ hr₁ hb htr hχ hcs hs
    have hrhs : ∀ x, (((Real.exp (τ * kelvinLinWeight p e x) : ℝ) : ℂ) * F x) * χ x =
        -(sphExp p e w τ x * sphAmp p b x * q x * χ x) +
          ((kAmp p x ^ 5 : ℝ) : ℂ) * sphExp p e w τ x * laplacian b (kelvin p 1 x) * χ x :=
      fun x => by
        simp only [hF_def, hΘ, sphCGOSource, sphExp_eq_mul]; ring
    simp_rw [hsplit]
    have e1 := integral_add (hI1.neg.add hI2) hI3
    have e2 := integral_add hI1.neg hI2
    have e3' := integral_add hI2.neg hI4
    simp only [Pi.add_apply, Pi.neg_apply, integral_neg] at e1 e2 e3'
    rw [e1, e2, hrem, integral_congr_ae (Filter.Eventually.of_forall hrhs)]
    rw [e3']
    change -(∫ x in A, sphExp p e w τ x * sphAmp p b x * laplacian χ x) + _ +
      (-(∫ x in A, sphExp p e w τ x * sphAmp p b x * q x * χ x) + _) = 0
    rw [hibp]; ring

end MathlibExt.Analysis.Scattering.SphericalKelvinCGO3D
