/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D

/-!
# Two-contrast identity and dual Runge density in `ℝ²` (DT link 5, rung R5f, part 1)

For the 2D Lippmann–Schwinger operator `V = V_k η` on `L²(X)` (`lsOp2D`, rung R5e-1) and its
resolvent `T = (1 - V)⁻¹`, this file proves the two facts that turn equal plane-wave far fields
into orthogonality relations (the 2D analogue of the 3D link-2 route of atlas-lean #747).

## Main results

* `integral_mul_greenX_comm`: `∫_X p (G q) = ∫_X q (G p)` for `p, q ∈ L²(X)`,
  `G q = ∫_X Φ_k(· - y) q(y) dy`
  (Fubini with the `L²` bound of `Φ_k` on balls).
* `pair_lsOp2D_comm`, `pair_inverse_comm`: `V` and `T` are symmetric for the bilinear form
  `⟨a, b⟩_η = ∫_X η a b` (bounded `η`).
* `lsFarField2D_eq_integral`: the far field is `c_k k² ∫_X η u e^{-ik⟨θ,·⟩}`.
* **`twoContrast_identity2D`**: for non-resonant bounded `η₁, η₂` and unit `θ, θ'`,
  `A₁(θ', θ) - A₂(θ', θ) = c_k k² ∫_X (η₁ - η₂) u₁(·, θ) u₂(·, -θ')`.
* **`dualRunge2D`**: if `g ∈ L²(X)` is orthogonal (bilinearly) to every plane-wave total field
  `T e^{ik⟨d,·⟩}`, `|d| = 1`, then there is `w ∈ L²(ℝ²)`, vanishing outside `closedBall 0 R`, with
  `(Δ + k²(1 + 1_X η)) w = -1_X g` very weakly. (Transposed Lippmann–Schwinger solution
  `s = g + η T(V₀ g)`, `w = Φ_k * s`; its far field is `c_k ∫_X g T(e^{-ik⟨θ,·⟩}) = 0`, so Rellich
  makes `w` vanish outside the ball.)

Non-resonance `IsUnit (1 - V)` is a hypothesis here; for passive bounded `η` it is discharged in
`PlaneWaveFarFieldUniqueness2D` from rungs R5e-2/R5e-3.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace
open MeasureTheory Complex Filter Topology Set Metric Laplacian
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.HelmholtzGreenUniqueness2D
open MathlibExt.Analysis.Scattering.RellichVolumePotential2D (rellich_volumePotential2D
  farFieldCoeff2D_ne_zero)
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.RungeDensity2D

/-! ### The Green operator on `X` and its symmetry -/

section Green

variable {k : ℝ} {X : Set R2} {R : ℝ}

/-- `(G_X f)(x) = ∫_X Φ_k(x - y) f(y) dy`. -/
def greenX (k : ℝ) (X : Set R2) (f : R2 → ℂ) (x : R2) : ℂ := ∫ y in X, green2D k (x - y) * f y

/-- Cauchy–Schwarz with the `L²` bound on translates of `Φ_k`. -/
theorem lintegral_green_mul_le (hXsub : X ⊆ closedBall (0 : R2) R) {p : R2 → ℂ}
    (hp : AEStronglyMeasurable p (volX X)) {x : R2} (hx : ‖x‖ ≤ R) :
    ∫⁻ y in X, ‖green2D k (x - y)‖ₑ * ‖p y‖ₑ ≤
      greenL2Mass k R ^ (1 / 2 : ℝ) * eLpNorm p 2 (volX X) := by
  have hfm : AEMeasurable (fun y => ‖green2D k (x - y)‖ₑ) (volX X) :=
    ((measurable_green2D k).comp (measurable_const.sub measurable_id)).eNorm.aemeasurable
  have hf2 : ∫⁻ y in X, ‖green2D k (x - y)‖ₑ ^ (2 : ℝ) ≤ greenL2Mass k R := by
    simp_rw [green2D_sub_comm k x]
    exact lintegral_green2D_sub_sq_le hXsub hx
  have hs2 : (∫⁻ y in X, ‖p y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = eLpNorm p 2 (volX X) := by
    rw [← eLpNorm_two_rpow_eq hp, ← ENNReal.rpow_mul]; norm_num
  calc ∫⁻ y in X, ‖green2D k (x - y)‖ₑ * ‖p y‖ₑ
      = ∫⁻ y in X, ((fun y => ‖green2D k (x - y)‖ₑ) * fun y => ‖p y‖ₑ) y := rfl
    _ ≤ (∫⁻ y in X, ‖green2D k (x - y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫⁻ y in X, ‖p y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hfm hp.eNorm
    _ ≤ greenL2Mass k R ^ (1 / 2 : ℝ) * eLpNorm p 2 (volX X) := by
        rw [hs2]; gcongr

theorem integrable_green_mul (hk : 0 < k) (hXsub : X ⊆ closedBall (0 : R2) R) {p : R2 → ℂ}
    (hp : MemLp p 2 (volX X)) {x : R2} (hx : ‖x‖ ≤ R) :
    Integrable (fun y => green2D k (x - y) * p y) (volX X) := by
  refine ⟨(((measurable_green2D k).comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable).mul hp.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [eNorm_mul]
  refine (lintegral_green_mul_le hXsub hp.aestronglyMeasurable hx).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (greenL2Mass_lt_top hk R).ne) hp.eLpNorm_lt_top

theorem integrable_green_prod (hk : 0 < k) (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R2) R) {p q : R2 → ℂ}
    (hp : MemLp p 2 (volX X)) (hq : MemLp q 2 (volX X)) :
    Integrable (fun z : R2 × R2 => p z.1 * (green2D k (z.1 - z.2) * q z.2))
      ((volX X).prod (volX X)) := by
  have := isFiniteMeasure_volX hXsub
  have hm : AEStronglyMeasurable (fun z : R2 × R2 => p z.1 * (green2D k (z.1 - z.2) * q z.2))
      ((volX X).prod (volX X)) :=
    hp.aestronglyMeasurable.comp_fst.mul
      ((((measurable_green2D k).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
        hq.aestronglyMeasurable.comp_snd)
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  set C := greenL2Mass k R ^ (1 / 2 : ℝ) * eLpNorm q 2 (volX X)
  have hCt : C < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (greenL2Mass_lt_top hk R).ne) hq.eLpNorm_lt_top
  have hC : ∀ᵐ x ∂volX X, ∫⁻ y, ‖green2D k (x - y)‖ₑ * ‖q y‖ₑ ∂volX X ≤ C := by
    filter_upwards [ae_restrict_mem hX] with x hx
    exact lintegral_green_mul_le hXsub hq.aestronglyMeasurable (by simpa using hXsub hx)
  have hp1 : ∫⁻ x, ‖p x‖ₑ ∂volX X < ⊤ := by
    have := (hp.integrable one_le_two).hasFiniteIntegral
    rwa [hasFiniteIntegral_iff_eNorm] at this
  have hqm : AEMeasurable (fun y => ‖q y‖ₑ) (volX X) := hq.aestronglyMeasurable.eNorm
  calc ∫⁻ z, ‖p z.1 * (green2D k (z.1 - z.2) * q z.2)‖ₑ ∂(volX X).prod (volX X)
      = ∫⁻ x, ∫⁻ y, ‖p (x, y).1 * (green2D k ((x, y).1 - (x, y).2) * q (x, y).2)‖ₑ
          ∂volX X ∂volX X := lintegral_prod _ hm.eNorm
    _ = ∫⁻ x, ‖p x‖ₑ * ∫⁻ y, ‖green2D k (x - y)‖ₑ * ‖q y‖ₑ ∂volX X ∂volX X := by
        refine lintegral_congr fun x => ?_
        simp only [eNorm_mul]
        exact lintegral_const_mul'' _ ((((measurable_green2D k).comp
          (measurable_const.sub measurable_id)).eNorm.aemeasurable).mul hqm)
    _ ≤ ∫⁻ x, ‖p x‖ₑ * C ∂volX X := lintegral_mono_ae (hC.mono fun x hx => by gcongr)
    _ = (∫⁻ x, ‖p x‖ₑ ∂volX X) * C := lintegral_mul_const' _ _ hCt.ne
    _ < ⊤ := ENNReal.mul_lt_top hp1 hCt

/-- **Symmetry of the Green operator on `X`:** `∫_X p (G_X q) = ∫_X q (G_X p)`. -/
theorem integral_mul_greenX_comm (hk : 0 < k) (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R2) R) {p q : R2 → ℂ}
    (hp : MemLp p 2 (volX X)) (hq : MemLp q 2 (volX X)) :
    ∫ x in X, p x * greenX k X q x = ∫ x in X, q x * greenX k X p x := by
  have h1 := integrable_green_prod hk hX hXsub hp hq
  have hsw := integral_integral_swap (f := fun x y => p x * (green2D k (x - y) * q y)) h1
  calc ∫ x in X, p x * greenX k X q x
      = ∫ x in X, ∫ y in X, p x * (green2D k (x - y) * q y) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [greenX]; rw [integral_const_mul]
    _ = ∫ y in X, ∫ x in X, p x * (green2D k (x - y) * q y) := hsw
    _ = ∫ y in X, q y * greenX k X p y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [greenX]; rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [green2D_sub_comm k x y]; ring

end Green

/-! ### Bilinear symmetry of `V` and of `(1 - V)⁻¹` -/

section Symmetry

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ closedBall (0 : R2) R)

/-- The bilinear pairing `⟨a, b⟩_η = ∫_X η a b`. -/
def pairL (X : Set R2) (η a b : Lp ℂ 2 (volX X)) : ℂ := ∫ x in X, η x * a x * b x

theorem memLp_mul_of_bdd {η : Lp ℂ 2 (volX X)} {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) {a : R2 → ℂ} (ha : MemLp a 2 (volX X)) :
    MemLp (fun x => (η : R2 → ℂ) x * a x) 2 (volX X) := by
  refine ha.of_le_mul (c := B) ((Lp.aestronglyMeasurable η).mul ha.aestronglyMeasurable) ?_
  filter_upwards [hB] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

theorem integrable_pairL {η : Lp ℂ 2 (volX X)} {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (a b : Lp ℂ 2 (volX X)) :
    Integrable (fun x => (η : R2 → ℂ) x * a x * b x) (volX X) :=
  (memLp_mul_of_bdd hB (Lp.memLp a)).integrable_mul (Lp.memLp b)

theorem pairL_comm (η a b : Lp ℂ 2 (volX X)) : pairL X η a b = pairL X η b a := by
  unfold pairL
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)

theorem pairL_add_right {η : Lp ℂ 2 (volX X)} {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (a b c : Lp ℂ 2 (volX X)) :
    pairL X η a (b + c) = pairL X η a b + pairL X η a c := by
  unfold pairL
  rw [← integral_add (integrable_pairL hB a b) (integrable_pairL hB a c)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add b c] with x hx
  rw [hx, Pi.add_apply]; ring

theorem pairL_add_left {η : Lp ℂ 2 (volX X)} {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (a b c : Lp ℂ 2 (volX X)) :
    pairL X η (a + b) c = pairL X η a c + pairL X η b c := by
  rw [pairL_comm, pairL_add_right hB, pairL_comm _ c, pairL_comm _ c]

/-- `V_k η f = k² G_X (η f)` a.e. on `X`. -/
theorem lsOp2D_ae_eq_greenX (η f : Lp ℂ 2 (volX X)) :
    ∀ᵐ x ∂volX X, lsOp2D hk hX hXsub η f x =
      ((k ^ 2 : ℝ) : ℂ) * greenX k X (fun y => (η : R2 → ℂ) y * f y) x := by
  filter_upwards [lsOp2D_ae_eq hk hX hXsub η f] with x hx
  rw [hx, greenX, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

include hk hX hXsub in
/-- **Cross symmetry:** `⟨a, V_{η'} f⟩_η = ⟨f, V_η a⟩_{η'}`
(Fubini and `Φ_k(x - y) = Φ_k(y - x)`). -/
theorem pairL_lsOp2D_cross {η η' : Lp ℂ 2 (volX X)} {B B' : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (hB' : ∀ᵐ y ∂volX X, ‖(η' : R2 → ℂ) y‖ ≤ B')
    (a f : Lp ℂ 2 (volX X)) :
    pairL X η a (lsOp2D hk hX hXsub η' f) = pairL X η' f (lsOp2D hk hX hXsub η a) := by
  have hp := memLp_mul_of_bdd hB (Lp.memLp a)
  have hq := memLp_mul_of_bdd hB' (Lp.memLp f)
  have hsym := integral_mul_greenX_comm hk hX hXsub hp hq
  unfold pairL
  calc ∫ x in X, (η : R2 → ℂ) x * a x * lsOp2D hk hX hXsub η' f x
      = ∫ x in X, ((k ^ 2 : ℝ) : ℂ) * ((η x * a x) *
          greenX k X (fun y => (η' : R2 → ℂ) y * f y) x) := by
        refine integral_congr_ae ?_
        filter_upwards [lsOp2D_ae_eq_greenX hk hX hXsub η' f] with x hx
        rw [hx]; ring
    _ = ((k ^ 2 : ℝ) : ℂ) * ∫ x in X, (η' x * f x) *
          greenX k X (fun y => (η : R2 → ℂ) y * a y) x := by
        rw [integral_const_mul, hsym]
    _ = ∫ x in X, (η' : R2 → ℂ) x * f x * lsOp2D hk hX hXsub η a x := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [lsOp2D_ae_eq_greenX hk hX hXsub η a] with x hx
        rw [hx]; ring

include hk hX hXsub in
/-- **The resolvent is `η`-symmetric:** `⟨(1 - V)⁻¹ f, a⟩_η = ⟨f, (1 - V)⁻¹ a⟩_η`. -/
theorem pairL_totalField2D_comm {η : Lp ℂ 2 (volX X)} {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (hU : IsUnit (1 - lsOp2D hk hX hXsub η))
    (f a : Lp ℂ 2 (volX X)) :
    pairL X η (totalField2D hk hX hXsub η f) a = pairL X η f (totalField2D hk hX hXsub η a) := by
  set F := totalField2D hk hX hXsub η f
  set A := totalField2D hk hX hXsub η a
  have hF : F = f + lsOp2D hk hX hXsub η F := totalField2D_eq hk hX hXsub η hU f
  have hA : A = a + lsOp2D hk hX hXsub η A := totalField2D_eq hk hX hXsub η hU a
  have e1 : pairL X η F A = pairL X η F a + pairL X η F (lsOp2D hk hX hXsub η A) := by
    conv_lhs => rw [hA]
    exact pairL_add_right hB _ _ _
  have e2 : pairL X η F A = pairL X η f A + pairL X η (lsOp2D hk hX hXsub η F) A := by
    conv_lhs => rw [hF]
    exact pairL_add_left hB _ _ _
  have e3 : pairL X η F (lsOp2D hk hX hXsub η A) = pairL X η (lsOp2D hk hX hXsub η F) A := by
    rw [pairL_lsOp2D_cross hk hX hXsub hB hB, pairL_comm]
  rw [e3] at e1
  exact add_right_cancel (e1.symm.trans e2)

end Symmetry

/-! ### Far fields as pairings, and the two-contrast identity -/

section TwoContrast

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ closedBall (0 : R2) R)

theorem planeWave2D_neg (k : ℝ) (θ y : R2) :
    planeWave2D k (-θ) y = Complex.exp (((-(k * ⟪θ, y⟫)) : ℝ) * I) := by
  simp [planeWave2D, inner_neg_left]

theorem incidentPlaneWave2D_ae_eq (k : ℝ) (d : R2) :
    (incidentPlaneWave2D hXsub k d : R2 → ℂ) =ᵐ[volX X] planeWave2D k d :=
  MemLp.coeFn_toLp _

include hX in
/-- The far field of a source supported in `X`, as an integral over `X` against `e^{-ik⟨θ,·⟩}`. -/
theorem farField2D_indicator (k : ℝ) (h : R2 → ℂ) (θ : R2) :
    farField2D k (X.indicator h) θ =
      farFieldCoeff2D k * ∫ y in X, planeWave2D k (-θ) y * h y := by
  rw [farField2D, ← integral_indicator hX]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ X
  · simp [Set.indicator_of_mem hy, planeWave2D_neg]
  · simp [Set.indicator_of_notMem hy]

include hX in
/-- **The far field as a pairing:** `A(θ) = c_k k² ⟨u, e^{-ik⟨θ,·⟩}⟩_η`. -/
theorem lsFarField2D_eq_pairL (η u : Lp ℂ 2 (volX X)) (θ : R2) :
    lsFarField2D k η u θ = farFieldCoeff2D k * (((k ^ 2 : ℝ) : ℂ) *
      pairL X η u (incidentPlaneWave2D hXsub k (-θ))) := by
  rw [lsFarField2D, lsSource2D, farField2D_indicator hX]
  congr 1
  rw [pairL, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [incidentPlaneWave2D_ae_eq hXsub k (-θ)] with y hy
  rw [hy]; ring

include hk hX hXsub in
/-- **Two-contrast identity (2D).** For bounded non-resonant `η₁, η₂` on `X`, with
`uⱼ(·, d) = (1 - V_k ηⱼ)⁻¹ e^{ik⟨d,·⟩}`:
`A₁(θ', θ) - A₂(θ', θ) = c_k k² ∫_X (η₁ - η₂) u₁(·, θ) u₂(·, -θ')`. -/
theorem twoContrast_identity2D {η₁ η₂ : Lp ℂ 2 (volX X)} {B₁ B₂ : ℝ}
    (hB₁ : ∀ᵐ y ∂volX X, ‖(η₁ : R2 → ℂ) y‖ ≤ B₁) (hB₂ : ∀ᵐ y ∂volX X, ‖(η₂ : R2 → ℂ) y‖ ≤ B₂)
    (hU₁ : IsUnit (1 - lsOp2D hk hX hXsub η₁)) (hU₂ : IsUnit (1 - lsOp2D hk hX hXsub η₂))
    (θ θ' : R2) :
    lsFarField2D k η₁ (totalField2D hk hX hXsub η₁ (incidentPlaneWave2D hXsub k θ)) θ' -
        lsFarField2D k η₂ (totalField2D hk hX hXsub η₂ (incidentPlaneWave2D hXsub k θ)) θ' =
      farFieldCoeff2D k * (((k ^ 2 : ℝ) : ℂ) * ∫ x in X, ((η₁ : R2 → ℂ) x - η₂ x) *
        totalField2D hk hX hXsub η₁ (incidentPlaneWave2D hXsub k θ) x *
        totalField2D hk hX hXsub η₂ (incidentPlaneWave2D hXsub k (-θ')) x) := by
  set a := incidentPlaneWave2D hXsub k θ
  set a' := incidentPlaneWave2D hXsub k (-θ')
  set u₁ := totalField2D hk hX hXsub η₁ a
  set u₂ := totalField2D hk hX hXsub η₂ a'
  have h1 : u₁ = a + lsOp2D hk hX hXsub η₁ u₁ := totalField2D_eq hk hX hXsub η₁ hU₁ a
  have h2 : u₂ = a' + lsOp2D hk hX hXsub η₂ u₂ := totalField2D_eq hk hX hXsub η₂ hU₂ a'
  have hdiff : ∫ x in X, ((η₁ : R2 → ℂ) x - η₂ x) * u₁ x * u₂ x =
      pairL X η₁ u₁ u₂ - pairL X η₂ u₂ u₁ := by
    unfold pairL
    rw [← integral_sub (integrable_pairL hB₁ u₁ u₂) (integrable_pairL hB₂ u₂ u₁)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have e1 : pairL X η₁ u₁ u₂ = pairL X η₁ u₁ a' + pairL X η₁ u₁ (lsOp2D hk hX hXsub η₂ u₂) := by
    conv_lhs => rw [h2]
    exact pairL_add_right hB₁ _ _ _
  have e2 : pairL X η₂ u₂ u₁ = pairL X η₂ u₂ a + pairL X η₂ u₂ (lsOp2D hk hX hXsub η₁ u₁) := by
    conv_lhs => rw [h1]
    exact pairL_add_right hB₂ _ _ _
  have ecross := pairL_lsOp2D_cross hk hX hXsub hB₁ hB₂ u₁ u₂
  have e3 : pairL X η₂ (totalField2D hk hX hXsub η₂ a) a' = pairL X η₂ u₂ a := by
    rw [pairL_totalField2D_comm hk hX hXsub hB₂ hU₂, pairL_comm]
  rw [lsFarField2D_eq_pairL hX hXsub, lsFarField2D_eq_pairL hX hXsub, hdiff, e1, e2, ecross, e3]
  ring

include hk hX hXsub in
/-- **Equal plane-wave far fields give orthogonality of products of total fields:** if
`A₁(θ', θ) = A₂(θ', θ)` for all unit `θ, θ'`, then `∫_X (η₁ - η₂) u₁(·, θ) u₂(·, d) = 0` for all
unit `θ, d`. -/
theorem integral_sub_mul_totalField_eq_zero {η₁ η₂ : Lp ℂ 2 (volX X)} {B₁ B₂ : ℝ}
    (hB₁ : ∀ᵐ y ∂volX X, ‖(η₁ : R2 → ℂ) y‖ ≤ B₁) (hB₂ : ∀ᵐ y ∂volX X, ‖(η₂ : R2 → ℂ) y‖ ≤ B₂)
    (hU₁ : IsUnit (1 - lsOp2D hk hX hXsub η₁)) (hU₂ : IsUnit (1 - lsOp2D hk hX hXsub η₂))
    (hff : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
      lsFarField2D k η₁ (totalField2D hk hX hXsub η₁ (incidentPlaneWave2D hXsub k θ)) θ' =
        lsFarField2D k η₂ (totalField2D hk hX hXsub η₂ (incidentPlaneWave2D hXsub k θ)) θ')
    {θ d : R2} (hθ : ‖θ‖ = 1) (hd : ‖d‖ = 1) :
    ∫ x in X, ((η₁ : R2 → ℂ) x - η₂ x) *
        totalField2D hk hX hXsub η₁ (incidentPlaneWave2D hXsub k θ) x *
        totalField2D hk hX hXsub η₂ (incidentPlaneWave2D hXsub k d) x = 0 := by
  have h := twoContrast_identity2D hk hX hXsub hB₁ hB₂ hU₁ hU₂ θ (-d)
  rw [neg_neg, hff θ (-d) hθ (by rw [norm_neg, hd]), sub_self] at h
  have hc : farFieldCoeff2D k * ((k ^ 2 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (farFieldCoeff2D_ne_zero hk) (by exact_mod_cast (pow_pos hk 2).ne')
  have h' : farFieldCoeff2D k * ((k ^ 2 : ℝ) : ℂ) * ∫ x in X, ((η₁ : R2 → ℂ) x - η₂ x) *
        totalField2D hk hX hXsub η₁ (incidentPlaneWave2D hXsub k θ) x *
        totalField2D hk hX hXsub η₂ (incidentPlaneWave2D hXsub k d) x = 0 := by
    rw [mul_assoc]; exact h.symm
  exact (mul_eq_zero.mp h').resolve_left hc

end TwoContrast

/-! ### Dual Runge density -/

section DualRunge

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ closedBall (0 : R2) R)

include hXsub in
theorem memLp_one_volX : MemLp (fun _ : R2 => (1 : ℂ)) 2 (volX X) := by
  have := isFiniteMeasure_volX hXsub
  exact memLp_const 1

/-- The constant `1` in `L²(X)`. -/
def oneLp : Lp ℂ 2 (volX X) := (memLp_one_volX hXsub).toLp _

theorem oneLp_ae_eq : (oneLp hXsub : R2 → ℂ) =ᵐ[volX X] fun _ => 1 := MemLp.coeFn_toLp _

theorem oneLp_bdd : ∀ᵐ y ∂volX X, ‖(oneLp hXsub : R2 → ℂ) y‖ ≤ 1 := by
  filter_upwards [oneLp_ae_eq hXsub] with y hy
  simp [hy]

theorem pairL_oneLp (a b : Lp ℂ 2 (volX X)) :
    pairL X (oneLp hXsub) a b = ∫ x in X, a x * b x := by
  unfold pairL
  refine integral_congr_ae ?_
  filter_upwards [oneLp_ae_eq hXsub] with x hx
  simp [hx]

/-- The transposed Lippmann–Schwinger source `s = 1_X (g + η (1 - V)⁻¹ V₀ g)`, where `V₀ = V_k 1`;
it solves `s - k² η G_X s = g` on `X`. -/
def dualSource (η g : Lp ℂ 2 (volX X)) : R2 → ℂ :=
  X.indicator fun y => g y + η y *
    totalField2D hk hX hXsub η (lsOp2D hk hX hXsub (oneLp hXsub) g) y

include hk hX hXsub in
/-- **Far field of the dual potential:** `A[s](θ) = c_k ∫_X g · (1 - V)⁻¹ e^{-ik⟨θ,·⟩}`. -/
theorem farField2D_dualSource {η : Lp ℂ 2 (volX X)} {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (hU : IsUnit (1 - lsOp2D hk hX hXsub η))
    (g : Lp ℂ 2 (volX X)) (θ : R2) :
    farField2D k (dualSource hk hX hXsub η g) θ = farFieldCoeff2D k *
      ∫ x in X, g x * totalField2D hk hX hXsub η (incidentPlaneWave2D hXsub k (-θ)) x := by
  set one := oneLp hXsub
  set a := incidentPlaneWave2D hXsub k (-θ)
  set A := totalField2D hk hX hXsub η a
  set f := totalField2D hk hX hXsub η (lsOp2D hk hX hXsub one g)
  have hA : A = a + lsOp2D hk hX hXsub η A := totalField2D_eq hk hX hXsub η hU a
  have hsplit : ∫ y in X, planeWave2D k (-θ) y * (g y + η y * f y) =
      pairL X one g a + pairL X η f a := by
    rw [pairL_oneLp, pairL]
    refine (integral_congr_ae ?_).trans (integral_add
      ((Lp.memLp g).integrable_mul (Lp.memLp a) : Integrable (fun x => g x * a x) (volX X))
      (integrable_pairL hB f a))
    filter_upwards [incidentPlaneWave2D_ae_eq hXsub k (-θ)] with y hy
    rw [hy]; ring
  have h1 : pairL X η f a = pairL X one g (lsOp2D hk hX hXsub η A) := by
    rw [pairL_totalField2D_comm hk hX hXsub hB hU, pairL_comm,
      pairL_lsOp2D_cross hk hX hXsub (oneLp_bdd hXsub) hB g A]
  rw [dualSource, farField2D_indicator hX, hsplit, h1, ← pairL_add_right (oneLp_bdd hXsub), ← hA,
    pairL_oneLp]

include hk hX hXsub in
/-- **Dual Runge density (2D).** Let `η` be bounded and non-resonant on `X ⊆ closedBall 0 R`. If
`g ∈ L²(X)` satisfies `∫_X g u(·, d) = 0` for every plane-wave total field
`u(·, d) = (1 - V_k η)⁻¹ e^{ik⟨d,·⟩}`, `|d| = 1`, then there is `w ∈ L²(ℝ²)` vanishing outside
`closedBall 0 R` with `∫ w (Δφ + k²(1 + 1_X η) φ) = -∫_X g φ` for every smooth compactly supported
`φ`; i.e. `(Δ + k²(1 + 1_X η)) w = -1_X g`. Pairing with an arbitrary solution of the homogeneous
equation then shows that `g` is orthogonal to all of them (`PlaneWaveFarFieldUniqueness2D`). -/
theorem dualRunge2D (hR : 0 ≤ R) {η : Lp ℂ 2 (volX X)} {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) (hU : IsUnit (1 - lsOp2D hk hX hXsub η))
    (g : Lp ℂ 2 (volX X))
    (horth : ∀ d : R2, ‖d‖ = 1 →
      ∫ x in X, g x * totalField2D hk hX hXsub η (incidentPlaneWave2D hXsub k d) x = 0) :
    ∃ w : R2 → ℂ, MemLp w 2 ∧ (∀ x : R2, R < ‖x‖ → w x = 0) ∧
      ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∫ x, w x * (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : R2 → ℂ) x) * φ x) =
          -∫ x in X, g x * φ x := by
  have hfin := isFiniteMeasure_volX hXsub
  set one := oneLp hXsub
  set f := totalField2D hk hX hXsub η (lsOp2D hk hX hXsub one g)
  set h : R2 → ℂ := fun y => g y + η y * f y with hh_def
  set s := dualSource hk hX hXsub η g with hs_def
  have hsh : s = X.indicator h := rfl
  set w := volumePotential2D k s with hw_def
  have hηf : MemLp (fun y => (η : R2 → ℂ) y * f y) 2 (volX X) := memLp_mul_of_bdd hB (Lp.memLp f)
  have hh2 : MemLp h 2 (volX X) := (Lp.memLp g).add hηf
  have hs2 : MemLp s 2 := by
    rw [hsh, memLp_indicator_iff_restrict hX.nullMeasurableSet]; exact hh2
  have hs1 : Integrable s := by
    rw [hsh, integrable_indicator_iff hX]; exact hh2.integrable one_le_two
  have hnotX : ∀ y : R2, R < ‖y‖ → y ∉ X := fun y hy hyX => by
    have : ‖y‖ ≤ R := by simpa using hXsub hyX
    linarith
  have hsupp : ∀ y : R2, R < ‖y‖ → s y = 0 := fun y hy => by
    rw [hsh, Set.indicator_of_notMem (hnotX y hy)]
  have hff : ∀ θ : R2, ‖θ‖ = 1 → farField2D k s θ = 0 := fun θ hθ => by
    rw [hs_def, farField2D_dualSource hk hX hXsub hB hU, horth (-θ) (by rw [norm_neg, hθ]),
      mul_zero]
  have hw0 : ∀ x : R2, R < ‖x‖ → w x = 0 := fun x hx =>
    rellich_volumePotential2D hk hs1 hs2 hR hsupp hff hx
  have hwL2 : MemLp w 2 := memLp_volumePotential2D_of_eq_zero hk hs2 hsupp hw0
  refine ⟨w, hwL2, hw0, fun φ hφ hφc => ?_⟩
  -- `f = k² w` on `X`
  have hfeq : f = lsOp2D hk hX hXsub one g + lsOp2D hk hX hXsub η f :=
    totalField2D_eq hk hX hXsub η hU _
  have hfw : ∀ᵐ x ∂volX X, f x = ((k ^ 2 : ℝ) : ℂ) * w x := by
    have hgone : ∀ x, greenX k X (fun y => (one : R2 → ℂ) y * g y) x = greenX k X g x :=
      fun x => integral_congr_ae (by
        filter_upwards [oneLp_ae_eq hXsub] with y hy
        have hy' : (one : R2 → ℂ) y = 1 := hy
        rw [hy', one_mul])
    filter_upwards [lsOp2D_ae_eq_greenX hk hX hXsub one g, lsOp2D_ae_eq_greenX hk hX hXsub η f,
      Lp.coeFn_add (lsOp2D hk hX hXsub one g) (lsOp2D hk hX hXsub η f), ae_restrict_mem hX]
      with x h1 h2 h3 hxX
    have hxR : ‖x‖ ≤ R := by simpa using hXsub hxX
    have hwx : w x = greenX k X h x := by
      rw [hw_def, volumePotential2D, greenX, ← integral_indicator hX]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ X
      · simp [hsh, Set.indicator_of_mem hy]
      · simp [hsh, Set.indicator_of_notMem hy]
    have hadd : greenX k X h x = greenX k X g x +
        greenX k X (fun y => (η : R2 → ℂ) y * f y) x := by
      rw [greenX, greenX, greenX, ← integral_add (integrable_green_mul hk hXsub (Lp.memLp g) hxR)
        (integrable_green_mul hk hXsub hηf hxR)]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only [hh_def]; ring)
    calc f x = (lsOp2D hk hX hXsub one g + lsOp2D hk hX hXsub η f :
          Lp ℂ 2 (volX X)) x := by rw [← hfeq]
      _ = _ := by rw [h3, Pi.add_apply, h1, h2, hgone, hwx, hadd]; ring
  have hfw' : ∀ᵐ x, x ∈ X → f x = ((k ^ 2 : ℝ) : ℂ) * w x := (ae_restrict_iff' hX).1 hfw
  obtain ⟨hI, hval⟩ := integral_volumePotential2D_helmholtz hk hs1 hφ hφc
  obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hφm := hφ.continuous.aestronglyMeasurable (μ := volX X)
  have iηf : Integrable (X.indicator fun x => (η : R2 → ℂ) x * f x * φ x) := by
    rw [integrable_indicator_iff hX]
    exact (hηf.integrable one_le_two).mul_bdd hφm (Eventually.of_forall hM)
  have ig : Integrable (fun x => g x * φ x) (volX X) :=
    ((Lp.memLp g).integrable one_le_two).mul_bdd hφm (Eventually.of_forall hM)
  have hJ : (fun x => w x * ((k : ℂ) ^ 2 * X.indicator (η : R2 → ℂ) x * φ x)) =ᵐ[volume]
      X.indicator fun x => (η : R2 → ℂ) x * f x * φ x := by
    filter_upwards [hfw'] with x hx
    by_cases hxX : x ∈ X
    · simp only [Set.indicator_of_mem hxX, hx hxX]
      push_cast; ring
    · simp [Set.indicator_of_notMem hxX]
  have hsplit : (fun x => w x * (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : R2 → ℂ) x) * φ x)) =
      fun x => w x * (Δ φ x + (k : ℂ) ^ 2 * φ x) +
        w x * ((k : ℂ) ^ 2 * X.indicator (η : R2 → ℂ) x * φ x) := by
    funext x; ring
  have hI' : Integrable fun x => w x * (Δ φ x + (k : ℂ) ^ 2 * φ x) := hI
  have hval' : ∫ x, w x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = -∫ y, s y * φ y := hval
  have hsφ : ∫ y, s y * φ y = (∫ x in X, g x * φ x) + ∫ x in X, (η : R2 → ℂ) x * f x * φ x := by
    have iηfφ : Integrable (fun x => (η : R2 → ℂ) x * f x * φ x) (volX X) :=
      (hηf.integrable one_le_two).mul_bdd hφm (Eventually.of_forall hM)
    refine Eq.trans ?_ (integral_add ig iηfφ)
    rw [← integral_indicator hX]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hxX : x ∈ X
    · simp only [hsh, Set.indicator_of_mem hxX, hh_def]; ring
    · simp [hsh, Set.indicator_of_notMem hxX]
  rw [hsplit, integral_add hI' (iηf.congr hJ.symm), integral_congr_ae hJ, hval', hsφ,
    integral_indicator hX]
  ring

end DualRunge

end MathlibExt.Analysis.Scattering.RungeDensity2D
