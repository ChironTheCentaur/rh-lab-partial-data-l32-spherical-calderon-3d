/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact `d`-Dim Box Green's Identities, Alessandrini Identity, and Boundary CGO Representation

This file closes the **boundary-value / Calderón–Alessandrini–Sylvester–Uhlmann** link in the
central closed-form nonlinear diffraction tomography spine for **all spatial dimensions `d ≥ 3`**
(with the core box Green's identities valid for all `d = m + 1 ≥ 1`).

## Main Results

1. **Axis-Aligned Box Fubini & Directional Derivatives (`Section 1`):**
   - `boxCoordEquiv b : (Fin d → ℝ) ≃ᵐ Rd d` is measure-preserving and pulls `boxSetND b L` back
     to the coordinate cube `boxCube d L = (-L/2, L/2]^d`.
   - `integral_boxSetND_eq_iterated`: exact Fubini decomposition along any axis `j : Fin (m + 1)`
     splitting `∫_{x ∈ Q_L(b)} f(x) dx` into an outer integral over the `m`-dimensional face cube
     `(-L/2, L/2]^m` and an inner 1D interval integral over `[-L/2, L/2]`.
   - `hasDerivAt_comp_boxPoint`, `hasDerivAt_dirDeriv_comp_boxPoint`, and
     `laplacian_eq_sum_dirDeriv2`: exact first/second directional derivative identities along
     `t ↦ boxPoint b j t y = boxPoint b j 0 y + t • b j` for `ContDiff ℝ 2` functions.
2. **Exact `d`-Dim Green's First & Second Identities & Alessandrini Identity (`Section 2`):**
   - `box_greens_first_identity_ND`:
     $$\int_{Q_L(b)} \Bigl(u\,\Delta v + \sum_{j=0}^{m} (\partial_j u)(\partial_j v)\Bigr)\,dx
       = \mathrm{boxOutwardFluxND}(b, L, u, v).$$
   - `box_greens_second_identity_ND`:
     $$\int_{Q_L(b)} \bigl(u\,\Delta v - (\Delta u)\,v\bigr)\,dx
       = \mathrm{boxBoundaryFluxND}(b, L, u, v).$$
   - `box_helmholtz_greens_identity_ND` & `box_alessandrini_boundary_identity_ND`: for any `C²`
     solutions `(Δ + k²) u₁ + q₁ u₁ = 0` and `(Δ + k²) u₂ + q₂ u₂ = 0` on `Q_L(b)`,
     $$\int_{Q_L(b)} (q_1 - q_2)\,u_1\,u_2\,dx = \mathrm{boxBoundaryFluxND}(b, L, u_1, u_2).$$
3. **Boundary-to-Interior CGO Scattering Representation & Hähner Spectral Modes (`Section 3`):**
   - `cgo_scattering_eq_neg_boxBoundaryFlux_ND`: for EVERY `d ≥ 3`, evaluating Alessandrini's
     identity against the free CGO test wave `e^{-i ζ₁ · x}` (`(Δ + k²) e^{-i ζ₁ · x} = 0`)
     expresses the entire nonlinear volume scattering integral
     `∫_{Q_L(b)} e^{-i ζ₁ · x} q(x) u(x) dx = -boxBoundaryFluxND(b, L, e^{-i ζ₁ · (·)}, u)`
     purely as a boundary Cauchy/DtN flux integral over the `2d` faces of `∂Q_L(b)`!
   - `boxBoundaryFluxND_eq_of_matching_cauchy_data`: matching boundary Cauchy data `(u, ∂_ν u)`
     on `∂Q_L(b)` determines the interior CGO scattering integral identically.
   - `boxBoundaryFluxND_cgoPlaneWave_mul_shiftedMode`: links the boundary flux directly to the
     Hähner–Faddeev periodic torus eigenvalues `faddeevEigND`.
4. **First-Principles `2d`-Face Boundary Flux Bound & Alessandrini `L²` Recovery (`Section 4`):**
   - `norm_boxBoundaryFluxND_le`: `‖boxBoundaryFluxND b L u v‖ ≤ 2 d L^{d-1} (U₀ V₁ + U₁ V₀)`.
   - `norm_negCgoTestWave_face_le` & `norm_dirDeriv_negCgoTestWave_face_le`: dimension-free
     exponential face growth `exp((L/2) β(ξ, s))` for the CGO test wave `e^{-i ζ₁ · x}` on `∂Q_L`.
   - `boundary_dtn_noise_to_alessandrini_L2_ND`: feeds noisy boundary-flux CGO measurements into
     `FaddeevCGOInversionND.noisy_cgo_alessandrini_L2_log_stability_ND` at the sharp
     `O((log(1/δ))^{-(2α/(2α+d))})` `L²(ℝᵈ)` rate for all `d ≥ 3`!
   - `box_greens_alessandrini_dtn_capstone_ND`: unified grand capstone.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-! ### Section 1: Box coordinate decomposition, axis-aligned Fubini & directional derivatives -/

section BoxFubiniAndDerivatives

/-- Measurable coordinate equivalence `(Fin d → ℝ) ≃ᵐ Rd d` induced by orthonormal basis `b`. -/
def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv

theorem boxCoordEquiv_apply {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (c : Fin d → ℝ) :
    boxCoordEquiv b c = b.repr.symm (WithLp.toLp 2 c) := rfl

theorem boxCoordEquiv_inner {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (c : Fin d → ℝ)
    (j : Fin d) :
    ⟪b j, boxCoordEquiv b c⟫ = c j := by
  rw [boxCoordEquiv_apply, ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

theorem boxCoordEquiv_add {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (c₁ c₂ : Fin d → ℝ) :
    boxCoordEquiv b (c₁ + c₂) = boxCoordEquiv b c₁ + boxCoordEquiv b c₂ := by
  simp [boxCoordEquiv_apply]

theorem boxCoordEquiv_single {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d) (t : ℝ) :
    boxCoordEquiv b (Pi.single j t) = t • b j := by
  apply b.repr.injective
  ext i
  rw [boxCoordEquiv_apply, LinearIsometryEquiv.apply_symm_apply, map_smul, PiLp.smul_apply,
    b.repr_apply_apply, (orthonormal_iff_ite.mp b.orthonormal) i j]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem measurePreserving_boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) :
    MeasurePreserving (boxCoordEquiv b) volume volume :=
  b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin d))

/-- Centered coordinate cube `(-L/2, L/2]^d ⊆ (Fin d → ℝ)`. -/
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)

theorem measurableSet_boxCube (d : ℕ) (L : ℝ) : MeasurableSet (boxCube d L) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem volume_boxCube (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    volume (boxCube d L) = ENNReal.ofReal (L ^ d) := by
  unfold boxCube
  rw [volume_pi_pi, Real.volume_Ioc]
  have hsub : L / 2 - -L / 2 = L := by ring
  simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hL]

theorem preimage_boxCoordEquiv_boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) :
    boxCoordEquiv b ⁻¹' boxSetND b L = boxCube d L := by
  ext c
  simp only [Set.mem_preimage, boxSetND, Set.mem_ofPred_eq, boxCoordEquiv_inner, boxCube,
    Set.mem_univ_pi]

/-- Point in `ℝ^{m+1}` obtained by inserting coordinate `t` at axis `j` into transverse face
coordinates `y : Fin m → ℝ`, in orthonormal basis `b`. -/
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)

theorem boxPoint_eq_add_smul {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    (j : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    boxPoint b j t y = boxPoint b j 0 y + t • b j := by
  unfold boxPoint
  have hsplit : j.insertNth (α := fun _ => ℝ) t y =
      j.insertNth (α := fun _ => ℝ) (0 : ℝ) y + Pi.single (M := fun _ => ℝ) j t := by
    ext i
    rw [Pi.add_apply]
    refine Fin.succAboveCases j ?_ ?_ i
    · simp [Fin.insertNth_apply_same]
    · intro k
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
        Pi.single_eq_of_ne (Fin.succAbove_ne j k), add_zero]
  rw [hsplit, boxCoordEquiv_add, boxCoordEquiv_single]

theorem boxPoint_inner_same {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    (j : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    ⟪b j, boxPoint b j t y⟫ = t := by
  unfold boxPoint
  rw [boxCoordEquiv_inner, Fin.insertNth_apply_same]

theorem boxPoint_inner_succAbove {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    (j : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) (k : Fin m) :
    ⟪b (j.succAbove k), boxPoint b j t y⟫ = y k := by
  unfold boxPoint
  rw [boxCoordEquiv_inner, Fin.insertNth_apply_succAbove]

theorem continuous_boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    (j : Fin (m + 1)) (t : ℝ) :
    Continuous (fun y : Fin m → ℝ => boxPoint b j t y) := by
  have h1 : Continuous (fun y : Fin m → ℝ => j.insertNth (α := fun _ => ℝ) t y) := by
    refine continuous_pi fun i => ?_
    refine Fin.succAboveCases j ?_ ?_ i
    · simp only [Fin.insertNth_apply_same]; exact continuous_const
    · intro k; simp only [Fin.insertNth_apply_succAbove]; exact continuous_apply k
  exact b.repr.symm.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)).comp h1)

theorem hasDerivAt_boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    (j : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => boxPoint b j s y) (b j) t := by
  have hfun : (fun s : ℝ => boxPoint b j s y) = fun s : ℝ => boxPoint b j 0 y + s • b j :=
    funext fun s => boxPoint_eq_add_smul b j s y
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => s • b j) ((1 : ℝ) • b j) t :=
    (hasDerivAt_id t).smul_const (b j)
  simpa using h1.const_add (boxPoint b j 0 y)

/-- First directional derivative `∂_j f(x) = D f(x)(b j)` along basis vector `b j`. -/
def dirDeriv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    (f : Rd d → ℂ) (x : Rd d) : ℂ :=
  fderiv ℝ f x (b j)

/-- Second directional derivative `∂_j² f(x) = D² f(x)(b j, b j)` along basis vector `b j`. -/
def dirDeriv2 {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    (f : Rd d → ℂ) (x : Rd d) : ℂ :=
  iteratedFDeriv ℝ 2 f x ![b j, b j]

theorem laplacian_eq_sum_dirDeriv2 {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (f : Rd d → ℂ) (x : Rd d) :
    laplacian f x = ∑ j : Fin d, dirDeriv2 b j f x :=
  congr_fun (laplacian_eq_iteratedFDeriv_orthonormalBasis f b) x

theorem continuous_dirDeriv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    {f : Rd d → ℂ} (hf : ContDiff ℝ 2 f) :
    Continuous (dirDeriv b j f) := by
  unfold dirDeriv
  have hf1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp hf1

theorem continuous_dirDeriv2 {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    {f : Rd d → ℂ} (hf : ContDiff ℝ 2 f) :
    Continuous (dirDeriv2 b j f) := by
  unfold dirDeriv2
  have hf2 : Continuous (iteratedFDeriv ℝ 2 f) := hf.continuous_iteratedFDeriv le_rfl
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Rd d) ℂ ![b j, b j]).continuous.comp hf2

theorem hasDerivAt_comp_boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    (j : Fin (m + 1)) {f : Rd (m + 1) → ℂ} (hf : ContDiff ℝ 2 f) (y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (boxPoint b j s y)) (dirDeriv b j f (boxPoint b j t y)) t := by
  have hd : HasFDerivAt f (fderiv ℝ f (boxPoint b j t y)) (boxPoint b j t y) :=
    (hf.differentiable (by norm_num) _).hasFDerivAt
  exact hd.comp_hasDerivAt t (hasDerivAt_boxPoint b j y t)

theorem hasDerivAt_dirDeriv_comp_boxPoint {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    {f : Rd (m + 1) → ℂ} (hf : ContDiff ℝ 2 f) (y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => dirDeriv b j f (boxPoint b j s y))
      (dirDeriv2 b j f (boxPoint b j t y)) t := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hd_fd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (boxPoint b j t y))
      (boxPoint b j t y) :=
    (hf1.differentiable (by norm_num) _).hasFDerivAt
  have heval : HasFDerivAt (dirDeriv b j f)
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).comp (fderiv ℝ (fderiv ℝ f) (boxPoint b j t y)))
      (boxPoint b j t y) :=
    (ContinuousLinearMap.apply ℝ ℂ (b j)).hasFDerivAt.comp (boxPoint b j t y) hd_fd
  have hcomp := heval.comp_hasDerivAt t (hasDerivAt_boxPoint b j y t)
  have hval : ((ContinuousLinearMap.apply ℝ ℂ (b j)).comp
      (fderiv ℝ (fderiv ℝ f) (boxPoint b j t y))) (b j) =
      dirDeriv2 b j f (boxPoint b j t y) := by
    unfold dirDeriv2
    rw [iteratedFDeriv_two_apply]
    simp
  rwa [hval] at hcomp

theorem integrableOn_boxSetND_of_continuous {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (L : ℝ) {f : Rd d → ℂ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b L) volume := by
  have hsub : boxSetND b L ⊆
      boxCoordEquiv b '' (Set.univ.pi fun _ : Fin d => Set.Icc (-L / 2) (L / 2)) := by
    intro x hx
    refine ⟨fun j => ⟪b j, x⟫, fun j _ => Set.Ioc_subset_Icc_self (hx j), ?_⟩
    rw [boxCoordEquiv_apply]
    have hrepr : WithLp.toLp 2 (fun j => ⟪b j, x⟫) = b.repr x := by
      ext j; rw [b.repr_apply_apply]
    rw [hrepr, LinearIsometryEquiv.symm_apply_apply]
  have hK : IsCompact
      (boxCoordEquiv b '' (Set.univ.pi fun _ : Fin d => Set.Icc (-L / 2) (L / 2))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (b.repr.symm.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)))
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hsub

/-- **Exact Axis-Aligned Fubini Decomposition on the `d`-Box `boxSetND b L` (`d = m + 1`):**
For ANY `L > 0`, ANY axis `j : Fin (m + 1)`, and ANY continuous `f : ℝ^{m+1} → ℂ`:
$$\int_{x \in Q_L(b)} f(x)\,dx
  = \int_{y \in (-L/2, L/2]^m} \left(\int_{t = -L/2}^{L/2} f(\mathrm{boxPoint}(b, j, t, y))\,dt
    \right) dy.$$ -/
theorem integral_boxSetND_eq_iterated {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {L : ℝ} (hL : 0 < L) (j : Fin (m + 1)) {f : Rd (m + 1) → ℂ} (hf : Continuous f) :
    ∫ x in boxSetND b L, f x =
      ∫ y in boxCube m L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b j t y) := by
  let μI : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (-L / 2) (L / 2))
  have hfinI : μI Set.univ < ∞ := by
    dsimp only [μI]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μI := ⟨hfinI⟩
  have hbox_eq : ∫ x in boxSetND b L, f x =
      ∫ c in boxCube (m + 1) L, f (boxCoordEquiv b c) := by
    have hmp := (measurePreserving_boxCoordEquiv b).restrict_preimage
      (measurableSet_boxSetND b L)
    rw [preimage_boxCoordEquiv_boxSetND] at hmp
    exact (hmp.integral_comp' f).symm
  have hpi_eq : (volume : Measure (Fin (m + 1) → ℝ)).restrict (boxCube (m + 1) L) =
      Measure.pi (fun _ : Fin (m + 1) => μI) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin (m + 1) => (volume : Measure ℝ))
      (fun _ : Fin (m + 1) => Set.Ioc (-L / 2) (L / 2))
  have hpi_m : (volume : Measure (Fin m → ℝ)).restrict (boxCube m L) =
      Measure.pi (fun _ : Fin m => μI) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin m => (volume : Measure ℝ))
      (fun _ : Fin m => Set.Ioc (-L / 2) (L / 2))
  rw [hbox_eq, hpi_eq]
  have hsplit :=
    ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μI) j).symm).integral_comp'
      (fun c => f (boxCoordEquiv b c))
  rw [← hsplit]
  have hpair_eq : (fun p : ℝ × (Fin m → ℝ) =>
        f (boxCoordEquiv b
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm p))) =
      fun p : ℝ × (Fin m → ℝ) => f (boxPoint b j p.1 p.2) := by
    ext ⟨t, y⟩
    rfl
  rw [hpair_eq]
  have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) => f (boxPoint b j p.1 p.2))
      (μI.prod (Measure.pi fun _ : Fin m => μI)) := by
    have hf_int : Integrable (fun c => f (boxCoordEquiv b c))
        (Measure.pi fun _ : Fin (m + 1) => μI) := by
      rw [← hpi_eq]
      have hmp := (measurePreserving_boxCoordEquiv b).restrict_preimage
        (measurableSet_boxSetND b L)
      rw [preimage_boxCoordEquiv_boxSetND] at hmp
      exact (hmp.integrable_comp_emb (boxCoordEquiv b).measurableEmbedding).mpr
        (integrableOn_boxSetND_of_continuous b L hf)
    have hcomp := (((measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => μI) j).symm).integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm.measurableEmbedding).mpr
      hf_int
    simpa only [Function.comp_def, hpair_eq] using hcomp
  rw [integral_prod_symm _ hint_prod, ← hpi_m]
  refine setIntegral_congr_fun (measurableSet_boxCube m L) fun y _ => ?_
  dsimp only [μI]
  exact (intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)).symm

end BoxFubiniAndDerivatives

/-! ### Section 2: Exact `d`-dimensional Green's 1st & 2nd identities & Alessandrini identity -/

section BoxGreensAndAlessandrini

/-- Outward normal flux `∑ j ∫_{face j} [u ∂_j v|_{+L/2} - u ∂_j v|_{-L/2}]` on `∂Q_L(b)`. -/
def boxOutwardFluxND {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    (u v : Rd (m + 1) → ℂ) : ℂ :=
  ∑ j : Fin (m + 1), ∫ y in boxCube m L,
    (u (boxPoint b j (L / 2) y) * dirDeriv b j v (boxPoint b j (L / 2) y) -
      u (boxPoint b j (-L / 2) y) * dirDeriv b j v (boxPoint b j (-L / 2) y))

/-- Face Wronskian `(u ∂_j v - ∂_j u · v)|_{-L/2}^{+L/2}` on the opposite `j`-faces of `∂Q_L(b)`. -/
def boxFaceWronskian {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    (u v : Rd (m + 1) → ℂ) (j : Fin (m + 1)) (y : Fin m → ℝ) : ℂ :=
  (u (boxPoint b j (L / 2) y) * dirDeriv b j v (boxPoint b j (L / 2) y) -
      dirDeriv b j u (boxPoint b j (L / 2) y) * v (boxPoint b j (L / 2) y)) -
    (u (boxPoint b j (-L / 2) y) * dirDeriv b j v (boxPoint b j (-L / 2) y) -
      dirDeriv b j u (boxPoint b j (-L / 2) y) * v (boxPoint b j (-L / 2) y))

/-- Antisymmetric Green–Alessandrini boundary Wronskian flux on the `2(m+1)` faces of `∂Q_L(b)`:
$$\mathrm{boxBoundaryFluxND}(b, L, u, v)
  = \int_{\partial Q_L(b)} \Bigl(u\,\frac{\partial v}{\partial \nu}
      - \frac{\partial u}{\partial \nu}\,v\Bigr)\,dS.$$ -/
def boxBoundaryFluxND {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    (u v : Rd (m + 1) → ℂ) : ℂ :=
  ∑ j : Fin (m + 1), ∫ y in boxCube m L, boxFaceWronskian b L u v j y

theorem boxBoundaryFluxND_antisymm {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    (L : ℝ) (u v : Rd (m + 1) → ℂ) :
    boxBoundaryFluxND b L u v = -boxBoundaryFluxND b L v u := by
  unfold boxBoundaryFluxND
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_neg]
  refine setIntegral_congr_fun (measurableSet_boxCube m L) fun y _ => ?_
  unfold boxFaceWronskian
  ring

private theorem integrableOn_boxCube_of_continuous {m : ℕ} (L : ℝ)
    {g : (Fin m → ℝ) → ℂ} (hg : Continuous g) :
    IntegrableOn g (boxCube m L) volume := by
  have hsub : boxCube m L ⊆ Set.univ.pi fun _ : Fin m => Set.Icc (-L / 2) (L / 2) :=
    fun y hy j _ => Set.Ioc_subset_Icc_self (hy j (Set.mem_univ j))
  exact (hg.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub

theorem boxBoundaryFluxND_eq_sub_outwardFlux {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    {u v : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    boxBoundaryFluxND b L u v = boxOutwardFluxND b L u v - boxOutwardFluxND b L v u := by
  unfold boxBoundaryFluxND boxOutwardFluxND
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hint1 : IntegrableOn (fun y : Fin m → ℝ =>
      u (boxPoint b j (L / 2) y) * dirDeriv b j v (boxPoint b j (L / 2) y) -
        u (boxPoint b j (-L / 2) y) * dirDeriv b j v (boxPoint b j (-L / 2) y))
      (boxCube m L) volume :=
    integrableOn_boxCube_of_continuous L
      (((hu.continuous.comp (continuous_boxPoint b j (L / 2))).mul
          ((continuous_dirDeriv b j hv).comp (continuous_boxPoint b j (L / 2)))).sub
        ((hu.continuous.comp (continuous_boxPoint b j (-L / 2))).mul
          ((continuous_dirDeriv b j hv).comp (continuous_boxPoint b j (-L / 2)))))
  have hint2 : IntegrableOn (fun y : Fin m → ℝ =>
      v (boxPoint b j (L / 2) y) * dirDeriv b j u (boxPoint b j (L / 2) y) -
        v (boxPoint b j (-L / 2) y) * dirDeriv b j u (boxPoint b j (-L / 2) y))
      (boxCube m L) volume :=
    integrableOn_boxCube_of_continuous L
      (((hv.continuous.comp (continuous_boxPoint b j (L / 2))).mul
          ((continuous_dirDeriv b j hu).comp (continuous_boxPoint b j (L / 2)))).sub
        ((hv.continuous.comp (continuous_boxPoint b j (-L / 2))).mul
          ((continuous_dirDeriv b j hu).comp (continuous_boxPoint b j (-L / 2)))))
  rw [← integral_sub hint1 hint2]
  refine setIntegral_congr_fun (measurableSet_boxCube m L) fun y _ => ?_
  unfold boxFaceWronskian
  ring

/-- **Exact `d`-Dimensional Green's First Identity on the Box `Q_L(b)` (`d = m + 1 ≥ 1`):**
For EVERY `L > 0`, orthonormal basis `b`, and ANY `ContDiff ℝ 2` functions `u, v : ℝ^{m+1} → ℂ`:
$$\int_{Q_L(b)} \Bigl(u(x)\,\Delta v(x) + \sum_{j=0}^{m} \partial_j u(x)\,\partial_j v(x)\Bigr)\,dx
  = \mathrm{boxOutwardFluxND}(b, L, u, v).$$ -/
theorem box_greens_first_identity_ND {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {L : ℝ} (hL : 0 < L) {u v : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ∫ x in boxSetND b L,
        (u x * laplacian v x + ∑ j : Fin (m + 1), dirDeriv b j u x * dirDeriv b j v x) =
      boxOutwardFluxND b L u v := by
  have hsum_eq : ∀ x : Rd (m + 1),
      u x * laplacian v x + ∑ j : Fin (m + 1), dirDeriv b j u x * dirDeriv b j v x =
        ∑ j : Fin (m + 1), (u x * dirDeriv2 b j v x + dirDeriv b j u x * dirDeriv b j v x) := by
    intro x
    rw [laplacian_eq_sum_dirDeriv2 b v x, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [hsum_eq]
  have hint_j : ∀ j : Fin (m + 1), IntegrableOn
      (fun x : Rd (m + 1) => u x * dirDeriv2 b j v x + dirDeriv b j u x * dirDeriv b j v x)
      (boxSetND b L) volume := fun j =>
    integrableOn_boxSetND_of_continuous b L
      ((hu.continuous.mul (continuous_dirDeriv2 b j hv)).add
        ((continuous_dirDeriv b j hu).mul (continuous_dirDeriv b j hv)))
  rw [integral_finsetSum _ fun j _ => hint_j j]
  unfold boxOutwardFluxND
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcont_j : Continuous (fun x : Rd (m + 1) =>
      u x * dirDeriv2 b j v x + dirDeriv b j u x * dirDeriv b j v x) :=
    (hu.continuous.mul (continuous_dirDeriv2 b j hv)).add
      ((continuous_dirDeriv b j hu).mul (continuous_dirDeriv b j hv))
  rw [integral_boxSetND_eq_iterated b hL j hcont_j]
  refine setIntegral_congr_fun (measurableSet_boxCube m L) fun y _ => ?_
  let F : ℝ → ℂ := fun t => u (boxPoint b j t y) * dirDeriv b j v (boxPoint b j t y)
  let F' : ℝ → ℂ := fun t =>
    u (boxPoint b j t y) * dirDeriv2 b j v (boxPoint b j t y) +
      dirDeriv b j u (boxPoint b j t y) * dirDeriv b j v (boxPoint b j t y)
  have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt F (F' t) t := fun t _ => by
    have h1 := hasDerivAt_comp_boxPoint b j hu y t
    have h2 := hasDerivAt_dirDeriv_comp_boxPoint b j hv y t
    convert h1.mul h2 using 1
    dsimp only [F']
    ring
  have hF'_cont : Continuous F' := by
    have hbp : Continuous (fun t : ℝ => boxPoint b j t y) := by
      have hfun : (fun t : ℝ => boxPoint b j t y) = fun t => boxPoint b j 0 y + t • b j :=
        funext fun t => boxPoint_eq_add_smul b j t y
      rw [hfun]
      fun_prop
    exact hcont_j.comp hbp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hF'_cont.intervalIntegrable _ _)

/-- **Exact `d`-Dimensional Green's Second Identity on the Box `Q_L(b)` (`d = m + 1 ≥ 1`):**
For EVERY `L > 0`, orthonormal basis `b`, and ANY `ContDiff ℝ 2` functions `u, v : ℝ^{m+1} → ℂ`:
$$\int_{Q_L(b)} \bigl(u(x)\,\Delta v(x) - (\Delta u(x))\,v(x)\bigr)\,dx
  = \mathrm{boxBoundaryFluxND}(b, L, u, v).$$ -/
theorem box_greens_second_identity_ND {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {L : ℝ} (hL : 0 < L) {u v : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ∫ x in boxSetND b L, (u x * laplacian v x - laplacian u x * v x) =
      boxBoundaryFluxND b L u v := by
  have h1 := box_greens_first_identity_ND b hL hu hv
  have h2 := box_greens_first_identity_ND b hL hv hu
  rw [boxBoundaryFluxND_eq_sub_outwardFlux b L hu hv, ← h1, ← h2]
  have hint1 : IntegrableOn (fun x : Rd (m + 1) =>
      u x * laplacian v x + ∑ j : Fin (m + 1), dirDeriv b j u x * dirDeriv b j v x)
      (boxSetND b L) volume := by
    have hsum : ∀ x : Rd (m + 1),
        u x * laplacian v x + ∑ j : Fin (m + 1), dirDeriv b j u x * dirDeriv b j v x =
          ∑ j : Fin (m + 1),
            (u x * dirDeriv2 b j v x + dirDeriv b j u x * dirDeriv b j v x) := fun x => by
      rw [laplacian_eq_sum_dirDeriv2 b v x, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [hsum]
    exact integrable_finsetSum _ fun j _ =>
      integrableOn_boxSetND_of_continuous b L
        ((hu.continuous.mul (continuous_dirDeriv2 b j hv)).add
          ((continuous_dirDeriv b j hu).mul (continuous_dirDeriv b j hv)))
  have hint2 : IntegrableOn (fun x : Rd (m + 1) =>
      v x * laplacian u x + ∑ j : Fin (m + 1), dirDeriv b j v x * dirDeriv b j u x)
      (boxSetND b L) volume := by
    have hsum : ∀ x : Rd (m + 1),
        v x * laplacian u x + ∑ j : Fin (m + 1), dirDeriv b j v x * dirDeriv b j u x =
          ∑ j : Fin (m + 1),
            (v x * dirDeriv2 b j u x + dirDeriv b j v x * dirDeriv b j u x) := fun x => by
      rw [laplacian_eq_sum_dirDeriv2 b u x, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [hsum]
    exact integrable_finsetSum _ fun j _ =>
      integrableOn_boxSetND_of_continuous b L
        ((hv.continuous.mul (continuous_dirDeriv2 b j hu)).add
          ((continuous_dirDeriv b j hv).mul (continuous_dirDeriv b j hu)))
  rw [← integral_sub hint1 hint2]
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
  have hcomm : ∑ j : Fin (m + 1), dirDeriv b j v x * dirDeriv b j u x =
      ∑ j : Fin (m + 1), dirDeriv b j u x * dirDeriv b j v x :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hcomm]
  ring

/-- **Exact `d`-Dimensional Helmholtz Green's Identity on `Q_L(b)`:**
$$\int_{Q_L(b)} \bigl(u\,(\Delta + k^2) v - ((\Delta + k^2) u)\,v\bigr)\,dx
  = \mathrm{boxBoundaryFluxND}(b, L, u, v).$$ -/
theorem box_helmholtz_greens_identity_ND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L) (k : ℝ)
    {u v : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ∫ x in boxSetND b L,
        (u x * (laplacian v x + (k : ℂ) ^ 2 * v x) -
          (laplacian u x + (k : ℂ) ^ 2 * u x) * v x) =
      boxBoundaryFluxND b L u v := by
  have heq : ∀ x : Rd (m + 1),
      u x * (laplacian v x + (k : ℂ) ^ 2 * v x) -
          (laplacian u x + (k : ℂ) ^ 2 * u x) * v x =
        u x * laplacian v x - laplacian u x * v x := fun x => by ring
  simp_rw [heq]
  exact box_greens_second_identity_ND b hL hu hv

/-- **EXACT `d`-DIMENSIONAL ALESSANDRINI BOUNDARY IDENTITY ON `Q_L(b)`:**
For ANY wavenumber `k : ℝ`, ANY potentials `q₁, q₂ : ℝ^{m+1} → ℂ`, and ANY `ContDiff ℝ 2`
solutions `u₁, u₂` of `(Δ + k² + q₁) u₁ = 0` and `(Δ + k² + q₂) u₂ = 0` on `boxSetND b L`:
$$\int_{Q_L(b)} (q_1(x) - q_2(x))\, u_1(x)\, u_2(x)\, dx
  = \mathrm{boxBoundaryFluxND}(b, L, u_1, u_2).$$ -/
theorem box_alessandrini_boundary_identity_ND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) {L : ℝ} (hL : 0 < L) (k : ℝ)
    {q₁ q₂ u₁ u₂ : Rd (m + 1) → ℂ} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hpde₁ : ∀ x ∈ boxSetND b L, laplacian u₁ x + (k : ℂ) ^ 2 * u₁ x + q₁ x * u₁ x = 0)
    (hpde₂ : ∀ x ∈ boxSetND b L, laplacian u₂ x + (k : ℂ) ^ 2 * u₂ x + q₂ x * u₂ x = 0) :
    ∫ x in boxSetND b L, (q₁ x - q₂ x) * u₁ x * u₂ x =
      boxBoundaryFluxND b L u₁ u₂ := by
  rw [← box_helmholtz_greens_identity_ND b hL k hu₁ hu₂]
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x hx => ?_
  have h1 : laplacian u₁ x + (k : ℂ) ^ 2 * u₁ x = -(q₁ x * u₁ x) :=
    eq_neg_of_add_eq_zero_left (hpde₁ x hx)
  have h2 : laplacian u₂ x + (k : ℂ) ^ 2 * u₂ x = -(q₂ x * u₂ x) :=
    eq_neg_of_add_eq_zero_left (hpde₂ x hx)
  rw [h1, h2]
  ring

end BoxGreensAndAlessandrini

/-! ### Section 3: Boundary-to-interior CGO scattering representation & Hähner spectral modes -/

section BoundaryToInteriorCGO

/-- Negated `d`-dimensional complex wavevector `-ζ = ⟨-ζ.re, -ζ.im⟩`. -/
def negCVecND {d : ℕ} (ζ : ComplexVec d) : ComplexVec d := ⟨-ζ.re, -ζ.im⟩

theorem evalRND_negCVecND {d : ℕ} (ζ : ComplexVec d) (x : Rd d) :
    evalRND (negCVecND ζ) x = -evalRND ζ x := by
  unfold evalRND negCVecND
  rw [inner_neg_left, inner_neg_left]
  push_cast
  ring

theorem cdotND_negCVecND_self {d : ℕ} (ζ : ComplexVec d) :
    cdotND (negCVecND ζ) (negCVecND ζ) = cdotND ζ ζ := by
  unfold cdotND negCVecND
  simp only [inner_neg_left, inner_neg_right, neg_neg]

theorem cgoPlaneWaveND_neg {d : ℕ} (ζ : ComplexVec d) (x : Rd d) :
    cgoPlaneWaveND (negCVecND ζ) x = Complex.exp (-Complex.I * evalRND ζ x) := by
  unfold cgoPlaneWaveND
  rw [evalRND_negCVecND]
  congr 1
  ring

theorem contDiff_cgoPlaneWaveND {d : ℕ} (ζ : ComplexVec d) :
    ContDiff ℝ 2 (cgoPlaneWaveND ζ) := by
  have hfun : cgoPlaneWaveND ζ = fun x : Rd d => Complex.exp ((Complex.I • evalRCLMND ζ) x) := by
    ext x; simp [cgoPlaneWaveND]
  rw [hfun]
  exact Complex.contDiff_exp.comp (Complex.I • evalRCLMND ζ).contDiff

theorem helmholtz_cgoPlaneWaveND_neg_cgoVec1 {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s : ℝ)
    (x : Rd d) :
    laplacian (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))) x +
        (k : ℂ) ^ 2 * cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s)) x = 0 := by
  have h1 := laplacian_cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s)) x
  rw [cdotND_negCVecND_self, cdotND_cgoVec1ND_self] at h1
  exact h1

/-- **EXACT `d`-DIMENSIONAL BOUNDARY-TO-INTERIOR CGO SCATTERING REPRESENTATION (`d ≥ 3`):**
For EVERY dimension `d = m + 1 ≥ 3`, EVERY wavenumber `k : ℝ`, EVERY frequency `ξ ∈ ℝᵈ`,
EVERY `s : ℝ`, EVERY `L > 0`, and ANY `ContDiff ℝ 2` wavefield `u` solving the heterogeneous
Helmholtz PDE `(Δ + k²) u + q u = 0` on `boxSetND (cgoFrameND hd ξ) L`:
$$\int_{Q_L} e^{-i \zeta_1 \cdot x}\, q(x)\, u(x)\, dx
  = -\mathrm{boxBoundaryFluxND}\bigl(b, L, e^{-i \zeta_1 \cdot (\cdot)}, u\bigr)!$$
The nonlinear CGO scattering integral is **EXACTLY** determined by boundary Cauchy data
`(u, ∂_ν u)` on the `2d` exterior faces of `∂Q_L(b)`! -/
theorem cgo_scattering_eq_neg_boxBoundaryFlux_ND {m : ℕ} (hd : 3 ≤ m + 1)
    (ξ : Rd (m + 1)) (k s : ℝ) {L : ℝ} (hL : 0 < L) {q u : Rd (m + 1) → ℂ}
    (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ boxSetND (cgoFrameND hd ξ) L,
      laplacian u x + (k : ℂ) ^ 2 * u x + q x * u x = 0) :
    ∫ x in boxSetND (cgoFrameND hd ξ) L,
        Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) x) * q x * u x =
      -boxBoundaryFluxND (cgoFrameND hd ξ) L
        (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))) u := by
  let b := cgoFrameND hd ξ
  let v := cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))
  have hv : ContDiff ℝ 2 v := contDiff_cgoPlaneWaveND _
  have hpde_v : ∀ x ∈ boxSetND b L, laplacian v x + (k : ℂ) ^ 2 * v x + (0 : ℂ) * v x = 0 := by
    intro x _
    rw [zero_mul, add_zero]
    exact helmholtz_cgoPlaneWaveND_neg_cgoVec1 hd ξ k s x
  have hale := box_alessandrini_boundary_identity_ND b hL k hu hv hpde hpde_v
  rw [boxBoundaryFluxND_antisymm b L u v] at hale
  have hlhs : ∫ x in boxSetND b L, (q x - 0) * u x * v x =
      ∫ x in boxSetND b L,
        Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) x) * q x * u x := by
    refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
    dsimp only [v]
    rw [cgoPlaneWaveND_neg, sub_zero]
    ring
  rw [← hlhs, hale]

/-- **Cauchy/DtN Boundary Determination Theorem on `∂Q_L(b)`:**
If two pairs `(u₁, v₁)` and `(u₂, v₂)` have matching Dirichlet and outward-normal Neumann traces
on all `2(m+1)` faces of `∂Q_L(b)`, then their Green–Alessandrini boundary fluxes agree
identically. -/
theorem boxBoundaryFluxND_eq_of_matching_cauchy_data {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    {u₁ u₂ v₁ v₂ : Rd (m + 1) → ℂ}
    (hD_u : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      u₁ (boxPoint b j (L / 2) y) = u₂ (boxPoint b j (L / 2) y) ∧
      u₁ (boxPoint b j (-L / 2) y) = u₂ (boxPoint b j (-L / 2) y))
    (hN_u : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      dirDeriv b j u₁ (boxPoint b j (L / 2) y) = dirDeriv b j u₂ (boxPoint b j (L / 2) y) ∧
      dirDeriv b j u₁ (boxPoint b j (-L / 2) y) = dirDeriv b j u₂ (boxPoint b j (-L / 2) y))
    (hD_v : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      v₁ (boxPoint b j (L / 2) y) = v₂ (boxPoint b j (L / 2) y) ∧
      v₁ (boxPoint b j (-L / 2) y) = v₂ (boxPoint b j (-L / 2) y))
    (hN_v : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      dirDeriv b j v₁ (boxPoint b j (L / 2) y) = dirDeriv b j v₂ (boxPoint b j (L / 2) y) ∧
      dirDeriv b j v₁ (boxPoint b j (-L / 2) y) = dirDeriv b j v₂ (boxPoint b j (-L / 2) y)) :
    boxBoundaryFluxND b L u₁ v₁ = boxBoundaryFluxND b L u₂ v₂ := by
  unfold boxBoundaryFluxND
  refine Finset.sum_congr rfl fun j _ => ?_
  refine setIntegral_congr_fun (measurableSet_boxCube m L) fun y hy => ?_
  unfold boxFaceWronskian
  rw [(hD_u j y hy).1, (hD_u j y hy).2, (hN_u j y hy).1, (hN_u j y hy).2,
    (hD_v j y hy).1, (hD_v j y hy).2, (hN_v j y hy).1, (hN_v j y hy).2]

/-- **Exact Hähner–Faddeev Spectral Mode Boundary Flux Identity (`d ≥ 3`):**
Every shifted periodic CGO Fourier mode `w_n(x) = e^{i ζ₂ · x} shiftedModeND(b, L, n, x)`
satisfies the exact Green–Alessandrini boundary flux identity linking `∂Q_L(b)` directly to the
Hähner–Faddeev eigenvalue `faddeevEigND hd ξ k s L n`! -/
theorem boxBoundaryFluxND_cgoPlaneWave_mul_shiftedMode {m : ℕ} (hd : 3 ≤ m + 1)
    (ξ : Rd (m + 1)) (k s : ℝ) {L : ℝ} (hL : 0 < L) (n : Fin (m + 1) → ℤ) :
    let b := cgoFrameND hd ξ
    let w : Rd (m + 1) → ℂ := fun x =>
      cgoPlaneWaveND (cgoVec2ND hd ξ k s) x * shiftedModeND hd b L n x
    boxBoundaryFluxND b L (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))) w =
      -(faddeevEigND hd ξ k s L n) *
        ∫ x in boxSetND b L,
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * shiftedModeND hd b L n x := by
  dsimp only
  let b := cgoFrameND hd ξ
  let v := cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))
  let w : Rd (m + 1) → ℂ := fun x =>
    cgoPlaneWaveND (cgoVec2ND hd ξ k s) x * shiftedModeND hd b L n x
  have hv : ContDiff ℝ 2 v := contDiff_cgoPlaneWaveND _
  have hw : ContDiff ℝ 2 w := by
    have hsm : ContDiff ℝ 2 (shiftedModeND hd b L n) := by
      let ζn : ComplexVec (m + 1) := ⟨∑ j : Fin (m + 1), shiftedFreqND hd L n j • b j, 0⟩
      have hfun : shiftedModeND hd b L n = cgoPlaneWaveND ζn := by
        ext x
        simp only [shiftedModeND, cgoPlaneWaveND, evalRND, ζn, inner_zero_left, Complex.ofReal_zero,
          mul_zero, add_zero, sum_inner, real_inner_smul_left, Complex.ofReal_sum,
          Complex.ofReal_mul]
      rw [hfun]
      exact contDiff_cgoPlaneWaveND ζn
    exact (contDiff_cgoPlaneWaveND _).mul hsm
  rw [← box_helmholtz_greens_identity_ND b hL k hv hw, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_boxSetND b L) fun x _ => ?_
  have hv_pde : laplacian v x + (k : ℂ) ^ 2 * v x = 0 :=
    helmholtz_cgoPlaneWaveND_neg_cgoVec1 hd ξ k s x
  have hw_pde : laplacian w x + (k : ℂ) ^ 2 * w x = -(faddeevEigND hd ξ k s L n) * w x :=
    helmholtz_cgoPlaneWaveND_mul_shiftedModeND hd ξ k s L n x
  rw [hv_pde, hw_pde, zero_mul, sub_zero]
  dsimp only [v, w]
  rw [cgoPlaneWaveND_neg]
  have hcancel : Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) x) *
      cgoPlaneWaveND (cgoVec2ND hd ξ k s) x =
      Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) :=
    cgoPlaneWaveND_cancel hd ξ k s x
  calc Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) x) *
          (-(faddeevEigND hd ξ k s L n) *
            (cgoPlaneWaveND (cgoVec2ND hd ξ k s) x * shiftedModeND hd b L n x))
      = -(faddeevEigND hd ξ k s L n) *
          ((Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) x) *
              cgoPlaneWaveND (cgoVec2ND hd ξ k s) x) * shiftedModeND hd b L n x) := by ring
    _ = -(faddeevEigND hd ξ k s L n) *
          (Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * shiftedModeND hd b L n x) := by rw [hcancel]

end BoundaryToInteriorCGO

/-! ### Section 4: `2d`-face boundary flux stability & Alessandrini `L²(ℝᵈ)` recovery (`d ≥ 3`) -/

section BoundaryStabilityAndCapstone

/-- **Quantitative `2d`-Face Boundary Flux Bound on `∂Q_L(b)` (`d = m + 1`):**
If `u, v` satisfy uniform Dirichlet/Neumann bounds `(U₀, U₁)` and `(V₀, V₁)` across all `2(m+1)`
faces of `∂Q_L(b)` (`L > 0`), then:
$$\|\mathrm{boxBoundaryFluxND}(b, L, u, v)\| \le 2 (m + 1)\, L^m\, (U_0 V_1 + U_1 V_0).$$ -/
theorem norm_boxBoundaryFluxND_le {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1)))
    {L : ℝ} (hL : 0 < L) {u v : Rd (m + 1) → ℂ} {U₀ U₁ V₀ V₁ : ℝ}
    (hU₀ : 0 ≤ U₀) (hU₁ : 0 ≤ U₁)
    (hu₀ : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      ‖u (boxPoint b j (L / 2) y)‖ ≤ U₀ ∧ ‖u (boxPoint b j (-L / 2) y)‖ ≤ U₀)
    (hu₁ : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      ‖dirDeriv b j u (boxPoint b j (L / 2) y)‖ ≤ U₁ ∧
      ‖dirDeriv b j u (boxPoint b j (-L / 2) y)‖ ≤ U₁)
    (hv₀ : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      ‖v (boxPoint b j (L / 2) y)‖ ≤ V₀ ∧ ‖v (boxPoint b j (-L / 2) y)‖ ≤ V₀)
    (hv₁ : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      ‖dirDeriv b j v (boxPoint b j (L / 2) y)‖ ≤ V₁ ∧
      ‖dirDeriv b j v (boxPoint b j (-L / 2) y)‖ ≤ V₁) :
    ‖boxBoundaryFluxND b L u v‖ ≤ 2 * ((m + 1 : ℕ) : ℝ) * L ^ m * (U₀ * V₁ + U₁ * V₀) := by
  unfold boxBoundaryFluxND
  calc ‖∑ j : Fin (m + 1), ∫ y in boxCube m L, boxFaceWronskian b L u v j y‖
      ≤ ∑ j : Fin (m + 1), ‖∫ y in boxCube m L, boxFaceWronskian b L u v j y‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin (m + 1), (2 * (U₀ * V₁ + U₁ * V₀)) * L ^ m := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hvol_real : (volume : Measure (Fin m → ℝ)).real (boxCube m L) = L ^ m := by
          rw [Measure.real, volume_boxCube m hL.le, ENNReal.toReal_ofReal (by positivity)]
        have hpt : ∀ y ∈ boxCube m L,
            ‖boxFaceWronskian b L u v j y‖ ≤ 2 * (U₀ * V₁ + U₁ * V₀) := fun y hy => by
          unfold boxFaceWronskian
          have hpos : ‖u (boxPoint b j (L / 2) y) * dirDeriv b j v (boxPoint b j (L / 2) y) -
              dirDeriv b j u (boxPoint b j (L / 2) y) * v (boxPoint b j (L / 2) y)‖ ≤
              U₀ * V₁ + U₁ * V₀ := by
            calc ‖u (boxPoint b j (L / 2) y) * dirDeriv b j v (boxPoint b j (L / 2) y) -
                    dirDeriv b j u (boxPoint b j (L / 2) y) * v (boxPoint b j (L / 2) y)‖
                ≤ ‖u (boxPoint b j (L / 2) y) * dirDeriv b j v (boxPoint b j (L / 2) y)‖ +
                  ‖dirDeriv b j u (boxPoint b j (L / 2) y) * v (boxPoint b j (L / 2) y)‖ :=
                    norm_sub_le _ _
              _ = ‖u (boxPoint b j (L / 2) y)‖ * ‖dirDeriv b j v (boxPoint b j (L / 2) y)‖ +
                  ‖dirDeriv b j u (boxPoint b j (L / 2) y)‖ * ‖v (boxPoint b j (L / 2) y)‖ := by
                    rw [norm_mul, norm_mul]
              _ ≤ U₀ * V₁ + U₁ * V₀ :=
                    add_le_add (mul_le_mul (hu₀ j y hy).1 (hv₁ j y hy).1 (norm_nonneg _) hU₀)
                      (mul_le_mul (hu₁ j y hy).1 (hv₀ j y hy).1 (norm_nonneg _) hU₁)
          have hneg : ‖u (boxPoint b j (-L / 2) y) * dirDeriv b j v (boxPoint b j (-L / 2) y) -
              dirDeriv b j u (boxPoint b j (-L / 2) y) * v (boxPoint b j (-L / 2) y)‖ ≤
              U₀ * V₁ + U₁ * V₀ := by
            calc ‖u (boxPoint b j (-L / 2) y) * dirDeriv b j v (boxPoint b j (-L / 2) y) -
                    dirDeriv b j u (boxPoint b j (-L / 2) y) * v (boxPoint b j (-L / 2) y)‖
                ≤ ‖u (boxPoint b j (-L / 2) y) * dirDeriv b j v (boxPoint b j (-L / 2) y)‖ +
                  ‖dirDeriv b j u (boxPoint b j (-L / 2) y) * v (boxPoint b j (-L / 2) y)‖ :=
                    norm_sub_le _ _
              _ = ‖u (boxPoint b j (-L / 2) y)‖ * ‖dirDeriv b j v (boxPoint b j (-L / 2) y)‖ +
                  ‖dirDeriv b j u (boxPoint b j (-L / 2) y)‖ * ‖v (boxPoint b j (-L / 2) y)‖ := by
                    rw [norm_mul, norm_mul]
              _ ≤ U₀ * V₁ + U₁ * V₀ :=
                    add_le_add (mul_le_mul (hu₀ j y hy).2 (hv₁ j y hy).2 (norm_nonneg _) hU₀)
                      (mul_le_mul (hu₁ j y hy).2 (hv₀ j y hy).2 (norm_nonneg _) hU₁)
          calc ‖(u (boxPoint b j (L / 2) y) * dirDeriv b j v (boxPoint b j (L / 2) y) -
                    dirDeriv b j u (boxPoint b j (L / 2) y) * v (boxPoint b j (L / 2) y)) -
                  (u (boxPoint b j (-L / 2) y) * dirDeriv b j v (boxPoint b j (-L / 2) y) -
                    dirDeriv b j u (boxPoint b j (-L / 2) y) * v (boxPoint b j (-L / 2) y))‖
              ≤ (U₀ * V₁ + U₁ * V₀) + (U₀ * V₁ + U₁ * V₀) :=
                (norm_sub_le _ _).trans (add_le_add hpos hneg)
            _ = 2 * (U₀ * V₁ + U₁ * V₀) := by ring
        have hbd := norm_setIntegral_le_of_norm_le_const
          (by rw [volume_boxCube m hL.le]; exact ENNReal.ofReal_lt_top) hpt
        rw [hvol_real] at hbd
        linarith
    _ = 2 * ((m + 1 : ℕ) : ℝ) * L ^ m * (U₀ * V₁ + U₁ * V₀) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Exact directional derivative of a CGO plane wave `e^{i ζ · x}` along `b j`:
`∂_j (cgoPlaneWaveND ζ) x = i (ζ · b j) * cgoPlaneWaveND ζ x`. -/
theorem dirDeriv_cgoPlaneWaveND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (j : Fin d)
    (ζ : ComplexVec d) (x : Rd d) :
    dirDeriv b j (cgoPlaneWaveND ζ) x =
      (Complex.I * evalRND ζ (b j)) * cgoPlaneWaveND ζ x := by
  unfold dirDeriv
  let Lc : Rd d →L[ℝ] ℂ := Complex.I • evalRCLMND ζ
  have hfun : cgoPlaneWaveND ζ = fun y => Complex.exp (Lc y) := by
    ext y; simp [cgoPlaneWaveND, Lc]
  have hfd : HasFDerivAt (fun y : Rd d => Complex.exp (Lc y)) (Complex.exp (Lc x) • Lc) x := by
    have h1 : HasFDerivAt Complex.exp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (Lc x))).restrictScalars ℝ)
        (Lc x) := (Complex.hasDerivAt_exp (Lc x)).hasFDerivAt.restrictScalars ℝ
    have hcomp := h1.comp x Lc.hasFDerivAt
    have heq : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (Complex.exp (Lc x))).restrictScalars ℝ).comp Lc = Complex.exp (Lc x) • Lc := by
      ext v; simp [mul_comm]
    rw [heq] at hcomp
    exact hcomp
  rw [hfun, hfd.fderiv, smul_apply, smul_eq_mul]
  simp only [Lc, smul_apply, evalRCLMND_apply, smul_eq_mul]
  ring

/-- **Dimension-Free Exponential Face Growth Bound for the CGO Wave `e^{-i ζ₁ · x}` on `∂Q_L`:**
Because `Im(ζ₁) = β(ξ, s) b₂` aligns strictly with one box axis `idx2 hd`, on EVERY point `x`
with `|⟨b (idx2 hd), x⟩| ≤ L / 2` (including ALL `2d` faces of `∂Q_L(b)`!):
`‖e^{-i ζ₁ · x}‖ ≤ exp((L / 2) * β(ξ, s))` — **ZERO `√d` dimension blowup!** -/
theorem norm_negCgoTestWave_le {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s : ℝ) {L : ℝ}
    {x : Rd d} (hx : |⟪cgoFrameND hd ξ (idx2 hd), x⟫| ≤ L / 2) :
    ‖cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s)) x‖ ≤
      Real.exp ((L / 2) * cgoBetaND ξ s) := by
  rw [cgoPlaneWaveND_neg, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (-Complex.I * evalRND (cgoVec1ND hd ξ k s) x).re =
      ⟪(cgoVec1ND hd ξ k s).im, x⟫ := by
    unfold evalRND
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero,
      zero_add, zero_sub, neg_neg]
  rw [hre]
  unfold cgoVec1ND
  rw [real_inner_smul_left]
  have hβ_nn : 0 ≤ cgoBetaND ξ s := Real.sqrt_nonneg _
  calc cgoBetaND ξ s * ⟪cgoFrameND hd ξ (idx2 hd), x⟫
      ≤ cgoBetaND ξ s * |⟪cgoFrameND hd ξ (idx2 hd), x⟫| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hβ_nn
    _ ≤ cgoBetaND ξ s * (L / 2) := mul_le_mul_of_nonneg_left hx hβ_nn
    _ = (L / 2) * cgoBetaND ξ s := mul_comm _ _

theorem norm_evalRND_cgoVec1ND_basis_le {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s : ℝ) (j : Fin d) :
    ‖evalRND (cgoVec1ND hd ξ k s) (cgoFrameND hd ξ j)‖ ≤
      ‖ξ‖ / 2 + cgoAlpha k s + cgoBetaND ξ s := by
  unfold evalRND cgoVec1ND
  have hre : ‖((⟪(1 / 2 : ℝ) • ξ + cgoAlpha k s • cgoFrameND hd ξ (idx1 hd),
      cgoFrameND hd ξ j⟫ : ℝ) : ℂ)‖ ≤ ‖ξ‖ / 2 + cgoAlpha k s := by
    rw [Complex.norm_real, Real.norm_eq_abs, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    have h1 : |(1 / 2 : ℝ) * ⟪ξ, cgoFrameND hd ξ j⟫| ≤ ‖ξ‖ / 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hcs : |⟪ξ, cgoFrameND hd ξ j⟫| ≤ ‖ξ‖ := by
        calc |⟪ξ, cgoFrameND hd ξ j⟫| ≤ ‖ξ‖ * ‖cgoFrameND hd ξ j‖ := abs_real_inner_le_norm _ _
          _ = ‖ξ‖ := by rw [(cgoFrameND hd ξ).orthonormal.1 j, mul_one]
      linarith
    have h2 : |cgoAlpha k s * ⟪cgoFrameND hd ξ (idx1 hd), cgoFrameND hd ξ j⟫| ≤ cgoAlpha k s := by
      have ha : 0 ≤ cgoAlpha k s := Real.sqrt_nonneg _
      rw [abs_mul, abs_of_nonneg ha]
      have hcs : |⟪cgoFrameND hd ξ (idx1 hd), cgoFrameND hd ξ j⟫| ≤ 1 := by
        calc |⟪cgoFrameND hd ξ (idx1 hd), cgoFrameND hd ξ j⟫|
            ≤ ‖cgoFrameND hd ξ (idx1 hd)‖ * ‖cgoFrameND hd ξ j‖ := abs_real_inner_le_norm _ _
          _ = 1 := by rw [(cgoFrameND hd ξ).orthonormal.1 _, (cgoFrameND hd ξ).orthonormal.1 _,
              mul_one]
      calc cgoAlpha k s * |⟪cgoFrameND hd ξ (idx1 hd), cgoFrameND hd ξ j⟫|
          ≤ cgoAlpha k s * 1 := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
        _ = cgoAlpha k s := mul_one _
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have him : ‖Complex.I * ((⟪cgoBetaND ξ s • cgoFrameND hd ξ (idx2 hd),
      cgoFrameND hd ξ j⟫ : ℝ) : ℂ)‖ ≤ cgoBetaND ξ s := by
    have hb : 0 ≤ cgoBetaND ξ s := Real.sqrt_nonneg _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      real_inner_smul_left, abs_mul, abs_of_nonneg hb]
    have hcs : |⟪cgoFrameND hd ξ (idx2 hd), cgoFrameND hd ξ j⟫| ≤ 1 := by
      calc |⟪cgoFrameND hd ξ (idx2 hd), cgoFrameND hd ξ j⟫|
          ≤ ‖cgoFrameND hd ξ (idx2 hd)‖ * ‖cgoFrameND hd ξ j‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [(cgoFrameND hd ξ).orthonormal.1 _, (cgoFrameND hd ξ).orthonormal.1 _,
            mul_one]
    calc cgoBetaND ξ s * |⟪cgoFrameND hd ξ (idx2 hd), cgoFrameND hd ξ j⟫|
        ≤ cgoBetaND ξ s * 1 := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
      _ = cgoBetaND ξ s := mul_one _
  calc ‖((⟪(1 / 2 : ℝ) • ξ + cgoAlpha k s • cgoFrameND hd ξ (idx1 hd),
            cgoFrameND hd ξ j⟫ : ℝ) : ℂ) +
          Complex.I * ((⟪cgoBetaND ξ s • cgoFrameND hd ξ (idx2 hd),
            cgoFrameND hd ξ j⟫ : ℝ) : ℂ)‖
      ≤ (‖ξ‖ / 2 + cgoAlpha k s) + cgoBetaND ξ s := (norm_add_le _ _).trans (add_le_add hre him)
    _ = ‖ξ‖ / 2 + cgoAlpha k s + cgoBetaND ξ s := by ring

/-- **First-Principles `2d`-Face Boundary Cauchy/DtN Perturbation Bound for CGO Probing (`d ≥ 3`):**
For ANY boundary Cauchy-data perturbation `δ_D, δ_N ≥ 0` between two smooth wavefields `u₁, u₂`
on the `2d` faces of `∂Q_L(b)` (`‖u₁ - u₂‖ ≤ δ_D`, `‖∂_j(u₁ - u₂)‖ ≤ δ_N`), the resulting
CGO boundary-flux error satisfies:
$$\|\mathrm{boxBoundaryFluxND}(b, L, e^{-i\zeta_1\cdot(\cdot)}, u_1 - u_2)\|
  \le 2 d\, L^{d-1}\, \bigl(\delta_N + (\|\xi\|/2 + \alpha + \beta)\,\delta_D\bigr)\,
    \exp\bigl(\tfrac{L}{2}\,\beta(\xi, s)\bigr)!$$ -/
theorem norm_cgo_boxBoundaryFluxND_perturbation_le {m : ℕ} (hd : 3 ≤ m + 1) (ξ : Rd (m + 1))
    (k s : ℝ) {L δD δN : ℝ} (hL : 0 < L)
    {w : Rd (m + 1) → ℂ}
    (hwD : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      ‖w (boxPoint (cgoFrameND hd ξ) j (L / 2) y)‖ ≤ δD ∧
      ‖w (boxPoint (cgoFrameND hd ξ) j (-L / 2) y)‖ ≤ δD)
    (hwN : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      ‖dirDeriv (cgoFrameND hd ξ) j w (boxPoint (cgoFrameND hd ξ) j (L / 2) y)‖ ≤ δN ∧
      ‖dirDeriv (cgoFrameND hd ξ) j w (boxPoint (cgoFrameND hd ξ) j (-L / 2) y)‖ ≤ δN) :
    ‖boxBoundaryFluxND (cgoFrameND hd ξ) L
        (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))) w‖ ≤
      2 * ((m + 1 : ℕ) : ℝ) * L ^ m *
        (δN + (‖ξ‖ / 2 + cgoAlpha k s + cgoBetaND ξ s) * δD) *
        Real.exp ((L / 2) * cgoBetaND ξ s) := by
  let b := cgoFrameND hd ξ
  let U₀ : ℝ := Real.exp ((L / 2) * cgoBetaND ξ s)
  let U₁ : ℝ := (‖ξ‖ / 2 + cgoAlpha k s + cgoBetaND ξ s) * Real.exp ((L / 2) * cgoBetaND ξ s)
  have hU₀ : 0 ≤ U₀ := (Real.exp_pos _).le
  have hU₁ : 0 ≤ U₁ := by
    have ha : 0 ≤ cgoAlpha k s := Real.sqrt_nonneg _
    have hb : 0 ≤ cgoBetaND ξ s := Real.sqrt_nonneg _
    have he : 0 ≤ Real.exp ((L / 2) * cgoBetaND ξ s) := (Real.exp_pos _).le
    dsimp only [U₁]
    positivity
  have hcoord_le : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ),
      y ∈ boxCube m L → |t| ≤ L / 2 →
      |⟪b (idx2 hd), boxPoint b j t y⟫| ≤ L / 2 := by
    intro j y t hy ht
    refine Fin.succAboveCases j ?_ ?_ (idx2 hd)
    · rw [boxPoint_inner_same]; exact ht
    · intro k'
      rw [boxPoint_inner_succAbove]
      have hk' := hy k' (Set.mem_univ k')
      exact abs_le.mpr ⟨by linarith [hk'.1], hk'.2⟩
  have hu₀ : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      ‖cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s)) (boxPoint b j (L / 2) y)‖ ≤ U₀ ∧
      ‖cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s)) (boxPoint b j (-L / 2) y)‖ ≤ U₀ := by
    intro j y hy
    constructor
    · exact norm_negCgoTestWave_le hd ξ k s
        (hcoord_le j y (L / 2) hy (by rw [abs_of_pos (by linarith : 0 < L / 2)]))
    · exact norm_negCgoTestWave_le hd ξ k s
        (hcoord_le j y (-L / 2) hy (by rw [neg_div, abs_neg, abs_of_pos (by linarith : 0 < L / 2)]))
  have hu₁ : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      ‖dirDeriv b j (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s)))
          (boxPoint b j (L / 2) y)‖ ≤ U₁ ∧
      ‖dirDeriv b j (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s)))
          (boxPoint b j (-L / 2) y)‖ ≤ U₁ := by
    intro j y hy
    have hstep : ∀ t : ℝ, |t| ≤ L / 2 →
        ‖dirDeriv b j (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s)))
            (boxPoint b j t y)‖ ≤ U₁ := fun t ht => by
      rw [dirDeriv_cgoPlaneWaveND, norm_mul, norm_mul, Complex.norm_I, one_mul,
        evalRND_negCVecND, norm_neg]
      exact mul_le_mul (norm_evalRND_cgoVec1ND_basis_le hd ξ k s j)
        (norm_negCgoTestWave_le hd ξ k s (hcoord_le j y t hy ht))
        (norm_nonneg _) (by
          have ha : 0 ≤ cgoAlpha k s := Real.sqrt_nonneg _
          have hb : 0 ≤ cgoBetaND ξ s := Real.sqrt_nonneg _
          positivity)
    exact ⟨hstep (L / 2) (by rw [abs_of_pos (by linarith : 0 < L / 2)]),
      hstep (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith : 0 < L / 2)])⟩
  have hmain := norm_boxBoundaryFluxND_le b hL hU₀ hU₁ hu₀ hu₁ hwD hwN
  calc ‖boxBoundaryFluxND b L (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))) w‖
      ≤ 2 * ((m + 1 : ℕ) : ℝ) * L ^ m * (U₀ * δN + U₁ * δD) := hmain
    _ = 2 * ((m + 1 : ℕ) : ℝ) * L ^ m *
          (δN + (‖ξ‖ / 2 + cgoAlpha k s + cgoBetaND ξ s) * δD) *
          Real.exp ((L / 2) * cgoBetaND ξ s) := by
        dsimp only [U₀, U₁]; ring

/-- **End-to-End Boundary-Flux DtN Noise → Sharp `d`-Dim Alessandrini `L²(ℝᵈ)` Recovery (`d ≥ 3`):**
For EVERY dimension `d ≥ 3`, ANY arbitrarily strong contrast `η ∈ L^∞(X) ∩ H^α(ℝᵈ)` (zero Born
smallness!), and noisy boundary-flux CGO data `B_tilde` satisfying the exponential boundary noise
law `‖(-B_tilde(2πζ)) - t_{η,N_δ}(2πζ, k, s_δ)‖ ≤ δ exp(c R s_δ)` on the Sobolev-optimal ball
`‖ζ‖ ≤ (log(1/δ))^{2/(2α+d)}`, the closed-form bandlimited reconstruction recovers `η` in `L²(ℝᵈ)`
at the sharp Alessandrini–Mandache logarithmic rate `O((log(1/δ))^{-(2α/(2α+d))})`! -/
theorem boundary_dtn_noise_to_alessandrini_L2_ND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {k : ℝ} (hk : k ≠ 0) {M α S_H : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H)
    {η : LInfRd d X} (hη : ‖η‖ ≤ M) {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ alessandriniThreshold L k M c R)
    (hsob_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {B_tilde : Rd d → ℂ} (hB_meas : AEStronglyMeasurable B_tilde volume)
    (hnoise : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ((Real.log (1 / δ)) ^ (2 / (2 * α + (d : ℝ)))),
      ‖(-B_tilde ((2 * Real.pi) • ζ)) -
          cgoScatteringTransformTruncND hd (alessandriniTruncOrder δ) hX hR hXsub k η
            ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ) hRL‖ ≤
        δ * Real.exp (c * R * alessandriniSchedule c R δ)) :
    let ρ := (Real.log (1 / δ)) ^ (2 / (2 * α + (d : ℝ)))
    let F_noisy : Rd d → ℂ := fun ζ =>
      ((k ^ 2 : ℝ) : ℂ)⁻¹ * (-B_tilde ((2 * Real.pi) • ζ))
    let η_L2 : Lp ℂ 2 (volume : Measure (Rd d)) :=
      (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)
    ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator F_noisy) 2 (volume : Measure (Rd d)),
      ‖cgoBandlimitedReconND ρ F_noisy hmem - η_L2‖ ≤
        (Real.sqrt (unitBallVol d) *
          (2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) + S_H) *
          (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + (d : ℝ)))) :=
  noisy_cgo_alessandrini_L2_log_stability_ND hd hX hR hXsub hk hM hα hSH hη hRL hc hδ0 hδ_le
    hsob_int hsob_le hB_meas.neg hnoise

/-- **Grand Box Green–Alessandrini–DtN Boundary-to-Interior CGO Capstone (`d ≥ 3`):**
For EVERY spatial dimension `d = m + 1 ≥ 3`, EVERY `L > 0`, EVERY wavenumber `k : ℝ`, EVERY
frequency `ξ ∈ ℝᵈ`, and EVERY `s : ℝ`, establishes simultaneously:
1. **Exact `d`-Dim Green's Second Identity** on `Q_L(b)` for all `ContDiff ℝ 2` functions `u, v`.
2. **Exact `d`-Dim Alessandrini Boundary Identity** linking `∫_{Q_L} (q₁ - q₂) u₁ u₂ dx` to the
   boundary flux `boxBoundaryFluxND b L u₁ u₂`.
3. **Exact Boundary-to-Interior CGO Scattering Representation:**
   `∫_{Q_L} e^{-i ζ₁ · x} q(x) u(x) dx = -boxBoundaryFluxND(b, L, e^{-i ζ₁ · (·)}, u)`.
4. **Exact Hähner–Faddeev Spectral Mode Boundary Flux Identity** linking `∂Q_L(b)` to
   `faddeevEigND hd ξ k s L n`.
5. **Dimension-Free Exponential CGO Boundary Perturbation Law** with explicit `2 d L^{d-1}`
   geometric prefactor and `exp((L / 2) β(ξ, s))` amplification. -/
theorem box_greens_alessandrini_dtn_capstone_ND {m : ℕ} (hd : 3 ≤ m + 1)
    (ξ : Rd (m + 1)) (k s : ℝ) {L : ℝ} (hL : 0 < L) :
    let b := cgoFrameND hd ξ
    (∀ {u v : Rd (m + 1) → ℂ}, ContDiff ℝ 2 u → ContDiff ℝ 2 v →
      ∫ x in boxSetND b L, (u x * laplacian v x - laplacian u x * v x) =
        boxBoundaryFluxND b L u v) ∧
    (∀ {q₁ q₂ u₁ u₂ : Rd (m + 1) → ℂ}, ContDiff ℝ 2 u₁ → ContDiff ℝ 2 u₂ →
      (∀ x ∈ boxSetND b L, laplacian u₁ x + (k : ℂ) ^ 2 * u₁ x + q₁ x * u₁ x = 0) →
      (∀ x ∈ boxSetND b L, laplacian u₂ x + (k : ℂ) ^ 2 * u₂ x + q₂ x * u₂ x = 0) →
      ∫ x in boxSetND b L, (q₁ x - q₂ x) * u₁ x * u₂ x = boxBoundaryFluxND b L u₁ u₂) ∧
    (∀ {q u : Rd (m + 1) → ℂ}, ContDiff ℝ 2 u →
      (∀ x ∈ boxSetND b L, laplacian u x + (k : ℂ) ^ 2 * u x + q x * u x = 0) →
      ∫ x in boxSetND b L,
          Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) x) * q x * u x =
        -boxBoundaryFluxND b L (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))) u) ∧
    (∀ n : Fin (m + 1) → ℤ,
      boxBoundaryFluxND b L (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s)))
          (fun x => cgoPlaneWaveND (cgoVec2ND hd ξ k s) x * shiftedModeND hd b L n x) =
        -(faddeevEigND hd ξ k s L n) *
          ∫ x in boxSetND b L,
            Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * shiftedModeND hd b L n x) ∧
    (∀ {δD δN : ℝ} {w : Rd (m + 1) → ℂ},
      (∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
        ‖w (boxPoint b j (L / 2) y)‖ ≤ δD ∧ ‖w (boxPoint b j (-L / 2) y)‖ ≤ δD) →
      (∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
        ‖dirDeriv b j w (boxPoint b j (L / 2) y)‖ ≤ δN ∧
        ‖dirDeriv b j w (boxPoint b j (-L / 2) y)‖ ≤ δN) →
      ‖boxBoundaryFluxND b L (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))) w‖ ≤
        2 * ((m + 1 : ℕ) : ℝ) * L ^ m *
          (δN + (‖ξ‖ / 2 + cgoAlpha k s + cgoBetaND ξ s) * δD) *
          Real.exp ((L / 2) * cgoBetaND ξ s)) :=
  ⟨fun hu hv => box_greens_second_identity_ND (cgoFrameND hd ξ) hL hu hv,
   fun hu₁ hu₂ hp1 hp2 =>
     box_alessandrini_boundary_identity_ND (cgoFrameND hd ξ) hL k hu₁ hu₂ hp1 hp2,
   fun hu hp => cgo_scattering_eq_neg_boxBoundaryFlux_ND hd ξ k s hL hu hp,
   fun n => boxBoundaryFluxND_cgoPlaneWave_mul_shiftedMode hd ξ k s hL n,
   fun hwD hwN =>
     norm_cgo_boxBoundaryFluxND_perturbation_le hd ξ k s hL hwD hwN⟩

end BoundaryStabilityAndCapstone

end MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
