/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
public import MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D

/-!
# Measurable `L∞` Weak `H¹(Q_L)` Dirichlet Solver, DtN Pairing & Monotone Uniqueness (AH64)

Lifts the Hilbert Sobolev `H¹(Q_L)` Dirichlet solver and weak conormal Dirichlet-to-Neumann (DtN)
framework of `BoxSobolevH1DtN3D` (`AH51`) from continuous conductivity fields to **arbitrary
`AEStronglyMeasurable` uniformly elliptic `L∞` symmetric matrix fields** `A : R3 → Mat₃(ℝ)` on the
3D cube `Q_L = [-L/2, L/2]³` — requiring ZERO continuity or smoothness of `A`, and thereby providing
the foundational PDE/DtN layer for discontinuous jump-interface and `L∞` 3D Calderón inverse
problems:

1. **Section 1 — Measurable `L∞` Elliptic Tensors & `L²` Multiplier (`IsMeasurableAnisoElliptic`):**
   - `IsMeasurableAnisoElliptic L c_min C_max A`: entrywise `AEStronglyMeasurable` on `μBox3 L`
     together with `∀ᵐ x ∂(μBox3 L)` symmetry and uniform ellipticity `c_min I ≤ A(x) ≤ C_max I`.
   - Bounded linear operator `mulAnisoLpMeas` on `L²(μBox3 L; ℝ³)` with operator norm `≤ C_max`,
     plus bilinearity, symmetry, Cauchy–Schwarz, coercivity, continuity, and a.e.-congruence of
     `h1AnisoBilin L A`.
2. **Section 2 — Unconditional Measurable Weak `H¹(Q_L)` Dirichlet Solver, DtN Pairing,
   Variational Minimization & Weak Alessandrini Identity:**
   - `exists_unique_weakAnisoDirichletLiftMeas` & `weakAnisoDirichletLiftMeas` (via
     `hilbert_lax_milgram_exists_unique`) with sharp energy bound
     `‖∇u_g‖_{L²} ≤ √(C_max / c_min) ‖∇g‖_{L²}`.
   - `weakAnisoDtNPairingMeas` (symmetric, trace-class invariant, polarized), exact energy gap
     `weak_aniso_dirichlet_energy_gap_H1_meas`, variational `sInf` formula over `C²₀(Q_L)`,
     `HasEqualWeakH1MeasurableAnisoDtN`, exact weak Alessandrini identity
     `weak_aniso_alessandrini_H1_meas`, complexified `weakAnisoDirichletLiftMeasC`, and exact
     compatibility bridges with the continuous theory of `BoxSobolevH1DtN3D`.
3. **Section 3 — Perturbation Stability, Dominated Convergence of DtN Maps, Unconditional 3D `L∞`
   Anisotropic Monotone Uniqueness & Discontinuous Jump-Interface Witness:**
   - Quantitative `L²` and `L∞` stability of weak solutions and DtN maps.
   - `tendsto_weakAnisoDirichletLiftMeas_of_ae_tendsto` and
     `tendsto_weakAnisoDtNPairingMeas_of_ae_tendsto`: dominated convergence of weak `H¹(Q_L)`
     Dirichlet solutions and weak conormal DtN pairings under a.e. convergence `A_n → A` with
     uniform ellipticity bounds.
   - `weakAnisoDtNPairingMeas_mono` and **unconditional 3D measurable `L∞` anisotropic monotone
     Calderón uniqueness** at any constant symmetric positive-definite background `M₀`
     (`measurable_aniso_calderon_monotone_ge_const_bg_3D_H1` and
     `measurable_aniso_calderon_monotone_le_const_bg_3D_H1`): if `A₂ ⪰ M₀` a.e. (or `A₂ ⪯ M₀` a.e.)
     and `Λ_{A₂} = Λ_{M₀}` in weak `H¹(Q_L)`, then `A₂ =ᵐ[μBox3 L] M₀` (ZERO smoothness on `A₂`!).
   - Explicit discontinuous planar jump-interface conductivity `piecewiseConstIsoMat3 c₁ c₂`
     proved non-continuous at `0`, measurable uniformly elliptic, solvable on `cornerSqTrace L`, and
     strictly distinguished from the homogeneous background `c₁ • 1` by its weak `H¹(Q_L)` DtN map.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D

/-! ## Section 1: Measurable `L∞` Elliptic Tensors & Bounded `L²` Multiplier -/

section MeasurableElliptic

private lemma dotProduct_smul_one_mulVec (c : ℝ) (v : Fin 3 → ℝ) :
    dotProduct v ((c • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec v) = c * ∑ i : Fin 3, v i ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Uniformly elliptic symmetric measurable `L∞` anisotropic conductivity tensor on the 3D cube
`Q_L = boxSetND b3 L`: entrywise `AEStronglyMeasurable` on `μBox3 L`, symmetric and uniformly
elliptic with constants `c_min, C_max` almost everywhere on `μBox3 L`. -/
def IsMeasurableAnisoElliptic (L c_min C_max : ℝ) (A : AnisoMatR 3) : Prop :=
  (∀ i j : Fin 3, AEStronglyMeasurable (fun x => A x i j) (μBox3 L)) ∧
  (∀ᵐ x ∂(μBox3 L), (A x).IsSymm ∧
    ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
      dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))

/-- Exact volume of the 3D cube `boxSetND b3 L`: `volume (boxSetND b3 L) = ENNReal.ofReal (L^3)`. -/
theorem volume_boxSetND_b3 {L : ℝ} (hL : 0 < L) :
    volume (boxSetND b3 L) = ENNReal.ofReal (L ^ 3) := by
  have hpre : boxCoordEquiv b3 ⁻¹' boxSetND b3 L =
      Set.univ.pi (fun _ : Fin 3 => Set.Ioc (-L / 2) (L / 2)) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_univ_pi, boxSetND, Set.mem_ofPred_eq,
      boxCoordEquiv_inner]
  rw [← (measurePreserving_boxCoordEquiv b3).measure_preimage
      (measurableSet_boxSetND b3 L).nullMeasurableSet,
    hpre, volume_pi_pi]
  simp only [Real.volume_Ioc, show L / 2 - -L / 2 = L by ring, Fin.prod_univ_three]
  rw [← ENNReal.ofReal_mul hL.le, ← ENNReal.ofReal_mul (mul_nonneg hL.le hL.le)]
  congr 1; ring

/-- The cube measure `μBox3 L` is nonzero for every `L > 0`. -/
theorem μBox3_ne_zero {L : ℝ} (hL : 0 < L) : μBox3 L ≠ 0 := by
  intro h0
  have huniv : (μBox3 L) Set.univ = 0 := by rw [h0]; rfl
  rw [Measure.restrict_apply_univ, volume_boxSetND_b3 hL] at huniv
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (L ^ 3) := ENNReal.ofReal_pos.mpr (pow_pos hL 3)
  exact hpos.ne' huniv

/-- Upper ellipticity constant `C_max` dominates `c_min` (and is positive when `c_min > 0`). -/
theorem c_min_le_C_max_of_measurable {L c_min C_max : ℝ} (hL : 0 < L) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) : c_min ≤ C_max := by
  have : (ae (μBox3 L)).NeBot := ae_neBot.mpr (μBox3_ne_zero hL)
  obtain ⟨x, _, hell⟩ := hE.2.exists
  have h1 := (hell ![1, 0, 0]).1
  have h2 := (hell ![1, 0, 0]).2
  simp [Fin.sum_univ_three] at h1 h2
  linarith

/-- Any continuous uniformly elliptic anisotropic tensor is measurably uniformly elliptic. -/
theorem isMeasurableAnisoElliptic_of_continuous {L c_min C_max : ℝ} {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) :
    IsMeasurableAnisoElliptic L c_min C_max A :=
  ⟨fun i j => (hA_cont i j).aestronglyMeasurable, Eventually.of_forall hE⟩

/-- Any constant symmetric elliptic matrix field is measurably uniformly elliptic. -/
theorem isMeasurableAnisoElliptic_const {L c_min C_max : ℝ} {M₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hM_sym : M₀.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M₀.mulVec v) ∧
      dotProduct v (M₀.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2)) :
    IsMeasurableAnisoElliptic L c_min C_max (fun _ => M₀) :=
  ⟨fun _ _ => aestronglyMeasurable_const, Eventually.of_forall fun _ => ⟨hM_sym, hM_ell⟩⟩

/-- Any `AEStronglyMeasurable` isotropic conductivity bounded a.e. in `[c_min, C_max]` defines a
measurably uniformly elliptic conductivity tensor `isoMat3 γ`. -/
theorem isMeasurableAnisoElliptic_isoMat3 {L c_min C_max : ℝ} {γ : R3 → ℝ}
    (hγ_meas : AEStronglyMeasurable γ (μBox3 L))
    (hbnd : ∀ᵐ x ∂(μBox3 L), c_min ≤ γ x ∧ γ x ≤ C_max) :
    IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ) := by
  refine ⟨fun i j => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      simpa [isoMat3, Matrix.smul_apply, Matrix.one_apply_eq] using hγ_meas
    · have h0 : (fun x => isoMat3 γ x i j) = fun _ => (0 : ℝ) := by
        funext x; simp [isoMat3, Matrix.smul_apply, Matrix.one_apply_ne hij]
      rw [h0]; exact aestronglyMeasurable_const
  · filter_upwards [hbnd] with x ⟨hlo, hhi⟩
    refine ⟨?_, fun v => ?_⟩
    · unfold isoMat3; ext i j; simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
    · have hdot : dotProduct v ((isoMat3 γ x).mulVec v) = γ x * ∑ i : Fin 3, v i ^ 2 :=
        dotProduct_smul_one_mulVec (γ x) v
      rw [hdot]
      have hnn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact ⟨mul_le_mul_of_nonneg_right hlo hnn, mul_le_mul_of_nonneg_right hhi hnn⟩

/-- Measurable uniform ellipticity is invariant under a.e. equality on `μBox3 L`. -/
theorem isMeasurableAnisoElliptic_congr_ae {L c_min C_max : ℝ} {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hae : A₁ =ᵐ[μBox3 L] A₂) :
    IsMeasurableAnisoElliptic L c_min C_max A₂ := by
  refine ⟨fun i j => (hE₁.1 i j).congr ?_, ?_⟩
  · filter_upwards [hae] with x hx; rw [hx]
  · filter_upwards [hE₁.2, hae] with x hx hxeq; rwa [← hxeq]

/-- Pointwise symmetric positive-definite Cauchy–Schwarz bound for an elliptic `3 × 3` matrix. -/
theorem abs_aniso_quad_le_meas {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ, c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M.mulVec v) ∧
      dotProduct v (M.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    (v w : Fin 3 → ℝ) :
    |dotProduct v (M.mulVec w)| ≤
      C_max * Real.sqrt (∑ i : Fin 3, v i ^ 2) * Real.sqrt (∑ i : Fin 3, w i ^ 2) := by
  have hQnn : ∀ z : Fin 3 → ℝ, 0 ≤ dotProduct z (M.mulVec z) := fun z =>
    le_trans (mul_nonneg hc_min.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hM_ell z).1
  have hsym : ∀ a b : Fin 3 → ℝ,
      dotProduct a (M.mulVec b) = dotProduct b (M.mulVec a) := fun a b => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_sym.eq, dotProduct_comm]
  have hcs_sq : (dotProduct v (M.mulVec w)) ^ 2 ≤
      dotProduct v (M.mulVec v) * dotProduct w (M.mulVec w) := by
    by_cases hw0 : dotProduct w (M.mulVec w) = 0
    · have hdisc : ∀ t : ℝ,
          0 ≤ dotProduct v (M.mulVec v) + 2 * t * dotProduct v (M.mulVec w) := by
        intro t
        have hnn := hQnn (v + t • w)
        have hexp : dotProduct (v + t • w) (M.mulVec (v + t • w)) =
            dotProduct v (M.mulVec v) + 2 * t * dotProduct v (M.mulVec w) +
              t ^ 2 * dotProduct w (M.mulVec w) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
            hsym w v]
          simp only [smul_eq_mul]; ring
        rw [hexp, hw0, mul_zero, add_zero] at hnn
        exact hnn
      have hvw0 : dotProduct v (M.mulVec w) = 0 := by
        by_contra hne
        have h1 := hdisc (-(dotProduct v (M.mulVec v) + 1) / (2 * dotProduct v (M.mulVec w)))
        have hmul : 2 * (-(dotProduct v (M.mulVec v) + 1) / (2 * dotProduct v (M.mulVec w))) *
            dotProduct v (M.mulVec w) = -(dotProduct v (M.mulVec v) + 1) := by
          field_simp [hne]
        linarith
      rw [hvw0, hw0]; norm_num
    · have hwp : 0 < dotProduct w (M.mulVec w) := lt_of_le_of_ne (hQnn w) (Ne.symm hw0)
      set t : ℝ := -dotProduct v (M.mulVec w) / dotProduct w (M.mulVec w)
      have hnn := hQnn (v + t • w)
      have hexp : dotProduct (v + t • w) (M.mulVec (v + t • w)) =
          dotProduct v (M.mulVec v) + 2 * t * dotProduct v (M.mulVec w) +
            t ^ 2 * dotProduct w (M.mulVec w) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
          hsym w v]
        simp only [smul_eq_mul]; ring
      rw [hexp] at hnn
      have hmul := mul_nonneg hnn hwp.le
      have hsimp : (dotProduct v (M.mulVec v) + 2 * t * dotProduct v (M.mulVec w) +
          t ^ 2 * dotProduct w (M.mulVec w)) * dotProduct w (M.mulVec w) =
          dotProduct v (M.mulVec v) * dotProduct w (M.mulVec w) -
            (dotProduct v (M.mulVec w)) ^ 2 := by
        dsimp only [t]; field_simp [hwp.ne']; ring
      linarith
  have hCnn : 0 ≤ C_max := by
    have h1 := (hM_ell ![1, 0, 0]).1; have h2 := (hM_ell ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2; linarith
  have hle_sq : (dotProduct v (M.mulVec w)) ^ 2 ≤
      (C_max * Real.sqrt (∑ i : Fin 3, v i ^ 2) * Real.sqrt (∑ i : Fin 3, w i ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc (dotProduct v (M.mulVec w)) ^ 2
        ≤ dotProduct v (M.mulVec v) * dotProduct w (M.mulVec w) := hcs_sq
      _ ≤ (C_max * ∑ i : Fin 3, v i ^ 2) * (C_max * ∑ i : Fin 3, w i ^ 2) :=
          mul_le_mul (hM_ell v).2 (hM_ell w).2 (hQnn w)
            (mul_nonneg hCnn (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = C_max ^ 2 * (∑ i : Fin 3, v i ^ 2) * (∑ i : Fin 3, w i ^ 2) := by ring
  have hrhsnn : 0 ≤ C_max * Real.sqrt (∑ i : Fin 3, v i ^ 2) *
      Real.sqrt (∑ i : Fin 3, w i ^ 2) :=
    mul_nonneg (mul_nonneg hCnn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [← sq_abs] at hle_sq
  nlinarith [abs_nonneg (dotProduct v (M.mulVec w))]

/-- Pointwise operator norm bound `‖M · v‖ ≤ C_max ‖v‖` for symmetric uniformly elliptic `M`. -/
theorem norm_mulVec_le_of_elliptic_meas {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ, c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M.mulVec v) ∧
      dotProduct v (M.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(WithLp.toLp 2 (M.mulVec v.ofLp) : EuclideanSpace ℝ (Fin 3))‖ ≤ C_max * ‖v‖ := by
  set w : Fin 3 → ℝ := M.mulVec v.ofLp
  have hCnn : 0 ≤ C_max := by
    have h1 := (hM_ell ![1, 0, 0]).1; have h2 := (hM_ell ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2; linarith
  have hw_sq : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ∑ i : Fin 3, w i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin 3, v i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hdot : dotProduct w (M.mulVec v.ofLp) = ∑ i : Fin 3, w i ^ 2 := by
    simp [dotProduct, w, sq]
  have hcs := abs_aniso_quad_le_meas hc_min hM_sym hM_ell w v.ofLp
  rw [hdot, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← hw_sq, ← hv_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hcs
  by_cases h0 : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 3))‖ = 0
  · rw [h0]; exact mul_nonneg hCnn (norm_nonneg _)
  · have hp : 0 < ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 3))‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Bounded linear operator on `L²(Q_L; ℝ³)` given by pointwise multiplication by a measurable `L∞`
uniformly elliptic symmetric matrix field `A : AnisoMatR 3`. -/
noncomputable def mulAnisoLpMeas {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) :
    Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L) →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L) := by
  have hCnn : 0 ≤ C_max := le_trans hc_min.le (c_min_le_C_max_of_measurable hL hE)
  have hmeas : ∀ g : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L),
      AEStronglyMeasurable
        (fun x => (WithLp.toLp 2 ((A x).mulVec (g x).ofLp) : EuclideanSpace ℝ (Fin 3)))
        (μBox3 L) := fun g => by
    have h1 : AEStronglyMeasurable (fun x => (g x).ofLp) (μBox3 L) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable g)
    have hcomp : ∀ i : Fin 3, AEStronglyMeasurable
        (fun x => ∑ j : Fin 3, A x i j * (g x) j) (μBox3 L) := fun i =>
      Finset.aestronglyMeasurable_sum Finset.univ fun j _ =>
        (hE.1 i j).mul ((continuous_apply j).comp_aestronglyMeasurable h1)
    have hsum_eq : (fun x => (WithLp.toLp 2 ((A x).mulVec (g x).ofLp) :
          EuclideanSpace ℝ (Fin 3))) =
        fun x => ∑ i : Fin 3,
          (∑ j : Fin 3, A x i j * (g x) j) • EuclideanSpace.single i (1 : ℝ) := by
      funext x; ext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
    rw [hsum_eq]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
      (hcomp i).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hmem : ∀ g : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L),
      MemLp (fun x => (WithLp.toLp 2 ((A x).mulVec (g x).ofLp) : EuclideanSpace ℝ (Fin 3)))
        2 (μBox3 L) := fun g => by
    refine ((Lp.memLp g).norm.const_mul C_max).mono' (hmeas g) ?_
    filter_upwards [hE.2] with x hx
    exact norm_mulVec_le_of_elliptic_meas hc_min hx.1 hx.2 (g x)
  refine LinearMap.mkContinuous
    { toFun := fun g => (hmem g).toLp _
      map_add' := fun g₁ g₂ => by
        apply Lp.ext
        filter_upwards [(hmem (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((hmem g₁).toLp _) ((hmem g₂).toLp _),
          (hmem g₁).coeFn_toLp, (hmem g₂).coeFn_toLp, Lp.coeFn_add g₁ g₂] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
        ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c g => by
        apply Lp.ext
        filter_upwards [(hmem (c • g)).coeFn_toLp, Lp.coeFn_smul c ((hmem g).toLp _),
          (hmem g).coeFn_toLp, Lp.coeFn_smul c g] with x h1 h2 h3 h4
        dsimp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
        ext i; simp [Matrix.mulVec_smul] }
    C_max fun g => by
      have hnorm : ‖(hmem g).toLp _‖ ≤ ‖C_max • g‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        have he : eLpNorm ((hmem g).toLp _) 2 (μBox3 L) ≤ eLpNorm (C_max • g) 2 (μBox3 L) := by
          refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
          filter_upwards [(hmem g).coeFn_toLp, Lp.coeFn_smul C_max g, hE.2] with x h1 h2 hx
          rw [h1, h2, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hCnn]
          exact norm_mulVec_le_of_elliptic_meas hc_min hx.1 hx.2 (g x)
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (C_max • g)) he
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hCnn] using hnorm

/-- Pointwise a.e. evaluation of `mulAnisoLpMeas`. -/
theorem mulAnisoLpMeas_coeFn {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    (g : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)) :
    (mulAnisoLpMeas hL hc_min hE g) =ᵐ[μBox3 L]
      (fun x => (WithLp.toLp 2 ((A x).mulVec (g x).ofLp) : EuclideanSpace ℝ (Fin 3))) := by
  unfold mulAnisoLpMeas
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Operator norm bound `‖mulAnisoLpMeas A g‖ ≤ C_max * ‖g‖`. -/
theorem mulAnisoLpMeas_norm_le {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    (g : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)) :
    ‖mulAnisoLpMeas hL hc_min hE g‖ ≤ C_max * ‖g‖ := by
  have hCnn : 0 ≤ C_max := le_trans hc_min.le (c_min_le_C_max_of_measurable hL hE)
  have hnorm : ‖mulAnisoLpMeas hL hc_min hE g‖ ≤ ‖C_max • g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    have he : eLpNorm (mulAnisoLpMeas hL hc_min hE g) 2 (μBox3 L) ≤
        eLpNorm (C_max • g) 2 (μBox3 L) := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [mulAnisoLpMeas_coeFn hL hc_min hE g, Lp.coeFn_smul C_max g, hE.2]
        with x h1 h2 hx
      rw [h1, h2, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hCnn]
      exact norm_mulVec_le_of_elliptic_meas hc_min hx.1 hx.2 (g x)
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (C_max • g)) he
  simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hCnn] using hnorm

private lemma h1GradLp_coeFn_meas (L : ℝ) (u : H1Box3 L) :
    (h1GradLp L u) =ᵐ[μBox3 L] fun x => gradProjCLM (u.1 x) :=
  gradProjCLM.coeFn_compLp u.1

private lemma h1GradNormSq_eq_integral_meas (L : ℝ) (u : H1Box3 L) :
    h1GradNormSq L u =
      ∫ x, ∑ i : Fin 3, ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2 ∂(μBox3 L) := by
  unfold h1GradNormSq
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gradProjCLM.coeFn_compLp u.1] with x hx
  change inner ℝ ((gradProjCLM.compLp u.1) x) ((gradProjCLM.compLp u.1) x) = _
  rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [gradProjCLM, Real.norm_eq_abs, sq_abs]

private lemma inner_gradProjCLM_mulVec_meas (a b : EuclideanSpace ℝ (Fin 4))
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    inner ℝ (gradProjCLM a) (WithLp.toLp 2 (M.mulVec (gradProjCLM b).ofLp) :
      EuclideanSpace ℝ (Fin 3)) =
    dotProduct (fun i : Fin 3 => a i.succ) (M.mulVec (fun j : Fin 3 => b j.succ)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- Representation of `h1AnisoBilin L A u v` as an `L²` inner product via `mulAnisoLpMeas`. -/
theorem h1AnisoBilin_eq_inner_meas {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) (u v : H1Box3 L) :
    h1AnisoBilin L A u v =
      ⟪h1GradLp L u, mulAnisoLpMeas hL hc_min hE (h1GradLp L v)⟫ := by
  rw [MeasureTheory.L2.inner_def]
  unfold h1AnisoBilin
  refine integral_congr_ae ?_
  have hmem_v := mulAnisoLpMeas_coeFn hL hc_min hE (h1GradLp L v)
  filter_upwards [h1GradLp_coeFn_meas L u, h1GradLp_coeFn_meas L v, hmem_v] with x hu hv hmv
  rw [hmv, hu, hv, inner_gradProjCLM_mulVec_meas]

/-- Integrability of the pointwise quadratic form `(∇u)ᵀ A (∇v)` for measurable elliptic `A`. -/
theorem integrable_h1AnisoBilin_integrand_meas {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    (u v : H1Box3 L) :
    Integrable (fun x =>
      dotProduct (fun i : Fin 3 => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
        ((A x).mulVec (fun j : Fin 3 => (v.1 x : EuclideanSpace ℝ (Fin 4)) j.succ)))
      (μBox3 L) := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (h1GradLp L u)
    (mulAnisoLpMeas hL hc_min hE (h1GradLp L v))
  refine hi.congr ?_
  filter_upwards [h1GradLp_coeFn_meas L u, h1GradLp_coeFn_meas L v,
    mulAnisoLpMeas_coeFn hL hc_min hE (h1GradLp L v)] with x hu hv hm
  rw [hm, hu, hv, inner_gradProjCLM_mulVec_meas]

/-- Symmetry of `h1AnisoBilin L A` under a.e. symmetry of `A`. -/
theorem h1AnisoBilin_symm_meas {L : ℝ} {A : AnisoMatR 3}
    (hS : ∀ᵐ x ∂(μBox3 L), (A x).IsSymm) (u v : H1Box3 L) :
    h1AnisoBilin L A u v = h1AnisoBilin L A v u := by
  unfold h1AnisoBilin
  refine integral_congr_ae ?_
  filter_upwards [hS] with x hx
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hx.eq, dotProduct_comm]

theorem h1AnisoBilin_congr_ae_mat {L : ℝ} {A₁ A₂ : AnisoMatR 3}
    (hae : A₁ =ᵐ[μBox3 L] A₂) (u v : H1Box3 L) :
    h1AnisoBilin L A₁ u v = h1AnisoBilin L A₂ u v := by
  unfold h1AnisoBilin
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx; rw [hx]

theorem h1AnisoBilin_add_left_meas {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) (u₁ u₂ v : H1Box3 L) :
    h1AnisoBilin L A (u₁ + u₂) v = h1AnisoBilin L A u₁ v + h1AnisoBilin L A u₂ v := by
  simp only [h1AnisoBilin_eq_inner_meas hL hc_min hE, map_add, inner_add_left]

theorem h1AnisoBilin_add_right_meas {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) (u v₁ v₂ : H1Box3 L) :
    h1AnisoBilin L A u (v₁ + v₂) = h1AnisoBilin L A u v₁ + h1AnisoBilin L A u v₂ := by
  simp only [h1AnisoBilin_eq_inner_meas hL hc_min hE, map_add, inner_add_right]

theorem h1AnisoBilin_sub_left_meas {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) (u₁ u₂ v : H1Box3 L) :
    h1AnisoBilin L A (u₁ - u₂) v = h1AnisoBilin L A u₁ v - h1AnisoBilin L A u₂ v := by
  simp only [h1AnisoBilin_eq_inner_meas hL hc_min hE, map_sub, inner_sub_left]

theorem h1AnisoBilin_sub_right_meas {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) (u v₁ v₂ : H1Box3 L) :
    h1AnisoBilin L A u (v₁ - v₂) = h1AnisoBilin L A u v₁ - h1AnisoBilin L A u v₂ := by
  simp only [h1AnisoBilin_eq_inner_meas hL hc_min hE, map_sub, inner_sub_right]

theorem h1AnisoBilin_smul_left_meas {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) (c : ℝ) (u v : H1Box3 L) :
    h1AnisoBilin L A (c • u) v = c * h1AnisoBilin L A u v := by
  simp only [h1AnisoBilin_eq_inner_meas hL hc_min hE, map_smul, inner_smul_left,
    RCLike.conj_to_real]

theorem h1AnisoBilin_smul_right_meas {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) (c : ℝ) (u v : H1Box3 L) :
    h1AnisoBilin L A u (c • v) = c * h1AnisoBilin L A u v := by
  simp only [h1AnisoBilin_eq_inner_meas hL hc_min hE, map_smul, inner_smul_right]

/-- Gradient Cauchy–Schwarz bound on `h1AnisoBilin` for measurable uniformly elliptic `A`. -/
theorem abs_h1AnisoBilin_le_meas {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) (u v : H1Box3 L) :
    |h1AnisoBilin L A u v| ≤
      C_max * Real.sqrt (h1GradNormSq L u) * Real.sqrt (h1GradNormSq L v) := by
  rw [h1AnisoBilin_eq_inner_meas hL hc_min hE]
  have h1 : |⟪h1GradLp L u, mulAnisoLpMeas hL hc_min hE (h1GradLp L v)⟫| ≤
      ‖h1GradLp L u‖ * ‖mulAnisoLpMeas hL hc_min hE (h1GradLp L v)‖ :=
    abs_real_inner_le_norm _ _
  have h2 : ‖mulAnisoLpMeas hL hc_min hE (h1GradLp L v)‖ ≤ C_max * ‖h1GradLp L v‖ :=
    mulAnisoLpMeas_norm_le hL hc_min hE (h1GradLp L v)
  unfold h1GradNormSq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  calc |⟪h1GradLp L u, mulAnisoLpMeas hL hc_min hE (h1GradLp L v)⟫|
      ≤ ‖h1GradLp L u‖ * (C_max * ‖h1GradLp L v‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ = C_max * ‖h1GradLp L u‖ * ‖h1GradLp L v‖ := by ring

/-- Lower ellipticity bound `c_min * ‖∇u‖_{L²}² ≤ h1AnisoBilin L A u u`. -/
theorem h1AnisoBilin_ge_elliptic_meas {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) (u : H1Box3 L) :
    c_min * h1GradNormSq L u ≤ h1AnisoBilin L A u u := by
  rw [h1GradNormSq_eq_integral_meas, ← integral_const_mul]
  have hint_l : Integrable
      (fun x => c_min * ∑ i : Fin 3,
        ((u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ) ^ 2) (μBox3 L) := by
    have h1 := L2.integrable_inner (𝕜 := ℝ) (h1GradLp L u) (h1GradLp L u)
    refine (h1.const_mul c_min).congr ?_
    filter_upwards [gradProjCLM.coeFn_compLp u.1] with x hx
    change c_min * inner ℝ ((gradProjCLM.compLp u.1) x) ((gradProjCLM.compLp u.1) x) = _
    rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    simp [gradProjCLM, Real.norm_eq_abs, sq_abs]
  have hint_r := integrable_h1AnisoBilin_integrand_meas hL hc_min hE u u
  refine integral_mono_ae hint_l hint_r ?_
  filter_upwards [hE.2] with x hx
  exact (hx.2 (fun i : Fin 3 => (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)).1

/-- Upper ellipticity bound `h1AnisoBilin L A u u ≤ C_max * ‖∇u‖_{L²}²`. -/
theorem h1AnisoBilin_le_upper_meas {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) (u : H1Box3 L) :
    h1AnisoBilin L A u u ≤ C_max * h1GradNormSq L u := by
  have h1 := (le_abs_self _).trans (abs_h1AnisoBilin_le_meas hL hc_min hE u u)
  have hsq : Real.sqrt (h1GradNormSq L u) * Real.sqrt (h1GradNormSq L u) = h1GradNormSq L u :=
    Real.mul_self_sqrt (by unfold h1GradNormSq; positivity)
  linarith [show C_max * Real.sqrt (h1GradNormSq L u) * Real.sqrt (h1GradNormSq L u) =
      C_max * h1GradNormSq L u by rw [mul_assoc, hsq]]

/-- Continuity of `v ↦ h1AnisoBilin L A u v` on `H1Box3 L` for measurable elliptic `A`. -/
theorem continuous_h1AnisoBilin_right_meas {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A) (u : H1Box3 L) :
    Continuous (fun v : H1Box3 L => h1AnisoBilin L A u v) := by
  have heq : (fun v : H1Box3 L => h1AnisoBilin L A u v) =
      fun v => ⟪h1GradLp L u, mulAnisoLpMeas hL hc_min hE (h1GradLp L v)⟫ :=
    funext fun v => h1AnisoBilin_eq_inner_meas hL hc_min hE u v
  rw [heq]
  exact continuous_const.inner
    ((mulAnisoLpMeas hL hc_min hE).continuous.comp (h1GradLp L).continuous)

/-- Matrix subtraction splits `h1AnisoBilin` for measurable uniformly elliptic `A₁, A₂`. -/
theorem h1AnisoBilin_sub_mat_meas {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (u v : H1Box3 L) :
    h1AnisoBilin L (fun x => A₁ x - A₂ x) u v =
      h1AnisoBilin L A₁ u v - h1AnisoBilin L A₂ u v := by
  unfold h1AnisoBilin
  rw [← integral_sub (integrable_h1AnisoBilin_integrand_meas hL hc_min hE₁ u v)
    (integrable_h1AnisoBilin_integrand_meas hL hc_min hE₂ u v)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Matrix.sub_mulVec, dotProduct_sub]

end MeasurableElliptic

/-! ## Section 2: Measurable Weak `H¹(Q_L)` Dirichlet Solver, DtN Pairing & Weak Alessandrini -/

section MeasurableDirichletSolver

private noncomputable def h10AnisoBilinCLMMeas {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) :
    H10Box3 L hL →L[ℝ] H10Box3 L hL →L[ℝ] ℝ := by
  have hCnn : 0 ≤ C_max := le_trans hc_min.le (c_min_le_C_max_of_measurable hL hE)
  have hgrad_le : ∀ u : H1Box3 L, Real.sqrt (h1GradNormSq L u) ≤ ‖u‖ := fun u => by
    have hsq : h1GradNormSq L u ≤ ‖u‖ ^ 2 := by
      rw [h1_norm_sq_eq]; unfold h1ValNormSq; linarith [sq_nonneg ‖h1ValLp L u‖]
    simpa [Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_le_sqrt hsq
  let B_lin : H10Box3 L hL →ₗ[ℝ] H10Box3 L hL →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => h1AnisoBilin L A u.1 v.1
          map_add' := fun v₁ v₂ => h1AnisoBilin_add_right_meas hL hc_min hE u.1 v₁.1 v₂.1
          map_smul' := fun c v => h1AnisoBilin_smul_right_meas hL hc_min hE c u.1 v.1 }
      map_add' := fun u₁ u₂ => by
        ext v; exact h1AnisoBilin_add_left_meas hL hc_min hE u₁.1 u₂.1 v.1
      map_smul' := fun c u => by
        ext v; exact h1AnisoBilin_smul_left_meas hL hc_min hE c u.1 v.1 }
  refine LinearMap.mkContinuous₂ B_lin C_max fun u v => ?_
  change |h1AnisoBilin L A u.1 v.1| ≤ C_max * ‖u.1‖ * ‖v.1‖
  exact (abs_h1AnisoBilin_le_meas hL hc_min hE u.1 v.1).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hgrad_le u.1) hCnn) (hgrad_le v.1)
      (Real.sqrt_nonneg _) (mul_nonneg hCnn (norm_nonneg u.1)))

private noncomputable def h10BdryFuncCLMMeas {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (g : H1Box3 L) :
    StrongDual ℝ (H10Box3 L hL) := by
  have hCnn : 0 ≤ C_max := le_trans hc_min.le (c_min_le_C_max_of_measurable hL hE)
  have hgrad_le : ∀ u : H1Box3 L, Real.sqrt (h1GradNormSq L u) ≤ ‖u‖ := fun u => by
    have hsq : h1GradNormSq L u ≤ ‖u‖ ^ 2 := by
      rw [h1_norm_sq_eq]; unfold h1ValNormSq; linarith [sq_nonneg ‖h1ValLp L u‖]
    simpa [Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_le_sqrt hsq
  refine LinearMap.mkContinuous
    { toFun := fun v : H10Box3 L hL => h1AnisoBilin L A g v.1
      map_add' := fun v₁ v₂ => h1AnisoBilin_add_right_meas hL hc_min hE g v₁.1 v₂.1
      map_smul' := fun c v => h1AnisoBilin_smul_right_meas hL hc_min hE c g v.1 }
    (C_max * ‖g‖) fun v => ?_
  change |h1AnisoBilin L A g v.1| ≤ C_max * ‖g‖ * ‖v.1‖
  exact (abs_h1AnisoBilin_le_meas hL hc_min hE g v.1).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hgrad_le g) hCnn) (hgrad_le v.1)
      (Real.sqrt_nonneg _) (mul_nonneg hCnn (norm_nonneg g)))

/-- **Existence and Uniqueness of the Weak `H¹(Q_L)` Dirichlet Solution for Measurable `L∞` `A`:**
for EVERY `L > 0`, EVERY `AEStronglyMeasurable` uniformly elliptic symmetric matrix field `A`, and
EVERY boundary trace datum `g ∈ H¹(Q_L)`, there exists a **UNIQUE** `u ∈ H¹(Q_L)` with
`u - g ∈ H¹₀(Q_L)` and `∀ e ∈ H¹₀(Q_L), ∫_{Q_L} (∇u)ᵀ A (∇e) dx = 0`. -/
theorem exists_unique_weakAnisoDirichletLiftMeas {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (g : H1Box3 L) :
    ∃! u : H1Box3 L, u - g ∈ H10Box3 L hL ∧
      ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0 := by
  have hCpos : 0 < C_max := lt_of_lt_of_le hc_min (c_min_le_C_max_of_measurable hL hE)
  have hgrad_le : ∀ u : H1Box3 L, Real.sqrt (h1GradNormSq L u) ≤ ‖u‖ := fun u => by
    have hsq : h1GradNormSq L u ≤ ‖u‖ ^ 2 := by
      rw [h1_norm_sq_eq]; unfold h1ValNormSq; linarith [sq_nonneg ‖h1ValLp L u‖]
    simpa [Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_le_sqrt hsq
  let α : ℝ := c_min / (1 + L ^ 2 / 12)
  have hα : 0 < α := div_pos hc_min (by positivity)
  have hB_bd : ∀ u v : H10Box3 L hL,
      |h10AnisoBilinCLMMeas hL hc_min hE u v| ≤ C_max * ‖u‖ * ‖v‖ := fun u v => by
    change |h1AnisoBilin L A u.1 v.1| ≤ C_max * ‖u.1‖ * ‖v.1‖
    exact (abs_h1AnisoBilin_le_meas hL hc_min hE u.1 v.1).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hgrad_le u.1) hCpos.le) (hgrad_le v.1)
        (Real.sqrt_nonneg _) (mul_nonneg hCpos.le (norm_nonneg u.1)))
  have hB_coerc : ∀ u : H10Box3 L hL,
      α * ‖u‖ ^ 2 ≤ h10AnisoBilinCLMMeas hL hc_min hE u u := fun u => by
    change α * ‖u.1‖ ^ 2 ≤ h1AnisoBilin L A u.1 u.1
    have hp := h10_norm_sq_le_grad hL u.2
    have hell := h1AnisoBilin_ge_elliptic_meas hL hc_min hE u.1
    have hpos : 0 < 1 + L ^ 2 / 12 := by positivity
    have hstep : α * ‖u.1‖ ^ 2 ≤ c_min * h1GradNormSq L u.1 := by
      dsimp only [α]
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith
    exact hstep.trans hell
  obtain ⟨e₀, he₀, he₀_uniq⟩ := hilbert_lax_milgram_exists_unique hα hCpos
    (h10AnisoBilinCLMMeas hL hc_min hE) hB_bd hB_coerc
    (h10BdryFuncCLMMeas hL hc_min hE g)
  refine ⟨g - e₀.1, ⟨?_, ?_⟩, ?_⟩
  · have hsub : (g - e₀.1) - g = -e₀.1 := by abel
    rw [hsub]; exact (H10Box3 L hL).neg_mem e₀.2
  · intro e he
    rw [h1AnisoBilin_sub_left_meas hL hc_min hE]
    have h1 : h1AnisoBilin L A e₀.1 e = h1AnisoBilin L A g e := he₀ ⟨e, he⟩
    linarith
  · intro u ⟨hu_tr, hu_harm⟩
    have hge : g - u ∈ H10Box3 L hL := by
      have : g - u = -(u - g) := by abel
      rw [this]; exact (H10Box3 L hL).neg_mem hu_tr
    have hsol : ∀ v : H10Box3 L hL,
        h10AnisoBilinCLMMeas hL hc_min hE ⟨g - u, hge⟩ v =
          h10BdryFuncCLMMeas hL hc_min hE g v := fun v => by
      change h1AnisoBilin L A (g - u) v.1 = h1AnisoBilin L A g v.1
      rw [h1AnisoBilin_sub_left_meas hL hc_min hE, hu_harm v.1 v.2, sub_zero]
    have heq : (⟨g - u, hge⟩ : H10Box3 L hL) = e₀ := he₀_uniq ⟨g - u, hge⟩ hsol
    have hval : g - u = e₀.1 := congrArg Subtype.val heq
    have : u = g - (g - u) := by abel
    rw [this, hval]

/-- The unique weak `A`-harmonic `H¹(Q_L)` Dirichlet lift `u_g ∈ g + H¹₀(Q_L)`
for measurable `A`. -/
noncomputable def weakAnisoDirichletLiftMeas {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (g : H1Box3 L) : H1Box3 L :=
  (exists_unique_weakAnisoDirichletLiftMeas hL hc_min hE g).choose

theorem weakAnisoDirichletLiftMeas_sub_mem {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (g : H1Box3 L) :
    weakAnisoDirichletLiftMeas hL hc_min hE g - g ∈ H10Box3 L hL :=
  (exists_unique_weakAnisoDirichletLiftMeas hL hc_min hE g).choose_spec.1.1

theorem weakAnisoDirichletLiftMeas_harmonic {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (g : H1Box3 L) :
    ∀ e ∈ H10Box3 L hL,
      h1AnisoBilin L A (weakAnisoDirichletLiftMeas hL hc_min hE g) e = 0 :=
  (exists_unique_weakAnisoDirichletLiftMeas hL hc_min hE g).choose_spec.1.2

theorem weakAnisoDirichletLiftMeas_unique {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) {g u : H1Box3 L}
    (htr : u - g ∈ H10Box3 L hL)
    (hharm : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0) :
    u = weakAnisoDirichletLiftMeas hL hc_min hE g :=
  (exists_unique_weakAnisoDirichletLiftMeas hL hc_min hE g).choose_spec.2 u ⟨htr, hharm⟩

theorem weakAnisoDirichletLiftMeas_congr_trace {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) {g₁ g₂ : H1Box3 L}
    (htr : g₁ - g₂ ∈ H10Box3 L hL) :
    weakAnisoDirichletLiftMeas hL hc_min hE g₁ =
      weakAnisoDirichletLiftMeas hL hc_min hE g₂ := by
  refine weakAnisoDirichletLiftMeas_unique hL hc_min hE ?_
    (weakAnisoDirichletLiftMeas_harmonic hL hc_min hE g₁)
  have hsplit : weakAnisoDirichletLiftMeas hL hc_min hE g₁ - g₂ =
      (weakAnisoDirichletLiftMeas hL hc_min hE g₁ - g₁) + (g₁ - g₂) := by abel
  rw [hsplit]
  exact (H10Box3 L hL).add_mem (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE g₁) htr

theorem weakAnisoDirichletLiftMeas_congr_ae_mat {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hae : A₁ =ᵐ[μBox3 L] A₂) (g : H1Box3 L) :
    weakAnisoDirichletLiftMeas hL hc_min hE₁ g =
      weakAnisoDirichletLiftMeas hL hc_min hE₂ g := by
  refine weakAnisoDirichletLiftMeas_unique hL hc_min hE₂
    (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₁ g) fun e he => ?_
  rw [← h1AnisoBilin_congr_ae_mat hae]
  exact weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₁ g e he

theorem weakAnisoDirichletLiftMeas_add {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (g₁ g₂ : H1Box3 L) :
    weakAnisoDirichletLiftMeas hL hc_min hE (g₁ + g₂) =
      weakAnisoDirichletLiftMeas hL hc_min hE g₁ +
        weakAnisoDirichletLiftMeas hL hc_min hE g₂ := by
  symm
  refine weakAnisoDirichletLiftMeas_unique hL hc_min hE ?_ ?_
  · have hsplit : (weakAnisoDirichletLiftMeas hL hc_min hE g₁ +
        weakAnisoDirichletLiftMeas hL hc_min hE g₂) - (g₁ + g₂) =
        (weakAnisoDirichletLiftMeas hL hc_min hE g₁ - g₁) +
          (weakAnisoDirichletLiftMeas hL hc_min hE g₂ - g₂) := by abel
    rw [hsplit]
    exact (H10Box3 L hL).add_mem
      (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE g₁)
      (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE g₂)
  · intro e he
    rw [h1AnisoBilin_add_left_meas hL hc_min hE,
      weakAnisoDirichletLiftMeas_harmonic hL hc_min hE g₁ e he,
      weakAnisoDirichletLiftMeas_harmonic hL hc_min hE g₂ e he, add_zero]

theorem weakAnisoDirichletLiftMeas_sub {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (g₁ g₂ : H1Box3 L) :
    weakAnisoDirichletLiftMeas hL hc_min hE (g₁ - g₂) =
      weakAnisoDirichletLiftMeas hL hc_min hE g₁ -
        weakAnisoDirichletLiftMeas hL hc_min hE g₂ := by
  symm
  refine weakAnisoDirichletLiftMeas_unique hL hc_min hE ?_ ?_
  · have hsplit : (weakAnisoDirichletLiftMeas hL hc_min hE g₁ -
        weakAnisoDirichletLiftMeas hL hc_min hE g₂) - (g₁ - g₂) =
        (weakAnisoDirichletLiftMeas hL hc_min hE g₁ - g₁) -
          (weakAnisoDirichletLiftMeas hL hc_min hE g₂ - g₂) := by abel
    rw [hsplit]
    exact (H10Box3 L hL).sub_mem
      (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE g₁)
      (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE g₂)
  · intro e he
    rw [h1AnisoBilin_sub_left_meas hL hc_min hE,
      weakAnisoDirichletLiftMeas_harmonic hL hc_min hE g₁ e he,
      weakAnisoDirichletLiftMeas_harmonic hL hc_min hE g₂ e he, sub_zero]

theorem weakAnisoDirichletLiftMeas_smul {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (c : ℝ) (g : H1Box3 L) :
    weakAnisoDirichletLiftMeas hL hc_min hE (c • g) =
      c • weakAnisoDirichletLiftMeas hL hc_min hE g := by
  symm
  refine weakAnisoDirichletLiftMeas_unique hL hc_min hE ?_ ?_
  · rw [← smul_sub]
    exact (H10Box3 L hL).smul_mem c (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE g)
  · intro e he
    rw [h1AnisoBilin_smul_left_meas hL hc_min hE,
      weakAnisoDirichletLiftMeas_harmonic hL hc_min hE g e he, mul_zero]

/-- **Weak Conormal Dirichlet-to-Neumann Pairing on `H¹(Q_L)` for Measurable `L∞` `A`:**
`⟨Λ_A g, h⟩ := ∫_{Q_L} (∇u_g)ᵀ A (∇h) dx`, where `u_g ∈ g + H¹₀(Q_L)` is the unique weak
`A`-harmonic Dirichlet lift of `g`. -/
noncomputable def weakAnisoDtNPairingMeas {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (g h : H1Box3 L) : ℝ :=
  h1AnisoBilin L A (weakAnisoDirichletLiftMeas hL hc_min hE g) h

theorem weakAnisoDtNPairingMeas_eq_energy {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (g h : H1Box3 L) :
    weakAnisoDtNPairingMeas hL hc_min hE g h =
      h1AnisoBilin L A (weakAnisoDirichletLiftMeas hL hc_min hE g)
        (weakAnisoDirichletLiftMeas hL hc_min hE h) := by
  unfold weakAnisoDtNPairingMeas
  set ug := weakAnisoDirichletLiftMeas hL hc_min hE g
  set uh := weakAnisoDirichletLiftMeas hL hc_min hE h
  have hdiff : h1AnisoBilin L A ug (uh - h) = 0 :=
    weakAnisoDirichletLiftMeas_harmonic hL hc_min hE g (uh - h)
      (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE h)
  rw [h1AnisoBilin_sub_right_meas hL hc_min hE] at hdiff
  linarith

theorem weakAnisoDtNPairingMeas_symm {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (g h : H1Box3 L) :
    weakAnisoDtNPairingMeas hL hc_min hE g h =
      weakAnisoDtNPairingMeas hL hc_min hE h g := by
  rw [weakAnisoDtNPairingMeas_eq_energy, weakAnisoDtNPairingMeas_eq_energy,
    h1AnisoBilin_symm_meas (hE.2.mono fun _ hx => hx.1)]

theorem weakAnisoDtNPairingMeas_congr_trace {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) {g₁ g₂ h₁ h₂ : H1Box3 L}
    (hg : g₁ - g₂ ∈ H10Box3 L hL) (hh : h₁ - h₂ ∈ H10Box3 L hL) :
    weakAnisoDtNPairingMeas hL hc_min hE g₁ h₁ =
      weakAnisoDtNPairingMeas hL hc_min hE g₂ h₂ := by
  rw [weakAnisoDtNPairingMeas_eq_energy, weakAnisoDtNPairingMeas_eq_energy,
    weakAnisoDirichletLiftMeas_congr_trace hL hc_min hE hg,
    weakAnisoDirichletLiftMeas_congr_trace hL hc_min hE hh]

theorem weakAnisoDtNPairingMeas_polarize {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (g h : H1Box3 L) :
    4 * weakAnisoDtNPairingMeas hL hc_min hE g h =
      weakAnisoDtNPairingMeas hL hc_min hE (g + h) (g + h) -
        weakAnisoDtNPairingMeas hL hc_min hE (g - h) (g - h) := by
  unfold weakAnisoDtNPairingMeas
  rw [weakAnisoDirichletLiftMeas_add, weakAnisoDirichletLiftMeas_sub,
    h1AnisoBilin_add_left_meas hL hc_min hE, h1AnisoBilin_add_right_meas hL hc_min hE,
    h1AnisoBilin_add_right_meas hL hc_min hE, h1AnisoBilin_sub_left_meas hL hc_min hE,
    h1AnisoBilin_sub_right_meas hL hc_min hE, h1AnisoBilin_sub_right_meas hL hc_min hE]
  have hsym := weakAnisoDtNPairingMeas_symm hL hc_min hE g h
  unfold weakAnisoDtNPairingMeas at hsym
  linarith

/-- **Exact `H¹(Q_L)` Dirichlet Energy Gap Identity for Measurable `L∞` `A`:**
for any `w, g ∈ H¹(Q_L)` with `w - g ∈ H¹₀(Q_L)` and `u_g = weakAnisoDirichletLiftMeas A g`,
`B_A(w, w) - ⟨Λ_A g, g⟩ = B_A(w - u_g, w - u_g) = B_A(w, w - u_g)`. -/
theorem weak_aniso_dirichlet_energy_gap_H1_meas {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) {g w : H1Box3 L}
    (htr : w - g ∈ H10Box3 L hL) :
    let ug := weakAnisoDirichletLiftMeas hL hc_min hE g
    h1AnisoBilin L A w w - weakAnisoDtNPairingMeas hL hc_min hE g g =
        h1AnisoBilin L A (w - ug) (w - ug) ∧
      h1AnisoBilin L A (w - ug) (w - ug) = h1AnisoBilin L A w (w - ug) := by
  intro ug
  have he_mem : w - ug ∈ H10Box3 L hL := by
    have hsplit : w - ug = (w - g) - (ug - g) := by abel
    rw [hsplit]
    exact (H10Box3 L hL).sub_mem htr (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE g)
  have h0 : h1AnisoBilin L A ug (w - ug) = 0 :=
    weakAnisoDirichletLiftMeas_harmonic hL hc_min hE g (w - ug) he_mem
  have h0' : h1AnisoBilin L A (w - ug) ug = 0 := by
    rw [h1AnisoBilin_symm_meas (hE.2.mono fun _ hx => hx.1)]; exact h0
  have hwe : h1AnisoBilin L A (w - ug) (w - ug) = h1AnisoBilin L A w (w - ug) := by
    rw [h1AnisoBilin_sub_left_meas hL hc_min hE, h0, sub_zero]
  have hgap : h1AnisoBilin L A w w - weakAnisoDtNPairingMeas hL hc_min hE g g =
      h1AnisoBilin L A (w - ug) (w - ug) := by
    rw [weakAnisoDtNPairingMeas_eq_energy]
    have hw_eq : w = ug + (w - ug) := by abel
    conv_lhs => rw [hw_eq]
    rw [h1AnisoBilin_add_left_meas hL hc_min hE, h1AnisoBilin_add_right_meas hL hc_min hE,
      h1AnisoBilin_add_right_meas hL hc_min hE, h0, h0']
    ring
  exact ⟨hgap, hwe⟩

/-- **Sharp A Priori Gradient Energy Bound for Measurable `L∞` Dirichlet Solutions:**
`‖∇u_g‖_{L²}² ≤ (C_max / c_min) ‖∇g‖_{L²}²` and `‖∇u_g‖_{L²} ≤ √(C_max / c_min) ‖∇g‖_{L²}`. -/
theorem weakAnisoDirichletLiftMeas_grad_le {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (g : H1Box3 L) :
    h1GradNormSq L (weakAnisoDirichletLiftMeas hL hc_min hE g) ≤
        (C_max / c_min) * h1GradNormSq L g ∧
      ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc_min hE g)‖ ≤
        Real.sqrt (C_max / c_min) * ‖h1GradLp L g‖ := by
  set ug := weakAnisoDirichletLiftMeas hL hc_min hE g
  have htr : g - g ∈ H10Box3 L hL := by rw [sub_self]; exact (H10Box3 L hL).zero_mem
  have hgap := (weak_aniso_dirichlet_energy_gap_H1_meas hL hc_min hE htr).1
  have hnn : 0 ≤ h1AnisoBilin L A (g - ug) (g - ug) :=
    le_trans (mul_nonneg hc_min.le (by unfold h1GradNormSq; positivity))
      (h1AnisoBilin_ge_elliptic_meas hL hc_min hE (g - ug))
  have hle_B : h1AnisoBilin L A ug ug ≤ h1AnisoBilin L A g g := by
    rw [weakAnisoDtNPairingMeas_eq_energy] at hgap; linarith
  have hlo := h1AnisoBilin_ge_elliptic_meas hL hc_min hE ug
  have hhi := h1AnisoBilin_le_upper_meas hL hc_min hE g
  have hsq : h1GradNormSq L ug ≤ (C_max / c_min) * h1GradNormSq L g := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_min]; linarith
  refine ⟨hsq, ?_⟩
  have hCnn : 0 ≤ C_max / c_min := div_nonneg
    (le_trans hc_min.le (c_min_le_C_max_of_measurable hL hE)) hc_min.le
  have hrt := Real.sqrt_le_sqrt hsq
  unfold h1GradNormSq at hrt
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hCnn, Real.sqrt_sq (norm_nonneg _)] at hrt
  exact hrt

/-- **Variational Dirichlet Infimum Characterization over `C²₀(Q_L)` for Measurable `L∞` `A`:**
for every `g ∈ C²(ℝ³)`,
`⟨Λ_A g, g⟩ = sInf { anisoWeakBilin L A (g + e) (g + e) | e ∈ C², e|_{∂Q_L} = 0 }`. -/
theorem weakAnisoDtNQuadMeas_eq_sInf_smooth {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) :
    weakAnisoDtNPairingMeas hL hc_min hE
        (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL g (hg.of_le (by norm_num))) =
      sInf { E : ℝ | ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧
        E = anisoWeakBilin L A (g + e) (g + e) } := by
  set G : H1Box3 L := embH1 L hL g (hg.of_le (by norm_num))
  set ug : H1Box3 L := weakAnisoDirichletLiftMeas hL hc_min hE G
  set S : Set ℝ := { E : ℝ | ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧
    E = anisoWeakBilin L A (g + e) (g + e) }
  have hS_ne : S.Nonempty := ⟨anisoWeakBilin L A (g + 0) (g + 0), 0, contDiff_const,
    fun _ _ _ => ⟨rfl, rfl⟩, rfl⟩
  have hlb : ∀ E ∈ S, weakAnisoDtNPairingMeas hL hc_min hE G G ≤ E := by
    rintro _ ⟨e, he, hb, rfl⟩
    set W : H1Box3 L := embH1 L hL (g + e) ((hg.add he).of_le (by norm_num))
    have htr : W - G ∈ H10Box3 L hL := by
      rw [show W = G + embH1 L hL e (he.of_le (by norm_num)) from
        embH1_add hL (hg.of_le (by norm_num)) (he.of_le (by norm_num))]
      simpa using embH1_mem_H10Box3 hL he hb
    have hgap := (weak_aniso_dirichlet_energy_gap_H1_meas hL hc_min hE htr).1
    have hnn : 0 ≤ h1AnisoBilin L A (W - ug) (W - ug) :=
      le_trans (mul_nonneg hc_min.le (sq_nonneg _))
        (h1AnisoBilin_ge_elliptic_meas hL hc_min hE (W - ug))
    have hW_eq : h1AnisoBilin L A W W = anisoWeakBilin L A (g + e) (g + e) :=
      h1AnisoBilin_embH1 hL A ((hg.add he).of_le (by norm_num)) ((hg.add he).of_le (by norm_num))
    rw [hW_eq] at hgap
    linarith
  have hbdd : BddBelow S := ⟨weakAnisoDtNPairingMeas hL hc_min hE G G, hlb⟩
  refine le_antisymm (le_csInf hS_ne hlb) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hCpos : 0 < C_max := lt_of_lt_of_le hc_min (c_min_le_C_max_of_measurable hL hE)
  set δ : ℝ := Real.sqrt (ε / C_max)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hCpos)
  have hmem_cl : ug - G ∈ closure (h10Pre L hL : Set (H1Box3 L)) :=
    weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE G
  obtain ⟨E₀, ⟨e, he, hb, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem_cl δ hδ
  set W : H1Box3 L := embH1 L hL (g + e) ((hg.add he).of_le (by norm_num))
  have htr : W - G ∈ H10Box3 L hL := by
    rw [show W = G + embH1 L hL e (he.of_le (by norm_num)) from
      embH1_add hL (hg.of_le (by norm_num)) (he.of_le (by norm_num))]
    simpa using embH1_mem_H10Box3 hL he hb
  have hgap := (weak_aniso_dirichlet_energy_gap_H1_meas hL hc_min hE htr).1
  have hW_sub : W - ug = embH1 L hL e (he.of_le (by norm_num)) - (ug - G) := by
    have hW_eq : W = G + embH1 L hL e (he.of_le (by norm_num)) :=
      embH1_add hL (hg.of_le (by norm_num)) (he.of_le (by norm_num))
    rw [hW_eq]; abel
  have hnorm_lt : ‖W - ug‖ < δ := by
    rw [hW_sub, ← dist_eq_norm, dist_comm]; exact hdist
  have hgrad_le : Real.sqrt (h1GradNormSq L (W - ug)) ≤ ‖W - ug‖ := by
    have hsq : h1GradNormSq L (W - ug) ≤ ‖W - ug‖ ^ 2 := by
      rw [h1_norm_sq_eq]; unfold h1ValNormSq; linarith [sq_nonneg ‖h1ValLp L (W - ug)‖]
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  have herr : h1AnisoBilin L A (W - ug) (W - ug) ≤ ε := by
    have h1 := (le_abs_self _).trans (abs_h1AnisoBilin_le_meas hL hc_min hE (W - ug) (W - ug))
    have h2 : C_max * Real.sqrt (h1GradNormSq L (W - ug)) * Real.sqrt (h1GradNormSq L (W - ug)) ≤
        C_max * ‖W - ug‖ ^ 2 := by
      have := mul_le_mul hgrad_le hgrad_le (Real.sqrt_nonneg _) (norm_nonneg _)
      nlinarith
    have h3 : ‖W - ug‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_lt.le 2
    have hδ2 : C_max * δ ^ 2 = ε := by
      dsimp only [δ]; rw [Real.sq_sqrt (div_nonneg hε.le hCpos.le)]; field_simp [hCpos.ne']
    nlinarith
  have hmemS : anisoWeakBilin L A (g + e) (g + e) ∈ S := ⟨e, he, hb, rfl⟩
  have hsInf_le : sInf S ≤ anisoWeakBilin L A (g + e) (g + e) := csInf_le hbdd hmemS
  have hW_eq : h1AnisoBilin L A W W = anisoWeakBilin L A (g + e) (g + e) :=
    h1AnisoBilin_embH1 hL A ((hg.add he).of_le (by norm_num)) ((hg.add he).of_le (by norm_num))
  rw [hW_eq] at hgap
  linarith

/-- **Non-Vacuous Weak Conormal `H¹(Q_L)` DtN Equality for Measurable `L∞` Conductivities:**
two measurable uniformly elliptic symmetric conductivity fields `A₁, A₂` on `Q_L` have equal weak
DtN maps if their weak conormal pairings agree on all `C²` boundary traces `g, h`. -/
def HasEqualWeakH1MeasurableAnisoDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    weakAnisoDtNPairingMeas hL hc_min hE₁
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) =
    weakAnisoDtNPairingMeas hL hc_min hE₂
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))

theorem hasEqualWeakH1MeasurableAnisoDtN_refl {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE hE :=
  fun _ _ _ _ => rfl

theorem hasEqualWeakH1MeasurableAnisoDtN_symm {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂}
    (h : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₂ hE₁ :=
  fun g h' hg hh => (h g h' hg hh).symm

theorem hasEqualWeakH1MeasurableAnisoDtN_trans {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ A₃ : AnisoMatR 3}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂}
    {hE₃ : IsMeasurableAnisoElliptic L c_min C_max A₃}
    (h12 : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    (h23 : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₂ hE₃) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₃ :=
  fun g h' hg hh => (h12 g h' hg hh).trans (h23 g h' hg hh)

/-- **Exact Weak `H¹(Q_L)` Alessandrini Identity for Measurable `L∞` Conductivities:**
for ANY `g, h ∈ H¹(Q_L)`,
`⟨Λ_{A₁} g, h⟩ - ⟨Λ_{A₂} g, h⟩ = ∫_{Q_L} (∇u₂)ᵀ (A₁ - A₂) (∇u₁) dx`. -/
theorem weak_aniso_alessandrini_H1_meas {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (g h : H1Box3 L) :
    weakAnisoDtNPairingMeas hL hc_min hE₁ g h -
      weakAnisoDtNPairingMeas hL hc_min hE₂ g h =
      h1AnisoBilin L (fun x => A₁ x - A₂ x)
        (weakAnisoDirichletLiftMeas hL hc_min hE₂ h)
        (weakAnisoDirichletLiftMeas hL hc_min hE₁ g) := by
  set u₁ := weakAnisoDirichletLiftMeas hL hc_min hE₁ g
  set u₂ := weakAnisoDirichletLiftMeas hL hc_min hE₂ h
  have h1 : weakAnisoDtNPairingMeas hL hc_min hE₁ g h = h1AnisoBilin L A₁ u₂ u₁ := by
    unfold weakAnisoDtNPairingMeas
    have h0 : h1AnisoBilin L A₁ u₁ (u₂ - h) = 0 :=
      weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₁ g (u₂ - h)
        (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₂ h)
    rw [h1AnisoBilin_sub_right_meas hL hc_min hE₁] at h0
    rw [h1AnisoBilin_symm_meas (hE₁.2.mono fun _ hx => hx.1) u₂ u₁]
    linarith
  have h2 : weakAnisoDtNPairingMeas hL hc_min hE₂ g h = h1AnisoBilin L A₂ u₂ u₁ := by
    rw [weakAnisoDtNPairingMeas_symm hL hc_min hE₂ g h]
    unfold weakAnisoDtNPairingMeas
    have h0 : h1AnisoBilin L A₂ u₂ (u₁ - g) = 0 :=
      weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₂ h (u₁ - g)
        (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₁ g)
    rw [h1AnisoBilin_sub_right_meas hL hc_min hE₂] at h0
    linarith
  rw [h1, h2, h1AnisoBilin_sub_mat_meas hL hc_min hE₁ hE₂]

/-- Complexified unique weak `A`-harmonic Dirichlet lift on `H¹(Q_L; ℂ)` for measurable `L∞` `A`. -/
noncomputable def weakAnisoDirichletLiftMeasC {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (g : H1Box3C L) : H1Box3C L :=
  (weakAnisoDirichletLiftMeas hL hc_min hE g.1,
   weakAnisoDirichletLiftMeas hL hc_min hE g.2)

/-- Complex weak Alessandrini orthogonality from `HasEqualWeakH1MeasurableAnisoDtN`. -/
theorem hasEqualWeakH1MeasurableAnisoDtN_alessandrini_zero_C {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) :
    h1AnisoBilinC L (fun x => A₁ x - A₂ x)
      (weakAnisoDirichletLiftMeasC hL hc_min hE₂ (embH1C L hL g₂ (hg₂.of_le (by norm_num))))
      (weakAnisoDirichletLiftMeasC hL hc_min hE₁ (embH1C L hL g₁ (hg₁.of_le (by norm_num)))) =
      0 := by
  have hg1r : ContDiff ℝ 2 (fun x => (g₁ x).re) := Complex.reCLM.contDiff.comp hg₁
  have hg1i : ContDiff ℝ 2 (fun x => (g₁ x).im) := Complex.imCLM.contDiff.comp hg₁
  have hg2r : ContDiff ℝ 2 (fun x => (g₂ x).re) := Complex.reCLM.contDiff.comp hg₂
  have hg2i : ContDiff ℝ 2 (fun x => (g₂ x).im) := Complex.imCLM.contDiff.comp hg₂
  have hz : ∀ (a b : R3 → ℝ) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b),
      h1AnisoBilin L (fun x => A₁ x - A₂ x)
        (weakAnisoDirichletLiftMeas hL hc_min hE₂ (embH1 L hL b (hb.of_le (by norm_num))))
        (weakAnisoDirichletLiftMeas hL hc_min hE₁
          (embH1 L hL a (ha.of_le (by norm_num)))) = 0 :=
    fun a b ha hb => by
      rw [← weak_aniso_alessandrini_H1_meas hL hc_min hE₁ hE₂, hdtn a b ha hb, sub_self]
  unfold h1AnisoBilinC weakAnisoDirichletLiftMeasC embH1C
  simp only [hz _ _ hg1r hg2r, hz _ _ hg1i hg2i, hz _ _ hg1i hg2r, hz _ _ hg1r hg2i,
    sub_self, add_zero, Complex.ofReal_zero, mul_zero]

/-- Exact compatibility of `weakAnisoDirichletLiftMeas` with `weakAnisoDirichletLift` on continuous
uniformly elliptic fields (`BoxSobolevH1DtN3D`). -/
theorem weakAnisoDirichletLiftMeas_eq_continuous {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g : H1Box3 L) :
    weakAnisoDirichletLiftMeas hL hc_min (isMeasurableAnisoElliptic_of_continuous hA_cont hE) g =
      weakAnisoDirichletLift hL hc_min hA_cont hE g :=
  (weakAnisoDirichletLiftMeas_unique hL hc_min (isMeasurableAnisoElliptic_of_continuous hA_cont hE)
    (weakAnisoDirichletLift_sub_mem hL hc_min hA_cont hE g)
    (weakAnisoDirichletLift_harmonic hL hc_min hA_cont hE g)).symm

/-- Exact compatibility of `weakAnisoDtNPairingMeas` with `weakAnisoDtNPairing` on continuous
uniformly elliptic fields. -/
theorem weakAnisoDtNPairingMeas_eq_continuous {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g h : H1Box3 L) :
    weakAnisoDtNPairingMeas hL hc_min (isMeasurableAnisoElliptic_of_continuous hA_cont hE) g h =
      weakAnisoDtNPairing hL hc_min hA_cont hE g h := by
  unfold weakAnisoDtNPairingMeas weakAnisoDtNPairing
  rw [weakAnisoDirichletLiftMeas_eq_continuous]

/-- Exact equivalence between `HasEqualWeakH1MeasurableAnisoDtN` and `HasEqualWeakH1AnisoDtN`
for continuous uniformly elliptic fields. -/
theorem hasEqualWeakH1MeasurableAnisoDtN_iff_continuous {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min
      (isMeasurableAnisoElliptic_of_continuous hA₁_cont hE₁)
      (isMeasurableAnisoElliptic_of_continuous hA₂_cont hE₂) ↔
    HasEqualWeakH1AnisoDtN hL hc_min hA₁_cont hA₂_cont hE₁ hE₂ := by
  constructor
  · intro h g f hg hf
    rw [← weakAnisoDtNPairingMeas_eq_continuous, ← weakAnisoDtNPairingMeas_eq_continuous]
    exact h g f hg hf
  · intro h g f hg hf
    rw [weakAnisoDtNPairingMeas_eq_continuous, weakAnisoDtNPairingMeas_eq_continuous]
    exact h g f hg hf

end MeasurableDirichletSolver

/-! ## Section 3: Stability, Dominated Convergence, `L∞` Monotone Uniqueness & Witness -/

section StabilityConvergenceMonotoneAndWitness

/-- **Quantitative `L²` Solution Stability for Measurable `L∞` Conductivities:**
`‖∇(u₁ - u₂)‖_{L²} ≤ c_min⁻¹ ‖(A₂ - A₁) ∇u₁‖_{L²}`,
where `u_k = weakAnisoDirichletLiftMeas A_k g`. -/
theorem weakAnisoDirichletLiftMeas_grad_sub_le {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) (g : H1Box3 L) :
    let u₁ := weakAnisoDirichletLiftMeas hL hc_min hE₁ g
    let u₂ := weakAnisoDirichletLiftMeas hL hc_min hE₂ g
    ‖h1GradLp L (u₁ - u₂)‖ ≤
      c_min⁻¹ * ‖mulAnisoLpMeas hL hc_min hE₂ (h1GradLp L u₁) -
        mulAnisoLpMeas hL hc_min hE₁ (h1GradLp L u₁)‖ := by
  intro u₁ u₂
  set w : H1Box3 L := u₁ - u₂
  have hw_mem : w ∈ H10Box3 L hL := by
    have hsplit : w = (u₁ - g) - (u₂ - g) := by dsimp only [w]; abel
    rw [hsplit]
    exact (H10Box3 L hL).sub_mem
      (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₁ g)
      (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₂ g)
  have hB_eq : h1AnisoBilin L A₂ w w =
      ⟪h1GradLp L w, mulAnisoLpMeas hL hc_min hE₂ (h1GradLp L u₁) -
        mulAnisoLpMeas hL hc_min hE₁ (h1GradLp L u₁)⟫ := by
    have h1 : h1AnisoBilin L A₂ w w = h1AnisoBilin L A₂ u₁ w := by
      have hs := h1AnisoBilin_sub_left_meas hL hc_min hE₂ u₁ u₂ w
      rw [weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₂ g w hw_mem, sub_zero] at hs
      exact hs
    have h2 : h1AnisoBilin L A₁ u₁ w = 0 :=
      weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₁ g w hw_mem
    rw [h1, show h1AnisoBilin L A₂ u₁ w = h1AnisoBilin L A₂ u₁ w - h1AnisoBilin L A₁ u₁ w by
        linarith,
      h1AnisoBilin_symm_meas (hE₂.2.mono fun _ hx => hx.1) u₁ w,
      h1AnisoBilin_symm_meas (hE₁.2.mono fun _ hx => hx.1) u₁ w,
      h1AnisoBilin_eq_inner_meas hL hc_min hE₂,
      h1AnisoBilin_eq_inner_meas hL hc_min hE₁,
      ← inner_sub_right]
  have hell : c_min * ‖h1GradLp L w‖ ^ 2 ≤ h1AnisoBilin L A₂ w w :=
    h1AnisoBilin_ge_elliptic_meas hL hc_min hE₂ w
  have hcs : h1AnisoBilin L A₂ w w ≤
      ‖h1GradLp L w‖ * ‖mulAnisoLpMeas hL hc_min hE₂ (h1GradLp L u₁) -
        mulAnisoLpMeas hL hc_min hE₁ (h1GradLp L u₁)‖ := by
    rw [hB_eq]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  by_cases h0 : ‖h1GradLp L w‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖h1GradLp L w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : c_min * ‖h1GradLp L w‖ ≤
        ‖mulAnisoLpMeas hL hc_min hE₂ (h1GradLp L u₁) -
          mulAnisoLpMeas hL hc_min hE₁ (h1GradLp L u₁)‖ := by nlinarith
    rw [inv_mul_eq_div, le_div_iff₀ hc_min]
    linarith

/-- **Quantitative DtN Difference Bound via `L²` Multiplier Difference:**
`|⟨Λ_{A₁} g, h⟩ - ⟨Λ_{A₂} g, h⟩| ≤ √(C_max / c_min) * ‖∇h‖ * ‖(A₁ - A₂) ∇u₁‖_{L²}`. -/
theorem abs_weakAnisoDtNPairingMeas_sub_le {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) (g h : H1Box3 L) :
    |weakAnisoDtNPairingMeas hL hc_min hE₁ g h -
        weakAnisoDtNPairingMeas hL hc_min hE₂ g h| ≤
      Real.sqrt (C_max / c_min) * ‖h1GradLp L h‖ *
        ‖mulAnisoLpMeas hL hc_min hE₁ (h1GradLp L (weakAnisoDirichletLiftMeas hL hc_min hE₁ g)) -
          mulAnisoLpMeas hL hc_min hE₂
            (h1GradLp L (weakAnisoDirichletLiftMeas hL hc_min hE₁ g))‖ := by
  set u₁ := weakAnisoDirichletLiftMeas hL hc_min hE₁ g
  set u₂ := weakAnisoDirichletLiftMeas hL hc_min hE₂ h
  rw [weak_aniso_alessandrini_H1_meas hL hc_min hE₁ hE₂ g h,
    h1AnisoBilin_sub_mat_meas hL hc_min hE₁ hE₂,
    h1AnisoBilin_eq_inner_meas hL hc_min hE₁,
    h1AnisoBilin_eq_inner_meas hL hc_min hE₂,
    ← inner_sub_right]
  have hcs := abs_real_inner_le_norm (h1GradLp L u₂)
    (mulAnisoLpMeas hL hc_min hE₁ (h1GradLp L u₁) -
      mulAnisoLpMeas hL hc_min hE₂ (h1GradLp L u₁))
  have hu2 := (weakAnisoDirichletLiftMeas_grad_le hL hc_min hE₂ h).2
  exact hcs.trans (mul_le_mul_of_nonneg_right hu2 (norm_nonneg _))

/-- Entrywise `L∞` bound `∀ᵐ x, ∀ i j, |A₁ x i j - A₂ x i j| ≤ δ` bounds the `L²` operator
difference `‖(A₁ - A₂) v‖_{L²} ≤ 3 δ ‖v‖_{L²}`. -/
theorem norm_mulAnisoLpMeas_sub_le_of_ae_entry_bound {L c_min C_max δ : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hδ : 0 ≤ δ) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hbd : ∀ᵐ x ∂(μBox3 L), ∀ i j : Fin 3, |A₁ x i j - A₂ x i j| ≤ δ)
    (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)) :
    ‖mulAnisoLpMeas hL hc_min hE₁ v - mulAnisoLpMeas hL hc_min hE₂ v‖ ≤ 3 * δ * ‖v‖ := by
  have hnorm : ‖mulAnisoLpMeas hL hc_min hE₁ v - mulAnisoLpMeas hL hc_min hE₂ v‖ ≤
      ‖(3 * δ) • v‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top ((3 * δ) • v)) ?_
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub (mulAnisoLpMeas hL hc_min hE₁ v) (mulAnisoLpMeas hL hc_min hE₂ v),
      mulAnisoLpMeas_coeFn hL hc_min hE₁ v, mulAnisoLpMeas_coeFn hL hc_min hE₂ v,
      Lp.coeFn_smul (3 * δ) v, hbd] with x hsub h1 h2 hsm hbx
    rw [hsub, Pi.sub_apply, h1, h2, hsm, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hsq : ‖(WithLp.toLp 2 ((A₁ x).mulVec (v x).ofLp) : EuclideanSpace ℝ (Fin 3)) -
          WithLp.toLp 2 ((A₂ x).mulVec (v x).ofLp)‖ ^ 2 ≤ (3 * δ * ‖v x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow, EuclideanSpace.norm_sq_eq]
      have hcomp : ∀ i : Fin 3,
          ‖((WithLp.toLp 2 ((A₁ x).mulVec (v x).ofLp) : EuclideanSpace ℝ (Fin 3)) -
              WithLp.toLp 2 ((A₂ x).mulVec (v x).ofLp)) i‖ ^ 2 ≤
            3 * δ ^ 2 * ∑ j : Fin 3, ‖(v x) j‖ ^ 2 := fun i => by
        have hdiff : ((WithLp.toLp 2 ((A₁ x).mulVec (v x).ofLp) : EuclideanSpace ℝ (Fin 3)) -
              WithLp.toLp 2 ((A₂ x).mulVec (v x).ofLp)) i =
            ∑ j : Fin 3, (A₁ x i j - A₂ x i j) * (v x) j := by
          simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul]
        rw [hdiff, Real.norm_eq_abs]
        have habs : |∑ j : Fin 3, (A₁ x i j - A₂ x i j) * (v x) j| ≤
            δ * ∑ j : Fin 3, |(v x) j| := by
          calc |∑ j : Fin 3, (A₁ x i j - A₂ x i j) * (v x) j|
              ≤ ∑ j : Fin 3, |(A₁ x i j - A₂ x i j) * (v x) j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin 3, |A₁ x i j - A₂ x i j| * |(v x) j| :=
                Finset.sum_congr rfl fun j _ => abs_mul _ _
            _ ≤ ∑ j : Fin 3, δ * |(v x) j| :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hbx i j) (abs_nonneg _)
            _ = δ * ∑ j : Fin 3, |(v x) j| := (Finset.mul_sum _ _ _).symm
        have hcs3 : (∑ j : Fin 3, |(v x) j|) ^ 2 ≤ 3 * ∑ j : Fin 3, ‖(v x) j‖ ^ 2 := by
          rw [Fin.sum_univ_three, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs]
          nlinarith [sq_nonneg (|(v x) 0| - |(v x) 1|), sq_nonneg (|(v x) 0| - |(v x) 2|),
            sq_nonneg (|(v x) 1| - |(v x) 2|)]
        calc |∑ j : Fin 3, (A₁ x i j - A₂ x i j) * (v x) j| ^ 2
            ≤ (δ * ∑ j : Fin 3, |(v x) j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = δ ^ 2 * (∑ j : Fin 3, |(v x) j|) ^ 2 := mul_pow _ _ _
          _ ≤ δ ^ 2 * (3 * ∑ j : Fin 3, ‖(v x) j‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hcs3 (sq_nonneg _)
          _ = 3 * δ ^ 2 * ∑ j : Fin 3, ‖(v x) j‖ ^ 2 := by ring
      calc ∑ i : Fin 3, ‖((WithLp.toLp 2 ((A₁ x).mulVec (v x).ofLp) : EuclideanSpace ℝ (Fin 3)) -
              WithLp.toLp 2 ((A₂ x).mulVec (v x).ofLp)) i‖ ^ 2
          ≤ ∑ _i : Fin 3, (3 * δ ^ 2 * ∑ j : Fin 3, ‖(v x) j‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => hcomp i
        _ = 3 ^ 2 * δ ^ 2 * ∑ j : Fin 3, ‖(v x) j‖ ^ 2 := by
            simp [Finset.sum_const]; ring
    have hrhs_nn : 0 ≤ 3 * δ * ‖v x‖ := by positivity
    nlinarith [norm_nonneg ((WithLp.toLp 2 ((A₁ x).mulVec (v x).ofLp) : EuclideanSpace ℝ (Fin 3)) -
      WithLp.toLp 2 ((A₂ x).mulVec (v x).ofLp))]
  simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ] using hnorm

/-- **Quantitative `L∞`-to-DtN Lipschitz Stability for Measurable Conductivities:**
if `|A₁(x)_{ij} - A₂(x)_{ij}| ≤ δ` a.e. on `Q_L`, then
`|⟨Λ_{A₁} g, h⟩ - ⟨Λ_{A₂} g, h⟩| ≤ 3 δ (C_max / c_min) ‖∇g‖_{L²} ‖∇h‖_{L²}`. -/
theorem abs_weakAnisoDtNPairingMeas_sub_le_Linf {L c_min C_max δ : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hδ : 0 ≤ δ) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hbd : ∀ᵐ x ∂(μBox3 L), ∀ i j : Fin 3, |A₁ x i j - A₂ x i j| ≤ δ)
    (g h : H1Box3 L) :
    |weakAnisoDtNPairingMeas hL hc_min hE₁ g h -
        weakAnisoDtNPairingMeas hL hc_min hE₂ g h| ≤
      3 * δ * (C_max / c_min) * ‖h1GradLp L g‖ * ‖h1GradLp L h‖ := by
  have h1 := abs_weakAnisoDtNPairingMeas_sub_le hL hc_min hE₁ hE₂ g h
  have h2 := norm_mulAnisoLpMeas_sub_le_of_ae_entry_bound hL hc_min hδ hE₁ hE₂ hbd
    (h1GradLp L (weakAnisoDirichletLiftMeas hL hc_min hE₁ g))
  have h3 := (weakAnisoDirichletLiftMeas_grad_le hL hc_min hE₁ g).2
  have hCnn : 0 ≤ C_max / c_min := div_nonneg
    (le_trans hc_min.le (c_min_le_C_max_of_measurable hL hE₁)) hc_min.le
  have hmul : 3 * δ * ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc_min hE₁ g)‖ ≤
      3 * δ * (Real.sqrt (C_max / c_min) * ‖h1GradLp L g‖) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have hstep := h1.trans (mul_le_mul_of_nonneg_left (h2.trans hmul) (by positivity))
  have hsq : Real.sqrt (C_max / c_min) * Real.sqrt (C_max / c_min) = C_max / c_min :=
    Real.mul_self_sqrt hCnn
  calc |weakAnisoDtNPairingMeas hL hc_min hE₁ g h -
          weakAnisoDtNPairingMeas hL hc_min hE₂ g h|
      ≤ Real.sqrt (C_max / c_min) * ‖h1GradLp L h‖ *
          (3 * δ * (Real.sqrt (C_max / c_min) * ‖h1GradLp L g‖)) := hstep
    _ = 3 * δ * (Real.sqrt (C_max / c_min) * Real.sqrt (C_max / c_min)) *
          ‖h1GradLp L g‖ * ‖h1GradLp L h‖ := by ring
    _ = 3 * δ * (C_max / c_min) * ‖h1GradLp L g‖ * ‖h1GradLp L h‖ := by rw [hsq]

/-- Strong `L²` dominated convergence of the multiplier difference `(A_n - A) v → 0` under a.e.
entrywise convergence `A_n → A` with uniform ellipticity bounds. -/
theorem tendsto_mulAnisoLpMeas_sub_of_ae_tendsto {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A_n : ℕ → AnisoMatR 3} {A : AnisoMatR 3}
    (hEn : ∀ n, IsMeasurableAnisoElliptic L c_min C_max (A_n n))
    (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    (hconv : ∀ᵐ x ∂(μBox3 L), ∀ i j : Fin 3,
      Tendsto (fun n => A_n n x i j) atTop (𝓝 (A x i j)))
    (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 (μBox3 L)) :
    Tendsto (fun n => ‖mulAnisoLpMeas hL hc_min (hEn n) v - mulAnisoLpMeas hL hc_min hE v‖)
      atTop (𝓝 0) := by
  have hCnn : 0 ≤ C_max := le_trans hc_min.le (c_min_le_C_max_of_measurable hL hE)
  let F : ℕ → R3 → ℝ := fun n x =>
    ‖(WithLp.toLp 2 ((A_n n x).mulVec (v x).ofLp) : EuclideanSpace ℝ (Fin 3)) -
      WithLp.toLp 2 ((A x).mulVec (v x).ofLp)‖ ^ 2
  let bound : R3 → ℝ := fun x => (2 * C_max) ^ 2 * ‖v x‖ ^ 2
  have hnorm_sq : ∀ n,
      ‖mulAnisoLpMeas hL hc_min (hEn n) v - mulAnisoLpMeas hL hc_min hE v‖ ^ 2 =
        ∫ x, F n x ∂(μBox3 L) := fun n => by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (mulAnisoLpMeas hL hc_min (hEn n) v)
        (mulAnisoLpMeas hL hc_min hE v),
      mulAnisoLpMeas_coeFn hL hc_min (hEn n) v,
      mulAnisoLpMeas_coeFn hL hc_min hE v] with x hsub h1 h2
    rw [real_inner_self_eq_norm_sq, hsub, Pi.sub_apply, h1, h2]
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (μBox3 L) := fun n => by
    have hdiff_m : AEStronglyMeasurable
        (fun x => (mulAnisoLpMeas hL hc_min (hEn n) v - mulAnisoLpMeas hL hc_min hE v) x)
        (μBox3 L) := Lp.aestronglyMeasurable _
    refine (hdiff_m.norm.pow 2).congr ?_
    filter_upwards [Lp.coeFn_sub (mulAnisoLpMeas hL hc_min (hEn n) v)
        (mulAnisoLpMeas hL hc_min hE v),
      mulAnisoLpMeas_coeFn hL hc_min (hEn n) v,
      mulAnisoLpMeas_coeFn hL hc_min hE v] with x hsub h1 h2
    dsimp only [F, Pi.pow_apply]
    rw [hsub, Pi.sub_apply, h1, h2]
  have hbound_int : Integrable bound (μBox3 L) := by
    have hv2 : Integrable (fun x => ‖v x‖ ^ 2) (μBox3 L) := by
      have hi := L2.integrable_inner (𝕜 := ℝ) v v
      exact hi.congr (Eventually.of_forall fun x => real_inner_self_eq_norm_sq (v x))
    exact hv2.const_mul ((2 * C_max) ^ 2)
  have hF_bound : ∀ n, ∀ᵐ x ∂(μBox3 L), ‖F n x‖ ≤ bound x := fun n => by
    filter_upwards [(hEn n).2, hE.2] with x hxn hx
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := norm_mulVec_le_of_elliptic_meas hc_min hxn.1 hxn.2 (v x)
    have h2 := norm_mulVec_le_of_elliptic_meas hc_min hx.1 hx.2 (v x)
    have htri : ‖(WithLp.toLp 2 ((A_n n x).mulVec (v x).ofLp) : EuclideanSpace ℝ (Fin 3)) -
        WithLp.toLp 2 ((A x).mulVec (v x).ofLp)‖ ≤ 2 * C_max * ‖v x‖ := by
      calc _ ≤ ‖(WithLp.toLp 2 ((A_n n x).mulVec (v x).ofLp) : EuclideanSpace ℝ (Fin 3))‖ +
            ‖(WithLp.toLp 2 ((A x).mulVec (v x).ofLp) : EuclideanSpace ℝ (Fin 3))‖ :=
            norm_sub_le _ _
        _ ≤ C_max * ‖v x‖ + C_max * ‖v x‖ := add_le_add h1 h2
        _ = 2 * C_max * ‖v x‖ := by ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    simpa [mul_pow] using hsq
  have hF_lim : ∀ᵐ x ∂(μBox3 L), Tendsto (fun n => F n x) atTop (𝓝 0) := by
    filter_upwards [hconv] with x hcx
    have hterm : ∀ i j : Fin 3,
        Tendsto (fun n => (A_n n x i j - A x i j) * (v x) j) atTop (𝓝 0) := fun i j => by
      have hsub : Tendsto (fun n => A_n n x i j - A x i j) atTop (𝓝 0) := by
        simpa [sub_self] using (hcx i j).sub (tendsto_const_nhds (x := A x i j))
      simpa [zero_mul] using hsub.mul_const ((v x) j)
    have hrow : ∀ i : Fin 3,
        Tendsto (fun n => (∑ j : Fin 3, (A_n n x i j - A x i j) * (v x) j) ^ 2) atTop (𝓝 0) :=
      fun i => by
        have hsum : Tendsto (fun n => ∑ j : Fin 3, (A_n n x i j - A x i j) * (v x) j)
            atTop (𝓝 0) := by
          simp_rw [Fin.sum_univ_three]
          simpa [add_zero] using ((hterm i 0).add (hterm i 1)).add (hterm i 2)
        simpa [zero_pow two_ne_zero] using hsum.pow 2
    have hF_eq : (fun n => F n x) = fun n =>
        (∑ j : Fin 3, (A_n n x 0 j - A x 0 j) * (v x) j) ^ 2 +
        (∑ j : Fin 3, (A_n n x 1 j - A x 1 j) * (v x) j) ^ 2 +
        (∑ j : Fin 3, (A_n n x 2 j - A x 2 j) * (v x) j) ^ 2 := by
      funext n
      dsimp only [F]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hcomp : ∀ i : Fin 3,
          ‖((WithLp.toLp 2 ((A_n n x).mulVec (v x).ofLp) : EuclideanSpace ℝ (Fin 3)) -
              WithLp.toLp 2 ((A x).mulVec (v x).ofLp)) i‖ ^ 2 =
            (∑ j : Fin 3, (A_n n x i j - A x i j) * (v x) j) ^ 2 := fun i => by
        rw [Real.norm_eq_abs, sq_abs]
        congr 1
        simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, sub_mul]
      rw [hcomp 0, hcomp 1, hcomp 2]
    rw [hF_eq]
    simpa [add_zero] using ((hrow 0).add (hrow 1)).add (hrow 2)
  have hint_tendsto :
      Tendsto (fun n => ∫ x, F n x ∂(μBox3 L)) atTop (𝓝 (∫ _x, (0 : ℝ) ∂(μBox3 L))) :=
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  simp only [integral_zero] at hint_tendsto
  have hsq_tendsto : Tendsto
      (fun n => ‖mulAnisoLpMeas hL hc_min (hEn n) v - mulAnisoLpMeas hL hc_min hE v‖ ^ 2)
      atTop (𝓝 0) :=
    hint_tendsto.congr fun n => (hnorm_sq n).symm
  have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  simpa [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hrt

/-- **Dominated Convergence of Weak `H¹(Q_L)` Solutions under a.e. Convergence `A_n → A`:**
if `A_n → A` entrywise a.e. on `Q_L` with uniform ellipticity constants `c_min, C_max`, then
`u_n = weakAnisoDirichletLiftMeas A_n g → weakAnisoDirichletLiftMeas A g` strongly in `H¹(Q_L)`. -/
theorem tendsto_weakAnisoDirichletLiftMeas_of_ae_tendsto {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A_n : ℕ → AnisoMatR 3} {A : AnisoMatR 3}
    (hEn : ∀ n, IsMeasurableAnisoElliptic L c_min C_max (A_n n))
    (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    (hconv : ∀ᵐ x ∂(μBox3 L), ∀ i j : Fin 3,
      Tendsto (fun n => A_n n x i j) atTop (𝓝 (A x i j)))
    (g : H1Box3 L) :
    Tendsto (fun n => weakAnisoDirichletLiftMeas hL hc_min (hEn n) g) atTop
      (𝓝 (weakAnisoDirichletLiftMeas hL hc_min hE g)) := by
  set u := weakAnisoDirichletLiftMeas hL hc_min hE g
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmul_lim := tendsto_mulAnisoLpMeas_sub_of_ae_tendsto hL hc_min hEn hE hconv (h1GradLp L u)
  let C_p : ℝ := Real.sqrt (1 + L ^ 2 / 12) * c_min⁻¹
  have hCp_pos : 0 < C_p := by dsimp only [C_p]; positivity
  have hlim_scaled : Tendsto
      (fun n => C_p * ‖mulAnisoLpMeas hL hc_min (hEn n) (h1GradLp L u) -
        mulAnisoLpMeas hL hc_min hE (h1GradLp L u)‖)
      atTop (𝓝 0) := by
    simpa [mul_zero] using hmul_lim.const_mul C_p
  filter_upwards [hlim_scaled.eventually (gt_mem_nhds hε)] with n hn
  set un := weakAnisoDirichletLiftMeas hL hc_min (hEn n) g
  have hdiff_mem : un - u ∈ H10Box3 L hL := by
    have hsplit : un - u = (un - g) - (u - g) := by abel
    rw [hsplit]
    exact (H10Box3 L hL).sub_mem
      (weakAnisoDirichletLiftMeas_sub_mem hL hc_min (hEn n) g)
      (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE g)
  have hpoin := h10_norm_sq_le_grad hL hdiff_mem
  have hnorm_le : ‖un - u‖ ≤ Real.sqrt (1 + L ^ 2 / 12) * ‖h1GradLp L (u - un)‖ := by
    have hgrad_sym : h1GradNormSq L (un - u) = h1GradNormSq L (u - un) := by
      unfold h1GradNormSq
      rw [show un - u = -(u - un) by abel, map_neg, norm_neg]
    rw [hgrad_sym] at hpoin
    have hrt := Real.sqrt_le_sqrt hpoin
    unfold h1GradNormSq at hrt
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _)] at hrt
    exact hrt
  have hgrad_bd := weakAnisoDirichletLiftMeas_grad_sub_le hL hc_min hE (hEn n) g
  have hdist_le : dist un u ≤ C_p * ‖mulAnisoLpMeas hL hc_min (hEn n) (h1GradLp L u) -
      mulAnisoLpMeas hL hc_min hE (h1GradLp L u)‖ := by
    rw [dist_eq_norm]
    calc ‖un - u‖
        ≤ Real.sqrt (1 + L ^ 2 / 12) * ‖h1GradLp L (u - un)‖ := hnorm_le
      _ ≤ Real.sqrt (1 + L ^ 2 / 12) * (c_min⁻¹ *
            ‖mulAnisoLpMeas hL hc_min (hEn n) (h1GradLp L u) -
              mulAnisoLpMeas hL hc_min hE (h1GradLp L u)‖) :=
          mul_le_mul_of_nonneg_left hgrad_bd (Real.sqrt_nonneg _)
      _ = C_p * ‖mulAnisoLpMeas hL hc_min (hEn n) (h1GradLp L u) -
            mulAnisoLpMeas hL hc_min hE (h1GradLp L u)‖ := by ring
  exact lt_of_le_of_lt hdist_le hn

/-- **Dominated Convergence of Weak Conormal DtN Pairings under a.e. Convergence `A_n → A`:**
if `A_n → A` entrywise a.e. on `Q_L` with uniform ellipticity constants `c_min, C_max`, then
`⟨Λ_{A_n} g, h⟩ → ⟨Λ_A g, h⟩` for EVERY `g, h ∈ H¹(Q_L)`. -/
theorem tendsto_weakAnisoDtNPairingMeas_of_ae_tendsto {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A_n : ℕ → AnisoMatR 3} {A : AnisoMatR 3}
    (hEn : ∀ n, IsMeasurableAnisoElliptic L c_min C_max (A_n n))
    (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    (hconv : ∀ᵐ x ∂(μBox3 L), ∀ i j : Fin 3,
      Tendsto (fun n => A_n n x i j) atTop (𝓝 (A x i j)))
    (g h : H1Box3 L) :
    Tendsto (fun n => weakAnisoDtNPairingMeas hL hc_min (hEn n) g h) atTop
      (𝓝 (weakAnisoDtNPairingMeas hL hc_min hE g h)) := by
  set ug := weakAnisoDirichletLiftMeas hL hc_min hE g
  have hmul_lim := tendsto_mulAnisoLpMeas_sub_of_ae_tendsto hL hc_min hEn hE hconv (h1GradLp L ug)
  let K : ℝ := Real.sqrt (C_max / c_min) * ‖h1GradLp L h‖
  have hscaled : Tendsto
      (fun n => K * ‖mulAnisoLpMeas hL hc_min (hEn n) (h1GradLp L ug) -
        mulAnisoLpMeas hL hc_min hE (h1GradLp L ug)‖)
      atTop (𝓝 0) := by
    simpa [mul_zero] using hmul_lim.const_mul K
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hscaled.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq, abs_sub_comm]
  have hbd := abs_weakAnisoDtNPairingMeas_sub_le hL hc_min hE (hEn n) g h
  rw [norm_sub_rev] at hbd
  exact lt_of_le_of_lt hbd hn

/-- **Exact Monotone DtN Energy Gap for Ordered Measurable `L∞` Conductivities:**
if `A₁ ⪯ A₂` a.e. on `Q_L`, then for EVERY `g ∈ H¹(Q_L)`:
`⟨Λ_{A₂} g, g⟩ - ⟨Λ_{A₁} g, g⟩ = B_{A₂ - A₁}(u₂, u₂) + B_{A₁}(u₂ - u₁, u₂ - u₁) ≥ 0`,
where `u_k = weakAnisoDirichletLiftMeas A_k g`. -/
theorem weakAnisoDtNPairingMeas_sub_eq_of_le {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) (g : H1Box3 L) :
    let u₁ := weakAnisoDirichletLiftMeas hL hc_min hE₁ g
    let u₂ := weakAnisoDirichletLiftMeas hL hc_min hE₂ g
    weakAnisoDtNPairingMeas hL hc_min hE₂ g g - weakAnisoDtNPairingMeas hL hc_min hE₁ g g =
      h1AnisoBilin L (fun x => A₂ x - A₁ x) u₂ u₂ + h1AnisoBilin L A₁ (u₂ - u₁) (u₂ - u₁) := by
  intro u₁ u₂
  have htr : u₂ - g ∈ H10Box3 L hL := weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₂ g
  have hgap := (weak_aniso_dirichlet_energy_gap_H1_meas hL hc_min hE₁ htr).1
  rw [weakAnisoDtNPairingMeas_eq_energy hL hc_min hE₂,
    h1AnisoBilin_sub_mat_meas hL hc_min hE₂ hE₁]
  linarith

/-- **Loewner Monotonicity of the Weak `H¹(Q_L)` DtN Quadratic Form (`A₁ ⪯ A₂ ⟹ Λ_{A₁} ≤ Λ_{A₂}`):**
holds unconditionally for arbitrary measurable `L∞` uniformly elliptic symmetric tensors. -/
theorem weakAnisoDtNPairingMeas_mono {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hmono : ∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
      dotProduct v ((A₁ x).mulVec v) ≤ dotProduct v ((A₂ x).mulVec v))
    (g : H1Box3 L) :
    weakAnisoDtNPairingMeas hL hc_min hE₁ g g ≤ weakAnisoDtNPairingMeas hL hc_min hE₂ g g := by
  have hsplit := weakAnisoDtNPairingMeas_sub_eq_of_le hL hc_min hE₁ hE₂ g
  set u₁ := weakAnisoDirichletLiftMeas hL hc_min hE₁ g
  set u₂ := weakAnisoDirichletLiftMeas hL hc_min hE₂ g
  have h1 : 0 ≤ h1AnisoBilin L (fun x => A₂ x - A₁ x) u₂ u₂ := by
    unfold h1AnisoBilin
    refine integral_nonneg_of_ae ?_
    filter_upwards [hmono] with x hx
    dsimp only [Pi.zero_apply]
    rw [Matrix.sub_mulVec, dotProduct_sub]
    linarith [hx (fun i : Fin 3 => (u₂.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)]
  have h2 : 0 ≤ h1AnisoBilin L A₁ (u₂ - u₁) (u₂ - u₁) :=
    le_trans (mul_nonneg hc_min.le (by unfold h1GradNormSq; positivity))
      (h1AnisoBilin_ge_elliptic_meas hL hc_min hE₁ (u₂ - u₁))
  linarith

/-- If `A₁ ⪯ A₂` a.e. and `⟨Λ_{A₁} g, g⟩ = ⟨Λ_{A₂} g, g⟩` on a boundary trace `g`, then the two
weak `H¹(Q_L)` Dirichlet lifts coincide (`u₂ = u₁`) AND `∫ (∇u₁)ᵀ (A₂ - A₁) (∇u₁) = 0`. -/
theorem weakAnisoDirichletLiftMeas_eq_and_diff_zero_of_mono {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hmono : ∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
      dotProduct v ((A₁ x).mulVec v) ≤ dotProduct v ((A₂ x).mulVec v))
    {g : H1Box3 L}
    (heq : weakAnisoDtNPairingMeas hL hc_min hE₁ g g =
      weakAnisoDtNPairingMeas hL hc_min hE₂ g g) :
    weakAnisoDirichletLiftMeas hL hc_min hE₂ g = weakAnisoDirichletLiftMeas hL hc_min hE₁ g ∧
      h1AnisoBilin L (fun x => A₂ x - A₁ x)
        (weakAnisoDirichletLiftMeas hL hc_min hE₁ g)
        (weakAnisoDirichletLiftMeas hL hc_min hE₁ g) = 0 := by
  set u₁ := weakAnisoDirichletLiftMeas hL hc_min hE₁ g
  set u₂ := weakAnisoDirichletLiftMeas hL hc_min hE₂ g
  have hsplit := weakAnisoDtNPairingMeas_sub_eq_of_le hL hc_min hE₁ hE₂ g
  have h1 : 0 ≤ h1AnisoBilin L (fun x => A₂ x - A₁ x) u₂ u₂ := by
    unfold h1AnisoBilin
    refine integral_nonneg_of_ae ?_
    filter_upwards [hmono] with x hx
    dsimp only [Pi.zero_apply]
    rw [Matrix.sub_mulVec, dotProduct_sub]
    linarith [hx (fun i : Fin 3 => (u₂.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)]
  have h2 : 0 ≤ h1AnisoBilin L A₁ (u₂ - u₁) (u₂ - u₁) :=
    le_trans (mul_nonneg hc_min.le (by unfold h1GradNormSq; positivity))
      (h1AnisoBilin_ge_elliptic_meas hL hc_min hE₁ (u₂ - u₁))
  have hB1_zero : h1AnisoBilin L A₁ (u₂ - u₁) (u₂ - u₁) = 0 := by linarith
  have hBdiff_zero : h1AnisoBilin L (fun x => A₂ x - A₁ x) u₂ u₂ = 0 := by linarith
  have hgrad0 : h1GradNormSq L (u₂ - u₁) = 0 := by
    have hell := h1AnisoBilin_ge_elliptic_meas hL hc_min hE₁ (u₂ - u₁)
    have hnn : 0 ≤ h1GradNormSq L (u₂ - u₁) := by unfold h1GradNormSq; positivity
    nlinarith
  have hdiff_mem : u₂ - u₁ ∈ H10Box3 L hL := by
    have hsp : u₂ - u₁ = (u₂ - g) - (u₁ - g) := by abel
    rw [hsp]
    exact (H10Box3 L hL).sub_mem
      (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₂ g)
      (weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₁ g)
  have hu_eq : u₂ = u₁ := by
    have hpoin := h10_norm_sq_le_grad hL hdiff_mem
    rw [hgrad0, mul_zero] at hpoin
    have hn0 : ‖u₂ - u₁‖ = 0 := by
      have hsq0 : ‖u₂ - u₁‖ ^ 2 = 0 := le_antisymm hpoin (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  refine ⟨hu_eq, ?_⟩
  rwa [← hu_eq]

/-- Gradient of the `k`-th coordinate projection equals the basis vector `Pi.single k 1`. -/
private lemma gradVec_coord (k : Fin 3) (x : R3) :
    gradVec (fun y : R3 => y k) x = Pi.single k (1 : ℝ) := by
  ext i
  unfold gradVec
  have hproj : fderiv ℝ (fun y : R3 => y k) x = EuclideanSpace.proj (𝕜 := ℝ) k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k : R3 →L[ℝ] ℝ).fderiv
  rw [hproj]
  change (EuclideanSpace.single i (1 : ℝ)).ofLp k = (Pi.single k (1 : ℝ) : Fin 3 → ℝ) i
  simp [Pi.single_apply, eq_comm]

/-- Linear coordinate function `x ↦ x k` is weakly `M₀`-harmonic for any constant matrix `M₀`. -/
private lemma weakAnisoDirichletLiftMeas_coord_const {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {M₀ : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M₀.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M₀.mulVec v) ∧
      dotProduct v (M₀.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    (k : Fin 3) :
    let gk : R3 → ℝ := fun x => x k
    have hgk : ContDiff ℝ 1 gk :=
      (EuclideanSpace.proj (𝕜 := ℝ) k : R3 →L[ℝ] ℝ).contDiff.of_le le_top
    weakAnisoDirichletLiftMeas hL hc_min (isMeasurableAnisoElliptic_const hM_sym hM_ell)
        (embH1 L hL gk hgk) = embH1 L hL gk hgk := by
  intro gk hgk
  have hE0 := isMeasurableAnisoElliptic_const (L := L) hM_sym hM_ell
  symm
  refine weakAnisoDirichletLiftMeas_unique hL hc_min hE0
    (by rw [sub_self]; exact (H10Box3 L hL).zero_mem) ?_
  have hcl : IsClosed { u : H1Box3 L |
      h1AnisoBilin L (fun _ => M₀) (embH1 L hL gk hgk) u = 0 } :=
    isClosed_eq (continuous_h1AnisoBilin_right_meas hL hc_min hE0 (embH1 L hL gk hgk))
      continuous_const
  refine H10Box3_closed_prop hL hcl (fun e he hb => ?_)
  change h1AnisoBilin L (fun _ => M₀) (embH1 L hL gk hgk)
      (embH1 L hL e (he.of_le (by norm_num))) = 0
  rw [h1AnisoBilin_embH1 hL (fun _ => M₀) hgk (he.of_le (by norm_num))]
  unfold anisoWeakBilin anisoWeakEnergy
  have hint_grad : ∀ j : Fin 3, ∫ x in boxSetND b3 L, gradVec e x j = 0 := fun j => by
    have hc1 : ContDiff ℝ 1 (fun _ : R3 => (1 : ℝ)) := contDiff_const
    have hibp := (embH1 L hL (fun _ : R3 => (1 : ℝ)) hc1).2 e he hb j
    rw [MeasureTheory.L2.inner_def] at hibp
    have hae : (fun x => ⟪(embH1 L hL (fun _ : R3 => (1 : ℝ)) hc1).1 x,
          ibpTestLp L e (he.of_le (by norm_num)) j x⟫) =ᵐ[μBox3 L]
        fun x => gradVec e x j := by
      filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hc1)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L
          (continuous_ibpTestVec (he.of_le (by norm_num)) j)).coeFn_toLp] with x h1 h2
      change ⟪((memLp_two_μBox3_of_continuous L (continuous_jet4 hc1)).toLp
          (jet4 (fun _ : R3 => (1 : ℝ)))) x,
        ((memLp_two_μBox3_of_continuous L
          (continuous_ibpTestVec (he.of_le (by norm_num)) j)).toLp
          (ibpTestVec e j)) x⟫ = gradVec e x j
      rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct]
      have hg1 : ∀ m : Fin 3, gradVec (fun _ : R3 => (1 : ℝ)) x m = 0 := fun m => by
        unfold gradVec; simp
      have h1' : (1 : Fin 4) = Fin.succ 0 := rfl
      have h2' : (2 : Fin 4) = Fin.succ 1 := rfl
      have h3' : (3 : Fin 4) = Fin.succ 2 := rfl
      simp only [star_trivial, dotProduct, Fin.sum_univ_four, jet4, ibpTestVec,
        WithLp.ofLp_toLp, h1', h2', h3', Fin.cases_zero, Fin.cases_succ, hg1]
      fin_cases j <;> simp [Fin.succ]
    rw [← integral_congr_ae hae]
    exact hibp
  have hpt : ∀ x : R3,
      dotProduct (gradVec gk x) (M₀.mulVec (gradVec e x)) =
        ∑ j : Fin 3, M₀ k j * gradVec e x j := fun x => by
    rw [gradVec_coord k x]
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcont_j : ∀ j : Fin 3, IntegrableOn (fun x => M₀ k j * gradVec e x j)
      (boxSetND b3 L) volume := fun j =>
    (memLp_two_μBox3_of_continuous L (continuous_const.mul
      (continuous_gradVec_coord_h1 (he.of_le (by norm_num)) j))).integrable one_le_two
  have heq_int : ∫ x in boxSetND b3 L, dotProduct (gradVec gk x) (M₀.mulVec (gradVec e x)) =
      ∑ j : Fin 3, M₀ k j * ∫ x in boxSetND b3 L, gradVec e x j := by
    calc ∫ x in boxSetND b3 L, dotProduct (gradVec gk x) (M₀.mulVec (gradVec e x))
        = ∫ x in boxSetND b3 L, ∑ j : Fin 3, M₀ k j * gradVec e x j :=
          setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hpt x
      _ = ∑ j : Fin 3, ∫ x in boxSetND b3 L, M₀ k j * gradVec e x j :=
          integral_finsetSum Finset.univ fun j _ => hcont_j j
      _ = ∑ j : Fin 3, M₀ k j * ∫ x in boxSetND b3 L, gradVec e x j :=
          Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  rw [heq_int]
  exact Finset.sum_eq_zero fun j _ => by rw [hint_grad j, mul_zero]

/-- Helper: a symmetric PSD `3 × 3` matrix with zero diagonal entries is identically zero. -/
private lemma eq_zero_of_isSymm_psd_diag_zero {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : D.IsSymm) (hpsd : ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v (D.mulVec v))
    (hdiag : ∀ k : Fin 3, D k k = 0) : D = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · have hquad : ∀ t : ℝ, 0 ≤ 2 * t * D i j := fun t => by
      have hv := hpsd (Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ))
      have hsym : D j i = D i j := by
        have := congrFun (congrFun hS i) j; simpa [Matrix.transpose_apply] using this
      have hexp : dotProduct (Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ))
          (D.mulVec (Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ))) =
          D i i + 2 * t * D i j + t ^ 2 * D j j := by
        simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp_all <;> ring
      rw [hexp, hdiag i, hdiag j] at hv
      linarith
    by_contra hne
    have hne' : D i j ≠ 0 := by simpa using hne
    have h1 := hquad (-1 / (2 * D i j))
    have hmul : 2 * (-1 / (2 * D i j)) * D i j = -1 := by field_simp [hne']
    linarith

/-- **Unconditional 3D Measurable `L∞` Anisotropic Monotone Calderón Uniqueness (`A₂ ⪰ M₀`):**
for ANY constant symmetric positive-definite matrix `M₀` and ANY `AEStronglyMeasurable` uniformly
elliptic symmetric matrix field `A₂ : R3 → Mat₃(ℝ)` with `A₂(x) ⪰ M₀` a.e. on `Q_L` (ZERO
continuity or differentiability assumed on `A₂`!), equality of the weak `H¹(Q_L)` conormal DtN
maps `Λ_{M₀} = Λ_{A₂}` forces **`A₂ =ᵐ[μBox3 L] fun _ => M₀`**. -/
theorem measurable_aniso_calderon_monotone_ge_const_bg_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {M₀ : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M₀.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M₀.mulVec v) ∧
      dotProduct v (M₀.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hmono : ∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
      dotProduct v (M₀.mulVec v) ≤ dotProduct v ((A₂ x).mulVec v))
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min
      (isMeasurableAnisoElliptic_const hM_sym hM_ell) hE₂) :
    A₂ =ᵐ[μBox3 L] fun _ => M₀ := by
  have hE0 := isMeasurableAnisoElliptic_const (L := L) hM_sym hM_ell
  have hdiag : ∀ k : Fin 3, ∀ᵐ x ∂(μBox3 L), A₂ x k k - M₀ k k = 0 := fun k => by
    let gk : R3 → ℝ := fun x => x k
    have hgk2 : ContDiff ℝ 2 gk :=
      (EuclideanSpace.proj (𝕜 := ℝ) k : R3 →L[ℝ] ℝ).contDiff.of_le le_top
    have hgk1 : ContDiff ℝ 1 gk := hgk2.of_le (by norm_num)
    have hlift0 : weakAnisoDirichletLiftMeas hL hc_min hE0 (embH1 L hL gk hgk1) =
        embH1 L hL gk hgk1 :=
      weakAnisoDirichletLiftMeas_coord_const hL hc_min hM_sym hM_ell k
    have hB0 := (weakAnisoDirichletLiftMeas_eq_and_diff_zero_of_mono hL hc_min hE0 hE₂ hmono
      (hdtn gk gk hgk2 hgk2)).2
    rw [hlift0, h1AnisoBilin_embH1 hL (fun x => A₂ x - M₀) hgk1 hgk1] at hB0
    unfold anisoWeakBilin anisoWeakEnergy at hB0
    have hpt_eq : (fun x => dotProduct (gradVec gk x) ((A₂ x - M₀).mulVec (gradVec gk x))) =
        fun x => A₂ x k k - M₀ k k := by
      funext x; rw [gradVec_coord k x]
      simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Matrix.sub_apply]
    rw [hpt_eq] at hB0
    have hint_k : Integrable (fun x => A₂ x k k - M₀ k k) (μBox3 L) := by
      have hi1 := integrable_h1AnisoBilin_integrand_meas hL hc_min hE₂
        (embH1 L hL gk hgk1) (embH1 L hL gk hgk1)
      have hi2 := integrable_h1AnisoBilin_integrand_meas hL hc_min hE0
        (embH1 L hL gk hgk1) (embH1 L hL gk hgk1)
      refine (hi1.sub hi2).congr ?_
      filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hgk1)).coeFn_toLp] with x hx
      change dotProduct (fun i : Fin 3 =>
            ((memLp_two_μBox3_of_continuous L (continuous_jet4 hgk1)).toLp (jet4 gk) x) i.succ)
          ((A₂ x).mulVec (fun j : Fin 3 =>
            ((memLp_two_μBox3_of_continuous L (continuous_jet4 hgk1)).toLp (jet4 gk) x) j.succ)) -
        dotProduct (fun i : Fin 3 =>
            ((memLp_two_μBox3_of_continuous L (continuous_jet4 hgk1)).toLp (jet4 gk) x) i.succ)
          (M₀.mulVec (fun j : Fin 3 =>
            ((memLp_two_μBox3_of_continuous L (continuous_jet4 hgk1)).toLp (jet4 gk) x) j.succ)) =
        A₂ x k k - M₀ k k
      rw [hx]
      dsimp only [jet4, WithLp.ofLp_toLp, Fin.cases_succ, gk]
      rw [gradVec_coord k x]
      simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hnn_k : 0 ≤ᵐ[μBox3 L] fun x => A₂ x k k - M₀ k k := by
      filter_upwards [hmono] with x hx
      have hk := hx (Pi.single k (1 : ℝ))
      simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
      dsimp only [Pi.zero_apply]; linarith
    exact (integral_eq_zero_iff_of_nonneg_ae hnn_k hint_k).mp hB0
  filter_upwards [hE₂.2, hmono, hdiag 0, hdiag 1, hdiag 2] with x hx hmx hd0 hd1 hd2
  have hD_sym : (A₂ x - M₀).IsSymm := hx.1.sub hM_sym
  have hD_psd : ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((A₂ x - M₀).mulVec v) := fun v => by
    rw [Matrix.sub_mulVec, dotProduct_sub]; linarith [hmx v]
  have hD_diag : ∀ k : Fin 3, (A₂ x - M₀) k k = 0 := fun k => by
    fin_cases k
    · exact hd0
    · exact hd1
    · exact hd2
  exact sub_eq_zero.mp (eq_zero_of_isSymm_psd_diag_zero hD_sym hD_psd hD_diag)

/-- **Unconditional 3D Measurable `L∞` Anisotropic Monotone Calderón Uniqueness (`A₂ ⪯ M₀`):**
symmetric downward-monotone counterpart of
`measurable_aniso_calderon_monotone_ge_const_bg_3D_H1`. -/
theorem measurable_aniso_calderon_monotone_le_const_bg_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {M₀ : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M₀.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M₀.mulVec v) ∧
      dotProduct v (M₀.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hmono : ∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
      dotProduct v ((A₂ x).mulVec v) ≤ dotProduct v (M₀.mulVec v))
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min
      (isMeasurableAnisoElliptic_const hM_sym hM_ell) hE₂) :
    A₂ =ᵐ[μBox3 L] fun _ => M₀ := by
  have hE0 := isMeasurableAnisoElliptic_const (L := L) hM_sym hM_ell
  have hdiag : ∀ k : Fin 3, ∀ᵐ x ∂(μBox3 L), M₀ k k - A₂ x k k = 0 := fun k => by
    let gk : R3 → ℝ := fun x => x k
    have hgk2 : ContDiff ℝ 2 gk :=
      (EuclideanSpace.proj (𝕜 := ℝ) k : R3 →L[ℝ] ℝ).contDiff.of_le le_top
    have hgk1 : ContDiff ℝ 1 gk := hgk2.of_le (by norm_num)
    have hlift0 : weakAnisoDirichletLiftMeas hL hc_min hE0 (embH1 L hL gk hgk1) =
        embH1 L hL gk hgk1 :=
      weakAnisoDirichletLiftMeas_coord_const hL hc_min hM_sym hM_ell k
    have hres := weakAnisoDirichletLiftMeas_eq_and_diff_zero_of_mono hL hc_min hE₂ hE0 hmono
      (hdtn gk gk hgk2 hgk2).symm
    have hB0 : h1AnisoBilin L (fun x => M₀ - A₂ x)
        (embH1 L hL gk hgk1) (embH1 L hL gk hgk1) = 0 := by
      have hu := hres.1
      rw [hlift0] at hu
      have hb := hres.2
      rwa [← hu] at hb
    rw [h1AnisoBilin_embH1 hL (fun x => M₀ - A₂ x) hgk1 hgk1] at hB0
    unfold anisoWeakBilin anisoWeakEnergy at hB0
    have hpt_eq : (fun x => dotProduct (gradVec gk x) ((M₀ - A₂ x).mulVec (gradVec gk x))) =
        fun x => M₀ k k - A₂ x k k := by
      funext x; rw [gradVec_coord k x]
      simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Matrix.sub_apply]
    rw [hpt_eq] at hB0
    have hint_k : Integrable (fun x => M₀ k k - A₂ x k k) (μBox3 L) := by
      have hi1 := integrable_h1AnisoBilin_integrand_meas hL hc_min hE0
        (embH1 L hL gk hgk1) (embH1 L hL gk hgk1)
      have hi2 := integrable_h1AnisoBilin_integrand_meas hL hc_min hE₂
        (embH1 L hL gk hgk1) (embH1 L hL gk hgk1)
      refine (hi1.sub hi2).congr ?_
      filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hgk1)).coeFn_toLp] with x hx
      change dotProduct (fun i : Fin 3 =>
            ((memLp_two_μBox3_of_continuous L (continuous_jet4 hgk1)).toLp (jet4 gk) x) i.succ)
          (M₀.mulVec (fun j : Fin 3 =>
            ((memLp_two_μBox3_of_continuous L (continuous_jet4 hgk1)).toLp (jet4 gk) x) j.succ)) -
        dotProduct (fun i : Fin 3 =>
            ((memLp_two_μBox3_of_continuous L (continuous_jet4 hgk1)).toLp (jet4 gk) x) i.succ)
          ((A₂ x).mulVec (fun j : Fin 3 =>
            ((memLp_two_μBox3_of_continuous L (continuous_jet4 hgk1)).toLp (jet4 gk) x) j.succ)) =
        M₀ k k - A₂ x k k
      rw [hx]
      dsimp only [jet4, WithLp.ofLp_toLp, Fin.cases_succ, gk]
      rw [gradVec_coord k x]
      simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hnn_k : 0 ≤ᵐ[μBox3 L] fun x => M₀ k k - A₂ x k k := by
      filter_upwards [hmono] with x hx
      have hk := hx (Pi.single k (1 : ℝ))
      simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
      dsimp only [Pi.zero_apply]; linarith
    exact (integral_eq_zero_iff_of_nonneg_ae hnn_k hint_k).mp hB0
  filter_upwards [hE₂.2, hmono, hdiag 0, hdiag 1, hdiag 2] with x hx hmx hd0 hd1 hd2
  have hD_sym : (M₀ - A₂ x).IsSymm := hM_sym.sub hx.1
  have hD_psd : ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((M₀ - A₂ x).mulVec v) := fun v => by
    rw [Matrix.sub_mulVec, dotProduct_sub]; linarith [hmx v]
  have hD_diag : ∀ k : Fin 3, (M₀ - A₂ x) k k = 0 := fun k => by
    fin_cases k
    · exact hd0
    · exact hd1
    · exact hd2
  exact (sub_eq_zero.mp (eq_zero_of_isSymm_psd_diag_zero hD_sym hD_psd hD_diag)).symm

/-- Explicit discontinuous planar jump-interface isotropic conductivity on `ℝ³`: takes value `c₂`
for `x 0 ≥ 0` and `c₁` for `x 0 < 0`. -/
noncomputable def piecewiseConstIsoMat3 (c₁ c₂ : ℝ) : AnisoMatR 3 :=
  isoMat3 (fun x : R3 => if 0 ≤ x 0 then c₂ else c₁)

/-- `piecewiseConstIsoMat3 c₁ c₂` is measurably uniformly elliptic for any `0 < c₁ ≤ c₂`. -/
theorem isMeasurableAnisoElliptic_piecewiseConstIsoMat3 {L c₁ c₂ : ℝ} (hle : c₁ ≤ c₂) :
    IsMeasurableAnisoElliptic L c₁ c₂ (piecewiseConstIsoMat3 c₁ c₂) := by
  have hset : MeasurableSet {x : R3 | (0 : ℝ) ≤ x 0} :=
    (isClosed_le continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
  have hmeas : Measurable (fun x : R3 => if 0 ≤ x 0 then c₂ else c₁) :=
    Measurable.ite hset measurable_const measurable_const
  refine isMeasurableAnisoElliptic_isoMat3 hmeas.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  split_ifs <;> exact ⟨by linarith, by linarith⟩

/-- When `c₁ ≠ c₂`, `piecewiseConstIsoMat3 c₁ c₂` is genuinely discontinuous (not continuous
at `0`). -/
theorem not_continuous_piecewiseConstIsoMat3 {c₁ c₂ : ℝ} (hne : c₁ ≠ c₂) :
    ¬ Continuous (fun x : R3 => piecewiseConstIsoMat3 c₁ c₂ x 0 0) := by
  intro hc
  let seq : ℕ → R3 := fun n => (-1 / ((n : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hseq : Tendsto seq atTop (𝓝 (0 : R3)) := by
    have h0 : Tendsto (fun n : ℕ => (-1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [neg_div] using this.neg
    simpa [seq] using h0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have ht1 : Tendsto (fun n => piecewiseConstIsoMat3 c₁ c₂ (seq n) 0 0) atTop
      (𝓝 (piecewiseConstIsoMat3 c₁ c₂ 0 0 0)) :=
    hc.continuousAt.tendsto.comp hseq
  have hval0 : piecewiseConstIsoMat3 c₁ c₂ 0 0 0 = c₂ := by
    simp [piecewiseConstIsoMat3, isoMat3]
  have hvaln : ∀ n, piecewiseConstIsoMat3 c₁ c₂ (seq n) 0 0 = c₁ := fun n => by
    have hseq0 : (seq n) 0 = (-1 : ℝ) / ((n : ℝ) + 1) := by
      simp [seq]
    have hneg : ¬ (0 : ℝ) ≤ (seq n) 0 := by
      rw [hseq0, not_le]
      exact div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) (by positivity)
    simp [piecewiseConstIsoMat3, isoMat3, hneg]
  rw [hval0] at ht1
  have ht2 : Tendsto (fun n => piecewiseConstIsoMat3 c₁ c₂ (seq n) 0 0) atTop (𝓝 c₁) :=
    tendsto_const_nhds.congr fun n => (hvaln n).symm
  exact hne (tendsto_nhds_unique ht2 ht1)

/-- **Discontinuous Jump-Interface Witness:** for `0 < c₁ < c₂` and `L > 0`, the genuinely
discontinuous conductivity `piecewiseConstIsoMat3 c₁ c₂`:
1. is NOT continuous,
2. has a UNIQUE weak `H¹(Q_L)` solution on the corner trace `cornerSqTrace L`, AND
3. is strictly distinguished from the homogeneous background `c₁ • 1` by its weak `H¹(Q_L)`
DtN map! -/
theorem piecewiseConstIsoMat3_witness {L c₁ c₂ : ℝ} (hL : 0 < L) (hc₁ : 0 < c₁) (hlt : c₁ < c₂) :
    (¬ Continuous (fun x : R3 => piecewiseConstIsoMat3 c₁ c₂ x 0 0)) ∧
    (∃! u : H1Box3 L,
      u - embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by simp)) ∈
        H10Box3 L hL ∧
      ∀ e ∈ H10Box3 L hL, h1AnisoBilin L (piecewiseConstIsoMat3 c₁ c₂) u e = 0) ∧
    (¬ HasEqualWeakH1MeasurableAnisoDtN hL hc₁
      (isMeasurableAnisoElliptic_const (M₀ := c₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (by ext i j; simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm])
        (fun v => by
          rw [dotProduct_smul_one_mulVec]
          have hnn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          exact ⟨le_rfl, mul_le_mul_of_nonneg_right hlt.le hnn⟩))
      (isMeasurableAnisoElliptic_piecewiseConstIsoMat3 hlt.le)) := by
  refine ⟨not_continuous_piecewiseConstIsoMat3 hlt.ne,
    exists_unique_weakAnisoDirichletLiftMeas hL hc₁
      (isMeasurableAnisoElliptic_piecewiseConstIsoMat3 hlt.le)
      (embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by simp))), ?_⟩
  intro hdtn
  have hM_sym : (c₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsSymm := by
    ext i j; simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  have hM_ell : ∀ v : Fin 3 → ℝ,
      c₁ * (∑ i : Fin 3, v i ^ 2) ≤
        dotProduct v ((c₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec v) ∧
      dotProduct v ((c₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec v) ≤
        c₂ * (∑ i : Fin 3, v i ^ 2) := fun v => by
    rw [dotProduct_smul_one_mulVec]
    have hnn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact ⟨le_rfl, mul_le_mul_of_nonneg_right hlt.le hnn⟩
  have hmono : ∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
      dotProduct v ((c₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec v) ≤
        dotProduct v ((piecewiseConstIsoMat3 c₁ c₂ x).mulVec v) :=
    Eventually.of_forall fun x v => by
      have h1 := dotProduct_smul_one_mulVec c₁ v
      have h2 : dotProduct v ((piecewiseConstIsoMat3 c₁ c₂ x).mulVec v) =
          (if 0 ≤ x 0 then c₂ else c₁) * ∑ i : Fin 3, v i ^ 2 :=
        dotProduct_smul_one_mulVec (if 0 ≤ x 0 then c₂ else c₁) v
      rw [h1, h2]
      have hnn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      split_ifs
      · exact mul_le_mul_of_nonneg_right hlt.le hnn
      · exact le_rfl
  have hae := measurable_aniso_calderon_monotone_ge_const_bg_3D_H1 hL hc₁ hM_sym hM_ell
    (isMeasurableAnisoElliptic_piecewiseConstIsoMat3 hlt.le) hmono hdtn
  -- On the positive-measure half-cube `{x ∈ Q_L | 0 < x 0}`, `c₂ ≠ c₁`.
  let halfBox : Set R3 := boxSetND b3 L ∩ {x : R3 | (0 : ℝ) < x 0}
  have hhalf_meas : MeasurableSet halfBox :=
    (measurableSet_boxSetND b3 L).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
  have hhalf_pos : (0 : ℝ≥0∞) < μBox3 L halfBox := by
    rw [Measure.restrict_apply hhalf_meas, Set.inter_eq_left.mpr Set.inter_subset_left]
    have hpre : boxCoordEquiv b3 ⁻¹' halfBox =
        Set.univ.pi (fun j : Fin 3 =>
          if j = 0 then Set.Ioc 0 (L / 2) else Set.Ioc (-L / 2) (L / 2)) := by
      ext c
      simp only [Set.mem_preimage, halfBox, Set.mem_inter_iff, boxSetND, Set.mem_ofPred_eq,
        boxCoordEquiv_inner, Set.mem_univ_pi]
      have hc0 : (boxCoordEquiv b3 c) 0 = c 0 := by
        have h := boxCoordEquiv_inner b3 c 0
        simpa [b3, EuclideanSpace.inner_single_left] using h
      rw [hc0]
      constructor
      · rintro ⟨hb, hp⟩ j
        by_cases hj : j = 0
        · subst hj; simpa using ⟨hp, (hb 0).2⟩
        · simpa [hj] using hb j
      · intro h
        refine ⟨fun j => ?_, ?_⟩
        · by_cases hj : j = 0
          · subst hj
            have h0 : c 0 ∈ Set.Ioc 0 (L / 2) := by simpa using h 0
            exact ⟨by linarith [h0.1], h0.2⟩
          · simpa [hj] using h j
        · have h0 : c 0 ∈ Set.Ioc 0 (L / 2) := by simpa using h 0
          exact h0.1
    rw [← (measurePreserving_boxCoordEquiv b3).measure_preimage hhalf_meas.nullMeasurableSet,
      hpre, volume_pi_pi]
    simp only [Fin.prod_univ_three, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, Real.volume_Ioc, sub_zero, show L / 2 - -L / 2 = L by ring]
    exact ENNReal.mul_pos
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        (ENNReal.ofReal_pos.mpr hL).ne').ne'
      (ENNReal.ofReal_pos.mpr hL).ne'
  have hle_null : μBox3 L halfBox ≤
      μBox3 L {x : R3 | piecewiseConstIsoMat3 c₁ c₂ x ≠ c₁ • 1} := by
    refine measure_mono fun x hx hmat => ?_
    have hx0 : (0 : ℝ) < x 0 := hx.2
    have h00 := congrFun (congrFun hmat 0) 0
    simp [piecewiseConstIsoMat3, isoMat3, hx0.le] at h00
    linarith
  have hnull : μBox3 L {x : R3 | piecewiseConstIsoMat3 c₁ c₂ x ≠ c₁ • 1} = 0 := hae
  rw [hnull] at hle_null
  exact hhalf_pos.not_ge hle_null

/-- **AH64 Capstone:** Measurable `L∞` weak `H¹(Q_L)` Dirichlet solver, exact weak Alessandrini
identity, dominated convergence of weak DtN pairings under a.e. convergence `A_n → A`,
unconditional 3D measurable `L∞` anisotropic monotone uniqueness at constant background `M₀`, and
discontinuous jump-interface witness. -/
theorem box_sobolev_h1_dtn_measurable_3D_capstone :
    (∀ {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
      (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
      (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) (g h : H1Box3 L),
      weakAnisoDtNPairingMeas hL hc_min hE₁ g h -
        weakAnisoDtNPairingMeas hL hc_min hE₂ g h =
        h1AnisoBilin L (fun x => A₁ x - A₂ x)
          (weakAnisoDirichletLiftMeas hL hc_min hE₂ h)
          (weakAnisoDirichletLiftMeas hL hc_min hE₁ g)) ∧
    (∀ {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
      {A_n : ℕ → AnisoMatR 3} {A : AnisoMatR 3}
      (hEn : ∀ n, IsMeasurableAnisoElliptic L c_min C_max (A_n n))
      (hE : IsMeasurableAnisoElliptic L c_min C_max A),
      (∀ᵐ x ∂(μBox3 L), ∀ i j : Fin 3, Tendsto (fun n => A_n n x i j) atTop (𝓝 (A x i j))) →
      ∀ g h : H1Box3 L,
        Tendsto (fun n => weakAnisoDtNPairingMeas hL hc_min (hEn n) g h) atTop
          (𝓝 (weakAnisoDtNPairingMeas hL hc_min hE g h))) ∧
    (∀ {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
      {M₀ : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M₀.IsSymm)
      (hM_ell : ∀ v : Fin 3 → ℝ,
        c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M₀.mulVec v) ∧
        dotProduct v (M₀.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
      {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂),
      (∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
        dotProduct v (M₀.mulVec v) ≤ dotProduct v ((A₂ x).mulVec v)) →
      HasEqualWeakH1MeasurableAnisoDtN hL hc_min
        (isMeasurableAnisoElliptic_const hM_sym hM_ell) hE₂ →
      A₂ =ᵐ[μBox3 L] fun _ => M₀) ∧
    (∀ {L c₁ c₂ : ℝ} (hL : 0 < L), 0 < c₁ → c₁ < c₂ →
      (¬ Continuous (fun x : R3 => piecewiseConstIsoMat3 c₁ c₂ x 0 0)) ∧
      (∃! u : H1Box3 L,
        u - embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by simp)) ∈
          H10Box3 L hL ∧
        ∀ e ∈ H10Box3 L hL, h1AnisoBilin L (piecewiseConstIsoMat3 c₁ c₂) u e = 0)) :=
  ⟨@weak_aniso_alessandrini_H1_meas,
   @tendsto_weakAnisoDtNPairingMeas_of_ae_tendsto,
   @measurable_aniso_calderon_monotone_ge_const_bg_3D_H1,
   fun hL hc₁ hlt => ⟨(piecewiseConstIsoMat3_witness hL hc₁ hlt).1,
     (piecewiseConstIsoMat3_witness hL hc₁ hlt).2.1⟩⟩

end StabilityConvergenceMonotoneAndWitness

end MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
