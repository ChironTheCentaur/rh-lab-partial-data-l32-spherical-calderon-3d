/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fractal uncertainty principle preliminaries: porosity measure decay and Plancherel base bound

This file develops foundational geometry and $L^2$ harmonic analysis underlying higher-dimensional
fractal uncertainty principles (Bourgain–Dyatlov, Dyatlov–Zahl, and A. Cohen, *Fractal uncertainty
in higher dimensions*, Ann. of Math. 202 (2025)):

1. **Porosity comparisons and rescaling** (`porousOnBalls_of_porousOnLines`,
   `porousOnBalls_smul`, `porousOnLines_smul`): line-porosity implies ball-porosity with the same
   constant in dimension `d ≥ 1`, and both notions commute with positive dilations.
2. **Power-law measure decay of ball-porous sets** (`volume_porousOnBalls_box_decay`,
   `volume_porousOnBalls_le_power`): every `ν`-ball-porous subset `X ⊆ [-1, 1]^d` from scales `h`
   to `1` satisfies `volume X ≤ C(d, ν) * h ^ γ(d, ν)` with an explicit positive exponent `γ > 0`,
   proved by `M`-adic cube refinement.
3. **Plancherel / $L^1$–$L^\infty$ base FUP bound** (`fup_plancherel_base`): for any measurable
   sets `X, Y ⊆ ℝᵈ` of finite measure and `f ∈ L²(ℝᵈ)` whose Fourier transform vanishes a.e.
   outside `Y`,
   `‖1_X f‖₂ ≤ √(volume(X) * volume(Y)) * ‖f‖₂`.
4. **Porosity-enhanced base FUP** (`fup_porous_volume_bound`): combining rescaled line-porosity
   measure decay on `Y ⊆ [-h⁻¹, h⁻¹]^d` with ball-porosity measure decay on `X ⊆ [-1, 1]^d` yields
   an explicit `h ^ (γ - d / 2)` improvement over the trivial `h ^ (-d / 2)` bound (closing the
   high-porosity regime `γ > d / 2` unconditionally).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims

open MeasureTheory FourierTransform Metric SchwartzMap
open scoped ENNReal ComplexInnerProductSpace Pointwise

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- **Porosity on balls.** A set `X ⊆ ℝᵈ` is `ν`-porous on balls from scales `α₀` to `α₁` if for
every `y ∈ ℝᵈ` and every `R ∈ (α₀, α₁)`, the closed ball of radius `R/2` about `y` contains a
point `x` such that the closed ball of radius `ν R` about `x` is disjoint from `X`. -/
def PorousOnBalls (ν α₀ α₁ : ℝ) (X : Set ℝᵈ) : Prop :=
  ∀ y, ∀ R ∈ Set.Ioo α₀ α₁, ∃ x ∈ closedBall y (R / 2), closedBall x (ν * R) ∩ X = ∅

/-- **Porosity on lines.** A set `X ⊆ ℝᵈ` is `ν`-porous on lines from scales `α₀` to `α₁` if for
every `R ∈ (α₀, α₁)` and all points `y₁, y₂ ∈ ℝᵈ` at distance `R`, the closed segment from `y₁`
to `y₂` contains a point `x` such that the closed ball of radius `ν R` about `x` is disjoint from
`X`. -/
def PorousOnLines (ν α₀ α₁ : ℝ) (X : Set ℝᵈ) : Prop :=
  ∀ (R : ℝ), R ∈ Set.Ioo α₀ α₁ → ∀ (y₁ y₂ : ℝᵈ), dist y₁ y₂ = R →
    ∃ x ∈ segment ℝ y₁ y₂, closedBall x (ν * R) ∩ X = ∅

/-- **Closed cubes in Euclidean space.** For `a, b ∈ ℝ`, `cube a b` is `[a, b]^d ⊆ ℝᵈ`. -/
noncomputable abbrev cube (a b : ℝ) : Set ℝᵈ :=
  EuclideanSpace.equiv (Fin d) ℝ ⁻¹' Set.univ.pi fun _ ↦ Set.Icc a b

/-! ### 1. Porosity comparisons and dilation invariance -/

/-- In dimension `d ≥ 1`, line-porosity implies ball-porosity with the same constant `ν` whenever
the lower scale bound is nonnegative. -/
theorem porousOnBalls_of_porousOnLines (hd : 1 ≤ d) {ν α₀ α₁ : ℝ} (hα₀ : 0 ≤ α₀)
    {X : Set ℝᵈ} (hX : PorousOnLines ν α₀ α₁ X) :
    PorousOnBalls ν α₀ α₁ X := by
  intro y R hR
  have hR_pos : 0 < R := lt_of_le_of_lt hα₀ hR.1
  let e₀ : ℝᵈ := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let y₁ : ℝᵈ := y - (R / 2) • e₀
  let y₂ : ℝᵈ := y + (R / 2) • e₀
  have hdist : dist y₁ y₂ = R := by
    rw [dist_eq_norm]
    have hsub : y₁ - y₂ = (-R) • e₀ := by
      simp only [y₁, y₂]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hR_pos, he₀_norm, mul_one]
  obtain ⟨x, hx_seg, hx_disj⟩ := hX R hR y₁ y₂ hdist
  refine ⟨x, ?_, hx_disj⟩
  rcases hx_seg with ⟨a, b, ha, hb, hab, rfl⟩
  rw [mem_closedBall, dist_eq_norm]
  have hdiff : a • y₁ + b • y₂ - y = ((b - a) * (R / 2)) • e₀ := by
    have hy : y = (a + b) • y := by rw [hab, one_smul]
    calc a • y₁ + b • y₂ - y
        = a • (y - (R / 2) • e₀) + b • (y + (R / 2) • e₀) - (a + b) • y := by
          conv_lhs => rw [hy]
      _ = ((b - a) * (R / 2)) • e₀ := by module
  rw [hdiff, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_mul,
    abs_of_pos (half_pos hR_pos)]
  have hba : |b - a| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

/-- Ball-porosity commutes with positive scalar dilations. -/
theorem porousOnBalls_smul {ν α₀ α₁ c : ℝ} (hc : 0 < c) {X : Set ℝᵈ}
    (hX : PorousOnBalls ν α₀ α₁ X) :
    PorousOnBalls ν (c * α₀) (c * α₁) (c • X) := by
  intro y R hR
  have hR' : R / c ∈ Set.Ioo α₀ α₁ :=
    ⟨(lt_div_iff₀ hc).mpr (by linarith [hR.1]), (div_lt_iff₀ hc).mpr (by linarith [hR.2])⟩
  obtain ⟨x, hx_ball, hx_disj⟩ := hX (c⁻¹ • y) (R / c) hR'
  refine ⟨c • x, ?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hx_ball ⊢
    have hsub : c • x - y = c • (x - c⁻¹ • y) := by
      rw [smul_sub, smul_inv_smul₀ hc.ne']
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have := mul_le_mul_of_nonneg_left hx_ball hc.le
    calc c * ‖x - c⁻¹ • y‖ ≤ c * (R / c / 2) := this
      _ = R / 2 := by field_simp [hc.ne']
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz_ball, ⟨w, hwX, rfl⟩⟩
    rw [mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc] at hz_ball
    have hw_ball : w ∈ closedBall x (ν * (R / c)) := by
      rw [mem_closedBall, dist_eq_norm]
      have h1 : c * ‖w - x‖ ≤ ν * R := by simpa [norm_sub_rev] using hz_ball
      have h2 : ‖w - x‖ ≤ ν * R / c := (le_div_iff₀' hc).mpr h1
      simpa [mul_div_assoc] using h2
    exact Set.eq_empty_iff_forall_notMem.mp hx_disj w ⟨hw_ball, hwX⟩

/-- Line-porosity commutes with positive scalar dilations. -/
theorem porousOnLines_smul {ν α₀ α₁ c : ℝ} (hc : 0 < c) {X : Set ℝᵈ}
    (hX : PorousOnLines ν α₀ α₁ X) :
    PorousOnLines ν (c * α₀) (c * α₁) (c • X) := by
  intro R hR y₁ y₂ hdist
  have hR' : R / c ∈ Set.Ioo α₀ α₁ :=
    ⟨(lt_div_iff₀ hc).mpr (by linarith [hR.1]), (div_lt_iff₀ hc).mpr (by linarith [hR.2])⟩
  have hdist' : dist (c⁻¹ • y₁) (c⁻¹ • y₂) = R / c := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc),
      ← dist_eq_norm, hdist, inv_mul_eq_div]
  obtain ⟨x, hx_seg, hx_disj⟩ := hX (R / c) hR' (c⁻¹ • y₁) (c⁻¹ • y₂) hdist'
  refine ⟨c • x, ?_, ?_⟩
  · rcases hx_seg with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [smul_add, smul_comm c a, smul_comm c b, smul_inv_smul₀ hc.ne', smul_inv_smul₀ hc.ne']
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz_ball, ⟨w, hwX, rfl⟩⟩
    rw [mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc] at hz_ball
    have hw_ball : w ∈ closedBall x (ν * (R / c)) := by
      rw [mem_closedBall, dist_eq_norm]
      have h1 : c * ‖w - x‖ ≤ ν * R := by simpa [norm_sub_rev] using hz_ball
      have h2 : ‖w - x‖ ≤ ν * R / c := (le_div_iff₀' hc).mpr h1
      simpa [mul_div_assoc] using h2
    exact Set.eq_empty_iff_forall_notMem.mp hx_disj w ⟨hw_ball, hwX⟩

/-- Scaling the cube `[-h⁻¹, h⁻¹]^d` by `h > 0` yields `[-1, 1]^d`. -/
theorem smul_cube_inv {h : ℝ} (hh : 0 < h) :
    h • (cube (-h⁻¹) h⁻¹ : Set ℝᵈ) = cube (-1) 1 := by
  ext z
  simp only [Set.mem_smul_set, cube, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
  constructor
  · rintro ⟨w, hw, rfl⟩ i
    have hwi := hw i
    change -1 ≤ h * w i ∧ h * w i ≤ 1
    constructor
    · calc -1 = h * (-h⁻¹) := by field_simp [hh.ne']
        _ ≤ h * w i := mul_le_mul_of_nonneg_left hwi.1 hh.le
    · calc h * w i ≤ h * h⁻¹ := mul_le_mul_of_nonneg_left hwi.2 hh.le
        _ = 1 := mul_inv_cancel₀ hh.ne'
  · intro hz
    refine ⟨h⁻¹ • z, fun i ↦ ?_, smul_inv_smul₀ hh.ne' z⟩
    have hzi := hz i
    change -h⁻¹ ≤ h⁻¹ * z i ∧ h⁻¹ * z i ≤ h⁻¹
    constructor
    · calc -h⁻¹ = h⁻¹ * (-1) := by ring
        _ ≤ h⁻¹ * z i := mul_le_mul_of_nonneg_left hzi.1 (inv_nonneg.mpr hh.le)
    · calc h⁻¹ * z i ≤ h⁻¹ * 1 := mul_le_mul_of_nonneg_left hzi.2 (inv_nonneg.mpr hh.le)
        _ = h⁻¹ := mul_one _

/-! ### 2. `M`-adic cube measure decay for ball-porous sets -/

/-- Closed axis-aligned box `∏ i, [a i, a i + s]` in `ℝᵈ`. -/
noncomputable def box (a : Fin d → ℝ) (s : ℝ) : Set ℝᵈ :=
  EuclideanSpace.equiv (Fin d) ℝ ⁻¹' Set.univ.pi fun i ↦ Set.Icc (a i) (a i + s)

lemma volume_box_eq (a : Fin d → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    volume (box a s) = ENNReal.ofReal (s ^ d) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hmeas : MeasurableSet (Set.univ.pi fun i : Fin d ↦ Set.Icc (a i) (a i + s)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hpre : box a s =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun i : Fin d ↦ Set.Icc (a i) (a i + s)) := rfl
  rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hs]

lemma cube_eq_box (a b : ℝ) :
    (cube a b : Set ℝᵈ) = box (fun _ ↦ a) (b - a) := by
  ext z
  simp [cube, box]

lemma volume_cube_eq {a b : ℝ} (hab : a ≤ b) :
    volume (cube a b : Set ℝᵈ) = ENNReal.ofReal ((b - a) ^ d) := by
  rw [cube_eq_box, volume_box_eq _ (sub_nonneg.mpr hab)]

/-- Each `M`-adic refinement step drops at least one of the `M^d` subcubes of a box whenever the
ball-porosity scale covers `s / 2` and `√d / M ≤ ν / 2`. -/
theorem volume_porousOnBalls_box_decay {ν h : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hMν : Real.sqrt d / (M : ℝ) ≤ ν / 2) {X : Set ℝᵈ} (hX : PorousOnBalls ν h 1 X) :
    ∀ (t : ℕ) (a : Fin d → ℝ) (s : ℝ), 0 < s → s ≤ 1 →
      2 * h * (M : ℝ) ^ t < (M : ℝ) * s →
      volume (X ∩ box a s) ≤
        ENNReal.ofReal ((((M : ℝ) ^ d - 1) / (M : ℝ) ^ d) ^ t * s ^ d) := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hMd_pos : (0 : ℝ) < (M : ℝ) ^ d := by positivity
  intro t
  induction t with
  | zero =>
    intro a s hs _ _
    simp only [pow_zero, one_mul]
    calc volume (X ∩ box a s) ≤ volume (box a s) := measure_mono Set.inter_subset_right
      _ = ENNReal.ofReal (s ^ d) := volume_box_eq a hs.le
  | succ t ih =>
    intro a s hs hs1 hscale
    have hMpow_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ t := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ M))
    have h2h_lt_s : 2 * h < s := by
      have h1 : 2 * h * (M : ℝ) ^ t * (M : ℝ) < (M : ℝ) * s := by
        simpa [pow_succ, mul_assoc] using hscale
      have h2 : 2 * h * (M : ℝ) ^ t < s := by nlinarith
      by_cases hh : 0 ≤ h
      · nlinarith
      · linarith
    have hR_mem : s / 2 ∈ Set.Ioo h 1 := ⟨by linarith, by linarith⟩
    let y : ℝᵈ := (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ a i + s / 2)
    obtain ⟨x, hx_ball, hx_disj⟩ := hX y (s / 2) hR_mem
    have hx_coord : ∀ i : Fin d, a i ≤ x i ∧ x i ≤ a i + s := by
      intro i
      have hdist_i : |x i - (a i + s / 2)| ≤ s / 4 := by
        have h1 : |x i - y i| ≤ ‖x - y‖ := by
          simpa using PiLp.norm_apply_le (x - y) i
        have h2 : ‖x - y‖ ≤ s / 2 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hx_ball
        have hyi : y i = a i + s / 2 := rfl
        rw [hyi] at h1
        linarith
      rw [abs_le] at hdist_i
      constructor <;> linarith
    let s' : ℝ := s / M
    have hs'_pos : 0 < s' := div_pos hs hMpos
    let childA : (Fin d → Fin M) → (Fin d → ℝ) := fun k i ↦ a i + (k i : ℝ) * s'
    -- Pick the subcube containing `x`.
    have hpick : ∀ i : Fin d, ∃ ki : Fin M,
        a i + (ki : ℝ) * s' ≤ x i ∧ x i ≤ a i + ((ki : ℝ) + 1) * s' := by
      intro i
      let m : ℕ := min (M - 1) ⌊(x i - a i) / s'⌋₊
      have hm_lt : m < M := by omega
      refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
      · have hle : (m : ℝ) ≤ (x i - a i) / s' := by
          have h1 : (m : ℝ) ≤ (⌊(x i - a i) / s'⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
          exact h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr (hx_coord i).1) hs'_pos.le))
        have := (le_div_iff₀ hs'_pos).mp hle
        linarith
      · by_cases hcase : ⌊(x i - a i) / s'⌋₊ ≤ M - 1
        · have hm_eq : m = ⌊(x i - a i) / s'⌋₊ := min_eq_right hcase
          have hlt : (x i - a i) / s' < (m : ℝ) + 1 := by
            rw [hm_eq]; exact Nat.lt_floor_add_one _
          have := (div_lt_iff₀ hs'_pos).mp hlt
          linarith
        · have hm_eq : m = M - 1 := min_eq_left (by omega)
          have hM1 : ((m : ℝ) + 1) * s' = s := by
            rw [hm_eq]
            have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; ring
            rw [hcast]
            exact mul_div_cancel₀ s hMpos.ne'
          linarith [(hx_coord i).2]
    choose kstar hkstar using hpick
    have hkstar_disj : X ∩ box (childA kstar) s' = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hzX, hzbox⟩
      have hz_ball : z ∈ closedBall x (ν * (s / 2)) := by
        rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
        have hsum_le : ∑ i : Fin d, ‖z i - x i‖ ^ 2 ≤ (d : ℝ) * s' ^ 2 := by
          calc ∑ i : Fin d, ‖z i - x i‖ ^ 2
              ≤ ∑ _i : Fin d, s' ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hzi : a i + (kstar i : ℝ) * s' ≤ z i ∧
                    z i ≤ a i + (kstar i : ℝ) * s' + s' := hzbox i (Set.mem_univ i)
                have hxi := hkstar i
                have habs : |z i - x i| ≤ s' := abs_le.mpr ⟨by linarith, by linarith⟩
                rw [Real.norm_eq_abs]
                nlinarith [abs_nonneg (z i - x i)]
            _ = (d : ℝ) * s' ^ 2 := by simp
        calc Real.sqrt (∑ i : Fin d, ‖z i - x i‖ ^ 2)
            ≤ Real.sqrt ((d : ℝ) * s' ^ 2) := Real.sqrt_le_sqrt hsum_le
          _ = Real.sqrt d * s' := by
              rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hs'_pos.le]
          _ = (Real.sqrt d / (M : ℝ)) * s := by simp only [s']; ring
          _ ≤ (ν / 2) * s := mul_le_mul_of_nonneg_right hMν hs.le
          _ = ν * (s / 2) := by ring
      exact Set.eq_empty_iff_forall_notMem.mp hx_disj z ⟨hz_ball, hzX⟩
    have hcover : X ∩ box a s ⊆
        ⋃ k ∈ (Finset.univ : Finset (Fin d → Fin M)).erase kstar, X ∩ box (childA k) s' := by
      intro z ⟨hzX, hzbox⟩
      have hchild : ∀ i : Fin d, ∃ ki : Fin M,
          a i + (ki : ℝ) * s' ≤ z i ∧ z i ≤ a i + (ki : ℝ) * s' + s' := by
        intro i
        have hzi : a i ≤ z i ∧ z i ≤ a i + s := hzbox i (Set.mem_univ i)
        let m : ℕ := min (M - 1) ⌊(z i - a i) / s'⌋₊
        have hm_lt : m < M := by omega
        refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
        · have hle : (m : ℝ) ≤ (z i - a i) / s' :=
            (show (m : ℝ) ≤ (⌊(z i - a i) / s'⌋₊ : ℝ) by exact_mod_cast Nat.min_le_right _ _).trans
              (Nat.floor_le (div_nonneg (sub_nonneg.mpr hzi.1) hs'_pos.le))
          have := (le_div_iff₀ hs'_pos).mp hle
          linarith
        · by_cases hcase : ⌊(z i - a i) / s'⌋₊ ≤ M - 1
          · have hm_eq : m = ⌊(z i - a i) / s'⌋₊ := min_eq_right hcase
            have hlt : (z i - a i) / s' < (m : ℝ) + 1 := by
              rw [hm_eq]; exact Nat.lt_floor_add_one _
            have := (div_lt_iff₀ hs'_pos).mp hlt
            linarith
          · have hm_eq : m = M - 1 := min_eq_left (by omega)
            have hM1 : ((m : ℝ) + 1) * s' = s := by
              rw [hm_eq]
              have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
                rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; ring
              rw [hcast]
              exact mul_div_cancel₀ s hMpos.ne'
            linarith [hzi.2]
      choose k hk using hchild
      have hz_in : z ∈ X ∩ box (childA k) s' := ⟨hzX, fun i _ ↦ hk i⟩
      have hkne : k ≠ kstar := by
        intro heq
        rw [heq] at hz_in
        exact Set.eq_empty_iff_forall_notMem.mp hkstar_disj z hz_in
      exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ k⟩) hz_in
    have hscale' : 2 * h * (M : ℝ) ^ t < (M : ℝ) * s' := by
      have hMs' : (M : ℝ) * s' = s := mul_div_cancel₀ s hMpos.ne'
      rw [hMs']
      have h1 : 2 * h * (M : ℝ) ^ t * (M : ℝ) < (M : ℝ) * s := by
        simpa [pow_succ, mul_assoc] using hscale
      nlinarith
    have hs'_le1 : s' ≤ 1 := by
      calc s' = s / M := rfl
        _ ≤ 1 / 1 := div_le_div₀ zero_le_one hs1 zero_lt_one (by exact_mod_cast (by omega : 1 ≤ M))
        _ = 1 := div_one 1
    have hcard_erase : ((Finset.univ : Finset (Fin d → Fin M)).erase kstar).card = M ^ d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ kstar), Finset.card_univ, Fintype.card_pi]
      simp
    calc volume (X ∩ box a s)
        ≤ volume (⋃ k ∈ (Finset.univ : Finset (Fin d → Fin M)).erase kstar,
            X ∩ box (childA k) s') := measure_mono hcover
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin d → Fin M)).erase kstar,
            volume (X ∩ box (childA k) s') := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin d → Fin M)).erase kstar,
            ENNReal.ofReal ((((M : ℝ) ^ d - 1) / (M : ℝ) ^ d) ^ t * s' ^ d) :=
          Finset.sum_le_sum fun k _ ↦ ih (childA k) s' hs'_pos hs'_le1 hscale'
      _ = ((M ^ d - 1 : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal ((((M : ℝ) ^ d - 1) / (M : ℝ) ^ d) ^ t * s' ^ d) := by
          rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
      _ = ENNReal.ofReal ((((M : ℝ) ^ d - 1) / (M : ℝ) ^ d) ^ (t + 1) * s ^ d) := by
          have hnat : ((M ^ d - 1 : ℕ) : ℝ) = (M : ℝ) ^ d - 1 := by
            rw [Nat.cast_sub (Nat.one_le_pow d M (by omega)), Nat.cast_pow, Nat.cast_one]
          rw [← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hnat]
          congr 1
          simp only [s', pow_succ, div_pow]
          field_simp [hMd_pos.ne']

/-- **Power-law measure decay of ball-porous sets**: for every dimension `d ≥ 1` and porosity
`ν > 0`, there exist explicit constants `γ > 0` and `C > 0` such that every `ν`-ball-porous set
`X ⊆ [-1, 1]^d` from scales `h` to `1` (`0 < h < 1/4`) satisfies `volume X ≤ C * h ^ γ`. -/
theorem volume_porousOnBalls_le_power (hd : 1 ≤ d) {ν : ℝ} (hν : 0 < ν) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ (h : ℝ) (X : Set ℝᵈ),
      h ∈ Set.Ioo 0 (1 / 4) → X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
      volume X ≤ ENNReal.ofReal (C * h ^ γ) := by
  let M : ℕ := max 2 (Nat.ceil (2 * Real.sqrt d / ν))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < M := by positivity
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hMν : Real.sqrt d / (M : ℝ) ≤ ν / 2 := by
    have hceil : 2 * Real.sqrt d / ν ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    rw [div_le_div_iff₀ hMpos zero_lt_two]
    have := (div_le_iff₀ hν).mp hceil
    linarith
  have hMd_gt1 : (1 : ℝ) < (M : ℝ) ^ d := one_lt_pow₀ hM1 (by omega)
  let ρ : ℝ := ((M : ℝ) ^ d - 1) / (M : ℝ) ^ d
  have hρ_pos : 0 < ρ := div_pos (by linarith) (by positivity)
  have hρ_lt1 : ρ < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt1
  let γ : ℝ := -Real.log ρ / Real.log (M : ℝ)
  have hγ_pos : 0 < γ := div_pos (neg_pos.mpr hlogρ_neg) hlogM_pos
  let C : ℝ := (2 : ℝ) ^ d * (4 * (M : ℝ)) ^ γ
  have hC_pos : 0 < C := by positivity
  refine ⟨γ, C, hγ_pos, hC_pos, fun h X hh hXsub hXpor ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have h4h_lt1 : 4 * h < 1 := by linarith [hh.2]
  let t : ℕ := ⌊Real.log (1 / (4 * h)) / Real.log (M : ℝ)⌋₊
  have hlog_pos : 0 < Real.log (1 / (4 * h)) / Real.log (M : ℝ) :=
    div_pos (Real.log_pos (by rw [one_lt_div (by positivity)]; exact h4h_lt1)) hlogM_pos
  have hMt_le : (M : ℝ) ^ t ≤ 1 / (4 * h) := by
    have h1 : (t : ℝ) ≤ Real.log (1 / (4 * h)) / Real.log (M : ℝ) := Nat.floor_le hlog_pos.le
    have h2 : (t : ℝ) * Real.log (M : ℝ) ≤ Real.log (1 / (4 * h)) :=
      (le_div_iff₀ hlogM_pos).mp h1
    have h3 : Real.log ((M : ℝ) ^ t) ≤ Real.log (1 / (4 * h)) := by
      rwa [Real.log_pow]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h3
  have hMt_gt : 1 / (4 * h) < (M : ℝ) ^ (t + 1) := by
    have h1 : Real.log (1 / (4 * h)) / Real.log (M : ℝ) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : Real.log (1 / (4 * h)) < ((t + 1 : ℕ) : ℝ) * Real.log (M : ℝ) := by
      have := (div_lt_iff₀ hlogM_pos).mp h1
      simpa [Nat.cast_add, Nat.cast_one] using this
    have h3 : Real.log (1 / (4 * h)) < Real.log ((M : ℝ) ^ (t + 1)) := by
      rwa [Real.log_pow]
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp h3
  have hscale : 2 * h * (M : ℝ) ^ t < (M : ℝ) * 1 := by
    have h1 : 2 * h * (M : ℝ) ^ t ≤ 2 * h * (1 / (4 * h)) :=
      mul_le_mul_of_nonneg_left hMt_le (by positivity)
    have h2 : 2 * h * (1 / (4 * h)) = 1 / 2 := by field_simp [hh_pos.ne']; ring
    linarith
  -- Cover `[-1, 1]^d` by `2^d` unit boxes `box (quadA b) 1`.
  let quadA : (Fin d → Bool) → (Fin d → ℝ) := fun b i ↦ if b i then 0 else -1
  have hcover : X ⊆ ⋃ b ∈ (Finset.univ : Finset (Fin d → Bool)), X ∩ box (quadA b) 1 := by
    intro z hzX
    have hz := hXsub hzX
    let b : Fin d → Bool := fun i ↦ decide (0 ≤ z i)
    refine Set.mem_biUnion (Finset.mem_univ b) ⟨hzX, fun i _ ↦ ?_⟩
    have hzi : -1 ≤ z i ∧ z i ≤ 1 := hz i (Set.mem_univ i)
    by_cases h0 : 0 ≤ z i
    · have hqi : quadA b i = 0 := by simp [quadA, b, h0]
      change quadA b i ≤ z i ∧ z i ≤ quadA b i + 1
      rw [hqi, zero_add]
      exact ⟨h0, hzi.2⟩
    · have hqi : quadA b i = -1 := by simp [quadA, b, h0]
      change quadA b i ≤ z i ∧ z i ≤ quadA b i + 1
      rw [hqi, neg_add_cancel]
      exact ⟨hzi.1, le_of_not_ge h0⟩
  have hρ_rpow : ρ ^ t ≤ (4 * (M : ℝ)) ^ γ * h ^ γ := by
    have h1 : (1 / (4 * (M : ℝ) * h)) < (M : ℝ) ^ t := by
      rw [div_lt_iff₀ (by positivity)]
      have hMt' : 1 < (M : ℝ) ^ (t + 1) * (4 * h) := (div_lt_iff₀ (by positivity)).mp hMt_gt
      rw [pow_succ] at hMt'
      linarith
    have h2 : Real.log ρ = -γ * Real.log (M : ℝ) := by
      unfold γ; field_simp [hlogM_pos.ne']
    have hρ_eq : ρ ^ t = ((M : ℝ) ^ t) ^ (-γ) := by
      rw [← Real.rpow_natCast ρ t, ← Real.rpow_natCast (M : ℝ) t,
        ← Real.rpow_mul hMpos.le, Real.rpow_def_of_pos hρ_pos, Real.rpow_def_of_pos hMpos, h2]
      congr 1; ring
    have h3 : ((M : ℝ) ^ t) ^ (-γ) ≤ (1 / (4 * (M : ℝ) * h)) ^ (-γ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) γ)
        (Real.rpow_le_rpow (by positivity) h1.le hγ_pos.le)
    have h4 : (1 / (4 * (M : ℝ) * h)) ^ (-γ) = (4 * (M : ℝ)) ^ γ * h ^ γ := by
      rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        Real.mul_rpow (by positivity) hh_pos.le]
    linarith
  have hcard_bool : (Finset.univ : Finset (Fin d → Bool)).card = 2 ^ d := by simp
  calc volume X
      ≤ volume (⋃ b ∈ (Finset.univ : Finset (Fin d → Bool)), X ∩ box (quadA b) 1) :=
        measure_mono hcover
    _ ≤ ∑ b ∈ (Finset.univ : Finset (Fin d → Bool)), volume (X ∩ box (quadA b) 1) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _b ∈ (Finset.univ : Finset (Fin d → Bool)),
          ENNReal.ofReal (ρ ^ t * (1 : ℝ) ^ d) :=
        Finset.sum_le_sum fun b _ ↦
          volume_porousOnBalls_box_decay hM2 hMν hXpor t (quadA b) 1 zero_lt_one le_rfl hscale
    _ = ((2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ρ ^ t) := by
        rw [Finset.sum_const, hcard_bool, nsmul_eq_mul, one_pow, mul_one]
    _ = ENNReal.ofReal ((2 : ℝ) ^ d * ρ ^ t) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
          Nat.cast_ofNat]
    _ ≤ ENNReal.ofReal (C * h ^ γ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_left hρ_rpow (show (0 : ℝ) ≤ (2 : ℝ) ^ d by positivity)
        simpa [C, mul_assoc] using this

/-! ### 3. Plancherel / $L^1$–$L^\infty$ base Fractal Uncertainty Principle -/

/-- If `f ∈ L²(ℝᵈ)` has `𝓕 f` integrable, then `f` agrees almost everywhere with the classical
inverse Fourier integral `𝓕⁻ ((𝓕 f : Lp ℂ 2) : ℝᵈ → ℂ)`. -/
theorem ae_eq_fourierInv_of_integrable_fourier (f : Lp ℂ 2 (volume : Measure ℝᵈ))
    (hFint : Integrable ((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) volume) :
    (f : ℝᵈ → ℂ) =ᵐ[volume] 𝓕⁻ ((𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) := by
  let Fhat : ℝᵈ → ℂ := (𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ))
  let FhatL1 : Lp ℂ 1 (volume : Measure ℝᵈ) := (memLp_one_iff_integrable.mpr hFint).toLp Fhat
  let h : ℝᵈ → ℂ := 𝓕⁻ Fhat
  have hh_cont : Continuous h := by
    have heq : (Real.Lp.fourierTransformInv FhatL1 : ℝᵈ → ℂ) = h :=
      Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hFint)
    rw [← heq]
    exact (Real.Lp.fourierTransformInv FhatL1).continuous
  have hf_loc : LocallyIntegrable (f : ℝᵈ → ℂ) volume :=
    (Lp.memLp f).locallyIntegrable one_le_two
  have hh_loc : LocallyIntegrable h volume := hh_cont.locallyIntegrable
  suffices hzero : ((f : ℝᵈ → ℂ) - h) =ᵐ[volume] 0 by
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp hx
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf_loc.sub hh_loc) fun g hg_sm hg_cpt ↦ ?_
  have hgC_cpt : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
  have hgC_sm : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg_sm
  let φ : 𝓢(ℝᵈ, ℂ) := hgC_cpt.toSchwartzMap hgC_sm
  have h1 : ∫ x, g x • (f : ℝᵈ → ℂ) x =
      (Lp.toTemperedDistributionCLM ℂ volume 2 f) φ := by
    simp [φ, Lp.toTemperedDistribution_apply]
  have h2 : (Lp.toTemperedDistributionCLM ℂ volume 2 f) φ =
      ∫ ξ, (𝓕⁻ φ ξ) • Fhat ξ := by
    have hinv : f = 𝓕⁻ (𝓕 f) := (fourierInv_fourier_eq f).symm
    conv_lhs => rw [hinv]
    rw [Lp.toTemperedDistributionCLM_apply, ← Lp.fourierInv_toTemperedDistribution_eq (𝓕 f),
      TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
  have h3 : ∫ ξ, (𝓕⁻ φ ξ) • Fhat ξ = ∫ x, (φ x) • h x := by
    have hφ_int : Integrable (φ : ℝᵈ → ℂ) volume := φ.integrable
    have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := -(innerₗ ℝᵈ)) (e := Real.fourierChar) (μ := volume) (ν := volume)
      Real.continuous_fourierChar continuous_inner.neg hφ_int hFint
    have hL : ∀ (u : ℝᵈ → ℂ) (w : ℝᵈ),
        VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ ℝᵈ)) u w = 𝓕⁻ u w := by
      intro u w
      rw [Real.fourierInv_eq]
      unfold VectorFourier.fourierIntegral
      simp [innerₗ_apply_apply]
    have hLflip : ∀ (u : ℝᵈ → ℂ) (w : ℝᵈ),
        VectorFourier.fourierIntegral Real.fourierChar volume (-(innerₗ ℝᵈ)).flip u w =
          𝓕⁻ u w := by
      intro u w
      rw [Real.fourierInv_eq]
      unfold VectorFourier.fourierIntegral
      simp [innerₗ_apply_apply, real_inner_comm]
    have hphi_eq : ∀ ξ, (𝓕⁻ φ ξ) = 𝓕⁻ (φ : ℝᵈ → ℂ) ξ := fun ξ ↦
      congrFun (SchwartzMap.fourierInv_coe φ) ξ
    simpa only [hL, hLflip, hphi_eq, h] using hswap
  have h4 : ∫ x, (φ x) • h x = ∫ x, g x • h x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change (g x : ℂ) * h x = (g x : ℝ) • h x
    rw [Complex.real_smul]
  have hfg_int : Integrable (fun x ↦ g x • (f : ℝᵈ → ℂ) x) volume :=
    ((φ.memLp 2 volume).integrable_mul (Lp.memLp f)).congr
      (Filter.Eventually.of_forall fun x ↦ by
        change (g x : ℂ) * (f : ℝᵈ → ℂ) x = g x • (f : ℝᵈ → ℂ) x
        rw [Complex.real_smul])
  have hhg_int : Integrable (fun x ↦ g x • h x) volume :=
    (hg_sm.continuous.smul hh_cont).integrable_of_hasCompactSupport hg_cpt.smul_right
  have hsub_eq : ∫ x, g x • ((f : ℝᵈ → ℂ) x - h x) =
      (∫ x, g x • (f : ℝᵈ → ℂ) x) - ∫ x, g x • h x := by
    simp_rw [smul_sub]
    exact integral_sub hfg_int hhg_int
  change ∫ x, g x • ((f : ℝᵈ → ℂ) x - h x) = 0
  rw [hsub_eq, h1, h2, h3, h4, sub_self]

/-- **Base Plancherel Fractal Uncertainty Principle**: if `X, Y ⊆ ℝᵈ` are measurable sets of finite
Lebesgue measure and `f ∈ L²(ℝᵈ)` has `𝓕 f = 0` a.e. outside `Y`, then
`‖1_X f‖₂ ≤ √(volume(X) * volume(Y)) * ‖f‖₂`. -/
theorem fup_plancherel_base {X Y : Set ℝᵈ} (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (hXfin : volume X ≠ ⊤) (hYfin : volume Y ≠ ⊤)
    (f : Lp ℂ 2 (volume : Measure ℝᵈ))
    (hsupp : (𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) =ᵐ[volume.restrict Yᶜ] 0) :
    (eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume).toReal ≤
      Real.sqrt ((volume X).toReal * (volume Y).toReal) * ‖f‖ := by
  let Fhat : ℝᵈ → ℂ := (𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ))
  have hF_ae_ind : Fhat =ᵐ[volume] Y.indicator Fhat := by
    have hcompl : ∀ᵐ ξ ∂volume, ξ ∈ Yᶜ → Fhat ξ = 0 :=
      (ae_restrict_iff' hY.compl).mp hsupp
    filter_upwards [hcompl] with ξ hξ
    by_cases hmem : ξ ∈ Y
    · simp [hmem]
    · simp [hmem, hξ hmem]
  have hF_mem2 : MemLp Fhat 2 volume := Lp.memLp (𝓕 f)
  have hF_int_Y : IntegrableOn Fhat Y volume := by
    have h2 : MemLp Fhat 2 (volume.restrict Y) := hF_mem2.restrict Y
    have _ : IsFiniteMeasure (volume.restrict Y) := ⟨by simpa using hYfin.lt_top⟩
    exact memLp_one_iff_integrable.mp (h2.mono_exponent one_le_two)
  have hF_int : Integrable Fhat volume := by
    rw [integrable_congr hF_ae_ind]
    exact (integrable_indicator_iff hY).mpr hF_int_Y
  -- Cauchy–Schwarz on `Y`: `∫ ‖Fhat‖ ≤ √(volume Y) * ‖𝓕 f‖₂ = √(volume Y) * ‖f‖₂`.
  have hL1_le : ∫ ξ, ‖Fhat ξ‖ ≤ Real.sqrt (volume Y).toReal * ‖f‖ := by
    have h1 : ∫ ξ, ‖Fhat ξ‖ = ∫ ξ in Y, ‖Fhat ξ‖ := by
      calc ∫ ξ, ‖Fhat ξ‖ = ∫ ξ, ‖Y.indicator Fhat ξ‖ :=
            integral_congr_ae (hF_ae_ind.mono fun _ hx ↦ congrArg norm hx)
        _ = ∫ ξ, Y.indicator (fun z ↦ ‖Fhat z‖) ξ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
            by_cases hz : z ∈ Y <;> simp [hz]
        _ = ∫ ξ in Y, ‖Fhat ξ‖ := integral_indicator hY
    rw [h1]
    have _ : IsFiniteMeasure (volume.restrict Y) := ⟨by simpa using hYfin.lt_top⟩
    have hcs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := volume.restrict Y) (f := Fhat) (p := 1) (q := 2) one_le_two
      hF_mem2.aestronglyMeasurable.restrict
    have h1eq : (eLpNorm Fhat 1 (volume.restrict Y)).toReal = ∫ ξ in Y, ‖Fhat ξ‖ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hF_int_Y.aestronglyMeasurable]
      exact (integral_norm_eq_lintegral_eNorm hF_int_Y.aestronglyMeasurable).symm
    have h2le : eLpNorm Fhat 2 (volume.restrict Y) ≤ eLpNorm Fhat 2 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    have h2_eq : (eLpNorm Fhat 2 volume).toReal = ‖f‖ := by
      have := Lp.norm_def (𝓕 f)
      rw [← Lp.norm_fourier_eq f, this]
    have hmeas_univ : (volume.restrict Y Set.univ) = volume Y := by simp
    rw [hmeas_univ] at hcs
    have hexp : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    rw [hexp] at hcs
    have hrhs_ne : eLpNorm Fhat 2 volume * (volume Y) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top hF_mem2.eLpNorm_lt_top.ne
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hYfin)
    have hcs_le : eLpNorm Fhat 1 (volume.restrict Y) ≤
        eLpNorm Fhat 2 volume * (volume Y) ^ (1 / 2 : ℝ) :=
      hcs.trans (by gcongr)
    have hreal := ENNReal.toReal_mono hrhs_ne hcs_le
    rw [h1eq, ENNReal.toReal_mul, h2_eq, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
      mul_comm] at hreal
    exact hreal
  -- Pointwise a.e. bound `‖f x‖ ≤ ∫ ‖Fhat‖`.
  have hf_ae : (f : ℝᵈ → ℂ) =ᵐ[volume] 𝓕⁻ Fhat :=
    ae_eq_fourierInv_of_integrable_fourier f hF_int
  have hM_nn : 0 ≤ Real.sqrt (volume Y).toReal * ‖f‖ := by positivity
  have hf_pt : ∀ᵐ x ∂volume, ‖X.indicator (f : ℝᵈ → ℂ) x‖ ≤
      ‖X.indicator (fun _ : ℝᵈ ↦ Real.sqrt (volume Y).toReal * ‖f‖) x‖ := by
    filter_upwards [hf_ae] with x hx
    by_cases hxX : x ∈ X
    · simp only [Set.indicator_of_mem hxX, hx, Real.norm_of_nonneg hM_nn]
      have hinv_le : ‖𝓕⁻ Fhat x‖ ≤ ∫ ξ, ‖Fhat ξ‖ := by
        rw [Real.fourierInv_eq]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        simp [Circle.norm_smul]
      exact hinv_le.trans hL1_le
    · simp [hxX]
  -- Integrate the indicator bound in `L²`.
  have heLp_le : eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume ≤
      eLpNorm (X.indicator (fun _ : ℝᵈ ↦ Real.sqrt (volume Y).toReal * ‖f‖)) 2 volume :=
    eLpNorm_mono_ae ((Lp.aestronglyMeasurable f).indicator hX) hf_pt
  have hconst_eLp :
      eLpNorm (X.indicator (fun _ : ℝᵈ ↦ Real.sqrt (volume Y).toReal * ‖f‖)) 2 volume =
        ENNReal.ofReal (Real.sqrt (volume Y).toReal * ‖f‖) * (volume X) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_indicator_const hX.nullMeasurableSet (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top]
    simp [Real.eNorm_eq_ofReal hM_nn]
  rw [hconst_eLp] at heLp_le
  have hrhs_ne : ENNReal.ofReal (Real.sqrt (volume Y).toReal * ‖f‖) *
      (volume X) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hXfin)
  have hreal := ENNReal.toReal_mono hrhs_ne heLp_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn, ← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow] at hreal
  calc (eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume).toReal
      ≤ Real.sqrt (volume Y).toReal * ‖f‖ * Real.sqrt (volume X).toReal := hreal
    _ = (Real.sqrt (volume X).toReal * Real.sqrt (volume Y).toReal) * ‖f‖ := by ring
    _ = Real.sqrt ((volume X).toReal * (volume Y).toReal) * ‖f‖ := by
        rw [Real.sqrt_mul ENNReal.toReal_nonneg]

/-! ### 4. Porosity-enhanced base FUP bound -/

/-- **Porosity-enhanced Fractal Uncertainty Principle**: combining `volume_porousOnBalls_le_power`
on `X ⊆ [-1, 1]^d` and on the rescaled set `h • Y ⊆ [-1, 1]^d` with `fup_plancherel_base` yields
explicit constants `γ > 0` and `C > 0` (depending only on `d` and `ν`) such that for every
`h ∈ (0, 1/4)`, measurable `ν`-ball-porous `X ⊆ [-1, 1]^d` and `ν`-line-porous
`Y ⊆ [-h⁻¹, h⁻¹]^d`, and every `f ∈ L²(ℝᵈ)` with `𝓕 f = 0` a.e. outside `Y`,
`‖1_X f‖₂ ≤ C * h ^ (γ - d / 2) * ‖f‖₂`. -/
theorem fup_porous_volume_bound (hd : 1 ≤ d) {ν : ℝ} (hν : 0 < ν) :
    ∃ γ C : ℝ, 0 < γ ∧ 0 < C ∧ ∀ (h : ℝ) (X Y : Set ℝᵈ)
      (_hX : MeasurableSet X) (_hY : MeasurableSet Y), h ∈ Set.Ioo 0 (1 / 4) →
      X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X → Y ⊆ cube (-h⁻¹) h⁻¹ →
      PorousOnLines ν 1 h⁻¹ Y → ∀ (f : Lp ℂ 2 (volume : Measure ℝᵈ)),
      (𝓕 f : Lp ℂ 2 (volume : Measure ℝᵈ)) =ᵐ[volume.restrict Yᶜ] 0 →
      (eLpNorm (X.indicator (f : ℝᵈ → ℂ)) 2 volume).toReal ≤
        C * h ^ (γ - (d : ℝ) / 2) * ‖f‖ := by
  obtain ⟨γ, C, hγ, hC, hdecay⟩ := volume_porousOnBalls_le_power (d := d) hd hν
  refine ⟨γ, C, hγ, hC, fun h X Y hX hY hh hXsub hXpor hYsub hYpor f hsupp ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hXvol : volume X ≤ ENNReal.ofReal (C * h ^ γ) := hdecay h X hh hXsub hXpor
  have hYscaled_sub : h • Y ⊆ cube (-1) 1 := by
    rw [← smul_cube_inv hh_pos]
    exact Set.smul_set_mono hYsub
  have hYscaled_lines : PorousOnLines ν h 1 (h • Y) := by
    have h1 := porousOnLines_smul hh_pos hYpor
    simpa [mul_one, mul_inv_cancel₀ hh_pos.ne'] using h1
  have hYscaled_balls : PorousOnBalls ν h 1 (h • Y) :=
    porousOnBalls_of_porousOnLines hd hh_pos.le hYscaled_lines
  have hYscaled_vol : volume (h • Y) ≤ ENNReal.ofReal (C * h ^ γ) :=
    hdecay h (h • Y) hh hYscaled_sub hYscaled_balls
  have hYvol : volume Y ≤ ENNReal.ofReal (C * h ^ (γ - (d : ℝ))) := by
    have hsmul : volume (h • Y) = ENNReal.ofReal (h ^ d) * volume Y := by
      have := Measure.addHaar_smul_of_nonneg (μ := (volume : Measure ℝᵈ)) hh_pos.le Y
      simpa [finrank_euclideanSpace_fin] using this
    have hhd_pos : 0 < h ^ d := pow_pos hh_pos d
    have hhd_ne0 : ENNReal.ofReal (h ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr hhd_pos).ne'
    have h1 : ENNReal.ofReal (h ^ d) * volume Y ≤ ENNReal.ofReal (C * h ^ γ) := by
      rwa [← hsmul]
    have h2 : volume Y ≤ (ENNReal.ofReal (h ^ d))⁻¹ * ENNReal.ofReal (C * h ^ γ) := by
      have : (ENNReal.ofReal (h ^ d))⁻¹ * (ENNReal.ofReal (h ^ d) * volume Y) ≤
          (ENNReal.ofReal (h ^ d))⁻¹ * ENNReal.ofReal (C * h ^ γ) := by gcongr
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hhd_ne0 ENNReal.ofReal_ne_top, one_mul] at this
    refine h2.trans_eq ?_
    rw [← ENNReal.ofReal_inv_of_pos hhd_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hhd_pos.le)]
    congr 1
    rw [Real.rpow_sub hh_pos, Real.rpow_natCast, div_eq_inv_mul]
    ring
  have hXfin : volume X ≠ ⊤ := (hXvol.trans_lt ENNReal.ofReal_lt_top).ne
  have hYfin : volume Y ≠ ⊤ := (hYvol.trans_lt ENNReal.ofReal_lt_top).ne
  have hbase := fup_plancherel_base hX hY hXfin hYfin f hsupp
  have hXr : (volume X).toReal ≤ C * h ^ γ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hXvol
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hYr : (volume Y).toReal ≤ C * h ^ (γ - (d : ℝ)) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hYvol
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hprod : (volume X).toReal * (volume Y).toReal ≤
      (C * h ^ (γ - (d : ℝ) / 2)) ^ 2 := by
    calc (volume X).toReal * (volume Y).toReal
        ≤ (C * h ^ γ) * (C * h ^ (γ - (d : ℝ))) :=
          mul_le_mul hXr hYr ENNReal.toReal_nonneg (by positivity)
      _ = C ^ 2 * (h ^ γ * h ^ (γ - (d : ℝ))) := by ring
      _ = C ^ 2 * h ^ (γ + (γ - (d : ℝ))) := by rw [← Real.rpow_add hh_pos]
      _ = C ^ 2 * h ^ ((γ - (d : ℝ) / 2) * 2) := by congr 2; ring
      _ = C ^ 2 * (h ^ (γ - (d : ℝ) / 2)) ^ 2 := by
          rw [Real.rpow_mul hh_pos.le, Real.rpow_two]
      _ = (C * h ^ (γ - (d : ℝ) / 2)) ^ 2 := by ring
  have hsqrt : Real.sqrt ((volume X).toReal * (volume Y).toReal) ≤ C * h ^ (γ - (d : ℝ) / 2) := by
    calc Real.sqrt ((volume X).toReal * (volume Y).toReal)
        ≤ Real.sqrt ((C * h ^ (γ - (d : ℝ) / 2)) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = C * h ^ (γ - (d : ℝ) / 2) := Real.sqrt_sq (by positivity)
  exact hbase.trans (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg f))

end MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
