/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LimitedApertureStability3D
public import MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality

/-!
# Mandache optimality for the nonlinear physical far-field map (3D)

This file proves Mandache-type optimality for the **actual nonlinear** Lippmann-Schwinger
far-field map `η ↦ A_η` of `NovikovHerglotzDensity3D.farFieldData`, not for its Born
linearisation. It closes the Born-only gap left by `LimitedApertureBornAndInstability3D`, whose
instability results cover only maps that read linearised cap data.

## Route

* **Covering (super-exponential coefficient decay).** For a passive contrast `η` with
  `‖η‖_∞ ≤ M` on `X ⊆ closedBall 0 R`, write
  `A_η(ω, θ) = pairCLM η (pw(-ω)) (U₀ pw(θ))`, where `U₀` is the physical total-field operator.
  Each plane wave is Taylor-split in `L²(X)` coordinate-wise: `pw(v) = ∑_β v^β basis_β + rem`,
  with `β : Fin 3 → range (L + 1)` and `‖rem‖ ≤ |B_R|^{1/2} 3 e^{3kR} (kR)^{L+1}/(L+1)!`.
  This gives `(L+1)^6` coefficients `ffCoeff` with a uniform bound, and the remainder in the
  sup norm over `S² × S²` is at most `tailConst · e^{-L}`. AF5a's
  `exists_exp_decay_partition` then covers the image of the passive ball
  (`exists_farFieldMap_partition`). The bound uses passivity only through `isUnit_of_passive`
  and the explicit resolvent bound `totalOpBound`, so no smallness assumption is needed.
* **Packing.** Signed smooth bumps sit on an `n × n × n` grid in `closedBall 0 ρ ⊆ X`, with
  amplitude `h^m` for `h = ρ / (4n)`. They lie in the `Cᵐ` class `smoothClass X m M` once
  `M ≥ bumpConst m`. Varshamov-Gilbert (`exists_varshamov_gilbert_code`) gives
  `2^{⌊n³/4⌋}` sign patterns whose `L²` separation is at least `pktSepConst ρ m · n^{-m}`.
* **Engine.** AF5a's `mandache_entropy_log_minimax_lower_bound` and
  `mandache_entropy_rules_out_every_holder_rate` turn these two facts into the capstones.

## Main results

* `nonlinear_mandache_log_lower_bound_3D`: for every small `δ` there are
  `η₁, η₂ ∈ smoothClass X m M` whose nonlinear far fields agree to within `δ` on all of
  `S² × S²`. Their `L²` distance is still at least `c (log (C/δ))^{-7m/3}`. Every reconstruction
  map that reads the data on any direction sets `C₁, C₂` errs by at least half of that.
* `nonlinear_no_holder_from_directions_3D`, `nonlinear_no_holder_reconstruction_3D`: no Hölder
  stability estimate `‖η₁ - η₂‖ ≤ C δ^κ` (any `C`, any `κ > 0`) holds on `smoothClass X m M`.
  This holds for the full data and for data restricted to any direction sets
  (open caps included).

## Honest scope

* The a-priori class is a `Cᵐ` ball (uniform bounds on the first `m` derivatives, support in
  `X`), not an `H^α` ball. A `Cᵐ` ball is a subset of an `H^m` ball, so a lower bound on it is
  the stronger statement. However, the inclusion into `H^m` is not formalised here.
* The exponent is `-7m/3` (packing dimension 3 against a covering exponent 7 from the
  `(L+1)^6` coefficient count). It is not the sharp `-α/2` quoted in the board brief. The
  method of proof, a Mandache metric-entropy comparison, is the one in the brief.
* `bumpConst m` is an existential constant (sup of the bump's derivatives), not explicit.
* This is the known theorem of Mandache (2001, Inverse Problems 17) and its far-field variants,
  formalised by its own route. No novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D

open MeasureTheory Filter Topology Metric Set Finset
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Nat

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.LimitedApertureFarField3D
open MathlibExt.Analysis.Scattering.LimitedApertureStability3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality

/-! ### Section 1: the Taylor remainder of `exp` with the factorial -/

section Taylor

/-- **Real Taylor remainder:** `eʳ - ∑_{m<n} rᵐ/m! ≤ (rⁿ/n!) eʳ` for `r ≥ 0`. -/
theorem real_exp_sub_sum_le {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    Real.exp r - ∑ m ∈ range n, r ^ m / (m ! : ℝ) ≤ r ^ n / (n ! : ℝ) * Real.exp r := by
  have hS : HasSum (fun m : ℕ => r ^ m / (m ! : ℝ)) (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp r
  have h1 : HasSum (fun m : ℕ => r ^ (m + n) / ((m + n) ! : ℝ))
      (Real.exp r - ∑ m ∈ range n, r ^ m / (m ! : ℝ)) :=
    (hasSum_nat_add_iff' n).mpr hS
  have h2 : HasSum (fun m : ℕ => r ^ n / (n ! : ℝ) * (r ^ m / (m ! : ℝ)))
      (r ^ n / (n ! : ℝ) * Real.exp r) := hS.mul_left _
  refine hasSum_le (fun m => ?_) h1 h2
  have hdvd := Nat.factorial_mul_factorial_dvd_factorial_add m n
  have hle : ((m ! * n ! : ℕ) : ℝ) ≤ ((m + n) ! : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) hdvd
  have hm : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hn : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [pow_add, Nat.cast_mul] at *
  rw [div_mul_div_comm, mul_comm (r ^ n) (r ^ m), mul_comm (n ! : ℝ) (m ! : ℝ)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle

/-- **Complex Taylor remainder:** `‖eᶻ - ∑_{m<n} zᵐ/m!‖ ≤ (‖z‖ⁿ/n!) e^{‖z‖}`. -/
theorem norm_exp_sub_sum_le (z : ℂ) (n : ℕ) :
    ‖Complex.exp z - ∑ m ∈ range n, z ^ m / (m ! : ℂ)‖ ≤
      ‖z‖ ^ n / (n ! : ℝ) * Real.exp ‖z‖ :=
  (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z n).trans (real_exp_sub_sum_le (norm_nonneg z) n)

/-- `‖∑_{m<n} zᵐ/m!‖ ≤ e^{‖z‖}`. -/
theorem norm_sum_exp_le (z : ℂ) (n : ℕ) :
    ‖∑ m ∈ range n, z ^ m / (m ! : ℂ)‖ ≤ Real.exp ‖z‖ := by
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ m ∈ range n, ‖z ^ m / (m ! : ℂ)‖ = ‖z‖ ^ m / (m ! : ℝ) := by
    intro m _
    rw [norm_div, norm_pow, Complex.norm_natCast]
  rw [Finset.sum_congr rfl h]
  exact Real.sum_le_exp_of_nonneg (norm_nonneg z) n

/-- **Factorial beats exponential:** `rⁿ/n! ≤ e^{e r} e^{-n}` for `r ≥ 0`. -/
theorem pow_div_factorial_le_exp_mul {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    r ^ n / (n ! : ℝ) ≤ Real.exp (Real.exp 1 * r) * Real.exp (-(n : ℝ)) := by
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg (Real.exp_pos 1).le hr) n
  rw [mul_pow, ← Real.exp_nat_mul, mul_one, mul_div_assoc] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h

end Taylor

/-! ### Section 2: Taylor polynomials of plane waves in `L²(X)` -/

section PlaneWaveTaylor

variable {X : Set R3}

/-- Multi-indices `β : Fin 3 → ℕ` with every entry `≤ L`. -/
def mIdx (L : ℕ) : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => range (L + 1)

theorem card_mIdx (L : ℕ) : (mIdx L).card = (L + 1) ^ 3 := by
  simp [mIdx]

/-- The monomial `v^β = ∏ᵢ vᵢ^{βᵢ}`. -/
def mono (v : R3) (β : Fin 3 → ℕ) : ℂ := ∏ i, ((v i : ℝ) : ℂ) ^ β i

/-- The Taylor basis function `y ↦ ∏ᵢ (i k yᵢ)^{βᵢ} / βᵢ!`. -/
def basisFun (k : ℝ) (β : Fin 3 → ℕ) (y : R3) : ℂ :=
  ∏ i, (Complex.I * (k : ℂ) * ((y i : ℝ) : ℂ)) ^ β i / ((β i) ! : ℂ)

/-- The truncated plane wave `∑_{β ∈ mIdx L} v^β · basisFun k β`. -/
def truncWaveFun (k : ℝ) (L : ℕ) (v y : R3) : ℂ := ∑ β ∈ mIdx L, mono v β * basisFun k β y

theorem norm_mono_le_one {v : R3} (hv : ‖v‖ ≤ 1) (β : Fin 3 → ℕ) : ‖mono v β‖ ≤ 1 := by
  unfold mono
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_one₀ (abs_nonneg _) ((PiLp.norm_apply_le v i).trans hv)

theorem continuous_basisFun (k : ℝ) (β : Fin 3 → ℕ) : Continuous (basisFun k β) := by
  unfold basisFun
  refine continuous_finsetProd _ fun i _ => ?_
  refine Continuous.div_const (Continuous.pow (continuous_const.mul ?_) _) _
  exact Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)

/-- The Taylor factor for one coordinate. -/
theorem norm_coord_le {k R : ℝ} {v y : R3} (hv : ‖v‖ ≤ 1) (hy : ‖y‖ ≤ R) (i : Fin 3) :
    ‖Complex.I * (k : ℂ) * ((y i : ℝ) : ℂ) * ((v i : ℝ) : ℂ)‖ ≤ |k| * R := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_assoc]
  have h1 : |y i| ≤ R := (PiLp.norm_apply_le y i).trans hy
  have h2 : |v i| ≤ 1 := (PiLp.norm_apply_le v i).trans hv
  have h3 : |y i| * |v i| ≤ R := by nlinarith [abs_nonneg (y i), abs_nonneg (v i)]
  exact mul_le_mul_of_nonneg_left h3 (abs_nonneg k)

theorem norm_basisFun_le {k R : ℝ} {y : R3} (hy : ‖y‖ ≤ R) (β : Fin 3 → ℕ) :
    ‖basisFun k β y‖ ≤ Real.exp (3 * (|k| * R)) := by
  have hR : 0 ≤ R := (norm_nonneg y).trans hy
  unfold basisFun
  rw [norm_prod]
  have h : ∀ i ∈ (univ : Finset (Fin 3)),
      ‖(Complex.I * (k : ℂ) * ((y i : ℝ) : ℂ)) ^ β i / ((β i) ! : ℂ)‖ ≤ Real.exp (|k| * R) := by
    intro i _
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hz : ‖Complex.I * (k : ℂ) * ((y i : ℝ) : ℂ)‖ ≤ |k| * R := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le y i).trans hy) (abs_nonneg k)
    refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) (β i))
    gcongr
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  norm_num

/-- **Coordinate factorisation:** `e^{ik⟨y,v⟩} = ∏ᵢ e^{i k yᵢ vᵢ}` and its truncation is
`truncWaveFun`. -/
theorem planeWaveFun_eq_prod (k : ℝ) (v y : R3) :
    planeWaveFun k v y =
      ∏ i, Complex.exp (Complex.I * (k : ℂ) * ((y i : ℝ) : ℂ) * ((v i : ℝ) : ℂ)) := by
  unfold planeWaveFun
  rw [← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

theorem truncWaveFun_eq_prod (k : ℝ) (L : ℕ) (v y : R3) :
    truncWaveFun k L v y =
      ∏ i, ∑ m ∈ range (L + 1),
        (Complex.I * (k : ℂ) * ((y i : ℝ) : ℂ) * ((v i : ℝ) : ℂ)) ^ m / (m ! : ℂ) := by
  rw [prod_univ_sum]
  unfold truncWaveFun mIdx mono basisFun
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_pow]
  ring

/-- `‖∏ aᵢ - ∏ bᵢ‖ ≤ 3 B² ε` for three factors with `‖aᵢ‖, ‖bᵢ‖ ≤ B`, `‖aᵢ - bᵢ‖ ≤ ε`. -/
theorem norm_prod_three_sub_le {a b : Fin 3 → ℂ} {B ε : ℝ} (ha : ∀ i, ‖a i‖ ≤ B)
    (hb : ∀ i, ‖b i‖ ≤ B) (hab : ∀ i, ‖a i - b i‖ ≤ ε) :
    ‖∏ i, a i - ∏ i, b i‖ ≤ 3 * B ^ 2 * ε := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have hB : 0 ≤ B := (norm_nonneg _).trans (ha 0)
  have he : 0 ≤ ε := (norm_nonneg _).trans (hab 0)
  have hdec : a 0 * a 1 * a 2 - b 0 * b 1 * b 2 =
      (a 0 - b 0) * a 1 * a 2 + b 0 * (a 1 - b 1) * a 2 + b 0 * b 1 * (a 2 - b 2) := by ring
  rw [hdec]
  have t1 : ‖(a 0 - b 0) * a 1 * a 2‖ ≤ ε * B * B := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hab 0) (ha 1) (norm_nonneg _) he) (ha 2) (norm_nonneg _)
      (by positivity)
  have t2 : ‖b 0 * (a 1 - b 1) * a 2‖ ≤ B * ε * B := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hb 0) (hab 1) (norm_nonneg _) hB) (ha 2) (norm_nonneg _)
      (by positivity)
  have t3 : ‖b 0 * b 1 * (a 2 - b 2)‖ ≤ B * B * ε := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hb 0) (hb 1) (norm_nonneg _) hB) (hab 2) (norm_nonneg _)
      (by positivity)
  calc _ ≤ ‖(a 0 - b 0) * a 1 * a 2‖ + ‖b 0 * (a 1 - b 1) * a 2‖ + ‖b 0 * b 1 * (a 2 - b 2)‖ :=
        norm_add₃_le
    _ ≤ ε * B * B + B * ε * B + B * B * ε := by linarith
    _ = 3 * B ^ 2 * ε := by ring

/-- The pointwise Taylor error `3 e^{3|k|R} (|k|R)^{L+1}/(L+1)!`. -/
def taylorErr (k R : ℝ) (L : ℕ) : ℝ :=
  3 * Real.exp (3 * (|k| * R)) * ((|k| * R) ^ (L + 1) / ((L + 1) ! : ℝ))

theorem taylorErr_nonneg (k : ℝ) {R : ℝ} (hR : 0 ≤ R) (L : ℕ) : 0 ≤ taylorErr k R L := by
  unfold taylorErr; positivity

/-- **Pointwise Taylor bound** for `‖v‖ ≤ 1`, `‖y‖ ≤ R`. -/
theorem norm_planeWaveFun_sub_trunc_le {k R : ℝ} {v y : R3} (hv : ‖v‖ ≤ 1) (hy : ‖y‖ ≤ R)
    (L : ℕ) : ‖planeWaveFun k v y - truncWaveFun k L v y‖ ≤ taylorErr k R L := by
  have hR : 0 ≤ R := (norm_nonneg y).trans hy
  rw [planeWaveFun_eq_prod, truncWaveFun_eq_prod]
  set z : Fin 3 → ℂ := fun i => Complex.I * (k : ℂ) * ((y i : ℝ) : ℂ) * ((v i : ℝ) : ℂ)
  have hz : ∀ i, ‖z i‖ ≤ |k| * R := fun i => norm_coord_le hv hy i
  have hkR : 0 ≤ |k| * R := by positivity
  have h := norm_prod_three_sub_le (a := fun i => Complex.exp (z i))
    (b := fun i => ∑ m ∈ range (L + 1), z i ^ m / (m ! : ℂ)) (B := Real.exp (|k| * R))
    (ε := (|k| * R) ^ (L + 1) / ((L + 1) ! : ℝ) * Real.exp (|k| * R))
    (fun i => (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hz i)))
    (fun i => (norm_sum_exp_le _ _).trans (Real.exp_le_exp.mpr (hz i)))
    (fun i => (norm_exp_sub_sum_le _ _).trans (by
      gcongr
      · exact hz i
      · exact hz i))
  refine h.trans (le_of_eq ?_)
  unfold taylorErr
  have e3 : Real.exp (3 * (|k| * R)) = Real.exp (|k| * R) ^ 2 * Real.exp (|k| * R) := by
    rw [← pow_succ, ← Real.exp_nat_mul]; norm_num
  rw [e3]
  ring

/-- `‖basisFun‖ ≤ e^{3|k|R}` holds a.e. on `X`, so the Taylor basis functions lie in `L²(X)`. -/
theorem memLp_basisFun (hX : MeasurableSet X) {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R)
    (k : ℝ) (β : Fin 3 → ℕ) : MemLp (basisFun k β) 2 ((volume : Measure R3).restrict X) := by
  have := NovikovVolumeEquation3D.isFiniteMeasure_restrict_X hXsub
  refine MemLp.of_bound (continuous_basisFun k β).aestronglyMeasurable
    (Real.exp (3 * (|k| * R))) (ae_restrict_of_forall_mem hX fun y hy => ?_)
  exact norm_basisFun_le (by simpa using hXsub hy) β

/-- The Taylor basis function `basisFun k β` as an element of `L²(X)`. -/
def basisL2 (hX : MeasurableSet X) {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ)
    (β : Fin 3 → ℕ) : L2X X :=
  (memLp_basisFun hX hXsub k β).toLp _

theorem norm_basisL2_le (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) (β : Fin 3 → ℕ) :
    ‖basisL2 hX hXsub k β‖ ≤ ballVol R ^ (1 / 2 : ℝ) * Real.exp (3 * (|k| * R)) := by
  have := NovikovVolumeEquation3D.isFiniteMeasure_restrict_X hXsub
  have hb : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖(basisL2 hX hXsub k β : R3 → ℂ) y‖ ≤ Real.exp (3 * (|k| * R)) := by
    filter_upwards [(memLp_basisFun hX hXsub k β).coeFn_toLp, ae_restrict_mem hX] with y h1 hy
    rw [basisL2, h1]
    exact norm_basisFun_le (by simpa using hXsub hy) β
  refine (Lp.norm_le_of_ae_bound (Real.exp_pos _).le hb).trans ?_
  exact mul_le_mul_of_nonneg_right (measureUniv_rpow_le_ballVol hR hXsub) (Real.exp_pos _).le

/-- Finite sums of scalar multiples in `L²(X)` are computed pointwise a.e. -/
theorem coeFn_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → L2X X) :
    ((∑ i ∈ s, c i • f i : L2X X) : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      fun y => ∑ i ∈ s, c i * f i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 _
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (c j • f j) (∑ i ∈ s, c i • f i), Lp.coeFn_smul (c j) (f j), ih]
      with y h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, Finset.sum_insert hj, smul_eq_mul]

/-- The truncated plane wave `∑_{β ∈ mIdx L} v^β • basisL2 β` in `L²(X)`. -/
def truncL2 (hX : MeasurableSet X) {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) (L : ℕ)
    (v : R3) : L2X X :=
  ∑ β ∈ mIdx L, mono v β • basisL2 hX hXsub k β

/-- **Taylor remainder of a plane wave in `L²(X)`:** for `‖v‖ ≤ 1`,
`‖e^{ik⟨·,v⟩} - truncL2 v‖_{L²(X)} ≤ |B_R|^{1/2} taylorErr k R L`. -/
theorem norm_planeWaveL2_sub_truncL2_le (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) (L : ℕ) {v : R3} (hv : ‖v‖ ≤ 1) :
    ‖planeWaveL2 k v hXsub - truncL2 hX hXsub k L v‖ ≤
      ballVol R ^ (1 / 2 : ℝ) * taylorErr k R L := by
  have := NovikovVolumeEquation3D.isFiniteMeasure_restrict_X hXsub
  have hb : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖((planeWaveL2 k v hXsub - truncL2 hX hXsub k L v : L2X X) : R3 → ℂ) y‖ ≤
        taylorErr k R L := by
    filter_upwards [Lp.coeFn_sub (planeWaveL2 k v hXsub) (truncL2 hX hXsub k L v),
      planeWaveL2_ae k v hXsub, coeFn_sum_smul (mIdx L) (mono v) (basisL2 hX hXsub k),
      ae_all_iff.mpr fun β : Fin 3 → ℕ => (memLp_basisFun hX hXsub k β).coeFn_toLp,
      ae_restrict_mem hX] with y h1 h2 h3 h4 hy
    rw [h1, Pi.sub_apply, h2, truncL2, h3]
    have hs : ∑ i ∈ mIdx L, mono v i * (basisL2 hX hXsub k i : R3 → ℂ) y =
        truncWaveFun k L v y := by
      unfold truncWaveFun
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [basisL2, h4 β]
    rw [hs]
    exact norm_planeWaveFun_sub_trunc_le hv (by simpa using hXsub hy) L
  refine (Lp.norm_le_of_ae_bound (taylorErr_nonneg k hR.le L) hb).trans ?_
  exact mul_le_mul_of_nonneg_right (measureUniv_rpow_le_ballVol hR hXsub)
    (taylorErr_nonneg k hR.le L)

end PlaneWaveTaylor

/-! ### Section 3: the nonlinear far field is a finite coefficient sum plus an exponential tail -/

section Expansion

variable {X : Set R3}

open Classical in
/-- The **far-field coefficient** `Φ_{βγ}(η) = (k²/4π) ∫_X basis_β · η · U₀ basis_γ` of the
actual (nonlinear) far-field map; `0` for a resonant `η`. -/
def ffCoeff (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (i : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : ℂ :=
  if hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η))
  then ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * pairCLM η (basisL2 hX hXsub k i.1)
      (physTotalCLM k hX hR hXsub η hunit (basisL2 hX hXsub k i.2))
  else 0

/-- The uniform coefficient bound `(k²/4π) M T(k,R,M) |B_R| e^{6|k|R}`. -/
def coeffBound (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * (M * totalOpBound k hR M) * (ballVol R * Real.exp (6 * (|k| * R)))

/-- The constant `D = 3 e^{3|k|R} e^{e|k|R}` with `taylorErr k R L ≤ D e^{-L}`. -/
def taylorConst (k R : ℝ) : ℝ := 3 * Real.exp (3 * (|k| * R)) * Real.exp (Real.exp 1 * (|k| * R))

/-- The tail constant `(k²/4π) M T(k,R,M) |B_R| (2 + D) D` of the expansion. -/
def tailConst (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * (M * totalOpBound k hR M) * ballVol R *
    ((2 + taylorConst k R) * taylorConst k R)

theorem taylorConst_pos (k R : ℝ) : 0 < taylorConst k R := by
  unfold taylorConst; positivity

theorem ballVol_pos {R : ℝ} (hR : 0 < R) : 0 < ballVol R := by
  unfold ballVol; positivity

theorem tailConst_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 < M) :
    0 < tailConst k hR M := by
  have h1 := totalOpBound_pos hk hR hM.le
  have h2 := ballVol_pos hR
  have h3 := taylorConst_pos k R
  unfold tailConst; positivity

theorem taylorErr_le (k : ℝ) {R : ℝ} (hR : 0 ≤ R) (L : ℕ) :
    taylorErr k R L ≤ taylorConst k R * Real.exp (-(L : ℝ)) := by
  have h := pow_div_factorial_le_exp_mul (mul_nonneg (abs_nonneg k) hR) (L + 1)
  have hL : Real.exp (-((L + 1 : ℕ) : ℝ)) ≤ Real.exp (-(L : ℝ)) :=
    Real.exp_le_exp.mpr (by push_cast; linarith)
  unfold taylorErr taylorConst
  have h0 : 0 ≤ (|k| * R) ^ (L + 1) / ((L + 1) ! : ℝ) := by positivity
  calc 3 * Real.exp (3 * (|k| * R)) * ((|k| * R) ^ (L + 1) / ((L + 1) ! : ℝ))
      ≤ 3 * Real.exp (3 * (|k| * R)) *
          (Real.exp (Real.exp 1 * (|k| * R)) * Real.exp (-(L : ℝ))) := by
        gcongr
        exact h.trans (mul_le_mul_of_nonneg_left hL (Real.exp_pos _).le)
    _ = _ := by ring

theorem taylorErr_le_const (k : ℝ) {R : ℝ} (hR : 0 ≤ R) (L : ℕ) :
    taylorErr k R L ≤ taylorConst k R := by
  refine (taylorErr_le k hR L).trans ?_
  have : Real.exp (-(L : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := Nat.cast_nonneg (α := ℝ) L; linarith)
  nlinarith [taylorConst_pos k R]

/-- **The far-field bilinear form is bounded** for a passive contrast:
`‖⟨a, η U₀ b⟩‖ ≤ M T(k,R,M) ‖a‖ ‖b‖`. -/
theorem norm_pairCLM_physTotal_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : IsPassive η) (hηM : ‖η‖ ≤ M)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (a b : L2X X) :
    ‖pairCLM η a (physTotalCLM k hX hR hXsub η hunit b)‖ ≤
      M * totalOpBound k hR M * ‖a‖ * ‖b‖ := by
  have hU : ‖physTotalCLM k hX hR hXsub η hunit‖ ≤ totalOpBound k hR M :=
    norm_physTotalCLM_le hX hR hXsub hk hM η hp hηM
  have h1 := (pairCLM η).le_opNorm₂ a (physTotalCLM k hX hR hXsub η hunit b)
  have h2 := (physTotalCLM k hX hR hXsub η hunit).le_opNorm b
  have hP : ‖pairCLM η‖ ≤ M := (norm_pairCLM_le η).trans hηM
  calc _ ≤ ‖pairCLM η‖ * ‖a‖ * ‖physTotalCLM k hX hR hXsub η hunit b‖ := h1
    _ ≤ M * ‖a‖ * (totalOpBound k hR M * ‖b‖) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_right hU (norm_nonneg b))
    _ = _ := by ring

/-- **Uniform coefficient bound:** `‖Φ_{βγ}(η)‖ ≤ coeffBound` on the passive ball. -/
theorem norm_ffCoeff_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X) (hp : IsPassive η)
    (hηM : ‖η‖ ≤ M) (i : (Fin 3 → ℕ) × (Fin 3 → ℕ)) :
    ‖ffCoeff k hX hR hXsub η i‖ ≤ coeffBound k hR M := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  unfold ffCoeff
  rw [dite_eq_left hunit, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have h := norm_pairCLM_physTotal_le hk hX hR hXsub hM η hp hηM hunit
    (basisL2 hX hXsub k i.1) (basisL2 hX hXsub k i.2)
  have hb1 := norm_basisL2_le hX hR hXsub k i.1
  have hb2 := norm_basisL2_le hX hR hXsub k i.2
  have hT := totalOpBound_pos hk hR hM
  have hV : (ballVol R ^ (1 / 2 : ℝ)) ^ 2 = ballVol R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ballVol_pos hR).le]; norm_num
  have hE : Real.exp (3 * (|k| * R)) ^ 2 = Real.exp (6 * (|k| * R)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  unfold coeffBound
  rw [mul_assoc (k ^ 2 / (4 * Real.pi))]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
  calc M * totalOpBound k hR M * ‖basisL2 hX hXsub k i.1‖ * ‖basisL2 hX hXsub k i.2‖
      ≤ M * totalOpBound k hR M * (ballVol R ^ (1 / 2 : ℝ) * Real.exp (3 * (|k| * R))) *
          (ballVol R ^ (1 / 2 : ℝ) * Real.exp (3 * (|k| * R))) := by
        gcongr
        exact mul_nonneg (mul_nonneg hM hT.le)
          (mul_nonneg (Real.rpow_nonneg (ballVol_nonneg hR.le) _) (Real.exp_pos _).le)
    _ = M * totalOpBound k hR M * ((ballVol R ^ (1 / 2 : ℝ)) ^ 2 *
          Real.exp (3 * (|k| * R)) ^ 2) := by ring
    _ = _ := by rw [hV, hE]

/-- `∑_{(β,γ)} (-ω)^β θ^γ Φ_{βγ}(η) = (k²/4π) ⟨S_L(-ω), η U₀ S_L(θ)⟩`. -/
theorem sum_ffCoeff_eq (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (L : ℕ) (ω θ : R3) :
    ∑ i ∈ mIdx L ×ˢ mIdx L, mono ω i.1 * mono θ i.2 * ffCoeff k hX hR hXsub η i =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * pairCLM η (truncL2 hX hXsub k L ω)
        (physTotalCLM k hX hR hXsub η hunit (truncL2 hX hXsub k L θ)) := by
  simp only [ffCoeff, dite_eq_left hunit, truncL2, map_sum, map_smul, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_product, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γ _ => ?_
  ring

/-- **Abstract split of a bounded bilinear pairing** at Taylor truncations:
if `‖P a (U b)‖ ≤ B ‖a‖ ‖b‖`, `‖w‖, ‖V‖ ≤ v`, `‖w - S₁‖, ‖V - S₂‖ ≤ v ε`, then
`‖P w (U V) - P S₁ (U S₂)‖ ≤ B (v v) ε (2 + ε)`. -/
theorem norm_pair_sub_pair_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E →L[ℂ] E →L[ℂ] ℂ) (U : E →L[ℂ] E) {B v ε : ℝ} (hB0 : 0 ≤ B) (hv : 0 ≤ v)
    (hε : 0 ≤ ε) (hB : ∀ a b, ‖P a (U b)‖ ≤ B * ‖a‖ * ‖b‖) {w V S₁ S₂ : E}
    (hw : ‖w‖ ≤ v) (hV : ‖V‖ ≤ v) (h₁ : ‖w - S₁‖ ≤ v * ε) (h₂ : ‖V - S₂‖ ≤ v * ε) :
    ‖P w (U V) - P S₁ (U S₂)‖ ≤ B * (v * v) * (ε * (2 + ε)) := by
  have hS₁ : ‖S₁‖ ≤ v * (1 + ε) := by
    have : S₁ = w - (w - S₁) := by abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hdec : P w (U V) - P S₁ (U S₂) = P (w - S₁) (U V) + P S₁ (U (V - S₂)) := by
    simp only [map_sub, sub_apply]
    ring
  rw [hdec]
  calc ‖P (w - S₁) (U V) + P S₁ (U (V - S₂))‖
      ≤ ‖P (w - S₁) (U V)‖ + ‖P S₁ (U (V - S₂))‖ := norm_add_le _ _
    _ ≤ B * (v * ε) * v + B * (v * (1 + ε)) * (v * ε) := by
        refine add_le_add ((hB _ _).trans ?_) ((hB _ _).trans ?_)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ hB0) hV (norm_nonneg _)
            (mul_nonneg hB0 (by positivity))
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hS₁ hB0) h₂ (norm_nonneg _)
            (mul_nonneg hB0 (by positivity))
    _ = B * (v * v) * (ε * (2 + ε)) := by ring

/-- The expansion tail `(k²/4π) M T |B_R| ε_L (2 + ε_L)`, `ε_L = taylorErr k R L`. -/
def expTail (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) (L : ℕ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * (M * totalOpBound k hR M) * ballVol R *
    (taylorErr k R L * (2 + taylorErr k R L))

theorem expTail_le {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) (L : ℕ) :
    expTail k hR M L ≤ tailConst k hR M * Real.exp (-(L : ℝ)) := by
  have h1 := taylorErr_le k hR.le L
  have h2 := taylorErr_le_const k hR.le L
  have h0 := taylorErr_nonneg k hR.le L
  have hT := totalOpBound_pos hk hR hM
  have hB := ballVol_pos hR
  have hD := taylorConst_pos k R
  have hprod : taylorErr k R L * (2 + taylorErr k R L) ≤
      (2 + taylorConst k R) * taylorConst k R * Real.exp (-(L : ℝ)) := by
    calc taylorErr k R L * (2 + taylorErr k R L)
        ≤ (taylorConst k R * Real.exp (-(L : ℝ))) * (2 + taylorConst k R) := by gcongr
      _ = _ := by ring
  unfold expTail tailConst
  calc k ^ 2 / (4 * Real.pi) * (M * totalOpBound k hR M) * ballVol R *
        (taylorErr k R L * (2 + taylorErr k R L))
      ≤ k ^ 2 / (4 * Real.pi) * (M * totalOpBound k hR M) * ballVol R *
        ((2 + taylorConst k R) * taylorConst k R * Real.exp (-(L : ℝ))) := by gcongr
    _ = _ := by ring

/-- **Uniform expansion of the nonlinear far field.** For every passive `η` with `‖η‖_∞ ≤ M`,
every `L`, and all `‖ω‖, ‖θ‖ ≤ 1`, the actual far field `A_η(ω; θ)` differs from the finite sum
`∑_{(β,γ) ∈ mIdx L²} (-ω)^β θ^γ Φ_{βγ}(η)` by at most `expTail k hR M L`. -/
theorem norm_farFieldData_sub_sum_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : IsPassive η) (hηM : ‖η‖ ≤ M) (L : ℕ) {ω θ : R3} (hω : ‖ω‖ ≤ 1) (hθ : ‖θ‖ ≤ 1) :
    ‖farFieldData k hX hR hXsub η ω θ -
        ∑ i ∈ mIdx L ×ˢ mIdx L, mono (-ω) i.1 * mono θ i.2 * ffCoeff k hX hR hXsub η i‖ ≤
      expTail k hR M L := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hω' : ‖-ω‖ ≤ 1 := by rwa [norm_neg]
  have hT := totalOpBound_pos hk hR hM
  have hv0 : 0 ≤ ballVol R ^ (1 / 2 : ℝ) := Real.rpow_nonneg (ballVol_nonneg hR.le) _
  have hvv : ballVol R ^ (1 / 2 : ℝ) * ballVol R ^ (1 / 2 : ℝ) = ballVol R := by
    rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul (ballVol_nonneg hR.le)]; norm_num
  have key := norm_pair_sub_pair_le (pairCLM η) (physTotalCLM k hX hR hXsub η hunit)
    (mul_nonneg hM hT.le) hv0 (taylorErr_nonneg k hR.le L)
    (norm_pairCLM_physTotal_le hk hX hR hXsub hM η hp hηM hunit)
    (norm_planeWaveL2_le hR hXsub k (-ω)) (norm_planeWaveL2_le hR hXsub k θ)
    (norm_planeWaveL2_sub_truncL2_le hX hR hXsub k L hω')
    (norm_planeWaveL2_sub_truncL2_le hX hR hXsub k L hθ)
  rw [hvv] at key
  rw [farFieldData_eq_pairCLM k hX hR hXsub η hunit, sum_ffCoeff_eq k hX hR hXsub η hunit,
    ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hc : |k ^ 2 / (4 * Real.pi)| = k ^ 2 / (4 * Real.pi) := abs_of_nonneg (by positivity)
  rw [hc]
  unfold expTail
  calc k ^ 2 / (4 * Real.pi) * ‖_‖
      ≤ k ^ 2 / (4 * Real.pi) * (M * totalOpBound k hR M * ballVol R *
          (taylorErr k R L * (2 + taylorErr k R L))) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

end Expansion

/-! ### Section 4: covering entropy of the nonlinear far-field map on the passive ball -/

section Covering

variable {X : Set R3}

/-- Pairs of unit directions `(ω, θ) ∈ S² × S²`. -/
abbrev S2S2 : Type := sphere (0 : R3) 1 × sphere (0 : R3) 1

/-- Far-field data on `S² × S²` with the sup distance. -/
abbrev FFData : Type := lp (fun _ : S2S2 => ℂ) ∞

/-- The far field `(ω, θ) ↦ A_η(ω; θ)` on `S² × S²`. -/
def farFieldFun (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) : S2S2 → ℂ :=
  fun p => farFieldData k hX hR hXsub η p.1 p.2

open Classical in
/-- **The nonlinear far-field map** `η ↦ A_η ∈ ℓ^∞(S² × S²)` (`0` if `A_η` is unbounded, which
never happens on the passive class, `memℓp_farFieldFun`). -/
def farFieldMap (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) : FFData :=
  if h : Memℓp (farFieldFun k hX hR hXsub η) ∞ then ⟨_, h⟩ else 0

/-- The passive class `{η ∈ L^∞(X) : Im η ≥ 0, ‖η‖_∞ ≤ M}`. -/
def passiveBall (X : Set R3) (M : ℝ) : Set (LInfR3 X) := {η | IsPassive η ∧ ‖η‖ ≤ M}

theorem memℓp_farFieldFun {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) {η : LInfR3 X}
    (hη : η ∈ passiveBall X M) : Memℓp (farFieldFun k hX hR hXsub η) ∞ := by
  refine memℓp_infty ⟨farFieldFunctionalBound k hR M * ballVol R ^ (1 / 2 : ℝ), ?_⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨Λ, hΛ, hA⟩ := exists_obsFunctional_bound hX hR hXsub hk hM η hη.1 hη.2 p.2
  have h := hA (-(p.1 : R3))
  rw [neg_neg] at h
  change ‖farFieldData k hX hR hXsub η p.1 p.2‖ ≤ _
  rw [h]
  exact (Λ.le_opNorm _).trans (mul_le_mul hΛ (norm_planeWaveL2_le hR hXsub k _) (norm_nonneg _)
    ((norm_nonneg _).trans hΛ))

theorem farFieldMap_apply {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) {η : LInfR3 X}
    (hη : η ∈ passiveBall X M) (p : S2S2) :
    farFieldMap k hX hR hXsub η p = farFieldData k hX hR hXsub η p.1 p.2 := by
  unfold farFieldMap
  rw [dite_eq_left (memℓp_farFieldFun hk hX hR hXsub hM hη)]
  rfl

/-- On the passive ball, the sup distance of the far-field maps controls every datum. -/
theorem norm_farFieldData_sub_le_dist {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) {η₁ η₂ : LInfR3 X}
    (h₁ : η₁ ∈ passiveBall X M) (h₂ : η₂ ∈ passiveBall X M) (p : S2S2) :
    ‖farFieldData k hX hR hXsub η₁ p.1 p.2 - farFieldData k hX hR hXsub η₂ p.1 p.2‖ ≤
      dist (farFieldMap k hX hR hXsub η₁) (farFieldMap k hX hR hXsub η₂) := by
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero
    (farFieldMap k hX hR hXsub η₁ - farFieldMap k hX hR hXsub η₂) p
  rw [lp.coeFn_sub, Pi.sub_apply, farFieldMap_apply hk hX hR hXsub hM h₁,
    farFieldMap_apply hk hX hR hXsub hM h₂] at h
  rw [dist_eq_norm]
  exact h

/-- Conversely, a uniform pointwise bound on `S² × S²` bounds the sup distance. -/
theorem dist_farFieldMap_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) {η₁ η₂ : LInfR3 X}
    (h₁ : η₁ ∈ passiveBall X M) (h₂ : η₂ ∈ passiveBall X M) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p : S2S2,
      ‖farFieldData k hX hR hXsub η₁ p.1 p.2 - farFieldData k hX hR hXsub η₂ p.1 p.2‖ ≤ C) :
    dist (farFieldMap k hX hR hXsub η₁) (farFieldMap k hX hR hXsub η₂) ≤ C := by
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le hC fun p => ?_
  rw [lp.coeFn_sub, Pi.sub_apply, farFieldMap_apply hk hX hR hXsub hM h₁,
    farFieldMap_apply hk hX hR hXsub hM h₂]
  exact h p

/-- **Two far fields are as close as their coefficients, up to the exponential tail.** -/
theorem dist_farFieldMap_le_coeff {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) {η₁ η₂ : LInfR3 X}
    (h₁ : η₁ ∈ passiveBall X M) (h₂ : η₂ ∈ passiveBall X M) (L : ℕ) :
    dist (farFieldMap k hX hR hXsub η₁) (farFieldMap k hX hR hXsub η₂) ≤
      1 * ∑ i ∈ mIdx L ×ˢ mIdx L,
          ‖ffCoeff k hX hR hXsub η₁ i - ffCoeff k hX hR hXsub η₂ i‖ +
        2 * tailConst k hR M * Real.exp (-1 * (L : ℝ)) := by
  have hT1 := expTail_le hk hR hM L
  have hpos : 0 ≤ ∑ i ∈ mIdx L ×ˢ mIdx L,
      ‖ffCoeff k hX hR hXsub η₁ i - ffCoeff k hX hR hXsub η₂ i‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hE0 : 0 ≤ expTail k hR M L := by
    have := totalOpBound_pos hk hR hM
    have := taylorErr_nonneg k hR.le L
    have := ballVol_nonneg hR.le
    unfold expTail; positivity
  rw [one_mul, neg_one_mul]
  refine dist_farFieldMap_le hk hX hR hXsub hM h₁ h₂ (by linarith) fun p => ?_
  have hω : ‖(p.1 : R3)‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp p.1.2).le
  have hθ : ‖(p.2 : R3)‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp p.2.2).le
  have e₁ := norm_farFieldData_sub_sum_le hk hX hR hXsub hM η₁ h₁.1 h₁.2 L hω hθ
  have e₂ := norm_farFieldData_sub_sum_le hk hX hR hXsub hM η₂ h₂.1 h₂.2 L hω hθ
  set A₁ := farFieldData k hX hR hXsub η₁ p.1 p.2
  set A₂ := farFieldData k hX hR hXsub η₂ p.1 p.2
  set T₁ := ∑ i ∈ mIdx L ×ˢ mIdx L, mono (-(p.1 : R3)) i.1 * mono p.2 i.2 *
    ffCoeff k hX hR hXsub η₁ i
  set T₂ := ∑ i ∈ mIdx L ×ˢ mIdx L, mono (-(p.1 : R3)) i.1 * mono p.2 i.2 *
    ffCoeff k hX hR hXsub η₂ i
  have hTT : ‖T₁ - T₂‖ ≤ ∑ i ∈ mIdx L ×ˢ mIdx L,
      ‖ffCoeff k hX hR hXsub η₁ i - ffCoeff k hX hR hXsub η₂ i‖ := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, norm_mul, norm_mul]
    have hm1 := norm_mono_le_one (by rwa [norm_neg]) i.1 (v := -(p.1 : R3))
    have hm2 := norm_mono_le_one hθ i.2
    calc ‖mono (-(p.1 : R3)) i.1‖ * ‖mono p.2 i.2‖ *
          ‖ffCoeff k hX hR hXsub η₁ i - ffCoeff k hX hR hXsub η₂ i‖
        ≤ 1 * 1 * ‖ffCoeff k hX hR hXsub η₁ i - ffCoeff k hX hR hXsub η₂ i‖ := by
          gcongr
      _ = _ := by ring
  have hsplit : A₁ - A₂ = (A₁ - T₁) - (A₂ - T₂) + (T₁ - T₂) := by ring
  rw [hsplit]
  calc ‖(A₁ - T₁) - (A₂ - T₂) + (T₁ - T₂)‖
      ≤ ‖A₁ - T₁‖ + ‖A₂ - T₂‖ + ‖T₁ - T₂‖ := by
        refine (norm_add_le _ _).trans ?_
        linarith [norm_sub_le (A₁ - T₁) (A₂ - T₂)]
    _ ≤ _ := by linarith

/-- The covering-entropy constant of the nonlinear far-field map (`A = 1`, `r = 6`). -/
def ffCoverConst (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  expDecayCoverConst 1 6 (coeffBound k hR M) 1 (2 * tailConst k hR M) 1

/-- **Covering entropy of the actual nonlinear far-field map.** For `k > 0`, `M > 0` and every
`0 < δ ≤ 2 tailConst`, the passive ball `{Im η ≥ 0, ‖η‖_∞ ≤ M}` splits into `N` pieces on each
of which the far fields `A_η` on `S² × S²` agree to within `δ` (sup norm), with
`N ≤ exp(ffCoverConst · (log(4 tailConst e / δ))⁷)`. -/
theorem exists_farFieldMap_partition {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 < M) {δ : ℝ}
    (hδ0 : 0 < δ) (hδle : δ ≤ 2 * tailConst k hR M) :
    ∃ N : ℕ, HasDiamPartition (farFieldMap k hX hR hXsub) (passiveBall X M) δ N ∧
      (N : ℝ) ≤ Real.exp (ffCoverConst k hR M *
        (Real.log (2 * (2 * tailConst k hR M) * Real.exp 1 / δ)) ^ (6 + 1)) := by
  classical
  set F := farFieldMap k hX hR hXsub
  set K := passiveBall X M
  let pre : FFData → Option (LInfR3 X) := fun y =>
    if h : ∃ η ∈ K, F η = y then some h.choose else none
  have hpre : ∀ η ∈ K, ∃ η' ∈ K, pre (F η) = some η' ∧ F η' = F η := by
    intro η hη
    have h : ∃ η' ∈ K, F η' = F η := ⟨η, hη, rfl⟩
    exact ⟨h.choose, h.choose_spec.1, by simp only [pre, dite_eq_left h], h.choose_spec.2⟩
  let Φ : FFData → (Fin 3 → ℕ) × (Fin 3 → ℕ) → ℂ := fun y i =>
    match pre y with
    | some η => ffCoeff k hX hR hXsub η i
    | none => 0
  have hΦ : ∀ η ∈ K, ∃ η' ∈ K, F η' = F η ∧ ∀ i, Φ (F η) i = ffCoeff k hX hR hXsub η' i := by
    intro η hη
    obtain ⟨η', hη', hs, hF⟩ := hpre η hη
    exact ⟨η', hη', hF, fun i => by simp only [Φ, hs]⟩
  refine exists_exp_decay_partition F K Φ (fun L => mIdx L ×ˢ mIdx L) (A := 1) (r := 6)
    le_rfl ?_ one_pos (by have := tailConst_pos hk hR hM; positivity) one_pos ?_ ?_ ?_ hδ0 hδle
  · have := totalOpBound_pos hk hR hM.le
    have := ballVol_pos hR
    unfold coeffBound; positivity
  · intro L
    rw [Finset.card_product, card_mIdx, one_mul, ← pow_add]
  · intro η hη L i _
    obtain ⟨η', hη', _, hc⟩ := hΦ η hη
    rw [hc i]
    exact norm_ffCoeff_le hk hX hR hXsub hM.le η' hη'.1 hη'.2 i
  · intro L η₁ h₁ η₂ h₂
    obtain ⟨η₁', h₁', hF₁, hc₁⟩ := hΦ η₁ h₁
    obtain ⟨η₂', h₂', hF₂, hc₂⟩ := hΦ η₂ h₂
    simp only [hc₁, hc₂]
    rw [← hF₁, ← hF₂]
    exact dist_farFieldMap_le_coeff hk hX hR hXsub hM.le h₁' h₂' L

end Covering

/-! ### Section 5: a smooth packing by signed bumps on a grid -/

section Packing

variable {X : Set R3}

/-- **The smooth a-priori class** `Cᵐ(M)`: contrasts on `X` that are (a.e.) a real `Cᵐ` function
supported in `X` with all derivatives of order `≤ m` bounded by `M`. (Supported in a ball, such a
function lies in `Hᵐ`; a lower bound on this smaller class is the stronger statement.) -/
def smoothClass (X : Set R3) (m : ℕ) (M : ℝ) : Set (LInfR3 X) :=
  {η | ∃ f : R3 → ℝ, ContDiff ℝ m f ∧ Function.support f ⊆ X ∧
    (∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M) ∧
    (η : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] fun x => ((f x : ℝ) : ℂ)}

/-- The smooth class consists of real (hence passive) contrasts with `‖η‖_∞ ≤ M`. -/
theorem smoothClass_subset_passiveBall {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) (m : ℕ)
    {M : ℝ} (hM : 0 ≤ M) : smoothClass X m M ⊆ passiveBall X M := by
  rintro η ⟨f, -, -, hb, hη⟩
  have := NovikovVolumeEquation3D.isFiniteMeasure_restrict_X hXsub
  refine ⟨?_, ?_⟩
  · filter_upwards [hη] with y hy
    rw [hy, Complex.ofReal_im]
  · have hae : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(η : R3 → ℂ) y‖ ≤ M := by
      filter_upwards [hη] with y hy
      rw [hy, Complex.norm_real]
      simpa [norm_iteratedFDeriv_zero] using hb 0 (Nat.zero_le _) y
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable η)]
    exact ENNReal.toReal_le_of_le_ofReal hM (eLpNormEssSup_le_of_ae_bound hae)

/-- The base bump: `= 1` on `closedBall 0 (1/6)`, supported in `ball 0 (1/3)`. -/
def baseBump : ContDiffBump (0 : R3) where
  rIn := 1 / 6
  rOut := 1 / 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem contDiff_baseBump (k : ℕ) : ContDiff ℝ k (baseBump : R3 → ℝ) :=
  (baseBump.contDiff (n := ⊤)).of_le (by exact_mod_cast le_top)

theorem exists_baseBump_bound (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ m, ∀ x : R3, ‖iteratedFDeriv ℝ j (baseBump : R3 → ℝ) x‖ ≤ C := by
  have h : ∀ j : ℕ, ∃ C : ℝ, ∀ x : R3, ‖iteratedFDeriv ℝ j (baseBump : R3 → ℝ) x‖ ≤ C :=
    fun j => ((contDiff_baseBump j).continuous_iteratedFDeriv
      le_rfl).bounded_above_of_compact_support (baseBump.hasCompactSupport.iteratedFDeriv j)
  choose C hC using h
  have hs : 0 ≤ ∑ j ∈ range (m + 1), |C j| := Finset.sum_nonneg fun j _ => abs_nonneg (C j)
  refine ⟨1 + ∑ j ∈ range (m + 1), |C j|, by linarith, fun j hj x => ?_⟩
  have := Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h2 := le_abs_self (C j)
  have h3 := hC j x
  linarith

/-- The bump derivative constant `Cψ(m) ≥ 1`. -/
def bumpConst (m : ℕ) : ℝ := (exists_baseBump_bound m).choose

theorem one_le_bumpConst (m : ℕ) : 1 ≤ bumpConst m := (exists_baseBump_bound m).choose_spec.1

theorem norm_iteratedFDeriv_baseBump_le {m j : ℕ} (hj : j ≤ m) (x : R3) :
    ‖iteratedFDeriv ℝ j (baseBump : R3 → ℝ) x‖ ≤ bumpConst m :=
  (exists_baseBump_bound m).choose_spec.2 j hj x

/-- Grid step `h = ρ / (4n)`. -/
def gridStep (ρ : ℝ) (n : ℕ) : ℝ := ρ / (4 * n)

/-- Grid point `c_l = (h (lᵢ + 1/2) - ρ/8)ᵢ` of the `n × n × n` grid in `[-ρ/8, ρ/8]³`. -/
def gridPt (ρ : ℝ) (n : ℕ) (l : Fin 3 → Fin n) : R3 :=
  WithLp.toLp 2 fun i => gridStep ρ n * (((l i : ℕ) : ℝ) + 1 / 2) - ρ / 8

/-- The bump `x ↦ ψ((x - c_l)/h)` at grid point `l`. -/
def gridBump (ρ : ℝ) (n : ℕ) (l : Fin 3 → Fin n) (x : R3) : ℝ :=
  baseBump ((gridStep ρ n)⁻¹ • (x - gridPt ρ n l))

theorem gridStep_pos {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) : 0 < gridStep ρ n := by
  unfold gridStep; positivity

theorem gridStep_le_one {ρ : ℝ} (hρ1 : ρ ≤ 1) {n : ℕ} (hn : 0 < n) :
    gridStep ρ n ≤ 1 := by
  unfold gridStep
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_one (by positivity)]
  linarith

theorem gridStep_mul {ρ : ℝ} {n : ℕ} (hn : 0 < n) : gridStep ρ n * n = ρ / 4 := by
  unfold gridStep
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem gridPt_apply (ρ : ℝ) (n : ℕ) (l : Fin 3 → Fin n) (i : Fin 3) :
    gridPt ρ n l i = gridStep ρ n * (((l i : ℕ) : ℝ) + 1 / 2) - ρ / 8 := rfl

theorem norm_gridPt_le {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) (l : Fin 3 → Fin n) :
    ‖gridPt ρ n l‖ ≤ ρ / 4 := by
  have hh := gridStep_pos hρ hn
  have hhn := gridStep_mul (ρ := ρ) hn
  have hc : ∀ i, ‖gridPt ρ n l i‖ ^ 2 ≤ (ρ / 8) ^ 2 := by
    intro i
    rw [Real.norm_eq_abs, sq_abs, gridPt_apply]
    have h0 : (0 : ℝ) ≤ ((l i : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((l i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (l i).isLt
    have hlo : -(ρ / 8) ≤ gridStep ρ n * (((l i : ℕ) : ℝ) + 1 / 2) - ρ / 8 := by nlinarith
    have hhi : gridStep ρ n * (((l i : ℕ) : ℝ) + 1 / 2) - ρ / 8 ≤ ρ / 8 := by nlinarith
    nlinarith
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h4 : 0 ≤ ρ / 4 := by positivity
  rw [Real.sqrt_le_left h4]
  · nlinarith [hc 0, hc 1, hc 2]

theorem le_norm_gridPt_sub {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) {l l' : Fin 3 → Fin n}
    (hne : l ≠ l') : gridStep ρ n ≤ ‖gridPt ρ n l - gridPt ρ n l'‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hh := gridStep_pos hρ hn
  refine le_trans ?_ (PiLp.norm_apply_le _ i)
  rw [PiLp.sub_apply, gridPt_apply, gridPt_apply, Real.norm_eq_abs]
  have hv : ((l i : ℕ) : ℝ) ≠ ((l' i : ℕ) : ℝ) := by
    exact_mod_cast fun h => hi (Fin.ext h)
  have h1 : ((l i : ℕ) : ℝ) + 1 ≤ ((l' i : ℕ) : ℝ) ∨ ((l' i : ℕ) : ℝ) + 1 ≤ ((l i : ℕ) : ℝ) := by
    rcases lt_or_gt_of_ne hv with h | h
    · left
      have : (l i : ℕ) < (l' i : ℕ) := by exact_mod_cast h
      exact_mod_cast this
    · right
      have : (l' i : ℕ) < (l i : ℕ) := by exact_mod_cast h
      exact_mod_cast this
  rw [le_abs]
  rcases h1 with h | h
  · right; nlinarith
  · left; nlinarith

theorem gridBump_eq_one {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) (l : Fin 3 → Fin n) {x : R3}
    (hx : ‖x - gridPt ρ n l‖ ≤ gridStep ρ n / 6) : gridBump ρ n l x = 1 := by
  have hh := gridStep_pos hρ hn
  unfold gridBump
  refine baseBump.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh]
  change _ ≤ (1 / 6 : ℝ)
  rw [inv_mul_le_iff₀ hh]
  linarith

theorem norm_sub_lt_of_gridBump_ne {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n)
    (l : Fin 3 → Fin n) {x : R3} (hx : gridBump ρ n l x ≠ 0) :
    ‖x - gridPt ρ n l‖ < gridStep ρ n / 3 := by
  have hh := gridStep_pos hρ hn
  have hm : (gridStep ρ n)⁻¹ • (x - gridPt ρ n l) ∈ Function.support (baseBump : R3 → ℝ) := hx
  rw [baseBump.support_eq, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hh] at hm
  change _ < (1 / 3 : ℝ) at hm
  rw [inv_mul_lt_iff₀ hh] at hm
  linarith

theorem tsupport_gridBump_subset {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n)
    (l : Fin 3 → Fin n) :
    tsupport (gridBump ρ n l) ⊆ closedBall (gridPt ρ n l) (gridStep ρ n / 3) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sub_lt_of_gridBump_ne hρ hn l hx).le

/-- Distinct grid points have disjoint closed `h/3`-balls. -/
theorem not_mem_closedBall_of_ne {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n)
    {l l' : Fin 3 → Fin n} (hne : l ≠ l') {x : R3}
    (hx : x ∈ closedBall (gridPt ρ n l) (gridStep ρ n / 3)) :
    x ∉ closedBall (gridPt ρ n l') (gridStep ρ n / 3) := by
  intro hx'
  rw [mem_closedBall, dist_eq_norm] at hx hx'
  have h1 := le_norm_gridPt_sub hρ hn hne
  have h2 : ‖gridPt ρ n l - gridPt ρ n l'‖ ≤ ‖x - gridPt ρ n l‖ + ‖x - gridPt ρ n l'‖ := by
    calc ‖gridPt ρ n l - gridPt ρ n l'‖ = ‖(x - gridPt ρ n l') - (x - gridPt ρ n l)‖ := by
          congr 1; abel
      _ ≤ _ := by rw [add_comm]; exact norm_sub_le _ _
  have hh := gridStep_pos hρ hn
  linarith

theorem gridBump_eq_zero_of_ne {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n)
    {l l' : Fin 3 → Fin n} (hne : l ≠ l') {x : R3}
    (hx : x ∈ closedBall (gridPt ρ n l) (gridStep ρ n / 3)) : gridBump ρ n l' x = 0 := by
  by_contra h
  exact not_mem_closedBall_of_ne hρ hn hne hx
    (tsupport_gridBump_subset hρ hn l' (subset_tsupport _ h))

theorem contDiff_gridBump (ρ : ℝ) (n : ℕ) (l : Fin 3 → Fin n) {k : ℕ} :
    ContDiff ℝ k (gridBump ρ n l) :=
  (contDiff_baseBump k).comp ((contDiff_id.sub contDiff_const).const_smul _)

theorem norm_iteratedFDeriv_gridBump_le {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n)
    (l : Fin 3 → Fin n) {m j : ℕ} (hj : j ≤ m) (x : R3) :
    ‖iteratedFDeriv ℝ j (gridBump ρ n l) x‖ ≤ bumpConst m * (gridStep ρ n)⁻¹ ^ j := by
  have hh := gridStep_pos hρ hn
  set L : R3 →L[ℝ] R3 := (gridStep ρ n)⁻¹ • ContinuousLinearMap.id ℝ R3
  have hfun : gridBump ρ n l = fun x => ((baseBump : R3 → ℝ) ∘ L) (x - gridPt ρ n l) := by
    funext x; rfl
  rw [hfun, iteratedFDeriv_comp_sub']
  dsimp only
  rw [L.iteratedFDeriv_comp_right (contDiff_baseBump j) _ le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖L‖ ≤ (gridStep ρ n)⁻¹ := by
    refine (norm_smul_le (gridStep ρ n)⁻¹ (ContinuousLinearMap.id ℝ R3)).trans ?_
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hh]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (norm_iteratedFDeriv_baseBump_le hj _)
    (pow_le_pow_left₀ (norm_nonneg _) hL j) (by positivity) ((zero_le_one).trans
      (one_le_bumpConst m))

/-- The index equivalence `Fin (n³) ≃ (Fin 3 → Fin n)`. -/
def gridEquiv (n : ℕ) : Fin (n ^ 3) ≃ (Fin 3 → Fin n) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- The sign `±1` of a bit. -/
def bitSign (b : Bool) : ℝ := if b then 1 else -1

/-- **The packet** `f_σ = hᵐ ∑_t ±_{σ t} ψ((x - c_t)/h)`. -/
def pktFun (ρ : ℝ) (n m : ℕ) (σ : Fin (n ^ 3) → Bool) (x : R3) : ℝ :=
  gridStep ρ n ^ m * ∑ t, bitSign (σ t) * gridBump ρ n (gridEquiv n t) x

theorem contDiff_pktFun (ρ : ℝ) (n m : ℕ) (σ : Fin (n ^ 3) → Bool) {k : ℕ} :
    ContDiff ℝ k (pktFun ρ n m σ) := by
  unfold pktFun
  exact contDiff_const.mul (ContDiff.sum fun t _ => contDiff_const.mul (contDiff_gridBump _ _ _))

/-- On the ball `closedBall c_t (h/3)` only the `t`-th bump is present. -/
theorem pktFun_eq_of_mem {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) (m : ℕ)
    (σ : Fin (n ^ 3) → Bool) (t : Fin (n ^ 3)) {x : R3}
    (hx : x ∈ closedBall (gridPt ρ n (gridEquiv n t)) (gridStep ρ n / 3)) :
    pktFun ρ n m σ x = gridStep ρ n ^ m * (bitSign (σ t) * gridBump ρ n (gridEquiv n t) x) := by
  unfold pktFun
  congr 1
  refine Finset.sum_eq_single t (fun t' _ ht' => ?_) (fun h => absurd (Finset.mem_univ t) h)
  rw [gridBump_eq_zero_of_ne hρ hn (fun h => ht' ((gridEquiv n).injective h).symm) hx, mul_zero]

theorem abs_bitSign (b : Bool) : |bitSign b| = 1 := by
  cases b <;> simp [bitSign]

/-- **Uniform `Cᵐ` bound of the packets:** `‖Dʲ f_σ‖ ≤ Cψ` for `j ≤ m` (`h ≤ 1`). -/
theorem norm_iteratedFDeriv_pktFun_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {n : ℕ} (hn : 0 < n)
    {m j : ℕ} (hj : j ≤ m) (σ : Fin (n ^ 3) → Bool) (x : R3) :
    ‖iteratedFDeriv ℝ j (pktFun ρ n m σ) x‖ ≤ bumpConst m := by
  have hh := gridStep_pos hρ hn
  have hh1 := gridStep_le_one hρ1 hn
  have hfun : pktFun ρ n m σ = gridStep ρ n ^ m •
      (fun x => ∑ t, bitSign (σ t) • gridBump ρ n (gridEquiv n t) x) := by
    funext x; simp [pktFun, smul_eq_mul]
  have hsum : iteratedFDeriv ℝ j
      (fun x => ∑ t, bitSign (σ t) • gridBump ρ n (gridEquiv n t) x) x =
      ∑ t, bitSign (σ t) • iteratedFDeriv ℝ j (gridBump ρ n (gridEquiv n t)) x := by
    rw [iteratedFDeriv_sum (fun t _ => (contDiff_gridBump ρ n (gridEquiv n t)).const_smul
      (bitSign (σ t)))]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact iteratedFDeriv_const_smul_apply (a := bitSign (σ t))
      (contDiff_gridBump ρ n (gridEquiv n t)).contDiffAt
  rw [hfun, iteratedFDeriv_const_smul_apply
    ((ContDiff.sum fun t _ => (contDiff_gridBump ρ n (gridEquiv n t)).const_smul
      (bitSign (σ t))).contDiffAt), hsum,
    norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hh]
  have hB : ‖∑ t, bitSign (σ t) • iteratedFDeriv ℝ j (gridBump ρ n (gridEquiv n t)) x‖ ≤
      bumpConst m * (gridStep ρ n)⁻¹ ^ j := by
    by_cases hx : ∃ t, x ∈ closedBall (gridPt ρ n (gridEquiv n t)) (gridStep ρ n / 3)
    · obtain ⟨t, ht⟩ := hx
      rw [Finset.sum_eq_single t (fun t' _ ht' => ?_) (fun h => absurd (Finset.mem_univ t) h)]
      · rw [norm_smul, Real.norm_eq_abs, abs_bitSign, one_mul]
        exact norm_iteratedFDeriv_gridBump_le hρ hn _ hj x
      · have hne : gridEquiv n t ≠ gridEquiv n t' := fun h => ht' ((gridEquiv n).injective h).symm
        have hnot := not_mem_closedBall_of_ne hρ hn hne ht
        have h0 : iteratedFDeriv ℝ j (gridBump ρ n (gridEquiv n t')) x = 0 := by
          by_contra h
          exact hnot (tsupport_gridBump_subset hρ hn _ (support_iteratedFDeriv_subset j h))
        rw [h0, smul_zero]
    · push Not at hx
      rw [Finset.sum_eq_zero fun t _ => ?_, norm_zero]
      · have := one_le_bumpConst m; positivity
      · have h0 : iteratedFDeriv ℝ j (gridBump ρ n (gridEquiv n t)) x = 0 := by
          by_contra h
          exact hx t (tsupport_gridBump_subset hρ hn _ (support_iteratedFDeriv_subset j h))
        rw [h0, smul_zero]
  have hpow : gridStep ρ n ^ m * (gridStep ρ n)⁻¹ ^ j = gridStep ρ n ^ (m - j) := by
    rw [← Nat.sub_add_cancel hj, pow_add, Nat.add_sub_cancel, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hh.ne', one_pow, mul_one]
  calc gridStep ρ n ^ m * ‖∑ t, bitSign (σ t) • iteratedFDeriv ℝ j
        (gridBump ρ n (gridEquiv n t)) x‖
      ≤ gridStep ρ n ^ m * (bumpConst m * (gridStep ρ n)⁻¹ ^ j) := by gcongr
    _ = bumpConst m * gridStep ρ n ^ (m - j) := by rw [← hpow]; ring
    _ ≤ bumpConst m * 1 := by
        gcongr
        · exact (zero_le_one).trans (one_le_bumpConst m)
        · exact pow_le_one₀ hh.le hh1
    _ = bumpConst m := mul_one _

/-- The packets are supported in `ball 0 ρ`. -/
theorem norm_lt_of_pktFun_ne {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) {m : ℕ}
    {σ : Fin (n ^ 3) → Bool} {x : R3} (hx : pktFun ρ n m σ x ≠ 0) : ‖x‖ < ρ := by
  have hh := gridStep_pos hρ hn
  have hex : ∃ t, gridBump ρ n (gridEquiv n t) x ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    unfold pktFun
    rw [Finset.sum_eq_zero fun t _ => by rw [h t, mul_zero], mul_zero]
  obtain ⟨t, ht⟩ := hex
  have h1 := norm_sub_lt_of_gridBump_ne hρ hn _ ht
  have h2 := norm_gridPt_le hρ hn (gridEquiv n t)
  have h3 : gridStep ρ n ≤ ρ / 4 := by
    have := gridStep_mul (ρ := ρ) hn
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  calc ‖x‖ = ‖(x - gridPt ρ n (gridEquiv n t)) + gridPt ρ n (gridEquiv n t)‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖x - gridPt ρ n (gridEquiv n t)‖ + ‖gridPt ρ n (gridEquiv n t)‖ := norm_add_le _ _
    _ < ρ := by linarith

theorem memLp_pktFun {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) {n : ℕ} (hn : 0 < n) (m : ℕ) (σ : Fin (n ^ 3) → Bool) :
    MemLp (fun x => ((pktFun ρ n m σ x : ℝ) : ℂ)) ∞ ((volume : Measure R3).restrict X) := by
  have := NovikovVolumeEquation3D.isFiniteMeasure_restrict_X hXsub
  refine MemLp.of_bound (Complex.continuous_ofReal.comp
    (contDiff_pktFun ρ n m σ (k := 0)).continuous).aestronglyMeasurable (bumpConst m)
    (Eventually.of_forall fun x => ?_)
  rw [Complex.norm_real]
  simpa [norm_iteratedFDeriv_zero] using
    norm_iteratedFDeriv_pktFun_le hρ hρ1 hn (Nat.zero_le m) σ x

/-- The packet `f_σ` as a contrast in `L^∞(X)`. -/
def pktL {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {n : ℕ} (hn : 0 < n) (m : ℕ) (σ : Fin (n ^ 3) → Bool) : LInfR3 X :=
  (memLp_pktFun hXsub hρ hρ1 hn m σ).toLp _

/-- **Every packet lies in the smooth class** `Cᵐ(Cψ)` when `closedBall 0 ρ ⊆ X`. -/
theorem pktL_mem_smoothClass {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hball : closedBall (0 : R3) ρ ⊆ X) {n : ℕ} (hn : 0 < n) (m : ℕ)
    (σ : Fin (n ^ 3) → Bool) : pktL hXsub hρ hρ1 hn m σ ∈ smoothClass X m (bumpConst m) := by
  refine ⟨pktFun ρ n m σ, contDiff_pktFun ρ n m σ, fun x hx => hball ?_,
    fun j hj x => norm_iteratedFDeriv_pktFun_le hρ hρ1 hn hj σ x,
    (memLp_pktFun hXsub hρ hρ1 hn m σ).coeFn_toLp⟩
  rw [mem_closedBall_zero_iff]
  exact (norm_lt_of_pktFun_ne hρ hn hx).le

end Packing

/-! ### Section 6: `L²` separation of the packets -/

section Separation

variable {X : Set R3}

/-- The inclusion `L^∞(X) → L²(X)`. -/
def toL2 {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) (u : LInfR3 X) : L2X X :=
  (memLp_two_of_lInf hXsub u).toLp _

theorem toL2_ae {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) (u : LInfR3 X) :
    (toL2 hXsub u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] u :=
  (memLp_two_of_lInf hXsub u).coeFn_toLp

theorem toL2_injective {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) :
    Function.Injective (toL2 hXsub) := by
  intro u v h
  refine Lp.ext ?_
  have h3 : (toL2 hXsub u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] toL2 hXsub v := by
    rw [h]
  filter_upwards [toL2_ae hXsub u, toL2_ae hXsub v, h3] with y a b c
  rw [← a, ← b]
  exact c

theorem norm_sq_L2X (u : L2X X) : ‖u‖ ^ 2 = ∫ y in X, ‖(u : R3 → ℂ) y‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u, L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K]
  have key : ∀ f : R3 → ℂ,
      RCLike.re (∫ x in X, ((‖f x‖ : ℂ)) ^ 2) = ∫ x in X, ‖f x‖ ^ 2 := by
    intro f
    have : (fun x => ((‖f x‖ : ℂ)) ^ 2) = fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      funext x
      push_cast
      rfl
    rw [this, integral_complex_ofReal]
    rfl
  exact key _

theorem bitSign_sub_sq (a b : Bool) :
    (bitSign a - bitSign b) ^ 2 = 4 * (if a ≠ b then 1 else 0) := by
  cases a <;> cases b <;> norm_num [bitSign]

/-- The packet separation constant `a_n² = 4 h^{2m} (h/6)³ |B₁|`. -/
def pktSepSq (ρ : ℝ) (n m : ℕ) : ℝ :=
  4 * gridStep ρ n ^ (2 * m) * ((gridStep ρ n / 6) ^ 3 *
    (volume : Measure R3).real (closedBall (0 : R3) 1))

theorem volume_real_closedBall_R3 (x : R3) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure R3).real (closedBall x r) =
      r ^ 3 * (volume : Measure R3).real (closedBall (0 : R3) 1) := by
  rw [Measure.real, Measure.addHaar_closedBall' volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem volume_real_closedBall_one_pos :
    0 < (volume : Measure R3).real (closedBall (0 : R3) 1) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne'
    measure_closedBall_lt_top.ne

/-- **Hamming separation of the packets in `L²(X)`:**
`a_n² · d_H(σ, σ') ≤ ‖f_σ - f_σ'‖²_{L²(X)}`. -/
theorem pktSepSq_mul_hamming_le {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hball : closedBall (0 : R3) ρ ⊆ X) {n : ℕ} (hn : 0 < n) (m : ℕ)
    (σ σ' : Fin (n ^ 3) → Bool) :
    pktSepSq ρ n m * (MandacheMetricEntropyOptimality.hammingDist σ σ' : ℝ) ≤
      dist (toL2 hXsub (pktL hXsub hρ hρ1 hn m σ))
        (toL2 hXsub (pktL hXsub hρ hρ1 hn m σ')) ^ 2 := by
  have := NovikovVolumeEquation3D.isFiniteMeasure_restrict_X hXsub
  have hh := gridStep_pos hρ hn
  set h := gridStep ρ n
  set V₁ := (volume : Measure R3).real (closedBall (0 : R3) 1)
  set g : R3 → ℝ := fun y => (pktFun ρ n m σ y - pktFun ρ n m σ' y) ^ 2
  have hgc : Continuous g :=
    ((contDiff_pktFun ρ n m σ (k := 0)).continuous.sub
      (contDiff_pktFun ρ n m σ' (k := 0)).continuous).pow 2
  set B : Fin (n ^ 3) → Set R3 := fun t => closedBall (gridPt ρ n (gridEquiv n t)) (h / 6)
  -- the distance as an integral of `g`
  have hdist : dist (toL2 hXsub (pktL hXsub hρ hρ1 hn m σ))
      (toL2 hXsub (pktL hXsub hρ hρ1 hn m σ')) ^ 2 = ∫ y in X, g y := by
    rw [dist_eq_norm, norm_sq_L2X]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (toL2 hXsub (pktL hXsub hρ hρ1 hn m σ))
        (toL2 hXsub (pktL hXsub hρ hρ1 hn m σ')),
      toL2_ae hXsub (pktL hXsub hρ hρ1 hn m σ), toL2_ae hXsub (pktL hXsub hρ hρ1 hn m σ'),
      (memLp_pktFun hXsub hρ hρ1 hn m σ).coeFn_toLp,
      (memLp_pktFun hXsub hρ hρ1 hn m σ').coeFn_toLp] with y h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3]
    change ‖(pktL hXsub hρ hρ1 hn m σ : R3 → ℂ) y - (pktL hXsub hρ hρ1 hn m σ' : R3 → ℂ) y‖ ^ 2 =
      _
    rw [pktL, pktL, h4, h5, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- restriction to the disjoint small balls
  have hBsub : (⋃ t ∈ (univ : Finset (Fin (n ^ 3))), B t) ⊆ X := by
    intro y hy
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hy
    obtain ⟨t, ht⟩ := hy
    refine hball ?_
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at ht
    have h2 := norm_gridPt_le hρ hn (gridEquiv n t)
    have h3 : h ≤ ρ / 4 := by
      have := gridStep_mul (ρ := ρ) hn
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    calc ‖y‖ = ‖(y - gridPt ρ n (gridEquiv n t)) + gridPt ρ n (gridEquiv n t)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖y - gridPt ρ n (gridEquiv n t)‖ + ‖gridPt ρ n (gridEquiv n t)‖ := norm_add_le _ _
      _ ≤ ρ := by linarith
  have hgX : IntegrableOn g X := by
    refine Integrable.of_bound hgc.aestronglyMeasurable ((2 * bumpConst m) ^ 2)
      (Eventually.of_forall fun y => ?_)
    have h1 := norm_iteratedFDeriv_pktFun_le hρ hρ1 hn (Nat.zero_le m) σ y
    have h2 := norm_iteratedFDeriv_pktFun_le hρ hρ1 hn (Nat.zero_le m) σ' y
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1 h2
    simp only [g, Real.norm_eq_abs, abs_pow]
    have h3 : |pktFun ρ n m σ y - pktFun ρ n m σ' y| ≤ 2 * bumpConst m := by
      have := abs_sub (pktFun ρ n m σ y) (pktFun ρ n m σ' y)
      linarith
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hmono : ∫ y in ⋃ t ∈ (univ : Finset (Fin (n ^ 3))), B t, g y ≤ ∫ y in X, g y :=
    setIntegral_mono_set hgX (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall hBsub)
  have hdisj : Set.Pairwise (↑(univ : Finset (Fin (n ^ 3)))) (Function.onFun Disjoint B) := by
    intro t _ t' _ htt'
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    have hne : gridEquiv n t ≠ gridEquiv n t' := fun h' => htt' ((gridEquiv n).injective h')
    have hsub : ∀ s, B s ⊆ closedBall (gridPt ρ n (gridEquiv n s)) (h / 3) :=
      fun s => closedBall_subset_closedBall (by linarith)
    exact not_mem_closedBall_of_ne hρ hn hne (hsub t hy) (hsub t' hy')
  rw [integral_biUnion_finset _ (fun t _ => measurableSet_closedBall) hdisj
    (fun t _ => hgc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))] at hmono
  -- on each small ball, `g` is constant
  have hball_val : ∀ t, ∫ y in B t, g y =
      (h / 6) ^ 3 * V₁ * ((h ^ m) ^ 2 * (bitSign (σ t) - bitSign (σ' t)) ^ 2) := by
    intro t
    have hcongr : Set.EqOn g (fun _ => (h ^ m) ^ 2 * (bitSign (σ t) - bitSign (σ' t)) ^ 2)
        (B t) := by
      intro y hy
      have hy3 : y ∈ closedBall (gridPt ρ n (gridEquiv n t)) (h / 3) :=
        closedBall_subset_closedBall (by linarith) hy
      have h1 : gridBump ρ n (gridEquiv n t) y = 1 := by
        refine gridBump_eq_one hρ hn _ ?_
        rw [mem_closedBall, dist_eq_norm] at hy
        exact hy
      simp only [g]
      rw [pktFun_eq_of_mem hρ hn m σ t hy3, pktFun_eq_of_mem hρ hn m σ' t hy3, h1]
      ring
    rw [setIntegral_congr_fun measurableSet_closedBall hcongr, setIntegral_const, smul_eq_mul,
      volume_real_closedBall_R3 _ (by positivity)]
  rw [Finset.sum_congr rfl fun t _ => hball_val t] at hmono
  rw [hdist]
  refine le_trans (le_of_eq ?_) hmono
  have hham : (MandacheMetricEntropyOptimality.hammingDist σ σ' : ℝ) =
      ∑ t, (if σ t ≠ σ' t then (1 : ℝ) else 0) := by
    unfold MandacheMetricEntropyOptimality.hammingDist
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hham, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [bitSign_sub_sq]
  unfold pktSepSq
  rw [← pow_mul]
  ring

end Separation

/-! ### Section 7: assembly — logarithmic lower bound and no Hölder rate, full sphere and caps -/

section Assembly

variable {X : Set R3}

/-- Transfer of a partition along `g : A → E` with `F ∘ g = G` on `S`. -/
theorem hasDiamPartition_image {A E Y : Type*} [PseudoMetricSpace Y] {G : A → Y} {F : E → Y}
    {g : A → E} {S : Set A} {δ : ℝ} {N : ℕ} (h : HasDiamPartition G S δ N)
    (hFG : ∀ a ∈ S, F (g a) = G a) : HasDiamPartition F (g '' S) δ N := by
  classical
  obtain ⟨κ, hκ⟩ := h
  have hpre : ∀ x : g '' S, ∃ a ∈ S, g a = x.1 := fun x => x.2
  refine ⟨fun x => κ ⟨(hpre x).choose, (hpre x).choose_spec.1⟩, fun x₁ x₂ heq => ?_⟩
  have e₁ := (hpre x₁).choose_spec
  have e₂ := (hpre x₂).choose_spec
  have := hκ _ _ heq
  rw [← e₁.2, ← e₂.2, hFG _ e₁.1, hFG _ e₂.1]
  exact this

/-- The far-field map read on `L²(X)` (through the injective inclusion `toL2`). -/
def farFieldMapL2 (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (M : ℝ) (u : L2X X) : FFData := by
  classical
  exact if h : ∃ η ∈ passiveBall X M, toL2 hXsub η = u then
    farFieldMap k hX hR hXsub h.choose else 0

theorem farFieldMapL2_toL2 (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} {η : LInfR3 X} (hη : η ∈ passiveBall X M) :
    farFieldMapL2 k hX hR hXsub M (toL2 hXsub η) = farFieldMap k hX hR hXsub η := by
  have h : ∃ η' ∈ passiveBall X M, toL2 hXsub η' = toL2 hXsub η := ⟨η, hη, rfl⟩
  unfold farFieldMapL2
  rw [dite_eq_left h, toL2_injective hXsub h.choose_spec.2]

/-- The packet separation `a_n √(n³/8)` equals `c₂ n^{-m}`. -/
def pktSepConst (ρ : ℝ) (m : ℕ) : ℝ :=
  2 * (ρ / 4) ^ m *
    Real.sqrt ((ρ / 24) ^ 3 * (volume : Measure R3).real (closedBall (0 : R3) 1) / 8)

theorem pktSepConst_pos {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) : 0 < pktSepConst ρ m := by
  have := volume_real_closedBall_one_pos
  unfold pktSepConst; positivity

theorem sqrt_pktSepSq_mul {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Real.sqrt (pktSepSq ρ n m) * Real.sqrt ((n ^ 3 : ℕ) / 8 : ℝ) =
      pktSepConst ρ m * (n : ℝ) ^ (-(m : ℝ)) := by
  have hV := volume_real_closedBall_one_pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : gridStep ρ n = ρ / 4 / n := by unfold gridStep; field_simp
  rw [← Real.sqrt_mul (by unfold pktSepSq; have := gridStep_pos hρ hn; positivity)]
  unfold pktSepSq pktSepConst
  rw [Real.rpow_neg hnr.le, Real.rpow_natCast, hh]
  have e : 4 * (ρ / 4 / n) ^ (2 * m) * ((ρ / 4 / n / 6) ^ 3 *
      (volume : Measure R3).real (closedBall (0 : R3) 1)) * (((n ^ 3 : ℕ) : ℝ) / 8) =
      ((ρ / 4) ^ m / (n : ℝ) ^ m) ^ 2 * (2 ^ 2 * ((ρ / 24) ^ 3 *
        (volume : Measure R3).real (closedBall (0 : R3) 1) / 8)) := by
    have hn0 : (n : ℝ) ≠ 0 := hnr.ne'
    push_cast
    simp only [div_pow]
    field_simp
    ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]
  field_simp

/-- **Packing of the smooth class:** for every `n ≥ 1` there are `≥ 2^{⌊n³/4⌋}` contrasts in
`Cᵐ(M)` with pairwise `L²(X)` distance `≥ c₂ n^{-m}`. -/
theorem exists_smoothClass_packing {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hball : closedBall (0 : R3) ρ ⊆ X) (m : ℕ) {M : ℝ} (hM : bumpConst m ≤ M) {n : ℕ}
    (hn : 0 < n) :
    ∃ S : Finset (L2X X), (S : Set (L2X X)) ⊆ toL2 hXsub '' smoothClass X m M ∧
      2 ^ (n ^ 3 / 4) ≤ S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pktSepConst ρ m * (n : ℝ) ^ (-(m : ℝ)) ≤ dist x y := by
  have hpos : 0 < Real.sqrt (pktSepSq ρ n m) := by
    have := gridStep_pos hρ hn
    have := volume_real_closedBall_one_pos
    exact Real.sqrt_pos.mpr (by unfold pktSepSq; positivity)
  obtain ⟨S, hS, hcard, hsep⟩ := exists_orthogonal_packet_packing (n ^ 3)
    (fun σ => toL2 hXsub (pktL hXsub hρ hρ1 hn m σ)) hpos (fun σ σ' => by
      have h0 : 0 ≤ pktSepSq ρ n m := by
        have := gridStep_pos hρ hn
        have := volume_real_closedBall_one_pos
        unfold pktSepSq; positivity
      rw [Real.sq_sqrt h0]
      exact pktSepSq_mul_hamming_le hXsub hρ hρ1 hball hn m σ σ')
  refine ⟨S, fun x hx => ?_, hcard, fun x hx y hy hxy => ?_⟩
  · obtain ⟨σ, rfl⟩ := hS hx
    refine ⟨pktL hXsub hρ hρ1 hn m σ, ?_, rfl⟩
    obtain ⟨f, h1, h2, h3, h4⟩ := pktL_mem_smoothClass hXsub hρ hρ1 hball hn m σ
    exact ⟨f, h1, h2, fun j hj x => (h3 j hj x).trans hM, h4⟩
  · rw [← sqrt_pktSepSq_mul hρ hn m]
    have := hsep x hx y hy hxy
    push_cast at this ⊢
    exact this

/-- `exp((log 2 / 8) n³) ≤ 2^{⌊n³/4⌋}` for `n ≥ 2`. -/
theorem exp_le_two_pow_div {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (Real.log 2 / 8 * (n : ℝ) ^ (3 : ℝ)) ≤ ((2 ^ (n ^ 3 / 4) : ℕ) : ℝ) := by
  have h8 : 8 ≤ n ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
  have hq : ((n : ℝ) ^ (3 : ℝ)) / 8 ≤ ((n ^ 3 / 4 : ℕ) : ℝ) := by
    have hdm := Nat.div_add_mod (n ^ 3) 4
    have hmod := Nat.mod_lt (n ^ 3) (by norm_num : 4 > 0)
    have h1 : (n ^ 3 : ℝ) ≤ 4 * ((n ^ 3 / 4 : ℕ) : ℝ) + 3 := by
      have : n ^ 3 ≤ 4 * (n ^ 3 / 4) + 3 := by omega
      exact_mod_cast this
    have h2 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast h8
    have h3 : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (n : ℝ) 3
    rw [h3]
    linarith
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
  refine Real.exp_le_exp.mpr ?_
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

theorem ffCoverConst_pos (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : 0 < ffCoverConst k hR M := by
  unfold ffCoverConst expDecayCoverConst
  dsimp only
  positivity

/-- **The hypotheses of the Mandache engine hold for the nonlinear far-field map** read on
`K = toL2 '' Cᵐ(M)` inside `L²(X)`. -/
theorem farFieldMapL2_entropy_hyps {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hball : closedBall (0 : R3) ρ ⊆ X) (m : ℕ) {M : ℝ} (hM : bumpConst m ≤ M) :
    ∃ S : ℕ → Finset (L2X X),
      (∀ n : ℕ, 2 ≤ n → (S n : Set (L2X X)) ⊆ toL2 hXsub '' smoothClass X m M) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ x₁ ∈ S n, ∀ x₂ ∈ S n, x₁ ≠ x₂ →
        pktSepConst ρ m * (n : ℝ) ^ (-(m : ℝ)) ≤ dist x₁ x₂) ∧
      (∀ n : ℕ, 2 ≤ n → Real.exp (Real.log 2 / 8 * (n : ℝ) ^ (3 : ℝ)) ≤ ((S n).card : ℝ)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 2 * tailConst k hR M →
        ∃ N : ℕ, HasDiamPartition (farFieldMapL2 k hX hR hXsub M)
            (toL2 hXsub '' smoothClass X m M) δ N ∧
          (N : ℝ) ≤ Real.exp (ffCoverConst k hR M *
            (Real.log (2 * (2 * tailConst k hR M) * Real.exp 1 / δ)) ^ ((7 : ℕ) : ℝ))) := by
  classical
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_bumpConst m)).trans_le hM
  let S : ℕ → Finset (L2X X) := fun n =>
    if hn : 0 < n then (exists_smoothClass_packing hXsub hρ hρ1 hball m hM hn).choose else ∅
  have hS : ∀ n (hn : 0 < n),
      S n = (exists_smoothClass_packing hXsub hρ hρ1 hball m hM hn).choose :=
    fun n hn => dite_eq_left hn
  refine ⟨S, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun δ hδ0 hδle => ?_⟩
  · rw [hS n (by omega)]
    exact (exists_smoothClass_packing hXsub hρ hρ1 hball m hM (by omega)).choose_spec.1
  · rw [hS n (by omega)]
    exact (exists_smoothClass_packing hXsub hρ hρ1 hball m hM (by omega)).choose_spec.2.2
  · rw [hS n (by omega)]
    refine (exp_le_two_pow_div hn).trans ?_
    exact_mod_cast (exists_smoothClass_packing hXsub hρ hρ1 hball m hM (by omega)).choose_spec.2.1
  · obtain ⟨N, hN, hNle⟩ := exists_farFieldMap_partition hk hX hR hXsub hM0 hδ0 hδle
    refine ⟨N, hasDiamPartition_image
      (hasDiamPartition_mono_set hN (smoothClass_subset_passiveBall hXsub m hM0.le))
      fun η hη => farFieldMapL2_toL2 k hX hR hXsub
        (smoothClass_subset_passiveBall hXsub m hM0.le hη), ?_⟩
    rw [Real.rpow_natCast]
    exact hNle

/-- The engine's noise threshold for this problem. -/
def nlNoiseThreshold (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  entropyNoiseThreshold 2 (Real.log 2 / 8) (ffCoverConst k hR M)
    (2 * (2 * tailConst k hR M) * Real.exp 1) 3 7 (2 * tailConst k hR M)

/-- The engine's leading constant for this problem. -/
def nlLogConst (k : ℝ) {R : ℝ} (hR : 0 < R) (ρ : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  entropyLogConst (Real.log 2 / 8) (pktSepConst ρ m) (ffCoverConst k hR M) m 3

/-- **Nonlinear Mandache logarithmic lower bound (3D, full aperture and any caps).**
Let `k > 0`, `closedBall 0 ρ ⊆ X ⊆ closedBall 0 R` with `0 < ρ ≤ 1`, `m ≥ 1`, and
`M ≥ bumpConst m`. For every `0 < δ ≤ nlNoiseThreshold` there are two contrasts
`η₁, η₂ ∈ Cᵐ(M)` (real, hence passive) whose **actual nonlinear** far fields agree to within `δ` at
every `(ω, θ) ∈ S² × S²`, whose `L²(X)` distance is at least
`c (log (C₄/δ))^{-7m/3}` (`c = nlLogConst > 0`), and for which **every** reconstruction map
reading the far field on any sets `C₁, C₂ ⊆ S²` of directions (full sphere or caps) errs by at
least half of that on one of the two. -/
theorem nonlinear_mandache_log_lower_bound_3D {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hball : closedBall (0 : R3) ρ ⊆ X) {m : ℕ} (hm : 1 ≤ m) {M : ℝ} (hM : bumpConst m ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ nlNoiseThreshold k hR M) :
    ∃ η₁ ∈ smoothClass X m M, ∃ η₂ ∈ smoothClass X m M,
      (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
        ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) ∧
      nlLogConst k hR ρ m M *
          (Real.log (2 * (2 * tailConst k hR M) * Real.exp 1 / δ)) ^ (-((m : ℝ) * 7 / 3)) ≤
        ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ ∧
      ∀ (C₁ C₂ : Set R3) (ℛ : (C₁ → C₂ → ℂ) → L2X X),
        (nlLogConst k hR ρ m M / 2) *
            (Real.log (2 * (2 * tailConst k hR M) * Real.exp 1 / δ)) ^ (-((m : ℝ) * 7 / 3)) ≤
          max ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₁‖
            ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₂‖ := by
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_bumpConst m)).trans_le hM
  obtain ⟨S, hSK, hsep, hcard, hcov⟩ :=
    farFieldMapL2_entropy_hyps hk hX hR hXsub hρ hρ1 hball m hM
  have hT := tailConst_pos hk hR hM0
  obtain ⟨u₁, hu₁, u₂, hu₂, -, hF, hdist, hmin⟩ :=
    mandache_entropy_log_minimax_lower_bound (farFieldMapL2 k hX hR hXsub M)
      (toL2 hXsub '' smoothClass X m M) S (n₀ := 2)
      (by have := Real.log_pos one_lt_two; positivity) (pktSepConst_pos hρ m)
      (by exact_mod_cast hm) (by norm_num) (ffCoverConst_pos k hR M) (by positivity)
      (by norm_num) (by positivity) hSK hsep hcard hcov hδ0 hδle
  obtain ⟨η₁, h₁, rfl⟩ := hu₁
  obtain ⟨η₂, h₂, rfl⟩ := hu₂
  have p₁ := smoothClass_subset_passiveBall hXsub m hM0.le h₁
  have p₂ := smoothClass_subset_passiveBall hXsub m hM0.le h₂
  rw [farFieldMapL2_toL2 k hX hR hXsub p₁, farFieldMapL2_toL2 k hX hR hXsub p₂] at hF
  have hexp : (m : ℝ) * 7 / 3 = (m : ℝ) * ((7 : ℕ) : ℝ) / 3 := by norm_num
  refine ⟨η₁, h₁, η₂, h₂, fun ω θ hω hθ => ?_, ?_, fun C₁ C₂ ℛ => ?_⟩
  · have := norm_farFieldData_sub_le_dist hk hX hR hXsub hM0.le p₁ p₂
      (⟨ω, mem_sphere_zero_iff_norm.mpr hω⟩, ⟨θ, mem_sphere_zero_iff_norm.mpr hθ⟩)
    exact this.trans hF
  · rw [← dist_eq_norm, hexp]
    exact hdist
  · rw [← dist_eq_norm, ← dist_eq_norm, hexp]
    exact hmin (fun _ => ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ))

/-- **No Hölder stability from far-field data on any sets of directions (3D, nonlinear).**
For no `C ≥ 0` and no `γ > 0` does `δ`-closeness of the actual far fields on `C₁ × C₂`
(`C₁, C₂ ⊆ S²`: full sphere, open caps, anything) force `‖η₁ - η₂‖_{L²(X)} ≤ C δ^γ` on `Cᵐ(M)`. -/
theorem nonlinear_no_holder_from_directions_3D {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hball : closedBall (0 : R3) ρ ⊆ X) {m : ℕ} (hm : 1 ≤ m) {M : ℝ} (hM : bumpConst m ≤ M)
    (C₁ C₂ : Set R3) (hC₁ : C₁ ⊆ sphere (0 : R3) 1) (hC₂ : C₂ ⊆ sphere (0 : R3) 1)
    {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) :
    ¬ ∀ η₁ ∈ smoothClass X m M, ∀ η₂ ∈ smoothClass X m M, ∀ δ : ℝ, 0 ≤ δ →
      (∀ ω ∈ C₁, ∀ θ ∈ C₂,
        ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) →
      ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ ≤ C * δ ^ γ := by
  intro hhol
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_bumpConst m)).trans_le hM
  obtain ⟨S, hSK, hsep, hcard, hcov⟩ :=
    farFieldMapL2_entropy_hyps hk hX hR hXsub hρ hρ1 hball m hM
  have hT := tailConst_pos hk hR hM0
  refine mandache_entropy_rules_out_conditional_holder (farFieldMapL2 k hX hR hXsub M)
    (toL2 hXsub '' smoothClass X m M) S (n₀ := 2)
    (by have := Real.log_pos one_lt_two; positivity) (pktSepConst_pos hρ m)
    (by exact_mod_cast hm) (by norm_num) (ffCoverConst_pos k hR M) (by positivity)
    (by norm_num) (by positivity) hSK hsep hcard hcov hC hγ ?_
  rintro _ ⟨η₁, h₁, rfl⟩ _ ⟨η₂, h₂, rfl⟩
  have p₁ := smoothClass_subset_passiveBall hXsub m hM0.le h₁
  have p₂ := smoothClass_subset_passiveBall hXsub m hM0.le h₂
  rw [farFieldMapL2_toL2 k hX hR hXsub p₁, farFieldMapL2_toL2 k hX hR hXsub p₂, dist_eq_norm]
  exact hhol η₁ h₁ η₂ h₂ _ dist_nonneg fun ω hω θ hθ =>
    norm_farFieldData_sub_le_dist hk hX hR hXsub hM0.le p₁ p₂ (⟨ω, hC₁ hω⟩, ⟨θ, hC₂ hθ⟩)

/-- **No reconstruction algorithm has a Hölder rate (3D, nonlinear, any sets of directions).**
For every map `ℛ` from far-field data on `C₁ × C₂` (`C₁, C₂ ⊆ S²`) to `L²(X)`, no `C ≥ 0` and
no `γ > 0` make the worst-case error on `{η₁, η₂}` at most `C δ^γ` whenever the data agree to
within `δ` there. -/
theorem nonlinear_no_holder_reconstruction_3D {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hball : closedBall (0 : R3) ρ ⊆ X) {m : ℕ} (hm : 1 ≤ m) {M : ℝ} (hM : bumpConst m ≤ M)
    (C₁ C₂ : Set R3) (hC₁ : C₁ ⊆ sphere (0 : R3) 1) (hC₂ : C₂ ⊆ sphere (0 : R3) 1)
    (ℛ : (C₁ → C₂ → ℂ) → L2X X) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) :
    ¬ ∀ η₁ ∈ smoothClass X m M, ∀ η₂ ∈ smoothClass X m M, ∀ δ : ℝ, 0 ≤ δ →
      (∀ ω ∈ C₁, ∀ θ ∈ C₂,
        ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) →
      max ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₁‖
        ‖ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) - toL2 hXsub η₂‖ ≤ C * δ ^ γ := by
  intro hhol
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_bumpConst m)).trans_le hM
  obtain ⟨S, hSK, hsep, hcard, hcov⟩ :=
    farFieldMapL2_entropy_hyps hk hX hR hXsub hρ hρ1 hball m hM
  have hT := tailConst_pos hk hR hM0
  let ℛ' : FFData → L2X X := fun y => ℛ fun ω θ => y (⟨ω.1, hC₁ ω.2⟩, ⟨θ.1, hC₂ θ.2⟩)
  refine mandache_entropy_rules_out_every_holder_rate (farFieldMapL2 k hX hR hXsub M)
    (toL2 hXsub '' smoothClass X m M) S (n₀ := 2)
    (by have := Real.log_pos one_lt_two; positivity) (pktSepConst_pos hρ m)
    (by exact_mod_cast hm) (by norm_num) (ffCoverConst_pos k hR M) (by positivity)
    (by norm_num) (by positivity) hSK hsep hcard hcov ℛ' hC hγ ?_
  rintro _ ⟨η₁, h₁, rfl⟩ _ ⟨η₂, h₂, rfl⟩
  have p₁ := smoothClass_subset_passiveBall hXsub m hM0.le h₁
  have p₂ := smoothClass_subset_passiveBall hXsub m hM0.le h₂
  have hℛ : ℛ' (farFieldMap k hX hR hXsub η₁) =
      ℛ (fun ω θ => farFieldData k hX hR hXsub η₁ ω θ) := by
    simp only [ℛ']
    congr 1
    funext ω θ
    exact farFieldMap_apply hk hX hR hXsub hM0.le p₁ _
  rw [farFieldMapL2_toL2 k hX hR hXsub p₁, farFieldMapL2_toL2 k hX hR hXsub p₂, hℛ,
    dist_eq_norm, dist_eq_norm]
  exact hhol η₁ h₁ η₂ h₂ _ dist_nonneg fun ω hω θ hθ =>
    norm_farFieldData_sub_le_dist hk hX hR hXsub hM0.le p₁ p₂ (⟨ω, hC₁ hω⟩, ⟨θ, hC₂ hθ⟩)

end Assembly

end MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D
