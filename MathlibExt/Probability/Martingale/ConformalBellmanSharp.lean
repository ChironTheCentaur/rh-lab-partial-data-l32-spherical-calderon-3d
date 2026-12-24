/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.ConformalBellmanGeneral

/-!
# Sharp polynomial conformal Bellman functions for `p = 5` and `p = 6`

Constructs explicit homogeneous degree-5 and degree-6 polynomial radial Bellman functions
`phi5` and `phi6` for left-side conformal martingale subordination (`2 s ≤ X + Y`, `‖κ‖ ≤ 1`):

* `phi5` certifies `IsBound 5 (309 / 50)` (`‖B‖₅ ≤ 6.18`, beating Bañuelos–Janakiraman's
  `√40 ≈ 6.3246`).
* `phi6` certifies `IsBound 6 (38 / 5)` (`‖B‖₆ ≤ 7.60`, beating Bañuelos–Janakiraman's
  `√60 ≈ 7.7460`).

All Hessian inequalities are reduced via `smoothForm_nonpos_of_dual` to exact one-variable
rational Bernstein and shifted-monomial identities verified by `ring` and `positivity`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Probability.Martingale.ConformalBellmanSharp

open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Probability.Martingale.ConformalBellmanGeneral

private lemma nonneg_of_mul_pos_eq {c P rhs : ℝ} (hc : 0 < c) (heq : c * P = rhs)
    (hrhs : 0 ≤ rhs) : 0 ≤ P :=
  nonneg_of_mul_nonneg_right (heq.symm ▸ hrhs) hc

private lemma pos_of_mul_pos_eq {c P rhs : ℝ} (hc : 0 < c) (heq : c * P = rhs)
    (hrhs : 0 < rhs) : 0 < P :=
  pos_of_mul_pos_right (heq.symm ▸ hrhs) hc.le

private lemma pos_of_lo_le_hi {lo hi t : ℝ} (hlo : lo ≤ t) (hhi : t ≤ hi) (hlt : lo < hi)
    {c0 cd rest : ℝ} (hc0 : 0 < c0) (hcd : 0 < cd) (hrest : 0 ≤ rest) {d : ℕ} :
    0 < c0 * (hi - t) ^ d + rest + cd * (t - lo) ^ d := by
  rcases hhi.eq_or_lt with rfl | hlt'
  · have h1 : 0 < cd * (t - lo) ^ d := mul_pos hcd (pow_pos (by linarith) d)
    have h2 : 0 ≤ c0 * (t - t) ^ d := by positivity
    linarith
  · have h1 : 0 < c0 * (hi - t) ^ d := mul_pos hc0 (pow_pos (by linarith) d)
    have h2 : 0 ≤ cd * (t - lo) ^ d := mul_nonneg hcd.le (pow_nonneg (by linarith) d)
    linarith

/-! ### Degree-5 sharp conformal Bellman polynomial (`‖B‖_5 ≤ 309/50`) -/

def phi5 (a b : ℝ) : ℝ :=
  b ^ 5 - (313 / 50) * a ^ 2 * b ^ 3 - (879 / 100) * a ^ 3 * b ^ 2 - (81 / 20) * a ^ 4 * b
    - (2 / 25) * a ^ 5

def phi5a1 (a b : ℝ) : ℝ :=
  -(313 / 25) * b ^ 3 - (2637 / 100) * a * b ^ 2 - (81 / 5) * a ^ 2 * b - (2 / 5) * a ^ 3

def phi5aa (a b : ℝ) : ℝ :=
  -(313 / 25) * b ^ 3 - (2637 / 50) * a * b ^ 2 - (243 / 5) * a ^ 2 * b - (8 / 5) * a ^ 3

def phi5ab (a b : ℝ) : ℝ :=
  -(939 / 25) * a * b ^ 2 - (2637 / 50) * a ^ 2 * b - (81 / 5) * a ^ 3

def phi5b (a b : ℝ) : ℝ :=
  5 * b ^ 4 - (939 / 50) * a ^ 2 * b ^ 2 - (879 / 50) * a ^ 3 * b - (81 / 20) * a ^ 4

def phi5bb (a b : ℝ) : ℝ :=
  20 * b ^ 3 - (939 / 25) * a ^ 2 * b - (879 / 50) * a ^ 3

private def A5 (t : ℝ) : ℝ :=
  -(313 / 25) - (2637 / 50) * t - (243 / 5) * t ^ 2 - (8 / 5) * t ^ 3

private def B5 (t : ℝ) : ℝ :=
  -(313 / 25) - (2637 / 100) * t - (81 / 5) * t ^ 2 - (2 / 5) * t ^ 3

private def C5 (t : ℝ) : ℝ :=
  -(939 / 25) * t - (2637 / 50) * t ^ 2 - (81 / 5) * t ^ 3

private def D5 (t : ℝ) : ℝ :=
  20 - (939 / 25) * t ^ 2 - (879 / 50) * t ^ 3

private def E5 (t : ℝ) : ℝ :=
  5 - (939 / 50) * t ^ 2 - (879 / 50) * t ^ 3 - (81 / 20) * t ^ 4

private lemma r1_lam4_5 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2) :
    0 ≤ -2 * A5 t + D5 t + E5 t := by
  unfold A5 D5 E5
  have hu : 0 ≤ 2 - t := by linarith
  refine nonneg_of_mul_pos_eq (c := (2 : ℝ) ^ 5) (by positivity)
    (rhs :=
      (1251 / 25) * (2 - t) ^ 5 + (11529 / 25) * (2 - t) ^ 4 * t
      + (37692 / 25) * (2 - t) ^ 3 * t ^ 2 + (10004 / 5) * (2 - t) ^ 2 * t ^ 3
      + (5041 / 5) * (2 - t) * t ^ 4 + (2599 / 25) * t ^ 5)
    (by ring) (by positivity)

private lemma r1_lam4_sub_4E_5 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2) :
    0 ≤ (-2 * A5 t + D5 t + E5 t) - 4 * E5 t := by
  unfold A5 D5 E5
  have hu : 0 ≤ 2 - t := by linarith
  refine nonneg_of_mul_pos_eq (c := (2 : ℝ) ^ 5) (by positivity)
    (rhs :=
      (751 / 25) * (2 - t) ^ 5 + (9029 / 25) * (2 - t) ^ 4 * t
      + (40204 / 25) * (2 - t) ^ 3 * t ^ 2 + (16324 / 5) * (2 - t) ^ 2 * t ^ 3
      + (79849 / 25) * (2 - t) * t ^ 4 + (6031 / 5) * t ^ 5)
    (by ring) (by positivity)

private lemma r1_neg4B_sub_lam4_5 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2) :
    0 ≤ -4 * B5 t - (-2 * A5 t + D5 t + E5 t) := by
  unfold A5 B5 D5 E5
  have hu : 0 ≤ 2 - t := by linarith
  refine nonneg_of_mul_pos_eq (c := (2 : ℝ) ^ 5) (by positivity)
    (rhs :=
      (1 / 25) * (2 - t) ^ 5 + (1 / 5) * (2 - t) ^ 4 * t + (2404 / 25) * (2 - t) ^ 3 * t ^ 2
      + (13904 / 25) * (2 - t) ^ 2 * t ^ 3 + (22231 / 25) * (2 - t) * t ^ 4
      + (10727 / 25) * t ^ 5)
    (by ring) (by positivity)

private lemma r1_mu4_pos_5 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2) :
    0 < -2 * A5 t - D5 t - E5 t := by
  unfold A5 D5 E5
  have hu : 0 ≤ 2 - t := by linarith
  refine pos_of_mul_pos_eq (c := (2 : ℝ) ^ 5) (by positivity)
    (rhs :=
      (1 / 25) * (2 - t) ^ 5 + ((5279 / 25) * (2 - t) ^ 4 * t + (7292 / 5) * (2 - t) ^ 3 * t ^ 2
      + (85388 / 25) * (2 - t) ^ 2 * t ^ 3 + (84127 / 25) * (2 - t) * t ^ 4)
      + (29921 / 25) * t ^ 5)
    (by ring)
    (by
      have h := pos_of_lo_le_hi (lo := 0) (hi := 2) (d := 5) ht0 ht1
        (by norm_num) (c0 := (1 / 25)) (cd := (29921 / 25))
        (rest := (5279 / 25) * (2 - t) ^ 4 * t + (7292 / 5) * (2 - t) ^ 3 * t ^ 2
          + (85388 / 25) * (2 - t) ^ 2 * t ^ 3 + (84127 / 25) * (2
          - t) * t ^ 4) (by norm_num) (by norm_num) (by positivity)
      simpa only [sub_zero] using h)

private lemma r1_quad_5 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2) :
    0 ≤ (-2 * A5 t - D5 t - E5 t) ^ 2 - 8 * C5 t ^ 2 := by
  unfold A5 C5 D5 E5
  rcases le_or_gt t ((1 / 16) : ℝ) with h0 | h0
  · have hu : 0 ≤ (1 / 16) - t := by linarith
    refine nonneg_of_mul_pos_eq (c := ((1 / 16) : ℝ) ^ 10) (by positivity)
      (rhs :=
        (1 / 625) * ((1 / 16) - t) ^ 10 + (2717 / 5000) * ((1 / 16) - t) ^ 9 * t
        + (339327 / 80000) * ((1 / 16) - t) ^ 8 * t ^ 2
        + (37716511 / 2560000) * ((1 / 16) - t) ^ 7 * t ^ 3
        + (194454139 / 6553600) * ((1 / 16) - t) ^ 6 * t ^ 4
        + (49935206103 / 1310720000) * ((1 / 16) - t) ^ 5 * t ^ 5
        + (270903605121 / 8388608000) * ((1 / 16) - t) ^ 4 * t ^ 6
        + (6056015304651 / 335544320000) * ((1 / 16) - t) ^ 3 * t ^ 7
        + (275050890574137 / 42949672960000) * ((1 / 16) - t) ^ 2 * t ^ 8
        + (28075485186297 / 21474836480000) * ((1 / 16) - t) * t ^ 9
        + (5019157473849 / 42949672960000) * t ^ 10)
      (by ring) (by positivity)
  rcases le_or_gt t ((1 / 8) : ℝ) with h1 | h1
  · have hu : 0 ≤ (1 / 8) - t := by linarith
    have hv : 0 ≤ t - (1 / 16) := by linarith
    refine nonneg_of_mul_pos_eq (c := ((1 / 16) : ℝ) ^ 10) (by positivity)
      (rhs :=
        (5019157473849 / 42949672960000) * ((1 / 8) - t) ^ 10
        + (22116089552193 / 21474836480000) * ((1 / 8) - t) ^ 9 * (t - (1 / 16))
        + (33556353832053 / 8589934592000) * ((1 / 8) - t) ^ 8 * (t - (1 / 16)) ^ 2
        + (22393483214523 / 2684354560000) * ((1 / 8) - t) ^ 7 * (t - (1 / 16)) ^ 3
        + (29453987396109 / 2684354560000) * ((1 / 8) - t) ^ 6 * (t - (1 / 16)) ^ 4
        + (3052286598639 / 335544320000) * ((1 / 8) - t) ^ 5 * (t - (1 / 16)) ^ 5
        + (6230207289491 / 1342177280000) * ((1 / 8) - t) ^ 4 * (t - (1 / 16)) ^ 6
        + (226718865289 / 167772160000) * ((1 / 8) - t) ^ 3 * (t - (1 / 16)) ^ 7
        + (1062908367 / 5242880000) * ((1 / 8) - t) ^ 2 * (t - (1 / 16)) ^ 8
        + (2278316699 / 83886080000) * ((1 / 8) - t) * (t - (1 / 16)) ^ 9
        + (1126637689 / 167772160000) * (t - (1 / 16)) ^ 10)
      (by ring) (by positivity)
  rcases le_or_gt t ((1 / 4) : ℝ) with h2 | h2
  · have hu : 0 ≤ (1 / 4) - t := by linarith
    have hv : 0 ≤ t - (1 / 8) := by linarith
    refine nonneg_of_mul_pos_eq (c := ((1 / 8) : ℝ) ^ 10) (by positivity)
      (rhs :=
        (1126637689 / 167772160000) * ((1 / 4) - t) ^ 10
        + (12342931937 / 83886080000) * ((1 / 4) - t) ^ 9 * (t - (1 / 8))
        + (346282331529 / 167772160000) * ((1 / 4) - t) ^ 8 * (t - (1 / 8)) ^ 2
        + (134319453223 / 10485760000) * ((1 / 4) - t) ^ 7 * (t - (1 / 8)) ^ 3
        + (447002218309 / 10485760000) * ((1 / 4) - t) ^ 6 * (t - (1 / 8)) ^ 4
        + (112060709733 / 1310720000) * ((1 / 4) - t) ^ 5 * (t - (1 / 8)) ^ 5
        + (571620311619 / 5242880000) * ((1 / 4) - t) ^ 4 * (t - (1 / 8)) ^ 6
        + (11722600137 / 131072000) * ((1 / 4) - t) ^ 3 * (t - (1 / 8)) ^ 7
        + (3756974769 / 81920000) * ((1 / 4) - t) ^ 2 * (t - (1 / 8)) ^ 8
        + (175790331 / 13107200) * ((1 / 4) - t) * (t - (1 / 8)) ^ 9
        + (1121225049 / 655360000) * (t - (1 / 8)) ^ 10)
      (by ring) (by positivity)
  rcases le_or_gt t ((1 / 2) : ℝ) with h3 | h3
  · have hu : 0 ≤ (1 / 2) - t := by linarith
    have hv : 0 ≤ t - (1 / 4) := by linarith
    refine nonneg_of_mul_pos_eq (c := ((1 / 4) : ℝ) ^ 10) (by positivity)
      (rhs :=
        (1121225049 / 655360000) * ((1 / 2) - t) ^ 10
        + (1605771837 / 65536000) * ((1 / 2) - t) ^ 9 * (t - (1 / 4))
        + (99685443753 / 655360000) * ((1 / 2) - t) ^ 8 * (t - (1 / 4)) ^ 2
        + (22100940717 / 40960000) * ((1 / 2) - t) ^ 7 * (t - (1 / 4)) ^ 3
        + (49705753629 / 40960000) * ((1 / 2) - t) ^ 6 * (t - (1 / 4)) ^ 4
        + (4639434891 / 2560000) * ((1 / 2) - t) ^ 5 * (t - (1 / 4)) ^ 5
        + (37363964963 / 20480000) * ((1 / 2) - t) ^ 4 * (t - (1 / 4)) ^ 6
        + (3136897687 / 2560000) * ((1 / 2) - t) ^ 3 * (t - (1 / 4)) ^ 7
        + (42135639 / 80000) * ((1 / 2) - t) ^ 2 * (t - (1 / 4)) ^ 8
        + (167865359 / 1280000) * ((1 / 2) - t) * (t - (1 / 4)) ^ 9
        + (36875833 / 2560000) * (t - (1 / 4)) ^ 10)
      (by ring) (by positivity)
  rcases le_or_gt t (1 : ℝ) with h4 | h4
  · have hu : 0 ≤ 1 - t := by linarith
    have hv : 0 ≤ t - (1 / 2) := by linarith
    refine nonneg_of_mul_pos_eq (c := ((1 / 2) : ℝ) ^ 10) (by positivity)
      (rhs :=
        (36875833 / 2560000) * (1 - t) ^ 10
        + (217406777 / 1280000) * (1 - t) ^ 9 * (t - (1 / 2))
        + (439723077 / 512000) * (1 - t) ^ 8 * (t - (1 / 2)) ^ 2
        + (97963987 / 40000) * (1 - t) ^ 7 * (t - (1 / 2)) ^ 3
        + (43904971 / 10000) * (1 - t) ^ 6 * (t - (1 / 2)) ^ 4
        + (212619417 / 40000) * (1 - t) ^ 5 * (t - (1 / 2)) ^ 5
        + (377958759 / 80000) * (1 - t) ^ 4 * (t - (1 / 2)) ^ 6
        + (8483559 / 2500) * (1 - t) ^ 3 * (t - (1 / 2)) ^ 7
        + (19809207 / 10000) * (1 - t) ^ 2 * (t - (1 / 2)) ^ 8
        + (3937221 / 5000) * (1 - t) * (t - (1 / 2)) ^ 9
        + (1461609 / 10000) * (t - (1 / 2)) ^ 10)
      (by ring) (by positivity)
  have hu : 0 ≤ 2 - t := by linarith
  have hv : 0 ≤ t - 1 := by linarith
  refine nonneg_of_mul_pos_eq (c := (1 : ℝ) ^ 10) (by positivity)
    (rhs :=
      (1461609 / 10000) * (2 - t) ^ 10 + (14049693 / 5000) * (2 - t) ^ 9 * (t - 1)
      + (49193721 / 2000) * (2 - t) ^ 8 * (t - 1) ^ 2
      + (157898091 / 1250) * (2 - t) ^ 7 * (t - 1) ^ 3
      + (260384169 / 625) * (2 - t) ^ 6 * (t - 1) ^ 4
      + (573316107 / 625) * (2 - t) ^ 5 * (t - 1) ^ 5
      + (3408208783 / 2500) * (2 - t) ^ 4 * (t - 1) ^ 6
      + (844121119 / 625) * (2 - t) ^ 3 * (t - 1) ^ 7
      + (534056709 / 625) * (2 - t) ^ 2 * (t - 1) ^ 8
      + (195131908 / 625) * (2 - t) * (t - 1) ^ 9 + (31316929 / 625) * (t - 1) ^ 10)
    (by ring) (by positivity)

private lemma r2_negA_pos_5 {t : ℝ} (ht : 2 ≤ t) : 0 < -A5 t := by
  unfold A5
  have hu : 0 ≤ t - 2 := by linarith
  refine pos_of_mul_pos_eq (c := 1) one_pos
    (rhs :=
    (1626 / 5) + (13317 / 50) * (t - 2) + (291 / 5) * (t - 2) ^ 2 + (8 / 5) * (t
      - 2) ^ 3)
    (by ring) (by positivity)

private lemma r2_negB_nonneg_5 {t : ℝ} (ht : 2 ≤ t) : 0 ≤ -B5 t := by
  unfold B5
  have hu : 0 ≤ t - 2 := by linarith
  refine nonneg_of_mul_pos_eq (c := 1) one_pos
    (rhs :=
    (6663 / 50) + (9597 / 100) * (t - 2) + (93 / 5) * (t - 2) ^ 2 + (2 / 5) * (t
      - 2) ^ 3)
    (by ring) (by positivity)

private lemma r2_negE_nonneg_5 {t : ℝ} (ht : 2 ≤ t) : 0 ≤ -E5 t := by
  unfold E5
  have hu : 0 ≤ t - 2 := by linarith
  refine nonneg_of_mul_pos_eq (c := 1) one_pos
    (rhs :=
    (6889 / 25) + (10392 / 25) * (t - 2) + (11073 / 50) * (t - 2) ^ 2
    + (2499 / 50) * (t - 2) ^ 3 + (81 / 20) * (t - 2) ^ 4)
    (by ring) (by positivity)

private lemma r2_quad_5 {t : ℝ} (ht : 2 ≤ t) :
    0 ≤ (-A5 t) * (-D5 t - E5 t) - C5 t ^ 2 := by
  unfold A5 C5 D5 E5
  have hu : 0 ≤ t - 2 := by linarith
  refine nonneg_of_mul_pos_eq (c := 1) one_pos
    (rhs :=
    (3070266 / 625) + (37442793 / 1250) * (t - 2) + (22762614 / 625) * (t - 2) ^ 2
    + (47123201 / 2500) * (t - 2) ^ 3 + (12338217 / 2500) * (t - 2) ^ 4
    + (735813 / 1000) * (t - 2) ^ 5 + (40683 / 500) * (t - 2) ^ 6 + (162 / 25) * (t
      - 2) ^ 7)
    (by ring) (by positivity)

private lemma maj_1d_5 {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ 2 * phi5 t 1 - 1 + (309 / 100) ^ 5 * t ^ 5 := by
  unfold phi5
  rcases le_or_gt t (2 : ℝ) with ht | ht
  · rcases le_or_gt t ((1 / 4) : ℝ) with h0 | h0
    · have hu : 0 ≤ (1 / 4) - t := by linarith
      refine nonneg_of_mul_pos_eq (c := ((1 / 4) : ℝ) ^ 5) (by positivity)
        (rhs :=
          1 * ((1 / 4) - t) ^ 5 + 5 * ((1 / 4) - t) ^ 4 * t
          + (3687 / 400) * ((1 / 4) - t) ^ 3 * t ^ 2
          + (23609 / 3200) * ((1 / 4) - t) ^ 2 * t ^ 3 + (5303 / 2560) * ((1 / 4) - t) * t ^ 4
          + (1905836000549 / 10240000000000) * t ^ 5)
        (by ring) (by positivity)
    rcases le_or_gt t ((5 / 16) : ℝ) with h1 | h1
    · have hu : 0 ≤ (5 / 16) - t := by linarith
      have hv : 0 ≤ t - (1 / 4) := by linarith
      refine nonneg_of_mul_pos_eq (c := ((1 / 16) : ℝ) ^ 5) (by positivity)
        (rhs :=
          (1905836000549 / 10240000000000) * ((5 / 16) - t) ^ 5
          + (1057356000549 / 1638400000000) * ((5 / 16) - t) ^ 4 * (t - (1 / 4))
          + (511071200549 / 655360000000) * ((5 / 16) - t) ^ 3 * (t - (1 / 4)) ^ 2
          + (191471840549 / 524288000000) * ((5 / 16) - t) ^ 2 * (t - (1 / 4)) ^ 3
          + (39432160549 / 838860800000) * ((5 / 16) - t) * (t - (1 / 4)) ^ 4
          + (8933600549 / 3355443200000) * (t - (1 / 4)) ^ 5)
        (by ring) (by positivity)
    rcases le_or_gt t ((21 / 64) : ℝ) with h2 | h2
    · have hu : 0 ≤ (21 / 64) - t := by linarith
      have hv : 0 ≤ t - (5 / 16) := by linarith
      refine nonneg_of_mul_pos_eq (c := ((1 / 64) : ℝ) ^ 5) (by positivity)
        (rhs :=
          (8933600549 / 3355443200000) * ((21 / 64) - t) ^ 5
          + (65611371529 / 13421772800000) * ((21 / 64) - t) ^ 4 * (t - (5 / 16))
          + (760617682109 / 134217728000000) * ((21 / 64) - t) ^ 3 * (t - (5 / 16)) ^ 2
          + (40903956284289 / 2684354560000000) * ((21 / 64) - t) ^ 2 * (t - (5 / 16)) ^ 3
          + (2119785462770069 / 107374182400000000) * ((21 / 64) - t) * (t - (5 / 16)) ^ 4
          + (85313375678171449 / 10737418240000000000) * (t - (5 / 16)) ^ 5)
        (by ring) (by positivity)
    rcases le_or_gt t ((11 / 32) : ℝ) with h3 | h3
    · have hu : 0 ≤ (11 / 32) - t := by linarith
      have hv : 0 ≤ t - (21 / 64) := by linarith
      refine nonneg_of_mul_pos_eq (c := ((1 / 64) : ℝ) ^ 5) (by positivity)
        (rhs :=
          (85313375678171449 / 10737418240000000000) * ((11 / 32) - t) ^ 5
          + (64115521050470759 / 1073741824000000000) * ((11 / 32) - t) ^ 4 * (t - (21 / 64))
          + (47008062051198969 / 268435456000000000) * ((11 / 32) - t) ^ 3 * (t - (21 / 64)) ^ 2
          + (33230380998247079 / 134217728000000000) * ((11 / 32) - t) ^ 2 * (t - (21 / 64)) ^ 3
          + (22677973924796089 / 134217728000000000) * ((11 / 32) - t) * (t - (21 / 64)) ^ 4
          + (15009090524416999 / 335544320000000000) * (t - (21 / 64)) ^ 5)
        (by ring) (by positivity)
    rcases le_or_gt t ((3 / 8) : ℝ) with h4 | h4
    · have hu : 0 ≤ (3 / 8) - t := by linarith
      have hv : 0 ≤ t - (11 / 32) := by linarith
      refine nonneg_of_mul_pos_eq (c := ((1 / 32) : ℝ) ^ 5) (by positivity)
        (rhs :=
          (15009090524416999 / 335544320000000000) * ((3 / 8) - t) ^ 5
          + (5587324412113727 / 16777216000000000) * ((3 / 8) - t) ^ 4 * (t - (11 / 32))
          + (2015272010576471 / 2097152000000000) * ((3 / 8) - t) ^ 3 * (t - (11 / 32)) ^ 2
          + (703211173793583 / 524288000000000) * ((3 / 8) - t) ^ 2 * (t - (11 / 32)) ^ 3
          + (238181636489159 / 262144000000000) * ((3 / 8) - t) * (t - (11 / 32)) ^ 4
          + (78638948133407 / 327680000000000) * (t - (11 / 32)) ^ 5)
        (by ring) (by positivity)
    rcases le_or_gt t ((1 / 2) : ℝ) with h5 | h5
    · have hu : 0 ≤ (1 / 2) - t := by linarith
      have hv : 0 ≤ t - (3 / 8) := by linarith
      refine nonneg_of_mul_pos_eq (c := ((1 / 8) : ℝ) ^ 5) (by positivity)
        (rhs :=
          (78638948133407 / 327680000000000) * ((1 / 2) - t) ^ 5
          + (38753276044469 / 16384000000000) * ((1 / 2) - t) ^ 4 * (t - (3 / 8))
          + (17960532014823 / 2048000000000) * ((1 / 2) - t) ^ 3 * (t - (3 / 8)) ^ 2
          + (7799084004941 / 512000000000) * ((1 / 2) - t) ^ 2 * (t - (3 / 8)) ^ 3
          + (3211268001647 / 256000000000) * ((1 / 2) - t) * (t - (3 / 8)) ^ 4
          + (1268636000549 / 320000000000) * (t - (3 / 8)) ^ 5)
        (by ring) (by positivity)
    rcases le_or_gt t (1 : ℝ) with h6 | h6
    · have hu : 0 ≤ 1 - t := by linarith
      have hv : 0 ≤ t - (1 / 2) := by linarith
      refine nonneg_of_mul_pos_eq (c := ((1 / 2) : ℝ) ^ 5) (by positivity)
        (rhs :=
          (1268636000549 / 320000000000) * (1 - t) ^ 5
          + (1565956000549 / 32000000000) * (1 - t) ^ 4 * (t - (1 / 2))
          + (1850576000549 / 8000000000) * (1 - t) ^ 3 * (t - (1 / 2)) ^ 2
          + (2095016000549 / 4000000000) * (1 - t) ^ 2 * (t - (1 / 2)) ^ 3
          + (2291796000549 / 4000000000) * (1 - t) * (t - (1 / 2)) ^ 4
          + (2443436000549 / 10000000000) * (t - (1 / 2)) ^ 5)
        (by ring) (by positivity)
    have hu : 0 ≤ 2 - t := by linarith
    have hv : 0 ≤ t - 1 := by linarith
    refine nonneg_of_mul_pos_eq (c := (1 : ℝ) ^ 5) (by positivity)
      (rhs :=
        (2443436000549 / 10000000000) * (2 - t) ^ 5
        + (2519256000549 / 1000000000) * (2 - t) ^ 4 * (t - 1)
        + (2583791000549 / 250000000) * (2 - t) ^ 3 * (t - 1) ^ 2
        + (2637356000549 / 125000000) * (2 - t) ^ 2 * (t - 1) ^ 3
        + (2680891000549 / 125000000) * (2 - t) * (t - 1) ^ 4
        + (2715648500549 / 312500000) * (t - 1) ^ 5)
      (by ring) (by positivity)
  · have hge : (2 : ℝ) ≤ t := ht.le
    have hu : 0 ≤ t - 2 := by linarith [hge]
    refine nonneg_of_mul_pos_eq (c := 1) one_pos
      (rhs :=
      (2715648500549 / 312500000) + (2750406000549 / 125000000) * (t - 2)
      + (2776386000549 / 125000000) * (t - 2) ^ 2 + (2794841000549 / 250000000) * (t - 2) ^ 3
      + (2807336000549 / 1000000000) * (t - 2) ^ 4 + (2815436000549 / 10000000000) * (t
        - 2) ^ 5)
      (by ring) (by positivity)

/-! ### Degree-6 sharp conformal Bellman polynomial (`‖B‖_6 ≤ 38/5`) -/

def phi6 (a b : ℝ) : ℝ :=
  b ^ 6 - (226 / 25) * a ^ 2 * b ^ 4 - (421 / 25) * a ^ 3 * b ^ 3 - (123 / 10) * a ^ 4 * b ^ 2
    - (149 / 50) * a ^ 5 * b - (1 / 50) * a ^ 6

def phi6a1 (a b : ℝ) : ℝ :=
  -(452 / 25) * b ^ 4 - (1263 / 25) * a * b ^ 3 - (246 / 5) * a ^ 2 * b ^ 2
    - (149 / 10) * a ^ 3 * b - (3 / 25) * a ^ 4

def phi6aa (a b : ℝ) : ℝ :=
  -(452 / 25) * b ^ 4 - (2526 / 25) * a * b ^ 3 - (738 / 5) * a ^ 2 * b ^ 2
    - (298 / 5) * a ^ 3 * b - (3 / 5) * a ^ 4

def phi6ab (a b : ℝ) : ℝ :=
  -(1808 / 25) * a * b ^ 3 - (3789 / 25) * a ^ 2 * b ^ 2 - (492 / 5) * a ^ 3 * b
    - (149 / 10) * a ^ 4

def phi6b (a b : ℝ) : ℝ :=
  6 * b ^ 5 - (904 / 25) * a ^ 2 * b ^ 3 - (1263 / 25) * a ^ 3 * b ^ 2 - (123 / 5) * a ^ 4 * b
    - (149 / 50) * a ^ 5

def phi6bb (a b : ℝ) : ℝ :=
  30 * b ^ 4 - (2712 / 25) * a ^ 2 * b ^ 2 - (2526 / 25) * a ^ 3 * b - (123 / 5) * a ^ 4

private def A6 (t : ℝ) : ℝ :=
  -(452 / 25) - (2526 / 25) * t - (738 / 5) * t ^ 2 - (298 / 5) * t ^ 3 - (3 / 5) * t ^ 4

private def B6 (t : ℝ) : ℝ :=
  -(452 / 25) - (1263 / 25) * t - (246 / 5) * t ^ 2 - (149 / 10) * t ^ 3 - (3 / 25) * t ^ 4

private def C6 (t : ℝ) : ℝ :=
  -(1808 / 25) * t - (3789 / 25) * t ^ 2 - (492 / 5) * t ^ 3 - (149 / 10) * t ^ 4

private def D6 (t : ℝ) : ℝ :=
  30 - (2712 / 25) * t ^ 2 - (2526 / 25) * t ^ 3 - (123 / 5) * t ^ 4

private def E6 (t : ℝ) : ℝ :=
  6 - (904 / 25) * t ^ 2 - (1263 / 25) * t ^ 3 - (123 / 5) * t ^ 4 - (149 / 50) * t ^ 5

private lemma r1_lam4_6 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (3 / 2)) :
    0 ≤ -2 * A6 t + D6 t + E6 t := by
  unfold A6 D6 E6
  have hu : 0 ≤ (3 / 2) - t := by linarith
  refine nonneg_of_mul_pos_eq (c := ((3 / 2) : ℝ) ^ 6) (by positivity)
    (rhs :=
      (1804 / 25) * ((3 / 2) - t) ^ 6 + (18402 / 25) * ((3 / 2) - t) ^ 5 * t
      + (73419 / 25) * ((3 / 2) - t) ^ 4 * t ^ 2 + (228809 / 40) * ((3 / 2) - t) ^ 3 * t ^ 3
      + (1115103 / 200) * ((3 / 2) - t) ^ 2 * t ^ 4 + (3947721 / 1600) * ((3 / 2) - t) * t ^ 5
      + (542713 / 1600) * t ^ 6)
    (by ring) (by positivity)

private lemma r1_lam4_sub_4E_6 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (3 / 2)) :
    0 ≤ (-2 * A6 t + D6 t + E6 t) - 4 * E6 t := by
  unfold A6 D6 E6
  have hu : 0 ≤ (3 / 2) - t := by linarith
  refine nonneg_of_mul_pos_eq (c := ((3 / 2) : ℝ) ^ 6) (by positivity)
    (rhs :=
      (1204 / 25) * ((3 / 2) - t) ^ 6 + (14802 / 25) * ((3 / 2) - t) ^ 5 * t
      + (14511 / 5) * ((3 / 2) - t) ^ 4 * t ^ 2 + (1444801 / 200) * ((3 / 2) - t) ^ 3 * t ^ 3
      + (1942473 / 200) * ((3 / 2) - t) ^ 2 * t ^ 4 + (10812741 / 1600) * ((3 / 2) - t) * t ^ 5
      + (3058117 / 1600) * t ^ 6)
    (by ring) (by positivity)

private lemma r1_neg4B_sub_lam4_6 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (3 / 2)) :
    0 ≤ -4 * B6 t - (-2 * A6 t + D6 t + E6 t) := by
  unfold A6 B6 D6 E6
  have hu : 0 ≤ (3 / 2) - t := by linarith
  refine nonneg_of_mul_pos_eq (c := ((3 / 2) : ℝ) ^ 6) (by positivity)
    (rhs :=
      (4 / 25) * ((3 / 2) - t) ^ 6 + (24 / 25) * ((3 / 2) - t) ^ 5 * t
      + (2661 / 25) * ((3 / 2) - t) ^ 4 * t ^ 2 + (29189 / 40) * ((3 / 2) - t) ^ 3 * t ^ 3
      + (360633 / 200) * ((3 / 2) - t) ^ 2 * t ^ 4 + (2978727 / 1600) * ((3 / 2) - t) * t ^ 5
      + (1092199 / 1600) * t ^ 6)
    (by ring) (by positivity)

private lemma r1_mu4_pos_6 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (3 / 2)) :
    0 < -2 * A6 t - D6 t - E6 t := by
  unfold A6 D6 E6
  have hu : 0 ≤ (3 / 2) - t := by linarith
  refine pos_of_mul_pos_eq (c := ((3 / 2) : ℝ) ^ 6) (by positivity)
    (rhs :=
      (4 / 25) * ((3 / 2) - t) ^ 6 + ((7602 / 25) * ((3 / 2) - t) ^ 5 * t
      + (62691 / 25) * ((3 / 2) - t) ^ 4 * t ^ 2 + (316271 / 40) * ((3 / 2) - t) ^ 3 * t ^ 3
      + (2393607 / 200) * ((3 / 2) - t) ^ 2 * t ^ 4 + (13999191 / 1600) * ((3 / 2) - t) * t ^ 5)
      + (3975223 / 1600) * t ^ 6)
    (by ring)
    (by
      have h := pos_of_lo_le_hi (lo := 0) (hi := (3 / 2)) (d := 6) ht0 ht1
        (by norm_num) (c0 := (4 / 25)) (cd := (3975223 / 1600))
        (rest := (7602 / 25) * ((3 / 2) - t) ^ 5 * t + (62691 / 25) * ((3 / 2)
          - t) ^ 4 * t ^ 2 + (316271 / 40) * ((3 / 2) - t) ^ 3 * t ^ 3
          + (2393607 / 200) * ((3 / 2) - t) ^ 2 * t ^ 4 + (13999191 / 1600) * ((3 / 2)
          - t) * t ^ 5) (by norm_num) (by norm_num) (by positivity)
      simpa only [sub_zero] using h)

private lemma r1_quad_6 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ (3 / 2)) :
    0 ≤ (-2 * A6 t - D6 t - E6 t) ^ 2 - 8 * C6 t ^ 2 := by
  unfold A6 C6 D6 E6
  rcases le_or_gt t ((3 / 16) : ℝ) with h0 | h0
  · have hu : 0 ≤ (3 / 16) - t := by linarith
    refine nonneg_of_mul_pos_eq (c := ((3 / 16) : ℝ) ^ 12) (by positivity)
      (rhs :=
        (16 / 625) * ((3 / 16) - t) ^ 12 + (1554 / 125) * ((3 / 16) - t) ^ 11 * t
        + (1046739 / 10000) * ((3 / 16) - t) ^ 10 * t ^ 2
        + (123185231 / 320000) * ((3 / 16) - t) ^ 9 * t ^ 3
        + (1023225633 / 1280000) * ((3 / 16) - t) ^ 8 * t ^ 4
        + (166466291301 / 163840000) * ((3 / 16) - t) ^ 7 * t ^ 5
        + (8429594660349 / 10485760000) * ((3 / 16) - t) ^ 6 * t ^ 6
        + (16917065718669 / 41943040000) * ((3 / 16) - t) ^ 5 * t ^ 7
        + (467027714196819 / 2684354560000) * ((3 / 16) - t) ^ 4 * t ^ 8
        + (268307996570897 / 2147483648000) * ((3 / 16) - t) ^ 3 * t ^ 9
        + (49087153874792301 / 549755813888000) * ((3 / 16) - t) ^ 2 * t ^ 10
        + (9655222103150061 / 274877906944000) * ((3 / 16) - t) * t ^ 11
        + (15234179221612321 / 2748779069440000) * t ^ 12)
      (by ring) (by positivity)
  rcases le_or_gt t ((3 / 8) : ℝ) with h1 | h1
  · have hu : 0 ≤ (3 / 8) - t := by linarith
    have hv : 0 ≤ t - (3 / 16) := by linarith
    refine nonneg_of_mul_pos_eq (c := ((3 / 16) : ℝ) ^ 12) (by positivity)
      (rhs :=
        (15234179221612321 / 2748779069440000) * ((3 / 8) - t) ^ 12
        + (134534040143597547 / 1374389534720000) * ((3 / 8) - t) ^ 11 * (t - (3 / 16))
        + (2143110221186600829 / 2748779069440000) * ((3 / 8) - t) ^ 10 * (t - (3 / 16)) ^ 2
        + (101359479549760327 / 27487790694400) * ((3 / 8) - t) ^ 9 * (t - (3 / 16)) ^ 3
        + (7920156574811480949 / 687194767360000) * ((3 / 8) - t) ^ 8 * (t - (3 / 16)) ^ 4
        + (539111133341693307 / 21474836480000) * ((3 / 8) - t) ^ 7 * (t - (3 / 16)) ^ 5
        + (3362110380279834789 / 85899345920000) * ((3 / 8) - t) ^ 6 * (t - (3 / 16)) ^ 6
        + (946875958822823913 / 21474836480000) * ((3 / 8) - t) ^ 5 * (t - (3 / 16)) ^ 7
        + (766324401294714003 / 21474836480000) * ((3 / 8) - t) ^ 4 * (t - (3 / 16)) ^ 8
        + (108815604865507061 / 5368709120000) * ((3 / 8) - t) ^ 3 * (t - (3 / 16)) ^ 9
        + (82470776155384953 / 10737418240000) * ((3 / 8) - t) ^ 2 * (t - (3 / 16)) ^ 10
        + (4686531203657127 / 2684354560000) * ((3 / 8) - t) * (t - (3 / 16)) ^ 11
        + (483805220600737 / 2684354560000) * (t - (3 / 16)) ^ 12)
      (by ring) (by positivity)
  rcases le_or_gt t ((3 / 4) : ℝ) with h2 | h2
  · have hu : 0 ≤ (3 / 4) - t := by linarith
    have hv : 0 ≤ t - (3 / 8) := by linarith
    refine nonneg_of_mul_pos_eq (c := ((3 / 8) : ℝ) ^ 12) (by positivity)
      (rhs :=
        (483805220600737 / 2684354560000) * ((3 / 4) - t) ^ 12
        + (4021962767156139 / 1342177280000) * ((3 / 4) - t) ^ 11 * (t - (3 / 8))
        + (60540017750852349 / 2684354560000) * ((3 / 4) - t) ^ 10 * (t - (3 / 8)) ^ 2
        + (68249495986835599 / 671088640000) * ((3 / 4) - t) ^ 9 * (t - (3 / 8)) ^ 3
        + (205601278861779957 / 671088640000) * ((3 / 4) - t) ^ 8 * (t - (3 / 8)) ^ 4
        + (13637637914300811 / 20971520000) * ((3 / 4) - t) ^ 7 * (t - (3 / 8)) ^ 5
        + (83747209107134757 / 83886080000) * ((3 / 4) - t) ^ 6 * (t - (3 / 8)) ^ 6
        + (23448757720724937 / 20971520000) * ((3 / 4) - t) ^ 5 * (t - (3 / 8)) ^ 7
        + (19032516060819219 / 20971520000) * ((3 / 4) - t) ^ 4 * (t - (3 / 8)) ^ 8
        + (2731800436335221 / 5242880000) * ((3 / 4) - t) ^ 3 * (t - (3 / 8)) ^ 9
        + (2107662156955641 / 10485760000) * ((3 / 4) - t) ^ 2 * (t - (3 / 8)) ^ 10
        + (122698379600967 / 2621440000) * ((3 / 4) - t) * (t - (3 / 8)) ^ 11
        + (13049137761313 / 2621440000) * (t - (3 / 8)) ^ 12)
      (by ring) (by positivity)
  have hu : 0 ≤ (3 / 2) - t := by linarith
  have hv : 0 ≤ t - (3 / 4) := by linarith
  refine nonneg_of_mul_pos_eq (c := ((3 / 4) : ℝ) ^ 12) (by positivity)
    (rhs :=
      (13049137761313 / 2621440000) * ((3 / 2) - t) ^ 12
      + (112186100102667 / 1310720000) * ((3 / 2) - t) ^ 11 * (t - (3 / 4))
      + (1760756933511741 / 2621440000) * ((3 / 2) - t) ^ 10 * (t - (3 / 4)) ^ 2
      + (2085786365142559 / 655360000) * ((3 / 2) - t) ^ 9 * (t - (3 / 4)) ^ 3
      + (1329818742984897 / 131072000) * ((3 / 2) - t) ^ 8 * (t - (3 / 4)) ^ 4
      + (469587864107907 / 20480000) * ((3 / 2) - t) ^ 7 * (t - (3 / 4)) ^ 5
      + (3086282081676837 / 81920000) * ((3 / 2) - t) ^ 6 * (t - (3 / 4)) ^ 6
      + (928671014782809 / 20480000) * ((3 / 2) - t) ^ 5 * (t - (3 / 4)) ^ 7
      + (162505517651847 / 4096000) * ((3 / 2) - t) ^ 4 * (t - (3 / 4)) ^ 8
      + (125967192032693 / 5120000) * ((3 / 2) - t) ^ 3 * (t - (3 / 4)) ^ 9
      + (105078145895481 / 10240000) * ((3 / 2) - t) ^ 2 * (t - (3 / 4)) ^ 10
      + (6614518968471 / 2560000) * ((3 / 2) - t) * (t - (3 / 4)) ^ 11
      + (760136437681 / 2560000) * (t - (3 / 4)) ^ 12)
    (by ring) (by positivity)

private lemma r2_negA_pos_6 {t : ℝ} (ht : (3 / 2) ≤ t) : 0 < -A6 t := by
  unfold A6
  have hu : 0 ≤ t - (3 / 2) := by linarith
  refine pos_of_mul_pos_eq (c := 1) one_pos
    (rhs :=
    (282371 / 400) + (23856 / 25) * (t - (3 / 2)) + (4239 / 10) * (t - (3 / 2)) ^ 2
    + (316 / 5) * (t - (3 / 2)) ^ 3 + (3 / 5) * (t - (3 / 2)) ^ 4)
    (by ring) (by positivity)

private lemma r2_negB_nonneg_6 {t : ℝ} (ht : (3 / 2) ≤ t) : 0 ≤ -B6 t := by
  unfold B6
  have hu : 0 ≤ t - (3 / 2) := by linarith
  refine nonneg_of_mul_pos_eq (c := 1) one_pos
    (rhs :=
    (51091 / 200) + (60063 / 200) * (t - (3 / 2)) + (11787 / 100) * (t - (3 / 2)) ^ 2
    + (781 / 50) * (t - (3 / 2)) ^ 3 + (3 / 25) * (t - (3 / 2)) ^ 4)
    (by ring) (by positivity)

private lemma r2_negE_nonneg_6 {t : ℝ} (ht : (3 / 2) ≤ t) : 0 ≤ -E6 t := by
  unfold E6
  have hu : 0 ≤ t - (3 / 2) := by linarith
  refine nonneg_of_mul_pos_eq (c := 1) one_pos
    (rhs :=
    (628851 / 1600) + (685617 / 800) * (t - (3 / 2)) + (27847 / 40) * (t - (3 / 2)) ^ 2
    + (26517 / 100) * (t - (3 / 2)) ^ 3 + (939 / 20) * (t - (3 / 2)) ^ 4
    + (149 / 50) * (t - (3 / 2)) ^ 5)
    (by ring) (by positivity)

private lemma r2_quad_6 {t : ℝ} (ht : (3 / 2) ≤ t) :
    0 ≤ (-A6 t) * (-D6 t - E6 t) - C6 t ^ 2 := by
  unfold A6 C6 D6 E6
  have hu : 0 ≤ t - (3 / 2) := by linarith
  refine nonneg_of_mul_pos_eq (c := 1) one_pos
    (rhs :=
    (3637492479 / 160000) + (12009889119 / 64000) * (t - (3 / 2))
    + (7440545207 / 20000) * (t - (3 / 2)) ^ 2 + (6861850581 / 20000) * (t - (3 / 2)) ^ 3
    + (108463713 / 625) * (t - (3 / 2)) ^ 4 + (497946497 / 10000) * (t - (3 / 2)) ^ 5
    + (9532869 / 1250) * (t - (3 / 2)) ^ 6 + (124257 / 250) * (t - (3 / 2)) ^ 7
    + (1157 / 125) * (t - (3 / 2)) ^ 8 + (447 / 250) * (t - (3 / 2)) ^ 9)
    (by ring) (by positivity)

private lemma maj_1d_6 {t : ℝ} (ht0 : 0 ≤ t) :
    0 ≤ (233 / 100) * phi6 t 1 - 1 + (19 / 5) ^ 6 * t ^ 6 := by
  unfold phi6
  rcases le_or_gt t ((3 / 2) : ℝ) with ht | ht
  · rcases le_or_gt t ((3 / 16) : ℝ) with h0 | h0
    · have hu : 0 ≤ (3 / 16) - t := by linarith
      refine nonneg_of_mul_pos_eq (c := ((3 / 16) : ℝ) ^ 6) (by positivity)
        (rhs :=
          (133 / 100) * ((3 / 16) - t) ^ 6 + (399 / 50) * ((3 / 16) - t) ^ 5 * t
          + (6147039 / 320000) * ((3 / 16) - t) ^ 4 * t ^ 2
          + (239404481 / 10240000) * ((3 / 16) - t) ^ 3 * t ^ 3
          + (963092733 / 65536000) * ((3 / 16) - t) ^ 2 * t ^ 4
          + (21860736537 / 5242880000) * ((3 / 16) - t) * t ^ 5
          + (890558208767 / 2097152000000) * t ^ 6)
        (by ring) (by positivity)
    rcases le_or_gt t ((15 / 64) : ℝ) with h1 | h1
    · have hu : 0 ≤ (15 / 64) - t := by linarith
      have hv : 0 ≤ t - (3 / 16) := by linarith
      refine nonneg_of_mul_pos_eq (c := ((3 / 64) : ℝ) ^ 6) (by positivity)
        (rhs :=
          (890558208767 / 2097152000000) * ((15 / 64) - t) ^ 6
          + (1797245164821 / 838860800000) * ((15 / 64) - t) ^ 5 * (t - (3 / 16))
          + (1169367442989 / 268435456000) * ((15 / 64) - t) ^ 4 * (t - (3 / 16)) ^ 2
          + (6076711796287 / 1342177280000) * ((15 / 64) - t) ^ 3 * (t - (3 / 16)) ^ 3
          + (53851789049961 / 21474836480000) * ((15 / 64) - t) ^ 2 * (t - (3 / 16)) ^ 4
          + (5961574871661 / 8589934592000) * ((15 / 64) - t) * (t - (3 / 16)) ^ 5
          + (1037432006807 / 13743895347200) * (t - (3 / 16)) ^ 6)
        (by ring) (by positivity)
    rcases le_or_gt t ((33 / 128) : ℝ) with h2 | h2
    · have hu : 0 ≤ (33 / 128) - t := by linarith
      have hv : 0 ≤ t - (15 / 64) := by linarith
      refine nonneg_of_mul_pos_eq (c := ((3 / 128) : ℝ) ^ 6) (by positivity)
        (rhs :=
          (1037432006807 / 13743895347200) * ((33 / 128) - t) ^ 6
          + (22838140819671 / 68719476736000) * ((33 / 128) - t) ^ 5 * (t - (15 / 64))
          + (786016724776401 / 1374389534720000) * ((33 / 128) - t) ^ 4 * (t - (15 / 64)) ^ 2
          + (66378391582897 / 137438953472000) * ((33 / 128) - t) ^ 3 * (t - (15 / 64)) ^ 3
          + (1150980680370801 / 5497558138880000) * ((33 / 128) - t) ^ 2 * (t - (15 / 64)) ^ 4
          + (1337834030621631 / 27487790694400000) * ((33 / 128) - t) * (t - (15 / 64)) ^ 5
          + (3973609648799687 / 549755813888000000) * (t - (15 / 64)) ^ 6)
        (by ring) (by positivity)
    rcases le_or_gt t ((9 / 32) : ℝ) with h3 | h3
    · have hu : 0 ≤ (9 / 32) - t := by linarith
      have hv : 0 ≤ t - (33 / 128) := by linarith
      refine nonneg_of_mul_pos_eq (c := ((3 / 128) : ℝ) ^ 6) (by positivity)
        (rhs :=
          (3973609648799687 / 549755813888000000) * ((9 / 32) - t) ^ 6
          + (2615829396645453 / 68719476736000000) * ((9 / 32) - t) ^ 5 * (t - (33 / 128))
          + (1074348010509189 / 6871947673600000) * ((9 / 32) - t) ^ 4 * (t - (33 / 128)) ^ 2
          + (172485388496639 / 429496729600000) * ((9 / 32) - t) ^ 3 * (t - (33 / 128)) ^ 3
          + (231883430881461 / 429496729600000) * ((9 / 32) - t) ^ 2 * (t - (33 / 128)) ^ 4
          + (94870907161773 / 268435456000000) * ((9 / 32) - t) * (t - (33 / 128)) ^ 5
          + (12029194986743 / 134217728000000) * (t - (33 / 128)) ^ 6)
        (by ring) (by positivity)
    rcases le_or_gt t ((3 / 8) : ℝ) with h4 | h4
    · have hu : 0 ≤ (3 / 8) - t := by linarith
      have hv : 0 ≤ t - (9 / 32) := by linarith
      refine nonneg_of_mul_pos_eq (c := ((3 / 32) : ℝ) ^ 6) (by positivity)
        (rhs :=
          (12029194986743 / 134217728000000) * ((3 / 8) - t) ^ 6
          + (21391754409843 / 16777216000000) * ((3 / 8) - t) ^ 5 * (t - (9 / 32))
          + (11585248954341 / 1677721600000) * ((3 / 8) - t) ^ 4 * (t - (9 / 32)) ^ 2
          + (1856382190769 / 104857600000) * ((3 / 8) - t) ^ 3 * (t - (9 / 32)) ^ 3
          + (2449321688229 / 104857600000) * ((3 / 8) - t) ^ 2 * (t - (9 / 32)) ^ 4
          + (1010972866803 / 65536000000) * ((3 / 8) - t) * (t - (9 / 32)) ^ 5
          + (132829386167 / 32768000000) * (t - (9 / 32)) ^ 6)
        (by ring) (by positivity)
    rcases le_or_gt t ((3 / 4) : ℝ) with h5 | h5
    · have hu : 0 ≤ (3 / 4) - t := by linarith
      have hv : 0 ≤ t - (3 / 8) := by linarith
      refine nonneg_of_mul_pos_eq (c := ((3 / 8) : ℝ) ^ 6) (by positivity)
        (rhs :=
          (132829386167 / 32768000000) * ((3 / 4) - t) ^ 6
          + (490733962851 / 8192000000) * ((3 / 4) - t) ^ 5 * (t - (3 / 8))
          + (575449245681 / 1638400000) * ((3 / 4) - t) ^ 4 * (t - (3 / 8)) ^ 2
          + (214947231397 / 204800000) * ((3 / 4) - t) ^ 3 * (t - (3 / 8)) ^ 3
          + (698077275261 / 409600000) * ((3 / 4) - t) ^ 2 * (t - (3 / 8)) ^ 4
          + (737194475451 / 512000000) * ((3 / 4) - t) * (t - (3 / 8)) ^ 5
          + (255020473667 / 512000000) * (t - (3 / 8)) ^ 6)
        (by ring) (by positivity)
    have hu : 0 ≤ (3 / 2) - t := by linarith
    have hv : 0 ≤ t - (3 / 4) := by linarith
    refine nonneg_of_mul_pos_eq (c := ((3 / 4) : ℝ) ^ 6) (by positivity)
      (rhs :=
        (255020473667 / 512000000) * ((3 / 2) - t) ^ 6
        + (48687180861 / 8000000) * ((3 / 2) - t) ^ 5 * (t - (3 / 4))
        + (790115802891 / 25600000) * ((3 / 2) - t) ^ 4 * (t - (3 / 4)) ^ 2
        + (133130444021 / 1600000) * ((3 / 2) - t) ^ 3 * (t - (3 / 4)) ^ 3
        + (805405845741 / 6400000) * ((3 / 2) - t) ^ 2 * (t - (3 / 4)) ^ 4
        + (202595932119 / 2000000) * ((3 / 2) - t) * (t - (3 / 4)) ^ 5
        + (271356928517 / 8000000) * (t - (3 / 4)) ^ 6)
      (by ring) (by positivity)
  · have hge : ((3 / 2) : ℝ) ≤ t := ht.le
    have hu : 0 ≤ t - (3 / 2) := by linarith [hge]
    refine nonneg_of_mul_pos_eq (c := 1) one_pos
      (rhs :=
      (271356928517 / 8000000) + (136292973771 / 1000000) * (t - (3 / 2))
      + (91128230449 / 400000) * (t - (3 / 2)) ^ 2 + (1267922767 / 6250) * (t - (3 / 2)) ^ 3
      + (10153679571 / 100000) * (t - (3 / 2)) ^ 4 + (1693191541 / 62500) * (t - (3 / 2)) ^ 5
      + (376361223 / 125000) * (t - (3 / 2)) ^ 6)
      (by ring) (by positivity)


lemma smoothForm_nonpos_5 {a b X Y m s σ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hs : 0 ≤ s) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hm : m ^ 2 ≤ (1 - σ) * X * s) (hsub : 2 * s ≤ X + Y) :
    phi5aa a b * X + phi5a1 a b * Y + 2 * phi5ab a b * m +
      ((1 - σ) * phi5bb a b + (1 + σ) * (phi5b a b / b)) * s ≤ 0 := by
  set t := a / b with ht_def
  have ht0 : 0 ≤ t := div_nonneg ha.le hb.le
  have hA : phi5aa a b = b ^ 3 * A5 t := by
    unfold phi5aa A5; rw [ht_def]; field_simp
  have hB : phi5a1 a b = b ^ 3 * B5 t := by
    unfold phi5a1 B5; rw [ht_def]; field_simp
  have hC : phi5ab a b = b ^ 3 * C5 t := by
    unfold phi5ab C5; rw [ht_def]; field_simp
  have hD : phi5bb a b = b ^ 3 * D5 t := by
    unfold phi5bb D5; rw [ht_def]; field_simp
  have hE : phi5b a b / b = b ^ 3 * E5 t := by
    unfold phi5b E5; rw [ht_def]; field_simp
  rw [hA, hB, hC, hD, hE]
  have hfac : b ^ 3 * A5 t * X + b ^ 3 * B5 t * Y + 2 * (b ^ 3 * C5 t) * m +
      ((1 - σ) * (b ^ 3 * D5 t) + (1 + σ) * (b ^ 3 * E5 t)) * s =
      b ^ 3 * (A5 t * X + B5 t * Y + 2 * C5 t * m +
        ((1 - σ) * D5 t + (1 + σ) * E5 t) * s) := by ring
  rw [hfac]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  rcases le_or_gt t 2 with ht1 | ht1
  · refine smoothForm_nonpos_of_dual hX hY hs hσ0 hσ1 hm hsub
      (lam := (-2 * A5 t + D5 t + E5 t) / 4) (mu := (-2 * A5 t - D5 t - E5 t) / 4)
      (by linarith [r1_lam4_5 ht0 ht1]) (by linarith [r1_mu4_pos_5 ht0 ht1])
      (by ring_nf; linarith) (by linarith [r1_neg4B_sub_lam4_5 ht0 ht1])
      (by linarith [r1_lam4_sub_4E_5 ht0 ht1]) (by nlinarith [r1_quad_5 ht0 ht1])
  · refine smoothForm_nonpos_of_dual hX hY hs hσ0 hσ1 hm hsub
      (lam := 0) (mu := -A5 t) le_rfl (r2_negA_pos_5 ht1.le)
      (by ring_nf; linarith) (by linarith [r2_negB_nonneg_5 ht1.le])
      (by linarith [r2_negE_nonneg_5 ht1.le]) (by nlinarith [r2_quad_5 ht1.le])

lemma majorizes_5 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ (5 : ℝ) - (309 / 100 : ℝ) ^ (5 : ℝ) * a ^ (5 : ℝ) ≤ 2 * phi5 a b := by
  have h5 : (5 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
  rw [h5, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
  rcases hb.eq_or_lt with rfl | hbpos
  · unfold phi5
    have hpow : (0 : ℝ) ^ 5 = 0 := by norm_num
    have ha5 : 0 ≤ a ^ 5 := pow_nonneg ha 5
    nlinarith
  · set t := a / b with ht_def
    have ht0 : 0 ≤ t := div_nonneg ha hbpos.le
    have h1 := maj_1d_5 ht0
    have hmul : 0 ≤ b ^ 5 * (2 * phi5 t 1 - 1 + (309 / 100 : ℝ) ^ 5 * t ^ 5) :=
      mul_nonneg (by positivity) h1
    have heq : b ^ 5 * (2 * phi5 t 1 - 1 + (309 / 100 : ℝ) ^ 5 * t ^ 5) =
        2 * phi5 a b - (b ^ 5 - (309 / 100 : ℝ) ^ 5 * a ^ 5) := by
      unfold phi5; rw [ht_def]; field_simp; ring
    linarith

/-- **Degree-5 polynomial conformal Bellman function**, certifying `‖B‖₅ ≤ 309/50 = 6.18`. -/
def bellman5 : ConformalBellman 5 (309 / 100) where
  Φ := phi5
  Φa1 := phi5a1
  Φaa := phi5aa
  Φab := phi5ab
  Φb := phi5b
  Φbb := phi5bb
  lam := 2
  hlam := by norm_num
  hK := by norm_num
  hp := by norm_num
  cont_Φ := by unfold phi5; fun_prop
  cont_Φa1 := fun _ _ _ _ => by unfold phi5a1; fun_prop
  cont_Φaa := fun _ _ _ _ => by unfold phi5aa; fun_prop
  cont_Φab := fun _ _ _ _ => by unfold phi5ab; fun_prop
  cont_Φb := fun _ _ _ _ => by unfold phi5b; fun_prop
  cont_Φbb := fun _ _ _ _ => by unfold phi5bb; fun_prop
  deriv_Φ := fun hf hg _ _ => by
    unfold phi5 phi5a1 phi5b
    have h := ((((hg.pow 5).sub (((hf.pow 2).mul (hg.pow 3)).const_mul (313 / 50 : ℝ))).sub
      (((hf.pow 3).mul (hg.pow 2)).const_mul (879 / 100 : ℝ))).sub
      (((hf.pow 4).mul hg).const_mul (81 / 20 : ℝ))).sub ((hf.pow 5).const_mul (2 / 25 : ℝ))
    convert h using 1
    · ext s; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring
    · simp only [Pi.pow_apply]; ring
  deriv_Φa := fun hf hg _ _ => by
    unfold phi5a1 phi5aa phi5ab
    have h := ((((hf.mul (hg.pow 3)).const_mul (-(313 / 25 : ℝ))).sub
      (((hf.pow 2).mul (hg.pow 2)).const_mul (2637 / 100 : ℝ))).sub
      (((hf.pow 3).mul hg).const_mul (81 / 5 : ℝ))).sub ((hf.pow 4).const_mul (2 / 5 : ℝ))
    convert h using 1
    · ext s; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring
    · simp only [Pi.pow_apply]; ring
  deriv_Φb := fun hf hg _ _ => by
    unfold phi5b phi5ab phi5bb
    have h := ((((hg.pow 4).const_mul (5 : ℝ)).sub
      (((hf.pow 2).mul (hg.pow 2)).const_mul (939 / 50 : ℝ))).sub
      (((hf.pow 3).mul hg).const_mul (879 / 50 : ℝ))).sub ((hf.pow 4).const_mul (81 / 20 : ℝ))
    convert h using 1
    · ext s; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring
    · simp only [Pi.pow_apply]; ring
  smoothForm_nonpos := smoothForm_nonpos_5
  majorizes := majorizes_5
  zero_right_nonpos := fun a ha => by unfold phi5; nlinarith [pow_nonneg ha 5]

/-- **Sharp `L⁵` bound for the Beurling–Ahlfors transform:** `‖B‖₅ ≤ 309/50 = 6.18`
(improving Bañuelos–Janakiraman's `√40 ≈ 6.3246`). -/
theorem isBound_five_sharp : IsBound 5 (309 / 50) := by
  have h := bellman5.isBound_two_mul
  rwa [show (2 * (309 / 100 : ℝ)) = 309 / 50 by norm_num] at h

lemma smoothForm_nonpos_6 {a b X Y m s σ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hs : 0 ≤ s) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hm : m ^ 2 ≤ (1 - σ) * X * s) (hsub : 2 * s ≤ X + Y) :
    phi6aa a b * X + phi6a1 a b * Y + 2 * phi6ab a b * m +
      ((1 - σ) * phi6bb a b + (1 + σ) * (phi6b a b / b)) * s ≤ 0 := by
  set t := a / b with ht_def
  have ht0 : 0 ≤ t := div_nonneg ha.le hb.le
  have hA : phi6aa a b = b ^ 4 * A6 t := by
    unfold phi6aa A6; rw [ht_def]; field_simp
  have hB : phi6a1 a b = b ^ 4 * B6 t := by
    unfold phi6a1 B6; rw [ht_def]; field_simp
  have hC : phi6ab a b = b ^ 4 * C6 t := by
    unfold phi6ab C6; rw [ht_def]; field_simp
  have hD : phi6bb a b = b ^ 4 * D6 t := by
    unfold phi6bb D6; rw [ht_def]; field_simp
  have hE : phi6b a b / b = b ^ 4 * E6 t := by
    unfold phi6b E6; rw [ht_def]; field_simp
  rw [hA, hB, hC, hD, hE]
  have hfac : b ^ 4 * A6 t * X + b ^ 4 * B6 t * Y + 2 * (b ^ 4 * C6 t) * m +
      ((1 - σ) * (b ^ 4 * D6 t) + (1 + σ) * (b ^ 4 * E6 t)) * s =
      b ^ 4 * (A6 t * X + B6 t * Y + 2 * C6 t * m +
        ((1 - σ) * D6 t + (1 + σ) * E6 t) * s) := by ring
  rw [hfac]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  rcases le_or_gt t (3 / 2 : ℝ) with ht1 | ht1
  · refine smoothForm_nonpos_of_dual hX hY hs hσ0 hσ1 hm hsub
      (lam := (-2 * A6 t + D6 t + E6 t) / 4) (mu := (-2 * A6 t - D6 t - E6 t) / 4)
      (by linarith [r1_lam4_6 ht0 ht1]) (by linarith [r1_mu4_pos_6 ht0 ht1])
      (by ring_nf; linarith) (by linarith [r1_neg4B_sub_lam4_6 ht0 ht1])
      (by linarith [r1_lam4_sub_4E_6 ht0 ht1]) (by nlinarith [r1_quad_6 ht0 ht1])
  · refine smoothForm_nonpos_of_dual hX hY hs hσ0 hσ1 hm hsub
      (lam := 0) (mu := -A6 t) le_rfl (r2_negA_pos_6 ht1.le)
      (by ring_nf; linarith) (by linarith [r2_negB_nonneg_6 ht1.le])
      (by linarith [r2_negE_nonneg_6 ht1.le]) (by nlinarith [r2_quad_6 ht1.le])

lemma majorizes_6 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b ^ (6 : ℝ) - (19 / 5 : ℝ) ^ (6 : ℝ) * a ^ (6 : ℝ) ≤ (233 / 100 : ℝ) * phi6 a b := by
  have h6 : (6 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
  rw [h6, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
  rcases hb.eq_or_lt with rfl | hbpos
  · unfold phi6
    have ha6 : 0 ≤ a ^ 6 := pow_nonneg ha 6
    nlinarith
  · set t := a / b with ht_def
    have ht0 : 0 ≤ t := div_nonneg ha hbpos.le
    have h1 := maj_1d_6 ht0
    have hmul : 0 ≤ b ^ 6 * ((233 / 100 : ℝ) * phi6 t 1 - 1 + (19 / 5 : ℝ) ^ 6 * t ^ 6) :=
      mul_nonneg (by positivity) h1
    have heq : b ^ 6 * ((233 / 100 : ℝ) * phi6 t 1 - 1 + (19 / 5 : ℝ) ^ 6 * t ^ 6) =
        (233 / 100 : ℝ) * phi6 a b - (b ^ 6 - (19 / 5 : ℝ) ^ 6 * a ^ 6) := by
      unfold phi6; rw [ht_def]; field_simp; ring
    linarith

/-- **Degree-6 polynomial conformal Bellman function**, certifying `‖B‖₆ ≤ 38/5 = 7.60`. -/
def bellman6 : ConformalBellman 6 (19 / 5) where
  Φ := phi6
  Φa1 := phi6a1
  Φaa := phi6aa
  Φab := phi6ab
  Φb := phi6b
  Φbb := phi6bb
  lam := 233 / 100
  hlam := by norm_num
  hK := by norm_num
  hp := by norm_num
  cont_Φ := by unfold phi6; fun_prop
  cont_Φa1 := fun _ _ _ _ => by unfold phi6a1; fun_prop
  cont_Φaa := fun _ _ _ _ => by unfold phi6aa; fun_prop
  cont_Φab := fun _ _ _ _ => by unfold phi6ab; fun_prop
  cont_Φb := fun _ _ _ _ => by unfold phi6b; fun_prop
  cont_Φbb := fun _ _ _ _ => by unfold phi6bb; fun_prop
  deriv_Φ := fun hf hg _ _ => by
    unfold phi6 phi6a1 phi6b
    have h := (((((hg.pow 6).sub (((hf.pow 2).mul (hg.pow 4)).const_mul (226 / 25 : ℝ))).sub
      (((hf.pow 3).mul (hg.pow 3)).const_mul (421 / 25 : ℝ))).sub
      (((hf.pow 4).mul (hg.pow 2)).const_mul (123 / 10 : ℝ))).sub
      (((hf.pow 5).mul hg).const_mul (149 / 50 : ℝ))).sub ((hf.pow 6).const_mul (1 / 50 : ℝ))
    convert h using 1
    · ext s; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring
    · simp only [Pi.pow_apply]; ring
  deriv_Φa := fun hf hg _ _ => by
    unfold phi6a1 phi6aa phi6ab
    have h := (((((hf.mul (hg.pow 4)).const_mul (-(452 / 25 : ℝ))).sub
      (((hf.pow 2).mul (hg.pow 3)).const_mul (1263 / 25 : ℝ))).sub
      (((hf.pow 3).mul (hg.pow 2)).const_mul (246 / 5 : ℝ))).sub
      (((hf.pow 4).mul hg).const_mul (149 / 10 : ℝ))).sub ((hf.pow 5).const_mul (3 / 25 : ℝ))
    convert h using 1
    · ext s; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring
    · simp only [Pi.pow_apply]; ring
  deriv_Φb := fun hf hg _ _ => by
    unfold phi6b phi6ab phi6bb
    have h := (((((hg.pow 5).const_mul (6 : ℝ)).sub
      (((hf.pow 2).mul (hg.pow 3)).const_mul (904 / 25 : ℝ))).sub
      (((hf.pow 3).mul (hg.pow 2)).const_mul (1263 / 25 : ℝ))).sub
      (((hf.pow 4).mul hg).const_mul (123 / 5 : ℝ))).sub ((hf.pow 5).const_mul (149 / 50 : ℝ))
    convert h using 1
    · ext s; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring
    · simp only [Pi.pow_apply]; ring
  smoothForm_nonpos := smoothForm_nonpos_6
  majorizes := majorizes_6
  zero_right_nonpos := fun a ha => by unfold phi6; nlinarith [pow_nonneg ha 6]

/-- **Sharp `L⁶` bound for the Beurling–Ahlfors transform:** `‖B‖₆ ≤ 38/5 = 7.60`
(improving Bañuelos–Janakiraman's `√60 ≈ 7.7460`). -/
theorem isBound_six_sharp : IsBound 6 (38 / 5) := by
  have h := bellman6.isBound_two_mul
  rwa [show (2 * (19 / 5 : ℝ)) = 38 / 5 by norm_num] at h

end MathlibExt.Probability.Martingale.ConformalBellmanSharp
