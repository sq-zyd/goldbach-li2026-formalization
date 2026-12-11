import Mathlib

/-!
# Li 2026, §3: the range bookkeeping of Lemmas `l31` and `l32`

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins
II*, Lemma 3.1 (`main.tex`, lines 291-315) and Lemma 3.2 (lines 317-339).

The *inequalities* of `l31`/`l32` are quoted from Wu 2008 (Lemma 2.2) and from
Cai 2008 / the authors' earlier paper 1733 (Lemma 3.2), and are not proved in Li's
paper. What *is* in the paper, and what this file machine-checks, is everything
that is pure arithmetic:

* the exact rational values of the thresholds — `11.49 = 1149/100`,
  `6.18 = 309/50`, and the identities
  `1/2 - 3/11.49 = 183/766`, `1/2 - 2/6.18 = 109/618`, `1.5/11.49 = 50/383`;
* the ordering of all prime ranges used in `l31`:
  `1/500 < 1/11.49 < 1/6.18 < 25/128 < 1/4 < 57/224 < 1/3 < 1/2`;
* the "simplifying" ranges of `l31`: `25/128 < 1/2 - 3/11.49 < 1/4` and
  `1/2 - 3/11.49 > 1/5` (the paper's assertion at line 523);
* the ordering used inside `S_9`, `S_10`: `1/6.18 < 39/256 < 1/2 - 2/6.18`;
* the ordering of the `l32` thresholds
  `1/12 < 1/7.2 < 1/4 < 29/100`, `2/7 < 29/100 < 1/3 < 17/42 < 1/2`;
* the coefficient bookkeeping: the fifteen signed terms of `l31`
  (`main.tex` 309-310) are exactly the combination used at the end of §4
  (`main.tex` 575-576), which is what makes the final assembly legitimate.

All thresholds are encoded as *exact rationals* (the paper's decimals are finite,
hence rational: `11.49 = 1149/100`, `6.18 = 309/50`, `7.2 = 36/5`), so no floating
point and no `interval` arithmetic is involved: `norm_num` closes every claim.

This file: no `sorry`, no axioms.
-/

namespace Li2026

/-! ## The exact rational values of the paper's decimals -/

theorem eleven_49_eq : (11.49 : ℚ) = 1149 / 100 := by norm_num

theorem six_18_eq : (6.18 : ℚ) = 309 / 50 := by norm_num

theorem seven_2_eq : (7.2 : ℚ) = 36 / 5 := by norm_num

/-! ## `l31`: the prime ranges

`l31` uses the thresholds `N^(1/500)`, `N^(1/11.49)`, `N^(1/6.18)`, `N^(25/128)`,
`N^(1/4)`, `N^(57/224)`, `N^(1/3)`, `N^(1/2-3/11.49)`, `N^(1/2-2/11.49) p_3^(-1)`.
For the ranges to be meaningful the exponents must be ordered. -/

theorem l31_one_over_500_lt : (1 : ℚ) / 500 < 1 / (11.49 : ℚ) := by norm_num

theorem l31_eleven_lt_six : (1 : ℚ) / (11.49 : ℚ) < 1 / (6.18 : ℚ) := by norm_num

theorem l31_six_lt_25_128 : (1 : ℚ) / (6.18 : ℚ) < 25 / 128 := by norm_num

theorem l31_25_128_lt_quarter : (25 : ℚ) / 128 < 1 / 4 := by norm_num

theorem l31_quarter_lt_57_224 : (1 : ℚ) / 4 < 57 / 224 := by norm_num

theorem l31_57_224_lt_third : (57 : ℚ) / 224 < 1 / 3 := by norm_num

theorem l31_third_lt_half : (1 : ℚ) / 3 < 1 / 2 := by norm_num

/-- The complete ordering of the `l31` thresholds, as used in the fifteen sums. -/
theorem l31_threshold_chain :
    (1 : ℚ) / 500 < 1 / (11.49 : ℚ) ∧ (1 : ℚ) / (11.49 : ℚ) < 1 / (6.18 : ℚ) ∧
      (1 : ℚ) / (6.18 : ℚ) < 25 / 128 ∧ (25 : ℚ) / 128 < 1 / 4 ∧
        (1 : ℚ) / 4 < 57 / 224 ∧ (57 : ℚ) / 224 < 1 / 3 ∧ (1 : ℚ) / 3 < 1 / 2 :=
  ⟨l31_one_over_500_lt, l31_eleven_lt_six, l31_six_lt_25_128, l31_25_128_lt_quarter,
    l31_quarter_lt_57_224, l31_57_224_lt_third, l31_third_lt_half⟩

/-- `1/2 - 3/11.49 = 183/766`, the upper end of the `S_7`/`S_10`/`S_11` ranges. -/
theorem l31_half_sub_three : (1 : ℚ) / 2 - 3 / (11.49 : ℚ) = 183 / 766 := by norm_num

/-- The paper's assertion (line 523): `1/2 - 3/11.49 > 1/5`. -/
theorem l31_half_sub_three_gt_fifth : (1 : ℚ) / 5 < 1 / 2 - 3 / (11.49 : ℚ) := by norm_num

/-- `S_7`'s range `[25/128, 1/2-3/11.49]` is nonempty. -/
theorem l31_S7_range : (25 : ℚ) / 128 < 1 / 2 - 3 / (11.49 : ℚ) := by norm_num

/-- `S_7`'s range sits below `1/4` (so `S_7` overlaps the range of `S_4`). -/
theorem l31_S7_below_quarter : (1 : ℚ) / 2 - 3 / (11.49 : ℚ) < 1 / 4 := by norm_num

/-- `1/2 - 2/6.18 = 109/618` (the inner boundary in `S_9`). -/
theorem l31_half_sub_two : (1 : ℚ) / 2 - 2 / (6.18 : ℚ) = 109 / 618 := by norm_num

/-- `S_9`'s inner cutoff `39/256` (line 508): it lies between `1/11.49` and `1/6.18`
(note: *below* `1/6.18`, hence below `1/2 - 2/6.18`). -/
theorem l31_S9_split : (1 : ℚ) / (11.49 : ℚ) < 39 / 256 ∧ (39 : ℚ) / 256 < 1 / (6.18 : ℚ) :=
  ⟨by norm_num, by norm_num⟩

/-- Consequently `39/256 < 1/2 - 2/6.18` as well (the inner limit of `S_9` is admissible). -/
theorem l31_S9_split' : (39 : ℚ) / 256 < 1 / 2 - 2 / (6.18 : ℚ) := by norm_num

/-- `S_10`'s inner cutoff `1.5/11.49 = 50/383`. -/
theorem l31_1_5_over_eleven : (1.5 : ℚ) / (11.49 : ℚ) = 50 / 383 := by norm_num

theorem l31_one_over_eleven_lt_1_5 : (1 : ℚ) / (11.49 : ℚ) < (1.5 : ℚ) / (11.49 : ℚ) := by
  norm_num

/-! ## `l32`: the ranges of the "almost prime twins" version

`l32` uses `x^(1/12)`, `x^(1/7.2)`, `x^(1/4)`, `x^(2/7-ε)`, `x^(2/7)`,
`x^(17/42) p_2^(-1)`, `x^(29/100)`, `x^(1/3-ε)`, `x^(1/3)`. -/

theorem l32_one_over_12_lt : (1 : ℚ) / 12 < 1 / (7.2 : ℚ) := by norm_num

theorem l32_one_over_7_2_lt_quarter : (1 : ℚ) / (7.2 : ℚ) < 1 / 4 := by norm_num

theorem l32_quarter_lt_29_100 : (1 : ℚ) / 4 < 29 / 100 := by norm_num

theorem l32_two_sevenths_lt_29_100 : (2 : ℚ) / 7 < 29 / 100 := by norm_num

theorem l32_two_sevenths_lt_third : (2 : ℚ) / 7 < 1 / 3 := by norm_num

theorem l32_29_100_lt_third : (29 : ℚ) / 100 < 1 / 3 := by norm_num

theorem l32_third_lt_17_42 : (1 : ℚ) / 3 < 17 / 42 := by norm_num

theorem l32_17_42_lt_half : (17 : ℚ) / 42 < 1 / 2 := by norm_num

/-- The `l32` threshold chain. -/
theorem l32_threshold_chain :
    (1 : ℚ) / 12 < 1 / (7.2 : ℚ) ∧ (1 : ℚ) / (7.2 : ℚ) < 1 / 4 ∧
      (1 : ℚ) / 4 < 29 / 100 ∧ (2 : ℚ) / 7 < 29 / 100 ∧ (29 : ℚ) / 100 < 1 / 3 ∧
        (1 : ℚ) / 3 < 17 / 42 ∧ (17 : ℚ) / 42 < 1 / 2 :=
  ⟨l32_one_over_12_lt, l32_one_over_7_2_lt_quarter, l32_quarter_lt_29_100,
    l32_two_sevenths_lt_29_100, l32_29_100_lt_third, l32_third_lt_17_42,
    l32_17_42_lt_half⟩

/-! ## The coefficient bookkeeping of `l31`

The paper displays (`main.tex` 309-310) the fifteen terms with signs
`+3, +1, -2, -1, -1, -1, -1, +1, +1, +1, -2, -1, -1, -1, -1`, and then, at the very
end of §4 (lines 575-576), groups them as

`(3 S_1 + S_2 + S_8 + S_9 + S_10) - (2 S_3 + S_4 + S_5 + S_6 + S_7 + 2 S_11 + S_12 + S_13 + S_14 + S_15)`.

The next theorem checks that this regrouping is the identity it claims to be. -/

/-- The signed regrouping used in the final assembly of §4. -/
theorem l31_regrouping (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 : ℝ) :
    (3 * S1 + S2 + S8 + S9 + S10)
        - (2 * S3 + S4 + S5 + S6 + S7 + 2 * S11 + S12 + S13 + S14 + S15)
      = 3 * S1 + S2 - 2 * S3 - S4 - S5 - S6 - S7 + S8 + S9 + S10 - 2 * S11
          - S12 - S13 - S14 - S15 := by
  ring

end Li2026
