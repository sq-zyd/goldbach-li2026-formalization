import Mathlib

/-!
# Li 2026 (`main.tex` §4): the final numerical assembly for Theorem 1.1

The paper derives fifteen one-sided bounds for the sieve sums `S1, ..., S15`
(all measured in units of `C(N) N / (log N)^2`):

    S1  >= 12.902021    S2  >= 6.533916     S3  <= 10.436523   S4  <= 3.311305
    S5  <= 0.272301     S6  <= 5.259433     S7  <= 2.659313    S8  >= 2.421452
    S9  >= 1.382532     S10 >= 0.960457     S11 <= 1.30656     S12 <= 3.912436
    S13 <= 2.835087     S14 <= 0.193502     S15 <= 0.183611

and then combines them using Lemma `l31`:

    4 D_{1,2}(N) >= (3 S1 + S2 + S8 + S9 + S10)
                    - (2 S3 + S4 + S5 + S6 + S7 + 2 S11 + S12 + S13 + S14 + S15)
                  >= 7.8912 C(N) N / (log N)^2,

whence `D_{1,2}(N) >= 1.9728 C(N) N / (log N)^2`.

This file machine-checks exactly the arithmetic content of that last step
(`main.tex`, lines 573-581): the linear combination of the fifteen printed
constants is the exact rational number `7.891266` (not merely `>= 7.8912`),
and dividing by four gives `1.9728165 >= 1.9728`.

What this file does *not* check (and cannot, with the material at hand) is the
fifteen constants themselves: those are numerical evaluations of the integrals
of §4, which require the distribution-level functions `ϑ_1(·)` defined in
Lichtman's papers, not in this one.
-/

namespace Li2026

/-! ## The exact value of the combination -/

/-- The linear combination of the fifteen constants printed in §4, exactly. -/
theorem combination_value :
    (3 * 12.902021 + 6.533916 + 2.421452 + 1.382532 + 0.960457
        - (2 * 10.436523 + 3.311305 + 0.272301 + 5.259433 + 2.659313
            + 2 * 1.30656 + 3.912436 + 2.835087 + 0.193502 + 0.183611) : ℝ)
      = 7.891266 := by
  norm_num

/-- The same combination is at least the value `7.8912` claimed in the paper. -/
theorem combination_ge :
    (7.8912 : ℝ) ≤ 3 * 12.902021 + 6.533916 + 2.421452 + 1.382532 + 0.960457
        - (2 * 10.436523 + 3.311305 + 0.272301 + 5.259433 + 2.659313
            + 2 * 1.30656 + 3.912436 + 2.835087 + 0.193502 + 0.183611) := by
  norm_num

/-- The sum of the five lower bounds is exactly `50.00442`. -/
theorem lower_aggregate :
    (3 * 12.902021 + 6.533916 + 2.421452 + 1.382532 + 0.960457 : ℝ) = 50.00442 := by
  norm_num

/-- The sum of the ten upper bounds is exactly `42.113154`. -/
theorem upper_aggregate :
    (2 * 10.436523 + 3.311305 + 0.272301 + 5.259433 + 2.659313
        + 2 * 1.30656 + 3.912436 + 2.835087 + 0.193502 + 0.183611 : ℝ)
      = 42.113154 := by
  norm_num

/-- `4 * 1.9728 = 7.8912`: the last division by four. -/
theorem four_times_constant : (4 : ℝ) * 1.9728 = 7.8912 := by
  norm_num

/-- The sharper constant: `7.891266 / 4 = 1.9728165 > 1.9728`. -/
theorem sharper_constant : (7.891266 : ℝ) / 4 = 1.9728165 := by
  norm_num

/-! ## The assembly step

Given the fifteen one-sided bounds (with the common positive multiplier `c`
playing the role of `C(N) N / (log N)^2`) and the linear combination supplied
by Lemma `l31`, the paper's conclusion follows by pure linear arithmetic.
-/

/-- **Final assembly for Theorem 1.1.** -/
theorem final_assembly
    (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D c : ℝ)
    (hc : 0 ≤ c)
    (h1 : 12.902021 * c ≤ S1) (h2 : 6.533916 * c ≤ S2)
    (h3 : S3 ≤ 10.436523 * c) (h4 : S4 ≤ 3.311305 * c)
    (h5 : S5 ≤ 0.272301 * c) (h6 : S6 ≤ 5.259433 * c)
    (h7 : S7 ≤ 2.659313 * c) (h8 : 2.421452 * c ≤ S8)
    (h9 : 1.382532 * c ≤ S9) (h10 : 0.960457 * c ≤ S10)
    (h11 : S11 ≤ 1.30656 * c) (h12 : S12 ≤ 3.912436 * c)
    (h13 : S13 ≤ 2.835087 * c) (h14 : S14 ≤ 0.193502 * c)
    (h15 : S15 ≤ 0.183611 * c)
    (hcomb : 3 * S1 + S2 + S8 + S9 + S10
        - (2 * S3 + S4 + S5 + S6 + S7 + 2 * S11 + S12 + S13 + S14 + S15) ≤ 4 * D) :
    1.9728 * c ≤ D := by
  have hpos : 50.00442 * c ≤ 3 * S1 + S2 + S8 + S9 + S10 := by linarith
  have hneg : 2 * S3 + S4 + S5 + S6 + S7 + 2 * S11 + S12 + S13 + S14 + S15
      ≤ 42.113154 * c := by linarith
  linarith

/-- The intermediate bound `4D >= 7.8912 c` in the shape used by the paper. -/
theorem four_D_ge
    (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D c : ℝ)
    (hc : 0 ≤ c)
    (h1 : 12.902021 * c ≤ S1) (h2 : 6.533916 * c ≤ S2)
    (h3 : S3 ≤ 10.436523 * c) (h4 : S4 ≤ 3.311305 * c)
    (h5 : S5 ≤ 0.272301 * c) (h6 : S6 ≤ 5.259433 * c)
    (h7 : S7 ≤ 2.659313 * c) (h8 : 2.421452 * c ≤ S8)
    (h9 : 1.382532 * c ≤ S9) (h10 : 0.960457 * c ≤ S10)
    (h11 : S11 ≤ 1.30656 * c) (h12 : S12 ≤ 3.912436 * c)
    (h13 : S13 ≤ 2.835087 * c) (h14 : S14 ≤ 0.193502 * c)
    (h15 : S15 ≤ 0.183611 * c)
    (hcomb : 3 * S1 + S2 + S8 + S9 + S10
        - (2 * S3 + S4 + S5 + S6 + S7 + 2 * S11 + S12 + S13 + S14 + S15) ≤ 4 * D) :
    7.8912 * c ≤ 4 * D := by
  have hpos : 50.00442 * c ≤ 3 * S1 + S2 + S8 + S9 + S10 := by linarith
  have hneg : 2 * S3 + S4 + S5 + S6 + S7 + 2 * S11 + S12 + S13 + S14 + S15
      ≤ 42.113154 * c := by linarith
  linarith

end Li2026
