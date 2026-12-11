import Mathlib

/-!
# Li 2026, §4: the final numerical assembly for Theorem 1.1

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins
II*, `main.tex` lines 573-581.

§4 produces fifteen one-sided bounds for the sieve sums `S₁, …, S₁₅`, all in units of
`c := C(N) N / (log N)²`:

```
S₁ ≥ 12.902021   S₂ ≥ 6.533916   S₃ ≤ 10.436523  S₄ ≤ 3.311305  S₅ ≤ 0.272301
S₆ ≤ 5.259433    S₇ ≤ 2.659313   S₈ ≥ 2.421452   S₉ ≥ 1.382532  S₁₀ ≥ 0.960457
S₁₁ ≤ 1.30656    S₁₂ ≤ 3.912436  S₁₃ ≤ 2.835087  S₁₄ ≤ 0.193502 S₁₅ ≤ 0.183611
```

and combines them using Lemma `l31`:

```
4 D₁,₂(N) ≥ (3 S₁ + S₂ + S₈ + S₉ + S₁₀) − (2 S₃ + S₄ + S₅ + S₆ + S₇
                                            + 2 S₁₁ + S₁₂ + S₁₃ + S₁₄ + S₁₅)
          ≥ 7.8912 · c,   hence   D₁,₂(N) ≥ 1.9728 · c.
```

This file machine-checks the *arithmetic* of that last step. The fifteen bounds
themselves are numerical evaluations of the integrals of §4 (they depend on the
distribution-level functions `ϑ₁(·)` of Lichtman's papers), and the combination is
Lemma `l31` (Wu 2008, Lemma 2.2). Those are the external inputs; here they enter as
explicit hypotheses, so nothing is concealed.

Constants are written as integer fractions (the paper's decimals are finite), so
`norm_num` closes every exact value and `linarith` does the linear arithmetic.

This file: no `sorry`, no axioms.
-/

namespace Li2026

/-- The exact value of the linear combination of the fifteen printed constants:
`7.891266`, not merely `≥ 7.8912`. -/
theorem combination_value :
    (3 * (12902021 / 1000000) + 6533916 / 1000000 + 2421452 / 1000000 + 1382532 / 1000000
        + 960457 / 1000000
        - (2 * (10436523 / 1000000) + 3311305 / 1000000 + 272301 / 1000000 + 5259433 / 1000000
            + 2659313 / 1000000 + 2 * (4083 / 3125) + 3912436 / 1000000 + 2835087 / 1000000
            + 193502 / 1000000 + 183611 / 1000000) : ℝ)
      = 7891266 / 1000000 := by
  norm_num

/-- The paper's coarser claim `≥ 7.8912` (line 577). -/
theorem combination_ge :
    (78912 / 10000 : ℝ)
      ≤ 3 * (12902021 / 1000000) + 6533916 / 1000000 + 2421452 / 1000000 + 1382532 / 1000000
          + 960457 / 1000000
          - (2 * (10436523 / 1000000) + 3311305 / 1000000 + 272301 / 1000000
              + 5259433 / 1000000 + 2659313 / 1000000 + 2 * (4083 / 3125) + 3912436 / 1000000
              + 2835087 / 1000000 + 193502 / 1000000 + 183611 / 1000000) := by
  norm_num

/-- The five lower bounds aggregate to exactly `50.00442`. -/
theorem lower_aggregate :
    (3 * (12902021 / 1000000) + 6533916 / 1000000 + 2421452 / 1000000 + 1382532 / 1000000
        + 960457 / 1000000 : ℝ)
      = 50004420 / 1000000 := by
  norm_num

/-- The ten upper bounds aggregate to exactly `42.113154`. -/
theorem upper_aggregate :
    (2 * (10436523 / 1000000) + 3311305 / 1000000 + 272301 / 1000000 + 5259433 / 1000000
        + 2659313 / 1000000 + 2 * (4083 / 3125) + 3912436 / 1000000 + 2835087 / 1000000
        + 193502 / 1000000 + 183611 / 1000000 : ℝ)
      = 42113154 / 1000000 := by
  norm_num

/-- `4 · 1.9728 = 7.8912`: the last division by four, exactly. -/
theorem four_times_constant : (4 : ℝ) * (19728 / 10000) = 78912 / 10000 := by
  norm_num

/-- `7.891266 / 4 = 1.9728165 > 1.9728`: the sharper constant attainable. -/
theorem sharper_constant : (7891266 / 1000000 : ℝ) / 4 = 19728165 / 10000000 := by
  norm_num

/-! ## The assembly step

Given the fifteen one-sided bounds and the linear combination supplied by Lemma
`l31`, the conclusion is pure linear arithmetic. -/

theorem lower_combination (S1 S2 S8 S9 S10 c : ℝ)
    (_hc : 0 ≤ c)
    (h1 : (12902021 / 1000000) * c ≤ S1) (h2 : (6533916 / 1000000) * c ≤ S2)
    (h8 : (2421452 / 1000000) * c ≤ S8) (h9 : (1382532 / 1000000) * c ≤ S9)
    (h10 : (960457 / 1000000) * c ≤ S10) :
    (50004420 / 1000000) * c ≤ 3 * S1 + S2 + S8 + S9 + S10 := by
  linarith

theorem upper_combination (S3 S4 S5 S6 S7 S11 S12 S13 S14 S15 c : ℝ)
    (_hc : 0 ≤ c)
    (h3 : S3 ≤ (10436523 / 1000000) * c) (h4 : S4 ≤ (3311305 / 1000000) * c)
    (h5 : S5 ≤ (272301 / 1000000) * c) (h6 : S6 ≤ (5259433 / 1000000) * c)
    (h7 : S7 ≤ (2659313 / 1000000) * c) (h11 : S11 ≤ (4083 / 3125) * c)
    (h12 : S12 ≤ (3912436 / 1000000) * c) (h13 : S13 ≤ (2835087 / 1000000) * c)
    (h14 : S14 ≤ (193502 / 1000000) * c) (h15 : S15 ≤ (183611 / 1000000) * c) :
    2 * S3 + S4 + S5 + S6 + S7 + 2 * S11 + S12 + S13 + S14 + S15
      ≤ (42113154 / 1000000) * c := by
  linarith

/-- **The assembly for Theorem 1.1** (`main.tex` 573-581): from the fifteen bounds
and the `l31` combination, `D₁,₂(N) ≥ 1.9728 · C(N)N/(log N)²`. -/
theorem assembly_D12 (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c : ℝ)
    (hc : 0 ≤ c)
    (h1 : (12902021 / 1000000) * c ≤ S1) (h2 : (6533916 / 1000000) * c ≤ S2)
    (h3 : S3 ≤ (10436523 / 1000000) * c) (h4 : S4 ≤ (3311305 / 1000000) * c)
    (h5 : S5 ≤ (272301 / 1000000) * c) (h6 : S6 ≤ (5259433 / 1000000) * c)
    (h7 : S7 ≤ (2659313 / 1000000) * c) (h8 : (2421452 / 1000000) * c ≤ S8)
    (h9 : (1382532 / 1000000) * c ≤ S9) (h10 : (960457 / 1000000) * c ≤ S10)
    (h11 : S11 ≤ (4083 / 3125) * c) (h12 : S12 ≤ (3912436 / 1000000) * c)
    (h13 : S13 ≤ (2835087 / 1000000) * c) (h14 : S14 ≤ (193502 / 1000000) * c)
    (h15 : S15 ≤ (183611 / 1000000) * c)
    (hcomb : 3 * S1 + S2 + S8 + S9 + S10
        - (2 * S3 + S4 + S5 + S6 + S7 + 2 * S11 + S12 + S13 + S14 + S15) ≤ 4 * D12) :
    (19728 / 10000) * c ≤ D12 := by
  have hpos := lower_combination S1 S2 S8 S9 S10 c hc h1 h2 h8 h9 h10
  have hneg := upper_combination S3 S4 S5 S6 S7 S11 S12 S13 S14 S15 c hc h3 h4 h5 h6 h7 h11 h12
    h13 h14 h15
  linarith

/-- The intermediate shape of the paper, `4 D₁,₂(N) ≥ 7.8912 · c`. -/
theorem assembly_four_D (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c : ℝ)
    (hc : 0 ≤ c)
    (h1 : (12902021 / 1000000) * c ≤ S1) (h2 : (6533916 / 1000000) * c ≤ S2)
    (h3 : S3 ≤ (10436523 / 1000000) * c) (h4 : S4 ≤ (3311305 / 1000000) * c)
    (h5 : S5 ≤ (272301 / 1000000) * c) (h6 : S6 ≤ (5259433 / 1000000) * c)
    (h7 : S7 ≤ (2659313 / 1000000) * c) (h8 : (2421452 / 1000000) * c ≤ S8)
    (h9 : (1382532 / 1000000) * c ≤ S9) (h10 : (960457 / 1000000) * c ≤ S10)
    (h11 : S11 ≤ (4083 / 3125) * c) (h12 : S12 ≤ (3912436 / 1000000) * c)
    (h13 : S13 ≤ (2835087 / 1000000) * c) (h14 : S14 ≤ (193502 / 1000000) * c)
    (h15 : S15 ≤ (183611 / 1000000) * c)
    (hcomb : 3 * S1 + S2 + S8 + S9 + S10
        - (2 * S3 + S4 + S5 + S6 + S7 + 2 * S11 + S12 + S13 + S14 + S15) ≤ 4 * D12) :
    (78912 / 10000) * c ≤ 4 * D12 := by
  have hpos := lower_combination S1 S2 S8 S9 S10 c hc h1 h2 h8 h9 h10
  have hneg := upper_combination S3 S4 S5 S6 S7 S11 S12 S13 S14 S15 c hc h3 h4 h5 h6 h7 h11 h12
    h13 h14 h15
  linarith

end Li2026
