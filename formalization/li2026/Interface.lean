import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Conjectures.Goldbach.Li2026.SieveReal
import Conjectures.Goldbach.Li2026.SieveCop

/-!
# The numerical--evaluation interface of §4

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime
twins II*, arXiv:2405.05727; §4 ("Proof of Theorem 1.1"), `main.tex:360--582`.

Every estimate of §4 is printed in the normalised shape

`K · C(N)N/(log N)²`  (`K` a decimal constant),

see e.g. `S_1 ≥ 12.902021 · C(N)N/(log N)²` at `main.tex:385`.  The normalising
factor `C(N)N/(log N)²` itself is *not* defined in this file: the names `C`,
`S`, `S_N`, `S_R`, `AD`, `aSet`, `bSet`, `PrimorialOdd` belong to the modules of
the main development.  Instead the whole factor is carried as a single real
parameter

`(c : ℝ)  :=  C(N)N/(log N)²`

which appears in every field below.  This is why the structures of this file are
parameterised by `c` rather than by `N`.

## What is in this file

* `NumericEvaluations` -- the fifteen numerical estimates for `S₁, …, S₁₅` that
  §4 obtains, one `Prop`-valued field per estimate.
* `L31Combination` -- the single linear inequality of Lemma `l31`
  (`main.tex:291--312`) in the notation of §4.
* `numeric_evaluations_to_bounds` -- the arithmetic consequence: the linear
  combination of `S₁, …, S₁₅` occurring at `main.tex:575--576` is at least
  `7.891266 · c`.  (The paper prints `7.8912` at `main.tex:577`; `7.891266` is
  the exact sum of the constants below, truncated by the paper.)

Nothing mathematical is proved here.  The sieve estimates are *hypotheses* of
`NumericEvaluations`; the only theorem is pure linear arithmetic on them.  This
file records facts; the proof that these facts hold is elsewhere.

## Convention: the sieve set is `𝒫(N)`

`main.tex:286` sets `𝒫(N) = {p ∈ 𝒫 : (p, N) = 1}` and the sieve `S(𝒜; 𝒫(N), z)` runs
over those primes only.  `S1of` and `S2of` below are therefore the `S_C` counts of
`SieveCop` (sieve primes odd, `< z`, coprime to `N`).  The earlier reading, with *all*
odd primes below `z`, is kept under the names `S1of_allOdd` and `S2of_allOdd`; it counts
fewer elements (`S1of_allOdd ≤ S1of`, proved in `S1UpperChain`), because the all-odd
layer also removes the elements divisible by a prime `q | N`.

## Equation numbers

Equation numbers quoted in the field docstrings were reconstructed by counting
the numbered displays from `main.tex:360` on, and cross--checked against the
paper's own references: `main.tex:398` cites `(15)` for the display at
`main.tex:393--397`, and `main.tex:573` cites `(9)--(34)`, the last of which is
the estimate for `S₁₅` at `main.tex:567--570`.
-/

namespace Li2026

/-- The fifteen numerical evaluations of §4, in the notation of the paper.

The parameter `c` is the normalising factor `C(N)N/(log N)²`
(see the module docstring); `S1, …, S15` are the sieve sums `S₁, …, S₁₅` of
`main.tex:360--570`.  Each field is one printed estimate, with the constant
copied verbatim as an exact rational (all constants have at most six decimal
places, so the denominator is `1000000`). -/
structure NumericEvaluations
    (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 c : ℝ) : Prop where
  /-- `(13)  S₁ ≥ 12.902021 · c` -- `main.tex:385`. -/
  S1_ge : (12902021 / 1000000) * c ≤ S1
  /-- `(14)  S₂ ≥ 6.533916 · c` -- `main.tex:389`. -/
  S2_ge : (6533916 / 1000000) * c ≤ S2
  /-- `(16)  S₃ ≤ 10.436523 · c` (`main.tex:405`, the last line of the display
  `main.tex:399--406`; the constant is produced with the choice `k = 12.3`,
  `main.tex:407`). -/
  S3_le : S3 ≤ (10436523 / 1000000) * c
  /-- `(19)  S₄ ≤ 3.311305 · c` (`main.tex:485`, last line of the display
  `main.tex:481--493`). -/
  S4_le : S4 ≤ (3311305 / 1000000) * c
  /-- `(20)  S₅ ≤ 0.272301 · c` (`main.tex:488`). -/
  S5_le : S5 ≤ (272301 / 1000000) * c
  /-- `(22)  S₆ ≤ 5.259433 · c` (`main.tex:498`, display `main.tex:496--499`). -/
  S6_le : S6 ≤ (5259433 / 1000000) * c
  /-- `(21)  S₇ ≤ 2.659313 · c` (`main.tex:492`, display `main.tex:489--492`). -/
  S7_le : S7 ≤ (2659313 / 1000000) * c
  /-- `(23)  S₈ ≥ 2.421452 · c` (`main.tex:505`, display `main.tex:502--513`). -/
  S8_ge : (2421452 / 1000000) * c ≤ S8
  /-- `(24)  S₉ ≥ 1.382532 · c` (`main.tex:509`). -/
  S9_ge : (1382532 / 1000000) * c ≤ S9
  /-- `(25)  S₁₀ ≥ 0.960457 · c` (`main.tex:512`). -/
  S10_ge : (960457 / 1000000) * c ≤ S10
  /-- `(28)  S₁₁ ≤ 1.30656 · c` (`main.tex:536`, last line of the display
  `main.tex:531--537`; `1.30656 = 4083/3125`). -/
  S11_le : S11 ≤ (4083 / 3125) * c
  /-- `(30)  S₁₂ ≤ 3.912436 · c` (`main.tex:548`, display `main.tex:546--551`). -/
  S12_le : S12 ≤ (3912436 / 1000000) * c
  /-- `(31)  S₁₃ ≤ 2.835087 · c` (`main.tex:550`, same display
  `main.tex:546--551`). -/
  S13_le : S13 ≤ (2835087 / 1000000) * c
  /-- `(33)  S₁₄ ≤ 0.193502 · c` (`main.tex:563`, display `main.tex:559--564`). -/
  S14_le : S14 ≤ (193502 / 1000000) * c
  /-- `(34)  S₁₅ ≤ 0.183611 · c` (`main.tex:570`, display `main.tex:566--571`). -/
  S15_le : S15 ≤ (183611 / 1000000) * c

/-- The linear inequality of Lemma `l31` (`main.tex:291--312`) in the notation of
§4: with `D12 = D_{1,2}(N)`,

`4 D_{1,2}(N) ≥ 3S₁ + S₂ + S₈ + S₉ + S₁₀ - (2S₃ + S₄ + S₅ + S₆ + S₇
                  + 2S₁₁ + S₁₂ + S₁₃ + S₁₄ + S₁₅)`,

which is exactly the inequality asserted at `main.tex:575--576` before the
numerical evaluation. -/
structure L31Combination (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 : ℝ) :
    Prop where
  /-- `4 D₁₂ ≥ 3S₁ + S₂ + S₈ + S₉ + S₁₀ - (2S₃ + S₄ + S₅ + S₆ + S₇ + 2S₁₁ + S₁₂ +
  S₁₃ + S₁₄ + S₁₅)` -- Lemma `l31`, `main.tex:291--312`, in the form used at
  `main.tex:575--576`. -/
  combo : 4 * D12 ≥ 3 * S1 + S2 + S8 + S9 + S10
    - (2 * S3 + S4 + S5 + S6 + S7 + 2 * S11 + S12 + S13 + S14 + S15)

/-- The arithmetic content of `main.tex:577`: the fifteen numerical evaluations
of `NumericEvaluations` imply

`3S₁ + S₂ + S₈ + S₉ + S₁₀ - (2S₃ + S₄ + S₅ + S₆ + S₇ + 2S₁₁ + S₁₂ + S₁₃ + S₁₄ + S₁₅)
  ≥ 7.891266 · c`,

with `7.891266` the exact value of
`3·12.902021 + 6.533916 + 2.421452 + 1.382532 + 0.960457 - (2·10.436523 + 3.311305
  + 0.272301 + 5.259433 + 2.659313 + 2·1.30656 + 3.912436 + 2.835087 + 0.193502
  + 0.183611)`.
The paper prints the weaker bound `7.8912 · C(N)N/(log N)²` (`main.tex:577`).

This is pure linear arithmetic: no sieve estimate and no analytic number theory is
used, and the normalisation `c` never has to be nonnegative. -/
theorem numeric_evaluations_to_bounds
    (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 c : ℝ)
    (h : NumericEvaluations S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 c) :
    (7891266 / 1000000) * c
      ≤ 3 * S1 + S2 + S8 + S9 + S10
        - (2 * S3 + S4 + S5 + S6 + S7 + 2 * S11 + S12 + S13 + S14 + S15) := by
  linarith [h.S1_ge, h.S2_ge, h.S3_le, h.S4_le, h.S5_le, h.S6_le, h.S7_le,
    h.S8_ge, h.S9_ge, h.S10_ge, h.S11_le, h.S12_le, h.S13_le, h.S14_le, h.S15_le]

/-! ## Definition-level origin of `S₁` and `S₂` (`main.tex:361`, `367`)

`S₁` and `S₂` are the only two of the fifteen sums of §4 which the paper defines as a
single sieve count; they are the paper's sieve `S(𝒜; 𝒫(N), z)` (`main.tex:288`, `294`)
at `z = N^{1/11.49}` and `z = N^{1/6.18}`, applied to `𝒜 = {N − p : p ≤ N}`
(`main.tex:282`).  The sieve set is `𝒫(N)` (`main.tex:286`), not all odd primes: see
the module docstring.  The definitions below record what the parameters `S1`, `S2` of
`NumericEvaluations` stand for; they add names only, no statement of this file is
weakened, and the fifteen numeric constants are untouched.

The remaining sums `S₃ … S₁₅` are assembled inside the Buchstab/switching
decompositions of `main.tex:392-570`; they are *not* given a definition here. -/

/-- `S₁ = S(𝒜; 𝒫(N), N^{1/11.49})` (`main.tex:361`) with the paper's sieve set
`𝒫(N) = {p ∈ 𝒫 : (p,N) = 1}` (`main.tex:286`), i.e. the `S_C` count. -/
noncomputable def S1of (N : ℕ) : ℝ :=
  (S_C (aSet N) N ((N : ℝ) ^ (100 / 1149 : ℝ)) : ℝ)

/-- `S₂ = S(𝒜; 𝒫(N), N^{1/6.18})` (`main.tex:367`) with the paper's sieve set. -/
noncomputable def S2of (N : ℕ) : ℝ :=
  (S_C (aSet N) N ((N : ℝ) ^ (50 / 309 : ℝ)) : ℝ)

/-- Early reading of `S₁`: sieve over *all* odd primes below `N^{1/11.49}`.  It removes
more than the paper's `𝒫(N)`-sieve, hence `S1of_allOdd ≤ S1of` (proved in
`S1UpperChain`).  Kept for the modules of the all-odd layer. -/
noncomputable def S1of_allOdd (N : ℕ) : ℝ :=
  (S_R (aSet N) N ((N : ℝ) ^ (100 / 1149 : ℝ)) : ℝ)

/-- Early reading of `S₂`: sieve over all odd primes below `N^{1/6.18}`. -/
noncomputable def S2of_allOdd (N : ℕ) : ℝ :=
  (S_R (aSet N) N ((N : ℝ) ^ (50 / 309 : ℝ)) : ℝ)

/-- Definition-level check: `S1of` is exactly the cop-sieve count of `SieveCop` at the
level `N^{1/11.49}` (the paper's sieve set `𝒫(N)`, `main.tex:286`). -/
theorem S1of_eq_siftedCop_card (N : ℕ) :
    S1of N = ((siftedCop (aSet N) N ((N : ℝ) ^ (100 / 1149 : ℝ))).card : ℝ) := rfl

/-- The same definition-level check for `S₂`. -/
theorem S2of_eq_siftedCop_card (N : ℕ) :
    S2of N = ((siftedCop (aSet N) N ((N : ℝ) ^ (50 / 309 : ℝ))).card : ℝ) := rfl

/-- Definition-level check for the early reading `S1of_allOdd`.  This was the earlier
definition-level check for `S1of`; the paper's condition is on `𝒫(N)`, so the all-odd
count is not what (13) counts. -/
theorem S1of_allOdd_eq_sum_indicator (N : ℕ) :
    S1of_allOdd N = ∑ a ∈ aSet N,
      if Nat.Coprime a (primorialOddR ((N : ℝ) ^ (100 / 1149 : ℝ)))
        then (1 : ℝ) else 0 := by
  unfold S1of_allOdd
  rw [S_R_eq_sum_indicator]
  push_cast
  rfl

/-- The same definition-level check for `S2of_allOdd`. -/
theorem S2of_allOdd_eq_sum_indicator (N : ℕ) :
    S2of_allOdd N = ∑ a ∈ aSet N,
      if Nat.Coprime a (primorialOddR ((N : ℝ) ^ (50 / 309 : ℝ)))
        then (1 : ℝ) else 0 := by
  unfold S2of_allOdd
  rw [S_R_eq_sum_indicator]
  push_cast
  rfl

/-- **`S₁` is a bare sieve count** (`main.tex:361`): `S₁ = S(𝒜;𝒫(N), N^{1/11.49})`,
i.e. the ordinary integer sieve `S(𝒜; P(⌈N^{1/11.49}⌉₊))` — an equality. -/
theorem S1of_allOdd_eq_paper_S1 (N : ℕ) :
    S1of_allOdd N = (S (aSet N) ⌈(N : ℝ) ^ (100 / 1149 : ℝ)⌉₊ : ℝ) := by
  unfold S1of_allOdd
  rw [S_R_eq_S_ceil]

/-- **`S₂` is a bare sieve count** (`main.tex:367`): `S₂ = S(𝒜;𝒫(N), N^{1/6.18})`. -/
theorem S2of_allOdd_eq_paper_S2 (N : ℕ) :
    S2of_allOdd N = (S (aSet N) ⌈(N : ℝ) ^ (50 / 309 : ℝ)⌉₊ : ℝ) := by
  unfold S2of_allOdd
  rw [S_R_eq_S_ceil]

/-- `S₃` of `main.tex:392--405`: the leading sum of (15), namely
`∑_{p ≤ N, (p,N)=1} S(𝒜_p; 𝒫(N), N^{1/11.49})`, with `𝒜 = aSet N` (the element `a`
standing for `N - a`) and `𝒜_p = AD (aSet N) p` (the elements divisible by `p`).
The `p₂` sub-sums of (15) are the separate objects `S₄`--`S₇`; primes `p > N` give
`𝒜_p = ∅`, so cutting the sum at `N` loses nothing.  The upper bound of (15) is the
estimate `S₃ ≤ 10.436523·c` recorded in `NumericEvaluations.S3_le`; this definition
gives `S₃` a concrete `Finset` object, it does not reprove the estimate. -/
noncomputable def S3of (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N),
    (S_R (AD (aSet N) p) N ((N : ℝ) ^ (100 / 1149 : ℝ)) : ℝ)

end Li2026
