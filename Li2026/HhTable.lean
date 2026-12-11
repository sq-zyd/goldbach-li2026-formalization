import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The Chen double--sieve tables `H(s)` and `h(s)` of §4

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime
twins II*, arXiv:2405.05727.
Source: `papers/li2026-src/main.tex`.

This file transcribes the two piecewise--constant tables of §4
("Proof of Theorem 1.1"), `main.tex` lines 408--479:

* `H` -- `main.tex:408--442`: the values, in reading order, sit on
  `main.tex:411--424` (first `cases` block, `s ≤ 3.5`) and
  `main.tex:427--440` (second `cases` block, `s > 3.5`);
* `h` -- `main.tex:443--479`: the values, in reading order, sit on
  `main.tex:446--460` (first `cases` block, `s ≤ 3.4`) and
  `main.tex:463--477` (second `cases` block, `s > 3.4`).

Context.  `main.tex:407` states that these are the lower bounds for
`H(s) = H_{1/2}(s)` and `h(s) = h_{1/2}(s)` (Tables 1 and 2 of Wu's paper) that
are used for `2.0 ≤ s ≤ 4.9`, and that `H_θ(s) ≥ H_{1/2}(s)` and
`h_θ(s) ≥ h_{1/2}(s)` for `θ > 1/2`.  Both displays are introduced by
`H(s) ≥` (`main.tex:409`) resp. `h(s) ≥` (`main.tex:444`), i.e. the tabulated
numbers are lower bounds; `main.tex:446` additionally fixes the single point
`h(2.0) = 0.0232385`.

## Transcription conventions

* Intervals are copied exactly as printed: left--open, right--closed
  (`a < s ≤ b`).  For `h` the extra branch `s = 2.0` (`main.tex:446`) is kept
  separate from the interval `2.0 < s ≤ 2.1` (`main.tex:447`).
* Every tabulated value has at most seven decimal places, so each is stored as
  the exact rational `k / 10000000`.  No floating--point numerals occur, and no
  decimal point is rounded.
* The tables cover `2.0 ≤ s ≤ 4.9` only.  Outside that range both functions are
  set to `0`.  Every tabulated value is `> 0`, so the extension stays below the
  table, and the two functions are only ever used on `[2.0, 4.9]`.
* Lean allows no docstring on an individual `if` branch, so the `main.tex` line
  number of every branch is carried as a trailing `--` comment together with the
  printed decimal, which makes each branch checkable against the source.

Nothing here is proved: the tables are input data.  The only theorems in this
file are sanity checks that the `if` chains really return the printed number on
one of the tabulated intervals (`H_eq_on_2_2_2_3`, `h_eq_on_2_2_2_3`).
-/

namespace Li2026

/-- `H(s) = H_{1/2}(s)`: the lower bounds for Wu's `H` function used by the Chen
double sieve, tabulated for `2.0 < s ≤ 4.9` (`main.tex:409--442`).

A branch `s ≤ b` contains the printed value of the interval `a < s ≤ b`
(left--open, right--closed, in reading order of the paper); the first branch
(`s ≤ 2.0`) and the last branch (`4.9 < s`) implement the extension by `0`
outside the tabulated range. -/
noncomputable def H (s : ℝ) : ℝ :=
  if s ≤ 2.0 then 0                     -- outside the table, `2.0 < s` (`main.tex:409`)
  else if s ≤ 2.2 then 223939 / 10000000    -- main.tex:411  0.0223939, 2.0 < s ≤ 2.2
  else if s ≤ 2.3 then 217196 / 10000000    -- main.tex:412  0.0217196, 2.2 < s ≤ 2.3
  else if s ≤ 2.4 then 202876 / 10000000    -- main.tex:413  0.0202876, 2.3 < s ≤ 2.4
  else if s ≤ 2.5 then 181433 / 10000000    -- main.tex:414  0.0181433, 2.4 < s ≤ 2.5
  else if s ≤ 2.6 then 158644 / 10000000    -- main.tex:415  0.0158644, 2.5 < s ≤ 2.6
  else if s ≤ 2.7 then 129923 / 10000000    -- main.tex:416  0.0129923, 2.6 < s ≤ 2.7
  else if s ≤ 2.8 then 100686 / 10000000    -- main.tex:417  0.0100686, 2.7 < s ≤ 2.8
  else if s ≤ 2.9 then 78162 / 10000000     -- main.tex:418  0.0078162, 2.8 < s ≤ 2.9
  else if s ≤ 3.0 then 72943 / 10000000     -- main.tex:419  0.0072943, 2.9 < s ≤ 3.0
  else if s ≤ 3.1 then 61642 / 10000000     -- main.tex:420  0.0061642, 3.0 < s ≤ 3.1
  else if s ≤ 3.2 then 52233 / 10000000     -- main.tex:421  0.0052233, 3.1 < s ≤ 3.2
  else if s ≤ 3.3 then 44073 / 10000000     -- main.tex:422  0.0044073, 3.2 < s ≤ 3.3
  else if s ≤ 3.4 then 36995 / 10000000     -- main.tex:423  0.0036995, 3.3 < s ≤ 3.4
  else if s ≤ 3.5 then 30860 / 10000000     -- main.tex:424  0.0030860, 3.4 < s ≤ 3.5
  else if s ≤ 3.6 then 25551 / 10000000     -- main.tex:427  0.0025551, 3.5 < s ≤ 3.6
  else if s ≤ 3.7 then 20972 / 10000000     -- main.tex:428  0.0020972, 3.6 < s ≤ 3.7
  else if s ≤ 3.8 then 17038 / 10000000     -- main.tex:429  0.0017038, 3.7 < s ≤ 3.8
  else if s ≤ 3.9 then 13680 / 10000000     -- main.tex:430  0.0013680, 3.8 < s ≤ 3.9
  else if s ≤ 4.0 then 10835 / 10000000     -- main.tex:431  0.0010835, 3.9 < s ≤ 4.0
  else if s ≤ 4.1 then 8451 / 10000000      -- main.tex:432  0.0008451, 4.0 < s ≤ 4.1
  else if s ≤ 4.2 then 6482 / 10000000      -- main.tex:433  0.0006482, 4.1 < s ≤ 4.2
  else if s ≤ 4.3 then 4882 / 10000000      -- main.tex:434  0.0004882, 4.2 < s ≤ 4.3
  else if s ≤ 4.4 then 3602 / 10000000      -- main.tex:435  0.0003602, 4.3 < s ≤ 4.4
  else if s ≤ 4.5 then 2592 / 10000000      -- main.tex:436  0.0002592, 4.4 < s ≤ 4.5
  else if s ≤ 4.6 then 1803 / 10000000      -- main.tex:437  0.0001803, 4.5 < s ≤ 4.6
  else if s ≤ 4.7 then 1187 / 10000000      -- main.tex:438  0.0001187, 4.6 < s ≤ 4.7
  else if s ≤ 4.8 then 702 / 10000000       -- main.tex:439  0.0000702, 4.7 < s ≤ 4.8
  else if s ≤ 4.9 then 313 / 10000000       -- main.tex:440  0.0000313, 4.8 < s ≤ 4.9
  else 0                                    -- outside the table, `4.9 < s` (`main.tex:440`)

/-- `h(s) = h_{1/2}(s)`: the lower bounds for Wu's `h` function used by the Chen
double sieve, tabulated for `2.0 ≤ s ≤ 4.9` (`main.tex:444--479`), including the
isolated value `h(2.0) = 0.0232385` of `main.tex:446`.

A branch `s ≤ b` contains the printed value of the interval `a < s ≤ b`
(left--open, right--closed, in reading order of the paper), except for the second
branch `s ≤ 2.0`, which is the single point `s = 2.0`.  The first branch
(`s < 2.0`) and the last branch (`4.9 < s`) implement the extension by `0`
outside the tabulated range. -/
noncomputable def h (s : ℝ) : ℝ :=
  if s < 2.0 then 0                     -- outside the table, `s < 2.0` (`main.tex:444`)
  else if s ≤ 2.0 then 232385 / 10000000    -- main.tex:446  0.0232385, s = 2.0
  else if s ≤ 2.1 then 211041 / 10000000    -- main.tex:447  0.0211041, 2.0 < s ≤ 2.1
  else if s ≤ 2.2 then 191556 / 10000000    -- main.tex:448  0.0191556, 2.1 < s ≤ 2.2
  else if s ≤ 2.3 then 173631 / 10000000    -- main.tex:449  0.0173631, 2.2 < s ≤ 2.3
  else if s ≤ 2.4 then 157035 / 10000000    -- main.tex:450  0.0157035, 2.3 < s ≤ 2.4
  else if s ≤ 2.5 then 141585 / 10000000    -- main.tex:451  0.0141585, 2.4 < s ≤ 2.5
  else if s ≤ 2.6 then 127132 / 10000000    -- main.tex:452  0.0127132, 2.5 < s ≤ 2.6
  else if s ≤ 2.7 then 113556 / 10000000    -- main.tex:453  0.0113556, 2.6 < s ≤ 2.7
  else if s ≤ 2.8 then 100756 / 10000000    -- main.tex:454  0.0100756, 2.7 < s ≤ 2.8
  else if s ≤ 2.9 then 88648 / 10000000     -- main.tex:455  0.0088648, 2.8 < s ≤ 2.9
  else if s ≤ 3.0 then 77612 / 10000000     -- main.tex:456  0.0077612, 2.9 < s ≤ 3.0
  else if s ≤ 3.1 then 66236 / 10000000     -- main.tex:457  0.0066236, 3.0 < s ≤ 3.1
  else if s ≤ 3.2 then 55818 / 10000000     -- main.tex:458  0.0055818, 3.1 < s ≤ 3.2
  else if s ≤ 3.3 then 46164 / 10000000     -- main.tex:459  0.0046164, 3.2 < s ≤ 3.3
  else if s ≤ 3.4 then 37529 / 10000000     -- main.tex:460  0.0037529, 3.3 < s ≤ 3.4
  else if s ≤ 3.5 then 30123 / 10000000     -- main.tex:463  0.0030123, 3.4 < s ≤ 3.5
  else if s ≤ 3.6 then 23901 / 10000000     -- main.tex:464  0.0023901, 3.5 < s ≤ 3.6
  else if s ≤ 3.7 then 18997 / 10000000     -- main.tex:465  0.0018997, 3.6 < s ≤ 3.7
  else if s ≤ 3.8 then 15336 / 10000000     -- main.tex:466  0.0015336, 3.7 < s ≤ 3.8
  else if s ≤ 3.9 then 12593 / 10000000     -- main.tex:467  0.0012593, 3.8 < s ≤ 3.9
  else if s ≤ 4.0 then 10120 / 10000000     -- main.tex:468  0.0010120, 3.9 < s ≤ 4.0
  else if s ≤ 4.1 then 8099 / 10000000      -- main.tex:469  0.0008099, 4.0 < s ≤ 4.1
  else if s ≤ 4.2 then 6440 / 10000000      -- main.tex:470  0.0006440, 4.1 < s ≤ 4.2
  else if s ≤ 4.3 then 5084 / 10000000      -- main.tex:471  0.0005084, 4.2 < s ≤ 4.3
  else if s ≤ 4.4 then 3980 / 10000000      -- main.tex:472  0.0003980, 4.3 < s ≤ 4.4
  else if s ≤ 4.5 then 3085 / 10000000      -- main.tex:473  0.0003085, 4.4 < s ≤ 4.5
  else if s ≤ 4.6 then 2365 / 10000000      -- main.tex:474  0.0002365, 4.5 < s ≤ 4.6
  else if s ≤ 4.7 then 1791 / 10000000      -- main.tex:475  0.0001791, 4.6 < s ≤ 4.7
  else if s ≤ 4.8 then 1396 / 10000000      -- main.tex:476  0.0001396, 4.7 < s ≤ 4.8
  else if s ≤ 4.9 then 981 / 10000000       -- main.tex:477  0.0000981, 4.8 < s ≤ 4.9
  else 0                                    -- outside the table, `4.9 < s` (`main.tex:477`)

/-- Sanity check of the transcription: on `2.2 < s ≤ 2.3` the function `H`
returns the printed `0.0217196` (`main.tex:412`, branch `2.2 < s ≤ 2.3`). -/
theorem H_eq_on_2_2_2_3 : ∀ s : ℝ, 2.2 < s → s ≤ 2.3 → H s = 217196 / 10000000 := by
  intro s h1 h2
  have h20 : ¬ s ≤ 2.0 := by linarith
  have h22 : ¬ s ≤ 2.2 := by linarith
  unfold H
  rw [ite_eq_right h20, ite_eq_right h22, ite_eq_left h2]

/-- Sanity check of the transcription: on `2.2 < s ≤ 2.3` the function `h`
returns the printed `0.0173631` (`main.tex:449`, branch `2.2 < s ≤ 2.3`). -/
theorem h_eq_on_2_2_2_3 : ∀ s : ℝ, 2.2 < s → s ≤ 2.3 → h s = 173631 / 10000000 := by
  intro s h1 h2
  have hl20 : ¬ s < 2.0 := by linarith
  have h20 : ¬ s ≤ 2.0 := by linarith
  have h21 : ¬ s ≤ 2.1 := by linarith
  have h22 : ¬ s ≤ 2.2 := by linarith
  unfold h
  rw [ite_eq_right hl20, ite_eq_right h20, ite_eq_right h21, ite_eq_right h22,
    ite_eq_left h2]

end Li2026
