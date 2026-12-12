import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Conjectures.Goldbach.Li2026.SieveReal

/-!
# Li 2026: the Buchstab layer-stepping sum

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins
II*, `main.tex` 288-296.

Once the sieve is stepped through *every* integer level (`S_N_step`, using `S_N_succ_paper`
at an odd prime and `S_N_eq_of_not` elsewhere), the iterated Buchstab identity reads

  `S(𝒜; 𝒫(N), a) = S(𝒜; 𝒫(N), b) + Σ_{a ≤ p < b, p odd prime} #{ 被 p 筛掉的 }`,

i.e. the sum over the odd primes of `[a, b)` (`S_N_eq_sum`).  The real-level bounds of the
paper are `z₁ = N^{1/11.49} = N^{100/1149}` (closed) and `z₂ = N^{25/128}` (open), so the
integer window is `Ico ⌈N^{100/1149}⌉₊ ⌈N^{25/128}⌉₊` (`S_R_eq_sum`).

This file deliberately keeps `a`, `b` generic: the later estimates for `S₁, S₂, S₃`
reuse `S_N_eq_sum` with different windows.
-/

namespace Li2026

/-- The mass removed from `S(𝒜; 𝒫(N), p)` at level `p`: the elements `p m` of `𝒜` with
`(m, P(p)) = 1` (`main.tex:288`, `294-296`).  Since the paper's sieve condition is
`(a, P(p)) = 1` only (`main.tex:288`), no `(a,N) = 1` appears here; the `_N` argument
is kept only to mirror the paper's notation `𝒫(N)`. -/
abbrev removed (A : Finset ℕ) (_N p : ℕ) : ℕ :=
  ((sifted A p).filter (fun a => p ∣ a)).card

/-- One layer step, valid at **every** level: at an odd prime `p` the sieve drops by
`removed A N p`, otherwise it does not change. -/
theorem S_N_step (A : Finset ℕ) (N p : ℕ) :
    S_N A N p = S_N A N (p + 1) + (if p.Prime ∧ p ≠ 2 then removed A N p else 0) := by
  split_ifs with h
  · exact S_N_succ_paper h.1 h.2 A N
  · exact S_N_eq_of_not h A N

/-- The iterated Buchstab identity, in `if`-form (the form that inducts cleanly). -/
theorem S_N_eq_sum_ite {a b : ℕ} (hab : a ≤ b) (A : Finset ℕ) (N : ℕ) :
    S_N A N a = S_N A N b
      + ∑ p ∈ Finset.Ico a b, (if p.Prime ∧ p ≠ 2 then removed A N p else 0) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [ih, S_N_step, Finset.sum_Ico_succ_top hab]
    ring

/-- The reduction as a sum over the odd primes of `[a, b)`. -/
theorem S_N_eq_sum {a b : ℕ} (hab : a ≤ b) (A : Finset ℕ) (N : ℕ) :
    S_N A N a = S_N A N b
      + ∑ p ∈ (Finset.Ico a b).filter (fun p => p.Prime ∧ p ≠ 2), removed A N p := by
  rw [S_N_eq_sum_ite hab, Finset.sum_filter]

/-- Real-level sieve at level `z` is the integer sieve at level `⌈z⌉₊` (because
`P(z) = ∏_{p < z} p = P(⌈z⌉₊)`). -/
theorem S_R_eq_S_N_ceil (A : Finset ℕ) (N : ℕ) (z : ℝ) :
    S_R A N z = S_N A N ⌈z⌉₊ := by
  unfold S_R S_N S
  rw [primorialOddR_eq_ceil]

/-- The paper's interval sum (`main.tex:293-296`): from the closed endpoint `a` (i.e.
`z₁ = N^{100/1149}`, `a = ⌈z₁⌉₊`) to the open endpoint `b` (i.e. `z₂ = N^{25/128}`,
`b = ⌈z₂⌉₊`). -/
theorem S_R_eq_sum {A : Finset ℕ} {N : ℕ} {a b : ℕ} (hab : a ≤ b) :
    S_R A N (a : ℝ) = S_N A N b
      + ∑ p ∈ (Finset.Ico a b).filter (fun p => p.Prime ∧ p ≠ 2), removed A N p := by
  rw [S_R_nat, S_N_eq_sum hab]

/-- The window condition `p^128 < N^25` used in the paper (`main.tex:293-296`) is
equivalent to `p < N^(25/128)` (`main.tex:246`, `l24`): the map `x ↦ x^128` is strictly
increasing on `[0, ∞)`. -/
theorem natPow_lt_iff_rpow (p N : ℕ) (hN : 0 < N) :
    (p : ℝ) ^ 128 < (N : ℝ) ^ 25 ↔ (p : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) := by
  have hX : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hY : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hZ : (0 : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hpow : ((N : ℝ) ^ (25 / 128 : ℝ)) ^ ((128 : ℕ) : ℝ) = (N : ℝ) ^ ((25 : ℕ) : ℝ) := by
    rw [← Real.rpow_mul hY,
      show (25 / 128 : ℝ) * ((128 : ℕ) : ℝ) = ((25 : ℕ) : ℝ) from by norm_num]
  have hiff : ((p : ℝ) ^ ((128 : ℕ) : ℝ) < (N : ℝ) ^ ((25 : ℕ) : ℝ)) ↔
      (p : ℝ) < (N : ℝ) ^ (25 / 128 : ℝ) := by
    rw [← hpow]
    exact Real.rpow_lt_rpow_iff hX hZ.le (by norm_num : (0 : ℝ) < 128)
  rw [show (p : ℝ) ^ 128 = (p : ℝ) ^ ((128 : ℕ) : ℝ) from
        (Real.rpow_natCast (p : ℝ) 128).symm,
      show (N : ℝ) ^ 25 = (N : ℝ) ^ ((25 : ℕ) : ℝ) from
        (Real.rpow_natCast (N : ℝ) 25).symm]
  exact hiff

end Li2026
