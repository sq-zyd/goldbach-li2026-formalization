import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Conjectures.Goldbach.Li2026.Setup
import Conjectures.Goldbach.Li2026.Buchstab

/-!
# Li 2026: the real-valued sifting level

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins
II*, `main.tex` 280-296.

Two points of the paper's notation are essential and are encoded here:

* the sieving level is *real*: `z = N^{1/11.49}`, `N^{25/128}`, … (`N^{κ}` in `Real.rpow`),
  while `P(z) = ∏_{p ∈ 𝒫, p < z} p` uses a **strict** inequality (`main.tex:286`);
* the sieve condition is coprimality to `P(z)` **only** (`main.tex:288`):
  `S(𝒜; 𝒫(N), z) = Σ_{a∈𝒜, (a,P(z))=1} 1`.  The paper writes `𝒫(N)` in the name, but
  `P(z)` itself is the product over all odd primes below `z` (`main.tex:286`), so the
  count carries **no** `(a,N) = 1` condition.  The earlier reading, which added that
  condition, is kept below as `S_N_withN` / `S_R_withN` (rollback / differential use).

`primorialOddR z` is `P(z)` for real `z`, and `S_R` is the paper's `S(𝒜; 𝒫(N), z)`.
Bridging lemmas connect both to the integer-level `PrimorialOdd`/`S` of `Setup.lean`.

This file: no `sorry`, no axioms.
-/

namespace Li2026

/-- `P(z) = ∏_{p ∈ 𝒫, p < z} p` for a real level `z` (`main.tex:286`). -/
noncomputable def primorialOddR (z : ℝ) : ℕ :=
  ∏ p ∈ (Finset.range ⌈z⌉₊).filter (fun (p : ℕ) => p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z), p

/-- For real `z`, `P(z) = P(⌈z⌉)` in the integer notation: over the integers
`p < z ↔ p < ⌈z⌉`, so the ceiling loses nothing. -/
theorem primorialOddR_eq_ceil (z : ℝ) : primorialOddR z = PrimorialOdd ⌈z⌉₊ := by
  unfold primorialOddR PrimorialOdd
  congr 1
  apply Finset.filter_congr
  intro p hp
  simp only [Finset.mem_range] at hp
  constructor
  · rintro ⟨h2, h3, _⟩
    exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨h2, h3, Nat.lt_ceil.mp hp⟩

/-- At an integer level the real sieve is the integer sieve. -/
theorem primorialOddR_nat (k : ℕ) : primorialOddR (k : ℝ) = PrimorialOdd k := by
  rw [primorialOddR_eq_ceil, Nat.ceil_natCast]

/-- **Old reading** of `main.tex:280-288`, kept only for differential/rollback: the
sieve counted the elements coprime to `P(z)` *and* to `N`.  The paper's `main.tex:288`
has no `(a,N) = 1` condition; use `S_N` for the paper's count. -/
def S_N_withN (A : Finset ℕ) (N z : ℕ) : ℕ :=
  (A.filter (fun a => Nat.Coprime a (PrimorialOdd z) ∧ Nat.Coprime a N)).card

/-- Old reading at a real level (rollback/differential only; cf. `S_N_withN`). -/
noncomputable def S_R_withN (A : Finset ℕ) (N : ℕ) (z : ℝ) : ℕ :=
  (A.filter (fun a => Nat.Coprime a (primorialOddR z) ∧ Nat.Coprime a N)).card

/-- The paper's `S(𝒜; 𝒫(N), z) = Σ_{a∈𝒜, (a,P(z))=1} 1` (`main.tex:288`): coprimality
to `P(z)` only.  The argument `_N` only mirrors the paper's notation `𝒫(N)`; the count
does not depend on it (`main.tex:286`). -/
def S_N (A : Finset ℕ) (_N z : ℕ) : ℕ := S A z

/-- The paper's sieve with real level (`main.tex:293-296`); see `S_N`. -/
noncomputable def S_R (A : Finset ℕ) (_N : ℕ) (z : ℝ) : ℕ :=
  (A.filter (fun a => Nat.Coprime a (primorialOddR z))).card

/-- `S_N` is literally the `Setup.S` count (the `N` slot only mirrors `𝒫(N)`). -/
theorem S_N_eq_S (A : Finset ℕ) (N z : ℕ) : S_N A N z = S A z := rfl

/-- At integer level the real sieve agrees with `S_N`. -/
theorem S_R_nat (A : Finset ℕ) (N k : ℕ) : S_R A N (k : ℝ) = S_N A N k := by
  unfold S_R S_N S
  rw [primorialOddR_nat]

/-- The paper's sieve is at most the whole set. -/
theorem S_N_le_card (A : Finset ℕ) (N z : ℕ) : S_N A N z ≤ A.card := by
  unfold S_N
  exact S_le_card A z

/-- The real-level sieve is at most the whole set. -/
theorem S_R_split {A : Finset ℕ} {N : ℕ} {z : ℝ} :
    S_R A N z ≤ A.card := by
  unfold S_R
  exact Finset.card_filter_le _ _

/-- The real-level sieve is the integer sieve at the ceiling: `S(𝒜;𝒫(N),z)` depends
only on `P(⌈z⌉₊)` (`main.tex:286`, `293-296`). -/
theorem S_R_eq_S_ceil (A : Finset ℕ) (N : ℕ) (z : ℝ) :
    S_R A N z = S A ⌈z⌉₊ := by
  unfold S_R S
  rw [primorialOddR_eq_ceil]

/-- Bridge for the kept old reading: it is the ordinary sieve applied to the
sub-collection of `A` coprime to `N`, i.e. `S(𝒜 ∩ {a : (a,N)=1}; 𝒫, z)`. -/
theorem S_N_withN_eq_filter (A : Finset ℕ) (N z : ℕ) :
    S_N_withN A N z = S (A.filter (fun a => Nat.Coprime a N)) z := by
  unfold S_N_withN S
  rw [Finset.filter_filter]
  congr 1
  ext a
  simp [and_comm]

/-- The Buchstab step for the paper's sieve `S(𝒜;𝒫(N),p)` (`main.tex:288`). -/
theorem S_N_succ {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (A : Finset ℕ) (N : ℕ) :
    S_N A N p = S_N A N (p + 1)
      + ((sifted A p).filter (fun a => p ∣ a)).card := by
  rw [S_N_eq_S A N p, S_succ hp h2 A, ← S_N_eq_S A N (p + 1)]

/-- The same step, in the paper's counting form (`main.tex:293-296`). -/
theorem S_N_succ_paper {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (A : Finset ℕ) (N : ℕ) :
    S_N A N p = S_N A N (p + 1)
      + ((sifted A p).filter (fun a => p ∣ a)).card :=
  S_N_succ hp h2 A N

/-- The removed part re-indexed through `a = p·m` (`main.tex:294-296`): the paper's
`S(𝒜_p; 𝒫(N), p)` with `𝒜_p = {a/p : a ∈ 𝒜}`. -/
theorem S_N_succ_divA {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (A : Finset ℕ) (N : ℕ) :
    S_N A N p = S_N A N (p + 1) + (sifted (divA A p) p).card := by
  rw [S_N_succ hp h2 A N, diff_card_eq hp h2 A]

/-- Real-level Buchstab step (`main.tex:293-296`), bridged by `S_R_nat`. -/
theorem S_R_succ_paper {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (A : Finset ℕ) (N : ℕ) :
    S_R A N (p : ℝ) = S_R A N ((p : ℝ) + 1)
      + ((sifted A p).filter (fun a => p ∣ a)).card := by
  have h : ((p : ℝ) + 1) = ((p + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h, S_R_nat, S_R_nat]
  exact S_N_succ hp h2 A N

/-- A non-prime level does not change the primorial: `P(p+1) = P(p)` when `p` is not prime
(this is what lets the sieve be stepped through *all* integers, not only primes). -/
theorem primorialOdd_succ_of_not_prime {p : ℕ} (hp : ¬ p.Prime) :
    PrimorialOdd (p + 1) = PrimorialOdd p := by
  unfold PrimorialOdd
  rw [range_succ_insert p, Finset.filter_insert]
  split_ifs with hcond
  · exact absurd hcond.1 hp
  · rfl

/-- The sieve does not change at a non-prime level. -/
theorem S_eq_of_not_prime {p : ℕ} (hp : ¬ p.Prime) (A : Finset ℕ) :
    S A p = S A (p + 1) := by
  unfold S
  rw [primorialOdd_succ_of_not_prime hp]

/-- The paper's sieve does not change at a non-prime level. -/
theorem S_N_eq_of_not_prime {p : ℕ} (hp : ¬ p.Prime) (A : Finset ℕ) (N : ℕ) :
    S_N A N p = S_N A N (p + 1) := by
  unfold S_N S
  rw [primorialOdd_succ_of_not_prime hp]

/-- The level does not change the primorial when `p` is not an *odd* prime
(this also covers `p = 2`, where `P(3) = P(2) = 1`). -/
theorem primorialOdd_succ_of_not {p : ℕ} (hp : ¬ (p.Prime ∧ p ≠ 2)) :
    PrimorialOdd (p + 1) = PrimorialOdd p := by
  unfold PrimorialOdd
  rw [range_succ_insert p, Finset.filter_insert]
  simp [hp]

/-- The sieve does not change at a level which is not an odd prime. -/
theorem S_eq_of_not {p : ℕ} (hp : ¬ (p.Prime ∧ p ≠ 2)) (A : Finset ℕ) :
    S A p = S A (p + 1) := by
  unfold S
  rw [primorialOdd_succ_of_not hp]

/-- The paper's sieve does not change at a level which is not an odd prime. -/
theorem S_N_eq_of_not {p : ℕ} (hp : ¬ (p.Prime ∧ p ≠ 2)) (A : Finset ℕ) (N : ℕ) :
    S_N A N p = S_N A N (p + 1) := by
  unfold S_N S
  rw [primorialOdd_succ_of_not hp]

/-! ## The sieve as an explicit sum (`main.tex:280-296`)

The paper writes `S(𝒜;𝒫,z) = Σ_{a ∈ 𝒜, (a,P(z))=1} 1` (`main.tex:280-288`, `294`);
these are the `∑` forms, so that later expansions (`main.tex:361-570`) never need to
`unfold` through the definitions. -/

/-- The sifted set as a filter — the `unfold`-free accessor for `sifted`. -/
theorem sifted_eq_filter (A : Finset ℕ) (z : ℕ) :
    sifted A z = A.filter (fun a => Nat.Coprime a (PrimorialOdd z)) := rfl

/-- The count as a sum of ones over the sifted set. -/
theorem S_eq_sum_sifted (A : Finset ℕ) (z : ℕ) :
    S A z = ∑ a ∈ sifted A z, 1 := by
  rw [S_eq_card, Finset.card_eq_sum_ones]

/-- The paper's sieve `S(𝒜;𝒫(N),z)` as a sum of indicators over `𝒜`
(`main.tex:288`). -/
theorem S_N_eq_sum_indicator (A : Finset ℕ) (N z : ℕ) :
    S_N A N z = ∑ a ∈ A,
      if Nat.Coprime a (PrimorialOdd z) then 1 else 0 :=
  S_eq_sum A z

/-- The real-level version (`main.tex:293-296`). -/
theorem S_R_eq_sum_indicator (A : Finset ℕ) (N : ℕ) (z : ℝ) :
    S_R A N z = ∑ a ∈ A,
      if Nat.Coprime a (primorialOddR z) then 1 else 0 := by
  rw [S_R, Finset.card_filter]

/-- Sum form of the kept old reading (differential/rollback only). -/
theorem S_R_withN_eq_sum_indicator (A : Finset ℕ) (N : ℕ) (z : ℝ) :
    S_R_withN A N z = ∑ a ∈ A,
      if Nat.Coprime a (primorialOddR z) ∧ Nat.Coprime a N then 1 else 0 := by
  rw [S_R_withN, Finset.card_filter]

end Li2026
