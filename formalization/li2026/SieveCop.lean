import Conjectures.Goldbach.Li2026.Setup
import Conjectures.Goldbach.Li2026.SieveReal

/-!
# Li 2026: the paper's sieve set `𝒫(N)` (primes coprime to `N`)

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
`main.tex:281-288`.  The sieve set is

  `𝒫(N) = {p : p ∈ 𝒫, (p, N) = 1}`,   `P(z) = ∏_{p ∈ 𝒫(N), p < z} p`,

i.e. the primes used at level `z` are the odd primes `< z` **coprime to `N`** — not all
odd primes.  This is the (a)-reading of `main.tex:286`, forced by the fact that (15)
with the restricted sums of `main.tex:394-396` is an exact identity only if the
Buchstab levels are exactly the sieve primes: the `q | N` terms are genuinely non-zero
(`N = 360000`, `q = 3`, `a = N - 3 = 359997 = 3·11·10909`, `zLo = N^{1/500} ≈ 1.026`
gives `P(zLo) = 1` and `a` survives), so a `P(z)` over *all* odd primes would make the
paper's equation false; hence `𝒫(N)` must be the sieve set.

This file is the **parallel layer**: it does not touch the "all odd primes" layer
(`Setup`/`SieveReal`/`Interface`/`Interval`/`BuchstabIdentity`/`S3Expansion`/
`S1S2Expansion`), which stays as a backup.  Only the pieces below are provided —
no expansions, no Buchstab steps yet.

* `primorialCop N z` — `P(z) = ∏_{p < z, p odd prime, (p,N) = 1} p`.
* `siftedCop A N z` — elements of `A` divisible by none of those primes.
* `S_C A N z` — `#siftedCop A N z` (the paper's `S(𝒜; 𝒫(N), z)`).
* `siftedCop_mono`, `siftedCop_anti` — monotonicity in `A` and antitonicity in `z`.
* `siftedCop_succ_of_coprime` — at an odd prime `p` with `(p,N) = 1` the level step
  drops exactly the multiples of `p`:
  `siftedCop A N (p+1) = siftedCop A N p \ A.filter (· ∣ p)`;
* `siftedCop_succ_of_not_coprime` — if `(p,N) ≠ 1`, the level step does **nothing**
  (this is the one real difference from the all-odd-primes layer, where every odd
  prime removes mass).
* `S_C_eq_filter`, `S_C_le_card`, `S_C_nonneg`.

This file: no `sorry`, no axioms.
-/

namespace Li2026

/-- `P(z)` over the sieve set `𝒫(N)` (`main.tex:281-286`): the product of the odd
primes `< z` that are coprime to `N`. -/
noncomputable def primorialCop (N : ℕ) (z : ℝ) : ℕ := by
  classical
  exact ∏ p ∈ (Finset.range ⌈z⌉₊).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N), p

/-- The elements of `A` divisible by no prime of `𝒫(N)` below `z`: the paper's
`{a ∈ 𝒜 : (a, P(z)) = 1}` (`main.tex:288`) with `P(z)` over `𝒫(N)`. -/
noncomputable def siftedCop (A : Finset ℕ) (N : ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact A.filter
    (fun a => ∀ p ∈ (Finset.range ⌈z⌉₊).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N),
      ¬ p ∣ a)

/-- The paper's `S(𝒜; 𝒫(N), z)` (`main.tex:288`). -/
noncomputable def S_C (A : Finset ℕ) (N : ℕ) (z : ℝ) : ℕ := (siftedCop A N z).card

/-- Monotonicity in the set `A`. -/
theorem siftedCop_mono {A₁ A₂ : Finset ℕ} (h : A₁ ⊆ A₂) (N : ℕ) (z : ℝ) :
    siftedCop A₁ N z ⊆ siftedCop A₂ N z := by
  intro a ha
  simp only [siftedCop, Finset.mem_filter] at *
  exact ⟨h ha.1, ha.2⟩

/-- Antitonicity in the level `z`: a larger level sieves more. -/
theorem siftedCop_anti {A : Finset ℕ} {N : ℕ} {z₁ z₂ : ℝ} (h : z₁ ≤ z₂) :
    siftedCop A N z₂ ⊆ siftedCop A N z₁ := by
  intro a ha
  simp only [siftedCop, Finset.mem_filter] at *
  refine ⟨ha.1, ?_⟩
  intro q hq
  exact ha.2 q ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hq.1) (Nat.ceil_mono h)), hq.2⟩

/-- **The level step at a sieve prime**: for an odd prime `p` with `(p,N) = 1`, moving
the level from `p` to `p+1` removes exactly the elements of `A` divisible by `p`
(`main.tex:288-296`). -/
theorem siftedCop_succ_of_coprime {A : Finset ℕ} {N p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hcop : Nat.Coprime p N) :
    siftedCop A N (((p + 1 : ℕ) : ℝ)) = siftedCop A N (p : ℝ) \ A.filter (fun a => p ∣ a) := by
  ext a
  simp only [siftedCop, Finset.mem_filter, Finset.mem_sdiff, Nat.ceil_natCast]
  constructor
  · rintro ⟨haA, hcond⟩
    refine ⟨⟨haA, ?_⟩, ?_⟩
    · intro q hq
      exact hcond q ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hq.1)), hq.2⟩
    · intro hpa
      exact hcond p ⟨Finset.mem_range.mpr (Nat.lt_succ_self p), hp, h2, hcop⟩ hpa.2
  · rintro ⟨⟨haA, hcond⟩, hnot⟩
    refine ⟨haA, ?_⟩
    intro q hq
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq.1)) with hlt | heq
    · exact hcond q ⟨Finset.mem_range.mpr hlt, hq.2⟩
    · subst heq
      exact fun hdiv => hnot ⟨haA, hdiv⟩

/-- **The level step at a prime that is *not* inverted modulo `N`**: if `(p,N) ≠ 1` then
`p ∉ 𝒫(N)` and the step from `p` to `p+1` changes nothing.  This is the one substantive
difference from the all-odd-primes layer. -/
theorem siftedCop_succ_of_not_coprime {A : Finset ℕ} {N p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hcop : ¬ Nat.Coprime p N) :
    siftedCop A N (((p + 1 : ℕ) : ℝ)) = siftedCop A N (p : ℝ) := by
  ext a
  simp only [siftedCop, Finset.mem_filter, Nat.ceil_natCast]
  constructor
  · rintro ⟨haA, hcond⟩
    exact ⟨haA, fun q hq => hcond q ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hq.1)), hq.2⟩⟩
  · rintro ⟨haA, hcond⟩
    refine ⟨haA, ?_⟩
    intro q hq
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq.1)) with hlt | heq
    · exact hcond q ⟨Finset.mem_range.mpr hlt, hq.2⟩
    · subst heq
      exact absurd hq.2.2.2 hcop

/-- `S_C` is the cardinality of the cop-sieved set (definitional). -/
theorem S_C_eq_filter (A : Finset ℕ) (N : ℕ) (z : ℝ) : S_C A N z = (siftedCop A N z).card := rfl

/-- The cop-sieve cannot count more than `A`. -/
theorem S_C_le_card (A : Finset ℕ) (N : ℕ) (z : ℝ) : S_C A N z ≤ A.card :=
  Finset.card_filter_le _ _

/-- `S_C` is nonnegative as a real number. -/
theorem S_C_nonneg (A : Finset ℕ) (N : ℕ) (z : ℝ) : (0 : ℝ) ≤ (S_C A N z : ℝ) := by
  exact_mod_cast Nat.zero_le _

end Li2026