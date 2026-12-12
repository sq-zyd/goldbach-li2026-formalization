import Mathlib
import Conjectures.Goldbach.Li2026.Interface

/-!
# Li 2026: the sieve engine layer (`main.tex:274-296`)

The three numerical inputs `S₁`, `S₂` (lower bounds) and `S₃` (upper bound) of §4 all
rest on the same combinatorial object, the paper's sieve count

`S(𝒜; 𝒫(N), z) = Σ_{a ∈ 𝒜, (a, P(z)) = 1} 1`   (`main.tex:288`),

so the generic facts about `S` are collected here once, instead of being re-proved in
each of `S1`, `S2`, `S3`.  Nothing analytic is in this file: it is finite counting.

The main content is

* `primorialOdd_succ_ite` — the one-step recursion `P(z+1) = P(z)·(z if z is an odd prime)`;
* `dvd_primorialOdd_lt` — a prime dividing `P(z)` is `< z`;
* `two_not_dvd_primorialOdd` — `P(z)` is odd;
* `card_sifted_add_card_compl` — the exact split `S(A,z) + #(removed) = #A`;
* `card_le_S_add_sum` — the **first-moment (union-bound) lower sieve**:
  `#A ≤ S(A,z) + Σ_{p < z, p odd prime} #(A ∩ {p ∣ a})`,

i.e. `S(A,z) ≥ #A − Σ_{p<z} #𝒜_p`, the crudest Buchstab/linear-sieve lower bound.
This is the engine used by the coarse version of `S₁ ≥ 12.902021·c` (and, dually,
of `S₃ ≤ 10.436523·c`).

This file: no `sorry`, no axioms.
-/

namespace Li2026

/-- The primes appearing in `P(z)`: the odd primes `< z` (`main.tex:286`). -/
def spf (z : ℕ) : Finset ℕ :=
  (Finset.range z).filter (fun p => p.Prime ∧ p ≠ 2)

@[simp] theorem mem_spf {p z : ℕ} :
    p ∈ spf z ↔ p < z ∧ p.Prime ∧ p ≠ 2 := by
  unfold spf
  rw [Finset.mem_filter, Finset.mem_range]

/-- One-step recursion of the odd primorial: `P(z+1) = P(z)·z` when `z` is an odd
prime, and `P(z+1) = P(z)` otherwise. -/
theorem primorialOdd_succ_ite (z : ℕ) :
    PrimorialOdd (z + 1) = PrimorialOdd z * (if z.Prime ∧ z ≠ 2 then z else 1) := by
  split_ifs with h
  · rw [primorialOdd_succ h.1 h.2]
  · rw [primorialOdd_succ_of_not h, mul_one]

/-- `2` never divides `P(z)`: the primorial only multiplies odd primes. -/
theorem two_not_dvd_primorialOdd (z : ℕ) : ¬ (2 : ℕ) ∣ PrimorialOdd z := by
  induction z with
  | zero =>
    rw [primorialOdd_zero]
    exact Nat.Prime.not_dvd_one Nat.prime_two
  | succ z ih =>
    rw [primorialOdd_succ_ite]
    rintro ⟨c, hc⟩
    have hdvd : (2 : ℕ) ∣ PrimorialOdd z * (if z.Prime ∧ z ≠ 2 then z else 1) := ⟨c, hc⟩
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hdvd with h | h
    · exact ih h
    · split_ifs at h with hz
      · have hzprime : z.Prime := hz.1
        have hle : 2 ≤ z := Nat.Prime.two_le hzprime
        rcases Nat.lt_or_ge 2 z with hlt | hge
        · have : 2 = 1 := (Nat.prime_def_lt.mp hzprime).2 2 hlt h
          omega
        · omega
      · exact Nat.Prime.not_dvd_one Nat.prime_two h

/-- A prime dividing `P(z)` is `< z`. -/
theorem dvd_primorialOdd_lt {p z : ℕ} (hp : p.Prime) (hd : p ∣ PrimorialOdd z) :
    p < z := by
  induction z using Nat.strong_induction_on generalizing p with
  | ind z ih =>
    cases z with
    | zero => exact absurd (by simpa using hd) (Nat.Prime.not_dvd_one hp)
    | succ z =>
      rw [primorialOdd_succ_ite] at hd
      rcases (hp.dvd_mul.mp hd) with h | h
      · exact Nat.lt_succ_of_lt (ih z (Nat.lt_succ_self z) hp h)
      · split_ifs at h with hz
        · have hle : p ≤ z := Nat.le_of_dvd (Nat.Prime.pos hz.1) h
          rcases Nat.lt_or_ge p z with hlt | hge
          · have : p = 1 := (Nat.prime_def_lt.mp hz.1).2 p hlt h
            exact absurd this hp.ne_one
          · omega
        · exact absurd h (Nat.Prime.not_dvd_one hp)

/-- A prime dividing `P(z)` belongs to the index set `spf z`. -/
theorem mem_spf_of_dvd {p z : ℕ} (hp : p.Prime) (hn2 : p ≠ 2) (hd : p ∣ PrimorialOdd z) :
    p ∈ spf z :=
  mem_spf.mpr ⟨dvd_primorialOdd_lt hp hd, hp, hn2⟩

/-! ## Basic combinatorial facts about the sifted set -/

/-- `sifted A z` is monotone in `A`. -/
theorem sifted_mono {A B : Finset ℕ} (h : A ⊆ B) (z : ℕ) : sifted A z ⊆ sifted B z :=
  Finset.filter_subset_filter _ h

/-- The sifted set is antitone in the level: a larger `z` removes more. -/
theorem sifted_anti {z₁ z₂ : ℕ} (h : z₁ ≤ z₂) (A : Finset ℕ) : sifted A z₂ ⊆ sifted A z₁ := by
  unfold sifted
  exact filter_mono (fun a _ ha =>
    Nat.Coprime.coprime_dvd_right (primorialOdd_dvd h) ha)

/-- Exact split: the sifted part plus the removed part is the whole set. -/
theorem card_sifted_add_card_compl (A : Finset ℕ) (z : ℕ) :
    S A z + (A.filter (fun a => ¬ Nat.Coprime a (PrimorialOdd z))).card = A.card := by
  rw [show S A z = (A.filter (fun a => Nat.Coprime a (PrimorialOdd z))).card from rfl]
  exact Finset.card_filter_add_card_filter_not (fun a => Nat.Coprime a (PrimorialOdd z))

/-- **First-moment (union-bound) lower sieve** (`main.tex:288` type of estimate):
`#𝒜 ≤ S(𝒜;𝒫,z) + Σ_{p < z, p odd prime} #(𝒜 ∩ {p ∣ a})`.

Equivalently `S(𝒜;𝒫,z) ≥ #𝒜 − Σ_{p<z} #𝒜_p`: every element removed by the sieve
is counted at least once on the right. -/
theorem card_le_S_add_sum (A : Finset ℕ) (z : ℕ) :
    A.card ≤ S A z + ∑ p ∈ spf z, (A.filter (fun a => p ∣ a)).card := by
  -- the removed part is covered by the union of the `p ∣ ·` filters
  have hcov : (A.filter (fun a => ¬ Nat.Coprime a (PrimorialOdd z)))
      ⊆ (spf z).biUnion (fun p => A.filter (fun a => p ∣ a)) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨haA, hnc⟩ := ha
    obtain ⟨p, hp, hpa, hpP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact two_not_dvd_primorialOdd z hpP
    exact Finset.mem_biUnion.mpr
      ⟨p, mem_spf_of_dvd hp hp2 hpP, Finset.mem_filter.mpr ⟨haA, hpa⟩⟩
  have hsplit : A.card ≤ S A z + (A.filter (fun a => ¬ Nat.Coprime a (PrimorialOdd z))).card :=
    le_of_eq (card_sifted_add_card_compl A z).symm
  have hrem : (A.filter (fun a => ¬ Nat.Coprime a (PrimorialOdd z))).card
      ≤ ∑ p ∈ spf z, (A.filter (fun a => p ∣ a)).card :=
    le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  exact le_trans hsplit (by omega)


/-! ## `S₂` never exceeds `S₁` (levels `N^{1/6.18}` vs `N^{1/11.49}`) -/

/-- `S₂ ≤ S₁`: the level `N^{1/6.18}` is larger than `N^{1/11.49}`, so `P(z)` gains
primes and the sieve removes more (`main.tex:361`, `367`; `S_anti_z`).  Both counts are
the paper's `S_C`-layer counts (sieve set `𝒫(N)`, `main.tex:286`). -/
theorem S2of_le_S1of (N : ℕ) (hN : 1 ≤ N) : S2of N ≤ S1of N := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz : (N : ℝ) ^ (100 / 1149 : ℝ) ≤ (N : ℝ) ^ (50 / 309 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le h1 ?_
    norm_num
  unfold S2of S1of
  exact_mod_cast Finset.card_le_card (siftedCop_anti hz)
end Li2026
