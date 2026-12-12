import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Conjectures.Goldbach.Li2026.Interface

/-!
# B: trivial upper bound for `S3of` (definition / compile plumbing)

Paper: Runbo Li 2026, `main.tex:392-405`.  This file does *not* prove the paper's
estimate `S_3 <= 10.436523 * C(N)N/(log N)^2` (`main.tex:405`).  It proves the
trivial counting bound

  `S_3 <= #{p <= N : p prime, (p,N)=1} * #(a-set)`,

whose only purpose is to check that `S3of` is a concrete `Finset` object and that
the counting chain (`S_R`, `AD`, `aSet`) composes as intended.
-/

namespace Li2026

/-- A sieve count never exceeds the cardinality of the sieved set. -/
theorem S_R_le_card (A : Finset ℕ) (N : ℕ) (z : ℝ) : S_R A N z ≤ A.card := by
  unfold S_R
  exact Finset.card_filter_le _ _

/-- **B**: trivial upper bound for the leading sum of (15). -/
theorem S3of_le_triv (N : ℕ) :
    S3of N ≤ (((Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N)).card : ℝ) *
      ((aSet N).card : ℝ) := by
  unfold S3of
  have h : ∀ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N),
      (S_R (AD (aSet N) p) N ((N : ℝ) ^ (100 / 1149 : ℝ)) : ℝ) ≤
        ((aSet N).card : ℝ) := by
    intro p _
    have h1 : S_R (AD (aSet N) p) N ((N : ℝ) ^ (100 / 1149 : ℝ)) ≤ (AD (aSet N) p).card :=
      S_R_le_card _ _ _
    have h2 : (AD (aSet N) p).card ≤ (aSet N).card :=
      Finset.card_le_card (AD_subset (aSet N) p)
    exact Nat.cast_le.mpr (le_trans h1 h2)
  calc ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N),
        (S_R (AD (aSet N) p) N ((N : ℝ) ^ (100 / 1149 : ℝ)) : ℝ)
      ≤ ∑ _p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N),
        ((aSet N).card : ℝ) := Finset.sum_le_sum h
    _ = (((Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N)).card : ℝ) *
        ((aSet N).card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]

end Li2026
