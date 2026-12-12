import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.Goldbach.Li2026.Interface
import Conjectures.Goldbach.Li2026.S3Bound

/-!
# `S3of`: a non-trivial unconditional upper bound (harmonic-sum route)

Paper: Runbo Li 2026, `main.tex:392-405`.  We do **not** prove the paper's
`S_3 <= 10.436523 * C(N)N/(log N)^2` (that constant comes from the min of the two
double-sieve options at `main.tex:400-404`, Iwaniec's linear sieve and the `H/h` tables).

Why Mathlib's `SelbergSieve` does not apply verbatim (3 lines): its `SelbergSieve`
is a *weighted* sieve (`support : Finset ℕ`, `weights : ℕ → ℝ`, real `siftedSum`,
`nu : ℕ → ℝ` densities), and it concludes `siftedSum <= mainSum muPlus + errSum`
with `mainSum` a sum of `muPlus d * nu d` over `d | prodPrimes`; to use it on our
`S_R (AD (aSet N) p)` we would have to set `nu d := #(A ∩ {d|·})/#A` exactly (so
`errSum = 0`), which only recovers the combinatorial inclusion--exclusion identity,
not an analytic estimate.  So we prove the elementary harmonic-sum bound instead.

What this file proves: `S3of N <= N * (log N + 2) + 1` for every `N`.
The true order of `S3of` is `N log log N / (log N)^2` (counting the pairs
`p | N - p'` for `p` in the sieve range), so a bound of the shape
`C * N/(log N)^2` with a *fixed* `C` is false for large `N`; see `lab/` notes.
-/

namespace Li2026

open Finset
open scoped BigOperators

/-- Every element of the paper's `𝒜 = {N - p : p <= N}` is `<= N`. -/
theorem aSet_le {N a : ℕ} (ha : a ∈ aSet N) : a ≤ N := by
  rw [aSet_mem] at ha
  obtain ⟨p, _hp, _hpN, rfl⟩ := ha
  exact Nat.sub_le N p

/-- For `p = 0` the `0`-multiples of `𝒜` are at most the element `0`. -/
theorem AD_card_le_one_of_zero (N : ℕ) : (AD (aSet N) 0).card ≤ 1 := by
  have hsub : AD (aSet N) 0 ⊆ ({0} : Finset ℕ) := by
    intro a ha
    rw [AD_mem] at ha
    rw [zero_dvd_iff] at ha
    simp [ha.2]
  calc (AD (aSet N) 0).card ≤ ({0} : Finset ℕ).card := Finset.card_le_card hsub
    _ = 1 := by simp

/-- **Cardinality bound**: `#{a ∈ 𝒜 : p | a} <= N/p + 1` (each `a` is `p * k` with
`k <= N/p`; the `p = 0` case is `AD_card_le_one_of_zero`). -/
theorem AD_card_le (N p : ℕ) : (AD (aSet N) p).card ≤ N / p + 1 := by
  rcases Nat.eq_zero_or_pos p with hp0 | hp
  · subst hp0
    exact (AD_card_le_one_of_zero N).trans (by simp)
  · have hsub : AD (aSet N) p ⊆ (Finset.range (N / p + 1)).image (fun k => p * k) := by
      intro a ha
      rw [AD_mem] at ha
      obtain ⟨hA, hdvd⟩ := ha
      have haN : a ≤ N := aSet_le hA
      have heq : p * (a / p) = a := Nat.mul_div_cancel' hdvd
      refine Finset.mem_image.mpr ⟨a / p, ?_, heq⟩
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right haN)
    calc (AD (aSet N) p).card ≤ ((Finset.range (N / p + 1)).image (fun k => p * k)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (N / p + 1)).card := Finset.card_image_le
      _ = N / p + 1 := Finset.card_range _

/-- `∑_{p < N+1} 1/p = harmonic N`. -/
theorem sum_range_inv_eq_harmonic (N : ℕ) :
    (∑ p ∈ Finset.range (N + 1), ((p : ℝ))⁻¹) = (harmonic N : ℝ) := by
  have hcast : (harmonic N : ℝ) = ∑ i ∈ Finset.Icc 1 N, ((i : ℝ))⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [hcast]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_range]
    omega
  · intro x hx hxnot
    rw [Finset.mem_range] at hx
    have hx0 : x = 0 := by
      by_contra hx0
      have hx1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx0
      exact hxnot (Finset.mem_Icc.mpr ⟨hx1, Nat.le_of_lt_succ hx⟩)
    simp [hx0]

/-- **Main result**: unconditional, non-trivial upper bound for the leading sum of
`main.tex:393-397`, by splitting the `p`-sum into `N/p + 1` and the harmonic sum. -/
theorem S3of_le_harmonic (N : ℕ) :
    S3of N ≤ (N : ℝ) * (Real.log N + 2) + 1 := by
  have h1 : ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N),
      (S_R (AD (aSet N) p) N ((N : ℝ) ^ (100 / 1149 : ℝ)) : ℝ) ≤
    ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N),
      ((AD (aSet N) p).card : ℝ) :=
    Finset.sum_le_sum fun p _ => Nat.cast_le.mpr (S_R_le_card _ _ _)
  have h2a : ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N),
      ((AD (aSet N) p).card : ℝ) ≤
    ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N),
      ((N : ℝ) / p + 1) := by
    refine Finset.sum_le_sum ?_
    intro p _
    have hcard : ((AD (aSet N) p).card : ℝ) ≤ ((N / p + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (AD_card_le N p)
    have hcast : ((N / p + 1 : ℕ) : ℝ) ≤ (N : ℝ) / p + 1 := by
      have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
      have hsplit : ((N / p + 1 : ℕ) : ℝ) = ((N / p : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hsplit]
      linarith
    exact le_trans hcard hcast
  have h2b : ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N),
      ((N : ℝ) / p + 1) ≤ ∑ p ∈ Finset.range (N + 1), ((N : ℝ) / p + 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun p => p.Prime ∧ Nat.Coprime p N) (Finset.range (N + 1))) ?_
    intro x _ _
    positivity
  have hsum : (∑ p ∈ Finset.range (N + 1), ((N : ℝ) / p + 1))
      = (N : ℝ) * (∑ p ∈ Finset.range (N + 1), ((p : ℝ))⁻¹) + ((N + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro p _
    rw [div_eq_mul_inv]
  have hharm : (∑ p ∈ Finset.range (N + 1), ((p : ℝ))⁻¹) = (harmonic N : ℝ) :=
    sum_range_inv_eq_harmonic N
  have hlog : (harmonic N : ℝ) ≤ 1 + Real.log N := harmonic_le_one_add_log N
  calc S3of N
      = ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N),
          (S_R (AD (aSet N) p) N ((N : ℝ) ^ (100 / 1149 : ℝ)) : ℝ) := rfl
    _ ≤ ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N),
          ((AD (aSet N) p).card : ℝ) := h1
    _ ≤ ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N),
          ((N : ℝ) / p + 1) := h2a
    _ ≤ ∑ p ∈ Finset.range (N + 1), ((N : ℝ) / p + 1) := h2b
    _ = (N : ℝ) * (∑ p ∈ Finset.range (N + 1), ((p : ℝ))⁻¹) + ((N + 1 : ℕ) : ℝ) := hsum
    _ = (N : ℝ) * (harmonic N : ℝ) + ((N + 1 : ℕ) : ℝ) := by rw [hharm]
    _ ≤ (N : ℝ) * (1 + Real.log N) + ((N + 1 : ℕ) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))
        linarith
    _ = (N : ℝ) * (Real.log N + 2) + 1 := by
        push_cast
        ring

end Li2026