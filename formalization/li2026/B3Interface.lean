import Conjectures.Goldbach.Li2026.S3ExpansionCop
import Conjectures.Goldbach.Li2026.S3BoundExpr

/-!
# B3 as a named interface: windowed `S₃` versus the integral bound of (16)

**Status of this file.** `B3` — the inequality `S3winC N ≤ S3bound N D` of
`S3NumericBridge.S3Certificate.sieve_le_integral` — is split here into three parts:

* **(1) `switching_exact`** — the four-term Buchstab expansion after switching,
  `S3winC N = S3loWinC N k - S3midWinC N k + S3hiWinC N k`: **proved** (it is
  `S3ExpansionCop.S3winC_eq_expansion`, re-exported below).
* **(2) `sieve_upper`** — for every prime `p` of the window, the sieve count of `𝒜_p` is
  at most its main term `(N/p) · ∏(1 - 1/q)^{-1}` plus the error `ε · N/(p (log N)^2)`,
  with `ε` an explicit parameter (no `∃ C`): **open**.  The structure `B3PerPrime` below
  is exactly this input; in the literature it is the dimension-two linear sieve of
  `main.tex:515-529` (switching) with the explicit constants of `l31` (`main.tex:295`)
  and of (16) (`main.tex:399-405`).
* **(3) `sum_with_error`** — summing (2) over the window and combining the three
  segments: **proved** here (`S3loWinC_le_sum`, `midMain_le_S3midWinC`,
  `S3hiWinC_le_sum`, `b3_of_perPrime`) by `Finset.sum_le_sum`,
  `Finset.sum_add_distrib` and `Finset.mul_sum`.

So `B3` equals **1 + 3 (proved in Lean) + 2 (a named, auditable hypothesis)**.  The final
numerical step to the constant `10.436523` is
`S3NumericBridge.S3Certificate.integral_le` and is not re-proved here.
-/

namespace Li2026

open scoped BigOperators

/-- The integer level `⌈N^{1/k}⌉` at which the switched sieve is truncated. -/
noncomputable def zLoN (N : ℕ) (k : ℝ) : ℕ := ⌈(N : ℝ) ^ ((1 : ℝ) / k)⌉₊

/-- The product `∏_{q < z, q ≠ 2, (q,N) = 1} (1 - 1/q)` whose inverse is the linear-sieve
main term (`main.tex:295`, the `𝒫(N)` of `SieveCop`). -/
noncomputable def sieveProd (N z : ℕ) : ℝ :=
  ∏ q ∈ (Finset.range z).filter (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N),
    (1 - 1 / (q : ℝ))

/-- The main term `X · ∏(1 - 1/q)^{-1}` of a linear-sieve upper bound for the cofactor
set of `p` (`X = N/p`), at truncation level `z`. -/
noncomputable def segMain (N p z : ℕ) : ℝ :=
  (N : ℝ) / (p : ℝ) * (sieveProd N z)⁻¹

/-- The per-prime error term `ε · N/(p (log N)^2)`; `ε` is explicit. -/
noncomputable def errTerm (N : ℕ) (ε : ℝ) (p : ℕ) : ℝ :=
  ε * ((N : ℝ) / (p : ℝ) / (Real.log (N : ℝ)) ^ 2)

/-- Main-term sum of the `LO` segment: `∑_{p ∈ window} (N/p) ∏(1-1/q)^{-1}`. -/
noncomputable def loMain (N : ℕ) (k : ℝ) : ℝ :=
  ∑ p ∈ PsetWinC N, segMain N p (zLoN N k)

/-- Main-term sum of the `MID` double sum. -/
noncomputable def midMain (N : ℕ) (k : ℝ) : ℝ :=
  ∑ p1 ∈ PsetWinC N,
    ∑ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
      segMain N (p1 * p2) (zLoN N k)

/-- Main-term sum of the `HI` triple sum (sieving level `p₃`). -/
noncomputable def hiMain (N : ℕ) (k : ℝ) : ℝ :=
  ∑ p1 ∈ PsetWinC N,
    ∑ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
      ∑ p3 ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) p2,
        segMain N (p1 * p2 * p3) p3

/-- Error sum of the `LO` segment, with `ε` pulled out:
`ε · ∑_{p ∈ window} N/(p (log N)^2)`. -/
noncomputable def errSumLo (N : ℕ) (_k : ℝ) (ε : ℝ) : ℝ :=
  ε * ∑ p ∈ PsetWinC N, ((N : ℝ) / (p : ℝ) / (Real.log (N : ℝ)) ^ 2)

/-- Error sum of the `HI` segment, kept as the raw triple sum (it is not the same
`ε · ∑_{p₁}` expression, because `HI` ranges over triples). -/
noncomputable def errSumHi (N : ℕ) (k : ℝ) (ε : ℝ) : ℝ :=
  ∑ p1 ∈ PsetWinC N,
    ∑ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
      ∑ p3 ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) p2,
        errTerm N ε (p1 * p2 * p3)

/-- **(1) `switching_exact`**: the switched four-term expansion of the windowed `S₃`
(`S3ExpansionCop.S3winC_eq_expansion`), re-exported as a named step of `B3`. -/
theorem switching_exact (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 11.49 ≤ k) :
    S3winC N = S3loWinC N k - S3midWinC N k + S3hiWinC N k :=
  S3winC_eq_expansion N hN k hk

/-- **(2) `sieve_upper`**: the one analytic input of `B3`, one inequality per prime of
each segment.  Main terms are the explicit products `segMain`, errors the explicit
`ε · N/(p (log N)^2)`. -/
structure B3PerPrime (N : ℕ) (k ε : ℝ) : Prop where
  /-- the switched truncation is admissible: `k ≥ 11.49`. -/
  hk : 11.49 ≤ k
  /-- the error parameter is nonnegative. -/
  eps_nonneg : 0 ≤ ε
  /-- `LO`: the sieve count of `𝒜_p` at level `N^{1/k}` is at most its main term plus
  the error (`main.tex:295`, `l31`). -/
  lo_le : ∀ p ∈ PsetWinC N,
    (S_C (AD (aSet N) p) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
      ≤ segMain N p (zLoN N k) + errTerm N ε p
  /-- `MID`: the main term of `𝒜_{p₁p₂}` is a lower bound for the sieve count (the
  Buchstab substitution of `main.tex:515-529`). -/
  mid_ge : ∀ p1 ∈ PsetWinC N,
    ∀ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
      segMain N (p1 * p2) (zLoN N k)
        ≤ (S_C (AD (AD (aSet N) p1) p2) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
  /-- `HI`: the sieve count of `𝒜_{p₁p₂p₃}` at level `p₃` is at most its main term plus
  the error. -/
  hi_le : ∀ p1 ∈ PsetWinC N,
    ∀ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
      ∀ p3 ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) p2,
        (S_C (AD (AD (AD (aSet N) p1) p2) p3) N (p3 : ℝ) : ℝ)
          ≤ segMain N (p1 * p2 * p3) p3 + errTerm N ε (p1 * p2 * p3)

variable {N : ℕ} {k ε : ℝ} {D : IwaniecSieveData}

/-- **(3) `sum_with_error`, `LO` part**: sum the per-prime bound over the window and pull
`ε` out of the sum (`Finset.sum_le_sum`, `Finset.sum_add_distrib`, `Finset.mul_sum`). -/
theorem S3loWinC_le_sum (h : B3PerPrime N k ε) :
    S3loWinC N k ≤ loMain N k + errSumLo N k ε := by
  unfold S3loWinC loMain errSumLo
  calc ∑ p ∈ PsetWinC N, (S_C (AD (aSet N) p) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
      ≤ ∑ p ∈ PsetWinC N, (segMain N p (zLoN N k) + errTerm N ε p) :=
        Finset.sum_le_sum (fun p hp => h.lo_le p hp)
    _ = ∑ p ∈ PsetWinC N, segMain N p (zLoN N k)
          + ∑ p ∈ PsetWinC N, errTerm N ε p := Finset.sum_add_distrib
    _ = ∑ p ∈ PsetWinC N, segMain N p (zLoN N k)
          + ε * ∑ p ∈ PsetWinC N, ((N : ℝ) / (p : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
        congr 1
        unfold errTerm
        rw [Finset.mul_sum]

/-- **(3) `sum_with_error`, `MID` part**: the main sum is a lower bound for the double
sieve sum (`Finset.sum_le_sum` twice). -/
theorem midMain_le_S3midWinC (h : B3PerPrime N k ε) :
    midMain N k ≤ S3midWinC N k := by
  unfold midMain S3midWinC
  exact Finset.sum_le_sum (fun p1 h1 =>
    Finset.sum_le_sum (fun p2 h2 => h.mid_ge p1 h1 p2 h2))

/-- **(3) `sum_with_error`, `HI` part**: same shape as `LO`, two sums deeper. -/
theorem S3hiWinC_le_sum (h : B3PerPrime N k ε) :
    S3hiWinC N k ≤ hiMain N k + errSumHi N k ε := by
  unfold S3hiWinC hiMain errSumHi
  calc
    ∑ p1 ∈ PsetWinC N,
        ∑ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
          ∑ p3 ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) p2,
            (S_C (AD (AD (AD (aSet N) p1) p2) p3) N (p3 : ℝ) : ℝ)
      ≤ ∑ p1 ∈ PsetWinC N,
          ∑ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
            ∑ p3 ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) p2,
              (segMain N (p1 * p2 * p3) p3 + errTerm N ε (p1 * p2 * p3)) :=
        Finset.sum_le_sum (fun p1 h1 =>
          Finset.sum_le_sum (fun p2 h2 =>
            Finset.sum_le_sum (fun p3 h3 => h.hi_le p1 h1 p2 h2 p3 h3)))
    _ = (∑ p1 ∈ PsetWinC N,
            ∑ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
              ∑ p3 ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) p2,
                segMain N (p1 * p2 * p3) p3)
          + ∑ p1 ∈ PsetWinC N,
              ∑ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
                ∑ p3 ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) p2,
                  errTerm N ε (p1 * p2 * p3) := by
        simp only [Finset.sum_add_distrib]

/-- **(3) `sum_with_error`**: from (2), the main-term comparisons, and the numeric input
`hnum` (the integral comparison of (16), isolated as
`S3NumericBridge.S3Certificate.integral_le`), the inequality `B3` follows by the signed
combination of the three segment bounds. -/
theorem b3_of_perPrime (h : B3PerPrime N k ε) (hN : 1 ≤ N)
    (hnum : loMain N k + errSumLo N k ε - midMain N k + (hiMain N k + errSumHi N k ε)
      ≤ S3bound N D) :
    S3winC N ≤ S3bound N D := by
  have hexp := S3winC_eq_expansion N hN k h.hk
  have hlo := S3loWinC_le_sum h
  have hmid := midMain_le_S3midWinC h
  have hhi := S3hiWinC_le_sum h
  rw [hexp]
  linarith

/-- The endpoint name of `B3`: the literature-level inequality, with no decomposition.
It is *derivable* from (1)+(2)+(3) via `linearSieveUpper_of_perPrime`, so it is not used
as an assumption anywhere in this file. -/
structure LinearSieveUpper (N : ℕ) (D : IwaniecSieveData) : Prop where
  bound : S3winC N ≤ S3bound N D

/-- `B3` from its named endpoint. -/
theorem b3_of_linearSieveUpper {N : ℕ} {D : IwaniecSieveData} (h : LinearSieveUpper N D) :
    S3winC N ≤ S3bound N D :=
  h.bound

/-- The endpoint `LinearSieveUpper` is reached from (2) plus the numeric input, i.e. the
decomposition above is lossless: `B3PerPrime` + `hnum` ⇒ `B3`. -/
theorem linearSieveUpper_of_perPrime (h : B3PerPrime N k ε) (hN : 1 ≤ N)
    (hnum : loMain N k + errSumLo N k ε - midMain N k + (hiMain N k + errSumHi N k ε)
      ≤ S3bound N D) :
    LinearSieveUpper N D :=
  ⟨b3_of_perPrime h hN hnum⟩

end Li2026
