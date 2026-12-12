import Conjectures.Goldbach.Li2026.Interface
import Conjectures.Goldbach.Li2026.S3Expansion

/-!
# Li 2026: the four-segment expansion of `S₁` and `S₂` (equations (13), (14))

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
`main.tex:361-369`:

  `S(𝒜;𝒫(N),N^{1/k})`
  `  = S(𝒜;𝒫(N),N^{1/500})`
  `    − ∑_{N^{1/500} ≤ p < N^{1/k}} S(𝒜_p;𝒫(N),N^{1/500})`
  `    + ∑_{N^{1/500} ≤ p₂ < p₁ < N^{1/k}} S(𝒜_{p₁p₂};𝒫(N),N^{1/500})`
  `    − ∑_{N^{1/500} ≤ p₃ < p₂ < p₁ < N^{1/k}} S(𝒜_{p₁p₂p₃};𝒫(N),p₃)`,

with `k = 11.49` for `S₁` (`main.tex:385`) and `k = 6.18 = 309/50` for `S₂`
(`main.tex:389`).  This is three Buchstab steps (one more than (15)), hence one more
term than `S3Expansion`; the last tail is `p₃`, not the lower level.

The file has two layers:

* `S_eq_expansion3` — the abstract four-segment identity for an arbitrary finite set
  `A` and real levels `zLo ≤ zHi` (pure sieve combinatorics, no distribution level).
* `S1exp` / `S2exp` and `S1of_allOdd_eq_expansion` / `S2of_allOdd_eq_expansion` — the
  paper's (13) and (14) as equalities between the *all-odd* counts
  `S1of_allOdd`/`S2of_allOdd` (`Interface.lean`) and the four-segment sums.  The
  paper's own count (`S1of`, `S_C` layer) has the corresponding expansion in
  `S1S2ExpansionCop`.

## Fidelity note on the `(p₁p₂,N) = 1` conditions — **open discrepancy, not resolved**

The paper's MID/HI sums of (13)/(14)/(15) carry the extra conditions `(p₁p₂,N) = 1`
and `(p₁p₂p₃,N) = 1` (`main.tex:394-396`, `:300-307`).  Our `Qset`/`Rset` do **not**
carry them.  This is **not** automatic on `𝒜 = aSet N`: `aSet N = {N - p : p ≤ N,
p prime}` (`Setup.lean:45`), so an element `a = N - p` divisible by an odd prime `q`
with `q ∣ N` satisfies `q ∣ p`, hence `p = q` and `a = N - q`; such an `a` can survive
the sieve at the lower level.  Concrete instance: `N = 360000`, `q = 3` (so `3 ∣ N`),
`a = N - 3 = 359997 = 3 · 11 · 10909`; the lower level is `zLo = N^{1/500} ≈ 1.026`,
`P(zLo) = 1`, so `(a, P(zLo)) = 1` and `a` is counted in `S(𝒜_q; zLo)`, while `11`
is prime and coprime to `N`, so `a` also survives the two-level sieve.  Hence the
`q ∣ N` terms are genuine non-zero terms that our sums include and the paper's
`(p₁p₂,N) = 1`-restricted sums exclude.

Two readings of `main.tex:281-288` are possible, and the difference matters:

* if the paper's `S(𝒜;𝒫(N), z)` sieves by `𝒫(N) = {p : (p,N) = 1}` (the set named in
  `main.tex:282`), then the expansion should be proved with a `Nat.Coprime q N`-filtered
  `Qset` — and then our `primorialOddR` (which multiplies **all** odd primes `< z`,
  `SieveReal.lean`) already deviates from the paper's sieve set;
* if `P(z)` at `main.tex:286` is over all odd primes (as the current encoding assumes),
  then the paper's `(p₁p₂,N) = 1` restrictions drop terms whose total size is at most
  `O(N^{1/11.49})`, absorbed by the `O(N^{10.49/11.49})` slack of `l31`
  (`main.tex:308`) — the paper's sums are then exact only modulo that error term.

Recorded for the parent's ruling in `lab/weakchen-encoding-map.md` §7, note (iii).
The identity proved in this file is **exact for the unrestricted `Qset`/`Rset` it
defines**; it is not claimed to be the paper's restricted sum.
This file: no `sorry`, no axioms.
-/

namespace Li2026

/-- **Four-segment Buchstab expansion** (the abstract form of (13)/(14)):

`S(𝒜;zHi) = S(𝒜;zLo) − ∑_q S(𝒜_q;zLo) + ∑_{q,r} S(𝒜_{qr};zLo) − ∑_{q,r,s} S(𝒜_{qrs};s)`,

where `q` runs over `Qset zLo zHi` (odd primes in `[zLo,zHi)`), `r` over `Rset zLo q`
(odd primes in `[zLo,q)`), `s` over `Rset zLo r`.  The last term has tail `s` — that is
the `p₃` of the paper's fourth sum. -/
theorem S_eq_expansion3 (A : Finset ℕ) (zLo zHi : ℝ) (hz : zLo ≤ zHi) :
    (S_R A 0 zHi : ℝ)
      = (S_R A 0 zLo : ℝ)
        - ∑ q ∈ Qset zLo zHi, (S_R (AD A q) 0 zLo : ℝ)
        + ∑ q ∈ Qset zLo zHi, ∑ r ∈ Rset zLo q, (S_R (AD (AD A q) r) 0 zLo : ℝ)
        - ∑ q ∈ Qset zLo zHi, ∑ r ∈ Rset zLo q, ∑ s ∈ Rset zLo r,
            (S_R (AD (AD (AD A q) r) s) 0 (s : ℝ) : ℝ) := by
  have h1 := S_eq_expansion A zLo zHi hz
  have h2 : ∀ q ∈ Qset zLo zHi, ∀ r ∈ Rset zLo q,
      (S_R (AD (AD A q) r) 0 (r : ℝ) : ℝ)
        = (S_R (AD (AD A q) r) 0 zLo : ℝ)
          - ∑ s ∈ Rset zLo r, (S_R (AD (AD (AD A q) r) s) 0 (s : ℝ) : ℝ) := by
    intro q _ r hr
    have hr_ge : zLo ≤ (r : ℝ) := by
      have h' : ⌈zLo⌉₊ ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
      exact le_trans (Nat.le_ceil zLo) (by exact_mod_cast h')
    have htwo := S_eq_sub_sum_removed (AD (AD A q) r) zLo (r : ℝ) hr_ge
    rw [htwo]
    have hsum : (∑ s ∈ (Finset.Ico ⌈zLo⌉₊ ⌈(r : ℝ)⌉₊).filter (fun p => p.Prime ∧ p ≠ 2),
        (removed (AD (AD A q) r) 0 s : ℝ))
        = ∑ s ∈ Rset zLo r, (S_R (AD (AD (AD A q) r) s) 0 (s : ℝ) : ℝ) := by
      rw [show Rset zLo r
            = (Finset.Ico ⌈zLo⌉₊ ⌈(r : ℝ)⌉₊).filter (fun p => p.Prime ∧ p ≠ 2) by
          simp [Rset]]
      apply Finset.sum_congr rfl
      intro s _
      rw [removed_eq_S_R_filter]
      rfl
    rw [hsum]
  have h3 : (∑ q ∈ Qset zLo zHi, ∑ r ∈ Rset zLo q,
        (S_R (AD (AD A q) r) 0 (r : ℝ) : ℝ))
      = ∑ q ∈ Qset zLo zHi, ∑ r ∈ Rset zLo q,
          ((S_R (AD (AD A q) r) 0 zLo : ℝ)
            - ∑ s ∈ Rset zLo r, (S_R (AD (AD (AD A q) r) s) 0 (s : ℝ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro r hr
    exact h2 q hq r hr
  have h4 : ∀ q ∈ Qset zLo zHi,
      (∑ r ∈ Rset zLo q,
          ((S_R (AD (AD A q) r) 0 zLo : ℝ)
            - ∑ s ∈ Rset zLo r, (S_R (AD (AD (AD A q) r) s) 0 (s : ℝ) : ℝ)))
      = (∑ r ∈ Rset zLo q, (S_R (AD (AD A q) r) 0 zLo : ℝ))
        - ∑ r ∈ Rset zLo q, ∑ s ∈ Rset zLo r,
            (S_R (AD (AD (AD A q) r) s) 0 (s : ℝ) : ℝ) := by
    intro q _
    rw [Finset.sum_sub_distrib]
  rw [h1, h3, Finset.sum_congr rfl h4, Finset.sum_sub_distrib]
  ring

/-- The four-segment expression `S₁exp N` of (13) with `k = 11.49 = 1149/100`. -/
noncomputable def S1exp (N : ℕ) : ℝ :=
  (S_R (aSet N) 0 ((N : ℝ) ^ ((1 : ℝ) / 500)) : ℝ)
    - ∑ q ∈ Qset ((N : ℝ) ^ ((1 : ℝ) / 500)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
        (S_R (AD (aSet N) q) 0 ((N : ℝ) ^ ((1 : ℝ) / 500)) : ℝ)
    + ∑ q ∈ Qset ((N : ℝ) ^ ((1 : ℝ) / 500)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
        ∑ r ∈ Rset ((N : ℝ) ^ ((1 : ℝ) / 500)) q,
          (S_R (AD (AD (aSet N) q) r) 0 ((N : ℝ) ^ ((1 : ℝ) / 500)) : ℝ)
    - ∑ q ∈ Qset ((N : ℝ) ^ ((1 : ℝ) / 500)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
        ∑ r ∈ Rset ((N : ℝ) ^ ((1 : ℝ) / 500)) q,
          ∑ s ∈ Rset ((N : ℝ) ^ ((1 : ℝ) / 500)) r,
            (S_R (AD (AD (AD (aSet N) q) r) s) 0 (s : ℝ) : ℝ)

/-- The four-segment expression `S₂exp N` of (14) with `k = 6.18 = 309/50`. -/
noncomputable def S2exp (N : ℕ) : ℝ :=
  (S_R (aSet N) 0 ((N : ℝ) ^ ((1 : ℝ) / 500)) : ℝ)
    - ∑ q ∈ Qset ((N : ℝ) ^ ((1 : ℝ) / 500)) ((N : ℝ) ^ (50 / 309 : ℝ)),
        (S_R (AD (aSet N) q) 0 ((N : ℝ) ^ ((1 : ℝ) / 500)) : ℝ)
    + ∑ q ∈ Qset ((N : ℝ) ^ ((1 : ℝ) / 500)) ((N : ℝ) ^ (50 / 309 : ℝ)),
        ∑ r ∈ Rset ((N : ℝ) ^ ((1 : ℝ) / 500)) q,
          (S_R (AD (AD (aSet N) q) r) 0 ((N : ℝ) ^ ((1 : ℝ) / 500)) : ℝ)
    - ∑ q ∈ Qset ((N : ℝ) ^ ((1 : ℝ) / 500)) ((N : ℝ) ^ (50 / 309 : ℝ)),
        ∑ r ∈ Rset ((N : ℝ) ^ ((1 : ℝ) / 500)) q,
          ∑ s ∈ Rset ((N : ℝ) ^ ((1 : ℝ) / 500)) r,
            (S_R (AD (AD (AD (aSet N) q) r) s) 0 (s : ℝ) : ℝ)

/-- **Equation (13) of `main.tex`** in the early (all-odd) reading:
`S1of_allOdd = S(𝒜; 𝒫, N^{1/11.49})` is the four-segment sum with lower level
`N^{1/500}` and upper level `N^{100/1149}`. -/
theorem S1of_allOdd_eq_expansion (N : ℕ) (hN : 1 ≤ N) : S1of_allOdd N = S1exp N := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz : (N : ℝ) ^ ((1 : ℝ) / 500) ≤ (N : ℝ) ^ (100 / 1149 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    norm_num
  rw [S1of_allOdd_eq_paper_S1, ← S_R_eq_S_ceil]
  exact S_eq_expansion3 (aSet N) _ _ hz

/-- **Equation (14) of `main.tex`** in the early (all-odd) reading:
`S2of_allOdd = S(𝒜; 𝒫, N^{1/6.18})` is the four-segment sum with lower level
`N^{1/500}` and upper level `N^{50/309}`. -/
theorem S2of_allOdd_eq_expansion (N : ℕ) (hN : 1 ≤ N) : S2of_allOdd N = S2exp N := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz : (N : ℝ) ^ ((1 : ℝ) / 500) ≤ (N : ℝ) ^ (50 / 309 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    norm_num
  rw [S2of_allOdd_eq_paper_S2, ← S_R_eq_S_ceil]
  exact S_eq_expansion3 (aSet N) _ _ hz

end Li2026