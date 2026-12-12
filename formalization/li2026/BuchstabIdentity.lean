import Conjectures.Goldbach.Li2026.Interval

/-!
# Li 2026: the Buchstab identity at the identity level

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
`main.tex:361`: the one-line identity

  `S(𝒜; 𝒫(N), z₁) = S(𝒜; 𝒫(N), z₂) + ∑_{z₁ ≤ p < z₂, p 奇素数} S(𝒜_p; 𝒫(N), p)`

and the iterated ("three level") form used for (15) of §4.  This file is the **pure
identity layer**: no distribution level, no sieve estimates, no `Interface`/`External`
imports.  It turns `S₃`'s black-box sum into a difference of three sieve counts.

* `S_eq_sub_sum_removed` — the two-level form, real levels `zLo ≤ zHi`.
* `removed_eq_S_R_filter` — `removed A 0 p` *is* the paper's `S(𝒜_p; 𝒫(N), p)`
  on the sub-collection `𝒜_p = {a ∈ 𝒜 : p ∣ a}`.
* `S_eq_three_level` — the three-level form, obtained by two applications.

This file: no `sorry`, no axioms.
-/

namespace Li2026

/-- **Two-level Buchstab identity** (`main.tex:361`): descending the real level from
`zHi` to `zLo` removes exactly one `removed` mass per odd prime `p` with
`⌈zLo⌉₊ ≤ p < ⌈zHi⌉₊`.  The `0` slot is the paper's `𝒫(N)` bookkeeping argument, which
`S_R` ignores (`SieveReal.lean:69-70`). -/
theorem S_eq_sub_sum_removed (A : Finset ℕ) (zLo zHi : ℝ) (hz : zLo ≤ zHi) :
    (S_R A 0 zHi : ℝ)
      = (S_R A 0 zLo : ℝ)
        - ∑ p ∈ ((Finset.Ico ⌈zLo⌉₊ ⌈zHi⌉₊).filter (fun p => p.Prime ∧ p ≠ 2)),
            (removed A 0 p : ℝ) := by
  have hmono : ⌈zLo⌉₊ ≤ ⌈zHi⌉₊ := Nat.ceil_mono hz
  have h := S_N_eq_sum hmono A 0
  have hc : (S_N A 0 ⌈zLo⌉₊ : ℝ)
      = (S_N A 0 ⌈zHi⌉₊ : ℝ)
        + ∑ p ∈ ((Finset.Ico ⌈zLo⌉₊ ⌈zHi⌉₊).filter (fun p => p.Prime ∧ p ≠ 2)),
            (removed A 0 p : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast at this
    exact this
  rw [S_R_eq_S_N_ceil A 0 zHi, S_R_eq_S_N_ceil A 0 zLo]
  linarith [hc]

/-- **The removed mass is the paper's inner sieve.**  `removed A 0 p` counts the
`a ∈ 𝒜` divisible by `p` and coprime to `P(p)`; this equals `S(𝒜_p; 𝒫(N), p)` with
`𝒜_p = {a ∈ 𝒜 : p ∣ a}` (`main.tex:294-296`). -/
theorem removed_eq_S_R_filter (A : Finset ℕ) (p : ℕ) :
    removed A 0 p = S_R (A.filter (fun a => p ∣ a)) 0 (p : ℝ) := by
  unfold removed S_R
  rw [primorialOddR_nat, sifted_eq_filter, Finset.filter_filter, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro a _
  exact and_comm

/-- **Three-level Buchstab identity**: iterate `S_eq_sub_sum_removed` twice.  This is
the shape of (15) (`main.tex:394-396`): one `S(…, z₀)` minus the two prime windows
`[⌈z₀⌉₊, ⌈z₁⌉₊)`, `[⌈z₁⌉₊, ⌈z₂⌉₊)`. -/
theorem S_eq_three_level (A : Finset ℕ) (z0 z1 z2 : ℝ) (h01 : z0 ≤ z1) (h12 : z1 ≤ z2) :
    (S_R A 0 z2 : ℝ)
      = (S_R A 0 z0 : ℝ)
        - ∑ p ∈ ((Finset.Ico ⌈z0⌉₊ ⌈z1⌉₊).filter (fun p => p.Prime ∧ p ≠ 2)),
            (removed A 0 p : ℝ)
        - ∑ p ∈ ((Finset.Ico ⌈z1⌉₊ ⌈z2⌉₊).filter (fun p => p.Prime ∧ p ≠ 2)),
            (removed A 0 p : ℝ) := by
  have hA := S_eq_sub_sum_removed A z1 z2 h12
  have hB := S_eq_sub_sum_removed A z0 z1 h01
  rw [hA, hB]

end Li2026
