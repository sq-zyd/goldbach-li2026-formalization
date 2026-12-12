import Conjectures.Goldbach.Li2026.SieveCop
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.AbstractSieve

/-!
# Li 2026: the set and count bridge to the BJS abstract sieve

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
`main.tex:281-288`.  This file only establishes that the objects of the Li-2026 layer
are **the same sets** as those of the abstract BJS weighted sieve
(`Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.AbstractSieve`): no
inequality, no analytic input.

* `aSet_eq_image` — `𝒜 = {N - p : p ≤ N prime}` is exactly the image Finset of `aSet`
  (definitional, `rfl`).
* `siftPrimes_one_eq` — `ChenCore.siftPrimes N 1 z` is the cop-sieve prime list
  `{odd primes p < z : (p, N) = 1}`.  The Li-2026 layer writes this list inline (there
  is no separate `sievePrimesCop` definition): `SieveCop.lean:46`
  `(Finset.range ⌈z⌉₊).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N)`.
* `S_C_eq_sieveCount` — the paper's `S(𝒜; 𝒫(N), z)` is the BJS `sieveCount` with weight
  `1` and the same prime list.  Adaptations to the actual names: `sieveCount` lives in
  the `BuchstabSwitching` namespace (`Bjs/Sieve/AbstractSieve.lean:31`) and is real
  valued, while `S_C` is `ℕ`-valued, hence the cast.

This file: no unfinished proofs, no axioms.
-/

namespace Li2026

open scoped BigOperators

/-- **Set identity**: `aSet N` is the image of the primes `p ≤ N` under `p ↦ N - p`. -/
theorem aSet_eq_image (N : ℕ) :
    aSet N =
      ((Finset.range (N + 1)).filter (fun p => p.Prime)).image (fun p => N - p) := rfl

/-- **Prime-list identity**: the Chen-core sifting primes at `d = 1` are exactly the
cop-sieve primes `{odd primes p < z : (p, N) = 1}` of `SieveCop.lean:46`. -/
theorem siftPrimes_one_eq (N : ℕ) (z : ℝ) :
    ChenCore.siftPrimes N 1 z =
      (Finset.range ⌈z⌉₊).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N) := by
  unfold ChenCore.siftPrimes
  congr 1
  ext p
  simp only [Nat.mul_one, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, h2, hd⟩
    exact ⟨hp, ne_of_gt h2, (hp.coprime_iff_not_dvd).2 hd⟩
  · rintro ⟨hp, h2, hc⟩
    exact ⟨hp, lt_of_le_of_ne hp.two_le h2.symm, (hp.coprime_iff_not_dvd).1 hc⟩

/-- **Count identity**: the paper's `S(𝒜; 𝒫(N), z)` (`S_C`) is the BJS abstract sieve
count `sieveCount` on the same set with weight `1` and the same prime list. -/
theorem S_C_eq_sieveCount (N : ℕ) (z : ℝ) :
    (S_C (aSet N) N z : ℝ) =
      BuchstabSwitching.sieveCount (aSet N) (fun _ => 1)
        (ChenCore.siftPrimes N 1 z) := by
  classical
  rw [siftPrimes_one_eq]
  unfold S_C siftedCop BuchstabSwitching.sieveCount
  rw [Finset.card_filter, Finset.sum_filter]
  push_cast
  simp

end Li2026
