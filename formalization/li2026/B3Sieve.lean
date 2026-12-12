import Conjectures.Goldbach.Li2026.B3Interface
import Conjectures.Goldbach.Li2026.Switching

/-!
# Can the repository's two-linear-form sieve close `B3PerPrime.lo_le`?

**Verdict: not directly — the substitution is fine, the *object* is not.**

The library module `Conjectures/TwinPrimes/CofactorTwoLinearSieve.lean` (2969 lines, project
closure 0, so importing it is within the 16-module budget) proves

`cofactor_upper (:2821) : ∃ C, 0 < C ∧ ∀ Y r, 3 ≤ Y → r.Prime → 2 < r →
  #{s ∈ (Y,2Y] : s.Prime ∧ (r*s-2).Prime} ≤ C * Y / log² Y`,

built from `cofactorSieve (:2704)` — a `BoundingSieve` whose support is
`s ↦ s*(r*s-2)` on `s ∈ (Y,2Y]`, whose `nu` is `goldbachSieveDensity (2*r)`, and whose
main bound is `cof_card_le_sifted (:2778)` with error `z²(1+log z)⁴`.

Three mismatches with our `S_C (AD (AD (aSet N) p₁) p₂) N z` rule out a direct transfer:

1. **different bilinear form.**  `cofactorSieve` counts a *fixed* `r` times the variable
   `s`, with the offset `- 2`; our cofactor satisfies `p₁ * m ≡ N (mod d)`, a *linear*
   congruence whose local density is `1/d`, while `goldbachSieveDensity (2*r)` is the
   *quadratic* density of `x(rx-2) ≡ 0`.  (`cofRootCount_eq_goldbach (:2543)` shows the
   root count is reduced to `goldbachSieveRootCount (2*r) d`, a different root count.)
2. **both forms must be prime.**  `cofactor_upper` requires `s` prime *and* `r*s-2`
   prime (twin-type).  Our `LO` segment requires only that the cofactor `m` be
   `𝒫(N)`-coprime; `m` itself need not be prime, and `N - p₁ m` is the prime.
3. **existential, not explicit, constant.**  `cofactor_upper`'s constant is
   `8210 + (log (max X 3))²` with `X` from `CentralSelberg.scales2`'s `∀ᶠ Y`, i.e. an
   `∃ C` asymptotic; `B3PerPrime` needs the explicit `ε` of the paper's `o(N/(p log²N))`.

What *does* transfer is the substitution: `S_C (AD (AD A p₁) p₂) N z` equals the count of
cofactors `m = a/(p₁p₂)` that are coprime to the sieve primes.  That is
`card_siftedCop_eq_card_aDiv` below (the `siftedCop` analogue of
`Switching.card_siftedSw_eq_card_aDiv`), and it is the form in which any sieve bound has
to be quoted.

With that substitution in hand, `B3PerPrime.lo_le` follows from **one** Selberg-shaped
upper bound plus **one** numeric comparison, both named:

* `SelbergShapeBound` — `S(𝒜_p; 𝒫(N), z) ≤ (N/p)/D + z²(1+log z)⁴`.  This is the
  `OAI.Problem337.SelbergOptimal.siftedSum_le_log_error` shape (source `:870`) (`cof_card_le_sifted` is its twin-type
  instance).  For our data it is **not** in the repository: it needs
  `BoundingSieve` instantiated with `nu d = 1/d` (linear congruence) and the `rem` bounds
  `ApLinearFormRem` below, i.e. the distribution of primes `N - p m` in progressions of
  modulus `p dz` — the same distribution level that S₁/S₂ need (`19101/32000`,
  absent from the repository).
* the numeric comparison `hsum` — where the linear-sieve functions `F`, `f`, the
  distribution function `ϑ₁` and the H/h tables enter; this is (16) itself.
-/

namespace Li2026

open scoped BigOperators

/-- The prime product of the `𝒫(N)`-sieve below level `z` (`SieveCop.primorialCop`
is not imported here, so that this file depends on `B3Interface` only). -/
noncomputable def primorialCopN (N z : ℕ) : ℕ :=
  ∏ q ∈ (Finset.range z).filter (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N), q

/-- **(the substitution lemma)** `S(𝒜_{p₁p₂}; 𝒫(N), z)` equals the number of cofactors
`m = a/(p₁ p₂)` that survive the same sieve.

Hypotheses: `p₁`, `p₂` prime, `p₁ p₂` coprime, and the sieve level `z` at most both
`p₁` and `p₂` — then every sieve prime `q < z` satisfies `q ∤ p₁`, `q ∤ p₂`, so
`q ∣ p₁p₂m ⟺ q ∣ m`.  (In `S₃` these hold: the window starts at `N^{1/11.49}` while the
sieve level is `N^{1/k}` with `k ≥ 11.49`.) -/
theorem card_siftedCop_eq_card_aDiv {A : Finset ℕ} {N p₁ p₂ z : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hcop : Nat.Coprime p₁ p₂)
    (hz₁ : z ≤ p₁) (hz₂ : z ≤ p₂) :
    (siftedCop (AD (AD A p₁) p₂) N ((z : ℕ) : ℝ)).card =
      ((aDiv (AD (AD A p₁) p₂) (p₁ * p₂)).filter (fun m : ℕ =>
        ∀ q ∈ (Finset.range z).filter (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N),
          ¬ q ∣ m)).card := by
  classical
  set d : ℕ := p₁ * p₂ with hd
  have hc : ⌈((z : ℕ) : ℝ)⌉₊ = z := Nat.ceil_natCast z
  have hsift : ∀ a, a ∈ siftedCop (AD (AD A p₁) p₂) N ((z : ℕ) : ℝ) ↔
      a ∈ AD (AD A p₁) p₂ ∧
        ∀ q ∈ (Finset.range z).filter (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N),
          ¬ q ∣ a := by
    intro a
    unfold siftedCop
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by simpa only [hc] using h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by simpa only [hc] using h2⟩
  have hdvd_a : ∀ a ∈ siftedCop (AD (AD A p₁) p₂) N ((z : ℕ) : ℝ), d ∣ a := by
    intro a ha
    obtain ⟨hA, _⟩ := (hsift a).mp ha
    have h1 : p₁ ∣ a := (AD_mem.mp (AD_mem.mp hA).1).2
    have h2 : p₂ ∣ a := (AD_mem.mp hA).2
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hsplit : ∀ a ∈ siftedCop (AD (AD A p₁) p₂) N ((z : ℕ) : ℝ), a = d * (a / d) := by
    intro a ha
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel (hdvd_a a ha)).symm
  have hinj : Set.InjOn (fun a => a / d) ↑(siftedCop (AD (AD A p₁) p₂) N ((z : ℕ) : ℝ)) := by
    intro a ha b hb hab
    rw [hsplit a ha, hsplit b hb]
    exact congrArg (fun x => d * x) hab
  have hqcop : ∀ q ∈ (Finset.range z).filter
      (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N), Nat.Coprime q d := by
    intro q hq
    obtain ⟨hqr, hqP, _, _⟩ := Finset.mem_filter.mp hq
    have hqz : q < z := Finset.mem_range.mp hqr
    have hq1 : Nat.Coprime q p₁ := (Nat.coprime_primes hqP hp₁).mpr (by omega)
    have hq2 : Nat.Coprime q p₂ := (Nat.coprime_primes hqP hp₂).mpr (by omega)
    exact hq1.mul_right hq2
  have hset : (siftedCop (AD (AD A p₁) p₂) N ((z : ℕ) : ℝ)).image (fun a => a / d) =
      ((aDiv (AD (AD A p₁) p₂) d).filter (fun m : ℕ =>
        ∀ q ∈ (Finset.range z).filter (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N),
          ¬ q ∣ m)) := by
    ext m
    constructor
    · intro hm
      obtain ⟨a, haS, hval⟩ := Finset.mem_image.mp hm
      have hdvd : d ∣ a := hdvd_a a haS
      have haAD : a ∈ AD (AD A p₁) p₂ := ((hsift a).mp haS).1
      have hsie := ((hsift a).mp haS).2
      refine Finset.mem_filter.mpr ⟨(mem_aDiv).mpr ⟨a, ⟨haAD, hdvd⟩, hval⟩, ?_⟩
      intro q hq hqm
      apply hsie q hq
      rw [hsplit a haS, hval]
      exact dvd_mul_of_dvd_right hqm d
    · intro hm
      obtain ⟨hmain, hmsie⟩ := Finset.mem_filter.mp hm
      obtain ⟨a, ⟨haAD, hdvd⟩, ham⟩ := (mem_aDiv).mp hmain
      refine Finset.mem_image.mpr ⟨a, (hsift a).mpr ⟨haAD, ?_⟩, ham⟩
      intro q hq hqa
      have hqcd : Nat.Coprime q d := hqcop q hq
      have hqm : q ∣ a / d := by
        have ha' : a = d * (a / d) := by
          rw [Nat.mul_comm]
          exact (Nat.div_mul_cancel hdvd).symm
        rw [ha', mul_comm d (a / d)] at hqa
        exact Nat.Coprime.dvd_of_dvd_mul_right hqcd hqa
      exact hmsie q hq (by rw [← ham]; exact hqm)
  rw [← Finset.card_image_of_injOn hinj, hset]

/-- **The shape of a Selberg upper bound** at level `z`: main term `(N/p)/D` plus the
sieve's trivial error `z²(1+log z)⁴`, where `D` is the Selberg normalizer (the
`∏(1-1/q)`-scale quantity).  `cof_card_le_sifted`
(`Conjectures/TwinPrimes/CofactorTwoLinearSieve.lean:2778`) is the twin-type instance:
there `D = OAI.Problem337.GoldbachSelberg.denominator (2*r) P z` and the set is the twin-type one. -/
structure SelbergShapeBound (N p z : ℕ) (D : ℝ) : Prop where
  bound : (S_C (AD (aSet N) p) N ((z : ℕ) : ℝ) : ℝ) ≤
    (N : ℝ) / (p : ℝ) / D + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4

/-- The `LO` half of `B3PerPrime` from a Selberg-shaped bound plus the numeric
comparison (where `F`, `f`, `ϑ₁` and the H/h tables enter, i.e. equation (16)). -/
theorem lo_le_of_selberg {N p z : ℕ} {D ε : ℝ}
    (h : SelbergShapeBound N p z D)
    (hsum : (N : ℝ) / (p : ℝ) / D + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4
      ≤ segMain N p z + errTerm N ε p) :
    (S_C (AD (aSet N) p) N ((z : ℕ) : ℝ) : ℝ) ≤ segMain N p z + errTerm N ε p :=
  le_trans h.bound hsum

/-- Number of cofactors `m ∈ [0, Y)` whose linear form `N - p*m` is prime and which are
divisible by `d`. -/
noncomputable def cofPrimeCountDiv (N p d Y : ℕ) : ℕ :=
  ((Finset.range Y).filter (fun m : ℕ => (N - p * m).Prime ∧ d ∣ m)).card

/-- Number of cofactors `m ∈ [0, Y)` whose linear form `N - p*m` is prime. -/
noncomputable def cofPrimeCount (N p Y : ℕ) : ℕ :=
  ((Finset.range Y).filter (fun m : ℕ => (N - p * m).Prime)).card

/-- **X, the only missing analytic input**: the primes `N - p*m` are equidistributed in
progressions `m ≡ 0 (mod d)` for `d` dividing the sieve modulus, with explicit error
`err d`.  This is exactly what `cofactorSieve`'s `rem` supplies for the twin-type form
(`cof_rem_bound`, `:2752`), and what our linear form would need instead; the repository
has no such statement at distribution level `> 1/2`. -/
structure ApLinearFormRem (N p z Y : ℕ) (err : ℕ → ℝ) : Prop where
  /-- the error terms are nonnegative. -/
  err_nonneg : ∀ d, 0 ≤ err d
  /-- equidistribution of the primes `N - p*m` in the residue class `m ≡ 0 (mod d)`. -/
  deviation : ∀ d, 0 < d → d ∣ primorialCopN N z →
    |(cofPrimeCountDiv N p d Y : ℝ) - (cofPrimeCount N p Y : ℝ) / (d : ℝ)| ≤ err d
  /-- the errors are negligible against the main term of the paper. -/
  err_negligible : ((Finset.range (z + 1)).filter
      (fun d : ℕ => 0 < d ∧ d ∣ primorialCopN N z)).sum err
    ≤ (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2

/-- `primorialCopN N z` 无平方因子：它是一堆互不相同的素数的乘积。 -/
theorem squarefree_primorialCopN (N z : ℕ) : Squarefree (primorialCopN N z) := by
  have ht : ∀ p ∈ (Finset.range z).filter (fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N),
      p.Prime := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  have hpf : (primorialCopN N z).primeFactors
      = (Finset.range z).filter (fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N) := by
    simpa [primorialCopN] using Nat.primeFactors_prod ht
  have h := Nat.squarefree_prod_primeFactors (primorialCopN N z)
  rw [hpf] at h
  simpa [primorialCopN] using h

end Li2026
