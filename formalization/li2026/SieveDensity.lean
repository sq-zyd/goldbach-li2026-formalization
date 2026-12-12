import Mathlib.NumberTheory.SelbergSieve
import Conjectures.Goldbach.Li2026.Setup
import Conjectures.Goldbach.Li2026.SieveCop

/-!
# Li 2026: the sieve density on the correct denominator

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
`main.tex:274-289`.  The paper's sieve set is

  `𝒜 = {N - p : p <= N prime}`,

and for an odd prime `q` the congruence behind `q | N - p` is `p = N (mod q)`,
so among the primes `p <= N` the proportion with `q | N - p` is `1/(q-1)`,
not `1/q`.  Equivalently

  `#𝒜_q = #{p <= N prime : p = N (mod q)} ≈ π(N)/(q-1)`,

not `N/q`.  This file therefore rebuilds the sieve upper bound with Mathlib's
`BoundingSieve`, whose density function `nu` we are free to choose, and chooses
the correct one:

  `nuCop n = ∏_{q | n} 1/(q-1)`,

which is multiplicative by construction (`ArithmeticFunction.prodPrimeFactors`).

Contents:
* `nuCop`, `nuCop_isMultiplicative`, `nuCop_apply_prime`;
* `primorialCop_squarefree`;
* `sieveDensity N z : BoundingSieve` with `support = aSet N`, `prodPrimes = primorialCop N z`,
  unit weights, `totalMass = #(aSet N)`, `nu = nuCop`;
* `mainSum_moebius_eq` : the Moebius main term is `∏_{q | P} (1 - 1/(q-1))`;
* `siftedSum_le_density_bound` : the upper bound with the *correct* main term;
* `S_C_eq_siftedSum` : the paper's `S(𝒜; 𝒫(N), z)` is this sifted sum.

This file: no `sorry`, no axioms.
-/

namespace Li2026

open Finset
open scoped BigOperators

noncomputable section

/-! ## 1. The density function -/

/-- The correct sieve density for `𝒜 = {N - p}`: at a prime `q` the proportion of
`a ∈ 𝒜` divisible by `q` is `1/(q-1)`.  Extended multiplicatively to all `n` by
`ArithmeticFunction.prodPrimeFactors` (and set to `0` at `n = 0`, which is never used). -/
noncomputable def nuCop : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun q : ℕ => 1 / ((q : ℝ) - 1))

theorem nuCop_isMultiplicative : nuCop.IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors _

theorem nuCop_apply_prime {q : ℕ} (hq : q.Prime) : nuCop q = 1 / ((q : ℝ) - 1) := by
  rw [nuCop, ArithmeticFunction.prodPrimeFactors_apply hq.ne_zero, hq.primeFactors]
  simp

/-! ## 2. Squarefreeness of the sieve modulus and the `BoundingSieve` instance -/

/-- The sieve modulus `P(z) = ∏_{p < z, p odd, (p,N)=1} p` is squarefree: it is a product of
distinct primes. -/
theorem primorialCop_squarefree (N : ℕ) (z : ℝ) : Squarefree (primorialCop N z) := by
  classical
  rw [primorialCop]
  refine Finset.squarefree_prod_of_pairwise_isCoprime (f := fun q : ℕ => q) ?_ ?_
  · intro p hp q hq hpq
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hq' : q.Prime := (Finset.mem_filter.mp hq).2.1
    show IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes hp' hq').mpr hpq
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1.squarefree

/-- Every prime dividing the sieve modulus is an odd prime coprime to `N`.  This is the
membership form of the filter defining `primorialCop`. -/
theorem prime_mem_primorialCop_filter {N p : ℕ} {z : ℝ} (hp : p.Prime)
    (hdvd : p ∣ primorialCop N z) :
    p ∈ (Finset.range ⌈z⌉₊).filter (fun q => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N) := by
  classical
  have hdvd' : p ∣ ((Finset.range ⌈z⌉₊).filter
      (fun q => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N)).prod (fun q => q) := by
    simpa only [primorialCop] using hdvd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q : ℕ => q)).mp hdvd'
  have hq' : q.Prime := (Finset.mem_filter.mp hq).2.1
  have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hq').mp hpq
  subst hpq'
  exact hq

/-- The `BoundingSieve` for the paper's `𝒜 = {N - p : p <= N prime}` with the correct
density `nuCop`, whose value at a prime `q` is `1/(q-1)` and not `1/q`.  The unit weights
make `siftedSum` the cardinality of the sifted set, and `totalMass` is `#𝒜`; the value of
`totalMass` is only a reference point for `rem`. -/
noncomputable def sieveDensity (N : ℕ) (z : ℝ) : BoundingSieve where
  support := aSet N
  prodPrimes := primorialCop N z
  prodPrimes_squarefree := primorialCop_squarefree N z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := ((aSet N).card : ℝ)
  nu := nuCop
  nu_mult := nuCop_isMultiplicative
  nu_pos_of_prime := by
    intro p hp _hdvd
    rw [nuCop_apply_prime hp]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact one_div_pos.mpr hpos
  nu_lt_one_of_prime := by
    intro p hp hdvd
    rw [nuCop_apply_prime hp]
    have hpne : p ≠ 2 := (Finset.mem_filter.mp (prime_mem_primorialCop_filter hp hdvd)).2.2.1
    have hp3 : (2 : ℝ) < (p : ℝ) := by
      have h3 : 2 < p := by
        have h2 := hp.two_le
        omega
      exact_mod_cast h3
    rw [div_lt_one (by linarith : (0 : ℝ) < (p : ℝ) - 1)]
    linarith

/-! ## 3. Evaluation of the Moebius main term -/

/-- The Moebius main term of the sieve, with the correct density, evaluates to
`∏_{q | P(z)} (1 - 1/(q-1))`.  This is `IsMultiplicative.prodPrimeFactors_one_sub`
applied to the multiplicative function `nuCop`, whose prime value is `1/(q-1)`. -/
theorem mainSum_moebius_eq (N : ℕ) (z : ℝ) :
    (sieveDensity N z).mainSum (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))
      = ∏ q ∈ (primorialCop N z).primeFactors, (1 - 1 / ((q : ℝ) - 1)) := by
  have hP : primorialCop N z ≠ 0 := (primorialCop_squarefree N z).ne_zero
  have hred : (sieveDensity N z).mainSum (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))
      = ∑ d ∈ (primorialCop N z).divisors,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * nuCop d := by
    rw [BoundingSieve.mainSum]
    simp only [sieveDensity]
  calc (sieveDensity N z).mainSum (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))
      = ∑ d ∈ (primorialCop N z).divisors,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * nuCop d := hred
    _ = ∑ d ∈ (primorialCop N z).divisors,
          ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) * nuCop d := by
        refine Finset.sum_congr rfl ?_
        intro d _
        simp only [ArithmeticFunction.intCoe_apply]
    _ = ∏ q ∈ (primorialCop N z).primeFactors, (1 - nuCop q) :=
        (ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub nuCop
          nuCop_isMultiplicative hP).symm
    _ = ∏ q ∈ (primorialCop N z).primeFactors, (1 - 1 / ((q : ℝ) - 1)) := by
        refine Finset.prod_congr rfl ?_
        intro q hq
        rw [nuCop_apply_prime (Nat.prime_of_mem_primeFactors hq)]

/-! ## 4. The upper bound with the correct density -/

/-- `μ` is an upper Moebius function: `∑_{d | n} μ(d)` is `1` at `n = 1` and `0` otherwise,
so the defining inequality of `BoundingSieve.IsUpperMoebius` is an equality. -/
theorem isUpperMoebius_moebius :
    BoundingSieve.IsUpperMoebius (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
  intro n
  have hcoe : (∑ i ∈ n.divisors, ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) i))
      = ∑ i ∈ n.divisors, ((ArithmeticFunction.moebius i : ℤ) : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [ArithmeticFunction.intCoe_apply]
  have h : (∑ i ∈ n.divisors, ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) i))
      = if n = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_coe_moebius,
      ArithmeticFunction.one_apply]
  rw [← hcoe]
  exact le_of_eq h.symm

/-- **The sieve upper bound with the correct density.**  The main term is
`#𝒜 * ∏_{q | P(z)} (1 - 1/(q-1))`, with `1/(q-1)` rather than `1/q`. -/
theorem siftedSum_le_density_bound (N : ℕ) (z : ℝ) :
    (sieveDensity N z).siftedSum
      ≤ ((aSet N).card : ℝ) *
          (∏ q ∈ (primorialCop N z).primeFactors, (1 - 1 / ((q : ℝ) - 1)))
        + (sieveDensity N z).errSum (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
  have h := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius
    (s := sieveDensity N z) (muPlus := fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))
    isUpperMoebius_moebius
  rw [mainSum_moebius_eq N z] at h
  simpa only [sieveDensity] using h

/-! ## 5. Identification with the paper's sifted count `S_C` -/

/-- The cop-sieve predicate is exactly coprimality with the primorial `P(z)`. -/
theorem coprime_primorialCop_iff {N a : ℕ} {z : ℝ} :
    Nat.Coprime (primorialCop N z) a ↔
      ∀ p ∈ (Finset.range ⌈z⌉₊).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N),
        ¬ p ∣ a := by
  rw [primorialCop, Nat.coprime_prod_left_iff]
  refine forall₂_congr (fun p hp => ?_)
  exact Nat.Prime.coprime_iff_not_dvd (Finset.mem_filter.mp hp).2.1

/-- **The paper's `S_C` is the Selberg sifted sum** of the density layer. -/
theorem S_C_eq_siftedSum (N : ℕ) (z : ℝ) :
    (S_C (aSet N) N z : ℝ) = (sieveDensity N z).siftedSum := by
  classical
  have hset : siftedCop (aSet N) N z
      = (aSet N).filter (fun a => Nat.Coprime (primorialCop N z) a) := by
    ext a
    rw [siftedCop]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h1, coprime_primorialCop_iff.mpr h2⟩
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h1, coprime_primorialCop_iff.mp h2⟩
  rw [S_C_eq_filter, hset, BoundingSieve.siftedSum]
  change ((aSet N).filter (fun a => Nat.Coprime (sieveDensity N z).prodPrimes a)).card
      = ∑ d ∈ aSet N, if Nat.Coprime (sieveDensity N z).prodPrimes d then (1 : ℝ) else 0
  rw [Finset.natCast_card_filter]

/-! ## 6. General support, the `𝒜_p` layer, and the density comparison -/

/-- The same density layer with an arbitrary finite support `A`; the paper applies it to
`A = 𝒜_p = {a ∈ 𝒜 : p ∣ a}`.  The sieve modulus and density are unchanged. -/
noncomputable def sieveDensityOn (A : Finset ℕ) (N : ℕ) (z : ℝ) : BoundingSieve where
  support := A
  prodPrimes := primorialCop N z
  prodPrimes_squarefree := primorialCop_squarefree N z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := ((A.card : ℝ))
  nu := nuCop
  nu_mult := nuCop_isMultiplicative
  nu_pos_of_prime := (sieveDensity N z).nu_pos_of_prime
  nu_lt_one_of_prime := (sieveDensity N z).nu_lt_one_of_prime

/-- The old name is the special case `A = aSet N` (definitionally). -/
theorem sieveDensity_eq_sieveDensityOn (N : ℕ) (z : ℝ) :
    sieveDensity N z = sieveDensityOn (aSet N) N z := rfl

/-- The Moebius main term does not depend on the support: same value as
`mainSum_moebius_eq`. -/
theorem mainSum_moebius_eq_on (A : Finset ℕ) (N : ℕ) (z : ℝ) :
    (sieveDensityOn A N z).mainSum (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))
      = ∏ q ∈ (primorialCop N z).primeFactors, (1 - 1 / ((q : ℝ) - 1)) := by
  have hP : primorialCop N z ≠ 0 := (primorialCop_squarefree N z).ne_zero
  have hred : (sieveDensityOn A N z).mainSum
        (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))
      = ∑ d ∈ (primorialCop N z).divisors,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * nuCop d := by
    rw [BoundingSieve.mainSum]
    simp only [sieveDensityOn]
  calc (sieveDensityOn A N z).mainSum
        (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))
      = ∑ d ∈ (primorialCop N z).divisors,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * nuCop d := hred
    _ = ∑ d ∈ (primorialCop N z).divisors,
          ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) * nuCop d := by
        refine Finset.sum_congr rfl ?_
        intro d _
        simp only [ArithmeticFunction.intCoe_apply]
    _ = ∏ q ∈ (primorialCop N z).primeFactors, (1 - nuCop q) :=
        (ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub nuCop
          nuCop_isMultiplicative hP).symm
    _ = ∏ q ∈ (primorialCop N z).primeFactors, (1 - 1 / ((q : ℝ) - 1)) := by
        refine Finset.prod_congr rfl ?_
        intro q hq
        rw [nuCop_apply_prime (Nat.prime_of_mem_primeFactors hq)]

/-- **The upper bound for an arbitrary support `A`.** -/
theorem siftedSum_le_density_bound_on (A : Finset ℕ) (N : ℕ) (z : ℝ) :
    (sieveDensityOn A N z).siftedSum
      ≤ ((A.card : ℝ)) *
          (∏ q ∈ (primorialCop N z).primeFactors, (1 - 1 / ((q : ℝ) - 1)))
        + (sieveDensityOn A N z).errSum
            (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
  have h := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius
    (s := sieveDensityOn A N z) (muPlus := fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))
    isUpperMoebius_moebius
  rw [mainSum_moebius_eq_on A N z] at h
  rwa [show (sieveDensityOn A N z).totalMass = ((A.card : ℝ)) from rfl] at h

/-- The paper's sifted count `S_C A N z` is the sifted sum of the general-support layer. -/
theorem S_C_eq_siftedSum_on (A : Finset ℕ) (N : ℕ) (z : ℝ) :
    (S_C A N z : ℝ) = (sieveDensityOn A N z).siftedSum := by
  classical
  have hset : siftedCop A N z
      = A.filter (fun a => Nat.Coprime (primorialCop N z) a) := by
    ext a
    rw [siftedCop]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h1, coprime_primorialCop_iff.mpr h2⟩
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h1, coprime_primorialCop_iff.mp h2⟩
  rw [S_C_eq_filter, hset, BoundingSieve.siftedSum]
  change ((A.filter (fun a => Nat.Coprime (sieveDensityOn A N z).prodPrimes a)).card
      : ℝ) = ∑ d ∈ A, if Nat.Coprime (sieveDensityOn A N z).prodPrimes d
        then (1 : ℝ) else 0
  rw [Finset.natCast_card_filter]

/-- The main term of the density bound, isolated so that it can be compared and estimated. -/
noncomputable def denseMain (A : Finset ℕ) (N : ℕ) (z : ℝ) : ℝ :=
  ((A.card : ℝ)) * (∏ q ∈ (primorialCop N z).primeFactors, (1 - 1 / ((q : ℝ) - 1)))

/-- The sifted sum is at most the density main term plus the error sum. -/
theorem siftedSum_le_denseMain_add_errSum (A : Finset ℕ) (N : ℕ) (z : ℝ) :
    (sieveDensityOn A N z).siftedSum
      ≤ denseMain A N z + (sieveDensityOn A N z).errSum
          (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
  rw [denseMain]
  exact siftedSum_le_density_bound_on A N z

/-- **The bound on the `𝒜_p` layer**: the elements of `𝒜` divisible by `p`.  This is the
shape in which the paper applies the sieve to each prime `p` of the recursion. -/
theorem siftedSum_le_density_bound_Ap (N p : ℕ) (z : ℝ) :
    (S_C ((aSet N).filter (fun a => p ∣ a)) N z : ℝ)
      ≤ (((aSet N).filter (fun a => p ∣ a)).card : ℝ)
          * (∏ q ∈ (primorialCop N z).primeFactors, (1 - 1 / ((q : ℝ) - 1)))
        + (sieveDensityOn ((aSet N).filter (fun a => p ∣ a)) N z).errSum
            (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ)) := by
  rw [S_C_eq_siftedSum_on ((aSet N).filter (fun a => p ∣ a)) N z]
  exact siftedSum_le_density_bound_on ((aSet N).filter (fun a => p ∣ a)) N z

/-! ### The density factor `1 - 1/(q-1)` versus `1 - 1/q` -/

/-- The correct density factor is `(q-2)/(q-1)`; the old layer used `(q-1)/q`. -/
theorem one_sub_inv_pred_eq (q : ℕ) (hq : 2 < q) :
    1 - 1 / ((q : ℝ) - 1) = ((q : ℝ) - 2) / ((q : ℝ) - 1) := by
  have hq2 : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The correct density factor is positive for every odd prime. -/
theorem one_sub_inv_pred_pos (q : ℕ) (hq : 2 < q) : 0 < 1 - 1 / ((q : ℝ) - 1) := by
  rw [one_sub_inv_pred_eq q hq]
  have hq2 : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  apply div_pos
  · linarith
  · linarith

/-- The correct density factor is strictly **smaller** than the old one: this is why the
old main term `∏ (1 - 1/q)` was too large. -/
theorem one_sub_inv_pred_lt_one_sub_inv (q : ℕ) (hq : 2 < q) :
    1 - 1 / ((q : ℝ) - 1) < 1 - 1 / (q : ℝ) := by
  have hq2 : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hlt : (q : ℝ) - 1 < (q : ℝ) := by linarith
  have h := one_div_lt_one_div_of_lt hq1 hlt
  linarith

end

end Li2026
