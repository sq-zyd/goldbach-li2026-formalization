import Mathlib
import Conjectures.Goldbach.Li2026PaperImpliesFrozen

/-!
# Wang's `S₂` normalisation vs. the platform theta

Wang's `S₂` package writes its singular series as a Euler product over the primes with local
factor `1 - 1/(p-1)^2` (`p > 2`), and its main term as

`H(N) = S * ∏_{p | N, p > 2} (p-1)/(p-2) * N / (log N)^2`.

This file bridges that normalisation to the platform's encoding:

* `wangUniversal = ChenCore.twinConst` (the infinite product is *the* twin-prime constant);
* `wangH N = Li2026.theta N` (the main term is *the* platform theta).

The only non-trivial point is index bookkeeping: `ChenCore.twinConst` is a product over the
subtype `Nat.Primes`, whereas `wangUniversal` is a product over `ℕ` in which the non-primes
(and `p = 2`) contribute the factor `1`.  `tprod_subtype_eq_of_mulSupport_subset` converts
between the two, using that the multiplicative support of `p ↦ 1 - wangDefect p` is contained
in the primes (for composite `p`, `wangDefect p = 0`; for `p = 2`, `¬ 2 < 2`).

No `sorry`, no `axiom`, no `native_decide`, no `set_option`.
-/

open scoped BigOperators

/-- Wang's local defect `1/(p-1)^2` at the primes `p > 2`, and `0` elsewhere. -/
noncomputable def wangDefect (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0

/-- Wang's universal singular series `∏_p (1 - wangDefect p)` (product over `ℕ`; all but the
primes `p > 2` contribute `1`). -/
noncomputable def wangUniversal : ℝ := ∏' p : ℕ, (1 - wangDefect p)

/-- The `p = 2` and composite cases of the local factor combine into a single `if`. -/
lemma one_sub_wangDefect (p : ℕ) :
    1 - wangDefect p =
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  unfold wangDefect
  by_cases h : p.Prime ∧ 2 < p <;> simp [h]

/-- Every point where the local factor differs from `1` is a prime. -/
lemma mulSupport_one_sub_wangDefect_subset :
    Function.mulSupport (fun p : ℕ => 1 - wangDefect p) ⊆ {p : ℕ | p.Prime} := by
  intro p hp
  simp only [Function.mem_mulSupport] at hp
  by_contra hnp
  apply hp
  have hzero : wangDefect p = 0 := by
    unfold wangDefect
    exact ite_eq_right (fun h => hnp h.1)
  simp [hzero]

/-- **(a)** Wang's universal singular series is the platform's `ChenCore.twinConst`. -/
theorem wangUniversal_eq_twinConst : wangUniversal = ChenCore.twinConst := by
  have hsub :=
    tprod_subtype_eq_of_mulSupport_subset
      (f := fun p : ℕ => 1 - wangDefect p) (s := {p : ℕ | p.Prime})
      mulSupport_one_sub_wangDefect_subset
  -- On the subtype of primes the `p.Prime` conjunct of the local factor is automatic.
  have hprime : ∀ p : {p : ℕ // p.Prime},
      1 - wangDefect (p : ℕ) =
        if 2 < (p : ℕ) then 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 else 1 := by
    intro p
    have hp : (p : ℕ).Prime := p.2
    rw [one_sub_wangDefect]
    by_cases h : 2 < (p : ℕ) <;> simp [h, hp]
  unfold wangUniversal ChenCore.twinConst
  rw [← hsub]
  show (∏' p : {p : ℕ // p.Prime}, (1 - wangDefect (p : ℕ))) =
    ∏' p : {p : ℕ // p.Prime},
      (if 2 < (p : ℕ) then 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 else 1)
  exact tprod_congr hprime

/-- Wang's divisor correction `∏_{p | N, p > 2} (p-1)/(p-2)`. -/
noncomputable def wangDivisors (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun l => 2 < l), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Wang's `S₂` main term. -/
noncomputable def wangH (N : ℕ) : ℝ :=
  wangUniversal * wangDivisors N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2

/-- **(b)** Wang's main term is exactly the platform's `Li2026.theta` (definitional identity
once the singular series is identified). -/
theorem wangH_eq_theta (N : ℕ) : wangH N = Li2026.theta N := by
  unfold wangH wangDivisors Li2026.theta
  simp only [wangUniversal_eq_twinConst]

#print axioms wangUniversal_eq_twinConst
#print axioms wangH_eq_theta
