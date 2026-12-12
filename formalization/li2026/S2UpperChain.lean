import Conjectures.Goldbach.Li2026.S1UpperChain
import Conjectures.Goldbach.Li2026.S1S2ExpansionCop
import Conjectures.Goldbach.Li2026.Interface

/-!
# Li 2026: the upper chain for `S₂` (assembly only)

This file mirrors `S1UpperChain.lean` at the level `N^{50/309}` used in `S2of`
(paper `main.tex:359-390`).  After the convention ruling recorded in notebook step 72,
`Interface.S2of` **is** the cop-sieve count `(S_C (aSet N) N z : ℝ)`, the same
definition as `S1S2ExpansionCop.S2ofC`, so the chain here needs no `S_R ≤ S_C` bridge:
`S₂ ≤ s2Main N + s2Err N` follows directly from the density bound.

The only genuinely new lemma is the elementary identity `inv_pred_sub_inv`
(`1/(q-1) - 1/q = 1/(q(q-1))`), the first step towards comparing the correct density
factor `1 - 1/(q-1)` with the classical Mertens factor `1 - 1/q`; the paper's (18)
(`main.tex:390`, constant `6.533916`) is a **lower** bound and is kept as an explicit
hypothesis below, exactly as for `S₁`.

This file: no unfinished proofs, no axioms.
-/

namespace Li2026

open Finset
open scoped BigOperators

noncomputable section

/-! ## 1. The main term and the error term -/

/-- The main term of the density bound for `S₂`, at level `N^{50/309}`. -/
noncomputable def s2Main (N : ℕ) : ℝ :=
  denseMain (aSet N) N ((N : ℝ) ^ (50 / 309 : ℝ))

/-- The error sum of the density bound for `S₂`, with the Moebius weights. -/
noncomputable def s2Err (N : ℕ) : ℝ :=
  (sieveDensityOn (aSet N) N ((N : ℝ) ^ (50 / 309 : ℝ))).errSum
    (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))

/-- The error term is a sum of absolute values, hence nonnegative. -/
theorem s2Err_nonneg : ∀ N, 0 ≤ s2Err N := by
  intro N
  simp only [s2Err, BoundingSieve.errSum]
  exact Finset.sum_nonneg (fun d _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-! ## 2. The chain `S₂ ≤ main + error` -/

/-- **The core chain for `S₂`**: the cop-layer count at level `N^{50/309}` is at most
the density main term plus the error sum. -/
theorem S2ofC_le_s2Main_add_s2Err (N : ℕ) : S2ofC N ≤ s2Main N + s2Err N := by
  unfold S2ofC s2Main s2Err
  rw [S_C_eq_siftedSum_on (aSet N) N ((N : ℝ) ^ (50 / 309 : ℝ))]
  exact siftedSum_le_denseMain_add_errSum (aSet N) N ((N : ℝ) ^ (50 / 309 : ℝ))

/-- **`S₂ ≤ main + error`** for `Interface.S2of`.  Since `S2of` is now defined as the
cop-sieve count, this is the previous theorem by definitional equality; no bridge from
`S_R` is involved. -/
theorem S2of_le_main_add_err (N : ℕ) : (S2of N : ℝ) ≤ s2Main N + s2Err N :=
  S2ofC_le_s2Main_add_s2Err N

/-! ## 3. The main term in the paper's product shape -/

/-- The main term is `#𝒜` times the Euler product over the prime factors of the sieve
modulus at level `N^{50/309}`.  Definitional. -/
theorem s2Main_eq_prod (N : ℕ) :
    s2Main N = ((aSet N).card : ℝ) *
      ∏ q ∈ (primorialCop N ((N : ℝ) ^ (50 / 309 : ℝ))).primeFactors,
        (1 - 1 / ((q : ℝ) - 1)) := rfl

/-- The same statement, kept under a second name for document references.  Definitional. -/
theorem s2Main_unfold (N : ℕ) :
    s2Main N = ((aSet N).card : ℝ) *
      ∏ q ∈ (primorialCop N ((N : ℝ) ^ (50 / 309 : ℝ))).primeFactors,
        (1 - 1 / ((q : ℝ) - 1)) := rfl

/-! ## 4. Comparing the density factor with the classical one -/

/-- The correct density factor differs from the classical `1 - 1/q` factor by
`1/(q(q-1))`; this is the first step of the Mertens comparison. -/
theorem inv_pred_sub_inv (q : ℕ) (hq : 2 ≤ q) :
    1 / ((q : ℝ) - 1) - 1 / (q : ℝ) = 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1 : (q : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  field_simp
  ring

/-! ## 5. The explicit gap: the lower bound (18) for `S₂` -/

/-- Paper (18) (`main.tex:390`): `S₂ ≥ 6.533916 · C(N)N/(log N)²`.  As for `S₁`, it is
a lower bound for a one-dimensional linear sieve and is **not** proved in this file; it
is recorded as an explicit hypothesis. -/
def S2LowerBound (N : ℕ) : Prop :=
  (6533916 / 1000000 : ℝ) * (chenC N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ (S2of N : ℝ)

/-- With the lower bound available as a hypothesis, the upper chain holds for every `N`;
the hypothesis is not consumed by the upper bound itself. -/
theorem S2of_le_main_add_err_of_lower (h : ∀ N, S2LowerBound N) :
    ∀ N, (S2of N : ℝ) ≤ s2Main N + s2Err N :=
  fun N => S2of_le_main_add_err N

end

end Li2026
