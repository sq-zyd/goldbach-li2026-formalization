import Conjectures.Goldbach.Li2026.SieveDensity
import Conjectures.Goldbach.Li2026.S1S2ExpansionCop
import Conjectures.Goldbach.Li2026.S3BoundExpr
import Conjectures.Goldbach.Li2026PaperImpliesFrozen

/-!
# Li 2026: the upper chain for `S₁` (assembly only)

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
`main.tex:359-390`.  This file does **no new mathematics**: it mechanically joins

* the exact four-segment Buchstab expansion of `S₁` (`S1S2ExpansionCop.S1ofC_eq_expansion`,
  paper (13), `main.tex:361-364`), and
* the correct-density sieve upper bound
  (`SieveDensity.siftedSum_le_denseMain_add_errSum`),

into the single chain

  `S₁ ≤ s1Main N + s1Err N`.

## Convention for `S₁` (unified: the paper's sieve set `𝒫(N)`)

`main.tex:286` writes `𝒫(N) = {p ∈ 𝒫 : (p, N) = 1}`; inside `S(𝒜; 𝒫(N), z)` the sieve
primes are those of `𝒫(N)`.  Accordingly `Interface.S1of`/`S2of` are now the `S_C`
counts (`S_C A N z = (siftedCop A N z).card`), i.e. exactly
`S1S2ExpansionCop.S1ofC`/`S2ofC`, so `S1of_le_S1ofC` is `le_rfl`.  The earlier reading
-- sieve over *all* odd primes below `z` -- survives as `Interface.S1of_allOdd` /
`S2of_allOdd` (`S_R`, `primorialOddR`); it removes more, and the inequality
`S1of_allOdd ≤ S1of` is proved here as `S1of_allOdd_le` (`S_R_le_S_C`).

## What is *not* proved here

`S1LowerBound` (paper (17), `main.tex:385`, constant `12.902021`) is a genuine
**lower** bound for a one-dimensional linear sieve with density `1/(q-1)` at level
`N^{1/11.49}`, recorded with the paper's normalisation `C(N) = C₂·∏(p-1)/(p-2)`
(i.e. `theta N`, matching `MainChain.LiInputs.S1_ge`).  It is retained as an explicit
hypothesis; this file never asserts it.

This file: no unfinished proofs, no axioms.
-/

namespace Li2026

open Finset
open Filter
open scoped BigOperators

noncomputable section

/-! ## 1. The main term and the error term -/

/-- The main term of the density bound for `S₁`, at level `N^{100/1149}`. -/
noncomputable def s1Main (N : ℕ) : ℝ :=
  denseMain (aSet N) N ((N : ℝ) ^ (100 / 1149 : ℝ))

/-- The error sum of the density bound for `S₁`, with the Moebius weights. -/
noncomputable def s1Err (N : ℕ) : ℝ :=
  (sieveDensityOn (aSet N) N ((N : ℝ) ^ (100 / 1149 : ℝ))).errSum
    (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℝ))

/-- The error term is a sum of absolute values, hence nonnegative. -/
theorem s1Err_nonneg (N : ℕ) : 0 ≤ s1Err N := by
  simp only [s1Err, BoundingSieve.errSum]
  exact Finset.sum_nonneg (fun d _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-! ## 2. The bridge between the two sieve conventions

`S_R` sieves by *all* odd primes below the level, `S_C` only by those coprime to `N`.
Every prime of the cop sieve divides the all-odd-primes primorial, so the cop condition
is weaker and the cop count is larger.  This is the only place where the two layers
meet; no equality between them is asserted (and none holds in general). -/

/-- The cop primorial divides the all-odd-primes primorial: its prime list is a
sub-list of the odd primes below the same ceiling. -/
theorem primorialCop_dvd_primorialOddR (N : ℕ) (z : ℝ) :
    primorialCop N z ∣ primorialOddR z := by
  classical
  rw [primorialOddR_eq_ceil]
  unfold primorialCop PrimorialOdd
  refine Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

/-- An element coprime to the all-odd-primes primorial is cop-sifted: every prime of the
cop sieve already divides that primorial, so coprimality forbids it as a divisor. -/
theorem filter_odd_subset_siftedCop (A : Finset ℕ) (N : ℕ) (z : ℝ) :
    A.filter (fun a => Nat.Coprime a (primorialOddR z)) ⊆ siftedCop A N z := by
  classical
  intro a ha
  rw [Finset.mem_filter] at ha
  obtain ⟨haA, hcop⟩ := ha
  unfold siftedCop
  refine Finset.mem_filter.mpr ⟨haA, ?_⟩
  intro p hp
  have hpPrime : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hpDvd : p ∣ primorialOddR z :=
    dvd_trans (Finset.dvd_prod_of_mem (f := fun q : ℕ => q) hp)
      (primorialCop_dvd_primorialOddR N z)
  exact hpPrime.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hpDvd).symm

/-- Consequently `S_R ≤ S_C`: the paper's sieve count with the cop sieve set is at
least the all-odd-primes count. -/
theorem S_R_le_S_C (A : Finset ℕ) (N : ℕ) (z : ℝ) : S_R A N z ≤ S_C A N z := by
  unfold S_R S_C
  exact Finset.card_le_card (filter_odd_subset_siftedCop A N z)

/-- `Interface.S1of` *is* `S1S2ExpansionCop.S1ofC` (definitional, same level and the
same sieve set), so the old bridge is now an equality. -/
theorem S1of_eq_S1ofC (N : ℕ) : S1of N = S1ofC N := rfl

/-- `Interface.S1of ≤ S1S2ExpansionCop.S1ofC` at the level `N^{100/1149}`, kept under its
old name. -/
theorem S1of_le_S1ofC (N : ℕ) : S1of N ≤ S1ofC N := le_of_eq (S1of_eq_S1ofC N)

/-- The all-odd count is at most the paper's count (`S_R ≤ S_C`), for `S₁`. -/
theorem S1of_allOdd_le (N : ℕ) : S1of_allOdd N ≤ S1of N := by
  unfold S1of_allOdd S1of
  exact_mod_cast S_R_le_S_C (aSet N) N ((N : ℝ) ^ (100 / 1149 : ℝ))

/-- The all-odd count is at most the paper's count (`S_R ≤ S_C`), for `S₂`. -/
theorem S2of_allOdd_le (N : ℕ) : S2of_allOdd N ≤ S2of N := by
  unfold S2of_allOdd S2of
  exact_mod_cast S_R_le_S_C (aSet N) N ((N : ℝ) ^ (50 / 309 : ℝ))

/-! ## 3. The Cop-layer upper bound -/

/-- **The core chain**: the paper's `S₁` (cop layer) is at most the density main term
plus the error sum. -/
theorem S1ofC_le_s1Main_add_s1Err (N : ℕ) : S1ofC N ≤ s1Main N + s1Err N := by
  unfold S1ofC s1Main s1Err
  rw [S_C_eq_siftedSum_on (aSet N) N ((N : ℝ) ^ (100 / 1149 : ℝ))]
  exact siftedSum_le_denseMain_add_errSum (aSet N) N ((N : ℝ) ^ (100 / 1149 : ℝ))

/-- **`S₁ ≤ main + error`**, for `Interface.S1of`.  Since `S1of ≤ S1ofC` and the cop
layer is bounded by the density main term plus the error sum, the same bound holds for
`S1of`.  (The hypothesis `hN` is kept for signature compatibility; the statement is in
fact unconditional.) -/
theorem S1of_le_main_add_err (N : ℕ) (hN : 1 ≤ N) :
    (S1of N : ℝ) ≤ s1Main N + s1Err N :=
  (S1of_le_S1ofC N).trans (S1ofC_le_s1Main_add_s1Err N)

/-- The same statement without the level hypothesis, used in Step 4. -/
theorem S1of_le_main_add_err' (N : ℕ) :
    (S1of N : ℝ) ≤ s1Main N + s1Err N :=
  (S1of_le_S1ofC N).trans (S1ofC_le_s1Main_add_s1Err N)

/-! ## 4. The main term in the paper's product shape -/

/-- The main term is `#𝒜` times the Euler product over the prime factors of the sieve
modulus, i.e. exactly the shape the paper works with.  Definitional. -/
theorem s1Main_eq_prod (N : ℕ) :
    s1Main N = ((aSet N).card : ℝ) *
      ∏ q ∈ (primorialCop N ((N : ℝ) ^ (100 / 1149 : ℝ))).primeFactors,
        (1 - 1 / ((q : ℝ) - 1)) := rfl

/-! ## 5. The explicit gap: the lower bound (17) for `S₁`

The chain above only needs an *upper* bound for `S₁`.  The paper's (17)
(`main.tex:385`) is the matching **lower** bound

  `S₁ ≥ 12.902021 · C(N)N/(log N)²`,  `C(N) = C₂ · ∏(p-1)/(p-2)`,

with `C₂ = 0.6601618...` the twin prime constant.  The normalisation is the one of
`MainChain.LiInputs.S1_ge` (`12902021/1000000 · theta N ≤ S1of N`), and `theta N` is
literally `C(N)N/(log N)²` (`Li2026PaperImpliesFrozen.lean:49`,
`theta_eq_twinConst_mul_chenC`).

The earlier form of this hypothesis was written against the *bare* product
`chenC N = ∏(p-1)/(p-2)` (`S3BoundExpr.lean:58`), which omits `C₂ ≈ 0.6601618`.  It is
`1/C₂ ≈ 1.5146` times stronger than (17), hence false for large even `N`: the true main
term of `S₁` is about `8.52·chenC N·N/(log N)²`, below `12.902·chenC N·N/(log N)²`.  The
bare form is kept as `S1LowerBound_bare`, for shape reference only.

Its mathematical content is a lower bound for a one-dimensional linear sieve with
density `1/(q-1)` at level `N^{1/11.49}`: the fundamental sieve lemma together with a
level of distribution at most `1/11.49` and explicit Mertens estimates.  It is **not**
proved in this file and is recorded as an explicit hypothesis.

**M2 numerical note (2026-12-12):** the pointwise version below is in fact *false* at
finite `N`.  At `N = 10^6` (where `z = N^{100/1149} ≈ 3.33`) the main term `s1Main` is
about `0.88 · 12.902021 · theta N`, and the constant is only reached asymptotically for
astronomically large `N` (`z` grows like `N^{0.087}`, so the Mertens product needs
`log z` of order `5·10^5`).  Keep `S1LowerBound` as the shape reference of (17) only;
for deductions use `S1LowerBoundEv` (the eventual form, below). -/
def S1LowerBound (N : ℕ) : Prop :=
  (12902021 / 1000000 : ℝ) * theta N ≤ (S1of N : ℝ)

/-- The earlier reading of (17): `(12902021/1000000) · chenC N · N/(log N)² ≤ S₁`.
It omits the twin prime constant `C₂`, so it is `1/C₂ ≈ 1.5146` times stronger than the
paper's (17) and **false** for large even `N`; retained only as the shape reference. -/
def S1LowerBound_bare (N : ℕ) : Prop :=
  (12902021 / 1000000 : ℝ) * (chenC N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ (S1of N : ℝ)

/-- With the lower bound available as a hypothesis, the upper chain holds for every
`N`; the hypothesis is not used by the upper bound itself, it is the other half of the
two-sided estimate for `S₁`. -/
theorem S1of_le_main_add_err_of_lower (h : ∀ N, S1LowerBound N) :
    ∀ N, (S1of N : ℝ) ≤ s1Main N + s1Err N :=
  fun N => S1of_le_main_add_err' N

/-- The **eventual form** of the paper's (17): `S1LowerBound` holds for all sufficiently
large `N`.  This is the honest quantifier (paper (17) is an asymptotic statement with a
huge implicit threshold, and the pointwise version is false at finite `N`, see the note
on `S1LowerBound`); it matches `MainChain.LiInputs.S1_ge`, which is also `∀ᶠ`. -/
def S1LowerBoundEv : Prop :=
  ∀ᶠ N : ℕ in atTop, S1LowerBound N

/-- The upper chain in its eventual form: from the eventual lower bound, `S₁ ≤ s1Main + s1Err`
holds for all sufficiently large `N`.  The upper bound itself is unconditional
(`S1of_le_main_add_err'`), so this only extracts the `∀ᶠ` quantifier from `h`. -/
theorem S1of_le_main_add_err_ev (h : S1LowerBoundEv) :
    ∀ᶠ N : ℕ in atTop, (S1of N : ℝ) ≤ s1Main N + s1Err N := by
  filter_upwards [h] with N _
  exact S1of_le_main_add_err' N

end

end Li2026
