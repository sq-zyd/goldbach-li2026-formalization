import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core

/-!
# Li 2026 (Thm 1.1) => platform frozen proposition

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
arXiv v4 (verbatim identical to the journal version), local source `papers/li2026-src/main.tex`.

* eq. (1), line 97:  `D_{1,2}(N) = |{p : p <= N, N - p = P_2}|`
* eq. (3), line 106: `C(N) = (prod_{p | N, p > 2} (p-1)/(p-2)) * (prod_{p > 2} (1 - 1/(p-1)^2))`
* Thm 1.1, lines 115-119: `D_{1,2}(N) >~ 1.9728 * C(N) * N / (log N)^2`

**This file proves the IMPLICATION, not the paper.** `paperThm` is a hypothesis
(the quantifiable form of Thm 1.1); the conclusion `Frozen` is the platform's frozen
statement `(1233/625 - eps) * theta N <= W N`. No `sorry`, no `axiom`.

The infinite product `prod_{p>2} (1 - 1/(p-1)^2)` appearing in `theta` is taken from the
repo's existing encoding `ChenCore.twinConst`
(`Conjectures/Goldbach/ChenProgressionsNThirtieth/Core.lean:51`), where positivity is
already proved (`ChenCore.twinConst_pos`); hence `theta N >= 0` needs no new
infinite-product convergence work here.
-/

open scoped BigOperators
open Filter

namespace Li2026

/-- Counting set of the frozen statement: primes `p <= N` such that `N - p` is a prime or a
product of two primes.  Paper eq. (1) (`main.tex:97`) writes this as `N - p = P_2`, i.e.
`N = p + r * q` with `r = 1` (then `q = N - p` is prime) or both `r, q` prime; the
normalisation `r <= q` makes the representation canonical (no double counting). -/
noncomputable def W (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter (fun p : ℕ =>
    p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ N = p + r * q)).card

/-- Main term of paper eq. (3): `C(N) * N / (log N)^2`, where the infinite product
`prod_{p>2} (1 - 1/(p-1)^2) = 0.6601618...` is `ChenCore.twinConst`
(note: the paper's `C_2` in line 143 is `2 *` that product; `C(N)` in line 106 uses the
product itself, i.e. `C_2/2`). -/
noncomputable def theta (N : ℕ) : ℝ :=
  ChenCore.twinConst *
    (N.primeFactors.filter (fun l => 2 < l)).prod (fun l => ((l : ℝ) - 1) / ((l : ℝ) - 2)) *
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2

/-- Cross-check: `theta N` is exactly the repo's `ChenCore.mainScale N 1`. -/
theorem theta_eq_mainScale (N : ℕ) : theta N = ChenCore.mainScale N 1 := by
  simp only [theta, ChenCore.mainScale, ChenCore.singularFactor, Nat.mul_one,
    Nat.totient_one, Nat.cast_one, one_mul]

/-- `theta` is nonnegative (the only analytic input the implication needs). -/
theorem theta_nonneg (N : ℕ) : 0 ≤ theta N := by
  have hbase : (0 : ℝ) ≤ ChenCore.twinConst := ChenCore.twinConst_pos.le
  have hprod : (0 : ℝ) ≤
      (N.primeFactors.filter (fun l => 2 < l)).prod
        (fun l => ((l : ℝ) - 1) / ((l : ℝ) - 2)) := by
    refine Finset.prod_nonneg ?_
    intro l hl
    have hl2 : 2 < l := (Finset.mem_filter.mp hl).2
    have hl3 : (3 : ℝ) ≤ (l : ℝ) := by
      have h : 3 ≤ l := by omega
      exact_mod_cast h
    have hpos : (0 : ℝ) < (l : ℝ) - 2 := by linarith
    exact div_nonneg (by linarith) hpos.le
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hlog : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
  unfold theta
  exact div_nonneg (mul_nonneg (mul_nonneg hbase hprod) hN) hlog

/-- Quantifiable form of paper Thm 1.1 (`main.tex:115-119`): the relation `>~` is read as
"for all sufficiently large `N`", i.e. `atTop`; and `19728/10000 = 1.9728`. -/
def paperThm : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N → (19728 / 10000 : ℝ) * theta N ≤ (W N : ℝ)

/-- The platform's frozen proposition. -/
def Frozen : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → (1233 / 625 - ε) * theta N ≤ (W N : ℝ)

/-- Paper Thm 1.1 implies the frozen proposition.  The only real content: the constants
coincide exactly (`19728/10000 = 1233/625 = 1.9728`) and `theta N >= 0`, so lowering the
coefficient by `eps > 0` can only weaken the inequality. -/
theorem paper_implies_frozen (h : paperThm) : Frozen := by
  intro ε hε
  have hconst : (19728 / 10000 : ℝ) = 1233 / 625 := by norm_num
  filter_upwards [h] with N hN
  intro hEven
  have hstep : (1233 / 625 - ε) * theta N ≤ (19728 / 10000 : ℝ) * theta N := by
    rw [hconst]
    have hεθ : 0 ≤ ε * theta N := mul_nonneg hε.le (theta_nonneg N)
    nlinarith
  exact hstep.trans (hN hEven)

/-- The `atTop` formulation is the same as "there is a threshold `N0`". -/
theorem frozen_iff_threshold :
    Frozen ↔ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (1233 / 625 - ε) * theta N ≤ (W N : ℝ) := by
  unfold Frozen
  constructor
  · intro h ε hε
    exact eventually_atTop.mp (h ε hε)
  · intro h ε hε
    exact eventually_atTop.mpr (h ε hε)

/-- Same threshold form for the paper hypothesis. -/
theorem paperThm_iff_threshold :
    paperThm ↔ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (19728 / 10000 : ℝ) * theta N ≤ (W N : ℝ) := by
  unfold paperThm
  exact eventually_atTop

end Li2026
