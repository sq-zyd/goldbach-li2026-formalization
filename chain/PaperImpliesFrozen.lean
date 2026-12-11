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

**Caveat.** `paperThm` below bounds `W`, which is *stronger* than the paper: Thm 1.1 bounds the
paper's counter `D_{1,2}` (eq. (1), line 97: `N - p = P_2`; here `p = N-1` is counted because `1`
is a `P_2`), while `W` requires `N - p >= 2`.  The two counts differ by at most one element; the
faithful version and the proof that it still implies `Frozen` live in
`Conjectures/Goldbach/Li2026/D12Bridge.lean` (`Li2026.paperThmHonest`, `Li2026.honest_implies_frozen`).

The infinite product `prod_{p>2} (1 - 1/(p-1)^2)` appearing in `theta` is taken from the
repo's existing encoding `ChenCore.twinConst`
(`Conjectures/Goldbach/ChenProgressionsNThirtieth/Core.lean:51`), where positivity is
already proved (`ChenCore.twinConst_pos`); hence `theta N >= 0` needs no new
infinite-product convergence work here.
-/

open scoped BigOperators Topology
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
"for all sufficiently large `N`", i.e. `atTop`; and `19728/10000 = 1.9728`.

This is stronger than the paper (it bounds `W`, not `D_{1,2}`); see the module docstring and
`Conjectures/Goldbach/Li2026/D12Bridge.lean` for the faithful form. -/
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

/-! ## Unboundedness of the main term

`theta N = C(N) * N / (log N)^2`, and every local factor `(p-1)/(p-2)` is `>= 1`, so
`theta N >= twinConst * N / (log N)^2`.  The latter tends to infinity, because
`log x = o(x^{1/4})` (`isLittleO_log_rpow_atTop`) gives `(log x)^2 <= x^{1/2}` eventually.
This is the analytic fact needed by `D12Bridge.honest_implies_frozen`: the "at most one
element" gap between `W` and the paper's `D_{1,2}` is absorbed by `eps * theta N`. -/

/-- `x / (log x)^2 -> +infinity`. -/
private theorem eventually_div_log_sq_ge (M : ℝ) :
    ∀ᶠ x : ℝ in atTop, M ≤ x / (Real.log x) ^ 2 := by
  have h1 : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ (1 / 4 : ℝ) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (r := (1 / 4 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
    have hev : ∀ᶠ x : ℝ in atTop, Real.log x / x ^ (1 / 4 : ℝ) ≤ 1 :=
      h0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hev, Filter.eventually_gt_atTop (0 : ℝ)] with x hx hx0
    have hx4 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
    exact (div_le_one hx4).mp hx
  have h2 : ∀ᶠ x : ℝ in atTop, Real.log x ^ 2 ≤ x ^ (1 / 2 : ℝ) := by
    filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ)] with x hx1 hxge
    have hxpos : 0 < x := by linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hxge
    calc Real.log x ^ 2 ≤ (x ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog0 hx1 2
      _ = (x ^ (1 / 4 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2).symm
      _ = x ^ ((1 / 4 : ℝ) * 2) := (Real.rpow_mul hxpos.le (1 / 4 : ℝ) 2).symm
      _ = x ^ (1 / 2 : ℝ) := by norm_num
  have h3 : ∀ᶠ x : ℝ in atTop, x ^ (1 / 2 : ℝ) ≤ x / (Real.log x) ^ 2 := by
    filter_upwards [h2, Filter.eventually_gt_atTop (1 : ℝ)] with x h2x hx
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos hx
    have hlog2pos : 0 < (Real.log x) ^ 2 := by positivity
    have htpos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have htx : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
      rw [← Real.rpow_add hxpos]
      norm_num
    rw [le_div_iff₀ hlog2pos]
    calc x ^ (1 / 2 : ℝ) * (Real.log x) ^ 2 ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left h2x htpos.le
      _ = x := htx
  filter_upwards [h3, (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop M]
    with x h3x hMx
  exact hMx.trans h3x

/-- `theta N >= twinConst * N / (log N)^2`: the local factors are all `>= 1`. -/
theorem theta_ge_twinConst_mul_div (N : ℕ) :
    ChenCore.twinConst * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ theta N := by
  unfold theta
  set P := (N.primeFactors.filter (fun l => 2 < l)).prod
    (fun l => ((l : ℝ) - 1) / ((l : ℝ) - 2)) with hP
  have hP1 : (1 : ℝ) ≤ P := by
    calc (1 : ℝ) = (N.primeFactors.filter (fun l => 2 < l)).prod (fun _ => (1 : ℝ)) :=
          Finset.prod_const_one.symm
      _ ≤ P := by
          refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) ?_
          intro l hl
          have hl3 : (3 : ℝ) ≤ (l : ℝ) := by
            have h3 : 3 ≤ l := by
              have := (Finset.mem_filter.mp hl).2
              omega
            exact_mod_cast h3
          rw [one_le_div (by linarith : (0 : ℝ) < (l : ℝ) - 2)]
          linarith
  have hN0 : 0 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
    div_nonneg (Nat.cast_nonneg N) (sq_nonneg _)
  have hle : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ P * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    rw [mul_comm]
    exact le_mul_of_one_le_right hN0 hP1
  calc ChenCore.twinConst * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)
      ≤ ChenCore.twinConst * (P * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hle ChenCore.twinConst_pos.le
    _ = ChenCore.twinConst * P * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring

/-- The main term `theta` is unbounded above: `theta N -> +infinity`. -/
theorem theta_unbounded : ∀ M : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ theta N := by
  intro M
  have hM : ∀ᶠ x : ℝ in atTop, M / ChenCore.twinConst ≤ x / (Real.log x) ^ 2 :=
    eventually_div_log_sq_ge (M / ChenCore.twinConst)
  obtain ⟨X, hX⟩ := eventually_atTop.mp hM
  refine ⟨Nat.ceil (max X 2), fun N hN => ?_⟩
  have hXle : max X 2 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hnum : M / ChenCore.twinConst ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
    hX (N : ℝ) (le_trans (le_max_left X 2) hXle)
  have htc := ChenCore.twinConst_pos
  have hMle : M ≤ ChenCore.twinConst * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    have h := (div_le_iff₀ htc).mp hnum
    calc M ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 * ChenCore.twinConst := h
      _ = ChenCore.twinConst * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
  exact hMle.trans (theta_ge_twinConst_mul_div N)

end Li2026
