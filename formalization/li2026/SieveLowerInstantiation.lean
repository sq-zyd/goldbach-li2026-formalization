import Conjectures.Goldbach.Li2026.S1UpperChain
import Conjectures.Goldbach.Li2026.SieveLowerBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.DelayEquation
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.BJSWeight
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.LinearSieveBJS.TailConstants

/-!
# Li 2026: Phase 1 structure of the BJS instantiation for `S₁` (no numbers yet)

This file is the *structural* half of the BJS wiring planned in
`times/goldbach/lab/bjs-instantiation-probe.md` (verdict A).  It proves only the
elementary geometry of the sieve set, the exact identity of the sieve level with
`1149 / 100`, and the final conversion `S_C = sieveCount` back to `S₁`; every genuinely
analytic/numerical input is left as a named hypothesis.

* `qSmall`, `pLarge` — the split `Q ∪ P' = siftPrimes N 1 z` used so that the Mertens
  condition of `chen_allLevelsMertensCond` is only needed on the block `P'` of primes
  `u₀ ≤ p < z`.  `Q` is the pre-sieved block of small primes coprime to `N`.
* `qSmall_union_pLarge` — that split, as an identity of Finsets (the only new set work).
* `log_ratio` — `log N / log (N ^ (100/1149)) = 1149/100`, the exact level.
* `z_sq_le` — `(N ^ (100/1149)) ^ 2 ≤ N`, the hypothesis `z ^ 2 ≤ D` for `D = N`.
* `S1of_eq_sieveCount` — `S₁` is the BJS `sieveCount`, via `SieveLowerBridge.S_C_eq_sieveCount`.
* `S1LowerBoundEv_of_bjs` — from an eventual BJS lower bound on `sieveCount`, deduce the
  eventual form of the paper's (17).  This is the "hand over to `S1LowerBoundEv`" step.

## What is *not* proved here (Phase 2)

The BJS theorem itself (`Theorem6.bjs_linear_sieve_lower`) is **not** applied; the two
numeric gaps are recorded below as hypotheses of type `Prop` (real inequalities with
integer fractions), exactly the shape the probe predicted:

* `BjsBracketGap` — the Buchstab bracket at level `1149/100` must beat the relative
  normalisation `12902021 / 12902339` (numerically `f(1149/100) = 1 - 1.6e-9` by the
  repo's own recursion, so the margin is `1-f` versus the `2.46e-5` gap).  The BJS
  explicit error `ε · C2_bjs(ε) · e² · h_bjs(1149/100)` is `2.57e-3` at the maximal
  `ε = 1/74`, which **destroys** the margin; the bracket passes only for
  `ε ≈ 7.2e-4` or smaller.  `BjsBracketGap` below therefore fixes `ε = 1/2000`
  (numerical margin `+8.23e-6`, see `times/goldbach/lab/bjs-bracket-check-v3.py`);
* `BjsProductGap` — `12.902339 * theta N` must be dominated by the naive main term
  `#𝒜 * prod (1 - 1/(q - 1))`; its deficit to the paper constant is `2.46e-5` relative,
  so it needs the explicit Mertens product to precision `2.46e-5` (eventual in `N`) and,
  on the `#𝒜` side, an explicit lower bound for `π(N)` of the same relative precision.
  The repo only has `Chebyshev.pi_ge_of_four_le` (constant `log 2`, i.e. `30.7 %` short).

This file: no unfinished proofs, no axioms, no `sorry`, no `set_option`.
-/

namespace Li2026

open scoped BigOperators
open Filter

/-! ## 1. The `Q` / `P'` split of the sifting primes -/

/-- The pre-sieved block `Q`: the odd primes below `u₀` that are coprime to `N`.
This inlines `SieveDirect.smallPrimeSet u₀` of `SieveDirectAux.lean:24` (identical body,
`(range ⌈u₀⌉).filter (p.Prime ∧ 2 < p)`) so that Phase 1 does not need to build the whole
`BjsBridge` dependency tree; the Phase 2 instantiation will switch to the real definition. -/
noncomputable def qSmall (N : ℕ) (u₀ : ℝ) : Finset ℕ :=
  ((Finset.range (Nat.ceil u₀)).filter (fun p => p.Prime ∧ 2 < p)).filter
    (fun p => Nat.Coprime p N)

/-- The block `P'`: sifting primes in `[u₀, z)`, the ones the Mertens condition of
`chen_allLevelsMertensCond` covers. -/
noncomputable def pLarge (N : ℕ) (u₀ z : ℝ) : Finset ℕ :=
  (ChenCore.siftPrimes N 1 z).filter (fun p => u₀ ≤ (p : ℝ))

/-- **Set split**: with `u₀ < z`, the small-prime block `Q` and the large-prime block `P'`
cover exactly the sifting primes `siftPrimes N 1 z`.  (Requires the standard
`Nat.ceil` transfer lemmas `Nat.lt_ceil`, `Nat.ceil_le`; `u₀` is any real below `z`.) -/
theorem qSmall_union_pLarge (N : ℕ) (u₀ z : ℝ) (hzu : u₀ < z) :
    qSmall N u₀ ∪ pLarge N u₀ z = ChenCore.siftPrimes N 1 z := by
  classical
  ext p
  simp only [qSmall, pLarge, ChenCore.siftPrimes,
    Finset.mem_union, Finset.mem_filter, Finset.mem_range, Nat.mul_one]
  constructor
  · intro h
    rcases h with ⟨⟨hm, hpP, hp2⟩, hc⟩ | ⟨⟨hm, hpP, hp2, hd⟩, hle⟩
    · refine ⟨?_, hpP, hp2, ?_⟩
      · exact lt_of_lt_of_le hm
          (Nat.ceil_le.mpr (le_of_lt (lt_of_lt_of_le hzu (Nat.le_ceil z))))
      · exact (hpP.coprime_iff_not_dvd).1 hc
    · exact ⟨hm, hpP, hp2, hd⟩
  · intro h
    obtain ⟨hm, hpP, hp2, hd⟩ := h
    by_cases hlt : (p : ℝ) < u₀
    · left
      refine ⟨⟨?_, hpP, hp2⟩, (hpP.coprime_iff_not_dvd).2 hd⟩
      exact Nat.lt_ceil.mpr hlt
    · right
      refine ⟨⟨hm, hpP, hp2, hd⟩, le_of_not_gt hlt⟩

/-! ## 2. The sieve level `N ^ (100/1149)` -/

/-- The exact level identity: `log N / log (N ^ (100/1149)) = 1149/100` for `N ≥ 2`. -/
theorem log_ratio (N : ℕ) (hN : 2 ≤ N) :
    Real.log (N : ℝ) / Real.log ((N : ℝ) ^ (100 / 1149 : ℝ)) = 1149 / 100 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (N : ℝ) ≠ 1 := by
    have h : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    linarith
  have hlog : Real.log ((N : ℝ) ^ (100 / 1149 : ℝ)) =
      (100 / 1149 : ℝ) * Real.log (N : ℝ) := Real.log_rpow hN0 _
  have hne : Real.log (N : ℝ) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hN0 hN1
  rw [hlog]
  rw [mul_comm (100 / 1149 : ℝ)]
  field_simp [hne]

/-- `z ^ 2 ≤ N` for `z = N ^ (100/1149)`, the truncation hypothesis `z ^ 2 ≤ D` at `D = N`. -/
theorem z_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) ^ (100 / 1149 : ℝ)) ^ 2 ≤ (N : ℝ) := by
  have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq : ((N : ℝ) ^ (100 / 1149 : ℝ)) ^ 2 =
      (N : ℝ) ^ ((100 / 1149 : ℝ) * 2) := by
    rw [sq, ← Real.rpow_add hpos (100 / 1149 : ℝ) (100 / 1149 : ℝ)]
    congr 1
    ring
  rw [hsq]
  calc (N : ℝ) ^ ((100 / 1149 : ℝ) * 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = (N : ℝ) := Real.rpow_one _

/-! ## 3. Back to `S₁` through the set/count bridge -/

/-- `S₁` is exactly the BJS `sieveCount` with weight `1` and the sifting primes
`siftPrimes N 1 (N ^ (100/1149))`; this is `SieveLowerBridge.S_C_eq_sieveCount` read at
the level of `Interface.S1of`. -/
theorem S1of_eq_sieveCount (N : ℕ) :
    (S1of N : ℝ) =
      BuchstabSwitching.sieveCount (aSet N) (fun _ => 1)
        (ChenCore.siftPrimes N 1 ((N : ℝ) ^ (100 / 1149 : ℝ))) := by
  unfold S1of
  exact S_C_eq_sieveCount N _

/-- **Phase 1 bridge**: an eventual BJS lower bound for `sieveCount` on `aSet N` implies
the eventual form `S1LowerBoundEv` of the paper's (17).  All analytic content is in `h`;
the conversion `S_C = sieveCount` is `S1of_eq_sieveCount`. -/
theorem S1LowerBoundEv_of_bjs
    (h : ∀ᶠ N : ℕ in atTop,
      (12902021 / 1000000 : ℝ) * theta N ≤
        BuchstabSwitching.sieveCount (aSet N) (fun _ => 1)
          (ChenCore.siftPrimes N 1 ((N : ℝ) ^ (100 / 1149 : ℝ)))) :
    S1LowerBoundEv := by
  filter_upwards [h] with N hN
  unfold S1LowerBound
  rw [S1of_eq_sieveCount N]
  exact hN

/-! ## 4. The two numeric gaps, as named `Prop`s (Phase 2)

These are the only remaining inputs; both are real inequalities with integer fractions.
They are *not* asserted anywhere in this file. -/

/-- BJS bracket at level `1149/100`, **with the concrete Phase 2 numbers**:
`cB = cBuchstab = 2 * exp γ`, `ε = 1/2000`, `c_seq = constDecaySeq`.

Numerically (Python, `times/goldbach/lab/bjs-bracket-check-v3.py`, Buchstab recursion of
`DelayEquation.lean:42`) the left-hand side minus the threshold is `+8.23e-6`.  At the
maximal `ε = 1/74` of `Theorem6` the same bracket is `0.9974318`, i.e. **false**: the
explicit error `ε · C2_bjs(ε) · e² · h_bjs(11.49)` equals `2.57e-3`.  The pass/fail
boundary is `ε ≈ 7.2e-4` (equivalently `ε · C2_bjs(ε) ≤ 1.246`), so any working
instantiation must use a small `ε`; `ε = 1/2000` is taken here.  Small `ε` costs only in
the `u₀` of `chen_allLevelsMertensCond` (it grows like `exp(4 (mertensC+1) / log(1+ε))`),
which is a threshold issue, not a constant issue. -/
def BjsBracketGap : Prop :=
  (12902021 / 12902339 : ℝ) ≤
    BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab (1149 / 100) -
      ((1 / 2000 : ℝ) * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq (1 / 2000) *
        Real.exp 2 * BuchstabSwitching.h_bjs (1149 / 100))

/-- Main-term gap: the naive main term `#𝒜 * prod (1 - 1/(q-1))` dominates
`12.902339 * theta N`, which is `2.46e-5` above the paper constant `12.902021 * theta N`.

Concrete deficit with the repo's only unconditional π lower bound
(`Chebyshev.pi_ge_of_four_le`: `π N ≥ (log 2) * N / log N`) and the Mertens product at
level `log z = log N / 11.49`: the product side supplies
`log 2 * 8.518 * N / log²N = 5.904 * N / log²N`, while `12.902021 * theta N` equals
`8.5183 * chenC N * N / log²N`, so the bound is short by the factor `0.6931` (30.7 %).
The budget is `2.46e-5`, four orders of magnitude smaller.  An explicit π lower bound of
relative accuracy `2.46e-5` is not available in the repo: `Chebyshev.pi_ge_of_four_le`
is `log 2`-strength, and `RosserSchoenfeld1962ExplicitPiBounds.lean` is RH-conditional.
Needs the explicit Mertens product to that relative precision, hence eventual in `N`
(the `u₀` of `chen_allLevelsMertensCond` is of size `exp(~4100)` for `ε = 1/74`, larger
for the small `ε` of `BjsBracketGap`). -/
def BjsProductGap : Prop :=
  ∀ᶠ N : ℕ in atTop,
    (12902339 / 1000000 : ℝ) * theta N ≤
      ((aSet N).card : ℝ) *
        ∏ q ∈ ChenCore.siftPrimes N 1 ((N : ℝ) ^ (100 / 1149 : ℝ)),
          (1 - ChenCore.chenG q)

end Li2026
