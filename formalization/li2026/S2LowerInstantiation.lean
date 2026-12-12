import Conjectures.Goldbach.Li2026.S2UpperChain
import Conjectures.Goldbach.Li2026.SieveLowerBridge

/-!
# Li 2026: the BJS wiring skeleton for `S₂` (structural half only)

This file mirrors `SieveLowerInstantiation.lean` (the `S₁` lane) at the level
`N^{50/309}` used by `Interface.S2of` (`Interface.lean:165`, cop-sieve convention).
It proves only the elementary geometry of the sieve level and the conversion
`S_C = sieveCount` back to `S₂`; every analytic/numerical input stays outsourced.

* `S2of_eq_sieveCount` — `S₂` is exactly the BJS `sieveCount` with weight `1` and the
  sifting primes `siftPrimes N 1 (N^{50/309})`, via `SieveLowerBridge.S_C_eq_sieveCount`.
* `log_ratio_S2` — `log N / log (N^{50/309}) = 309/50` for `N ≥ 2`, i.e. the sieve level
  `s = log D/log z = 309/50 = 6.18` at `D = N`.
* `z_sq_le_S2` — `(N^{50/309})^2 ≤ N`, the truncation hypothesis `z^2 ≤ D`.
* `S2LowerBoundEv_of_bjs` — an eventual BJS lower bound on `sieveCount` implies the
  eventual form `S2UpperChain.S2LowerBoundEv` of the paper's (18) (`main.tex:390`,
  constant `6.533916`), by the same conversion as the `S₁` lane.

## What is *not* proved here

The analytic gap is identical in kind to the `S₁` lane, not a separate obstacle:

* the π precision needed by the main term is the same source for both lanes (a
  lower bound for `#𝒜 = π(N)` at relative accuracy `2.46e-5`, i.e. an explicit PNT;
  `Chebyshev.pi_ge_of_four_le` is only `log 2`-strength), and
* the BJS bracket error `ε · C2_bjs(ε) · e² · h_bjs(s)` destroys the margin at the
  maximal `ε = 1/74` in the `S₁` lane; the pass/fail threshold on `ε` exists for `S₂`
  as well (`s = 309/50` instead of `1149/100`).  The `S₂` bracket is **not**
  numerically re-run in this file (the constant `6.533916` bracket is unverified).

This file: no unfinished proofs, no axioms, no `sorry`, no `set_option`.
-/

namespace Li2026

open scoped BigOperators
open Filter

/-! ## 1. The sieve level `N ^ (50/309)` -/

/-- The exact level identity: `log N / log (N ^ (50/309)) = 309/50` for `N ≥ 2`. -/
theorem log_ratio_S2 (N : ℕ) (hN : 2 ≤ N) :
    Real.log (N : ℝ) / Real.log ((N : ℝ) ^ (50 / 309 : ℝ)) = 309 / 50 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (N : ℝ) ≠ 1 := by
    have h : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    linarith
  have hlog : Real.log ((N : ℝ) ^ (50 / 309 : ℝ)) =
      (50 / 309 : ℝ) * Real.log (N : ℝ) := Real.log_rpow hN0 _
  have hne : Real.log (N : ℝ) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hN0 hN1
  rw [hlog]
  rw [mul_comm (50 / 309 : ℝ)]
  field_simp [hne]

/-- `z ^ 2 ≤ N` for `z = N ^ (50/309)`, the truncation hypothesis `z ^ 2 ≤ D` at `D = N`. -/
theorem z_sq_le_S2 (N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) ^ (50 / 309 : ℝ)) ^ 2 ≤ (N : ℝ) := by
  have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsq : ((N : ℝ) ^ (50 / 309 : ℝ)) ^ 2 =
      (N : ℝ) ^ ((50 / 309 : ℝ) * 2) := by
    rw [sq, ← Real.rpow_add hpos (50 / 309 : ℝ) (50 / 309 : ℝ)]
    congr 1
    ring
  rw [hsq]
  calc (N : ℝ) ^ ((50 / 309 : ℝ) * 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = (N : ℝ) := Real.rpow_one _

/-! ## 2. Back to `S₂` through the set/count bridge -/

/-- `S₂` is exactly the BJS `sieveCount` with weight `1` and the sifting primes
`siftPrimes N 1 (N ^ (50/309))`; this is `SieveLowerBridge.S_C_eq_sieveCount` read at
the level of `Interface.S2of`. -/
theorem S2of_eq_sieveCount (N : ℕ) :
    (S2of N : ℝ) =
      BuchstabSwitching.sieveCount (aSet N) (fun _ => 1)
        (ChenCore.siftPrimes N 1 ((N : ℝ) ^ (50 / 309 : ℝ))) := by
  unfold S2of
  exact S_C_eq_sieveCount N _

/-- **Structural bridge**: an eventual BJS lower bound for `sieveCount` on `aSet N`
implies the eventual form `S2LowerBoundEv` of the paper's (18).  All analytic content
is in `h`; the conversion `S_C = sieveCount` is `S2of_eq_sieveCount`. -/
theorem S2LowerBoundEv_of_bjs
    (h : ∀ᶠ N : ℕ in atTop,
      (6533916 / 1000000 : ℝ) * theta N ≤
        BuchstabSwitching.sieveCount (aSet N) (fun _ => 1)
          (ChenCore.siftPrimes N 1 ((N : ℝ) ^ (50 / 309 : ℝ)))) :
    S2LowerBoundEv := by
  filter_upwards [h] with N hN
  unfold S2LowerBound
  rw [S2of_eq_sieveCount N]
  exact hN

end Li2026
