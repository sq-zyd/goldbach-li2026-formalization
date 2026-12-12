import Conjectures.Goldbach.Li2026.S2BandAssembly

/-!
# `S₂` band: the Buchstab-drop input and the `S₂` lower bound

The `S₂` band step of `S2BandAssembly.S2_lower_of_band` is the alternating sum
`Σ₁ − Σ₂ + Σ₃` with `Σ₁ = ∑_{q ∈ Q} S(𝒜_q; zA)`, `Σ₂ = ∑_{q ∈ Q} ∑_{r ∈ R} S(𝒜_{q,r}; zA)`,
`Σ₃ = ∑_{q ∈ Q} ∑_{r ∈ R} ∑_{s ∈ R} S(𝒜_{q,r,s}; s)`, `Q = QsetC N zA zB`, `R = RsetC N zA q`,
and levels `zA = zBandLo N = N^{31/200}`, `zB = zBandHi N = N^{50/309}`.

This file records

* the exact combinatorial reduction `Σ₁ − Σ₂ + Σ₃ = S(𝒜; zA) − S(𝒜; zB)`
  (`bandAlt_eq_drop`, from `S_C_eq_expansion3` and `SsetC_eq_RsetC`),
* the named Buchstab-drop input `S2BandDropInput` for `𝒜 = aSet N`, and
* the conditional `S₂` lower bound `S2_lower_of_wang_start_and_drop`.

There is deliberately **no** `∀ A` version of the drop bound: it is false, see the
docstring of `S2BandDropInput`.
-/

namespace Li2026

open Filter
open scoped BigOperators

noncomputable section

/-- The alternating `S₂` band sum of `S2BandAssembly.S2_lower_of_band`. -/
def bandAlt (A : Finset ℕ) (N : ℕ) : ℝ :=
  (∑ q ∈ QsetC N (zBandLo N) (zBandHi N), (S_C (AD A q) N (zBandLo N) : ℝ))
    - (∑ q ∈ QsetC N (zBandLo N) (zBandHi N), ∑ r ∈ RsetC N (zBandLo N) q,
        (S_C (AD (AD A q) r) N (zBandLo N) : ℝ))
    + (∑ q ∈ QsetC N (zBandLo N) (zBandHi N), ∑ r ∈ RsetC N (zBandLo N) q,
        ∑ s ∈ RsetC N (zBandLo N) r,
          (S_C (AD (AD (AD A q) r) s) N (s : ℝ) : ℝ))

/-- **The band sum is the drop.**  By `S_C_eq_expansion3` at `(zA, zB)`,
`S(𝒜; zB) = S(𝒜; zA) − Σ₁ + Σ₂ − Σ₃`, hence `Σ₁ − Σ₂ + Σ₃ = S(𝒜; zA) − S(𝒜; zB)`. -/
theorem bandAlt_eq_drop (A : Finset ℕ) (N : ℕ) (hN : 1 ≤ N) :
    bandAlt A N = (S_C A N (zBandLo N) : ℝ) - (S_C A N (zBandHi N) : ℝ) := by
  have hexp := S_C_eq_expansion3 A N (zBandLo N) (zBandHi N) (zBandLo_le_zBandHi N hN)
  simp only [SsetC_eq_RsetC] at hexp
  unfold bandAlt
  linarith

/-- The alternating band sum is nonnegative: it equals a monotone drop of the
coprime-sifted count as the level grows from `zA` to `zB`. -/
theorem bandAlt_nonneg (A : Finset ℕ) (N : ℕ) (hN : 1 ≤ N) : 0 ≤ bandAlt A N := by
  rw [bandAlt_eq_drop A N hN]
  have hsub : siftedCop A N (zBandHi N) ⊆ siftedCop A N (zBandLo N) :=
    siftedCop_anti (zBandLo_le_zBandHi N hN)
  have hcard : S_C A N (zBandHi N) ≤ S_C A N (zBandLo N) := by
    unfold S_C
    exact Finset.card_le_card hsub
  have hreal : (S_C A N (zBandHi N) : ℝ) ≤ (S_C A N (zBandLo N) : ℝ) := by
    exact_mod_cast hcard
  linarith

/-! ## The named Buchstab-drop input -/

/-- **Named input: the one-step Buchstab (Rosser upper) drop on the `S₂` band.**

① This is the named input standing for the Buchstab descent step of the paper's
twisted-Buchstab inequality (19), i.e. the step that the `S₂` assembly consumes as
the `hband` datum:

`S(𝒜; zA) − S(𝒜; zB) ≤ (41799/100000) · θ N`,  where `𝒜 = aSet N`,
`zA = zBandLo N = N^{31/200}`, `zB = zBandHi N = N^{50/309}`.

② Its provenance is the Wang platform's `S₂` package: the per-even lower bound
`6.95191169156` at level `N^{31/200}` (`(695191169156/100000000000) · θ N`), followed
by one Buchstab upper step, whose coefficient is `0.41799` — precisely the difference
`6.95191169156 − 6.53392169156` between the two paper constants.

③ It **must** be restricted to `𝒜 = aSet N`: the analogous statement with `∀ A` is
**false**.  Take `A = Finset.range (N + 1)`; almost all of its elements are coprime
to the sieve primes below `zA`, so

`S(A; zA) − S(A; zB) ≈ N · (∏_{p < zA} (1 − 1/p) − ∏_{p < zB} (1 − 1/p))`

which by Mertens equals `2e^{−γ} · N · (1/log zA − 1/log zB) ≈ 0.30 · N / log N`,
whereas `θ N ~ C(N) · N / log²N`; the ratio `(S(A;zA) − S(A;zB)) / θ N` therefore tends
to infinity, so no constant `0.41799` can work for that `A`.  (For `𝒜 = aSet N` the
same computation sits lower by the `1/log N` of the prime set and does not exclude
`0.41799`.) -/
structure S2BandDropInput : Prop where
  drop_bound : ∀ᶠ N : ℕ in atTop,
    (S_C (aSet N) N (zBandLo N) : ℝ) - (S_C (aSet N) N (zBandHi N) : ℝ) ≤
      (41799 / 100000 : ℝ) * theta N

/-- The named input, spelled with the projection: no `∀ A` quantifier appears. -/
theorem S2BandDropInput_drop_bound (h : S2BandDropInput) :
    ∀ᶠ N : ℕ in atTop,
      (S_C (aSet N) N (zBandLo N) : ℝ) - (S_C (aSet N) N (zBandHi N) : ℝ) ≤
        (41799 / 100000 : ℝ) * theta N :=
  h.drop_bound

/-- The `S₂` band upper bound for `𝒜 = aSet N`: the alternating band sum
`Σ₁ − Σ₂ + Σ₃` is at most `(41799/100000) · θ N`, derived from the drop input. -/
theorem bandAltBound_of_drop (h : S2BandDropInput) :
    ∀ᶠ N : ℕ in atTop,
      bandAlt (aSet N) N ≤ (41799 / 100000 : ℝ) * theta N := by
  filter_upwards [h.drop_bound, eventually_ge_atTop 1] with N hN hN1
  rw [bandAlt_eq_drop (aSet N) N hN1]
  exact hN

/-! ## The `S₂` lower bound -/

/-- **`S₂` lower bound from the start hypothesis plus the Buchstab drop**
(auxiliary form: the drop bound inlined, the start constant as a ratio). -/
theorem S2_lower_of_start_and_drop_aSet
    (hstart : ∀ᶠ N : ℕ in atTop,
      (695191169156 / 100000000000 : ℝ) * theta N ≤ (S_C (aSet N) N (zBandLo N) : ℝ))
    (hdrop : ∀ᶠ N : ℕ in atTop,
      (S_C (aSet N) N (zBandLo N) : ℝ) - (S_C (aSet N) N (zBandHi N) : ℝ) ≤
        (41799 / 100000 : ℝ) * theta N) :
    ∀ᶠ N : ℕ in atTop,
      (6533916 / 1000000 : ℝ) * theta N ≤ (S_C (aSet N) N (zBandHi N) : ℝ) := by
  filter_upwards [hstart, hdrop, eventually_ge_atTop 1] with N hs hd hN
  have hA : bandAlt (aSet N) N ≤ (41799 / 100000 : ℝ) * theta N := by
    rw [bandAlt_eq_drop (aSet N) N hN]
    exact hd
  unfold bandAlt at hA
  have hband :
      (∑ q ∈ QsetC N (zBandLo N) (zBandHi N),
          (S_C (AD (aSet N) q) N (zBandLo N) : ℝ))
        ≤ (41799 / 100000 : ℝ) * theta N
          + (∑ q ∈ QsetC N (zBandLo N) (zBandHi N), ∑ r ∈ RsetC N (zBandLo N) q,
              (S_C (AD (AD (aSet N) q) r) N (zBandLo N) : ℝ))
          - (∑ q ∈ QsetC N (zBandLo N) (zBandHi N), ∑ r ∈ RsetC N (zBandLo N) q,
              ∑ s ∈ RsetC N (zBandLo N) r,
                (S_C (AD (AD (AD (aSet N) q) r) s) N (s : ℝ) : ℝ)) := by
    linarith
  exact S2_lower_of_band (aSet N) N hN (zBandLo N) (zBandHi N)
    (zBandLo_le_zBandHi N hN) hs hband band_numeric_margin

/-- **Main theorem.**  If the Wang `S₂` start bound holds at level `zA = N^{31/200}`
(`6.95191169156 · θ N ≤ S(𝒜; zA)`) and the one-step Buchstab drop on the band is
bounded by `(41799/100000) · θ N`, then the `S₂` target `6.533916 · θ N ≤ S(𝒜; zB)`
holds at level `zB = N^{50/309}`, for `𝒜 = aSet N`. -/
theorem S2_lower_of_wang_start_and_drop
    (hstart : ∀ᶠ N : ℕ in atTop,
      (6.95191169156 : ℝ) * theta N ≤ S_C (aSet N) N (zBandLo N))
    (hdrop : S2BandDropInput) :
    ∀ᶠ N : ℕ in atTop,
      (6533916 / 1000000 : ℝ) * theta N ≤ S_C (aSet N) N (zBandHi N) := by
  have hnum : (6.95191169156 : ℝ) = 695191169156 / 100000000000 := by norm_num
  have hstart' : ∀ᶠ N : ℕ in atTop,
      (695191169156 / 100000000000 : ℝ) * theta N ≤ (S_C (aSet N) N (zBandLo N) : ℝ) := by
    filter_upwards [hstart] with N hs
    simpa only [hnum] using hs
  exact S2_lower_of_start_and_drop_aSet hstart' hdrop.drop_bound

/-! ## The two admissible band coefficients -/

/-- The paper's band coefficient is exactly the gap between the `zA` start
constant and the `zB` target constant: `6.95191169156 − 0.41799 = 6.53392169156`. -/
theorem band_constant_eq_diff :
    (695191169156 / 100000000000 : ℝ) - 41799 / 100000
      = (653392169156 / 100000000000 : ℝ) := by
  norm_num

/-- The exact Rosser profile integral `4∫_a^b dt/(t(D−t)) = 0.4129713200181…`
(rounded up to `0.41297`) is below the coarse admissible bound
`0.416391 = F_max · log(b/a)`, which is itself below the coefficient `0.41799`
used in `S2BandAssembly`.  So both routes leave room. -/
theorem band_coefficient_margin :
    (41297 / 100000 : ℝ) < 416391 / 1000000 ∧ (416391 / 1000000 : ℝ) < 41799 / 100000 := by
  constructor <;> norm_num

#print axioms bandAlt_eq_drop
#print axioms bandAlt_nonneg
#print axioms S2BandDropInput_drop_bound
#print axioms bandAltBound_of_drop
#print axioms S2_lower_of_start_and_drop_aSet
#print axioms S2_lower_of_wang_start_and_drop
#print axioms band_constant_eq_diff

end

end Li2026
