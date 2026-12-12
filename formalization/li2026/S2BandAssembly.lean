import Conjectures.Goldbach.Li2026.S1S2ExpansionCop
import Conjectures.Goldbach.Li2026PaperImpliesFrozen

/-!
# Li 2026: assembling `S₂` from a Wang-type start and the narrow-band Buchstab step

This file is the **assembly step** of the `S₂` route.  It adds no number theory: it
combines three inputs into the lower bound

`6.533916 · θ N ≤ S(𝒜; 𝒫(N), N^{50/309})`,

where `θ N = C(N)·N/(log N)²` is `Li2026.theta` (`Li2026PaperImpliesFrozen.lean:49`)
and `S(𝒜; 𝒫(N), z) = S_C A N z` is the coprime sieve count of `SieveCop.lean:57`.

The three inputs are

* `hstart` — the lower bound at the *lower* end `zA` of the narrow band,
  `(6.95191169156) · θ N ≤ S(𝒜; zA)` (the "Wang-type starting point");
* `hband`  — one Buchstab step through the narrow band `[zA, zB)`
  (`a = 31/200 = 0.155`, `b = 50/309 ≈ 0.1618123`), with the in-band Rosser upper
  bound of size `c = 0.41799` left as a hypothesis;
* `hnum`   — the numerical margin `s₀ − c = 6.533921… ≥ 6.533916`.

## The direction of `hband` adopted here

`S1S2ExpansionCop.S_C_eq_expansion3` (`S1S2ExpansionCop.lean:136`) gives the exact
identity

`S(𝒜;zB) = S(𝒜;zA) − Σ₁ + Σ₂ − Σ₃`,
`Σ₁ = ∑_q S(𝒜_q;zA)`, `Σ₂ = ∑_{q,r} S(𝒜_{qr};zA)`, `Σ₃ = ∑_{q,r,s} S(𝒜_{qrs};s)`,

so lowering `S(𝒜;zB)` requires *upper*-bounding `Σ₁ − Σ₂ + Σ₃`.  We therefore state the
band hypothesis in the equivalent one-inequality form

`Σ₁ ≤ c·θ N + Σ₂ − Σ₃`   (⟺ `Σ₁ − Σ₂ + Σ₃ ≤ c·θ N`),

which is the shape in which the in-band Rosser step is naturally produced: a one-sided
upper bound for the first-level sum, with the second- and third-level sums moved to the
right-hand side.  Nothing is lost — the two forms differ by `linarith` — and this is
also the shape written in the task brief.  (Note that `Σ₁ ≤ c·θ N + Σ₂ − Σ₃` is *not*
weaker than `Σ₁ − Σ₂ + Σ₃ ≤ c·θ N`: they are the same statement.)

## Two deliberate additions to the signature

* `hzAB : zA ≤ zB`.  `S_C_eq_expansion3` needs it, and it does not follow from
  `1 ≤ N` for arbitrary reals `zA zB`.  For the paper's levels it is
  `zBandLo_le_zBandHi`; the specialisation `S2_lower_of_band_pow` below discharges it
  automatically from `hN : 1 ≤ N`.
* `hnum` is a closed numerical statement; it is proved once and for all as
  `band_numeric_margin`, so callers never have to reprove it.

## Relation to `siftedCop`

`S_C A N z` is *by definition* `(siftedCop A N z).card` (`SieveCop.lean:57`), so the
bridge is `rfl` (`S_C_eq_siftedCop_card`); `siftedCop_lower_of_band` below restates the
result with the conclusion in `siftedCop` form.  Likewise the third-level window
`SsetC N z r` of `S1S2ExpansionCop` is *the same `Finset`* as `RsetC N z r` (both are
`(Ico ⌈z⌉₊ r).filter (· prime, ≠ 2, coprime to N)`), recorded as `SsetC_eq_RsetC`.

This file: no `sorry`, no axioms, no `native_decide`, no `set_option`.
-/

namespace Li2026

open scoped BigOperators

noncomputable section

/-! ## The two levels of the band -/

/-- Lower end of the `S₂` band: `zA = N^{31/200}` (`a = 31/200 = 0.155`). -/
noncomputable def zBandLo (N : ℕ) : ℝ := (N : ℝ) ^ (31 / 200 : ℝ)

/-- Upper end of the `S₂` band: `zB = N^{50/309}` (`b = 50/309 ≈ 0.1618123`). -/
noncomputable def zBandHi (N : ℕ) : ℝ := (N : ℝ) ^ (50 / 309 : ℝ)

/-- `zA ≤ zB` for `1 ≤ N`: the band is nonempty.  Pure monotonicity of `x ↦ N^x`
in the exponent, using `1 ≤ N`; the exponents compare by `norm_num`
(`31/200 = 9579/61800 < 10000/61800 = 50/309`). -/
theorem zBandLo_le_zBandHi (N : ℕ) (hN : 1 ≤ N) : zBandLo N ≤ zBandHi N := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold zBandLo zBandHi
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

/-! ## Two definitional bridges -/

/-- `S_C` is the cardinality of `siftedCop` — definitional (`SieveCop.lean:57`). -/
theorem S_C_eq_siftedCop_card (A : Finset ℕ) (N : ℕ) (z : ℝ) :
    S_C A N z = (siftedCop A N z).card := rfl

/-- The third-level window `SsetC N z r` is the second-level window `RsetC N z r`
evaluated at `q := r`: definitionally the same `Finset`. -/
theorem SsetC_eq_RsetC (N : ℕ) (zLo : ℝ) (r : ℕ) : SsetC N zLo r = RsetC N zLo r := rfl

/-! ## The numerical margin `s₀ − c ≥ 6.533916` -/

/-- `6.95191169156 − 0.41799 = 6.53392169156 ≥ 6.533916`. -/
theorem band_numeric_margin :
    (695191169156 / 100000000000 : ℝ) - 41799 / 100000 ≥ 6533916 / 1000000 := by
  norm_num

/-! ## The assembly -/

/-- **The `S₂` lower bound from a start at `zA` plus one band step.**

`S(𝒜;zB) = S(𝒜;zA) − Σ₁ + Σ₂ − Σ₃ ≥ s₀·θ N − c·θ N = (s₀ − c)·θ N ≥ 6.533916·θ N`,
where `Σ₁ ≤ c·θ N + Σ₂ − Σ₃` is `hband` and `s₀ = 6.95191169156` is `hstart`. -/
theorem S2_lower_of_band (A : Finset ℕ) (N : ℕ) (hN : 1 ≤ N) (zA zB : ℝ)
    (hzAB : zA ≤ zB)
    (hstart : (695191169156 / 100000000000 : ℝ) * theta N ≤ (S_C A N zA : ℝ))
    (hband :
      (∑ q ∈ QsetC N zA zB, (S_C (AD A q) N zA : ℝ))
        ≤ (41799 / 100000 : ℝ) * theta N
          + (∑ q ∈ QsetC N zA zB, ∑ r ∈ RsetC N zA q,
              (S_C (AD (AD A q) r) N zA : ℝ))
          - (∑ q ∈ QsetC N zA zB, ∑ r ∈ RsetC N zA q, ∑ s ∈ RsetC N zA r,
              (S_C (AD (AD (AD A q) r) s) N (s : ℝ) : ℝ)))
    (hnum : (695191169156 / 100000000000 : ℝ) - 41799 / 100000 ≥ 6533916 / 1000000) :
    (6533916 / 1000000 : ℝ) * theta N ≤ (S_C A N zB : ℝ) := by
  have hexp := S_C_eq_expansion3 A N zA zB hzAB
  simp only [SsetC_eq_RsetC] at hexp
  linarith [hstart, hband, hexp, hnum]

/-- The assembly at the paper's levels `zA = N^{31/200}`, `zB = N^{50/309}`, with
`zA ≤ zB` discharged by `zBandLo_le_zBandHi` and the margin by
`band_numeric_margin`. -/
theorem S2_lower_of_band_pow (A : Finset ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hstart : (695191169156 / 100000000000 : ℝ) * theta N ≤ (S_C A N (zBandLo N) : ℝ))
    (hband :
      (∑ q ∈ QsetC N (zBandLo N) (zBandHi N), (S_C (AD A q) N (zBandLo N) : ℝ))
        ≤ (41799 / 100000 : ℝ) * theta N
          + (∑ q ∈ QsetC N (zBandLo N) (zBandHi N), ∑ r ∈ RsetC N (zBandLo N) q,
              (S_C (AD (AD A q) r) N (zBandLo N) : ℝ))
          - (∑ q ∈ QsetC N (zBandLo N) (zBandHi N), ∑ r ∈ RsetC N (zBandLo N) q,
              ∑ s ∈ RsetC N (zBandLo N) r,
                (S_C (AD (AD (AD A q) r) s) N (s : ℝ) : ℝ))) :
    (6533916 / 1000000 : ℝ) * theta N ≤ (S_C A N (zBandHi N) : ℝ) :=
  S2_lower_of_band A N hN (zBandLo N) (zBandHi N) (zBandLo_le_zBandHi N hN)
    hstart hband band_numeric_margin

/-- The same assembly with the conclusion stated for `siftedCop` (its `.card`), i.e.
without referring to the abbreviation `S_C`. -/
theorem siftedCop_lower_of_band (A : Finset ℕ) (N : ℕ) (hN : 1 ≤ N) (zA zB : ℝ)
    (hzAB : zA ≤ zB)
    (hstart : (695191169156 / 100000000000 : ℝ) * theta N ≤ (S_C A N zA : ℝ))
    (hband :
      (∑ q ∈ QsetC N zA zB, (S_C (AD A q) N zA : ℝ))
        ≤ (41799 / 100000 : ℝ) * theta N
          + (∑ q ∈ QsetC N zA zB, ∑ r ∈ RsetC N zA q,
              (S_C (AD (AD A q) r) N zA : ℝ))
          - (∑ q ∈ QsetC N zA zB, ∑ r ∈ RsetC N zA q, ∑ s ∈ RsetC N zA r,
              (S_C (AD (AD (AD A q) r) s) N (s : ℝ) : ℝ)))
    (hnum : (695191169156 / 100000000000 : ℝ) - 41799 / 100000 ≥ 6533916 / 1000000) :
    (6533916 / 1000000 : ℝ) * theta N ≤ ((siftedCop A N zB).card : ℝ) := by
  have h := S2_lower_of_band A N hN zA zB hzAB hstart hband hnum
  simpa only [S_C_eq_siftedCop_card] using h

end

end Li2026
