import Conjectures.Goldbach.Li2026.S1PaperExpr
import Conjectures.Goldbach.Li2026.S2UpperChain
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Li 2026, equation (18): the `S₂` lower bound, conditional on the `l21` sieve step

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*.
The four-term Buchstab expansion of `S₂ = S(𝒜;𝒫(N),N^{1/6.18})` is `main.tex:367-369`
(equation (14) at the Cop layer, `S2expC`), the lower bound is `main.tex:379-381`, and its
conclusion is `main.tex:389`:

`S₂ ≥ 6.533916 · C(N)N/(log N)^2`.

## The numerical constant is *proved*, not assumed

The numerical content of (18) is the value of the `S₂` four-term expression at the boundary
level produced by `ϑ_{1/500} = 19101/32000` and `1/6.18 = 50/309`.  With

`s = ϑ_{1/500} · (309/50) = (19101/32000) · (309/50) = 5902209/1600000 = 3.688880625`

it is the expression

`s2Constant s = 4 · (309/50) · log(s-1)/s`,

because the Iwaniec normalization contributes `2e^{-γ} · 2e^{γ} = 4` and the closed form
`buchstabf u = 2e^{γ} log(u-1)/u` is valid on `[2,4]` (`Buchstab.lean:211`); our `s` lies in
`[2,4]`, so no delay equation is needed on the `S₂` side (unlike `S₁`, whose arguments are
`≈ 228`).  We prove `s2Constant s ≥ 6533916/1000000` in `s2Constant_at_level`, with the
logarithm bounded below by the atanh--series estimate `Real.sum_range_le_log_div`
(Mathlib, `.../Log/Deriv.lean:322`) instead of a decimal evaluation: with
`x = (s-1-1)/(s-1+1) = 2702209/5902209 ≈ 0.45783`, two terms of
`log((1+x)/(1-x)) = 2∑ x^{2k+1}/(2k+1)` already give `2(x + x³/3) ≈ 0.97964`, above the
required `31201082379/32000000000 ≈ 0.975034`.

## The single external input

The sieve step `main.tex:371` — "By Lemma l21, Iwaniec's linear sieve method and arguments
in [Lichtman], [Lichtman3] and [LRB1733] we have" — is **not** formalized; it is the named
input `S2PaperSieveLower` (a `structure`, hence visible at every use site).  Its
distributional content is `l21` at level `19101/32000`, i.e. the named input
`Li2026.L21SmallModulus.L21SmallInput`; Iwaniec's linear sieve and the Buchstab switching
are not in this development.  **Everything else is proved here**: the four-term expansion
(`S2of_eq_S2expC`, from `S1S2ExpansionCop.lean:253`), the equivalence `S₂ = S2expC`, the
constant `6533916/1000000` as an exact rational, and the arithmetic `s2Constant_at_level`.

The chain is therefore: paper (14) (proved) + the `l21` sieve step (named input) give (18) in
the asymptotic form `(1+o(1))·6.533916·C(N)N/(log N)²`, and `S2LowerBoundEv_of_exact` feeds the
stronger exact-constant form into `S2UpperChain.S2LowerBoundEv`.

**Quantifier note (2026-12-13).** An earlier version of this file asked for
`6.533916·θ N ≤ S2expC N` at *every* `N ≥ 1`.  That is false: at `N = 2` the sieve leaves at
most one element while `θ(2) = 2C₂/(log 2)² > 1`.  A hypothesis that can never be instantiated
makes the theorem vacuous, so the input is now stated with the paper's own `ε`-loss and the
eventual quantifier, and the exact-constant version survives only as the separately named
compatibility bridge `S2LowerBoundEv_of_exact`.

**Literature caveat.** The level `19101/32000` is comfortably below the moving-residue bound:
Lichtman (1.6) gives `66/107 − ε` only for a *fixed* residue `0 < |a| < x^ε`, whereas the
version that applies to the moving residue `a = N` used here is (1.7) with `153/256 − ε`; the
margin `153/256 − 19101/32000 = 3/4000` is what makes `l21` available.  (Source:
`#discussioncomment-20348456`, and `L21SmallModulus.lean`'s own header.)

A previous, different formalization of `main.tex:379-381` (the four explicit integrals and a
`S2NumericInput` hypothesis) is preserved in
`Archive/S2PaperExpr.lean.bak-20261213-0320`; this file is the consolidation requested for
the `l21`-conditional reduction.
-/

namespace Li2026

open Filter
open scoped BigOperators

/-! ### The level `s = ϑ_{1/500} · (309/50)` -/

/-- `s = (19101/32000) · (309/50) = 5902209/1600000 = 3.688880625`: the argument at which
the `S₂` boundary term is evaluated.  It is the paper's `s = ϑ_{1/500}/(1/6.18)`, since
`1/6.18 = 50/309`. -/
noncomputable def s2LevelValue : ℝ := 5902209 / 1600000

/-- `s2LevelValue = (19101/32000) · (309/50)`. -/
theorem s2LevelValue_eq : s2LevelValue = (19101 / 32000) * (309 / 50) := by
  unfold s2LevelValue
  norm_num

/-- The same identity with the paper's constant `thetaL21 = 19101/32000` displayed. -/
theorem s2LevelValue_eq_thetaL21 : s2LevelValue = thetaL21 * (309 / 50) := by
  unfold s2LevelValue thetaL21
  norm_num

/-- `s2LevelValue - 1 = 4302209/1600000`, the argument of the logarithm. -/
theorem s2LevelValue_sub_one : s2LevelValue - 1 = 4302209 / 1600000 := by
  unfold s2LevelValue
  norm_num

/-- `s2LevelValue > 0`. -/
theorem s2LevelValue_pos : (0 : ℝ) < s2LevelValue := by
  unfold s2LevelValue
  norm_num

/-! ### The constant of (18) -/

/-- The numerical content of (18), as an exact expression in the level `s`:
`4 · (309/50) · log(s-1)/s`.

The factor `4` is `2e^{-γ} · 2e^{γ}`, so this is `2e^{-γ} · (309/50) · buchstabf s` with
Iwaniec's closed form `buchstabf u = 2e^{γ} log(u-1)/u`, which is the true value on `[2,4]`
(`Buchstab.lean:211`).  Since `s2LevelValue = 3.688880625 ∈ [2,4]`, no delay equation is
involved. -/
noncomputable def s2Constant (s : ℝ) : ℝ :=
  4 * (309 / 50) * (Real.log (s - 1) / s)

/-- **Lower bound for the logarithm at the `S₂` level**, `log(4302209/1600000) ≥
31201082379/32000000000` (true value `≈ 0.989125`, so the bound has `1.4%` of slack).

Proof: put `x = 2702209/5902209 = (s-1-1)/(s-1+1)`, so `(1+x)/(1-x) = s-1` and
`log(s-1) = 2 · (1/2 log((1+x)/(1-x)))`.  Two terms of the atanh series,
`Real.sum_range_le_log_div`, give `log(s-1) ≥ 2(x + x³/3)`, which `norm_num` compares with
the rational `31201082379/32000000000`. -/
theorem log_s2LevelValue_sub_one_ge :
    (31201082379 / 32000000000 : ℝ) ≤ Real.log (s2LevelValue - 1) := by
  have hx0 : (0 : ℝ) ≤ 2702209 / 5902209 := by norm_num
  have hx1 : (2702209 / 5902209 : ℝ) < 1 := by norm_num
  have hrat : (1 + (2702209 / 5902209 : ℝ)) / (1 - (2702209 / 5902209 : ℝ))
      = s2LevelValue - 1 := by
    unfold s2LevelValue
    norm_num
  have h := Real.sum_range_le_log_div hx0 hx1 2
  rw [hrat] at h
  have hsum : (∑ i ∈ Finset.range 2,
        (2702209 / 5902209 : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
      = 2702209 / 5902209 + (2702209 / 5902209 : ℝ) ^ 3 / 3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  have hnum : (31201082379 / 32000000000 : ℝ)
      ≤ 2 * (2702209 / 5902209 + (2702209 / 5902209 : ℝ) ^ 3 / 3) := by
    norm_num
  linarith [h, hsum]

/-- **The numerical content of (18)**, proved: `s2Constant s ≥ 6533916/1000000`.
This is the exact rational `6.533916` of `main.tex:389`; the true value at this level is
`≈ 6.62835`, so the margin is about `1.4%`. -/
theorem s2Constant_at_level :
    (6533916 / 1000000 : ℝ) ≤ s2Constant s2LevelValue := by
  have hlog := log_s2LevelValue_sub_one_ge
  have hs : (0 : ℝ) < s2LevelValue := s2LevelValue_pos
  have hstep : (31201082379 / 32000000000 : ℝ) / s2LevelValue
      ≤ Real.log (s2LevelValue - 1) / s2LevelValue :=
    (div_le_div_iff_of_pos_right hs).mpr hlog
  have hmul := mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 4 * (309 / 50))
  have hfin : (4 : ℝ) * (309 / 50) * ((31201082379 / 32000000000) / s2LevelValue)
      = 6533916 / 1000000 := by
    unfold s2LevelValue
    norm_num
  unfold s2Constant
  linarith [hmul, hfin]

/-! ### The chain: `S₂ = S2expC`, then the `l21` sieve input -/

/-- Paper (14) at the level of the interface: `S2of N = S2expC N`.  The first step is
`rfl` (`S2of`, `Interface.lean:165`, and `S2ofC`, `S1S2ExpansionCop.lean:213`, have the
same definitional body), the second is `S2ofC_eq_expansion`
(`S1S2ExpansionCop.lean:253`), i.e. `main.tex:367-369`. -/
theorem S2of_eq_S2expC (N : ℕ) (hN : 1 ≤ N) : S2of N = S2expC N := by
  have h : S2of N = S2ofC N := rfl
  rw [h, S2ofC_eq_expansion N hN]

/-- **Named external input: the `S₂` sieve step, paper (18).**

`main.tex:371` reads, verbatim:

`By Lemma~\ref{l21}, Iwaniec's linear sieve method and arguments in \cite{Lichtman},
\cite{Lichtman3} and \cite{LRB1733} we have`

Applied at level `N^{1/6.18}` this gives, verbatim, `main.tex:379-381`:

```
S_2 \geqslant (1+o(1)) \frac{2}{e^{\gamma}} \left(
  500 f(500\boldsymbol{\vartheta}_{1/500})
  - 500 \int_{1/500}^{1/6.18} \frac{F(500(\boldsymbol{\vartheta}_1(t,1/500,1/500)-t))}{t} dt
  + 500 \int_{1/500}^{1/6.18}\int_{1/500}^{t_1}
      \frac{f(500(\boldsymbol{\vartheta}_1(t_1,t_2,1/500)-t_1-t_2))}{t_1 t_2} dt_2 dt_1
  - \int_{1/500}^{1/6.18}\int_{1/500}^{t_1}\int_{1/500}^{t_2}
      \frac{F((\boldsymbol{\vartheta}_1(t_1,t_2,t_3)-t_1-t_2-t_3)/t_3)}{t_1 t_2 t_3^2}
      dt_3 dt_2 dt_1 \right) \frac{C(N)N}{(\log N)^2},
```

and hence (18), `main.tex:389`: `S_2 \geqslant 6.533916 C(N)N/(\log N)^2`.

This is the `S₂` analogue of `S1PaperSieveLower` (`S1PaperExpr.lean:252`), but the numerical
constant is *proved* in this file (`s2Constant_at_level`), so this one named input carries
both the sieve step and the paper's numerical evaluation.  Its distributional content is
`l21` at level `19101/32000`, the named input `Li2026.L21SmallModulus.L21SmallInput`;
Iwaniec's linear sieve and the Buchstab switching are not formalized.

**Status: named external input, not proved** — the same level as `L21SmallInput`.

**Quantifier (corrected 2026-12-13).** Paper (18) is asymptotic,
`S₂ ≥ (1+o(1))·6.533916·C(N)N/(log N)²`.  A pointwise `∀ N ≥ 1` reading is *false*: at `N = 2`
the sieve leaves at most one element while `θ(2) = 2C₂/(log 2)² > 1`.  The input is therefore
stated in the faithful eventual form, with the `ε`-loss explicit — the same quantifier as the
frozen statement and as `S2UpperChain.S2LowerBoundEv`. -/
structure S2PaperSieveLower : Prop where
  /-- Paper (18) with its `(1+o(1))`: for every `ε > 0`, eventually
  `(6.533916 − ε)·θ N ≤ S2expC N`. -/
  sieve_ge : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop,
    (6533916 / 1000000 - ε) * theta N ≤ S2expC N

/-- **(18) with its `o(1)`**, assembled: the four-term expansion (proved, `S2of_eq_S2expC`)
plus the `l21` sieve step (named input) give, for every `ε > 0`,
`(6.533916 − ε)·C(N)N/(log N)² ≤ S₂` for all sufficiently large `N`.

The numerical constant is the proved `s2Constant_at_level`; there is no numerical
hypothesis left. -/
theorem S2of_ge_paper (h : S2PaperSieveLower) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (6533916 / 1000000 - ε) * theta N ≤ (S2of N : ℝ) := by
  filter_upwards [h.sieve_ge ε hε, Filter.eventually_ge_atTop 1] with N hN hN1
  calc (6533916 / 1000000 - ε) * theta N ≤ S2expC N := hN
    _ = S2of N := (S2of_eq_S2expC N hN1).symm

/-- The *stronger* exact-constant eventual form is what `S2UpperChain.S2LowerBoundEv` consumes.
It is stronger than the paper (it drops the `o(1)`); kept only as a compatibility bridge. -/
theorem S2LowerBoundEv_of_exact
    (h : ∀ᶠ N : ℕ in Filter.atTop, (6533916 / 1000000 : ℝ) * theta N ≤ S2expC N) :
    S2LowerBoundEv := by
  rw [S2LowerBoundEv]
  filter_upwards [h, Filter.eventually_ge_atTop 1] with N hN hN1
  show (6533916 / 1000000 : ℝ) * theta N ≤ (S2of N : ℝ)
  calc (6533916 / 1000000 : ℝ) * theta N ≤ S2expC N := hN
    _ = S2of N := (S2of_eq_S2expC N hN1).symm

end Li2026
