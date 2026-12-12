import Conjectures.Goldbach.Li2026.S1UpperChain
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.BJSWeight
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.DelayEquation
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.Monotonicity

/-!
# Li 2026, equation (17): the `S₁` lower bound as an expression

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
`papers/li2026-src/main.tex:373-375`, whose right--hand side is, verbatim
(the `(1+o(1))` dropped, as everywhere in this development),

```
S₁ ≥ (2/e^γ) * ( T0 - T1 + T2 - T3 ) * C(N) N/(log N)^2 ,          (17)

T0 = 500 * f(500 * ϑ_{1/500}) ,
T1 = 500 * ∫_{1/500}^{1/11.49} F(500 * (ϑ₁(t, 1/500, 1/500) - t)) / t dt ,
T2 = 500 * ∫_{1/500}^{1/11.49} ∫_{1/500}^{t₁}
             f(500 * (ϑ₁(t₁, t₂, 1/500) - t₁ - t₂)) / (t₁ t₂) dt₂ dt₁ ,
T3 =       ∫_{1/500}^{1/11.49} ∫_{1/500}^{t₁} ∫_{1/500}^{t₂}
             F((ϑ₁(t₁, t₂, t₃) - t₁ - t₂ - t₃)/t₃) / (t₁ t₂ t₃²) dt₃ dt₂ dt₁ .
```

and the conclusion of `main.tex:385` is `S₁ ≥ 12.902021 · C(N) N/(log N)^2`.

## Which `F`, `f` (the point of this file)

`main.tex:345-349` defines the Iwaniec pair **by a delay--differential system**:

`F(s) = 2e^γ/s`, `f(s) = 0` for `0 < s ≤ 2`, `(sF)' = f(s-1)` and `(sf)' = F(s-1)`
for `s ≥ 2`.

The closed forms `Li2026.buchstabF` / `Li2026.buchstabf` (`Buchstab.lean:190-196`) are only
valid on `[1,3]` (for `F`) and `[2,4]` (for `f`).  Every argument occurring in (17) is at
least `228` (`500 * ϑ_{1/500} = 500 * 19101/32000 = 298.453125`, and
`500 * (ϑ₁(t, 1/500, 1/500) - t) ∈ [228.24, 249.5]` for `t ∈ [1/500, 1/11.49]`), so (17)
must use the **recursive** pair, namely `BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab` and
`BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab` with `BuchstabSwitching.cBuchstab = 2e^γ`
(`.../BuchstabFunctions/BJSWeight.lean:25`, `.../BuchstabFunctions/DelayEquation.lean:59/62`).
This file therefore fixes

`buchstabFI := BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab`,
`buchstabfi := BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab`

and uses them in all four terms: **there is no free parameter** in (17) any more.

## Deviation report: the structure `Li2026.IwaniecSieveData`

`Buchstab.lean:232` packages `F`, `f` in a structure with seven fields.  For the genuine
pair five of them are proved below: `buchstabFI_eq_naive` (`F_eq`), `buchstabfi_eq_naive`
(`f_eq`), `buchstabFI_nonneg` (`F_nonneg`), `buchstabfi_nonneg` (`f_nonneg`),
`buchstabFI_pos` (`F_pos`).  The remaining two fields are **false** for Iwaniec's pair, so
that structure has no faithful instance:

* `f_pos : ∀ u, 0 < u → 0 < f u` — false: `f = 0` on `(0,2]`
  (`BuchstabSwitching.buchstabf_le_two`, `DelayEquation.lean:110`; see
  `buchstabfi_zero_le_two`).  The paper itself says `f(s) = 0` for `0 < s ≤ 2`.
* `F_recurrence : ∀ u, 3 < u → HasDerivAt (fun v => v * F v) (F (u-1)) u` — the true
  delay equation is `(sF)' = f(s-1)`, not `F(s-1)`.  At `u = 5/2` the two candidates
  already differ: `f(5/2) = c·log(3/2)/(5/2) ≈ 0.1622 c` versus `F(5/2) = c/(5/2) = 0.4 c`
  (`buchstabfi_two_lt_buchstabFI_two`).

Accordingly we do not instantiate the structure; the four terms are built from the
explicit functions.  (S3's `S3bound` keeps the structure as a hypothesis, exactly as in
`S3BoundExpr.lean`; nothing there needs an instance.)

## The chain, one paper sentence per step

1. `S1of N = S1ofC N = S1expC N`: `rfl` and the proved four--term expansion
   `S1ofC_eq_expansion` (`S1S2ExpansionCop.lean:210/216/243`), i.e. paper (13)/(15),
   `main.tex:361-364`.  Proved here as `S1of_eq_S1expC`.
2. `S1expC N ≥ S1paperExpr N`: paper `main.tex:371` ("By Lemma l21, Iwaniec's linear sieve
   method and arguments in … we have") — named input `S1PaperSieveLower`.
3. `S1paperExpr N ≥ 12.902021 · C(N) N/(log N)^2`: paper `main.tex:383` ("By numerical
   calculations") and `main.tex:385` — named input `S1NumericInput`.

## External inputs of this chain, stated honestly

The paper derives (17) from two ingredients that this development does **not** formalize,
and both are carried as named inputs:

1. **the sieve step** `main.tex:371` — "By Lemma l21, Iwaniec's linear sieve method and
   arguments in [Lichtman], [Lichtman3] and [LRB1733] we have".  Its distributional content
   (`l21`, level `19101/32000`) is the named input `Li2026.L21SmallModulus.L21SmallInput`;
   Iwaniec's linear sieve together with the Buchstab switching discussed in
   `S1PaperExpr`'s sibling files is not formalized here.  Wired in as
   `S1PaperSieveLower`.
2. **the numerical evaluation** `main.tex:383` — "By numerical calculations", giving
   `12.902021` in `main.tex:385`.  We do not formalize interval arithmetic for the four
   integrals of (17), so this number is the named input `S1NumericInput`.  It is a
   `structure`, so the numerical claim is visible at every use site, and its `docstring`
   records where the number comes from.

Everything else in (17) *is* proved: the four--term Buchstab expansion (`S1of_eq_S1expC`,
from `S1S2ExpansionCop.lean:243`), the identification of `F`, `f` with the delay--equation
solutions `BuchstabSwitching.buchstabF/buchstabf cBuchstab`, the outer factor `2e^{-γ}`, and
the constant `12902021/1000000 = 12.902021` as an exact rational (never a float).
-/

namespace Li2026

open Filter
open scoped intervalIntegral

/-! ### The constant `ϑ_{1/500}` -/

/-- `ϑ_{1/500} = 19101/32000` (`main.tex:383`), the distribution level supplied by `l21`
in the small--modulus case (`main.tex:161-166`). -/
noncomputable def thetaL21 : ℝ := 19101 / 32000

/-- `19101/32000 = 0.59690625`. -/
theorem thetaL21_value : thetaL21 = 0.59690625 := by
  unfold thetaL21; norm_num

/-- `1/500 < 1/11.49`: the integration range of `T1`, `T2`, `T3` is nonempty. -/
theorem inv_five_hundred_lt_inv_11_49 : (1 / 500 : ℝ) < 1 / 11.49 := by norm_num

/-- `C(N) N/(log N)^2` is `theta N`: the scale against which (17) is stated. -/
theorem theta_eq_CN_mul (N : ℕ) : theta N = CN N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  unfold theta CN chenC
  ring

/-! ### The fixed Iwaniec pair `F`, `f` -/

/-- The Iwaniec upper sieve function `F` of (17): the delay--equation solution with
`c = BuchstabSwitching.cBuchstab = 2e^γ`. -/
noncomputable def buchstabFI (u : ℝ) : ℝ := BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab u

/-- The Iwaniec lower sieve function `f` of (17): the delay--equation solution. -/
noncomputable def buchstabfi (u : ℝ) : ℝ := BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab u

/-- `BuchstabSwitching.cBuchstab = 2e^γ > 0`. -/
theorem cBuchstab_pos : 0 < BuchstabSwitching.cBuchstab := by
  unfold BuchstabSwitching.cBuchstab
  positivity

/-- `F` agrees with the closed form `2e^γ/u` on `[1,3]` (structure field `F_eq`). -/
theorem buchstabFI_eq_naive {u : ℝ} (h1 : (1 : ℝ) ≤ u) (h3 : u ≤ 3) :
    buchstabFI u = buchstabF u := by
  unfold buchstabFI
  rw [BuchstabSwitching.buchstabF_on_zero_three BuchstabSwitching.cBuchstab (by linarith) h3,
    buchstabF_of_one_le h1]
  unfold BuchstabSwitching.cBuchstab
  ring

/-- `f` agrees with the closed form `2e^γ log(u-1)/u` on `[2,4]` (structure field `f_eq`). -/
theorem buchstabfi_eq_naive {u : ℝ} (h2 : (2 : ℝ) ≤ u) (h4 : u ≤ 4) :
    buchstabfi u = buchstabf u := by
  unfold buchstabfi
  rw [BuchstabSwitching.buchstabf_eq_on_2_4 BuchstabSwitching.cBuchstab h2 h4, buchstabf_of_two_le h2]
  unfold BuchstabSwitching.cBuchstab
  ring

/-- `F ≥ 0` on `[1,∞)` (structure field `F_nonneg`). -/
theorem buchstabFI_nonneg {u : ℝ} (h1 : (1 : ℝ) ≤ u) : 0 ≤ buchstabFI u := by
  unfold buchstabFI
  exact (BuchstabSwitching.buchstabF_pos cBuchstab_pos (by linarith)).le

/-- `f ≥ 0` everywhere (structure field `f_nonneg`). -/
theorem buchstabfi_nonneg (u : ℝ) : 0 ≤ buchstabfi u := by
  unfold buchstabfi
  exact BuchstabSwitching.buchstabf_nonneg cBuchstab_pos.le u

/-- `F > 0` on `(0,∞)` (structure field `F_pos`). -/
theorem buchstabFI_pos {u : ℝ} (h : 0 < u) : 0 < buchstabFI u := by
  unfold buchstabFI
  exact BuchstabSwitching.buchstabF_pos cBuchstab_pos h

/-- `f = 0` on `(0,2]` (`DelayEquation.lean:110`).  This is exactly why the structure's
`f_pos` field cannot hold for the genuine pair (`main.tex:346` says the same). -/
theorem buchstabfi_zero_le_two {u : ℝ} (h : u ≤ 2) : buchstabfi u = 0 := by
  unfold buchstabfi
  exact BuchstabSwitching.buchstabf_le_two BuchstabSwitching.cBuchstab h

/-- At `u = 5/2` the two candidate right sides of the delay equation differ, `f(5/2) <
F(5/2)`.  Since the true equation is `(sF)' = f(s-1)`, the `F_recurrence` field's stated
right side `F (u-1)` is not the derivative. -/
theorem buchstabfi_two_lt_buchstabFI_two : buchstabfi (5 / 2) < buchstabFI (5 / 2) := by
  rw [buchstabfi_eq_naive (by norm_num) (by norm_num),
    buchstabFI_eq_naive (by norm_num) (by norm_num)]
  unfold buchstabF
  rw [if_neg (by norm_num : ¬((5 : ℝ) / 2 < 1))]
  unfold buchstabf
  rw [if_neg (by norm_num : ¬((5 : ℝ) / 2 < 2))]
  have hlog : Real.log ((5 : ℝ) / 2 - 1) < 1 := by
    have hl : Real.log ((5 : ℝ) / 2 - 1) ≤ (5 : ℝ) / 2 - 1 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    norm_num at hl
    linarith
  have hpos : 0 < Real.log ((5 : ℝ) / 2 - 1) := Real.log_pos (by norm_num)
  have he : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  refine div_lt_div_of_pos_right ?_ (by norm_num : (0 : ℝ) < 5 / 2)
  nlinarith

/-! ### The four terms of (17) -/

/-- First term of (17): `500 * f(500 * ϑ_{1/500})`. -/
noncomputable def S1paperT0 : ℝ := 500 * buchstabfi (500 * thetaL21)

/-- Second term of (17): `- 500 ∫_{1/500}^{1/11.49} F(500(ϑ₁(t,1/500,1/500) - t))/t dt`,
kept without the minus sign. -/
noncomputable def S1paperT1 : ℝ :=
  500 * ∫ t in (1 / 500 : ℝ)..(1 / 11.49 : ℝ),
    buchstabFI (500 * (theta3 t (1 / 500) (1 / 500) - t)) / t

/-- Third term of (17):
`+ 500 ∫_{1/500}^{1/11.49} ∫_{1/500}^{t₁}
f(500(ϑ₁(t₁,t₂,1/500) - t₁ - t₂))/(t₁ t₂) dt₂ dt₁`. -/
noncomputable def S1paperT2 : ℝ :=
  500 * ∫ t₁ in (1 / 500 : ℝ)..(1 / 11.49 : ℝ),
    ∫ t₂ in (1 / 500 : ℝ)..t₁,
      buchstabfi (500 * (theta3 t₁ t₂ (1 / 500) - t₁ - t₂)) / (t₁ * t₂)

/-- Fourth term of (17):
`- ∫∫∫ F((ϑ₁(t₁,t₂,t₃) - t₁ - t₂ - t₃)/t₃)/(t₁ t₂ t₃²) dt₃ dt₂ dt₁` over
`1/500 ≤ t₃ ≤ t₂ ≤ t₁ ≤ 1/11.49`, kept without the minus sign.  Note that no factor `500`
multiplies this term (`main.tex:375`). -/
noncomputable def S1paperT3 : ℝ :=
  ∫ t₁ in (1 / 500 : ℝ)..(1 / 11.49 : ℝ),
    ∫ t₂ in (1 / 500 : ℝ)..t₁,
      ∫ t₃ in (1 / 500 : ℝ)..t₂,
        buchstabFI ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) / (t₁ * t₂ * t₃ ^ 2)

/-- The bracket of (17): `(2/e^γ)(T0 - T1 + T2 - T3)`. -/
noncomputable def S1paperBracket : ℝ :=
  (2 / Real.exp Real.eulerMascheroniConstant) *
    (S1paperT0 - S1paperT1 + S1paperT2 - S1paperT3)

/-- The right--hand side of (17), as a function of `N`: bracket times
`C(N) N/(log N)^2 = theta N`. -/
noncomputable def S1paperExpr (N : ℕ) : ℝ := S1paperBracket * theta N

/-- Structural equation: `S1paperExpr` is the bracket times `theta N`. -/
theorem S1paperExpr_eq (N : ℕ) :
    S1paperExpr N
      = (2 / Real.exp Real.eulerMascheroniConstant) *
          (S1paperT0 - S1paperT1 + S1paperT2 - S1paperT3) * theta N := by
  unfold S1paperExpr S1paperBracket
  ring

/-! ### The chain: `S1of = S1expC`, then the two named inputs -/

/-- Paper (13)/(15) at the level of the interface: `S1of N = S1expC N`, the four--term
expansion `main.tex:361-364` proved in `S1S2ExpansionCop.lean:243`. -/
theorem S1of_eq_S1expC (N : ℕ) (hN : 1 ≤ N) : S1of N = S1expC N := by
  have h : S1of N = S1ofC N := rfl
  rw [h, S1ofC_eq_expansion N hN]

/-- **Named input 2 (sieve part of (17)).**  `main.tex:371`: "By Lemma l21, Iwaniec's
linear sieve method and arguments in [Lichtman], [Lichtman3] and [LRB1733] we have" —
namely (17) below holds.  Stated as `S1expC ≥ S1paperExpr`. -/
def S1PaperSieveLower : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop, S1paperExpr N ≤ S1expC N

/-- The numerical part of (17), in the eventual form consumed by the chain:
`S1paperExpr N ≥ 12.902021 · theta N` eventually.  This is the same input as
`S1NumericInput` (see `S1PaperInput_of_numeric`), which additionally displays the number
`12902021/1000000` at the definition site.  The constant is the exact rational
`12902021/1000000 = 12.902021` (the same rational as the field `S1_ge` of
`Interface.NumericEvaluations`), never a float. -/
def S1PaperInput : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop, (12902021 / 1000000 : ℝ) * theta N ≤ S1paperExpr N

/-- **Named input 4: the numerical evaluation of the bracket of (17).**

`main.tex:383` says only "By numerical calculations", and `main.tex:385` concludes
`S₁ ≥ 12.902021 · C(N) N/(log N)^2`.  The numerical content of those two sentences is
exactly `S1paperBracket ≥ 12902021/1000000`.

Status: **external input, not a theorem** — the same status as
`Li2026.L21SmallModulus.L21SmallInput`.  The paper evaluates the four integrals of (17)
numerically and does not prove the number; this development does not formalize interval
arithmetic for them either, so the number is a hypothesis of the chain.  Offline evaluation
gives `S1paperBracket ≈ 12.902225878` (documented in `lab/s1-numeric-feasibility.md`), so
this input carries about `2.0e-4` of slack.

Normalization: with the `c = 1` functions `F₁ = F/c`, `f₁ = f/c` (`c = 2e^γ`) the same claim
reads `4 · bracket₁ ≥ 12.902021`; this file keeps the paper's `c = 2e^γ` normalization, in
which the factor `4` is absorbed into `S1paperBracket` and the claim is the field below. -/
structure S1NumericInput : Prop where
  /-- The bracket of (17) is at least the constant of `main.tex:385`,
  `12902021/1000000 = 12.902021`. -/
  bracket_ge : (12902021 / 1000000 : ℝ) ≤ S1paperBracket

/-- The numerical input in the eventual form consumed by the chain. -/
theorem S1PaperInput_of_numeric (h : S1NumericInput) : S1PaperInput := by
  refine Filter.Eventually.of_forall (fun N => ?_)
  unfold S1paperExpr
  exact mul_le_mul_of_nonneg_right h.bracket_ge (theta_nonneg N)

/-- **(17)–(18) at a single `N`**: the four--term expansion (proved, `S1of_eq_S1expC`), the
sieve step (`main.tex:371`, named input, whose distributional content is `l21`) and the
numerical evaluation (`main.tex:383`, named input) give
`12.902021 · C(N) N/(log N)^2 ≤ S₁`.

This is the paper's `S₁` lower bound with both of its unformalized ingredients exposed as
hypotheses, so the conclusion can be audited against `main.tex:385` verbatim. -/
theorem S1of_ge_paper (hNum : S1NumericInput) {N : ℕ}
    (hSieveN : S1paperExpr N ≤ S1expC N) (hN : 1 ≤ N) :
    (12902021 / 1000000 : ℝ) * theta N ≤ S1of N := by
  have h1 : (12902021 / 1000000 : ℝ) * theta N ≤ S1paperExpr N :=
    mul_le_mul_of_nonneg_right hNum.bracket_ge (theta_nonneg N)
  have h2 : S1of N = S1expC N := S1of_eq_S1expC N hN
  calc (12902021 / 1000000 : ℝ) * theta N ≤ S1paperExpr N := h1
    _ ≤ S1expC N := hSieveN
    _ = S1of N := h2.symm

/-- **(17)**, assembled: the four--term expansion (proved) plus the two named inputs give
the paper's `S₁` lower bound. -/
theorem S1LowerBoundEv_of_paper
    (hSieve : S1PaperSieveLower) (hNum : S1PaperInput) : S1LowerBoundEv := by
  rw [S1LowerBoundEv]
  filter_upwards [hSieve, hNum, eventually_ge_atTop 1] with N h1 h2 hN
  have hEq : S1of N = S1expC N := S1of_eq_S1expC N hN
  calc (12902021 / 1000000 : ℝ) * theta N ≤ S1paperExpr N := h2
    _ ≤ S1expC N := h1
    _ = S1of N := hEq.symm

/-- **(17)–(18) eventually**: `S1LowerBoundEv` from the numerical input
(`main.tex:383-385`) and the sieve step (`main.tex:371`). -/
theorem S1LowerBoundEv_of_numeric (hNum : S1NumericInput)
    (hSieve : S1PaperSieveLower) : S1LowerBoundEv :=
  S1LowerBoundEv_of_paper hSieve (S1PaperInput_of_numeric hNum)

end Li2026
