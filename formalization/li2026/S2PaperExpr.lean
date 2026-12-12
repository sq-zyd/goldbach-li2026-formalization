import Conjectures.Goldbach.Li2026.S1PaperExpr
import Conjectures.Goldbach.Li2026.S2UpperChain

/-!
# Li 2026, equation (18): the `S₂` lower bound as an expression

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*.
The four-term Buchstab expansion of `S₂ = S(𝒜;𝒫(N),N^{1/6.18})` is `main.tex:367-369`
(equation (14) at the Cop layer, `S2expC`), the resulting lower bound is `main.tex:379-381`,
and its conclusion is `main.tex:389`:

`S₂ ≥ 6.533916 · C(N) N/(log N)^2`.

The four terms are `main.tex:379` (T0, T1), `main.tex:380` (T2) and `main.tex:381` (T3),
transcribed verbatim with `A = 1/500`, `B = 1/6.18 = 50/309`, `ϑ = theta3`
(`LichtmanTheta.lean:47`) and the Iwaniec pair `F`, `f` of the delay-equation system
`(sF)' = f(s-1)`, `(sf)' = F(s-1)` (`main.tex:345-349`).  This is `S1PaperExpr.lean`
with `1/11.49` replaced by `1/6.18` and nothing else changed.

## Normalization: the bracket is the `c = 1` bracket, `2/e^γ` is proved away

`main.tex:379-381` carries the factor `2/e^γ`, and the paper's `F`, `f` are normalized
with `c = 2e^γ = BuchstabSwitching.cBuchstab`.  The two cancel **exactly**: by
`BuchstabFunctions.buchstabF_smul` / `buchstabf_smul`
(`.../BuchstabFunctions/DelayEquation.lean:596/599`),

`buchstabF c u = c · buchstabF 1 u`,  `buchstabf c u = c · buchstabf 1 u`,

so with `c = 2e^γ` the paper's bracket `(2/e^γ)(T0 - T1 + T2 - T3)` equals
`4 · (T0₁ - T1₁ + T2₁ - T3₁)`, where the subscript `1` means "computed with
`buchstabF 1`, `buchstabf 1`".  We therefore **define** `S2paperBracket` as
`4 * S2bracket1` (`S2bracket1` the `c = 1` bracket) and prove the identity
`S2paperBracket_eq_paper : S2paperBracketC = S2paperBracket`, where `S2paperBracketC`
is the literal `main.tex:379-381` expression with the `c = 2e^γ` pair.  So `γ` never
enters a numerical estimate, and the interface below needs only rational bounds on
`buchstabF 1`, `buchstabf 1` (e.g. `F₁(7) ≤ 280732/1000000`) — no `e^γ` certificate to
nine decimals (exactly the bottleneck of the `S₁` chain).

## Chain, one paper sentence per step

1. `S2of N = S2ofC N` (`rfl`) `= S2expC N`: the proved four-term expansion
   `S2ofC_eq_expansion` (`S1S2ExpansionCop.lean:253`), paper (14), `main.tex:367-369`.
2. `S2expC N ≥ S2paperExpr N`: paper `main.tex:371` ("By Lemma l21, Iwaniec's linear
   sieve method and arguments in …"), named input `S2PaperSieveLower` / `S2PaperSieveLowerAt`.
3. `S2paperExpr N ≥ (6533916/1000000) · theta N`: paper `main.tex:383` ("By numerical
   calculations") and `main.tex:389`, named input `S2NumericInput`.

Both external inputs have the same status as `Li2026.L21SmallModulus.L21SmallInput`:
hypotheses of the chain, not theorems.  Everything else — the four-term expansion, the
scaling identity, the exact rational `6533916/1000000` — is proved here.
-/

namespace Li2026

open Filter
open scoped intervalIntegral

/-! ### The `S₂` integration range -/

/-- `1/500 < 1/6.18`: the integration ranges of `T1`, `T2`, `T3` are nonempty
(`main.tex:379-381`). -/
theorem inv_five_hundred_lt_inv_6_18 : (1 / 500 : ℝ) < 1 / 6.18 := by norm_num

/-- `1 / 6.18 = 50/309`, the exponent of `N` in `S2ofC` (`S1S2ExpansionCop.lean:213`),
so the range bound `1/6.18` matches the sieve level `N^{50/309}`. -/
theorem inv_6_18_eq : (1 / 6.18 : ℝ) = 50 / 309 := by norm_num

/-! ### The `c = 1` Iwaniec pair -/

/-- The `c = 1` Iwaniec upper sieve function `F₁`: the delay-equation solution with
`c = 1` (`BuchstabSwitching.buchstabF 1`). -/
noncomputable def buchstabFI1 (u : ℝ) : ℝ := BuchstabSwitching.buchstabF 1 u

/-- The `c = 1` Iwaniec lower sieve function `f₁` (`BuchstabSwitching.buchstabf 1`). -/
noncomputable def buchstabfi1 (u : ℝ) : ℝ := BuchstabSwitching.buchstabf 1 u

/-- `F = c · F₁`, `c = cBuchstab = 2e^γ` (`DelayEquation.lean:596`). -/
theorem buchstabFI_eq_smul (u : ℝ) :
    buchstabFI u = BuchstabSwitching.cBuchstab * buchstabFI1 u := by
  unfold buchstabFI buchstabFI1
  rw [BuchstabSwitching.buchstabF_smul]

/-- `f = c · f₁`, `c = cBuchstab = 2e^γ` (`DelayEquation.lean:599`). -/
theorem buchstabfi_eq_smul (u : ℝ) :
    buchstabfi u = BuchstabSwitching.cBuchstab * buchstabfi1 u := by
  unfold buchstabfi buchstabfi1
  rw [BuchstabSwitching.buchstabf_smul]

/-- `(2/e^γ) · cBuchstab = 4`: the paper's factor `2/e^γ` against the normalization
`c = 2e^γ`.  This is the exact cancellation behind `S2paperBracket`. -/
theorem two_div_exp_mul_cBuchstab :
    (2 / Real.exp Real.eulerMascheroniConstant) * BuchstabSwitching.cBuchstab = 4 := by
  unfold BuchstabSwitching.cBuchstab
  have h : Real.exp Real.eulerMascheroniConstant ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

/-! ### The four terms of (18) in the paper's `c = 2e^γ` normalization

These are the literal transcriptions of `main.tex:379-381` (the `(1+o(1))` dropped, as
everywhere in this development).  They are kept only to state the identity
`S2paperBracketC = S2paperBracket`; all numerical content uses the `c = 1` terms below. -/

/-- First term of (18), `main.tex:379`: `500 * f(500 * ϑ_{1/500})`, `f = f_{2e^γ}`. -/
noncomputable def S2paperT0c : ℝ := 500 * buchstabfi (500 * thetaL21)

/-- Second term of (18), `- 500 ∫_{1/500}^{1/6.18} F(500(ϑ₁(t,1/500,1/500) - t))/t dt`
(`main.tex:379`), kept without the minus sign.  `S1paperT1` with `1/11.49 → 1/6.18`. -/
noncomputable def S2paperT1c : ℝ :=
  500 * ∫ t in (1 / 500 : ℝ)..(1 / 6.18 : ℝ),
    buchstabFI (500 * (theta3 t (1 / 500) (1 / 500) - t)) / t

/-- Third term of (18), `main.tex:380`:
`+ 500 ∫_{1/500}^{1/6.18} ∫_{1/500}^{t₁}
f(500(ϑ₁(t₁,t₂,1/500) - t₁ - t₂))/(t₁ t₂) dt₂ dt₁`. -/
noncomputable def S2paperT2c : ℝ :=
  500 * ∫ t₁ in (1 / 500 : ℝ)..(1 / 6.18 : ℝ),
    ∫ t₂ in (1 / 500 : ℝ)..t₁,
      buchstabfi (500 * (theta3 t₁ t₂ (1 / 500) - t₁ - t₂)) / (t₁ * t₂)

/-- Fourth term of (18), `main.tex:381`:
`- ∫_{1/500}^{1/6.18} ∫_{1/500}^{t₁} ∫_{1/500}^{t₂}
F((ϑ₁(t₁,t₂,t₃) - t₁ - t₂ - t₃)/t₃)/(t₁ t₂ t₃²) dt₃ dt₂ dt₁`,
kept without the minus sign.  No factor `500` multiplies this term (`main.tex:381`). -/
noncomputable def S2paperT3c : ℝ :=
  ∫ t₁ in (1 / 500 : ℝ)..(1 / 6.18 : ℝ),
    ∫ t₂ in (1 / 500 : ℝ)..t₁,
      ∫ t₃ in (1 / 500 : ℝ)..t₂,
        buchstabFI ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) / (t₁ * t₂ * t₃ ^ 2)

/-- The bracket of (18) **exactly as printed** (`main.tex:379-381`):
`(2/e^γ)(T0 - T1 + T2 - T3)` with `F`, `f` normalized by `c = 2e^γ`. -/
noncomputable def S2paperBracketC : ℝ :=
  (2 / Real.exp Real.eulerMascheroniConstant) *
    (S2paperT0c - S2paperT1c + S2paperT2c - S2paperT3c)

/-! ### The four terms of (18) in `c = 1` units

Same integrals, with `buchstabF 1` / `buchstabf 1`; this is the form on which rational
interval bounds (`F₁(7) ≤ 280732/1000000`, …) are available. -/

/-- First term of (18) in `c = 1` units: `500 * f₁(500 * ϑ_{1/500})` (`main.tex:379`). -/
noncomputable def S2paperT0 : ℝ := 500 * buchstabfi1 (500 * thetaL21)

/-- Second term of (18) in `c = 1` units: `500 ∫_{1/500}^{1/6.18}
F₁(500(ϑ₁(t,1/500,1/500) - t))/t dt` (`main.tex:379`), without the minus sign. -/
noncomputable def S2paperT1 : ℝ :=
  500 * ∫ t in (1 / 500 : ℝ)..(1 / 6.18 : ℝ),
    buchstabFI1 (500 * (theta3 t (1 / 500) (1 / 500) - t)) / t

/-- Third term of (18) in `c = 1` units (`main.tex:380`):
`500 ∫_{1/500}^{1/6.18} ∫_{1/500}^{t₁}
f₁(500(ϑ₁(t₁,t₂,1/500) - t₁ - t₂))/(t₁ t₂) dt₂ dt₁`. -/
noncomputable def S2paperT2 : ℝ :=
  500 * ∫ t₁ in (1 / 500 : ℝ)..(1 / 6.18 : ℝ),
    ∫ t₂ in (1 / 500 : ℝ)..t₁,
      buchstabfi1 (500 * (theta3 t₁ t₂ (1 / 500) - t₁ - t₂)) / (t₁ * t₂)

/-- Fourth term of (18) in `c = 1` units (`main.tex:381`):
`∫_{1/500}^{1/6.18} ∫_{1/500}^{t₁} ∫_{1/500}^{t₂}
F₁((ϑ₁(t₁,t₂,t₃) - t₁ - t₂ - t₃)/t₃)/(t₁ t₂ t₃²) dt₃ dt₂ dt₁`, without the minus sign. -/
noncomputable def S2paperT3 : ℝ :=
  ∫ t₁ in (1 / 500 : ℝ)..(1 / 6.18 : ℝ),
    ∫ t₂ in (1 / 500 : ℝ)..t₁,
      ∫ t₃ in (1 / 500 : ℝ)..t₂,
        buchstabFI1 ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) / (t₁ * t₂ * t₃ ^ 2)

/-- The `c = 1` bracket `T0₁ - T1₁ + T2₁ - T3₁` (`main.tex:379-381` with `F₁`, `f₁`). -/
noncomputable def S2bracket1 : ℝ := S2paperT0 - S2paperT1 + S2paperT2 - S2paperT3

/-- The bracket of (18) as used from here on: `4 * S2bracket1`, i.e. the paper's
`(2/e^γ)(T0 - T1 + T2 - T3)` after the exact cancellation `(2/e^γ)·2e^γ = 4`
(`two_div_exp_mul_cBuchstab`).  The identity is proved in `S2paperBracketC_eq`. -/
noncomputable def S2paperBracket : ℝ := 4 * S2bracket1

/-- Definitional unfolding of `S2paperBracket`. -/
theorem S2paperBracket_eq : S2paperBracket = 4 * S2bracket1 := rfl

/-- Pull the constant `c` out of an interval integral: if `f = c · g` pointwise then
`∫ f = c ∫ g`. -/
theorem integral_scale {a b : ℝ} {f g : ℝ → ℝ}
    (h : ∀ x, f x = BuchstabSwitching.cBuchstab * g x) :
    (∫ x in a..b, f x) = BuchstabSwitching.cBuchstab * ∫ x in a..b, g x := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun x _ => h x)

/-- Termwise scaling: `T0c = c · T0₁`, `c = 2e^γ`. -/
theorem S2paperT0c_eq : S2paperT0c = BuchstabSwitching.cBuchstab * S2paperT0 := by
  unfold S2paperT0c S2paperT0
  rw [buchstabfi_eq_smul]
  ring

/-- Termwise scaling: `T1c = c · T1₁`, `c = 2e^γ`. -/
theorem S2paperT1c_eq : S2paperT1c = BuchstabSwitching.cBuchstab * S2paperT1 := by
  unfold S2paperT1c S2paperT1
  rw [integral_scale (f := fun t => buchstabFI (500 * (theta3 t (1 / 500) (1 / 500) - t)) / t)
    (g := fun t => buchstabFI1 (500 * (theta3 t (1 / 500) (1 / 500) - t)) / t)
    (fun t => by rw [buchstabFI_eq_smul]; ring)]
  ring

/-- Termwise scaling: `T2c = c · T2₁`, `c = 2e^γ`. -/
theorem S2paperT2c_eq : S2paperT2c = BuchstabSwitching.cBuchstab * S2paperT2 := by
  unfold S2paperT2c S2paperT2
  have h : ∀ t₁, (∫ t₂ in (1 / 500 : ℝ)..t₁,
        buchstabfi (500 * (theta3 t₁ t₂ (1 / 500) - t₁ - t₂)) / (t₁ * t₂))
      = BuchstabSwitching.cBuchstab * ∫ t₂ in (1 / 500 : ℝ)..t₁,
        buchstabfi1 (500 * (theta3 t₁ t₂ (1 / 500) - t₁ - t₂)) / (t₁ * t₂) :=
    fun t₁ => integral_scale (fun t₂ => by rw [buchstabfi_eq_smul]; ring)
  rw [integral_scale h]
  ring

/-- Termwise scaling: `T3c = c · T3₁`, `c = 2e^γ`. -/
theorem S2paperT3c_eq : S2paperT3c = BuchstabSwitching.cBuchstab * S2paperT3 := by
  unfold S2paperT3c S2paperT3
  have h2 : ∀ t₁ t₂, (∫ t₃ in (1 / 500 : ℝ)..t₂,
        buchstabFI ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) / (t₁ * t₂ * t₃ ^ 2))
      = BuchstabSwitching.cBuchstab * ∫ t₃ in (1 / 500 : ℝ)..t₂,
        buchstabFI1 ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) / (t₁ * t₂ * t₃ ^ 2) :=
    fun t₁ t₂ => integral_scale (fun t₃ => by rw [buchstabFI_eq_smul]; ring)
  have h1 : ∀ t₁, (∫ t₂ in (1 / 500 : ℝ)..t₁,
        ∫ t₃ in (1 / 500 : ℝ)..t₂,
          buchstabFI ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) / (t₁ * t₂ * t₃ ^ 2))
      = BuchstabSwitching.cBuchstab * ∫ t₂ in (1 / 500 : ℝ)..t₁,
        ∫ t₃ in (1 / 500 : ℝ)..t₂,
          buchstabFI1 ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) / (t₁ * t₂ * t₃ ^ 2) :=
    fun t₁ => integral_scale (fun t₂ => h2 t₁ t₂)
  rw [integral_scale h1]

/-- **The paper's bracket is our bracket**: the literal `main.tex:379-381` expression
`(2/e^γ)(T0 - T1 + T2 - T3)` with the `c = 2e^γ` pair equals `4 · (T0₁ - T1₁ + T2₁ - T3₁)`,
because `(2/e^γ) · 2e^γ = 4` exactly.  This is why `S2paperBracket` can be defined in
`c = 1` units without losing anything. -/
theorem S2paperBracketC_eq : S2paperBracketC = S2paperBracket := by
  unfold S2paperBracketC S2paperBracket S2bracket1
  rw [S2paperT0c_eq, S2paperT1c_eq, S2paperT2c_eq, S2paperT3c_eq]
  have h := two_div_exp_mul_cBuchstab
  calc (2 / Real.exp Real.eulerMascheroniConstant) *
        (BuchstabSwitching.cBuchstab * S2paperT0 - BuchstabSwitching.cBuchstab * S2paperT1
          + BuchstabSwitching.cBuchstab * S2paperT2 - BuchstabSwitching.cBuchstab * S2paperT3)
      = ((2 / Real.exp Real.eulerMascheroniConstant) * BuchstabSwitching.cBuchstab) *
          (S2paperT0 - S2paperT1 + S2paperT2 - S2paperT3) := by ring
    _ = 4 * (S2paperT0 - S2paperT1 + S2paperT2 - S2paperT3) := by rw [h]

/-- The right-hand side of (18), as a function of `N`: bracket times
`C(N) N/(log N)^2 = theta N`. -/
noncomputable def S2paperExpr (N : ℕ) : ℝ := S2paperBracket * theta N

/-- Structural equation: `S2paperExpr` is the bracket times `theta N`. -/
theorem S2paperExpr_eq (N : ℕ) :
    S2paperExpr N = 4 * (S2paperT0 - S2paperT1 + S2paperT2 - S2paperT3) * theta N := by
  unfold S2paperExpr S2paperBracket S2bracket1
  ring

/-! ### The chain: `S2of = S2expC`, then the two named inputs -/

/-- Paper (14) at the level of the interface: `S2of N = S2expC N`.  The first step is
`rfl` (`S2of`, `Interface.lean:165`, and `S2ofC`, `S1S2ExpansionCop.lean:213`, have the
same definitional body), the second is `S2ofC_eq_expansion`
(`S1S2ExpansionCop.lean:253`), i.e. `main.tex:367-369`. -/
theorem S2of_eq_S2expC (N : ℕ) (hN : 1 ≤ N) : S2of N = S2expC N := by
  have h : S2of N = S2ofC N := rfl
  rw [h, S2ofC_eq_expansion N hN]

/-- **Named input (sieve part of (18)).**  `main.tex:371`: "By Lemma l21, Iwaniec's
linear sieve method and arguments in [Lichtman], [Lichtman3] and [LRB1733] we have",
applied at the level `1/6.18`.  Eventual form, exactly like `S1PaperSieveLower`. -/
def S2PaperSieveLower : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop, S2paperExpr N ≤ S2expC N

/-- The sieve input at a single `N`, the form `S2of_ge_paper` consumes (the paper states
the sieve step per `N`; `S2PaperSieveLower` is the eventual form). -/
structure S2PaperSieveLowerAt (N : ℕ) : Prop where
  /-- The four-term expression of (18) is at most the sieve count `S2expC N`. -/
  expr_le : S2paperExpr N ≤ S2expC N

/-- **Named input: the numerical evaluation of the bracket of (18).**

`main.tex:383` says only "By numerical calculations"; `main.tex:389` concludes
`S₂ ≥ 6.533916 · C(N) N/(log N)^2`.  The numerical content of those two sentences is
exactly `4 · S2bracket1 ≥ 6533916/1000000`, i.e. `S2paperBracket ≥ 6533916/1000000`.

Status: **external input, not a theorem** — the same status as
`Li2026.L21SmallModulus.L21SmallInput` and as `S1NumericInput`.  The paper evaluates the
four integrals of (18) numerically; this development does not formalize interval
arithmetic for them, so the number is a hypothesis of the chain.  Offline evaluation
(delay-equation RK4, `lab/s2-paper-expr-numeric.py`) gives `S2bracket1 ≈ 1.646935` and
`S2paperBracket ≈ 6.587740`, about `8.2e-3` above the paper's `6.533916`; the margin and
the analytic bounds it can absorb are documented in `lab/s2-numeric-feasibility.md`.
The constant is the exact rational `6533916/1000000 = 6.533916`, never a float. -/
structure S2NumericInput : Prop where
  /-- The `c = 1` bracket of (18), scaled by `4`, is at least `6533916/1000000 = 6.533916`. -/
  bracket_ge : (6533916 / 1000000 : ℝ) ≤ 4 * S2bracket1

/-- **(18) at a single `N`**: the four-term expansion (proved, `S2of_eq_S2expC`), the
sieve step (`main.tex:371`, named input) and the numerical evaluation
(`main.tex:383/389`, named input) give `6.533916 · C(N) N/(log N)^2 ≤ S₂`.

With both unformalized ingredients exposed as hypotheses, the conclusion can be audited
against `main.tex:389` verbatim. -/
theorem S2of_ge_paper (hNum : S2NumericInput) {N : ℕ}
    (hSieveN : S2paperExpr N ≤ S2expC N) (hN : 1 ≤ N) :
    (6533916 / 1000000 : ℝ) * theta N ≤ S2of N := by
  have h1 : (6533916 / 1000000 : ℝ) * theta N ≤ S2paperExpr N := by
    unfold S2paperExpr S2paperBracket
    exact mul_le_mul_of_nonneg_right hNum.bracket_ge (theta_nonneg N)
  have h2 : S2of N = S2expC N := S2of_eq_S2expC N hN
  calc (6533916 / 1000000 : ℝ) * theta N ≤ S2paperExpr N := h1
    _ ≤ S2expC N := hSieveN
    _ = S2of N := h2.symm

/-- **(18)**, assembled: the four-term expansion (proved) plus the two named inputs give
the paper's `S₂` lower bound in the eventual form used by the chain
(`S2UpperChain.S2LowerBoundEv`). -/
theorem S2LowerBoundEv_of_paper
    (hSieve : S2PaperSieveLower) (hNum : S2NumericInput) : S2LowerBoundEv := by
  rw [S2LowerBoundEv]
  filter_upwards [hSieve, eventually_ge_atTop 1] with N h1 hN
  exact S2of_ge_paper hNum h1 hN

end Li2026
