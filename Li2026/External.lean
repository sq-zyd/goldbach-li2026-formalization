import Mathlib.Tactic
import Conjectures.Goldbach.Li2026.Assembly
import Conjectures.Goldbach.Li2026.Interface

/-!
# Li 2026 §4: the external-input interfaces for Theorem 1.1

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins
II*, `main.tex` §4 lines 343-581.

Theorem 1.1's proof splits into

* *external* mathematical inputs — the distribution-level theorems `l21`, `l22`
  (Lichtman, `main.tex` 167-219) combined with the Iwaniec linear sieve / Buchstab
  estimates, which produce the fifteen one-sided numerical bounds of §4;
* *internal* arithmetic — combining those fifteen bounds through Lemma `l31`
  (Wu 2008, Lemma 2.2) and reading off `D₁,₂(N) ≥ 1.9728 · C(N)N/(log N)²`.

This file is the interface between the two. Each external input is a *named*
proposition with the paper's exact constant and line reference; it enters as an
explicit argument (never as an axiom), so the final wrapper has no hidden
assumptions. `Assembly.lean` already machine-checks the internal part; here it is
packaged so that a single `Thm11Inputs` value yields the paper's conclusion.

The numbers are the paper's finite decimals written as exact integer fractions.
This file: no `sorry`, no axioms.
-/

namespace Li2026

/-- A generic lower-bound block: `S ≥ κ · c`. Used for `S₁, S₂, S₈, S₉, S₁₀`. -/
structure BlockLower (S c κ : ℝ) : Prop where
  /-- `κ · c ≤ S` -/
  ge : κ * c ≤ S

/-- A generic upper-bound block: `S ≤ κ · c`. Used for `S₃, …, S₇, S₁₁, …, S₁₅`. -/
structure BlockUpper (S c κ : ℝ) : Prop where
  /-- `S ≤ κ · c` -/
  le : S ≤ κ * c

/-! ## The two bounds the paper works hardest for

`S₁` and `S₂` are the positive terms whose size drives Theorem 1.1. They are
≥ `12.902021c` and ≥ `6.533916c` by `l21`/`l22` plus the linear sieve: Lichtman's
distribution level `ϑ₁(·)` (never below `7/32`, up to `19101/32000`) makes the
sieve's main term large enough. Formalising those inputs means formalising
Lichtman's theorems, which is outside this project; the interface below records
exactly the numeric consequence that §4 uses. -/

/-- External input 1 (`main.tex` 549, `l21` + Iwaniec's linear sieve):
`S₁ ≥ 12.902021 · c`. -/
structure S1Hyp (S1 c : ℝ) : Prop where
  bound : (12902021 / 1000000) * c ≤ S1

/-- External input 2 (`main.tex` 549, `l22`): `S₂ ≥ 6.533916 · c`. -/
structure S2Hyp (S2 c : ℝ) : Prop where
  bound : (6533916 / 1000000) * c ≤ S2

/-- `S1Hyp` gives the generic block interface. -/
theorem BlockLower.of_S1Hyp {S1 c : ℝ} (h : S1Hyp S1 c) :
    BlockLower S1 c (12902021 / 1000000) := ⟨h.bound⟩

/-- `S2Hyp` gives the generic block interface. -/
theorem BlockLower.of_S2Hyp {S2 c : ℝ} (h : S2Hyp S2 c) :
    BlockLower S2 c (6533916 / 1000000) := ⟨h.bound⟩

/-! ## The full input bundle for Theorem 1.1 -/

/-- All inputs of the §4 computation for Theorem 1.1:

* the fifteen one-sided bounds (paper lines 549-571; `S₁`, `S₂` are the `S1Hyp`,
  `S2Hyp` inputs, the other thirteen are the printed numeric evaluations of
  §4's integrals);
* the linear combination supplied by Lemma `l31` (line 573);
* `0 ≤ c` (so that `c` may stand for `C(N)N/(log N)²`).

Nothing else is assumed. -/
structure Thm11Inputs (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c : ℝ) :
    Prop where
  /-- `c ≥ 0` -/
  hc : 0 ≤ c
  /-- `S₁ ≥ 12.902021c` (`l21` + linear sieve) -/
  s1 : (12902021 / 1000000) * c ≤ S1
  /-- `S₂ ≥ 6.533916c` (`l22`) -/
  s2 : (6533916 / 1000000) * c ≤ S2
  /-- `S₃ ≤ 10.436523c` -/
  s3 : S3 ≤ (10436523 / 1000000) * c
  /-- `S₄ ≤ 3.311305c` -/
  s4 : S4 ≤ (3311305 / 1000000) * c
  /-- `S₅ ≤ 0.272301c` -/
  s5 : S5 ≤ (272301 / 1000000) * c
  /-- `S₆ ≤ 5.259433c` -/
  s6 : S6 ≤ (5259433 / 1000000) * c
  /-- `S₇ ≤ 2.659313c` -/
  s7 : S7 ≤ (2659313 / 1000000) * c
  /-- `S₈ ≥ 2.421452c` -/
  s8 : (2421452 / 1000000) * c ≤ S8
  /-- `S₉ ≥ 1.382532c` -/
  s9 : (1382532 / 1000000) * c ≤ S9
  /-- `S₁₀ ≥ 0.960457c` -/
  s10 : (960457 / 1000000) * c ≤ S10
  /-- `S₁₁ ≤ 1.30656c` (from `G₁ < 6.06932`) -/
  s11 : S11 ≤ (4083 / 3125) * c
  /-- `S₁₂ ≤ 3.912436c` -/
  s12 : S12 ≤ (3912436 / 1000000) * c
  /-- `S₁₃ ≤ 2.835087c` -/
  s13 : S13 ≤ (2835087 / 1000000) * c
  /-- `S₁₄ ≤ 0.193502c` -/
  s14 : S14 ≤ (193502 / 1000000) * c
  /-- `S₁₅ ≤ 0.183611c` -/
  s15 : S15 ≤ (183611 / 1000000) * c
  /-- Lemma `l31` (line 573): the signed combination is at most `4D₁,₂(N)` -/
  comb : 3 * S1 + S2 + S8 + S9 + S10
      - (2 * S3 + S4 + S5 + S6 + S7 + 2 * S11 + S12 + S13 + S14 + S15) ≤ 4 * D12

/-- **The `l31` synthesis**: from the fifteen bounds and the combination,
`4 · D₁,₂(N) ≥ 7.8912 · c` (paper line 577). -/
theorem fourD_ge_of_inputs (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c : ℝ)
    (h : Thm11Inputs S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c) :
    (78912 / 10000) * c ≤ 4 * D12 :=
  assembly_four_D S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c h.hc h.s1 h.s2
    h.s3 h.s4 h.s5 h.s6 h.s7 h.s8 h.s9 h.s10 h.s11 h.s12 h.s13 h.s14 h.s15 h.comb

/-- **Theorem 1.1's conclusion**: `D₁,₂(N) ≥ 1.9728 · C(N)N/(log N)²`
(paper line 581). This is the endpoint of §4. -/
theorem D12_ge_of_inputs (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c : ℝ)
    (h : Thm11Inputs S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c) :
    (19728 / 10000) * c ≤ D12 :=
  assembly_D12 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c h.hc h.s1 h.s2
    h.s3 h.s4 h.s5 h.s6 h.s7 h.s8 h.s9 h.s10 h.s11 h.s12 h.s13 h.s14 h.s15 h.comb

/-- The same synthesis phrased with the `BlockLower`/`BlockUpper` interfaces:
the five lower blocks and ten upper blocks already determine the conclusion. -/
theorem D12_ge_of_blocks (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c : ℝ)
    (hc : 0 ≤ c)
    (b1 : BlockLower S1 c (12902021 / 1000000)) (b2 : BlockLower S2 c (6533916 / 1000000))
    (b3 : BlockUpper S3 c (10436523 / 1000000)) (b4 : BlockUpper S4 c (3311305 / 1000000))
    (b5 : BlockUpper S5 c (272301 / 1000000)) (b6 : BlockUpper S6 c (5259433 / 1000000))
    (b7 : BlockUpper S7 c (2659313 / 1000000)) (b8 : BlockLower S8 c (2421452 / 1000000))
    (b9 : BlockLower S9 c (1382532 / 1000000)) (b10 : BlockLower S10 c (960457 / 1000000))
    (b11 : BlockUpper S11 c (4083 / 3125)) (b12 : BlockUpper S12 c (3912436 / 1000000))
    (b13 : BlockUpper S13 c (2835087 / 1000000)) (b14 : BlockUpper S14 c (193502 / 1000000))
    (b15 : BlockUpper S15 c (183611 / 1000000))
    (comb : 3 * S1 + S2 + S8 + S9 + S10
      - (2 * S3 + S4 + S5 + S6 + S7 + 2 * S11 + S12 + S13 + S14 + S15) ≤ 4 * D12) :
    (19728 / 10000) * c ≤ D12 :=
  assembly_D12 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c hc b1.ge b2.ge b3.le
    b4.le b5.le b6.le b7.le b8.ge b9.ge b10.ge b11.le b12.le b13.le b14.le b15.le comb

/-- Assembling `Thm11Inputs` from the two named external inputs and the thirteen
numeric evaluations: the shape a `Main.lean` wrapper will consume. -/
theorem Thm11Inputs.of_parts (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c : ℝ)
    (h1 : S1Hyp S1 c) (h2 : S2Hyp S2 c)
    (hc : 0 ≤ c)
    (s3 : S3 ≤ (10436523 / 1000000) * c) (s4 : S4 ≤ (3311305 / 1000000) * c)
    (s5 : S5 ≤ (272301 / 1000000) * c) (s6 : S6 ≤ (5259433 / 1000000) * c)
    (s7 : S7 ≤ (2659313 / 1000000) * c) (s8 : (2421452 / 1000000) * c ≤ S8)
    (s9 : (1382532 / 1000000) * c ≤ S9) (s10 : (960457 / 1000000) * c ≤ S10)
    (s11 : S11 ≤ (4083 / 3125) * c) (s12 : S12 ≤ (3912436 / 1000000) * c)
    (s13 : S13 ≤ (2835087 / 1000000) * c) (s14 : S14 ≤ (193502 / 1000000) * c)
    (s15 : S15 ≤ (183611 / 1000000) * c)
    (comb : 3 * S1 + S2 + S8 + S9 + S10
      - (2 * S3 + S4 + S5 + S6 + S7 + 2 * S11 + S12 + S13 + S14 + S15) ≤ 4 * D12) :
    Thm11Inputs S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c :=
  ⟨hc, h1.bound, h2.bound, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, comb⟩

/-- The `Interface.lean` structures imply `Thm11Inputs`: the fifteen
`NumericEvaluations` of §4 (`main.tex:360-570`) together with the single
inequality `L31Combination` of Lemma `l31` (`main.tex:291-312`, used at
`main.tex:573-576`) are exactly the `Thm11Inputs` fields.  The only extra
hypothesis is `0 ≤ c` for the normalising factor `c = C(N)N/(log N)²`. -/
theorem Thm11Inputs.of_interface
    (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c : ℝ)
    (h : NumericEvaluations S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 c)
    (hf : L31Combination S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12)
    (hc : 0 ≤ c) : Thm11Inputs S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c :=
  ⟨hc, h.S1_ge, h.S2_ge, h.S3_le, h.S4_le, h.S5_le, h.S6_le, h.S7_le, h.S8_ge, h.S9_ge,
    h.S10_ge, h.S11_le, h.S12_le, h.S13_le, h.S14_le, h.S15_le, hf.combo⟩

/-- The conclusion `D₁,₂(N) ≥ 1.9728 · C(N)N/(log N)²` from the `Interface.lean`
structures (`main.tex:577-581`). -/
theorem D12_ge_of_interface
    (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c : ℝ)
    (h : NumericEvaluations S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 c)
    (hf : L31Combination S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12)
    (hc : 0 ≤ c) : (19728 / 10000) * c ≤ D12 :=
  D12_ge_of_inputs S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c
    (Thm11Inputs.of_interface S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c
      h hf hc)

/-- The sharper form `4 · D₁,₂(N) ≥ 7.8912 · C(N)N/(log N)²` from the
`Interface.lean` structures (`main.tex:577`). -/
theorem fourD_ge_of_interface
    (S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c : ℝ)
    (h : NumericEvaluations S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 c)
    (hf : L31Combination S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12)
    (hc : 0 ≤ c) : (78912 / 10000) * c ≤ 4 * D12 :=
  fourD_ge_of_inputs S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c
    (Thm11Inputs.of_interface S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 D12 c
      h hf hc)

end Li2026
