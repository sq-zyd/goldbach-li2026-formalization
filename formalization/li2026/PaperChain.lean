/-
# `LiInputs`，但 `S₁`/`S₂` 两项换成论文自己的两句输入

## 做了什么

`MainChain.LiInputs`（`MainChain.lean:82`）把论文 §4 的十五条估计全部当字段，其中
`S1_ge`/`S2_ge` 是成品（`main.tex:385`/`:389` 的常数已经进去了）。本文件把这两项**拆开**成
论文实际写下的更小的输入，其余十三项原样透传：

| 字段 | 论文出处 | 拆成什么 |
|---|---|---|
| `S1_ge` | `main.tex:385` | `S1PaperSieveLower`（`main.tex:371` 的筛法步，内含 `l21`）+ `S1NumericInput`（`main.tex:383` 那句 "By numerical calculations"） |
| `S2_ge` | `main.tex:389` | `S2PaperInput18`（`main.tex:379-381` 的 (18) 本身，即筛法步） |

S₂ 的**数值部分**已经不必作为输入：`S2PaperExpr.s2Constant_at_level` 证明 (18) 的右端在
`s = (19101/32000)·(309/50)` 处 `≥ 6533916/1000000`，所以 (18) 一旦成立，`S2_ge` 就成立。
S₁ 的数值部分仍然是一个输入（`S1NumericInput`），因为它的四项嵌套积分在 `F/f` 的宗数
`∈ [228, 250]` 处需要 `1e-6` 级的单侧界，本仓库没有做区间算术（见 `lab/s1-numeric-feasibility.md`）。

## 为什么值得做

拆开之后，每个字段都能在 `main.tex` 里指到**一句话或一个式子**，而且各项的来源互不重叠：
`l21` 只在 `S1PaperSieveLower`/`S2PaperInput18` 里出现（水平都是 `19101/32000`），不在别处。
这样一来，"哪些是论文的引用、哪些是我们的证明"在类型层面就分得清。

## 硬事实

- `S1of_eq_S1expC`（`S1PaperExpr.lean:245`）：四项展开是**精确等式**，不是估计。
- `S2of_eq_S2expC`（`S2PaperExpr.lean:165`）：同上。
- `S1LowerBoundEv_of_numeric`（`S1PaperExpr.lean:321`）、`S2LowerBoundEv_of_exact`
  （`S2PaperExpr.lean:225`）：两项估计的成品形式。
-/

import Conjectures.Goldbach.Li2026.MainChain
import Conjectures.Goldbach.Li2026.S1PaperExpr
import Conjectures.Goldbach.Li2026.S2PaperExpr

namespace Li2026

open Filter

/-- **论文 (18) 本身**，`main.tex:379-381`：`S₂` 不低于 (18) 的四项式。

原文（`main.tex:371` 一句涵盖 (17) 与 (18)）：*"By Lemma l21, Iwaniec's linear sieve method
and arguments in [Lichtman], [Lichtman3] and [LRB1733] we have"* — 随后给出 (17)、(18)。

与 `S1PaperSieveLower`（`S1PaperExpr.lean:252`）同构，只换了端点是 `S2expC`。
**具名输入，不证**：它的分布内容就是 `l21`。 -/
def S2PaperInput18 : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop, (6533916 / 1000000 : ℝ) * theta N ≤ S2expC N

/-- `LiInputs` 的"论文输入版"：十五条估计里，第一条与第二条换成论文自己的句子，
其余十三条原样保留（它们同样是论文 §4 的估计，本仓库只有 §4 之前的部分）。 -/
structure PaperInputs (S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 : ℕ → ℝ) : Prop where
  /-- `main.tex:371`（筛法步，内含 `l21` 与 Iwaniec 线性筛）：(17) 的右端不超过 `S1expC`。 -/
  S1_sieve : S1PaperSieveLower
  /-- `main.tex:383` "By numerical calculations"：`(17)` 的括号 `≥ 12.902021`。 -/
  S1_num : S1NumericInput
  /-- `main.tex:379-381`：`(18)` 本身。 -/
  S2_sieve : S2PaperInput18
  /-- `(16) S₃ ≤ 10.436523 · C(N)N/(log N)²` —— `main.tex:405`。与 `LiInputs.S3_le` 同形。 -/
  S3_le : ∀ᶠ N : ℕ in atTop, Even N → S3winC N ≤ (10.436523 : ℝ) * theta N
  /-- `(19) S₄ ≤ 3.311305 · C(N)N/(log N)²` —— `main.tex:485`。 -/
  S4_le : ∀ᶠ N : ℕ in atTop, Even N → S4 N ≤ (3311305 / 1000000) * theta N
  /-- `(20) S₅ ≤ 0.272301 · C(N)N/(log N)²` —— `main.tex:488`。 -/
  S5_le : ∀ᶠ N : ℕ in atTop, Even N → S5 N ≤ (272301 / 1000000) * theta N
  /-- `(22) S₆ ≤ 5.259433 · C(N)N/(log N)²` —— `main.tex:498`。 -/
  S6_le : ∀ᶠ N : ℕ in atTop, Even N → S6 N ≤ (5259433 / 1000000) * theta N
  /-- `(21) S₇ ≤ 2.659313 · C(N)N/(log N)²` —— `main.tex:492`。 -/
  S7_le : ∀ᶠ N : ℕ in atTop, Even N → S7 N ≤ (2659313 / 1000000) * theta N
  /-- `(23) S₈ ≥ 2.421452 · C(N)N/(log N)²` —— `main.tex:505`。 -/
  S8_ge : ∀ᶠ N : ℕ in atTop, Even N → (2421452 / 1000000) * theta N ≤ S8 N
  /-- `(24) S₉ ≥ 1.382532 · C(N)N/(log N)²` —— `main.tex:509`。 -/
  S9_ge : ∀ᶠ N : ℕ in atTop, Even N → (1382532 / 1000000) * theta N ≤ S9 N
  /-- `(25) S₁₀ ≥ 0.960457 · C(N)N/(log N)²` —— `main.tex:512`。 -/
  S10_ge : ∀ᶠ N : ℕ in atTop, Even N → (960457 / 1000000) * theta N ≤ S10 N
  /-- `(28) S₁₁ ≤ 1.30656 · C(N)N/(log N)²` —— `main.tex:536`。 -/
  S11_le : ∀ᶠ N : ℕ in atTop, Even N → S11 N ≤ (4083 / 3125) * theta N
  /-- `(30) S₁₂ ≤ 3.912436 · C(N)N/(log N)²` —— `main.tex:548`。 -/
  S12_le : ∀ᶠ N : ℕ in atTop, Even N → S12 N ≤ (3912436 / 1000000) * theta N
  /-- `(31) S₁₃ ≤ 2.835087 · C(N)N/(log N)²` —— `main.tex:550`。 -/
  S13_le : ∀ᶠ N : ℕ in atTop, Even N → S13 N ≤ (2835087 / 1000000) * theta N
  /-- `(33) S₁₄ ≤ 0.193502 · C(N)N/(log N)²` —— `main.tex:563`。 -/
  S14_le : ∀ᶠ N : ℕ in atTop, Even N → S14 N ≤ (193502 / 1000000) * theta N
  /-- `(34) S₁₅ ≤ 0.183611 · C(N)N/(log N)²` —— `main.tex:570`。 -/
  S15_le : ∀ᶠ N : ℕ in atTop, Even N → S15 N ≤ (183611 / 1000000) * theta N
  /-- 引理 `l31` 的组合（`main.tex:291-312`，用于 `main.tex:575-576`）。 -/
  comb : ∀ᶠ N : ℕ in atTop, Even N →
    3 * S1of N + S2of N + S8 N + S9 N + S10 N
        - (2 * S3winC N + S4 N + S5 N + S6 N + S7 N + 2 * S11 N + S12 N + S13 N
            + S14 N + S15 N) ≤ 4 * (D12 N : ℝ)

/-- **装配**：论文输入版 ⇒ `LiInputs`。`S₁`/`S₂` 两项由各自的成品定理给出
（`S1LowerBoundEv_of_numeric`、`S2LowerBoundEv_of_exact`），其余字段原样透传。

注意这里**没有**额外假设：`Eventually.mono` 只是把 `∀ᶠ N, P N` 变成 `∀ᶠ N, Even N → P N`。 -/
theorem liInputs_of_paper {S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 : ℕ → ℝ}
    (h : PaperInputs S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15) :
    LiInputs S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 where
  S1_ge := (S1LowerBoundEv_of_numeric h.S1_num h.S1_sieve).mono
    (fun _ hN _ => hN)
  S2_ge := (S2LowerBoundEv_of_exact h.S2_sieve).mono
    (fun _ hN _ => hN)
  S3_le := h.S3_le
  S4_le := h.S4_le
  S5_le := h.S5_le
  S6_le := h.S6_le
  S7_le := h.S7_le
  S8_ge := h.S8_ge
  S9_ge := h.S9_ge
  S10_ge := h.S10_ge
  S11_le := h.S11_le
  S12_le := h.S12_le
  S13_le := h.S13_le
  S14_le := h.S14_le
  S15_le := h.S15_le
  comb := h.comb

/-- **论文 §4 的十五条估计（`S₁`/`S₂` 用论文自己的两句输入）⇒ `paperThmHonest`**。 -/
theorem paperThmHonest_of_paper {S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 : ℕ → ℝ}
    (h : PaperInputs S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15) : paperThmHonest :=
  paperThmHonest_of_inputs (liInputs_of_paper h)

/-- **顶层**：论文输入版 ⇒ 平台冻结命题。 -/
theorem frozen_of_paper {S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 : ℕ → ℝ}
    (h : PaperInputs S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15) : Frozen :=
  frozen_of_inputs (liInputs_of_paper h)

end Li2026

#print axioms Li2026.liInputs_of_paper
#print axioms Li2026.frozen_of_paper
