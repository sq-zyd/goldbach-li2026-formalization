/-
# `MainChain`: 整条链只剩下什么

本文件把「论文 Thm 1.1 ⇒ 平台冻结命题」这条链上**所有还没证出来的输入**收成一个
`structure LiInputs`，并给出**唯一的顶层定理** `frozen_of_inputs`。

链的形状（全部已证，逐段）：

    冻结命题 `Frozen`
      ↑ `honest_implies_frozen`            -- `D12Bridge.lean:141`（吃掉 `D12 ≤ W + 1` 的 `+1`，
      │                                      用的正是 `theta_unbounded`）
    `paperThmHonest`                      -- `D12Bridge.lean:133`（论文 (1)/(3) 的诚实形式）
      ↑ `D12_ge_of_interface`              -- `External.lean:182`（`main.tex:577-581`）
    `NumericEvaluations` + `L31Combination` -- `Interface.lean:59/105`（纯线性算术）
      ↑ 本文件的 `LiInputs`                 -- 十五个 §4 估计 + 引理 l31，全部按偶 N 陈述

也就是说：**只剩 `LiInputs` 这十六个字段**，其余（`l31_regrouping`、`combination_value`、
`four_D_ge`、`D12 ≤ W+1`、`theta → ∞`）都已在仓库里机检过。

## 口径（关键，别混）

记 `C(N) = ∏_{p | N, p > 2} (p−1)/(p−2)`。论文 `main.tex:106` 的 `C(N)` 是
`C₂ · ∏(p−1)/(p−2)`，其中 `C₂ = ∏_{p>2}(1 − 1/(p−1)²) = ChenCore.twinConst = 0.6601618…`；
而本仓库的 `theta N` 正是 `C(N)·N/(log N)²`（`Li2026PaperImpliesFrozen.lean:49`），
`chenC N`（`S3BoundExpr.lean:31`）只是那个 **局部乘积** `∏(p−1)/(p−2)`，**不含** `C₂`。
所以

    theta N = ChenCore.twinConst * chenC N * N / (log N)²        （`theta_eq_twinConst_mul_chenC`）

十五个估计全部按 `theta` 口径写（论文的 `C(N)N/(log N)²`），S₁、S₂、S₃ 直接落到仓库里
已有的定义 `S1of`、`S2of`、`S3winC` 上；S₄ … S₁₅ 本仓库没有定义（论文 §4 各自的展开式
没有编码），只能作为抽象函数族 `ℕ → ℝ` 挂在结构参数上。

## 一处已修的缺口（S₃ 的归一化因子）——记下来，别重犯

`S3NumericBridge.s3_le_constant` 现在证的是

    S3winC N ≤ 10.436523 · theta N      （= 论文口径 `10.436523 · C(N)N/(log N)²`）

**早期版本漏掉了 `C(N)` 里的 `C₂` 因子**：`S3BoundExpr` 曾用 `chenC N = ∏(p−1)/(p−2)`
（只是局部乘积）当 `C(N)`，于是 `S3bound` 比论文口径**高估** `1/C₂ ≈ 1.5146` 倍，
`s3_le_constant` 只能给出 `S3winC N ≤ (10.436523/twinConst)·theta N`。
这不是"口径可以挑"，是转写时掉了一个因子。现已修：`S3BoundExpr` 新增
`CN N := ChenCore.twinConst * chenC N`，`S3bound` 用 `CN N`；`s3_le_constant` 的签名与
`LiInputs.S3_le` **逐字相同**。`theta_eq_twinConst_mul_chenC` 保留（纯恒等式，仍可用于 `rw`）。
-/
import Conjectures.Goldbach.Li2026.External
import Conjectures.Goldbach.Li2026.D12Bridge
import Conjectures.Goldbach.Li2026.S3NumericBridge

namespace Li2026

open Filter
open scoped BigOperators

/-- `theta N` 用 `chenC` 写出：`C(N) = C₂ · ∏(p−1)/(p−2)`，`C₂ = ChenCore.twinConst`。 -/
theorem theta_eq_twinConst_mul_chenC (N : ℕ) :
    theta N = ChenCore.twinConst * chenC N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  unfold theta chenC
  ring

/-- `theta N` 用 `CN` 写出（`CN N = C₂·chenC N`）：`theta N = CN N · N/(log N)²`。 -/
theorem theta_eq_CN_mul (N : ℕ) :
    theta N = CN N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  unfold theta CN chenC
  ring

/-- 我们实际证到的 S₃ 上界，**就是论文口径**（`C₂` 已补进 `S3bound`）：
    与 `LiInputs.S3_le` 逐字一致。 -/
theorem s3_bound_in_theta_units {N : ℕ} {D : IwaniecSieveData}
    (hcert : S3Certificate N D) (hN : 1 ≤ N) :
    S3winC N ≤ (10.436523 : ℝ) * theta N :=
  s3_le_constant hcert hN

/-- **整条链剩下的全部输入**（十六个字段，一个不漏）。

每个字段都是「对充分大的**偶** `N`」的陈述，按论文的 `theta` 口径（`= C(N)N/(log N)²`）写。
`S₁, S₂, S₃` 落到仓库里已有的定义上；`S₄ … S₁₅` 没有定义，作为参数给出。

**只对偶 `N` 陈述**：论文的计数是 Goldbach 型表示 `N = p + 2q`；对奇 `N` 这些表示远少于
`theta N` 的量级，所声称的下界是假的，所以每个字段都带 `Even N →`。 -/
structure LiInputs (S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 : ℕ → ℝ) : Prop where
  /-- `(13) S₁ ≥ 12.902021 · C(N)N/(log N)²` —— `main.tex:385`。
  落点：`Interface.lean:161` 的 `S1of`（论文 `S(𝒜;𝒫(N),N^{1/11.49})` 的计数，筛集 `𝒫(N)`）。
  完成度：`S1of` 的定义级恒等式已证（`S1of_eq_siftedCop_card`），估计本身未证；
  `S1S2ExpansionCop.lean` 给了精确的 Buchstab 展开（`S1ofC_eq_expansion`），等价改写用。 -/
  S1_ge : ∀ᶠ N : ℕ in atTop, Even N → (12902021 / 1000000) * theta N ≤ S1of N
  /-- `(14) S₂ ≥ 6.533916 · C(N)N/(log N)²` —— `main.tex:389`。
  落点：`Interface.lean:165` 的 `S2of`（`S(𝒜;𝒫(N),N^{1/6.18})`）。估计未证。 -/
  S2_ge : ∀ᶠ N : ℕ in atTop, Even N → (6533916 / 1000000) * theta N ≤ S2of N
  /-- `(16) S₃ ≤ 10.436523 · C(N)N/(log N)²` —— `main.tex:405`（显示块 `main.tex:399-406`，
  `k = 12.3` 见 `main.tex:407`）。
  落点：`S3ExpansionCop.lean:266` 的 `S3winC`（窗口 `N^{1/11.49} ≤ p < N^{25/128}` 的 (15) 左端）。
  完成度：展开式已证（`S3winC_eq_expansion`）；`B3` 线（`B3Interface`/`B3Sieve`/`LinkPremises`/
  `Numeric`）把筛计数压到 `S3Certificate` 的两条；归一化因子 `C₂` **已修正**
  （`S3BoundExpr.CN`，2026-12-12），`s3_le_constant` 与这里的形状**逐字一致**。 -/
  S3_le : ∀ᶠ N : ℕ in atTop, Even N → S3winC N ≤ (10.436523 : ℝ) * theta N
  /-- `(19) S₄ ≤ 3.311305 · C(N)N/(log N)²` —— `main.tex:485`（显示块 `main.tex:481-493`）。
  本仓库无 `S₄` 的定义（论文的展开式未编码），抽象给出。 -/
  S4_le : ∀ᶠ N : ℕ in atTop, Even N → S4 N ≤ (3311305 / 1000000) * theta N
  /-- `(20) S₅ ≤ 0.272301 · C(N)N/(log N)²` —— `main.tex:488`。无定义。 -/
  S5_le : ∀ᶠ N : ℕ in atTop, Even N → S5 N ≤ (272301 / 1000000) * theta N
  /-- `(22) S₆ ≤ 5.259433 · C(N)N/(log N)²` —— `main.tex:498`（显示块 `main.tex:496-499`）。无定义。 -/
  S6_le : ∀ᶠ N : ℕ in atTop, Even N → S6 N ≤ (5259433 / 1000000) * theta N
  /-- `(21) S₇ ≤ 2.659313 · C(N)N/(log N)²` —— `main.tex:492`（显示块 `main.tex:489-492`）。无定义。 -/
  S7_le : ∀ᶠ N : ℕ in atTop, Even N → S7 N ≤ (2659313 / 1000000) * theta N
  /-- `(23) S₈ ≥ 2.421452 · C(N)N/(log N)²` —— `main.tex:505`（显示块 `main.tex:502-513`）。无定义。 -/
  S8_ge : ∀ᶠ N : ℕ in atTop, Even N → (2421452 / 1000000) * theta N ≤ S8 N
  /-- `(24) S₉ ≥ 1.382532 · C(N)N/(log N)²` —— `main.tex:509`。无定义。 -/
  S9_ge : ∀ᶠ N : ℕ in atTop, Even N → (1382532 / 1000000) * theta N ≤ S9 N
  /-- `(25) S₁₀ ≥ 0.960457 · C(N)N/(log N)²` —— `main.tex:512`。无定义。 -/
  S10_ge : ∀ᶠ N : ℕ in atTop, Even N → (960457 / 1000000) * theta N ≤ S10 N
  /-- `(28) S₁₁ ≤ 1.30656 · C(N)N/(log N)²` —— `main.tex:536`（显示块 `main.tex:531-537`）。
  落点：`Switching.lean` 的 `S11sumC` / `S11sumC_eq_card_APrime`（左端的定义与切换恒等式已证），
  上界未证。 -/
  S11_le : ∀ᶠ N : ℕ in atTop, Even N → S11 N ≤ (4083 / 3125) * theta N
  /-- `(30) S₁₂ ≤ 3.912436 · C(N)N/(log N)²` —— `main.tex:548`（显示块 `main.tex:546-551`）。无定义。 -/
  S12_le : ∀ᶠ N : ℕ in atTop, Even N → S12 N ≤ (3912436 / 1000000) * theta N
  /-- `(31) S₁₃ ≤ 2.835087 · C(N)N/(log N)²` —— `main.tex:550`（同一显示块）。无定义。 -/
  S13_le : ∀ᶠ N : ℕ in atTop, Even N → S13 N ≤ (2835087 / 1000000) * theta N
  /-- `(33) S₁₄ ≤ 0.193502 · C(N)N/(log N)²` —— `main.tex:563`（显示块 `main.tex:559-564`）。无定义。 -/
  S14_le : ∀ᶠ N : ℕ in atTop, Even N → S14 N ≤ (193502 / 1000000) * theta N
  /-- `(34) S₁₅ ≤ 0.183611 · C(N)N/(log N)²` —— `main.tex:570`（显示块 `main.tex:566-571`）。无定义。 -/
  S15_le : ∀ᶠ N : ℕ in atTop, Even N → S15 N ≤ (183611 / 1000000) * theta N
  /-- 引理 `l31` 的最终组合（`main.tex:291-312`，在 `main.tex:575-576` 使用）：

  `3S₁ + S₂ + S₈ + S₉ + S₁₀ − (2S₃ + S₄ + S₅ + S₆ + S₇ + 2S₁₁ + S₁₂ + S₁₃ + S₁₄ + S₁₅) ≤ 4D₁,₂(N)`。

  落点：`Thresholds.l31_regrouping` 只验证了「论文印出的系数 +3,+1,−2,−1,…,−1 与该分组一致」，
  即纯算术；**把十四个筛和合并成 `D₁,₂` 的组合不等式本身未证**（这是 l31 的实质）。 -/
  comb : ∀ᶠ N : ℕ in atTop, Even N →
    3 * S1of N + S2of N + S8 N + S9 N + S10 N
        - (2 * S3winC N + S4 N + S5 N + S6 N + S7 N + 2 * S11 N + S12 N + S13 N
            + S14 N + S15 N) ≤ 4 * (D12 N : ℝ)

/-- **从 `LiInputs` 到 `paperThmHonest`**：逐 N 用 `External.D12_ge_of_interface`
（`main.tex:577-581` 的合成），纯组装，不引入任何新假设。 -/
theorem paperThmHonest_of_inputs {S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 : ℕ → ℝ}
    (h : LiInputs S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15) : paperThmHonest := by
  unfold paperThmHonest
  filter_upwards [h.S1_ge, h.S2_ge, h.S3_le, h.S4_le, h.S5_le, h.S6_le, h.S7_le, h.S8_ge,
    h.S9_ge, h.S10_ge, h.S11_le, h.S12_le, h.S13_le, h.S14_le, h.S15_le, h.comb]
    with N h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hcomb
  intro hEven
  have hc : (0 : ℝ) ≤ theta N := theta_nonneg N
  -- `NumericEvaluations` 里 `S3` 那一项写的是 `10436523/1000000`，与 `S3_le` 的十进制字面量
  -- `10.436523` 只差 `norm_num`；这里做一次等价切换，不新增任何假设。
  have h3' : S3winC N ≤ (10436523 / 1000000 : ℝ) * theta N := by
    have heq : (10.436523 : ℝ) = 10436523 / 1000000 := by norm_num
    rw [← heq]
    exact h3 hEven
  have hD := D12_ge_of_interface (S1of N) (S2of N) (S3winC N) (S4 N) (S5 N) (S6 N) (S7 N)
      (S8 N) (S9 N) (S10 N) (S11 N) (S12 N) (S13 N) (S14 N) (S15 N) ((D12 N : ℝ)) (theta N)
      ⟨h1 hEven, h2 hEven, h3', h4 hEven, h5 hEven, h6 hEven, h7 hEven, h8 hEven, h9 hEven,
        h10 hEven, h11 hEven, h12 hEven, h13 hEven, h14 hEven, h15 hEven⟩
      ⟨hcomb hEven⟩ hc
  exact hD

/-- **顶层定理**：论文 §4 的十五个估计 + `l31` ⇒ 平台冻结命题。

`Frozen` 自己量化 `ε`（`∀ ε > 0, …`），`LiInputs` 与 `ε` 无关，所以这里不需要 `ε` 参数：
`ε` 的损失由 `honest_implies_frozen` 用 `theta → +∞` 吸收。 -/
theorem frozen_of_inputs {S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 : ℕ → ℝ}
    (h : LiInputs S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15) : Frozen :=
  honest_implies_frozen (paperThmHonest_of_inputs h)

/-!
## 字段总表（纯注释，供人读）

| 字段 | 论文行号 | 数学内容 | 我们的完成度 | 卡在哪 |
|---|---|---|---|---|
| `S1_ge` | `main.tex:385` | `S₁ ≥ 12.902021·C(N)N/log²N` | 定义落 `S1of`；展开式 `S1ofC_eq_expansion` 已证；估计未证 | 分布水平 `> 1/2` 的 AP 素数下界 + 线性筛下界（M2） |
| `S2_ge` | `main.tex:389` | `S₂ ≥ 6.533916·C(N)N/log²N` | 同上（`S2of`、`S2ofC_eq_expansion`） | 同 `S1_ge`（M2） |
| `S3_le` | `main.tex:405` | `S₃ ≤ 10.436523·C(N)N/log²N` | 定义 `S3winC`、展开式已证；`B3` 降到 `S3Certificate` | 二维线性筛上界（M1）+ **归一化缺 `twinConst`** |
| `S4_le` | `main.tex:485` | `S₄ ≤ 3.311305·…` | 无定义 | 论文 §4 的展开式未编码 |
| `S5_le` | `main.tex:488` | `S₅ ≤ 0.272301·…` | 无定义 | 同上 |
| `S6_le` | `main.tex:498` | `S₆ ≤ 5.259433·…` | 无定义 | 同上 |
| `S7_le` | `main.tex:492` | `S₇ ≤ 2.659313·…` | 无定义 | 同上 |
| `S8_ge` | `main.tex:505` | `S₈ ≥ 2.421452·…` | 无定义 | 同上 |
| `S9_ge` | `main.tex:509` | `S₉ ≥ 1.382532·…` | 无定义 | 同上 |
| `S10_ge` | `main.tex:512` | `S₁₀ ≥ 0.960457·…` | 无定义 | 同上 |
| `S11_le` | `main.tex:536` | `S₁₁ ≤ 1.30656·…` | `S11sumC` + 切换恒等式 `S11sumC_eq_card_APrime` 已证 | 上界（switching 后的 Buchstab 四段）未证 |
| `S12_le` | `main.tex:548` | `S₁₂ ≤ 3.912436·…` | 无定义 | 论文 §4 未编码 |
| `S13_le` | `main.tex:550` | `S₁₃ ≤ 2.835087·…` | 无定义 | 同上 |
| `S14_le` | `main.tex:563` | `S₁₄ ≤ 0.193502·…` | 无定义 | 同上 |
| `S15_le` | `main.tex:570` | `S₁₅ ≤ 0.183611·…` | 无定义 | 同上 |
| `comb` | `main.tex:291-312` / `:575-576` | `l31`：十五项组合 `≤ 4D₁,₂(N)` | 分组恒等式 `l31_regrouping` 已证（纯算术） | 把十四个筛和真合成 `D₁,₂` 的筛论部分未证 |
-/

end Li2026
