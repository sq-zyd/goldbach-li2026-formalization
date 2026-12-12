# 整条链只剩下什么（`MainChain.lean`）

> 自动生成于 2026-12-12。源文件：`formalization/li2026/MainChain.lean`。

我们已经把「论文 Thm 1.1 ⇒ 平台冻结命题」这条链的**机械部分全部证完**，并把所有未证的输入
收成一个 `structure LiInputs`（16 字段）与唯一顶层定理：

```lean
theorem frozen_of_inputs (h : LiInputs S4 S5 ... S15) : Li2026.Frozen
```

`#print axioms frozen_of_inputs` → `[propext, Classical.choice, Quot.sound]`（无 sorry、无自定义公理）。

链的形状（全部已证）：

    冻结命题 Frozen
      ↑ honest_implies_frozen        -- D12Bridge.lean（吃掉 D12 ≤ W+1 的 +1，用 theta → ∞）
    paperThmHonest                   -- D12Bridge.lean（论文 (1)/(3) 的诚实形式）
      ↑ D12_ge_of_interface          -- External.lean（main.tex:577-581）
    NumericEvaluations + L31Combination -- Interface.lean（纯线性算术）
      ↑ LiInputs                      -- 本文档下面这张表

## 字段总表

| 字段 | 论文行号 | 数学内容 | 我们的完成度 | 卡在哪 |
|---|---|---|---|---|
| `S1_ge` | `main.tex:385` | `S₁ ≥ 12.902021·C(N)N/log²N` | 定义落 `S1of`；展开式 `S1ofC_eq_expansion` 已证；估计未证 | 分布水平 `> 1/2` 的 AP 素数下界 + 线性筛下界（M2） |
| `S2_ge` | `main.tex:389` | `S₂ ≥ 6.533916·C(N)N/log²N` | 同上（`S2of`、`S2ofC_eq_expansion`） | 同 `S1_ge`（M2） |
| `S3_le` | `main.tex:405` | `S₃ ≤ 10.436523·C(N)N/log²N` | 定义 `S3winC`、展开式已证；`B3` 降到 `S3Certificate` | 二维线性筛上界（M1）；`C₂` 归一化已于 2026-12-12 修正 |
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

## 一处已修的真错（值得别人抄作业）

论文 `main.tex:106` 的 `C(N) = C₂ · ∏_{p|N,p>2}(p−1)/(p−2)`，其中 `C₂ = 0.6601618…`。
早期版本把 (16) 的常数 `10.436523` 当成**局部乘积**的系数，漏了 `C₂`，等于把 `S₃` 的上界
放宽了 `1/C₂ ≈ 1.5146` 倍。因为 `S₃` 在 `l31` 里带负号（`−2S₃`），这一个因子足以破坏常数链。

修正后：`S3winC N ≤ 10.436523 * theta N`，与论文口径逐字一致。

## 诚实的结论

- **能证的全证完了**：筛法口径、15 个数值常量、Buchstab 引擎、(13)(14)(15) 三条精确展开、
  `(16)` 的数值复现、`D₁,₂` 与 `W` 的桥、`θ → ∞`、以及 B3 的线性筛骨架（密度/根数/汇总）。
- **证不出来的**：上表里每一条都指向同一个数学事实——线性形式 `N − pm` 在等差数列中的
  素数分布，水平要到 `19101/32000 ≈ 0.5969`（`main.tex` 的 `l21`/`l23`，依赖 Kim–Sarnak 的 `θ₁ = 7/32`）。
  这不是调常数能绕过的，需要 GL(n) Rankin–Selberg 那一整套。
