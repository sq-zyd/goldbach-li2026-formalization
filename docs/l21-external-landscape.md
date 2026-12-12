# l21 复现可行性：外部生态调研（2026-12-12）

问题：论文 l21（水平 `19101/32000 = 0.5969`，由 Kim–Sarnak `θ=7/32` 决定）真的复现不了吗？别人有没有做过类似的事？

## 1. l21 需要什么

| 组件 | 论文位置 | 形式化现状 |
|---|---|---|
| Kim–Sarnak 特征值界 `θ ≤ 7/32` | `main.tex:161`（引 [KS]） | 无。依赖 Selberg 特征值猜想方向的深层结果 |
| Deshouillers–Iwaniec 谱大筛 | Lichtman 引 | 平台仓库有 52 文件 ≈1 MB，但 `Main.lean:19` 落点是 `def SmallXBoundStatement : Prop`（**输入不是证明**） |
| Kuznetsov 公式（MA 形式） | Lichtman 引 | Mathlib 0 命中 |
| 自守形式/Hecke 算子 | — | Mathlib `NumberTheory/ModularForms/` 只有**全纯**模形式（slash、q-展开、Eisenstein level 1、Petersson、`LFunction.lean`），`HeckeOperator`/`Maass`/`automorphic`/`Kuznetsov`/`large sieve` 全 0；`HeckeRing/` 只有双陪集定义 |
| Iwaniec well-factorable 线性筛 | `main.tex:371` | 仓库有 `Iwaniec1980WellFactorableSimplexPartition` 等零散件，无「移动剩余类三段分解 + 有符号误差」 |

结论：卡点不是工程量，是**自守形式谱理论整层不存在**。

## 2. 别人做到哪了（外部生态）

| 项目 | 事实 | 含义 |
|---|---|---|
| [AxiomMath/PrimeGapsLib](https://github.com/AxiomMath/PrimeGapsLib)（2025–2026 素数间隙形式化最前沿） | 三条主结果全部是「**Bombieri–Vinogradov implies** gaps ≤ 246 / ≤ 600」，BV 作为**输入** | BV 是当前公认的形式化前沿，且是「可接受的外部输入」 |
| [mathlib4 PR #40921](https://github.com/leanprover-community/mathlib4/pull/40921)（2026-06-23 创建） | 尝试加入**奇偶障碍引理** + BV/Elliott–Halberstam 的**陈述**（3 文件 +285 行，证明都没有）；**已关闭未合并**（`state: closed`, `merged: false`，2026-06-24 更新） | 连 BV 的**陈述**都还没进 Mathlib |
| PrimeNumberTheoremAnd（Kontorovich 等） | 有 PNT、部分 AP 结果；BV 以上未见 | 与上一致 |

**所以答案是：没有别人做过 l21 这一层。** 全行业的天花板在 BV（σ<1/2），而 BV 本身还主要作为输入使用。要求「无条件复现 l21」等于要求我们单独把自守形式谱理论形式化——不是本项目的规模问题。

## 3. 我们仓库里的 `PrimeBV` 是什么（2026-12-12 21:50 更正）

**更正**：本节初稿写「`roughFifthBVSubHalf` 全树 41 处使用、0 处定义，是黑箱」——**错的**，是我们只 grep 了使用点没往上翻。实测调用链：

`PrimeBV.max_prime_bv_weighted`（`PrimeBV.lean:1141-1155`）→ `grid_psi_bv`（`PrimeBV.lean:369-382`）→ `OAI.LargePrimeGaps.roughFifthBVSubHalf`（`Conjectures/TwinPrimes/UnconditionalShort.lean:7363`）→ 同文件 `:7355 roughFifthBV := bombieriVinogradov_of_siegelWalfisz siegelWalfisz` → `:7323 bombieriVinogradov_of_siegelWalfisz` → `:3730 siegelWalfisz`。

`UnconditionalShort.lean` 开头只有 `import Mathlib`（539,826 B / 10,182 行）。所以平台的 BV **有证明体、可审计**，可以作为「已证明」引用。原判断作废。

## 4. 对 S1 的影响

S₁ 只剩一个具名外部输入，且与论文自己的引用方式一致：

> `λ̃^±` 的完整系数族在 `D = N^{19101/32000}` 上满足 Lichtman Def 1.4，按 Thm 1.7 得 `|∑ λ̃^±(q)Δ_N(q)| ≪ N(log N)^{-A}`。

其余（Buchstab 四段展开、Iwaniec 线性筛的**符号和**装配、f 证书、主项换算）都在我们可做范围内。这也是向平台提问的核心：**这类「条件于已发表深层定理」的归约，平台认不认**。

## 5. 缺东西的完整清单（逐层，含「我们能不能做」）

| # | 缺的部件 | 依赖 | Mathlib/仓库现状 | 我们的判断 |
|---|---|---|---|---|
| 1 | Maass 形式、Hecke 算子在其上的作用、谱分解 `L²(Γ\H) = ⊕ 常数 ⊕ 尖点 ⊕ 连续谱` | 自守形式基础 | 全纯那套有（Petersson 内积、Eisenstein level 1）；Maass/Hecke 算子 0 | 可写，但是**万行级**的库建设，不是攻关 |
| 2 | Kuznetsov 公式（MA 形式，含 Kloosterman 和与谱侧双向恒等） | #1 + 解析数论（Bessel、稳相） | 0 | 同上；Bessel/稳相 Mathlib 也没有 |
| 3 | Deshouillers–Iwaniec 谱大筛 | #2 | 平台仓库 52 文件但 `Main.lean` 落点是 Prop（输入） | 依赖 #2，不可行 |
| 4 | **Kim–Sarnak `θ ≤ 7/32`** | 外平方/对称四次提升等 Langlands 函子性 | 0，且这是**研究论文**（2003），不是教材结论 | **不可做**：要先形式化 Kim 的函子性结果 |
| 5 | Iwaniec well-factorable 筛的符号和装配 | Iwaniec 1980 的 simplex 分割 | 仓库有零散件（`Iwaniec1980WellFactorableSimplexPartition`），无「移动剩余类三段分解」 | **可能可行**，但论文 l21 恰好用的就是这套深层输入，不拆出来也够不到 0.5969 |

一句话：**#1–#4 是「自守表示论那层从零起」**，规模与「从零形式化 PNT」同量级（PNT 是 Kontorovich 团队多年多人项目）；#4 更是研究级定理本身。#5 是我们唯一可能自己啃的，但它单独不够。