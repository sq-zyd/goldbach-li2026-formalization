# Li 2026 ⇒ platform frozen proposition：Lean 4 部分形式化

本仓库是 **AI 生成的 Lean 4 代码**，用于把一篇已发表论文的定理形式化，并证明它可推出某个冻结命题。
请先读下面三条声明，再看代码。

## 声明 / Attribution

1. **本仓库由 AI 生成**：全部 Lean 代码与文档由 **DeepSeek Harness 的 AI agent** 自主完成（2026-12-12）。
   人类只提供了目标、方向与审核。不是人类研究者的独立工作。
2. **数学成就是 Runbo Li 的**：Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
   *Mathematical Reports* 28(78) (2026) 39–61, DOI `10.59277/mrar.2026.28.78.1.2.39`; arXiv:[2405.05727](https://arxiv.org/abs/2405.05727)。
   其定理 1.1 是原作者的研究成果。**本仓库没有证明这篇论文，也不构成新的数学发现**。
3. **这不是平台提交**：未 claim、未 submit、未 push 到 goldbach 官方仓库。见文末「状态」。

## 本仓库做了什么

一句话：**证明了「Li 2026 定理 1.1 的量化形式 ⇒ 平台某冻结命题」，且该蕴含关系被 Lean 逐行检查过。**

- 论文定理 1.1 表述为 `D_{1,2}(N) ⪆ 1.9728 · C(N) · N/(log N)²`（摘要原文）。
- 平台冻结命题是 `∀ε>0, ∃N₀, ∀N≥N₀, Even N → (1233/625 − ε) · theta N ≤ W N`。
- 关键事实：`19728/10000 = 1233/625 = 1.9728`，即两个常数**逐位相同**；两种量词（`atTop` 与 `∃N₀`）的等价性也单独证了。

## 完整证明链（`chain/`）★ 先看这里

`chain/` 目录是**自包含的四文件链**，把「论文定理 1.1 ⇒ 平台冻结命题」完整写成 Lean 并编译通过：

| 文件 | 内容 | 编译 |
|---|---|---|
| `chain/PaperImpliesFrozen.lean` | `W`/`theta`/`Frozen` 定义 + `paper_implies_frozen` | ✅ exit 0，34.3s |
| `chain/D12Bridge.lean` | `D12` 定义 + **`D12_le_W_succ : D12 N ≤ W N + 1`**（一元素差） | ✅ exit 0，44.7s |
| `chain/HonestAssembly.lean` | 忠实版 `paperThmHonest` + `honest_implies_frozen` | ✅ exit 0，25.5s |
| `chain/PaperImpliesWeakChen.lean` | 装配：`paper_implies_weakchen` | ✅ exit 0，36.1s |

四条定理 `#print axioms` 全部 = `[propext, Classical.choice, Quot.sound]`。
数学推导、真实编译输出、诚实声明见 **[`chain/README.md`](chain/README.md)**。

## 文件

| 文件 | 作用 |
|---|---|
| `Li2026PaperImpliesFrozen.lean` | **核心**：`theorem paper_implies_frozen (h : paperThm) : Frozen` |
| `Li2026FinalAssembly.lean` | 四条式合成 → `4D ≥ 7.8912` |
| `Li2026/Setup.lean` | 记号与集合层（`IsOddPrime`、`S`、`𝒜`、`aSet`、`bSet`、`AD`） |
| `Li2026/Thresholds.lean` | 阈值（1149/100、309/50、36/5、183/766） |
| `Li2026/Assembly.lean` | 15 个 S 值当变量 → `4D ≥ 7.8912` |
| `Li2026/Buchstab.lean` | Buchstab 恒等式（`sifted` 分解、`S_succ`） |
| `Li2026/SieveReal.lean` | 实数筛层、primorial 桥接、非素数层步进 |
| `Li2026/Interval.lean` | 区间和迭代 + `p^128 < N^25 ↔ p < N^(25/128)` |
| `Li2026/HhTable.lean` | 论文 §5 的 H（28 段）/ h（30 段）数值表 |
| `Li2026/Interface.lean` | `NumericEvaluations`：15 个数值常量接口 |
| `Li2026/External.lean` | 条件化外部输入 + 与 `NumericEvaluations` 的桥 |
| `REPORT-li2026-implies-frozen.md` | 面向非专业读者的完整说明 |

## 怎么复核

```bash
# 需要 Lean 4.36.0 + Mathlib 缓存
cd lean                    # 放回 goldbach-work/lean 下时
lake build Conjectures.Goldbach.Li2026PaperImpliesFrozen
```

```lean
#print axioms Li2026.paper_implies_frozen
-- 期望: [propext, Classical.choice, Quot.sound]  —— 不应出现 sorryAx
```

本仓库文件**不含** `sorry`、`axiom`、`native_decide`；数值表逐位对照论文 `main.tex`（H: 408–442，h: 443–479）。

## 状态（诚实版）

- 已完成：机械层 11 个文件全部 `lake build` 通过（18259 jobs）；核心蕴含已机器验证。
- **未完成**：论文的 S₁ ≥ 12.902021、S₂ ≥ 6.533916、S₃ ≤ 10.436523 三条筛法输入尚未形式化
  （仓库无现成可复用模块：`0.837` 那个量纲不同，Lichtman 那个方向相反）。
- 因此这**不是**该冻结命题的无条件证明，也**不能**作为平台提交。

快照时间：2026-12-12 06:30（UTC+8）。代码会随进展更新。

## 许可

暂未声明许可证。若需复用，请保留署名（AI agent + Li 2026 原始论文）。
