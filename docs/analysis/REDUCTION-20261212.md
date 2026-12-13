# 归约的最终形态（2026-12-12 13:10）

`formalization/li2026/Reduction.lean` 里有一条定理：

```lean
theorem frozen_of_all_premises … :
    ∀ ε' : ℝ, 0 < ε' → ∀ᶠ N in atTop, Even N → (1233/625 - ε') * theta N ≤ W N
```

它把整条链合成一条：**下面 7 块数学内容 ⇒ 冻结命题本体**。
这不是「论文 ⇒ 题目」的恒等归约（那个更弱），而是把论文里每一块都摊开成可核对的独立前提。

## 七条前提

| # | 前提 | 论文出处 | 我们的状态 |
|---|---|---|---|
| 1 | `S1_lower`：(13) `S₁ ≥ 12.902021·C(N)N/log²N` | `main.tex:385` | 精确展开已证；估计未证 |
| 2 | `S2_lower`：(14) `S₂ ≥ 6.533916·…` | `main.tex:389` | 同上 |
| 3 | `B3_rem`：式(15) 的 `O(N/z)` 包络 + `1600ε ≤ log z` | `main.tex:308` | 包络已定义；包络本身未证 |
| 4 | `B3_segments`：三段筛计数 + 求和↔积分 | `main.tex:295`、`:314` | **LO/HI 已撤回**：曾由 `SegUpper` 推出，但其前提 `SieveErrBound` 在平移素数集的真实密度 `1/(q−1)` 下为假，且我们的 `segMain` 比真主项大 `Θ(log N (log z)²)` ⇒ 上界真但无用（见 `lab/b3-numeric-premises.md` §10）；MID 需下界筛（结构性缺口） |
| 5 | `B4_integral`：(16) 的数值积分 `s3main ≤ 10.436523·e^{−γ}/2` | `main.tex:399-405` | `s3main` 已定义；数值未证（本机 Python 复现到 10.4361） |
| 6 | `rest`：(19)–(34)，S₄…S₁₅ 的上下界（12 条） | `main.tex:485-570` | 仓库无定义，按上下界分组给出 |
| 7 | `comb`：l31 的组合 `≤ 4D₁,₂` | `main.tex:291-312`、`:575` | 系数分组已证；组合关系未证 |

`S3_le`（`S3winC ≤ 10.436523·theta`）**不在前提里**——它由 #3+#4+#5 经 `b3_of_remEnvelope` 真推出来。

> 口径说明（2026-12-12 第 68 步）：#4 的「机械层」这一项**已撤回**。`Reduction.lean` 里的桥（`lo_of_side`、`B3Segments_of_side`、`b3_of_remEnvelope`）仍然逐条 `exit 0`，但它们证明的是「若 `SieveErrBound` 成立则 `lo`/`hi` 成立」；`SieveErrBound` 本身在我们的 `ν q = 1/q` 口径下为假（误差侧 `Θ(#𝒜_p)` vs 预算 `Θ(#𝒜_p/log N)`），同时 `segMain` 比真主项大 `Θ(log N (log z)²)`。详见 `lab/b3-numeric-premises.md` §9–§10。

**2026-12-12 14:20 更新**：B3 的正确密度上界已落地（[`formalization/li2026/SieveDensity.lean`](../../formalization/li2026/SieveDensity.lean)，22 条声明、零 sorry），`LO/HI` 的**上界一半**现在有正确量级；下界一半仍缺（需筛法基础引理 + 显式 Mertens）。原撤回状态不变。

## 这 7 条之外，我们已证到什么程度

- 41 个 Lean 文件，**逐文件 `lake env lean` 全部 exit 0**（13:11 串行复编 39/39；13:28 新增 `Reduction`/`SegUpper` 各 exit 0）。
- 代码区守卫禁词 0，`sorry`/`admit`/`axiom` 0，全部定理公理 = `propext + Classical.choice + Quot.sound`。
- (13)(14)(15) 的**精确等式层**全部完成（含 S₁₁ switching 的计数唯一性，已无假设）。
- (16) 的数值复现：本机 Python 二阶时滞系统 + 200 点密网格得 `10.43611`（< 10.436523）。


- **上界链（2026-12-12 15:05）**：已证（无条件、公理干净）：
  - `S1of ≤ s1Main + s1Err`（`S1UpperChain.lean`），`S2of ≤ s2Main + s2Err`（`S2UpperChain.lean`）；
  - `1/(q−1) − 1/q = 1/(q(q−1))`（`inv_pred_sub_inv`）——正确密度与旧 `1 − 1/q` 密度的差，Mertens 比较的第一步。
- 口径统一：`S1of/S2of` 现为 `main.tex:286` 的 `𝒫(N)` 口径（`S_C`），旧口径保留为 `S1of_allOdd/S2of_allOdd`。
- 仍是前提：`S1LowerBound`（`12.902021·ϑ`）、`S2LowerBound`（`6.533916·ϑ`）与 `S₃ ≤ 10.436523·ϑ`（`ϑ = C(N)·N/log²N`）。
- 判断：`12.902021/(11.49·2e^{−γ}) = 0.99998` ⇒ S₁/S₂ 是「密度 `1/(q−1)` 的一维线性筛在 level `N^{1/11.49}` 的主项」，属筛法基础引理量级；上界已由 `SieveDensity` 给出，缺的只是下界。

## 一句话
这张表就是我们能诚实交付的边界：**减法做完了，剩下的都是乘法**。
