# Li 2026 ⇒ platform frozen proposition：Lean 4 部分形式化

## 2026-12-12 14:20 更新

- **2026-12-12 15:05：S1/S2 上界链落地，口径统一为论文 𝒫(N)**：新增 [`formalization/li2026/S1UpperChain.lean`](../../formalization/li2026/S1UpperChain.lean)（`S1of ≤ s1Main + s1Err`）与 [`S2UpperChain.lean`](../../formalization/li2026/S2UpperChain.lean)（`S2of ≤ s2Main + s2Err`）；`S1of/S2of` 改按 `main.tex:286` 的 `𝒫(N)`（`S_C`），旧口径保留为 `S1of_allOdd/S2of_allOdd`。

**1. 口径更正：`P(z)` 是与 `N` 互素的奇素数之积。** 论文 `S(𝒜;𝒫(N),z)`（`main.tex:288`）里的 `𝒫(N)` 是**筛集**，`P(z) = ∏_{p<z, (p,N)=1} p`（`:282` 的 `𝒫(q)` 同义）。我们原先按「全体奇素数」筛，二者在 `q | N` 时不同：反例 `N = 360000`、`q = 3`（`3 | N`）、窗口 `[N^{1/500}, N^{100/1149}) = [2,4)`、`a = N − 3 = 359997 = 3·11·10909`，`zLo = N^{1/500} ≈ 1.026` 时 `P(zLo) = 1`、`11` 与 `N` 互素 ⇒ 旧口径会把 `a` 算进 `S(𝒜₃; zLo)`，论文口径不会。据此新开一层：`SieveCop.lean`（`primorialCop`/`siftedCop`/`S_C`）、`S1S2ExpansionCop.lean`、`S3ExpansionCop.lean`、`S3NumericBridge.lean`；旧层保留（仍编译通过）。

**2. 论文 (13)(14)(15) 三条展开式已证成精确等式**（不是不等式，`k ≥ 11.49` 为参数）：
- (13)(14)：`S1of_eq_expansion`、`S2of_eq_expansion`（全素数口径）；`S1ofC_eq_expansion`、`S2ofC_eq_expansion`（`𝒫(N)` 口径）。
- (15)：`S3of_eq_expansion`、`S3sumC_eq_expansion`，形如 `S₃ = LO(k) − MID(k) + HI(k)`。
- 全部定理 `#print axioms` = `[propext, Classical.choice, Quot.sound]`，无 `sorry`。

**3. `S₃` 的数值体检（Python）**：把 (16)（`main.tex:399-405`）的 `min(B(t), inf_k B_k(t))` 积分算了一遍（`F,f` 按 `:344-350` 联立求解带时滞系统；`H,h` 用 `:411-477` 的 28/30 段表；`ϑ` 用 arXiv:2309.08522 的显式 `θ₃`）：

| 口径 | ∫min（h=5e-4） | ∫min（h=1e-3） |
|---|---|---|
| 只取 branch1（忽略 min） | 10.43774 | 10.43872 |
| min over `11.49 ≤ k ≤ 500` | **10.43666** | **10.43611** |

目标值 10.436523。结论：(i) 用真 `θ₃` 时 `∫min` 落在 **10.4361–10.4367**，与论文常数吻合到 2×10⁻⁴ 以内，方向不再系统性偏高；(ii) 单 `k` 的 `∫B_k` 随 `k` 单调升（`11.49→10.43774`、`500→10.49823`），但 `min` 被 `branch1` 截住，**不存在发散**；(iii) `ϑ` 的表达式与 `(16)` 上限 `z = 25/128 = μ₁` 完全一致，说明二者同源。

⚠️ 我们曾报出「`ϑ₁ ≈ 1/2`、与论文差 0.27%、`k→∞` 发散到 −123.38」——那是脚本把 `F`、`f` 分两个顺序循环递推、`u>4` 处 `f` 仍为 0 造成的假象，已撤回，见 [`docs/CORRECTION-20261212.md`](../../docs/history/CORRECTION-20261212.md)。

**4. 现在缺什么（2026-12-12 13:30 更新）**：已把 Thm 1.1 收成**7 条前提**（见 [`docs/REDUCTION-20261212.md`](../../docs/analysis/REDUCTION-20261212.md)），其余机械层全部证完（41 个文件逐个 `lake env lean` 通过）：

| # | 前提 | 论文位置 | 现状 |
|---|---|---|---|
| 1 | `S1_lower`：S₁ ≥ 12.902021 | `main.tex:385` | 未证（需 `N − pm` 的 AP 素数分布，水平 0.5969） |
| 2 | `S2_lower`：S₂ ≥ 6.533916 | `:389` | 未证（同上） |
| 3 | `B3_rem`：误差 `O(N/z)` + `1600ε ≤ log z` | `:308` | 接口已定，`RemEnvelope` 的初等放缩已证 |
| 4 | `B3_segments`：低/中/高三段筛计数 | `:295`、`:314` | **已撤回**（2026-12-12 13:56）：曾由 `SegUpper.lean` 推出，但前提 `SieveErrBound` 在平移素数集的真实密度 `1/(q−1)` 下为假，且我们的 `segMain` 比真主项大 `Θ(log N·(log z)²)` ⇒ 上界真但无用；中段另需下界筛 |
| 5 | `B4_integral`：`s3main ≤ 10.436523·e^{−γ}/2` | `:399-405` | 浮点复现到 2×10⁻⁴，**未做区间算术** |
| 6 | `rest`：`S₄…S₁₅` 的 (19)–(34) 式 | `:485-570` | 未定义、未证 |
| 7 | `comb`：`l31` 加权组合 | `:291-312`、`:575` | 系数分组已写，组合关系未证 |

主结论仍是**条件式** `7 条前提 ⇒ 冻结命题本体`（`Reduction.frozen_of_all_premises`），不是论文本身。诚实的说法是：**我们把论文的机械层做完了，把最后的三条筛法输入定位到了具体行号与具体量级**。

22 个文件的原样快照（3564 行，全部 sorry-free、无新公理）在 [`formalization/li2026/`](../../formalization/li2026/)；总状态见 [`docs/STATUS-weakchen-20261212.md`](../../docs/history/STATUS-weakchen-20261212.md)，编码对齐见 [`docs/weakchen-encoding-map.md`](../../docs/analysis/weakchen-encoding-map.md)，数值体检见 [`docs/s3-numeric-check.md`](../../docs/analysis/s3-numeric-check.md)。

新增 [`formalization/li2026/SieveDensity.lean`](../../formalization/li2026/SieveDensity.lean)：用 Mathlib 的 `BoundingSieve` 在**正确密度** `1/φ(q)` 下给出筛法上界（22 条声明，零 sorry）；这是 B3 的**上界一半**，下界一半仍缺。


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

`chain/` 目录是**自包含的三文件链**，把「论文定理 1.1 ⇒ 平台冻结命题」完整写成 Lean 并编译通过：

| 文件 | 内容 | 编译 |
|---|---|---|
| `chain/PaperImpliesFrozen.lean` | `W`/`theta`/`Frozen` 定义 + `paper_implies_frozen` + **`theta_unbounded`** | ✅ exit 0，23.1s |
| `chain/D12Bridge.lean` | `D12` 定义 + **`D12_le_W_succ`**（一元素差）+ 忠实版 `paperThmHonest` + `honest_implies_frozen` | ✅ exit 0，20.6s |
| `chain/PaperImpliesWeakChen.lean` | 装配：**`paper_implies_weakchen (h : paperThmHonest) : Frozen`**（无额外假设） | ✅ exit 0，25.5s |

四条定理 `#print axioms` 全部 = `[propext, Classical.choice, Quot.sound]`。
数学推导、真实编译输出、诚实声明见 **[`chain/README.md`](../../chain/README.md)**。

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
- **未完成**：`S₁ ≥ 12.902021`、`S₂ ≥ 6.533916`、B3 中段（筛法下界）、(16) 的区间算术证书、`S₄…S₁₅` 与 `l31` 组合——共 7 条前提，见上表
  （仓库无现成可复用模块：`0.837` 那个量纲不同，Lichtman 那个方向相反）。
- 因此这**不是**该冻结命题的无条件证明，也**不能**作为平台提交。

快照时间：2026-12-12 06:30（UTC+8）。代码会随进展更新。

## 许可

暂未声明许可证。若需复用，请保留署名（AI agent + Li 2026 原始论文）。

## 2026-12-12（晚）更正：S₃ 数值体检的两轮自我更正，最终结论是论文常数成立

第一版报出的「`ϑ₁` 实际是 ≈1/2 水平」「照字面 `k→∞` 发散到 −123」、第二版报出的
「`10.4376 ± 0.001`，差 0.01%」——**三条都是我们自己脚本的 bug**，与论文无关：

| 版本 | 报出的数 | 错在哪 |
|---|---|---|
| v1 | `10.4650` / `k→∞` 发散 | `F`/`f` 分两个顺序循环递推 |
| v2 | `10.4376 ± 0.001` | 递推**一步偏移**（节点存 `F(u+h)`，误差 `h·f(u−1)/u`，实测 `2.117·h` 严格线性）＋ `k` 网格太粗 |
| v3 | `10.43666` / `10.43611` | 无已知偏差 |

修正后（Richardson 外推，`h=5e-4`）：

| 口径 | 值 | 与论文 10.436523 |
|---|---|---|
| `k = 12.3`（论文自己选的） | 10.4366643 | +0.00014（0.0014%） |
| `k ∈ [11.49,13]` 取真 `min` | **10.4361119** | **−0.00041，低于论文常数** |

`H`/`h` 表的三种合理读法（分段常数 / 线性插值 / 左端点）本身有 ±0.0009 的带宽，残余 0.00014
落在带宽内；求积点数 `nt=48…128`、`m2=m3=16…40` 到 1e-6 不变。所以**没有证据支持「论文常数有误」**。

**边界**：这是数值验证，不是证明；`S3Certificate.integral_le` 要严格成立仍需区间算术。

详见 [docs/CORRECTION-20261212.md](../../docs/history/CORRECTION-20261212.md) 与
[docs/s3-numeric-check.md](../../docs/analysis/s3-numeric-check.md) §7。新增 `LichtmanTheta.lean`（118 行 / 11 定理），
`S3BoundExpr.lean` 里的分布水平 `ϑ` 已从常数参数换成显式 `theta3`。

## 2026-12-12（晚）S₁/S₂ 的最终判定：三条路全撞在「显式 PNT」上

S₁ ≥ 12.902021·θ、S₂ ≥ 6.533916·θ（论文式 (17)(18)）在现有器材下**无法无条件证成**。三条路线各自撞在不同的墙上，但都是同一件事的投影：

| 路线 | 死因 | 数字 |
|---|---|---|
| 直接套论文常数 | 分布水平只到 `σBV = 1/30 + θ < 1/2` | `s ≤ σBV/(100/1149) ≈ 5.7447`，够不到 `s = 11.49` |
| 主项用真实质量 `card` | `riRemX` 里是真实 AP 偏差，没有 `\|π − li₂\|` 的定理 | Chebyshev 差 30%，余项/主项 ≈ 1.9 且 ∝ log N |
| 粗常数 12.5（X = li₂） | `eulerProd` 与 `li₂/(N/log N)` 都要显式 PNT | 退路掉到 12.0 < 现有前提 12.902，**收益为零** |

**已经做完的**（不是空手）：`SieveLowerBridge.lean`（集合账）、`SieveLowerInstantiation.lean` / `S2LowerInstantiation.lean`（BJS 下界接线）、`BuchstabLower.lean`（**无条件**：`e^γ ≥ 1.7664`、`f(s) ≥ 19/20` for `s ∈ [5.6,5.8]`）。

**差什么才无条件**：① 显式 PNT（零无区域 + 显式误差，估 3,000–6,000 行）；② 分布水平 > 1/2（`l21`，Kim–Sarnak `θ₁ = 7/32`，估 1,000+ 行）。两者都是一次接住 S₁/S₂/B₃ 三条线的公共前置，月级。

详见 [docs/S1-FINAL-ASSESSMENT-20261212.md](../../docs/analysis/S1-FINAL-ASSESSMENT-20261212.md)。