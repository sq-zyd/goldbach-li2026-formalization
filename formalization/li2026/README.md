# `formalization/li2026/` — Li 2026 筛法层形式化（快照 2026-12-13）

本目录是把 **Li 2026**（*On Chen's theorem, Goldbach's conjecture and almost prime twins II*）§3–§4 的筛法层形式化到 Lean 4 / Mathlib 的全部文件，**原样拷贝，未改文件名、未改 import**。

**规模**：**79 个文件 / 18,375 行 / 939,907 字节**（2026-12-13 15:30 实测）。
**纪律**：全部 `sorry`-free；`#print axioms` 覆盖到的定理只依赖 `[propext, Classical.choice, Quot.sound]`；不用 `native_decide`、不用 `interval_cases` 猜点；数值一律写成整数分数（如 `12902021/1000000`）由 `norm_num`/`linarith` 收口。


> ## 🔴 项目已暂停（2026-12-13）
>
> 平台上的三道题（S₁、S₂、父题 `L-goldbach-weak-chen-unrestricted-complement-mass`）**均已由他人解答并关闭**
> （`status=proved`，`verified_proof` 已签发）。本目录因此不再以抢分为目标，改为**归档 + 可续**：
> 已完成什么、缺什么、怎么接上，见 [`docs/PROJECT-HANDOFF-20261213.md`](../../docs/status/PROJECT-HANDOFF-20261213.md)。
> 下面内容保留原样，作为当时进度的历史记录。

---

## ⚠️ 最重要的一件事：S₁ 依赖 l21

**S₁ 的最终结论不是无条件的。** 它的证明依赖论文引用的 **Lemma l21**（`main.tex:161-191`），即

> 存在水平 `ϑ = 19101/32000 ≈ 0.5969` 的素数分布估计（模数每个素因子 `< N^{1/500}`，总模数到 `N^ϑ`），其常数来源是 **Kim–Sarnak 的 `θ = 7/32`**（特征值界 `θ ≤ 7/32`）。

这个水平 **> 1/2**，因此**不能用 Bombieri–Vinogradov 替代**，也**不能在本仓库内证明**：它需要 Maass 形式 + Hecke 算子 + Kuznetsov 公式 + Deshouillers–Iwaniec 谱大筛 + Kim–Sarnak 的特征值界。这些在 Mathlib 与本题仓中**都不存在**（详见 `../../docs/l21-reproduction-feasibility.md`、`../../docs/l21-external-landscape.md`）。

形式化里的落点是：

| 文件 | 声明 | 含义 |
|---|---|---|
| `S1Parametric.lean` | `ApDistributionSum θ` | 分布水平 `θ` 的加权 AP 误差前提 |
| `S1ParametricMain.lean` / `S1ParametricSum.lean` | `S1LowerBoundEv_of_param` 等 | 「有 `θ` 水平的输入 ⇒ S₁ 下界」 |
| `ApDistributionOfBV.lean` | `apDistributionSum_of_bv (θ) (hθ : θ < 1/2)` | **无条件**，但只到 `θ < 1/2`（BV） |
| `ApDistributionOfL21.lean` | `Li2026.L21Input`、`apDistributionSum_of_l21` | `θ = 19101/32000` 的具名输入（**不证**） |
| `L21SmallModulus.lean` | `L21SmallInput`、`L21SignedInput` | 按论文 `main.tex:187-190` 口径重写的输入（求和限 `q \| P(N^{1/500})`） |

### 输入的精确清单（按代码，2026-12-13 更正）

早期文档把输入写成「l21 + 数值」，**不精确**。按 `S1PaperExpr.lean` 的实际签名，定理链吃的是**两条**输入：

| # | 输入 | 声明位置 | 内容 | 状态 |
|---|---|---|---|---|
| 1 | `S1NumericInput` / `S1PaperInput` | `S1PaperExpr.lean:280` / `:265` | `12902021/1000000 ≤ S1paperBracket`（即 (17) 括号 ≥ 12.902021） | 外部数值输入（论文 `main.tex:383` 也只写 "By numerical calculations"） |
| 2 | `S1PaperSieveLower` | `S1PaperExpr.lean:252` | `∀ᶠ N, S1paperExpr N ≤ S1expC N`，即 `(17) ≤ S₁` 的**整条筛法步** | **输入**。它内部需要 l21 **和** Iwaniec well-factorable 线性筛 **和** Lichtman switching —— 三者都还没在本仓库证 |
| 3 | `L21Input` / `L21SmallInput` / `L21SignedInput` | `ApDistributionOfL21.lean:?` / `L21SmallModulus.lean:?` | l21 本身（水平 `19101/32000`） | **声明了但尚未接线**：它只是输入 2 的一个子成分，目前还没有定理把 `L21Input` 与 `S1PaperSieveLower` 连起来 |

**所以准确的说法是**：现行形式化的结论为

```
S1PaperSieveLower + S1NumericInput ⇒ S1LowerBoundEv
```

即 `S1LowerBoundEv_of_paper (hSieve : S1PaperSieveLower) (hNum : S1PaperInput)`（`S1PaperExpr.lean:309`）。其中「筛法步」这一条**不只是 l21**——把 l21 形式化解决了，也还需要 Iwaniec 线性筛的符号和装配（研究级，但无基础缺失，估计 2,000–3,000 行）。

能对外声称的最强结论因此是：

```
S1PaperSieveLower ⇒ S1of N ≥ (12902021/1000000) · C(N)·N/(log N)²
```

（外加无条件的那一档 `θ < 1/2 ⇒ s1Constant θ · θ(N) ≤ S1of N`。）

以及（**无条件**、但常数更弱的那一档）：

```
θ < 1/2 ⇒ s1Constant θ · θ(N) ≤ S1of N      （s1Constant θ 随 θ 增大）
```

数值输入同理：论文 `main.tex:383` 的 `12.902021` 是一个**具名数值输入**（`S1PaperExpr.lean` 的 `S1NumericInput`），不是本仓库算出来的定理。我们的独立复算给出 `12.902225878`（比论文高 `2.05e-4`），脚本见仓库根 `numerics/s1_paper_expr.py`——**它只是候选值，不是证明**。

---

## S₁ 目前到哪一步（2026-12-13 00:40）

已证（可核查）：

| 环节 | 文件 | 关键声明 |
|---|---|---|
| 四段 Buchstab 展开 = 精确恒等式 | `S1S2ExpansionCop.lean` | `S_C_eq_expansion3`（末项 level 为 `s`）、`S1ofC_eq_expansion` |
| (17) 四项表达式的符号层 | `S1PaperExpr.lean` | `S1paperT0/T1/T2/T3`、`S1paperBracket`、`S1paperExpr`、`theta_eq_CN_mul`、`thetaL21` |
| 主项极限（无条件） | `S1MainTermAsymptotic.lean` | `tendsto_s1MainTerm_ratio : s1MainTerm N / theta N → 2·e^{−γ}·(1149/100) = 12.9023389` |
| F/f 延迟方程的正确实例 | `BuchstabData.lean` | `buchstabData : IwaniecSieveData`（修掉旧结构里两个假字段） |
| 装配 | `S1PaperExpr.lean` | `S1of_ge_paper : S1NumericInput → S1paperExpr N ≤ S1expC N → 12902021/1000000·theta N ≤ S1of N` |
| 12.8 档数值件（手工路线） | `S1Measure.lean`、`S1BaseCert.lean`、`S1WCert.lean`、`S1FarCert.lean` | `s1T3_near_measure_le ≤ 27`、`F₁(4)/F₁(5)` 区间证书、`\|Aint − 0.1053729432\| ≤ 1e-8` |

未证（明确列出）：

1. **l21**（上面那一节）——本仓库不证，作为唯一外部输入；
2. **数值输入 `12.902021`**——可证但未证：论文档需 `ε ≤ 3.5e-8`（≥3,000 行区间算术），12.8 档（`4·bracket₁ ≥ 3.2`，常数 12.8）需 300–450 行，已完成约 2/3；
3. **Iwaniec well-factorable 筛的符号和装配**（`main.tex:371` 的第一步）——与 l21 一起构成「筛法步」，目前整体划入输入。

---

## ⚠️ 这些文件不能在本仓库里直接编译

文件的 import 形如

```lean
import Conjectures.Goldbach.Li2026.Setup
```

这是**平台题仓**（`goldbach-work`）的模块路径，本仓库没有 `lakefile.toml`、也没有那棵 `Conjectures/` 树，因此 `lake env lean` 在这里会报 `unknown module prefix` / 找不到文件。

**想编译**：把本目录的文件原样放进平台题仓

```
goldbach-work/lean/Conjectures/Goldbach/Li2026/      ← 其中 65 个文件（Li2026/ 下同名）
goldbach-work/lean/Conjectures/Goldbach/             ← Li2026PaperImpliesFrozen.lean（顶层，import 路径不带 Li2026/）
```

然后在 `goldbach-work/lean` 下：

```powershell
$env:Path = "$env:USERPROFILE\.elan\bin;C:\Program Files\Git\cmd;" + $env:Path
$env:SSL_CERT_FILE = "<你的 cacert.pem>"
lake env lean Conjectures\Goldbach\Li2026PaperImpliesFrozen.lean    # 顶层
lake env lean Conjectures\Goldbach\Li2026\S1PaperExpr.lean          # S1 (17) 符号层
```

工具链：`leanprover/lean4:v4.36.0`，Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（平台固定）。

> 注意：`lake env lean` **只做类型检查、不写 `.olean`**。若你改过被 `import` 的文件，先加 `-o .lake/build/lib/lean/<模块路径>.olean -i .lake/build/lib/lean/<模块路径>.ilean` 重编上游，否则下游会读到陈旧 olean（本项目踩过两次）。

---

## 文件一览（67 个）

### 基础层

| 文件 | 行 | 内容 |
|---|---:|---|
| `Li2026PaperImpliesFrozen.lean` | 185 | `paper_implies_frozen (h : paperThm) : Frozen`；`theta`、`theta_unbounded` |
| `D12Bridge.lean` | 124 | `D12_le_W_succ`；`honest_implies_frozen` |
| `Setup.lean` | 97 | `PrimorialOdd`、`S`、`aSet`、`AD` |
| `Thresholds.lean` | 99 | l31/l32 阈值链（`11.49 = 1149/100`、`1/2 − 3/11.49 = 183/766`） |
| `Assembly.lean` | 123 | `combination_value = 7891266/1000000`（15 项合成）、`lower_aggregate` |
| `Numeric.lean` | 56 | 数值工具 |
| `HhTable.lean` | 138 | 论文 `main.tex:411-477` 的 `H`（28 段）/ `h`（30 段）分段表 |

### 筛法记号与展开

| 文件 | 行 | 内容 |
|---|---:|---|
| `SieveReal.lean` | 169 | `primorialOddR`、`S_N`、`S_R`、`S_R_eq_S_ceil` |
| `SieveCop.lean` | 97 | `𝒫(N)` 口径：`primorialCop`、`siftedCop`、`S_C` |
| `Setup.lean` / `Interval.lean` | 97 / 80 | 基本集、区间和迭代 |
| `S1S2Expansion.lean` | 149 | (13)(14) 全奇素数口径 |
| `S1S2ExpansionCop.lean` | 231 | (13)(14) `𝒫(N)` 口径：`S_C_eq_expansion3`、`S1ofC_eq_expansion` |
| `S3Expansion.lean` | 186 | (15) 全奇素数口径 |
| `S3ExpansionCop.lean` | 265 | (15) `𝒫(N)` 口径：`S3sumC_eq_expansion` |
| `Buchstab.lean` | 198 | `buchstabF`/`buchstabf`；`structure IwaniecSieveData`（已修正两个假字段） |
| `BuchstabIdentity.lean` | 61 | 两层/三层 Buchstab 恒等式（旧口径） |
| `BuchstabData.lean` | 132 | `buchstabData : IwaniecSieveData`（忠实实例） |
| `BuchstabLower.lean` | 134 | 早期弱档 `f ≥ 0.231` 的雏形 |
| `Interface.lean` | 193 | `NumericEvaluations`（15 常数）、`S1of`/`S2of`/`S3of` |
| `Sieve.lean` | 126 | `S2of_le_S1of` 等 |

### 筛法上界与 S₃

| 文件 | 行 | 内容 |
|---|---:|---|
| `S3BoundExpr.lean` | 158 | (16) 表达式层：`branch1`、`branch2`、`s3main`、`S3bound` |
| `S3NumericBridge.lean` | 119 | `S3Certificate'`、`s3_le_constant'`（条件于 B3/B4） |
| `Switching.lean` | 442 | S11 switching 唯一性（无条件） |
| `B3Interface.lean` / `B3Final.lean` / `B3Sieve.lean` | 174 / 122 / 167 | B3 三段上界接口（**部分**：缺 2 维线性筛） |
| `SegUpper.lean` / `EnvelopeSplit.lean` / `RemEnvelope.lean` | 142 / 261 / 157 | 余项包络与分段上界 |
| `SelbergLambda.lean` / `SelbergLinear.lean` / `SelbergLink.lean` | 63 / 128 / 125 | Selberg 权路线 |

### S₁（当前主线）

| 文件 | 行 | 内容 |
|---|---:|---|
| `S1Parametric.lean` | 162 | `ApDistribution θ`、`ApDistributionSum θ`、`s1Constant θ`、`sieveRemainder θ` |
| `S1ParametricMain.lean` | 178 | 参数化主链 |
| `S1ParametricSum.lean` | 663 | 求和型前提的装配 |
| `ApDistributionOfBV.lean` | 54 | `apDistributionSum_of_bv (θ < 1/2)`（**无条件**） |
| `ApDistributionOfL21.lean` | 62 | `L21Input`（`θ = 19101/32000`，**输入**） |
| `L21SmallModulus.lean` | 51 | `L21SmallInput`、`L21SignedInput`（论文原口径） |
| `GRHInput.lean` | 520 | GRH ⇒ AP 误差 ⇒ `sqrt X log²` 信封 |
| `S1UpperChain.lean` | 172 | `S1of_le_main_add_err`、`S1LowerBoundEv` |
| `S1MainTermAsymptotic.lean` | 377 | `tendsto_s1MainTerm_ratio`（极限 `12.9023389`，无条件）、`bjsProductGap_false` |
| `S1PaperExpr.lean` | 263 | (17) 四项：`S1paperT0..T3`、`S1paperBracket`、`S1of_ge_paper` |
| `S1Measure.lean` | 358 | `s1T3_near_measure_le ≤ 27` 等测度界 |
| `S1BaseCert.lean` | 697 | `Kint`/`Jint`、Padé 双侧界、`F₁(4)`/`F₁(5)` 区间证书 |
| `S1WCert.lean` | 442 | `Ipow`/`Rm`/`Asint`、`\|Aint − 0.1053729432\| ≤ 1e-8` |
| `S1FarCert.lean` | 248 | 远区 `F(7)`/`f(7)` 的数值基座 |
| `S1BuchstabFCert.lean` | 1412 | `padlog_lower`（任意阶）、`j_lower2`、`buchstabf_one_six_ge_2802`（`0.2802 ≤ f 1 6` ⇒ 常数 12.878） |
| `S1BjsAssembly.lean` | 134 | BJS 装配（**已弃用**，前提亏常数；见 `lab/blockers.md` B-S1-1） |
| `S1SmallPrimeSplit.lean` | 205 | 小素数分离版（`s = 2` ⇒ 结论空真，**不可对外引用**） |
| `S1SplitRemainderBound.lean` | 206 | `riRemX` 的分裂版余项界 |
| `SieveLowerBridge.lean` | 52 | `S_C` 与 `sieveCount` 口径桥 |
| `SieveLowerInstantiation.lean` | 161 | BJS 下界的实例化（早期路线） |
| `SieveDensity.lean` | 304 | 筛密度层：`nuCop`、`sieveDensity`、`siftedSum_le_density_bound` |

### S₂ / 其它

| 文件 | 行 | 内容 |
|---|---:|---|
| `S2UpperChain.lean` | 109 | `S2of_le_main_add_err`、`S2LowerBoundEv` |
| `S2LowerInstantiation.lean` | 81 | BJS 下界（S₂ 版） |
| `MainChain.lean` | 133 | `LiInputs`（16 字段，全 `∀ᶠ`）、`paperThmHonest_of_inputs` |
| `Reduction.lean` | 204 | `AllPremises`（7 条前提）⇒ `paperThmHonest` |
| `External.lean` / `LinkPremises.lean` / `AnalyticEnvelope.lean` / `MomentBound.lean` / `ErrSum.lean` | 175 / 176 / 181 / 228 / 88 | 论文 §4 外部输入与余项 |
| `RemOnly.lean` | 51 | 只留余项的最小前提 |
| `LichtmanTheta.lean` | 88 | Lichtman `ϑ₁` 的显式公式（`mu1 = 25/128`） |

---

## 诚实声明

- 本目录证明的是「论文 §4 的组装 + §3 的展开恒等式 + S₁ 的符号层与部分数值件」，**不是李论文本身**。
- 论文的三条筛法输入 `S₁ ≥ 12.902021`、`S₂ ≥ 6.533916`、`S₃ ≤ 10.436523` 中：**S₁ 依赖 l21（Kim–Sarnak）且数值输入未证；S₂ 同依赖 l21 且未开工；S₃ 依赖 l21 + Chen 双筛 + Wu 2008 的 `H/h` 表 + 四层 `min` 的数值，仓库只有部分闭包**。
- 因此主结论是条件式 `paperThmHonest → Frozen`。
- 数值候选值由 `numerics/s1_paper_expr.py` 复现（`12.902225878`，比论文 `12.902021` 高 `2.05e-4`），**脚本只是候选值，不是证明**。

相关文档：`../../docs/l21-reproduction-feasibility.md`、`../../docs/l21-external-landscape.md`、`../../docs/S1-STATUS-20261213.md`、`../../docs/STATUS-weakchen-20261212.md`。
