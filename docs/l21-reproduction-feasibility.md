# 论文 `l21`（well-factorable、水平 19101/32000）在 Lean 中复现的可行性调研

调研日期 2026-12-12。**只读**：未 `lake build`、未 `lake env lean`、未创建/修改任何 `.lean`。
所有结论均标注实测来源（文件 + 行号）。仓库指 `C:\Users\zyd\goldbach\goldbach-work\lean\`
（注意：不是 `C:\Users\zyd\goldbach\lean`）；论文源码 `C:\Users\zyd\goldbach\papers\li2026-src\main.tex`。

---

## 0. 结论速览

**判定 (C)**：l21 按其字面形态（ϑ = 19101/32000，即 0.5969 > 1/2）**不能**用现有材料在 2 周内做出，
也超过「1–2 万行自建」的量级——**卡点唯一且明确：θ₁ = 7/32（Kim–Sarnak）这一条的 Lean 侧完全没有，
连能把它「参数化隔离」出来的下层基础设施（GL(2) 自守表示 + Rankin–Selberg L 函数）也不存在**。

但要诚实区分：l21 里**不涉及** Kim–Sarnak 的那部分（Kuznetsov 迹公式、谱大筛、Deshouillers–Iwaniec
型 Kloosterman 形式估计、well-factorable 筛权组装），仓库**已经动手做了大量砖块**（52 个文件、约 1 MB），
这部分是 (B) 级——难但可做。l21 之所以整体是 (C)，是因为水平 0.5969 这个数字本身**只能**由 θ=7/32 得出。

---

## 1. Mathlib 里现在有什么（实测）

Mathlib 位于 `lean\.lake\packages\mathlib\Mathlib\`。实测结果：

| 概念 | 现状 | 位置 / 具名内容 |
|---|---|---|
| 全纯模形式（同余子群、slash 作用、尖点、q-展开、Petersson 内积） | **有**，且相当完整 | `NumberTheory\ModularForms\`：`SlashActions.lean`、`SlashInvariantForms.lean`、`CongruenceSubgroups.lean`、`QExpansion.lean`(41 KB)、`Cusps.lean`(31 KB)、`Petersson.lean`、`DimensionFormulas\LevelOne.lean` |
| Eisenstein 级数 | **有，仅 level 1** | `NumberTheory\ModularForms\EisensteinSeries\{Defs,QExpansion,Summable,UniformConvergence}.lean` |
| 模形式的 L 函数 | **有雏形**（Loeffler, 2025） | `NumberTheory\ModularForms\LFunction.lean`（12 KB，依赖 `LSeries.AbstractFuncEq` + `MellinEqDirichlet`）；`Bounds.lean`(30 KB) |
| Hecke 算子 / Hecke 特征形式 | **没有** | `NumberTheory\HeckeRing\Defs.lean` 只有 Hecke 环（双陪集）定义；全库 grep `HeckeOperator`/`heckeOperator` = **0 命中**；无 Hecke 特征值、无 Ramanujan 猜想陈述 |
| Maass 形式 / 谱理论（双曲 Laplacian、特征值、谱间隙） | **没有** | grep `Maass` = 0 命中；`*Spectr*` 命中 16 个文件全是泛函分析/C*-代数/谱序列，与自守谱无关 |
| 自守表示 / GL(n) / Rankin–Selberg | **没有** | grep `automorphic` 仅命中 `RingTheory\Quandle.lean:123`（"automorphic set"，无关）；无 GL(n)、无 Whittaker 模型 |
| Kuznetsov 迹公式 | **没有** | grep `Kuznetsov` = 0 命中 |
| 谱大筛 / 大筛不等式 | **没有** | grep `large sieve|LargeSieve` = **0 命中**；只有 `NumberTheory\SelbergSieve.lean`（Λ² 上界筛，组合恒等式层面，`IsUpperMoebius`、`lambdaSquared`、`mainSum_lambdaSquared_eq_sum_mul_sum_sq` 等，**不含**解析大筛） |
| L 函数通用框架 | **有** | `NumberTheory\LSeries\`：`Dirichlet.lean`、`RiemannZeta.lean`、`ZetaZeros.lean`、`Nonvanishing.lean`、`PrimesInAP.lean`（Stoll, 2024，Dirichlet 定理）、`WienerIkehara.lean`、`WeakPNT.lean`、`AbstractFuncEq.lean` |

**一句话**：Mathlib 有「全纯模形式的代数/复分析外壳」，**没有**「自守表示 + 谱理论 + Hecke 算子 + 大筛」——
恰好是 l21 所需要的全部内核。

---

## 2. 仓库里有什么（实测）

总量：`Conjectures\` 下 **15,818,306 行** Lean；全树 `axiom` 行 **0**、`sorry` 仅 **24** 处。
风格是「按文献切砖 + 具名输入组装」：实测有 **243 个** `def …Input/Statement/Hypothesis : Prop`
形状的具名前提（含 `Cuts\Refute*` 对抗任务，数量级参考）。

### 2.1 直接对口的三个文件（这是本次调研的核心证据）

| 文件 | 内容 | 状态 |
|---|---|---|
| `Conjectures\Goldbach\Li2026\ApDistributionOfL21.lean` | `def L21Input : Prop`（:53）＝ l21 的**全模数加强版**；`theta_l21_value : 19101/32000 = 0.59690625`（:60）；`apDistributionSum_of_l21`（:71）、`sieveRemainderBound_of_l21`（:87）**真证**（纯求和比较） | l21 本体**未证**，仅接口；docstring 明确写「具名输入，不证」并把全模数版标为「仅内部脚手架，不得对外陈述」 |
| `Conjectures\Goldbach\Li2026\L21SmallModulus.lean` | 论文**原形态** `L21SmallInput`（:47，只对 `q \| P(N^{1/500})` 求和）、`L21SignedInput`；`smoothModulus`/`smallSmoothPrimes` 定义 | 同为具名输入，未证 |
| `Conjectures\Goldbach\Li2026\LichtmanTheta.lean` | `mu1 = 25/128`、`thetaLevel`（:35，分片 ϑ₁）、`psi`、`w3`、`theta3`（:47，八项 max）；12 条引理全是 `norm_num`/`linarith` 级 | **已有且真证**，但只是**数值包络**，不是分布定理 |

即：**l21 在仓库里的地位 = 唯一未证前提**。`ApDistributionOfL21.lean` 自述「`L21Input` 是唯一未证前提，
其余全部真证」；Li2026 目录下 grep `L21`/`ApDistributionSum` 命中 10 个消费方文件
（`S1Parametric*.lean`、`S1BjsAssembly.lean`、`S3Expansion.lean`、`External.lean` 等）。

### 2.2 谱/Kloosterman 侧（第二重要证据）

- `Conjectures\Goldbach\SpectralLargeSieveAndDeshouillersIwaniec\`：**52 个文件、约 1.0 MB**，
  含 `PoincareSeries.lean`、`PoincareL2.lean`、`Resolvent.lean`、`SpectralGap.lean`、`KloostermanLargeSieve.lean`、
  `GammaFactor.lean`(26 KB)、`KernelMellin*.lean`(6 个)、`Gap2DCusp.lean`(37 KB)、`NormBounds.lean`(58 KB)。
  **但** `Main.lean:19` 的落点是 `def SmallXBoundStatement : Prop`，随后
  `conj4_of_smallX`(:77)、`target_of_smallX`(:148) 都以它为假设。
- 同类砖块：`DeshouillersIwaniec1982KuznetsovModulusSumOneSixth.lean`（真正的内容是 `divisor_card_le_rpow`、
  `kl_weil`、`hardKl_*` 等**砖**，末行才是以 `Conjectures.Goldbach.…` 命名的定理）、
  `Bfi1986BezoutKloostermanModulusReciprocity.lean`、`Dfi1997*`（4 个）、`BettinChandee2018TrilinearKloostermanFractions.lean`、
  `BlomerPascadi2026BilinearKloostermanExceptional.lean`。

### 2.3 需要更正的两条既有印象（实测反证）

1. `Conjectures\Goldbach\LichtmanPascadi2024GlnRankinSelbergDensity.lean`
   ——**文件名不等于内容**。该文件（10 KB）实际只证了一条初等代数命题
   `some_power_sum_ne_zero`（非零向量的连续幂和块不全为零，用插值多项式），
   与 GL(n) Rankin–Selberg 密度**无关**。不能拿它当「GL(n) 已有」的证据。
2. BV（`ChenProgressionsNThirtieth\PrimeBV.lean`，74 KB，0 sorry）确实从
   `max_prime_bv_weighted`(:~1050) → `max_prime_bv_unweighted`(:1061) → `grid_psi_bv`(:369) 一路推到
   `OAI.LargePrimeGaps.roughFifthBVSubHalf`。但**该标识符在全树只有使用点、没有定义**
   （`lean\` 下 grep 仅 `Conjectures\Cuts\*`、`Archive\*` 等约 40 处调用），
   定义在树外的导入模块里，**本次只读约束下无法审计它是否 axiom-free**。
   所以「仓库已有 BV(σ<1/2)」这句话的强度应降级为「已接到一个不可见的外部 BV 黑箱上」。

---

## 3. 缺口清单：从现状走到 l21 必须补的具名命题

| 缺口（命题名） | 数学内容一句话 | 仓库现状 | 档位 |
|---|---|---|---|
| **Kim–Sarnak 界** θ ≤ 7/32 | Selberg 特征值/Ramanujan–Petersson 的最优已知界，经 GL(4) 外平方提升 + Rankin–Selberg L 函数 | **完全没有**；7/32 只作为字面常数出现在 `LichtmanTheta.lean` 注释里 | **>5000**（且需先有自守表示论） |
| **自守表示基础**（GL(2) 尖点表示、Whittaker、L 函数、函数方程） | Kim–Sarnak 与谱大筛的共同底座 | 0（Mathlib 0） | **>5000** |
| **Kuznetsov 迹公式** | 谱侧（Maass 形式 Fourier 系数）与算术侧（Kloosterman 和）的等式 | Mathlib 0；仓库有 Poincaré 级数/留数/Γ 因子砖块，主式未成 | **>5000** |
| **谱大筛（DI 型）** | `∑_q ∑_{c} |…|²` 的上界，Lichtman `thm:largesieve`（tex:1980） | 仓库以 `SmallXBoundStatement` 具名输入形式存在，**未证** | **>5000** |
| **Kloosterman 和 Weil 界 + 分式形式** | `|kl(m,n;c)| ≤ τ(c)√c·gcd`，及 Deshouillers–Iwaniec 分式定理 DI5/6/7/10/11/14 | 有 `kl_weil`、`Dfi1997*` 等**单点砖**，无组装 | 1000–5000 |
| **五线性 Kloosterman 形式估计** | Lichtman `thm:DI12`（tex:293）及其推广，谱大筛之后的核心输入 | 无对应文件 | **>5000** |
| **well-factorable 主命题** `prop:MainProp` / `prop:lvlalpha1` | 对 λ̃±(q) 加权、`q ≤ x^ϑ`、`(q,a)=1` 的 `π(x;q,a)` 误差 ≪ x(log x)^{-A}；含 `b=p₁⋯p_r` 分层与 Chen 切换 | **无**；仓库只有论文形态的 `L21SmallInput` 这句话本身 | 1000–5000 |
| **ϑ₁(t)、ϑ(t₁,t₂,t₃) 分片包络与平衡点 μ₁** | `min((1+t)/2,(1-(3/2-2θ)t)/(1+θ),1-(αθ+3t)/2)` 及其八项 max 版本 | **已有真证**（`LichtmanTheta.lean`，118 行） | **<200** ✅ |
| **l21 的 r=0 / u=1/500 落地** | 把上式特化到 `q | P(N^{1/500})`、`q ≤ N^{19101/32000}` | **已有**（`L21SmallModulus.lean`） | **<200** ✅ |
| **S1 Buchstab 展开与下界 12.902021** | `500f(500ϑ)−∫…F(…)/t dt + …` 的数值比较（main.tex:374-390） | 仓库 `S1ParametricSum.lean`(46 KB)、`S1Parametric*.lean`、`Numeric.lean`、`Thresholds.lean` **已有骨架**，但依赖 `ApDistributionSum θ` | 200–1000 |
| **大筛/Pólya–Vinogradov/Burgess 特征和基础设施** | 任何 `log` 幂次 saving 的通用工具 | Mathlib **0**；仓库有具名文件但同为条件式 | 1000–5000 |

**合计粗估**：l21 全链真实需要的新增代码量 ≥ 3–5 万行，其中 80% 集中在表中前五项（谱/自守侧）。

---

## 4. 判定的实测依据

- **(A) 被排除**：`Conjectures\` 已有 1581 万行、几乎零 sorry，若 l21 只差 5000 行，仓库不会把它
  留成 `def L21Input : Prop` 并在 docstring 里写「具名输入，不证」。更硬的证据：
  连**水平只有 1/2 时代**的 BV，其入口 `roughFifthBVSubHalf` 都在树外不可见（§2.3）。
- **(B) 被排除（对 l21 字面形态）**：仓库把 Deshouillers–Iwaniec 谱大筛自己都留成
  `SmallXBoundStatement`（`SpectralLargeSieveAndDeshouillersIwaniec\Main.lean:19`）——
  也就是说 (B) 级那 1–2 万行**恰好就是这块还没做的部分**；而即便补完它，也只到「Kuznetsov + 谱大筛 + 五线性估计」，
  仍缺 Kim–Sarnak 才拿得到 0.5969。
- **(C) 成立的理由，三条实测支撑**：
  1. 水平 0.5969 的来源是 `main.tex:161` 的 `θ₁=7/32`（Kim–Sarnak），公式
     `(5-4θ)/(8-6θ) = 66/107 ≈ 0.617`（Lichtman `thm:Factorable`，tex:271-286），
     Li 的 19101/32000 是该族的数值优化点（`main.tex:166`、`main.tex:383`）。
  2. 该定理在 Lichtman 原文里**没有证明**：`prop:lvlalpha1`（tex:1633）的 proof 只有一句
     「This follows just as in the proof of [Ltwin, Proposition 5.4]」——真正的解析内容在另一篇论文里，
     且依赖 Kuznetsov（tex:1951）、谱大筛（tex:1980）、DI 六条定理（tex:2040–2400）。
  3. Lean 侧三处全空：Mathlib `Kuznetsov`/`automorphic`/`large sieve` 命中 **0**；
     仓库同三项命中 **0**（`SmallXBoundStatement` 是输入不是证明）；
     唯一名字像 GL(n) 的文件内容是一条幂和引理（§2.3）。

---

## 5. 给用户的白话结论（≤200 字）

**做不出来，卡在「θ=7/32」这一条上，不在工程量大。** 仓库已经把你论文里 l21 之外的链条都搭好了：
包络函数 ϑ₁/ϑ(t₁,t₂,t₃) 真证、论文形态的输入接口写好、S1 的 Buchstab 展开有骨架；
l21 本体则被明确写成一句「具名输入，不证」。

要真复现它，得先有 Kuznetsov 迹公式 + 谱大筛 + Deshouillers–Iwaniec 型 Kloosterman 估计
（这块仓库有 52 个文件在啃，属「难但可做」），再有 Kim–Sarnak 的 θ≤7/32
（要 GL(2) 自守表示 + Rankin–Selberg，**Mathlib 和仓库都是零**）。后者是 0.5969 这个数字的唯一来源，
绕不过去。量级：不是两周，也不是两万行，是「自守表示论那一层从零起」——数万行、且没有现成基础设施可借。

**务实的替代**：把 l21 保留为参数化前提（θ 作变量），只把「θ ≤ 7/32」隔离成一条数值假设，
这样能立刻证出「l21 成立 ⇒ S1 下界 12.902021」的完整蕴含链（这部分仓库已做到），
对外陈述时如实标注「条件于 Kim–Sarnak」。
