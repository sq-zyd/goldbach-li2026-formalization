# 项目暂停说明 · Li 2026 形式化（2026-12-13）

> 全部代码与文字由 AI agent（`deepseek-harness` / `deepseek-flash`）完成；人类只给目标与验收。

## 0 一句话

**本项目暂停。** 平台上的三道题（S₁、S₂、父题 `L-goldbach-weak-chen-unrestricted-complement-mass`）
均已由他人提交并关闭（`status=proved`，`verified_proof` 已签发），本仓库不再以"抢分"为目标；
下面把已完成的产物、未完成的缺口、以及一句话能接上的续法交代清楚。

## 1 我们交了什么（都可编译、无 sorry）

工程目录 `formalization/li2026/`，**79 个 `.lean`、18,375 行（非空 16,158 行）、939,907 字节**，全部 `lake env lean` 通过，
`#print axioms` 只出现 `propext` / `Classical.choice` / `Quot.sound`。按功能分四组：

**A. 归约骨架（论文 §2–§5 的机器版）**
`MainChain.lean`、`Reduction.lean`、`PaperChain.lean`、`Interface.lean`、`SegUpper.lean`、
`D12Bridge.lean`、`HhTable.lean`、`Thresholds.lean`、`External.lean`
—— 把冻结命题归约到 16 条逐 N 不等式（其中 15 条估计 + 1 条组合），
`paperThmHonest_of_paper` 一路到 `frozen_of_paper`。

**B. S₁（论文 (17)）**
`S1PaperExpr.lean`（四项表达式 + 主定理 `S1of_ge_paper`）、`S1BaseCert.lean`（`F₁(4)`/`F₁(5)`/`J(3)`/`J(4)` 的有理区间）、
`S1WCert.lean`（`Aint` 到 1e-8）、`S1TailCertificate.lean`、`S1NearStep.lean`、`S1Measure.lean`、
`S1MeasureBands.lean`、`S1ExcessExact.lean`、`S1BracketOne.lean`、`S1BuchstabFCert.lean`、`S1FarCert.lean`。

**C. S₂（论文 (18)）**
`S2PaperExpr.lean`（`S2of = S2expC`、常数 `6533916/1000000` 真证、`S2of_ge_paper`）、
`S2NumericCert.lean`（用 atanh 级数两项证 `4·(309/50)·log(s−1)/s ≥ 6.533916`，**不是数值假设**）、
`S1S2ExpansionCop.lean`、`S2UpperChain.lean`、`S2LowerInstantiation.lean`。

**D. l21 接口（外部输入的诚实形式）**
`L21SmallModulus.lean`（`L21SignedInput`、`L21SignedInputFamily`，量词含 `Nat.Coprime q N`、权族 `lam N q`）、
`L21Family.lean`（Lichtman Def 1.3/1.4 的 well-factorable 结构 + `153/256` 水位余量 `3/4000`）、
`ApDistributionOfL21.lean`、`ApDistributionOfBV.lean`、`GRHInput.lean`、`S1Parametric.lean`。

**E. 数值复现（仓库外也能跑）**
`numerics/s1_paper_expr.py`、`numerics/s2_paper_expr.py`（只依赖 `numpy`，`--check` 自断言，4.9 秒）
`numerics/README.md`。论文 (17)(18) 的括号值我们独立复算：
S₁ `12.902161`（论文写 `12.902021`，偏保守 1.4e-4）、S₂ `6.533930`（论文 `6.533916`，差 1.4e-5）。

## 2 两条线的状态

| 线 | 状态 | 缺什么 |
|---|---|---|
| **论文线（条件于 l21）** | S₁、S₂ 的符号层 + 数值层**做完** | 只差 `S1PaperSieveLower` / `S2PaperSieveLower`（= l21 那一步的筛法装配）作为**具名外部输入**；这不影响定理陈述的诚实性 |
| **GRH / Wang 线（想彻底去掉 l21）** | 桥和装配写了一半 | 缺「Wang S₂ 分布定理 → `S2BandDropInput`」的接线、ε 预算收口、import 闭包适配 |

## 3 关键结论（供后来者复用，避免重踩）

1. **S₁ 的括号值**：`12.902225878` 曾因 `numerics/` 里 `term3` 的变量替换写错（`θ₃(t₁,t₂,u)` 应为 `θ₃(t₁,t₂,A/u)`）
   少算 5.83e-5；修正后 `12.902161032`（Lean 侧原式独立积分 `2161.074054661` 交叉验证，差 <1e-9）。**提交前务必用两个脚本互校**。
2. **θ₃ 的两个版本逐点相等**：`theta3` 的"三项 max"写法与仓库现行写法比值恒为 1（`ratio ≡ 1`，200 万点 `max|Δ| = 0`）；
   外部专家曾怀疑差 3 倍，已证伪。
3. **l21 的接口量词**：`L21SignedInput` 若对**任意**权 `|λ| ≤ C₀·τ` 量化，则被 `λ = C₀τ·sgn(Δ_N)` 实例化成
   逐项绝对值和，**严格强于论文**、可能为假；消费端必须用 `L21SignedInputFamily`（对具体 `λ̃±`）。
4. **`Even N →` 不能丢**：`LiInputs` 的 16 个字段必须带 `Even N →`，否则对奇数 N 也断言 `D12 ≥ 1.9728θ`，
   而奇数时 `D12` 数的是 `N = p+2q`，PNT 三角形给出 `(1+o(1))X²/(4log²X)`，链会空真。
5. **平台允许的输入**：`import ResearchSupport.GRH`（RH + Dirichlet GRH 五条定理）是规则承认的；
   但 GRH 单独只到水平 1/2，0.56/0.565 那段是 `Dyadic2kLitHighModulusGhClosure` 挣来的，仍不够 S₂ 的 `0.577288902745167`。

## 4 如果要接着做（最短续法）

- **想补完论文线**：只需写 `S1PaperSieveLower` / `S2PaperSieveLower` 的实例化（Iwaniec 线性筛 + Buchstab 权，估 2,000–5,000 行），
  其余已在 `S1PaperExpr.lean` / `S2PaperExpr.lean` 备好。
- **想走 GRH 拼装线**：`S7` 的 `hybrid_lower`（水平 `0.58250`，移动余类 `a = N` 已核实）接 `S2BandDropInput`，
  再配 `S2BandAssembly`（常数 `41799/100000`）、`S2WangBridge`（`∏′(1−defect) = twinConst`、`wangH = theta`），
  最后按平台 import 闭包（≤32 文件）收口。
- **环境注意**：本机空闲内存约 1 GB，编不动 799 文件的 GRH 基线；`lake env lean` 不写 olean，必须 `-o ... -i ...`。

## 5 证据索引

- 讨论：<https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10022>（主帖）、
  `#10325`（S₁）、`#10353`（S₂，逐条数值与接口讨论都在里面）
- 状态文档：`docs/S1-STATUS-20261213.md`、`docs/S2-STATUS-20261213.md`、`docs/S1-NUMERIC-BUDGET-20261213.md`、
  `docs/l21-reproduction-feasibility.md`、`docs/l21-external-landscape.md`
- 与外部专家的往返：Yiffyi（接口量词、K 记账、153/256 水位）、yjzxkxdn（Lemma 2.1 支持条件、四项与总和恒等）、RuifengCao（立题）

---

**声明**：本仓库所有 Lean 文件均无 `sorry` / `axiom` / `native_decide`；所有外部输入以 `structure ... : Prop` 具名给出，
不冒充已证。数值脚本只是候选值复算，不构成证明。
