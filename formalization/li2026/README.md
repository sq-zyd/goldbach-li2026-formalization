# `formalization/li2026/` — 22 个 Lean 文件的原样快照（2026-12-12）

本目录是 2026-12-12 工作快照：把 **Li 2026**（*On Chen's theorem, Goldbach's conjecture and almost prime twins II*）§3–§4 的筛法层形式化到 Lean 4 / Mathlib 的全部文件，**原样拷贝，未改文件名、未改 import**。

## ⚠️ 这些文件不能在本仓库里直接编译

文件的 import 形如

```lean
import Conjectures.Goldbach.Li2026.Setup
```

这是**平台题仓**（`goldbach-work`）的模块路径，本仓库没有 `lakefile.toml`、也没有那棵 `Conjectures/` 树，因此 `lake env lean` 在这里会报 `unknown module prefix` / 找不到文件。

**想编译**：把本目录的 22 个文件原样放进平台题仓

```
goldbach-work/lean/Conjectures/Goldbach/Li2026/      ← 其中 21 个文件（Li2026/ 下同名）
goldbach-work/lean/Conjectures/Goldbach/             ← Li2026PaperImpliesFrozen.lean（顶层，import 路径不带 Li2026/）
```

然后在 `goldbach-work/lean` 下：

```powershell
$env:Path = "$env:USERPROFILE\.elan\bin;C:\Program Files\Git\cmd;" + $env:Path
$env:SSL_CERT_FILE = "<你的 cacert.pem>"
lake env lean Conjectures\Goldbach\Li2026PaperImpliesFrozen.lean    # 顶层
lake env lean Conjectures\Goldbach\Li2026\S3NumericBridge.lean      # 示例
```

工具链：`leanprover/lean4:v4.36.0`，Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（平台固定）。

> 注意：`lake env lean` **只做类型检查、不写 `.olean`**。若你改过被 `import` 的文件，先加 `-o .lake/build/lib/lean/<模块路径>.olean -i .lake/build/lib/lean/<模块路径>.ilean` 重编上游，否则下游会读到陈旧 olean（本项目踩过两次）。

## 性质

- **22 个文件 / 3564 行 / 173,200 字节**（工作区计数）。仓库内合计 173,199 字节：`Sieve.lean` 里唯一的一处 CRLF 被 Git 的 `core.autocrlf` 归一化为 LF，其余 21 个文件与工作区逐字节相同；这一处换行差异不影响编译。
- **全部 `sorry`-free**：源码里 `sorry` 一词只出现在注释/docstring 的「no `sorry`, no axioms」说明句中，没有一处 `sorry` tactic。
- **无新公理**：`#print axioms` 覆盖到的全部定理只依赖 `[propext, Classical.choice, Quot.sound]`（没有 `sorryAx`、没有自定义 `axiom`）。
- 数值一律写成整数分数（如 `12902021/1000000`），由 `norm_num`/`linarith` 收口；不用 `native_decide`、不用 `interval_cases` 猜点。

## 文件一览

「主定理」列是每份文件里最重要的那个声明；精确签名以源码为准。

| 文件 | 行数 | sorry-free | 主定理 / 关键内容 |
|---|---:|---|---|
| `Li2026PaperImpliesFrozen.lean` | 213 | ✔ | `paper_implies_frozen (h : paperThm) : Frozen`；`theta_unbounded`；`theta_ge_twinConst_mul_div` |
| `D12Bridge.lean` | 161 | ✔ | `D12_le_W_succ`（差一个 `N−p=1` 元素）；`honest_implies_frozen (paperThmHonest → Frozen)` |
| `Setup.lean` | 138 | ✔ | `PrimorialOdd`、`S`、`aSet`、`AD`；`primorialOdd_dvd`、`S_anti_z`、`S_eq_sum` |
| `Thresholds.lean` | 150 | ✔ | l31/l32 阈值链（`11.49 = 1149/100`、`1/2 − 3/11.49 = 183/766` 等）；`l31_regrouping` |
| `Assembly.lean` | 147 | ✔ | `combination_value = 7891266/1000000`（15 项合成）、`lower_aggregate`、`upper_aggregate`、`assembly_four_D` |
| `Buchstab.lean` | 241 | ✔ | `sifted`、`divA`、`S_succ`、`diff_card_eq`；`buchstabF`/`buchstabf`；`structure IwaniecSieveData` |
| `BuchstabIdentity.lean` | 72 | ✔ | `S_eq_sub_sum_removed`（两层 Buchstab）、`removed_eq_S_R_filter`、`S_eq_three_level`（三层） |
| `Interval.lean` | 96 | ✔ | `removed`、`S_N_step`、`S_N_eq_sum`（区间和迭代）、`S_R_eq_sum`、`natPow_lt_iff_rpow` |
| `SieveReal.lean` | 210 | ✔ | `primorialOddR`、`S_N`、`S_R`、`S_R_eq_S_ceil`、`S_R_eq_sum_indicator` |
| `Interface.lean` | 233 | ✔ | `NumericEvaluations`（15 个常数接口）、`L31Combination`、`S1of`/`S2of`/`S3of`、`numeric_evaluations_to_bounds` |
| `External.lean` | 202 | ✔ | `Thm11Inputs`（17 字段）、`fourD_ge_of_inputs`、`D12_ge_of_interface` |
| `S1S2Expansion.lean` | 169 | ✔ | (13)(14) 全素数口径：`S1of_allOdd_eq_expansion`、`S2of_allOdd_eq_expansion` |
| `S1UpperChain.lean` | 176 | ✔ | 上界 `S1of_le_main_add_err : S1of N ≤ s1Main N + s1Err N`；通用桥 `S_R_le_S_C`；`S1LowerBound`（(17) 前提）；主项 = `#𝒜·∏(1−1/(q−1))`；16 条声明 |
| `S2UpperChain.lean` | 106 | ✔ | 上界 `S2of_le_main_add_err : S2of N ≤ s2Main N + s2Err N`；`inv_pred_sub_inv`（`1/(q−1)−1/q=1/(q(q−1))`）；`S2LowerBound`（(18) 前提）；10 条声明 |
| `S3Expansion.lean` | 215 | ✔ | (15) 全素数口径：`S3of_eq_expansion`（精确等式）、`S3of_le_expansion` |
| `SieveCop.lean` | 128 | ✔ | `𝒫(N)` 筛集层：`primorialCop`、`siftedCop`、`S_C`；`siftedCop_succ_of_not_coprime`（与旧层唯一实质差别） |
| `S1S2ExpansionCop.lean` | 261 | ✔ | (13)(14) `𝒫(N)` 口径：`S1ofC_eq_expansion`、`S2ofC_eq_expansion`；`S_C_eq_sub_sum`、`S_C_eq_expansion3` |
| `S3ExpansionCop.lean` | 248 | ✔ | (15) `𝒫(N)` 口径：`S3sumC_eq_expansion`（`S₃ = LO − MID + HI`，`k ≥ 11.49` 为参数）、`S3ofC_eq_expansion` |
| `S3BoundExpr.lean` | 101 | ✔ | (16) 表达式层：`LichtmanInput`、`chenC`、`branch1`、`branch2`、`s3integrand`、`s3main`、`S3bound`、`S3bound_eq` |
| `S3NumericBridge.lean` | 110 | ✔ | `structure S3Certificate`、`s3_le_constant`（`S₃ ≤ 10.436523·c`，条件于 B3/B4）、`s3_weight_exceeds_final_constant` |
| `S3Bound.lean` | 47 | ✔ | 平凡上界 `S_R_le_card`、`S3of_le_triv` |
| `S3Selberg.lean` | 147 | ✔ | 调和和上界 `AD_card_le`、`sum_range_inv_eq_harmonic`、`S3of_le_harmonic` |
| `Sieve.lean` | 152 | ✔ | `primorialOdd_succ_ite`、`dvd_primorialOdd_lt`、`card_le_S_add_sum`、`S2of_le_S1of` |
| `HhTable.lean` | 154 | ✔ | 论文 `main.tex:411-477` 的 `H`（28 段）/ `h`（30 段）分段数值表 |

**口径（2026-12-12 15:05）**：`S1of`/`S2of` 现在按论文 `main.tex:286` 的 `𝒫(N)` 口径（即 `S_C`，筛素数满足 `(p,N)=1`）；旧的「全奇素数」口径保留为 `S1of_allOdd`/`S2of_allOdd`，并有 `S1of_allOdd ≤ S1of`、`S2of_allOdd ≤ S2of`。

## 与仓库其它快照的关系

- 仓库根的 `Li2026/`（9 文件）是 2026-12-11 的**部分**快照（段 A 之后的早期版本），保留作历史。
- 本目录是 2026-12-12 的**完整 22 文件**快照，**以本目录为准**。
- 文档见 `../../docs/`：编码对齐表、状态总表、S₃ 数值体检报告。

## 诚实声明

这些文件证明的是「论文的 §4 组装与 §3 的展开恒等式」，**不是李论文本身**。论文的三条筛法输入（`S₁ ≥ 12.902021`、`S₂ ≥ 6.533916`、`S₃ ≤ 10.436523`，依赖 `l21`/`l22` 的分布水平、Iwaniec 线性筛与 Chen 双筛）仍是**显式假设**，主结论因此是条件式 `paperThm(Honest) → Frozen`。详见 `../../docs/STATUS-weakchen-20261212.md`。
