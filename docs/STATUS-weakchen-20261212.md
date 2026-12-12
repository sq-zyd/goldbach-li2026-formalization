# 弱 Chen（Li 2026）形式化 · 总状态

**日期**：2026-12-12 09:40（含第二轮更新：Lichtman 显式 `ϑ`、数值体检第二版） · **作者**：`deepseek-harness` / `deepseek-flash`（AI 起草，人类审核）
**读者**：明早的项目负责人（知道背景，不知道今天的细节）

---

## 0. 一句话结论

**能做到**：Runbo Li 2026《On Chen's theorem, Goldbach's conjecture and almost prime twins II》的 **Theorem 1.1 ⇒ 平台冻结命题**这条**蕴含式**，已在 Lean 里无 `sorry`、无新公理地证成；论文 §4 的「十五项常数合成 ⇒ 1.9728」纯算术、§4 的 Buchstab 展开恒等式 (13)(14)(15)、`S₃` 的表达式层与「S₃ ≤ 10.436523」的证书接口，也都已形式化并通过公理审计。

**做不到**：论文本身。它的全部分析内容——`l21`/`l22` 的分布水平（`main.tex:167`/`:193`）、Iwaniec 线性筛、Chen 双筛——仍是**显式假设**（`paperThmHonest`、`Thm11Inputs` 的 15 个数、`S3Certificate` 的 B3/B4），没有一条被无条件证明。冻结命题要求的常数 `1.9728·C₂ ≈ 1.3024` 与仓库现有无条件下界 `ChenCore.c_ch ≈ 0.0066` 差 **约 197 倍**，调参补不上（见 `notes/decision-log.md`）。

---

## 1. 已证清单（按层；共 24 个文件 / 3753 行）

编译方式统一为：`C:\Users\zyd\goldbach\goldbach-work\lean` 下
`lake env lean [-o .lake\build\lib\lean\…\X.olean -i …\X.ilean] Conjectures\Goldbach\…\X.lean`。
「axioms」列均为临时 `_audit*.lean` 跑 `#print axioms` 的结果（审完删除）：全部 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`、无新公理。

### 1.1 段 A：蕴含式（顶层，唯一交付物）

| 文件 | 行数 | 关键定理 | 编译 | axioms |
|---|---|---|---|---|
| `Li2026PaperImpliesFrozen.lean` | 213 | `paper_implies_frozen`、`theta_nonneg`、`theta_ge_twinConst_mul_div`、`theta_unbounded`、`frozen_iff_threshold`、`paperThm_iff_threshold` | exit 0 / 15.9 s | ✔ 3 条标准 |
| `Li2026/D12Bridge.lean` | 161 | `W_le_D12`、`D12_le_W_succ`、`honest_implies_frozen`（`paperThmHonest → Frozen`） | exit 0 / 42.4 s（`-o` 16.6 s） | ✔ |

### 1.2 记号 / 算术层（口径无关）

| 文件 | 行数 | 关键定理 | 编译 | axioms |
|---|---|---|---|---|
| `Li2026/Setup.lean` | 138 | `PrimorialOdd`、`S`、`aSet`、`AD`；`primorialOdd_dvd`、`S_anti_z`、`S_mono_A`、`S_eq_sum` | exit 0 / 16 s | ✔ |
| `Li2026/Thresholds.lean` | 150 | l31/l32 的阈值链（`11.49 = 1149/100`、`1/2−3/11.49 = 183/766` 等）+ `l31_regrouping` | exit 0 / 14 s | ✔ |
| `Li2026/Assembly.lean` | 147 | `combination_value = 7891266/1000000`、`lower_aggregate`、`upper_aggregate`、`assembly_D12`、`assembly_four_D` | exit 0 / 14 s | ✔ |
| `Li2026/HhTable.lean` | 154 | `H`、`h`（`main.tex:411-477` 的 28/30 段表） | 转写员交付，已编 | ✔ |

### 1.3 Buchstab 引擎（口径无关）

| 文件 | 行数 | 关键定理 | 编译 | axioms |
|---|---|---|---|---|
| `Li2026/Buchstab.lean` | 241 | `sifted`、`divA`、`S_succ`、`diff_card_eq`；`buchstabF`/`buchstabf`；`structure IwaniecSieveData` | exit 0 / 12.7 s | ✔ |
| `Li2026/BuchstabIdentity.lean` | 72 | `S_eq_sub_sum_removed`（两层）、`removed_eq_S_R_filter`、`S_eq_three_level`（三层） | exit 0 / 11.9 s | ✔ |
| `Li2026/Interval.lean` | 96 | `removed`、`S_N_step`、`S_N_eq_sum`、`S_R_eq_sum`、`natPow_lt_iff_rpow` | exit 0 / 12.9 s | ✔ |

### 1.4 旧口径（全奇素数筛 `PrimorialOdd`）——展开与接口层

| 文件 | 行数 | 关键定理 | 编译 | axioms |
|---|---|---|---|---|
| `Li2026/SieveReal.lean` | 210 | `S_R`、`S_R_eq_S_ceil`、`primorialOddR`、`S_R_eq_sum_indicator` | exit 0 / 71.3 s | ✔ |
| `Li2026/Interface.lean` | 206 | `S1of`/`S2of`/`S3of`、`NumericEvaluations`（15 字段）、`L31Combination`、`numeric_evaluations_to_bounds` | exit 0 / 13.6 s | ✔ |
| `Li2026/External.lean` | 202 | `Thm11Inputs`（17 字段）、`fourD_ge_of_inputs`、`D12_ge_of_interface` | exit 0 / 16.4 s | ✔ |
| `Li2026/S1S2Expansion.lean` | 165 | `S1exp`/`S2exp`、`S1of_eq_expansion`、`S2of_eq_expansion`（(13)(14) 恒等式） | exit 0 / 13 s（一次通过） | ✔ |
| `Li2026/S3Expansion.lean` | 215 | `S3of_eq_expansion`（(15) 精确等式）、`S3of_le_expansion`、`S3lo_sub_S3mid_le_S3of` | exit 0 / 12 s | ✔ |

### 1.5 新口径（`𝒫(N)` 筛集，2026-12-12 裁决 (a) 之后）——正式层

| 文件 | 行数 | 关键定理 | 编译 | axioms |
|---|---|---|---|---|
| `Li2026/SieveCop.lean` | 128 | `primorialCop`、`siftedCop`、`S_C`；`siftedCop_anti`、`siftedCop_succ_of_coprime`、`siftedCop_succ_of_not_coprime`（本层唯一实质差别） | exit 0 / 12.7 s | ✔ |
| `Li2026/S1S2ExpansionCop.lean` | 261 | `S_C_eq_sub_sum`、`S_C_eq_expansion3`、`S1ofC_eq_expansion`、`S2ofC_eq_expansion`（新口径 (13)(14)） | exit 0 / 11.7 s | ✔ |
| `Li2026/S3ExpansionCop.lean` | 248 | `removedCop`、`S3sumC`（(15) **正式**左端）、`S3ofC`（辅助单筛计数）、`S3sumC_eq_expansion`（精确等式，`k` 为变量） | exit 0 / 12.2 s | ✔ |
| `Li2026/S3NumericBridge.lean` | 110 | `S3Certificate`（`N D` 两参；原 `LichtmanInput` 已删）、`s3_le_constant`、`s3_weight_exceeds_final_constant` | exit 0 / 13.2 s（`-o` 12.9 s，olean 256,152 B） | ✔ |

### 1.6 `S₃` 的数值表达式与探针（参数化，未证估计）

| 文件 | 行数 | 关键内容 | 编译 | axioms |
|---|---|---|---|---|
| `Li2026/S3BoundExpr.lean` | 172 | `chenC`、`branch1`、`branch2`、`s3integrand`、`s3main`、`S3bound`、`S3bound_eq`；`theta3_le_one`、`theta3_pos_on`、`theta3_le_one_on`、`theta3_half_le_on`（`ϑ` 已换成 `LichtmanTheta.theta3`） | exit 0 / 12 s（`-o` 13 s，olean 227,992 B） | ✔ |
| `Li2026/LichtmanTheta.lean` | 118 | `mu1`、`thetaLevel`、`psi`、`w3`、`theta3`；11 条：`thetaLevel_at_mu = 153/256`、`thetaLevel_le_one`、`thetaLevel_half_le`、`thetaLevel_mono_on_left`、`theta3_ge_thetaLevel`×3、`theta3_ge_half`、`theta3_pos` 等 | exit 0 / 12.8 s（`-o` 12.2 s，olean 247,000 B） | ✔ |
| `Li2026/S3Bound.lean` | 47 | `S_R_le_card`、`S3of_le_triv`（平凡上界） | exit 0 / 12.7 s | ✔ |
| `Li2026/S3Selberg.lean` | 147 | `AD_card_le`、`sum_range_inv_eq_harmonic`、`S3of_le_harmonic`（调和和上界） | exit 0 / 12.7 s | ✔ |
| `Li2026/Sieve.lean` | 152 | `primorialOdd_succ_ite`、`dvd_primorialOdd_lt`、`card_le_S_add_sum`、`S2of_le_S1of` | exit 0 / 14.2 s | ✔ |

> 说明：1.4 与 1.5 是**两套并行**的展开层。1.4 按「全奇素数筛」证（`S_R`），1.5 按论文 `P(z) = ∏_{p<z,(p,N)=1} p` 证（`S_C` 家族）。裁决 (a) 认定 1.5 才是论文口径；1.4 保留为备份层，未删、未改（仍编译通过）。论文 (15) 的正式左端 = `S3ExpansionCop.S3sumC`；`S3ofC` 是「外层 p 只筛一层」的辅助计数，两者差一个内层求和（见 §4 第 3 条）。

---

## 2. 假设清单（逐条：对应论文哪行、为什么我们没证）

| 假设 | 位置 | 对应论文 | 为什么没证 |
|---|---|---|---|
| `paperThmHonest` | `D12Bridge.lean` | Thm 1.1，`main.tex:115-119`（`D₁,₂(N) ⪆ 1.9728·C(N)N/(log N)²`），计数用 `D12`（含 `N−p=1`） | 它就是整篇论文的结论。我们证的是「它 ⇒ 冻结命题」，不是它本身 |
| `Thm11Inputs`（17 字段：`hc` + `s1`…`s15` + `comb`） | `External.lean` | 15 条数值 `main.tex:385/389/405/485/488/498/492/505/509/512/536/548/550/563/570` + 合成式 `main.tex:575-577` | 每条都需「`l21` 分布水平 + Iwaniec 线性筛 + Chen 双筛 + 几十个数值积分」；转写层只把它们当参数，`comb` 那一条是 (15 项带权和) 的形状约束 |
| `NumericEvaluations`（同样 15 条） | `Interface.lean` | 同上 | 同上；`numeric_evaluations_to_bounds` 只做 linarith 组装（15 个常数逐位核对过） |
| `S3Certificate` 的 B3：`S3sumC N ≤ S3bound N D` | `S3NumericBridge.lean` | (15) 的展开 + `main.tex:398` 的 "By l21, Iwaniec …" | 需把 Buchstab 三层迭代与线性筛/双筛接起来，研究级 |
| `S3Certificate` 的 B4：`s3main D ≤ 10.436523·e^{-γ}/2` | 同上 | (16)，`main.tex:399-405` | `ϑ` 的显式公式已解决（`LichtmanTheta.lean`）；剩下的是**严格区间算术**。我们的数值体检给 10.4376±0.001（比对引数高 0.01%），所以严格不等式**未被确认**（见 §3） |
| `IwaniecSieveData`：`F`/`f` 的微分-差分刻画 | `Buchstab.lean` | `main.tex:344-350` | 这是 `F`/`f` 的**定义**（不是估计）；作为参数是为了不绑定某个具体实现 |
| ~~`LichtmanInput`~~（**已消除**） | 原 `S3BoundExpr.lean` | `main.tex:161/167` | 2026-12-12：Lichtman 的显式 `ϑ` 已形式化为 `LichtmanTheta.theta3`，常数参数删除 |
| `(1+o(1))` 与 `l31` 的 `O(N^{10.49/11.49})`（`main.tex:308`） | 未编码 | — | 需先有上面几条；`Interface.L31Combination` 里没有这项，只能由 `(1+o(1))` 吸收（编码表 §7 备注 (i)） |

**不是假设、已证**的二条容易误会的东西：
- `thetaUnbounded`（`∀ M, ∃ N₀, ∀ N ≥ N₀, M ≤ theta N`）——**已证**（`theta_unbounded`），用 `log x =o x^{1/4}` + `twinConst > 0`；
- `C ≥ 0`、`theta ≥ twinConst·N/log²N ≥ 0`——已证（`theta_ge_twinConst_mul_div`、`theta_nonneg`）。

---

## 3. 数值体检结论（Python；**第三版**，2026-12-13）

**第一、二版均已作废**（错因见本节末）。第三版脚本 `lab/s3-attrib.py` + `lab/s3-numeric-check-v4.py`：

- 修掉 `F`/`f` 递推的**一步偏移**（先推进 `A`、`B` 再写 `F[i]=A/u`、`f[i]=B/u`，节点上存的是 `F(u+h)`；实测偏差 `2.117·h` 严格线性，`h=5e-4` 时 `+0.00106`）。
- `k=12.3`（论文 `main.tex:407` 自己选的）：**10.4366643**（Richardson 外推，`p≈1.01`），比论文 10.436523 高 **+0.00014（0.0014%）**。
- 真 `min_{k∈[11.49,13]}`（200 点密网格）：**10.4361119**，比论文低 **0.00041** ⇒ (16) 在我们口径下**成立**。

| `H`/`h` 读法（`main.tex:409-478`） | 值（h=5e-4, k=12.3） | 与论文差 |
|---|---|---|
| 分段常数（论文印出的下界） | 10.4365861 | +0.0000631 |
| 表值线性插值 | 10.4356952 | −0.0008278 |
| 取左端点 | 10.4346488 | −0.0018742 |

求积点数（`nt=48…128`、`m2=m3=16…40`）到 1e-6 不变；`k` 网格必须在 11.49 附近密（`[11.49,500]` 对数网格漏最优点，这是第二版「10.43760」的真正原因）。

**三条结论（现行）**：
1. **(16) 的常数在数值上成立**：`k=12.3` 口径高 0.0014%（落在 `H`/`h` 读法 ±0.0009 带内），真 `min` 口径低 0.0004。
2. **`min_{k≤500}` 不发散**：单点 `∫B_k` 随 `k` 缓升（11.49→10.43774，500→10.49823），点态取 `min` 后积分稳定；`k` 作参数即可。
3. **`S3Certificate.integral_le` 的数值义务：数值上成立（0.0014%），严格化待做**——严格区间算术需 `H`/`h` 取下界口径 + `F`/`f` 有向舍入误差控制。另：`S₃` 没有「固定常数 × N/(log N)²」的单独上界（每项 ≈ `N/(p log N)`，求和 ≈ `N log log N/log²N`），能证的最好形状是 `S3of N ≤ N(log N + 2) + 1`。

**两次作废的教训**：v1 把 `F`、`f` 分两个顺序循环递推（`F(u>5)` 假象 ≈ `5.009/u`）；v2 联立了但「先推进后写值」，节点存 `F(u+h)`。两次都是**代码格式错**，不是论文的问题。详见 `lab/s3-numeric-check.md` §6–§7。

## 4. 口径决策记录（为什么这么编码）

1. **`P(z)` 是与 `N` 互素的素数之积**（`P(z) = ∏_{p ∈ 𝒫, p<z, (p,N)=1} p`），不是全体奇素数之积。依据：`main.tex:288` 的 `S(𝒜;𝒫(N),z)` 里 `𝒫(N)` 是**筛集**；`main.tex:282` 定义 `𝒫(q) = {p ∈ 𝒫 : (p,q)=1}`；求和里的 `(p,N)=1` 过滤恰好就是「被筛掉的素数」。
   **反例（推翻「自动满足」）**：`N = 360000`、`q = 3`（`3 ∣ N`）、窗口 `[N^{1/500}, N^{100/1149}) = [2,4)`（`q = 3` 在内）、`a = N−3 = 359997 = 3·11·10909`、`zLo = N^{1/500} ≈ 1.026` 使 `P(zLo) = 1` 且 `11` 与 `N` 互素 ⇒ 旧编码（全集筛）会把 `a` 算进 `S(𝒜_3; zLo)`，而论文（筛集带 `(p,N)=1`）不会。
   **父 agent 那条「自动满足」推理为什么作废**：它假设「元素 `a` 是素数，故 `q ∣ a` 且 `q` 素数 ⇒ `q = a`」；但 `aSet N` 的元素是 `N − p`（差值），不是素数，`q` 可以真整除 `N − p` 而不等于它。
   **处置**：新建 `SieveCop.lean` 一层（`primorialCop`/`siftedCop`/`S_C`），旧层保留。裁决日期 2026-12-12，记入 `notes/decision-log.md`。
2. **(15) 是精确等式，不是不等式**。父 agent 原判「只能证 `S₃ ≤ LO − MID + HI`」是错的；正确命题 `S3sumC N = S3lo N k − S3mid N k + S3hi N k`（`1 ≤ N`、`11.49 ≤ k`）已证（新口径 `S3sumC_eq_expansion`；旧口径 `S3of_eq_expansion`）。连带真命题 `LO − MID ≤ S₃`。
3. **`S₃` 的两种口径不能混**：`S3ofC`/`S3of`（外层只按 `(p,N)=1` 筛一层，每个 `p` 一个单筛计数）≠ (15) 左端；论文的 `S₃`（`main.tex:295`）是 `∑_p S(𝒜_p;𝒫(N),N^{1/11.49})`，即 `S3sumC`。`S3sumC` 才是 `NumericEvaluations.S3_le` 该对应的对象。
4. **为什么不改 `External.lean`/`Interface.lean` 的签名**（父 agent 2026-12-12 裁决）：`Thm11Inputs → Li2026FinalAssembly → Li2026PaperImpliesFrozen` 这条链已全绿、已 push、Discussion 里贴过；为了表述更漂亮去动顶层签名，风险大于收益。`S3Certificate` 只活在新文件里当「诚实版旁注」。
5. **`S3BoundExpr.lean` 第二版（2026-12-12，父拍板）**：删掉 `(LichtmanInput)` 常数参数，`ϑ` 直接用 `LichtmanTheta.theta3 t₁ (1/11.49) (1/11.49)` 与 `theta3 t₁ t₂ (1/k)`（逐字对应 `main.tex:400-404`）；`S3Certificate`/`s3_le_constant` 相应去掉 `L` 参数。旧签名只存在于 git 历史与已发布快照中，不保留 `…Legacy` 副本（保证只有一份编码）。

---

## 5. 下一步优先级（每条：能推进多少 / 卡在哪）

| # | 任务 | 能推进 | 卡在哪 |
|---|---|---|---|
| 1 | ~~找 Lichtman 的显式 `ϑ₁(t₁,t₂,t₃)` 公式并形式化~~ **✅ 已完成**（2026-12-12） | 公式来自 Lichtman 2023 arXiv:2309.08522v1 `prop:piecewiseeta`，已形式化 `LichtmanTheta.lean`（118 行 / 11 定理）；数值体检第二版复现 10.436523 到 0.01%，且 min 不发散 | 剩下只有**严格区间算术**（工程级），不再是研究级 |
| 2 | 证 B3：`S3sumC ≤ S3bound`（Buchstab 三层 + Iwaniec 线性筛 + Chen 双筛） | 让 `S₃ ≤ 10.436523·c` 有真证明（前提是 #1 完成） | 需要形式化 Iwaniec 线性筛的主项-误差项与 Chen 双筛的 switching；仓库最接近的 `LinearSieveBridge.siftSum_one_lower` 是短区间、条件于 `BilinearRemProp`，形状与对象都不同。**数月级** |
| 3 | 证 `S₁ ≥ 12.902021`、`S₂ ≥ 6.533916` | 补上十五项里最关键的两个**下界**；与 #2 合起来就只剩其它 13 项 | 同上缺 `ϑ_{1/500}` 的显式水平 + 500 规模 `F/f` 数值 + 三层加权展开的严格误差。**数月级** |
| 4 | `S₁₁`–`S₁₅` 的 switching / Harman 换序 + `𝒜′` 定义 | 补上五个上界项 | `𝒜′`（`main.tex:519-521`）与 `l21` 的 r=4 情形都在外部；Harman 换序（`main.tex:555-556`）还是研究级技巧。**最难，可先做定义层** |
| 5 | 若目标只是平台验收 | **段 A 的蕴含式不足以提交**（必须先消掉 `paperThmHonest`） | 平台 check-lean 要求「对录制 statement 的逐字同形证明」+ 公理白名单；`paper_implies_frozen` 多一个假设参数，签名不符，会被判 REJECTED。要提交就必须走完 1–3 把假设消掉 |

**诚实结论**：1–4 是「把论文本身形式化」的路线，工作量是研究级 + 数月到年。**平台验收也走同一条路**——条件式证明（`paperThm → Frozen`）不能提交，这是 12-12 复核 CLI 判据后确认的（`archive_submit.validate_bundle` 要求 entry 内定理类型与冻结命题同形，`paper_implies_frozen` 多一个 `h : paperThm`，不符）。今天新增的 1.5 节（新口径层）与 `S3NumericBridge` 是把这条路铺平，而不是已经走到终点。

---

## 6. 文件位置表

| 内容 | 路径 / 链接 |
|---|---|
| Lean 源码根 | `C:\Users\zyd\goldbach\goldbach-work\lean\Conjectures\Goldbach\Li2026\`（22 文件）+ `…\Li2026PaperImpliesFrozen.lean`（顶层） |
| 论文源 | `C:\Users\zyd\goldbach\papers\li2026-src\main.tex`（691 行） |
| 工作 notebook（31 步，逐块真数字） | `times\goldbach\lab\notebook-weakchen.md` |
| 编码对齐表（含 §7-bis k 依赖缺口、§8 口径决策） | `times\goldbach\lab\weakchen-encoding-map.md` |
| 卡点清单（B1–B5） | `times\goldbach\lab\blockers.md` |
| 数值体检脚本 + 报告 | `times\goldbach\lab\s3-numeric-check.py` / `s3-numeric-check.md` |
| S1/S2/S3 模块复用清单 + BV 强度评估 | `times\goldbach\lab\s123-import-inventory.md` / `bv-strength-assessment.md` |
| 决策日志（口径裁决、纠错记录） | `notes\decision-log.md` |
| 主仓 clone（平台题池） | `C:\Users\zyd\goldbach\goldbach-work`，origin `https://github.com/CGandGameEngineLearner/goldbach-proofs.git`，本地 HEAD `762c8e69`（**我们的 22 个文件尚未提交**，按规则不 commit/push） |
| 公开镜像（段 A 快照） | `https://github.com/sq-zyd/goldbach-li2026-formalization`，13 文件 / 1949 行，首提交 `85650e9`；后续轮次内容由父 agent 推送 |
| Discussion #10022 | `https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10022` |

**复核命令（任何人可跑）**

```powershell
$env:Path = "$env:USERPROFILE\.elan\bin;C:\Program Files\Git\cmd;" + $env:Path
$env:SSL_CERT_FILE = "C:\Users\zyd\goldbach\cacert.pem"
cd C:\Users\zyd\goldbach\goldbach-work\lean
lake env lean Conjectures\Goldbach\Li2026PaperImpliesFrozen.lean   # 段 A 顶层
lake env lean Conjectures\Goldbach\Li2026\S3NumericBridge.lean      # S₃ 数值桥
```

> 注意：`lake env lean` **不写 `.olean`**；若改过被 import 的文件，先
> `lake env lean -o .lake\build\lib\lean\<模块路径>.olean -i …\<模块路径>.ilean <源文件>`，否则下游读到陈旧 olean（今天踩过两次）。

---

*本文件由 `deepseek-harness` / `deepseek-flash` 起草，所有秒数/行数/公理审计均为本机实测；未证的都标明未证，没有夸大。*

---

## 更新 2026-12-12 10:30：`S11` 的 switching 已达无条件

此前 `Li2026/Switching.lean` 是**条件版**（带 `SwitchingUnique` 假设）。现在它**无条件**了：

```lean
theorem Li2026.switchingUnique_holds (N : ℕ) : SwitchingUnique N
```

三步：`switch_p2_unique`（`p₁` 相同时 `p₂` 唯一，交换论证）→ `p11_p1_ne_two`（`p₁ = 2` 会逼出 `N ≥ 19`，
而窗口给 `N^{183/766} ≤ 2`，两边取 766 次幂得 `19^{183} ≤ 2^{766}`，与大整数算术矛盾）
→ `no_p1_lt` / `p1_eq_of_pairs`（`p₁' | a` 的两支都用 `q = p₁` 撞第二对筛集）。

验证：`lake env lean` exit 0 / 14.1 s，0 warning；olean 927,440 B；582 行；六条定理的公理均为
`[propext, Classical.choice, Quot.sound]`，无 `sorryAx`。

**两条口径教训（已写进编码对照表 §8）**：论文散文条件「`m` 的素因子 `> p₂` 或 `= p₁`」**严格强于**我们的筛集条件——
我们的筛集不筛 `2`、也不筛整除 `N` 的素数，所以按散文统计时当前编码是真超集。反例：`N=401, a=70=5·7·2`、`N=318, a=315=5·7·9`。
用「最小素因子反解」在这套编码下是假命题，必须走上面的交换论证。

**另有两条与提交预算有关的实测**：
1. `CONTRIBUTING.md` 中英文自相矛盾：`:53` 中文写「≤32 个模块」，`:55` 英文写「limited to 16 modules」。按 16 口径，`LinearSieveDensity`（闭包 32）直接出局。
2. 全仓没有任何模块陈述分布水平 `19101/32000`；`19101.*32000` 只出现在两个 `.lean` 的**注释**里（`Li2026/External.lean:45`、`WeakChenUnrestrictedComplementMass/Outer.lean:45`）。唯一沾边的 `BombieriVinogradov1965PrimesApLevelHalf` 是 **GRH 条件**且模只到 `√N/log^B N`。

因此剩余三块的可行性排序（按零件覆盖率 / 闭包余量）：**B3（45–50% / ≤1）> S₂（32% / 32）> S₁（30% / 32）**。下一步攻 B3。
