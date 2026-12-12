# S₁/S₂ 的下界：三条路走到尽头，全部撞在同一座山

日期 2026-12-12 · 状态：**判定完成，不再试探** · 相关提交 `4ffacc9` `dac7a27` `eb242e4` `ec5f44c` `3ef289f` `2f52e44`

## 一句话

S₁ ≥ 12.902021·θ(N) 与 S₂ ≥ 6.533916·θ(N)（论文式 (17)(18)）在我们目前的器材下**无法无条件证成**；三条可行路线分别撞在 π 精度、σBV < 1/2、eulerProd/li₂ 显式精度上，而这三者是同一件事的三个投影：**显式素数定理**（零无区域 + 显式误差项）。

## 已经做完的部分（不是空手）

| 层 | 文件 | 状态 |
|---|---|---|
| S₁ 是筛计数 | `SieveLowerBridge.lean` | 已证：`aSet` 是素数镜像、`siftPrimes N 1 z` 与筛集一致、`S_C = bjs sieveCount` |
| BJS 下界可实例化 | `SieveLowerInstantiation.lean` | 已证：`qSmall ∪ pLarge` 覆盖、`log N/log z = 1149/100`、`z² ≤ N`、`S1of = sieveCount`、`S1LowerBoundEv_of_bjs` |
| S₂ 同构 | `S2LowerInstantiation.lean` | 已证：`309/50`、`z² ≤ N`、`S2LowerBoundEv_of_bjs` |
| f 的显式下界 | `BuchstabLower.lean` | 已证（无条件）：`e^γ ≥ 1.7664`；`f(s) ≥ 19/20` for `s ∈ [5.6,5.8]` |

## 三条路的死因（都带数字）

**路 A：直接套论文式 (17)(18) 的常数。** 需要在 `D = N`（即 `s = 11.49`）处用 BJS 下界。但仓库能压余项的分布输入只有 `σBV = 1/30 + θ < 1/2`（`Assembly.lean:28-34`），经 `PrimeBV.max_prime_bv_weighted` 只覆盖模数 ≤ `N^{σBV}`，故 `s ≤ σBV/(100/1149) ≈ 5.7447`。**这是硬上限，与 cut 表无关。**

**路 B：把主项用真实质量 `card` 写，绕开 π。** 被证伪：`riRemX`（`SieveDirectAux.lean:448-451`）里是真实 AP 计数，取 `X = card` 后退化成 `Σ|π_d(N) − g(d)π(N)|`，仓库里没有任何 `|π − li₂|` 的定理；Chebyshev 只给 30% 误差，代进去余项比主项还大（公比 1.9 且 ∝ log N）。顺带：该形状常数上限只有 `log 2 · 12.902339 · bracket(1/74) = 8.9186 < 8.94`。

**路 C：粗常数 12.5（X = li₂，任意 z）。** 审计结论：cut 表不用碰（`lower_explicit_with_X` 的 z/D/Q/P' 全自由），但**退路为零**——最可能翻车的两段（`eulerProd` 数值化要 `log z ≥ (mertensC+1)/δ`，δ=0.01 时 `N₀ ≈ e^{16000}`；`li₂/(N/log N)` 要控在 1% 内）都需要显式 PNT 级输入；两处降为具名前提后常数从 12.5 掉到 12.0，**比现有的具名前提 12.902021 更弱**。故不投。

## 差什么才无条件

1. **显式 PNT**：`|π(x) − li₂(x)| ≤ c·x·exp(−a√(log x))`（de la Vallée Poussin 型）+ `li₂(x)/(x/log x) → 1` 的量级控制。仓库现状：`RosserSchoenfeld1962ExplicitPiBounds/Proof.lean` 是 RH 条件版（`:1386 proof_from_rh`），Chebyshev 只有 `ψ ≥ (log2/3)x` 一类弱档。建成估 3,000–6,000 行。
2. **分布水平 > 1/2**：等价于 `l21`（`main.tex:161-191`，`19101/32000`），由 Kim–Sarnak `θ₁ = 7/32` 决定，走 GL(n) Rankin–Selberg；BV 的 `σ < 1/2` 是另一条管线，调常数无法逾越。估 1,000+ 行。

两者都是**月级**，且都是一次接住 S₁、S₂、B₃ 三条线的公共前置。

## 结论

现有产物作为「论文 ⇒ 平台冻结命题」的归约是完整且机器验证的（`Reduction.frozen_of_all_premises`，7 条具名前提）；作为**无条件**证明则缺上面两座山。把 S₁/S₂ 继续当具名前提是诚实且完备的，不该再用「再试一个常数口径」的方式去绕。
