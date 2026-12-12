# 第 78 步 Phase 5：粗常数版 S₁（X = 真实质量）第 1 步判定 —— 否

日期 2026-12-12 · 只用读档，未新建 Lean 文件（按「第 1 步不过即停」规则）

## 结论

**`X := (aSet N).card` 这条路在第 1 步就不成立。**
`riRemX` 在 `X = 真实质量` 时**不会**退化成「可被 BV 压住的 AP 偏差」，
而是退化成需要 **|π − Li₂|** 的对象；仓库里没有任何 |π − Li₂| 的定理，
Chebyshev 只能给 30% 误差，代进去余项比主项还大（见 §2 的数量级）。

同时发现一条**更正路线**（不是本轮要做的，但比原方案好）：
`X` 应取 `Li₂(N)`（即仓库里的 `X_e`），此时余项**已经**被无条件压到
`C·N/log⁹N`，主项是 `Li₂·eulerProd ≈ 12.902·θ`，**没有 log2 折损**。
原方案的 8.94 是「X=card + π≥log2·N/logN」才出现的，而那条路正好走不通。

## §1 `delta = 0` 假设为什么错

`riRemX`（`SieveDirectAux.lean:448-451`）：

```
riRemX I a g X Q P' W =
  ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter W,
    | sieveDivMass I a (∏ p ∈ S ∪ T, p) − g (∏ …) * X |
```

取 `X = card(aSet N) = π(N)`（真实质量）时，`delta = 1 − X/π = 0` 只说明
**主项** `X·eulerProd` 没用 Li₂ 做代理；但 `riRemX` 里 `sieveDivMass` 是**真实 AP 计数**，
于是 `|mass(d) − g(d)·X| = |π_d(N) − g(d)·π(N)|` —— 这是**真实的 AP 偏差和**，
不是「delta = 0 ⇒ 0」。仓库里能压它的一切工具都以 Li₂ 为主项：

| 文件:行 | 内容 | 说明 |
|---|---|---|
| `Core.lean:107-114` | `primeAPError x q = max_a abs(primeAPCount x q a − li2 x / φ(q))`；`maxPrimeAPError X q = sSup_{x≤X}` | 比较对象是 `li2`，不是 π |
| `PrimeBV.lean:145-165` | `abs_primeAPCount_sub_li2_le_primeAPError`、`…_le_max` | 同上 |
| `SieveDirect.lean:40-47` | `sieveDivMass_sub_li2_le : abs(sieveDivMass … − gProd·(li2 N / (d·e).φ)) ≤ maxPrimeAPError + (2 + log2 N)` | 唯一一条「质量 vs 主项」比较，X 被钉死为 `li2/(d·e).φ` |
| `SieveDirect.lean:164-174` | `riRem_le_tupleRemSum`：`riRemX … (li2 N / (d·e).φ) … ≤ tupleRemSum` | 只对 `X_e` 成立 |
| `PrimeBV.lean:1143` | `max_prime_bv_weighted`：`∑_{q≤X^σ} τ(q)^j·maxPrimeAPError ≤ C X/log^A X` | 无条件 BV，但输入是 maxPrimeAPError（li2 口径） |
| `Assembly.lean:40-44` | `total_rem_sum_bound` | 把上面几条拼成 `C·N/log⁹N` |

所以：**用 `X = card` 时，`|mass − g·X| ≤ maxPrimeAPError + g(d)·|li2 − π|`**。
第二项仓库没有界；带 Chebyshev 的界（π ∈ [log2, 2log2]·N/logN 量级）是 `O(N/logN)`。

## §2 数量级：X = card 时余项必然吃掉主项

`riRemX` 求和权重 `Σ 1/φ(d)`（`d` 遍历 `P` 的除子）≈ `∏_{q<z}(1+1/(q−1)) = e^γ log z ≈ 0.4·logN`。
- 余项增量 ≈ `0.3·(N/logN) · 0.4·logN ≈ 0.12·N`；
- 主项 ≈ `π·V ≈ 8.5·chenC·N/log²N`，logN = 11.5 时 ≈ `0.064·chenC·N`。

比值 `≈ 1.9·chenC⁻¹` 已经 > 1，且随 `logN` 增长（`∝ logN`）。即：**对任何 N 都压不住**，
不是「常数掉一点」的问题。要压住必须有 `|li2 − π| ≪ N/log²N`，那就是显式 PNT。

## §3 顺带证伪原公式：8.94 在该形状下本来就到不了

即使假设 `|li2 − π|` 可忽略，`X = card` 路线的上限是

```
log2 · 12.902339 · bracket(ε) ，bracket(ε) = f(11.49) − ε·C2_bjs(ε)·e²·h_bjs(11.49)
```

`f(11.49) ≈ 0.999999998`、`e²h ≈ 2e-5`、`C2_bjs(1/74) = 9627.33` ⇒
`bracket(1/74) ≈ 0.99737`，上限 **`8.9429·0.99737 = 8.9186 < 8.94`**。
要过 8.94 至少需要 `ε ≤ 1.7e-3` 且 `|li2−π|` 的界紧到 `1e-4·N/logN` 级——
后者正是 PNT。

## §4 更正路线：X 应取 Li₂（`X_e`），主项 12.9θ 而不是 8.94θ

同一套定理对 `X = X_e = li2(N)/(d·e).totient`（`SieveDirect.lean:414`）是**无条件可用**的：
- `riRemX ≤ tupleRemSum`（`SieveDirect.lean:164-174`）；
- `∑_d d(d)^j·maxPrimeAPError ≤ C·N/log^A N`（`PrimeBV.lean:1143`，σ<1/2）；
- 拼装模板 `Assembly.lean:40-44`。

此时主项 = `bracket · X_e · eulerProd`，而
`X_e·eulerProd ≈ li2(N) · ∏_{q∈sift}(1−1/(q−1)) ≈ (li2/(N/logN)) · 2C₂e^{−γ}·(1149/100)·chenC·N/log²N`，
即 `≈ 12.902 · L · theta`（`L = li2/(N/logN) → 1`）——**根本不需要 π，也没有 log2 折损**。
换句话说，论文 (17) 的完整常数在「eventually」意义下是可达的，
之前的 π 墙只出现在「用 card 写主项」的闭式口径里。

## §5 更正路线的真正代价（不是 3 小时能装配的）

1. **eulerProd 的显式精度**：`chen_eulerProd_asymp δ`（`Mertens.lean:331`）给的是
   「∃N_V, ∀N ≥ N_V，|eulerProd/V_base − 1| ≤ δ」，阈值来自 `MertensCore:756` 的
   `mertensC ≈ 2(log4+5+ppTailConst) ≈ 13`，即 `logz ≥ (mertensC+1)/δ`。
   δ = 0.01 ⇒ `logN ≥ 11.49·1400 ≈ 1.6e4`，`N₀ ≈ e^16000`；合法但天文。
2. **z 口径与证书**（结构性，不是装配）：
   - `SieveDirect.lean:366` 把 `z` 钉成 `N^{cutR q}`（cut 表里的固定 q），
     `s = (θ − log e/logN)/cutR q`；我们的 `z = N^{100/1149}`（`s = 11.49`）不在 cut 表里，
     要用就必须把 `row_sieve_lower_bound` 那一族对任意 z 重写（`sc2 = 2e^{−γ}/cutR q` 换成
     `2e^{−γ}·logN/logz`，kernel 区间随之变）。
   - 主项系数要 `f(11.49)` 的**验证性数值证书**（论文常数 12.902021 相对 12.902339 的差是 2.46e-5），
     `directKernel` 那套证书是按 Chen 的割点做的，换 s = 11.49 要新证书（区间算术，几百行+验证）。
   - 对 `I = aSet N` 还要重写 `sieveDivMass_sub_li2_le` 的 aSet 版本（这个倒简单：
     `d | N − p ⇔ p ≡ N (mod d)`，`mass(d) = primeAPCount N d (N mod d)`，直接套
     `PrimeBV.abs_primeAPCount_sub_li2_le_max`）。

## §6 判定

- **原方案（X = card，常数 8.94）：不通。** 卡在 `|li2 − π|`（无定理，PNT 级）；且 8.94 本身超过该形状上限 8.9186。
- **更正方案（X = li2）：理论可行，且常数是论文的 12.9 而非 8.94**，但要的是
  「对任意 z 的评估引理 + f(11.49) 证书」，属项目级工作，不是 3 小时装配。
- 建议：维持 `S1LowerBound` 当前提；若一定要无障碍地拿一条**无条件** S₁ 下界，
  最小可选目标是「X=li2 + 常数 ~9 + N₀ ≈ exp(16000)」，但那也需要先做 §5.2 的通用化。
