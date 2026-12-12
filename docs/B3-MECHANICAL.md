# B3（`S3winC ≤ 10.436523·theta`）的机械层：已证什么、真墙在哪

> 2026-12-12 12:40 快照。全部结论都在本仓库里可编译复核。

## 论文里 B3 是什么

`main.tex` 把 `S3` 定义为两个筛和之差（(15) 的分组），并用引理 `l31` 的 switching 把它拆成
「按小素数 `p₁` 分层 × 每个 `p₁` 下的四段 Buchstab 展开」。我们的 `S3BoundExpr.lean` 把
`S3bound` 写成二维积分形式（含 `IwaniecSieveData`、`theta3`、`min_k`），`S3ExpansionCop.lean`
把 (15) 写成精确等式，`Switching.lean` 补上 switching 的计数双射。

## 已经证成、不再算前提的部分

| 组件 | 文件 | 说明 |
|---|---|---|
| (15) 分组恒等式 | `S3ExpansionCop.lean` | `S3winC = S3loWinC − S3midWinC + S3hiWinC`（精确等式） |
| switching 双射 | `Switching.lean` | `card_siftedSw_eq_card_aDiv`；`p₁`、`p₂` 唯一性（`switchingUnique_holds`，**无条件**） |
| 线性同余根数 = 1 | `SelbergLinear.lean` | `card_solutions_eq_one`（`p·m ≅ N mod d` 恰一解） |
| Selberg 筛骨架 | `SelbergLinear.lean` | `structure linSieve : BoundingSieve`，`selbergShape_of_remEnvelope` |
| 权重有界 | `SelbergLambda.lean` | `abs_optimalWeight_le_one`（`|λ_d| ≤ 1`），`abs_lambdaSquared_le_card_sq` |
| 误差项汇成矩 | `ErrSum.lean` | `errSum_eq_moment`：`err` 显式化为 `ε·N/(p·d·log²N)` |
| 矩的初等界 | `MomentBound.lean` | `divisorMoment ≤ 16z²`，且 `divisorMoment = ∏(1+4/p)` |
| 每素数上界 | `B3Interface.lean` | `b3_of_perPrime`：把 `S3winC` 的三段分别归约到 `lo/mid/hi` |
| 渐近外壳 | `AnalyticEnvelope.lean` / `EnvelopeSplit.lean` | `1/sieveProd ≤ z`；`(log N)^n = o(N^a)`；`⌈N^{1/k}⌉ ≤ 2N^{1/k}` 等九条 |

于是 `S3winC ≤ 10.436523·theta` 最终只剩一条前提：

```
hrem : ∀ d ∈ (primorialCopN N z).divisors, |rem d| ≤ ε·N/(p·d·(log N)²)
```

`rem` 是「线性形式 `p·m ≅ N (mod d)` 上的素数计数」相对主项的偏差。

## 这条前提是什么、为什么是墙

`main.tex` 的 `l21`/`l23` 给出水平 `19101/32000 ≈ 0.5969` 的分布，来源是 Kim–Sarnak 的
`θ₁ = 7/32`（自守形式的谱间隙）。也就是说：

- 要 `> 1/2` 的分布水平，标准手段（大筛 + 特征和 / Bombieri–Vinogradov 型）不够；
- 必须走 GL(n) Rankin–Selberg 那一整套；
- 这不是「换常数」或「更精细的初等估计」能绕过去的。

## 三个真实错误（都记下来，别人做同一道题会踩）

1. **`C(N)` 漏了 `C₂`**。`main.tex:106` 的 `C(N) = C₂·∏_{p|N,p>2}(p−1)/(p−2)`，`C₂ = 0.6601618…`。
   漏掉它等于把 `S3` 的上界放宽 `1/C₂ ≈ 1.5146` 倍；而 `S3` 在 `l31` 里带负号，这一个因子足以让常数链失效。
2. **`minFac` 配方不成立**。想用「`p₁` 是 `a` 的最小素因子」来证 switching 唯一性是**错的**：
   本层筛集不筛 `2`、也不筛整除 `N` 的素数，所以 `m` 可以含它们。反例：`N = 401`,
   `a = 70 = 5·7·2 = 401 − 331`，`(5,7)` 在窗口内，但 `minFac 70 = 2`。
   正确做法是交换论证（`switch_p2_unique`）+ `p₁ ≠ 2` 的算术（`2p₂² < N` 与 `N^{183/766} ≤ p₁` 撞）。
3. **`|λ²_d| ≤ 1` 是假的**。`lambdaSquared` 是「`lcm(a,b) = d` 的有序对」求和，可以超过 1。
   反例：`P = 3·5·7`、`z = 30` 时 `λ_35 = λ_105 = 0` 但 `λ²_35 = 420/289 ≈ 1.4533`。
   真能证的是**权重本身** `|λ_d| ≤ 1`（`abs_optimalWeight_le_one`）。

## 平台工具链的一条硬限制（值得上报）

这个 fork 的 `Real.rpow` 是 Cauchy 序列表示。目标里一旦同时出现 ≥2 个 `Real.rpow` 原子并要求
`whnf` 比较，`linarith` 会直接 `timeout at whnf`——把 `maxHeartbeats` 提到 1000000 也救不回来
（实测 73.8 s 后同一错误）。

可用做法：**把 `rpow` 挡在定理陈述之外**，用抽象变量 + 等式假设（`ha : a = N^{1/4}`、`h4 : a^4 = N`）
传入，证明体里只做一次重写，剩下纯序推理。`EnvelopeSplit.lean` 的九条就是这么拆出来的。

## 一句话结论

B3 的**机械层已经做完**（从筛的定义一直推到「只剩 `rem` 的包络」），
它的**分析层就是平台这道题的真正难点**，和 S1/S2 指向同一件事。
