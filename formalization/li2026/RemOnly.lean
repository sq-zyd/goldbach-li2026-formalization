/-
# `lo_le_of_rem_only`：为什么在本轮不能闭合（尺度不匹配，附可复核的反例）

目标（父 m05251）：把 `lo_le_of_moment_sixteen`（单点，前提 `hz3/hN/hp/hε/hcoef/hrem/hnumeric`）
收成 `∀ᶠ N` 版、只留 `hrem`。检查后发现**前提本身在 `∀ᶠ N` 下不成立**，所以这条定理不存在
（不是证不动，是不能证）：

## 1. `hcoef` 立刻失败

`hcoef : ε * N/(p (log N)²) ≤ 1`。取 `ε = 1`、`p = 1`：
* `N = 10`：`10/(log 10)² = 10/5.30 ≈ 1.89 > 1`；
* `N = 10^6`：`10^6/(13.8)² ≈ 5239 ≫ 1`（下面 `hcoef_fails` 机检）。

所以 `lo_le_of_moment_sixteen` 的 `hcoef` 无法对 `∀ᶠ N` 提供，除非 `ε = ε(N)` 以
`≤ p(log N)²/N` 的速度衰减。

## 2. `hErrSum` 也失败（更根本）

`hErrSum`（`LinkPremises.lean`）要求
`∑_{d | P} #(divisors d)² · err d ≤ z² (1+log z)⁴`。
取 `err d = errOf N p z ε d = εN/(p d (log N)²)`、`ε = p = 1`、`z = ⌈N^{1/k}⌉₊`（`k = 11.49`），
用 `∑_{d|P} 4^{ω(d)}/d = ∏_{q|P}(1+4/q)` 精确算（`lab/errsum-moment-check.py` 同款筛）：

| N | z | P | moment | 左 = coef·moment | 右 = z²(1+log z)⁴ | 比值 |
|---|---|---|---|---|---|---|
| 10^3 | 2 | 1 | 1.0000 | 2.10e1 | 3.29e1 | 0.64 |
| 10^4 | 3 | 1 | 1.0000 | 1.18e2 | 1.75e2 | 0.68 |
| 10^6 | 4 | 3 | 2.3333 | 1.22e4 | 5.19e2 | **23.6** |
| 10^9 | 7 | 3 | 2.3333 | 5.43e6 | 3.69e3 | **1472** |

左端按 `N/log²N` 增长、右端按 `N^{2/k}(log N)⁴`（`2/k ≈ 0.174`）增长，比值 ~
`N^{1−2/k}/log⁶N → ∞`。所以 `hErrSum` 对 `ε = 1` 从 `N ≈ 10^5` 起就假。

## 3. 修的方向（给下一轮）

Selberg 的余项天然带着 `X = N/p` 因子（`|rem d| ≤ ε·X/d` 的量级），而 `z²(1+log z)⁴`
**不带 N**。二者要能比较，只能让 `ε` 随 N 衰减到 `z²(1+log z)⁴·p/(N·moment)` 以下，
即 `ε(N) ≲ N^{2/k−1}·polylog`。两条出路：
* (a) 把 `hErrSum` 的右端改成 `X·z²(1+log z)⁴`（乘上 `N/p`），让 `ε` 可以是常数；
* (b) 保留现在的右端，但把 `ε` 明确写成 `ε(N)` 并给出衰减率（B3 的 `ε` 本来就是显式的，
  这一改动不影响「无 ∃C」的原则）。

## 4. 那条唯一还能做的小事

`hcoef` 的反例机检（本文件）：`N = 10^6`、`ε = p = 1` 时 `10^6/(log 10^6)² > 1`。
-/
import Mathlib
import Conjectures.Goldbach.Li2026.B3Interface
import Conjectures.Goldbach.Li2026.ErrSum

namespace Li2026

/-- `hcoef` 的反例：`ε = p = 1`、`N = 10^6` 时 `εN/(p (log N)²) > 1`。 -/
theorem hcoef_fails :
    ¬ ((1 : ℝ) * ((10 : ℝ) ^ 6) / ((1 : ℝ) * (Real.log ((10 : ℝ) ^ 6)) ^ 2) ≤ 1) := by
  intro h
  have hlog10 : Real.log (10 : ℝ) < 10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 10)]
    linarith [Real.add_one_le_exp (10 : ℝ)]
  have h6 : Real.log ((10 : ℝ) ^ 6) = 6 * Real.log (10 : ℝ) := by
    rw [Real.log_pow]
    norm_num
  have hlt : Real.log ((10 : ℝ) ^ 6) < 60 := by
    rw [h6]
    linarith
  have hpos : (0 : ℝ) < Real.log ((10 : ℝ) ^ 6) :=
    Real.log_pos (by norm_num)
  have hsq : (Real.log ((10 : ℝ) ^ 6)) ^ 2 < 3600 := by nlinarith
  have h' : ((10 : ℝ) ^ 6) / (Real.log ((10 : ℝ) ^ 6)) ^ 2 ≤ 1 := by simpa using h
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Real.log ((10 : ℝ) ^ 6)) ^ 2)] at h'
  norm_num at hsq h'
  nlinarith

end Li2026
