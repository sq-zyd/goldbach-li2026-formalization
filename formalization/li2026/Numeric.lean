/-
# `Numeric`：把 `hnumeric` 归约到最紧的形式

`LinkPremises.lo_le_of_premises` 的三条前提里，`hrem`（分布输入）和 `hErrSum`（误差和）都是
真数学问题，只有 `hnumeric` 是纯算术：

  `(N/p + 1)/sieveProd N z + z²(1+log z)⁴ ≤ segMain N p z + errTerm N ε p`。

本文件把它化成不能再化的一条：

* `segMain_eq_div_sieveProd`：`segMain N p z = (N/p)/sieveProd N z`（`B3Interface.segMain`
  定义就是 `(N/p) * (sieveProd)⁻¹`，所以这是 **definitional 的等式**，不需要任何前提）；
* `numeric_reduce`：用上式把 `hnumeric` 精确等价于

    `1/sieveProd N z + z²(1+log z)⁴ ≤ errTerm N ε p`。

  即：`(N/p + 1)/S = (N/p)/S + 1/S`，`(N/p)/S` 与 `segMain` 相消，只剩 `1/S` 一项。
* `lo_le_of_premises'`：换成新 `hnumeric'` 的版本（旧定理原样保留）。

## 为什么 `1/S` 而不是 `1/(p·S)`

`hcard` 的 `+1` 是 `#(AD (aSet N) p) ≤ N/p + 1` 里的那个 `+1`（`a = 0` 对应 `q = N` 素），
它进到分子上是 `+1`（不是 `+1/p`），所以除以 `S` 后落在左边的是 `1/S = p·(1/(p·S))`。
想写成 `1/(p·S)` 必须先丢掉 `(p−1)/p` 这一份，那是**更弱**的前提（`p_form_le_one_div` 证明
`1/(p·S) ≤ 1/S`）——弱前提推不出结论，所以这里只用 `1/S`。
-/
import Conjectures.Goldbach.Li2026.LinkPremises

namespace Li2026

open scoped BigOperators
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal

/-- `segMain` 的除法形状（definitional：`segMain = (N/p) * S⁻¹`）。 -/
theorem segMain_eq_div_sieveProd (N p z : ℕ) :
    segMain N p z = ((N : ℝ) / (p : ℝ)) / sieveProd N z := by
  simp only [segMain, div_eq_mul_inv]

/-- **归约**：`hnumeric` 等价于只剩 `1/S` 一项的形式。**不需要任何前提**
（`add_div` 对 `S = 0` 也成立：那时两边都由 Lean 的 `0⁻¹ = 0` 约定同时退化）。 -/
theorem numeric_reduce {N p z : ℕ} {ε : ℝ} :
    ((N : ℝ) / (p : ℝ) + 1) / (sieveProd N z)
        + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4
      ≤ segMain N p z + errTerm N ε p ↔
    (1 : ℝ) / (sieveProd N z)
        + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4
      ≤ errTerm N ε p := by
  have hsplit : ((N : ℝ) / (p : ℝ) + 1) / (sieveProd N z)
      = (N : ℝ) / (p : ℝ) / (sieveProd N z) + 1 / (sieveProd N z) := by
    rw [add_div]
  rw [segMain_eq_div_sieveProd, hsplit]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- 把 `1/S` 换成 `1/(p·S)` 是**更弱**的前提（`p ≥ 1`）：这就是为什么不用它。 -/
theorem p_form_le_one_div (N p z : ℕ) (hp : 1 ≤ p) (hS : 0 < sieveProd N z) :
    (1 : ℝ) / ((p : ℝ) * (sieveProd N z)) ≤ 1 / (sieveProd N z) := by
  have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  refine one_div_le_one_div_of_le hS ?_
  simpa using mul_le_mul_of_nonneg_right hp' hS.le

/-- `LinkPremises.lo_le_of_premises` 的新形式：`hnumeric` 换成归约后的 `hnumeric'`。 -/
theorem lo_le_of_premises' {N p z : ℕ} {ε : ℝ}
    (hP : Squarefree (primorialCopN N z)) (hz : 1 ≤ z) (err : ℕ → ℝ)
    (hrem : ∀ d ∈ (primorialCopN N z).divisors, |(linSieve N p z hP).rem d| ≤ err d)
    (hErrSum : (∑ d ∈ (primorialCopN N z).divisors, ((d.divisors.card : ℝ)) ^ 2 * err d)
      ≤ (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4)
    (hnumeric' : (1 : ℝ) / (sieveProd N z)
        + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4
      ≤ errTerm N ε p) :
    (S_C (AD (aSet N) p) N ((z : ℕ) : ℝ) : ℝ) ≤ segMain N p z + errTerm N ε p := by
  refine lo_le_of_premises hP hz err hrem hErrSum ?_
  exact (numeric_reduce (N := N) (p := p) (z := z) (ε := ε)).mpr hnumeric'

end Li2026
