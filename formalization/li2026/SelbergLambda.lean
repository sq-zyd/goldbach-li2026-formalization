/-
# `hlam` 的正确形式：`|optimalWeight| ≤ 1`（不是 `|lambdaSquared| ≤ 1`）

`LinkPremises.lo_le_of_premises` 的第 4 条前提原是

  `|lambdaSquared (optimalWeight (linSieve …) z) d| ≤ 1`。

**那条是假的。** `lambdaSquared λ d` 按「`lcm a b = d` 的**有序对** `(a,b)`」求和，
即使每个 `|λ_a| ≤ 1`，一个 `d` 也可以有很多种分解成两个互素因子，和就会超 1。
见证（我们的线性密度 `nu q = 1/q`，`P = 3·5·7 = 105`，`z = 30`，`N` 取被 11,13,… 整除）：

* `λ_5 = -15/17`、`λ_7 = -14/17`（两者绝对值都 < 1）；
* `λ_35 = λ_105 = 0`（`35 > z`）；
* 但 `λ²_35 = λ_5·λ_7 + λ_7·λ_5 = 420/289 ≈ 1.45329 > 1`，`λ²_105 = -420/289`。

也就是说 `lambdaSquared` 这一层**天然**可以超过 1，错误不在证明而在陈述。

真正成立、且在误差项里**够用**的是 `|optimalWeight s z d| ≤ 1`：
误差估计 `SelbergError.errSum_lambdaSquared_le_sq` 只吃 `|λ_d|`（不用 `λ²_d`），
所以把 `hlam` 改到这个层级，前提就消失了，可以直接证出来。

本文件证明：

* `abs_optimalWeight_le_one`：对任意 `BoundingSieve`、任意 `z ≥ 1`、任意 `d`
  （不需要 `d ∣ prodPrimes`，也不需要 `d ≤ z`），`|optimalWeight s z d| ≤ 1`；
* `abs_lambdaSquared_le_card_sq`：`lambdaSquared` 层能说的真话——
  `|λ²_d| ≤ #(d.divisors)²`（同一分解计数口径的直接后果）。

证明只用 cofactor 已证的两条：`optimalWeight_formula`（显式闭式）
与 `abs_normalized_complement_le_one`（归一化补因子 ≤ 1）。
-/
import Conjectures.Goldbach.Li2026.SelbergLink
import Conjectures.TwinPrimes.CofactorTwoLinearSieve

namespace Li2026

open scoped BigOperators
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergError

/-- 最优 Selberg 权重的绝对值不超过 1：`d ∤ prodPrimes` 时权重为 0，
否则用闭式 `λ_d = μ d · (selbergTerms d / ν d) · (补因子 / normalizer)` 与
「归一化补因子 ≤ 1」直接得。 -/
theorem abs_optimalWeight_le_one (s : BoundingSieve) {z d : ℕ} (hz : 1 ≤ z) :
    |optimalWeight s z d| ≤ 1 := by
  by_cases hd : d ∣ s.prodPrimes
  · have h := abs_normalized_complement_le_one s hz hd
    rw [optimalWeight_formula s z d hd]
    unfold complementNormalizer
    convert h using 2
    ring
  · rw [optimalWeight, ite_eq_right hd, abs_zero]
    norm_num

/-- 对 `linSieve` 的专用形式：`LinkPremises` 的误差项直接用这条（曾是前提 `hlam`，现为定理）。 -/
theorem abs_optimalWeight_linSieve_le_one (N p z : ℕ)
    (hP : Squarefree (primorialCopN N z)) (hz : 1 ≤ z) (d : ℕ) :
    |optimalWeight (linSieve N p z hP) z d| ≤ 1 :=
  abs_optimalWeight_le_one _ hz

/-- `lambdaSquared` 层可证的真界：按「有序对分解」计数，最多 `#(divisors d)²`。

**不要把这条加强成 `|λ²_d| ≤ 1`——那是假命题**，反例用我们自己的线性密度 `ν q = 1/q`：
取 `P = 3·5·7 = 105`、`z = 30`，则 `λ_5 = -15/17`、`λ_7 = -14/17`，
`λ_35 = λ_105 = 0`（因为 `35 > z`），但
`λ²_35 = λ_5λ_7 + λ_7λ_5 = 420/289 ≈ 1.45329 > 1`（同时 `λ²_105 = -420/289`）。
原因：`lambdaSquared` 按「`lcm a b = d` 的**有序对**」求和，一个 `d` 可以被拆成多种互素因子对。
复算：`times/goldbach/lab/lambda-witness.py`（精确有理数）。 -/
theorem abs_lambdaSquared_le_card_sq (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) (d : ℕ) :
    |BoundingSieve.lambdaSquared (optimalWeight s z) d| ≤
      ((d.divisors.card : ℝ)) ^ 2 := by
  have h1 := abs_lambdaSquared_le (optimalWeight s z) d
  have h2 : BoundingSieve.lambdaSquared (fun n => |optimalWeight s z n|) d ≤
      ((d.divisors.card : ℝ)) ^ 2 := by
    unfold BoundingSieve.lambdaSquared
    calc
      (∑ a ∈ d.divisors, ∑ b ∈ d.divisors,
          if d = Nat.lcm a b then |optimalWeight s z a| * |optimalWeight s z b| else 0)
          ≤ ∑ _a ∈ d.divisors, ∑ _b ∈ d.divisors, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        split_ifs with h
        · have ha : |optimalWeight s z a| ≤ 1 := abs_optimalWeight_le_one s hz
          have hb : |optimalWeight s z b| ≤ 1 := abs_optimalWeight_le_one s hz
          nlinarith [abs_nonneg (optimalWeight s z a), abs_nonneg (optimalWeight s z b)]
        · norm_num
      _ = ((d.divisors.card : ℝ)) ^ 2 := by
        simp [Finset.sum_const, pow_two]
  linarith

end Li2026
