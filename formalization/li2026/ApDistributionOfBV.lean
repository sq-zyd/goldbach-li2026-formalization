import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.Li2026.S1Parametric
import Conjectures.Goldbach.Li2026.S1ParametricSum

/-!
# `ApDistributionSum` 的无条件来源：Bombieri–Vinogradov

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*.

`S1Parametric.ApDistributionSum θ` 是 S1/S2 下界唯一的新前提（见
`S1Parametric.lean:93`）。本文件证明它在 `θ < 1/2` 时**无条件**成立：
Bombieri–Vinogradov 定理（加权极大端点版）正是说 AP 素数计数在平均意义下分布良好。

## 论证

1. `ChenCore.maxPrimeAPError X q = sSup_{x ≤ X} max_{a coprime} |π(x;q,a) − li2(x)/φ(q)|`
   （`ChenProgressionsNThirtieth/Core.lean:113`），而
   `S1Parametric.apError N d = max 0 (maxPrimeAPError N d)`（同一量，外层 `max 0` 只是
   为了免证 `sSup` 非负），`weightedApError N d = τ(d)·apError N d`。
2. `PrimeBV.max_prime_bv_weighted σ hσ j A hA`（`PrimeBV.lean:1143`）：
   `∃ C > 0, ∀ᶠ X : ℝ, ∑_{q ≤ X^σ} τ(q)^j·maxPrimeAPError X q ≤ C·X·log^{−A}X`。
   取 `σ = θ`、`j = 1`、`X = N`。
3. 把 `∀ᶠ X : ℝ` 换成 `∀ᶠ N : ℕ`（`tendsto_natCast_atTop_atTop.eventually`），
   再用 `maxPrimeAPError ≤ apError`（`maxPrimeAPError_le_apError`）逐项放大。

因此 `ApDistributionSum θ`（`θ < 1/2`）不依赖任何未证假设。

This file: no placeholder proofs, no new axioms.
-/

namespace Li2026

open Filter

/-- **BV ⇒ AP 分布（求和版）**：`θ < 1/2` 时 `ApDistributionSum θ` 无条件成立。

BV 的加权极大端点形式（`PrimeBV.max_prime_bv_weighted`）在 `σ = θ`、`j = 1` 时控制
`∑_{d ≤ N^θ} τ(d)·maxPrimeAPError N d`，而 `weightedApError N d = τ(d)·max 0 (maxPrimeAPError N d)`
逐项不超过它（`apError_nonneg` 之外还用了 `max 0 v = v` 因 `maxPrimeAPError ≥ 0`）。 -/
theorem apDistributionSum_of_bv (θ : ℝ) (_hθ0 : 0 < θ) (hθ : θ < 1 / 2) :
    ApDistributionSum θ := by
  intro A hA
  obtain ⟨C, hC, hBV⟩ := PrimeBV.max_prime_bv_weighted θ hθ 1 A hA
  refine ⟨C, hC, ?_⟩
  have hBVn : ∀ᶠ (N : ℕ) in atTop,
      ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊,
          ((q.divisors.card : ℝ) ^ 1) * ChenCore.maxPrimeAPError (N : ℝ) q ≤
        C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) :=
    tendsto_natCast_atTop_atTop.eventually hBV
  filter_upwards [hBVn] with N hN
  refine le_trans ?_ hN
  refine Finset.sum_le_sum fun d _ => ?_
  have hnp : 0 ≤ ChenCore.maxPrimeAPError (N : ℝ) d :=
    PrimeBV.maxPrimeAPError_nonneg (N : ℝ) d
  have hmax : max 0 (ChenCore.maxPrimeAPError (N : ℝ) d) =
      ChenCore.maxPrimeAPError (N : ℝ) d := max_eq_right hnp
  simp only [weightedApError, apError, hmax, pow_one]
  exact le_rfl

/-- 推论：S1 需要的水平 `θ = 0.2`（`100/1149 < 0.2 < 1/2` 的任意值）上 `ApDistributionSum` 无条件成立。 -/
theorem apDistributionSum_of_bv_quarter : ApDistributionSum (1 / 5) :=
  apDistributionSum_of_bv (1 / 5) (by norm_num) (by norm_num)

/-- **BV ⇒ `SieveRemainderBound`**：把 `apDistributionSum_of_bv` 接上
`S1ParametricSum.sieveRemainderBound_of_apDistributionSum`（后者是纯求和估计，只要求
`θ > 100/1149`）。于是线性筛剩余项 `sieveRemainder θ N`（BJS `riRemMinus` 在 `gProd chenG`
上的口径）在 `100/1149 < θ < 1/2` 时**无条件**地按 `C·N·log ^ (-A) N` 衰减。 -/
theorem sieveRemainderBound_of_bv (θ : ℝ) (h1 : (100 : ℝ) / 1149 < θ) (h2 : θ ≤ 1)
    (h3 : θ < 1 / 2) : SieveRemainderBound θ :=
  sieveRemainderBound_of_apDistributionSum h1 h2
    (apDistributionSum_of_bv θ (by linarith) h3)

end Li2026

/-!
## 覆盖范围与注意

* 结论对**任意** `θ < 1/2` 成立（`σ` 可以取到 `1/2` 以下的任意值；BV 平均分布定理的
  标准阈值是 `1/2`，`PrimeBV` 里已验证 `σ ∈ (0, 1/2)`）。
* 只用到 `j = 1`（一次 `τ` 权）；`S1Parametric` 的 `weightedApError` 正是这个权。
* `apError N d` 用的是 `max 0 (maxPrimeAPError N d)`，而 `maxPrimeAPError` 是
  `sSup` over `x ≤ N` 的**极大值**（比点值 `primeAPError N d` 大），所以这条估计更强，
  对 `S1ParametricMain`/`S1ParametricSum` 里 `abs_sieveRem_aSet_le_apError` 口径完全够用。
-/
