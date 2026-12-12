/-
# `LinkPremises`：把 `SelbergLink` 的四条前提收到三条

`SelbergLink.lo_le_of_selberg_sieveProd` 剩四条前提：`hrem`、`hsum`、`hcard`、`hnumeric`。
本文件处理前两条：

* `hcard`：`#(AD (aSet N) p) ≤ N/p + 1` **真证**（初等算术：`a ↦ a/p` 单射进 `range (N/p+1)`）。
  精确的 `≤ N/p` 是**假的 / 证不出来**的：`a ∈ [0,N]` 中 `p` 的倍数本来就有 `⌊N/p⌋+1` 个
  （`a = 0` 对应 `q = N`），所以这里保留 `+1`，并把它吸收进 `hnumeric`（见文末说明）。
* `hsum`：归约到两条纯数值前提：`∑_d card(d)²·err_d ≤ z²(1+log z)⁴`（`hErrSum`）
  与 `|λ_d| ≤ 1` 的**定理**（不再需要前提）。

## 第 4 条前提 `hlam` 被删掉了（2026-12-12，第三次更正）

旧版把归约写成「`|lambdaSquared (optimalWeight …) d| ≤ 1`」当前提。**那条是假命题**：
`lambdaSquared λ d` 按「`lcm a b = d` 的有序对」求和，`d` 可以是两个互素因子的很多种组合。
见证（我们的线性密度 `ν q = 1/q`，`P = 3·5·7 = 105`，`z = 30`）：
`λ_35 = 0`（`35 > z`）但 `λ²_35 = 2·λ_5λ_7 = 2·(−15/17)(−14/17) = 420/289 ≈ 1.45329 > 1`。
脚本 `lab/lambda-witness.py` 逐项复算。

所以归约改成用 `SelbergLambda.abs_lambdaSquared_le_card_sq`（真界 `|λ²_d| ≤ #(divisors d)²`）：

  `∑_d |λ²_d|·err_d ≤ ∑_d (#(divisors d))²·err_d ≤ z²(1+log z)⁴`，

右边整条写成显式数值前提 `hErrSum`。`|λ_d| ≤ 1` 本身已由 `SelbergLambda.abs_optimalWeight_le_one`
无条件证出（不用作前提），它保证 `card(d)²` 这一层的计数界成立。

于是 `lo_le_of_premises` 的前提是**三条**：`hrem` + `hErrSum` + `hnumeric`。
其中 `hrem` 是分布输入（`main.tex:295` / `l31`），`hErrSum`、`hnumeric` 是纯数值。
-/
import Conjectures.Goldbach.Li2026.SelbergLink
import Conjectures.Goldbach.Li2026.SelbergLambda

namespace Li2026

open scoped BigOperators
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal

/-- `a ∈ aSet N` ⇒ `a ≤ N`（`aSet` 的元素是 `N - q`，`q ≤ N`）。 -/
theorem aSet_le_one {N a : ℕ} (ha : a ∈ aSet N) : a ≤ N := by
  obtain ⟨q, _, hqN, rfl⟩ := aSet_mem.mp ha
  exact Nat.sub_le N q

/-- **`hcard`（`+1` 版，真证）**：`#(AD (aSet N) p) ≤ N/p + 1`。

证明：`a ↦ a/p` 把 `AD (aSet N) p` 单射进 `range (N/p + 1)`——`a ≤ N` 给 `a/p ≤ N/p`，
而 `p ∣ a`、`p ∣ b`、`a/p = b/p` 给 `a = (a/p)·p = (b/p)·p = b`。 -/
theorem card_AD_aSet_le (N p : ℕ) : (AD (aSet N) p).card ≤ N / p + 1 := by
  classical
  have hle : (AD (aSet N) p).card ≤ (Finset.range (N / p + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun a => a / p) ?_ ?_
    · intro a ha
      have haA : a ∈ aSet N := (AD_mem.mp ha).1
      have haN : a ≤ N := aSet_le_one haA
      show a / p ∈ (Finset.range (N / p + 1) : Set ℕ)
      rw [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right haN)
    · intro a ha b hb hab
      have hpa : p ∣ a := (AD_mem.mp ha).2
      have hpb : p ∣ b := (AD_mem.mp hb).2
      have ha' : a / p * p = a := Nat.div_mul_cancel hpa
      have hb' : b / p * p = b := Nat.div_mul_cancel hpb
      have hab' : a / p = b / p := hab
      rw [← ha', ← hb', hab']
  simpa using hle

/-- `hcard` 的实数版（`+1`）。 -/
theorem card_AD_aSet_cast_le (N p : ℕ) :
    ((AD (aSet N) p).card : ℝ) ≤ (N : ℝ) / (p : ℝ) + 1 := by
  have h := card_AD_aSet_le N p
  have h2 : ((AD (aSet N) p).card : ℝ) ≤ ((N / p : ℕ) : ℝ) + 1 := by exact_mod_cast h
  have h3 : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
  linarith

/-- 逐项求和：`|λ²_d| ≤ #(divisors d)²`（`SelbergLambda` 的真界）+ `err ≥ 0`
⇒ `∑ |λ²_d|·err_d ≤ ∑ #(divisors d)²·err_d`。

旧版用 `|λ²_d| ≤ 1` 直接换，但那条是假的（`λ²_35 = 420/289`），故改为按分解计数界。 -/
theorem weightedErrSum_le_card_sq (N p z : ℕ) 
    (hz : 1 ≤ z) (err : ℕ → ℝ)
    (herrn : ∀ d ∈ (primorialCopN N z).divisors, 0 ≤ err d) :
    (∑ d ∈ (primorialCopN N z).divisors,
        |BoundingSieve.lambdaSquared (optimalWeight (linSieve N p z (squarefree_primorialCopN N z)) z) d| * err d)
      ≤ ∑ d ∈ (primorialCopN N z).divisors,
          ((d.divisors.card : ℝ)) ^ 2 * err d :=
  Finset.sum_le_sum fun d hd =>
    mul_le_mul_of_nonneg_right (abs_lambdaSquared_le_card_sq (linSieve N p z (squarefree_primorialCopN N z)) hz d) (herrn d hd)

/-- 主项换成 `(N/p + 1)/normalizer` 的 Selberg 形界（把 `hcard` 的 `+1` 显式保留）。 -/
theorem siftedSum_le_plus_one (N p z : ℕ) (hz : 1 ≤ z)
    (err : ℕ → ℝ)
    (hrem : ∀ d ∈ (primorialCopN N z).divisors, |(linSieve N p z (squarefree_primorialCopN N z)).rem d| ≤ err d)
    (hsum : (∑ d ∈ (primorialCopN N z).divisors,
        |BoundingSieve.lambdaSquared (optimalWeight (linSieve N p z (squarefree_primorialCopN N z)) z) d| * err d)
      ≤ (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4) :
    (S_C (AD (aSet N) p) N ((z : ℕ) : ℝ) : ℝ) ≤
      ((N : ℝ) / (p : ℝ) + 1) / normalizer (linSieve N p z (squarefree_primorialCopN N z)) z
        + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 := by
  have hpos : 0 < normalizer (linSieve N p z (squarefree_primorialCopN N z)) z := normalizer_pos _ hz
  have herrSum : (linSieve N p z (squarefree_primorialCopN N z)).errSum
      (BoundingSieve.lambdaSquared (optimalWeight (linSieve N p z (squarefree_primorialCopN N z)) z))
      ≤ ∑ d ∈ (primorialCopN N z).divisors,
          |BoundingSieve.lambdaSquared (optimalWeight (linSieve N p z (squarefree_primorialCopN N z)) z) d| * err d := by
    rw [BoundingSieve.errSum]
    exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hrem d hd) (abs_nonneg _)
  have hmain : (linSieve N p z (squarefree_primorialCopN N z)).siftedSum
      ≤ ((AD (aSet N) p).card : ℝ) / normalizer (linSieve N p z (squarefree_primorialCopN N z)) z
        + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 :=
    (siftedSum_le (linSieve N p z (squarefree_primorialCopN N z)) hz).trans (add_le_add le_rfl (herrSum.trans hsum))
  have hdiv : ((AD (aSet N) p).card : ℝ) / normalizer (linSieve N p z (squarefree_primorialCopN N z)) z
      ≤ ((N : ℝ) / (p : ℝ) + 1) / normalizer (linSieve N p z (squarefree_primorialCopN N z)) z := by
    gcongr
    exact card_AD_aSet_cast_le N p
  simp only [S_C]
  rw [← linSieve_siftedSum N p z (squarefree_primorialCopN N z)]
  exact hmain.trans (add_le_add hdiv le_rfl)

/-- 同上，再把 `normalizer` 换成 `sieveProd`（用 `sieveProd ≤ normalizer`）。 -/
theorem siftedSum_le_plus_one_sieveProd (N p z : ℕ) 
    (hz : 1 ≤ z) (err : ℕ → ℝ)
    (hrem : ∀ d ∈ (primorialCopN N z).divisors, |(linSieve N p z (squarefree_primorialCopN N z)).rem d| ≤ err d)
    (hsum : (∑ d ∈ (primorialCopN N z).divisors,
        |BoundingSieve.lambdaSquared (optimalWeight (linSieve N p z (squarefree_primorialCopN N z)) z) d| * err d)
      ≤ (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4) :
    (S_C (AD (aSet N) p) N ((z : ℕ) : ℝ) : ℝ) ≤
      ((N : ℝ) / (p : ℝ) + 1) / (sieveProd N z)
        + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 := by
  have hbase := siftedSum_le_plus_one N p z hz err hrem hsum
  have hX : 0 ≤ (N : ℝ) / (p : ℝ) + 1 := by positivity
  have hmono : ((N : ℝ) / (p : ℝ) + 1) / normalizer (linSieve N p z (squarefree_primorialCopN N z)) z
      ≤ ((N : ℝ) / (p : ℝ) + 1) / (sieveProd N z) :=
    div_le_div_of_nonneg_left hX (sieveProd_pos N z) (sieveProd_le_normalizer N p z hz)
  exact hbase.trans (add_le_add hmono le_rfl)

/-- **合并后的最终陈述**：`B3PerPrime.lo_le` 的单点形式，前提三条（全部显式、且没有假命题）。

* `hrem`：`rem` 的逐 `d` 包络（分布输入，`main.tex:295` / `l31`）；
* `hErrSum`：`∑_{d | P} #(divisors d)²·err_d ≤ z²(1+log z)⁴`（纯数值，`P = primorialCopN N z`）——
  这里多出 `#(divisors d)²` 这一层，是因为 `lambdaSquared` 按「`lcm a b = d` 的有序对」求和，
  `|λ²_d| ≤ #(divisors d)²`（`SelbergLambda.abs_lambdaSquared_le_card_sq`），不能直接用 `|λ²_d| ≤ 1`
  （后者是假的：`λ²_35 = 420/289`，见 `lab/lambda-witness.py`）；
* `hnumeric`：`(N/p + 1)/sieveProd + z²(1+log z)⁴ ≤ segMain N p z + errTerm N ε p`
  ——注意这里用 `N/p + 1`（`hcard` 的 `+1` 已经吸收进这一条，`B3Interface.segMain` 未改动）。

结论正是 `B3PerPrime.lo_le` 对单个 `p` 的那一行。 -/
theorem lo_le_of_premises {N p z : ℕ} {ε : ℝ}
    (hz : 1 ≤ z) (err : ℕ → ℝ)
    (hrem : ∀ d ∈ (primorialCopN N z).divisors, |(linSieve N p z (squarefree_primorialCopN N z)).rem d| ≤ err d)
    (hErrSum : (∑ d ∈ (primorialCopN N z).divisors, ((d.divisors.card : ℝ)) ^ 2 * err d)
      ≤ (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4)
    (hnumeric : ((N : ℝ) / (p : ℝ) + 1) / (sieveProd N z)
        + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4
      ≤ segMain N p z + errTerm N ε p) :
    (S_C (AD (aSet N) p) N ((z : ℕ) : ℝ) : ℝ) ≤ segMain N p z + errTerm N ε p := by
  have herrn : ∀ d ∈ (primorialCopN N z).divisors, 0 ≤ err d :=
    fun d hd => (abs_nonneg _).trans (hrem d hd)
  have hsum : (∑ d ∈ (primorialCopN N z).divisors,
        |BoundingSieve.lambdaSquared (optimalWeight (linSieve N p z (squarefree_primorialCopN N z)) z) d| * err d)
      ≤ (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 :=
    (weightedErrSum_le_card_sq N p z hz err herrn).trans hErrSum
  exact (siftedSum_le_plus_one_sieveProd N p z hz err hrem hsum).trans hnumeric

end Li2026
