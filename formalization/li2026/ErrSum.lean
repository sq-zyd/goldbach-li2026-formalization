import Conjectures.Goldbach.Li2026.LinkPremises

/-!
# `hErrSum`：把误差项的前提压到「一个与 `ε, p, N` 无关的矩条件」

`LinkPremises.lo_le_of_premises` 有三条前提：`hrem`（逐 `d` 的 `rem` 包络）、`hErrSum`
（`∑_{d | P} #(divisors d)²·err_d ≤ z²(1+log z)⁴`）、`hnumeric`（数值不等式）。
第二条之所以只能当输入，是因为 `err : ℕ → ℝ` 是**任意函数**：对任意 `err` 都不可能从 `hrem`
推出任何东西。

本文件把 `err` 的形状按筛法余项的**自然尺度**定下来：

  `errOf N p z ε d = ε · N / (p · d · (log N)²)`,

即 `rem d` 是 `#(𝒜/d)` 量级的 AP 偏差（`main.tex:295` 的线性筛余项；`#𝒜/d ≈ (N/p)/d`，
`ε` 是相对误差）。这样做之后：

* `hrem` 变成「`|rem d| ≤ ε·N/(p·d·log²N)`」，是**具体可核**的陈述；
* `hErrSum` 变成 `(ε·N/(p·log²N)) · divisorMoment N z ≤ z²(1+log z)⁴`，
  其中

  `divisorMoment N z = ∑_{d | P} #(divisors d)²/d`（`P = primorialCopN N z`）

  **只依赖 `N, z`**，不再是 `err` 的函数；
* 于是 `hErrSum` 由两条**干净**的前提推出：
  `MomentBound N z`（矩界，见下）与 `ε·N/(p·log²N) ≤ 1`（系数可吸收）。

## 矩的真实量级（重要）

对无平方因子的 `P`，`#(divisors d) = 2^{ω(d)}`，故

  `divisorMoment N z = ∑_{d | P} 4^{ω(d)}/d = ∏_{p | P} (1 + 4/p)`,

而 `∏_{p < z}(1 + 4/p) ≍ (log z)^4`（Mertens 型）。所以：

* 父给的候选界 `(1 + log z)^3` **是假的**（阶不够，差一个 `log z`）；
* 这里采用的 `MomentBound : divisorMoment N z ≤ z²(1+log z)⁴` 是**真的且宽松**：
  真值 `≍ (log z)^4`，离 `z²(1+log z)^4` 还差 `z²/(log z)^0` 的余量。
  初等证明路线（未在本文件内做）：`∏_{p|P}(1+1/p) ≤ ∏_{1 ≤ n < z, n odd}(1+1/n) ≤ 2√z`
  （因子 `≥ 1` 可取子集 + 奇数的 telescoping），于是 `∏(1+4/p) ≤ (2√z)^4 = 16 z²`；
  要把它搬进 Lean 还需要 `Nat.divisors` 与 `powerset primeFactors` 的对应（约 150–250 行），
  见 `lab/notebook-weakchen.md` 第 55 步。
-/

namespace Li2026

open scoped BigOperators

/-- 线性筛余项的显式尺度：`rem d` 是 `#(𝒜/d)` 量级的 AP 偏差，故
`|rem d| ≤ ε · N/(p·d·(log N)²)`（`main.tex:295`；`#𝒜/d ≈ (N/p)/d`，`ε` 为相对误差）。 -/
noncomputable def errOf (N p _z : ℕ) (ε : ℝ) (d : ℕ) : ℝ :=
  ε * (N : ℝ) / ((p : ℝ) * (d : ℝ) * (Real.log (N : ℝ)) ^ 2)

/-- 误差项的**矩**：`∑_{d | P} #(divisors d)²/d`，只依赖 `N, z`（与 `err`、`ε`、`p` 无关）。 -/
noncomputable def divisorMoment (N z : ℕ) : ℝ :=
  ∑ d ∈ (primorialCopN N z).divisors, ((d.divisors.card : ℝ)) ^ 2 / (d : ℝ)

/-- `errOf` 提公因子：`ε·N/(p·d·log²N) = (ε·N/(p·log²N)) · (1/d)`。 -/
theorem errOf_eq_mul {N p z d : ℕ} {ε : ℝ} (hN : 2 ≤ N) (hp : 0 < p) (hd : 0 < d) :
    errOf N p z ε d = (ε * (N : ℝ) / ((p : ℝ) * (Real.log (N : ℝ)) ^ 2)) * (1 / (d : ℝ)) := by
  have hlog : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  unfold errOf
  field_simp

/-- **(2) 把 `err` 提出公因子**：`∑ #(divisors d)²·errOf d = (ε·N/(p·log²N)) · divisorMoment`。 -/
theorem errSum_eq_moment {N p z : ℕ} {ε : ℝ} (hN : 2 ≤ N) (hp : 0 < p) :
    (∑ d ∈ (primorialCopN N z).divisors, ((d.divisors.card : ℝ)) ^ 2 * errOf N p z ε d)
      = (ε * (N : ℝ) / ((p : ℝ) * (Real.log (N : ℝ)) ^ 2)) * divisorMoment N z := by
  unfold divisorMoment
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  rw [errOf_eq_mul hN hp hdpos]
  ring

/-- 矩界：`∑_{d | P} #(divisors d)²/d ≤ z²(1+log z)⁴`。

这是 `hErrSum` 里**唯一**还没证的部分（`lo_le_of_premises` 用的正是这个形状）。真值
`≍ (log z)^4`，故本界宽松；初等证明路线见文件头（`Nat.divisors` ↔ `powerset` 对应 + 奇数的
telescoping 界 `∏(1+1/n) ≤ 2√z`）。 -/
structure MomentBound (N z : ℕ) : Prop where
  bound : divisorMoment N z ≤ (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4

/-- **(3→4) `hrem` + `MomentBound` + 系数 ≤ 1 ⇒ `hErrSum`**。 -/
theorem hErrSum_of_moment {N p z : ℕ} {ε : ℝ} (hN : 2 ≤ N) (hp : 0 < p) (hε : 0 ≤ ε)
    (hcoef : ε * (N : ℝ) / ((p : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤ 1)
    (hmom : MomentBound N z) :
    (∑ d ∈ (primorialCopN N z).divisors, ((d.divisors.card : ℝ)) ^ 2 * errOf N p z ε d)
      ≤ (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 := by
  rw [errSum_eq_moment hN hp]
  have hlog : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hcoef0 : 0 ≤ ε * (N : ℝ) / ((p : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
    div_nonneg (mul_nonneg hε (Nat.cast_nonneg N)) (by positivity)
  have hm0 : 0 ≤ divisorMoment N z := by
    unfold divisorMoment
    refine Finset.sum_nonneg ?_
    intro d _
    positivity
  exact (mul_le_of_le_one_left hm0 hcoef).trans hmom.bound

/-- **最终的 `B3PerPrime.lo_le` 形式**：前提降为 `hrem` / `hcoef` / `MomentBound` / `hnumeric`
（原来的「任意 `err` + 一个和式不等式」被换成了与 `ε, p, N` 无关的矩条件）。

**（已废弃，v1 规格）** 这条与 `LinkPremises.lo_le_of_premises` 同属 v1：`hErrSum` 与 `hnumeric`
在 `z ≥ 2` 时互不相容（`lab/b3-numeric-premises.md` §5），且按 `ν q = 1/q` 其误差和本身就是
`Θ(#A)`（同文件 §9）。保留仅作记录；v2 走 `LinkPremises.lo_of_sieveErr`。 -/
theorem lo_le_of_errOf {N p z : ℕ} {ε : ℝ}
    (hz : 1 ≤ z)
    (hN : 2 ≤ N) (hp : 0 < p) (hε : 0 ≤ ε)
    (hrem : ∀ d ∈ (primorialCopN N z).divisors, |(linSieve N p z (squarefree_primorialCopN N z)).rem d| ≤ errOf N p z ε d)
    (hcoef : ε * (N : ℝ) / ((p : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤ 1)
    (hmom : MomentBound N z)
    (hnumeric : ((N : ℝ) / (p : ℝ) + 1) / (sieveProd N z)
        + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4
      ≤ segMain N p z + errTerm N ε p) :
    (S_C (AD (aSet N) p) N ((z : ℕ) : ℝ) : ℝ) ≤ segMain N p z + errTerm N ε p :=
  lo_le_of_premises hz (errOf N p z ε) hrem (hErrSum_of_moment hN hp hε hcoef hmom) hnumeric

end Li2026
