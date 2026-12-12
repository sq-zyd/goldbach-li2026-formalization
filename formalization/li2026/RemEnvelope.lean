/-
# `rem` 的尺度反推：从论文 `l31` 的 `O(N^{10.49/11.49})` 出发

## 1. 论文原文（`C:\Users\zyd\goldbach\papers\li2026-src\main.tex`）

* `l31`，`main.tex:291–311`，其显式误差出现在两处（同一式子的两行）：
  * `main.tex:308`：`\quad + O\left(N^{\frac{10.49}{11.49}}\right) \\`
  * `main.tex:310`：`+S_{10} -2 S_{11} - \cdots - S_{15} +O\left(N^{\frac{10.49}{11.49}}\right) .`
* 同一引理里各 `S` 的筛级（`main.tex:294–307`）：`N^{1/11.49}`、`N^{1/6.18}`、
  窗口 `N^{25/128}`、`N^{1/4}`、`N^{57/224}`、`N^{1/3}`、`N^{1/2-3/11.49}`。
* `main.tex:286`：`P(z) = ∏_{p ∈ 𝒫, p<z} p`（严格小于，`p ∈ 𝒫` 即奇素数）。
* `main.tex:314`（证明）：引 [Wu2008] Lemma 2.2，取 `κ₁ = 1/11.49`、`κ₂ = 1/6.18`。

## 2. 反推尺度

记 `X = N/p`、`z = N^{1/11.49}`，故 `2/k = 2/11.49 ≈ 0.17406`、`X` 的主项量级是
`X·∏(1-1/q)^{-1} ≈ X·log z ≈ X·log N /11.49`。

论文误差 `O(N^{10.49/11.49}) = N^{1-1/11.49} = N/z`。**相对主项的节省**：

  `N/z ÷ (X log z) = N/z ÷ ((N/p)·log z) = p/(z·log z)`。

即：每个 `rem d` 只需被 `X/(d·z)` 量级控制（`d = 1` 时 `X/z`），而非我们旧编码的
`X/(d·log²N)`。旧编码的问题正是把 `z` 换成了 `log²N`：`z = N^{0.087}` 是多项式、
`log²N` 只是 polylog，二者倒过来后 `∑ 4^{ω(d)}/d · err_d` 会按 `N/log²N` 增长，
而右端 `z²(1+log z)^4` 只按 `N^{0.174}` 增长 —— 这就是 `lab` 里那张
「比值 0.64 → 23.6 → 1472」判决书。

**新尺度**（本文件采用的）：

  `errOf' N p z ε d = ε · N / (p · d · z²)`

即 `|rem d| ≤ ε·X/(d·z²)`。这样误差和 `≈ ε·X/z² · ∑_{d≤z} 4^{ω(d)}/d`，配上
`∑_{d≤z} 4^{ω(d)}/d ≲ (1+log z)^4`（Mertens 型乘积上界）就得到
`≲ ε·X·(1+log z)^4/z² ≤ ε·X/log N`，与主项同阶、可被 `segMain` 吸收。
（注意 `z² = N^{2/11.49}` 增长快于任何 `log` 幂，所以这里「除以 `z²`」比「除以 `log²N`」严格更强。）

## 3. 除子范围修正（父指出的 bug）

Selberg 的 `λ_d` 只在 `d ≤ z` 上非零（`optimalWeight_eq_zero_of_lt`），而旧 `hErrSum`
对 `P(z)` 的**全部**除子求和，除子数是指数级的。这里改成
`(primorialCopN N z).divisors.filter (fun d => d ≤ z)`。

## 4. 本文件的结论

* `err_sum_le_main_loss`：在**具名前提** `MomentBoundFiltered N z`
  （`∑_{d≤z} 4^{ω(d)}/d ≤ 16(1+log z)^4`）与数值条件
  `16(1+log z)^4·log N ≤ z²` 下，误差和 `≤ ε·N/(p log N)`（真证）；
* 剩余缺口：`MomentBoundFiltered` 需要 `∏_{q<z}(1+4/q) ≤ 16(1+log z)^4`
  （Mertens 型乘积上界），Mathlib 与仓库里都没有；我们已有的
  `divisorMoment_le_sixteen_sq : ∑_{全除子} 4^{ω(d)}/d ≤ 16z²` 在 `z²` 这个尺度上给不出它。
  差多少：`∏(1+4/q) ≈ (4/3)(log z)^4·e^{4γ}/(4!)` 量级，即只差一个**常数**，
  但这条初等乘积界没有现成零件。
-/
import Mathlib
import Conjectures.Goldbach.Li2026.ErrSum
import Conjectures.Goldbach.Li2026.MomentBound

open scoped BigOperators

namespace Li2026

/-- 新尺度：`|rem d| ≤ ε·N/(p·d·z²)`（`X = N/p`，`X/(d z²)`）。 -/
noncomputable def errOf' (N p z : ℕ) (ε : ℝ) (d : ℕ) : ℝ :=
  ε * (N : ℝ) / ((p : ℝ) * (d : ℝ) * (z : ℝ) ^ 2)

/-- 只对 `d ≤ z` 求和的矩条件（`z` 是筛级，`λ_d` 在 `d > z` 上为 0）。 -/
noncomputable def divisorMomentTrunc (N z : ℕ) : ℝ :=
  ∑ d ∈ (primorialCopN N z).divisors.filter (fun d => d ≤ z),
    ((d.divisors.card : ℝ)) ^ 2 / (d : ℝ)

/-- 具名前提：截断矩的 Mertens 型上界。 -/
def MomentBoundFiltered (N z : ℕ) : Prop :=
  divisorMomentTrunc N z ≤ 16 * (1 + Real.log (z : ℝ)) ^ 4

/-- `errOf'` 提公因子：`εN/(p d z²) = (εN/(p z²))·(1/d)`。 -/
theorem errOf'_eq_mul {N p z d : ℕ} {ε : ℝ} (hN : 0 < N) (hp : 0 < p) (hz : 0 < z)
    (hd : 0 < d) :
    errOf' N p z ε d = (ε * (N : ℝ) / ((p : ℝ) * (z : ℝ) ^ 2)) * (1 / (d : ℝ)) := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  have hzR : (z : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hz)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  unfold errOf'
  field_simp

/-- 误差和 = 系数 × 截断矩。 -/
theorem errSum_eq_momentTrunc {N p z : ℕ} {ε : ℝ} (hN : 0 < N) (hp : 0 < p) (hz : 0 < z) :
    (∑ d ∈ (primorialCopN N z).divisors.filter (fun d => d ≤ z),
        ((d.divisors.card : ℝ)) ^ 2 * errOf' N p z ε d)
      = (ε * (N : ℝ) / ((p : ℝ) * (z : ℝ) ^ 2)) * divisorMomentTrunc N z := by
  rw [divisorMomentTrunc, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hdpos : 0 < d := by
    have hmem := (Finset.mem_filter.mp hd).1
    exact Nat.pos_of_mem_divisors hmem
  rw [errOf'_eq_mul hN hp hz hdpos]
  ring

/-- **主结论**：新尺度下误差和 `≤ ε·N/(p·log N)`，与主项同阶。 -/
theorem err_sum_le_main_loss {N p z : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hN : 1 < N) (hp : 0 < p)
    (hz : 0 < z) (hmom : MomentBoundFiltered N z)
    (hscale : 16 * (1 + Real.log (z : ℝ)) ^ 4 * Real.log (N : ℝ) ≤ (z : ℝ) ^ 2) :
    (∑ d ∈ (primorialCopN N z).divisors.filter (fun d => d ≤ z),
        ((d.divisors.card : ℝ)) ^ 2 * errOf' N p z ε d)
      ≤ ε * ((N : ℝ) / ((p : ℝ) * Real.log (N : ℝ))) := by
  have hN0 : 0 < N := by omega
  have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hlogN : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hcoef : (0 : ℝ) ≤ ε * (N : ℝ) / ((p : ℝ) * (z : ℝ) ^ 2) := by positivity
  rw [errSum_eq_momentTrunc hN0 hp hz]
  have hstep : (ε * (N : ℝ) / ((p : ℝ) * (z : ℝ) ^ 2)) * divisorMomentTrunc N z
      ≤ (ε * (N : ℝ) / ((p : ℝ) * (z : ℝ) ^ 2)) * (16 * (1 + Real.log (z : ℝ)) ^ 4) :=
    mul_le_mul_of_nonneg_left hmom hcoef
  have hcombine : (ε * (N : ℝ) / ((p : ℝ) * (z : ℝ) ^ 2)) * (16 * (1 + Real.log (z : ℝ)) ^ 4)
      = 16 * (1 + Real.log (z : ℝ)) ^ 4 * (ε * (N : ℝ)) / ((p : ℝ) * (z : ℝ) ^ 2) := by
    ring
  have hcongr : ε * ((N : ℝ) / ((p : ℝ) * Real.log (N : ℝ))) * ((p : ℝ) * (z : ℝ) ^ 2)
      = ε * (N : ℝ) * (z : ℝ) ^ 2 / Real.log (N : ℝ) := by
    field_simp
  have htarget : 16 * (1 + Real.log (z : ℝ)) ^ 4 * (ε * (N : ℝ)) / ((p : ℝ) * (z : ℝ) ^ 2)
      ≤ ε * ((N : ℝ) / ((p : ℝ) * Real.log (N : ℝ))) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) * (z : ℝ) ^ 2)]
    rw [hcongr, le_div_iff₀ hlogN]
    have hmul := mul_le_mul_of_nonneg_left hscale (show (0 : ℝ) ≤ ε * (N : ℝ) by positivity)
    nlinarith [hmul]
  linarith [hstep, hcombine, htarget]

/-- 具名假设（论文尺度）：**只对 `d ≤ z`** 的筛法余项被 `ε·X/(d·z²)` 控制。 -/
def RemEnvelope (N p z : ℕ) (ε : ℝ) : Prop :=
  ∀ d ∈ (primorialCopN N z).divisors, d ≤ z →
    |(linSieve N p z (squarefree_primorialCopN N z)).rem d| ≤ errOf' N p z ε d

/-- 由 `rem` 包络直接得到「误差和 ≤ ε·N/(p log N)」。 -/
theorem rem_sum_le_main_loss {N p z : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hN : 1 < N) (hp : 0 < p)
    (hz : 0 < z) (henv : RemEnvelope N p z ε) (hmom : MomentBoundFiltered N z)
    (hscale : 16 * (1 + Real.log (z : ℝ)) ^ 4 * Real.log (N : ℝ) ≤ (z : ℝ) ^ 2) :
    (∑ d ∈ (primorialCopN N z).divisors.filter (fun d => d ≤ z),
        ((d.divisors.card : ℝ)) ^ 2 *
          |(linSieve N p z (squarefree_primorialCopN N z)).rem d|)
      ≤ ε * ((N : ℝ) / ((p : ℝ) * Real.log (N : ℝ))) := by
  refine (Finset.sum_le_sum ?_).trans (err_sum_le_main_loss hε hN hp hz hmom hscale)
  intro d hd
  obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hd
  exact mul_le_mul_of_nonneg_left (henv d hmem hle)
    (by positivity : (0 : ℝ) ≤ ((d.divisors.card : ℝ)) ^ 2)

/-- **差额的机检版**：若只用已证的 `divisorMoment ≤ 16z²`（`MomentBound.lean`），
则新尺度下的误差和被 `16·ε·N/p` 控制，比目标 `ε·N/(p log N)` 恰**多一个 `log N`**。 -/
theorem divisorMomentTrunc_le (N z : ℕ) : divisorMomentTrunc N z ≤ divisorMoment N z := by
  rw [divisorMomentTrunc, divisorMoment]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
  intro d hd _hdnot
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  positivity

theorem err_sum_le_sixteen {N p z : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hN : 0 < N) (hp : 0 < p)
    (hz : 0 < z) :
    (∑ d ∈ (primorialCopN N z).divisors.filter (fun d => d ≤ z),
        ((d.divisors.card : ℝ)) ^ 2 * errOf' N p z ε d)
      ≤ 16 * ε * ((N : ℝ) / (p : ℝ)) := by
  have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hcoef : (0 : ℝ) ≤ ε * (N : ℝ) / ((p : ℝ) * (z : ℝ) ^ 2) := by positivity
  rw [errSum_eq_momentTrunc hN hp hz]
  have h1 : (0 : ℝ) ≤ ((z : ℝ)) ^ 2 := by positivity
  have h2 : divisorMomentTrunc N z ≤ 16 * (z : ℝ) ^ 2 :=
    (divisorMomentTrunc_le N z).trans (divisorMoment_le_sixteen_sq N z (by omega))
  have h3 : (ε * (N : ℝ) / ((p : ℝ) * (z : ℝ) ^ 2)) * divisorMomentTrunc N z
      ≤ (ε * (N : ℝ) / ((p : ℝ) * (z : ℝ) ^ 2)) * (16 * (z : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h2 hcoef
  have h4 : (ε * (N : ℝ) / ((p : ℝ) * (z : ℝ) ^ 2)) * (16 * (z : ℝ) ^ 2)
      = 16 * ε * ((N : ℝ) / (p : ℝ)) := by
    field_simp
  linarith [h3, h4]

end Li2026
