/-
# `GrowthBound` 组装（一题一原子版）

把 `AnalyticEnvelope.GrowthBound` 的组装拆成小引理，每条只出现一个 `Real.rpow` 原子、
一次 `linarith`/`nlinarith`（上一轮 whnf 心跳超时的根因：一条证明里 ≥3 个 `rpow` 原子）。

主链（常数一律整数、指数往小的取，避开 `2/k`）：记 `a = N^{1/4}`、`L = log N`、`z = ⌈N^{1/k}⌉₊`：

* `k ≥ 11.49 > 4 ⇒ 1/k ≤ 1/4` ⇒ `z ≤ 2N^{1/k} ≤ 2a`；
* `log z ≤ log 2 + (1/4)L`，`log 2 ≤ L`、`L ≥ 1` ⇒ `1 + log z ≤ 3L`；
* `(1+log z)^4 ≤ 81L^4`、`z² ≤ 4a²`、`z ≤ 2a²L^4` ⇒ `z + z²(1+log z)^4 ≤ 512a²L^4`；
* `a² = N^{1/2}`、`N^{3/4} = N/a`；`errTerm = εN/(pL²) ≥ εN^{3/4}/L²`（`p ≤ a`）；
* 只剩 `512L^6 ≤ εa`，即 `512(log N)^6/N^{1/4} → 0`。
-/
import Mathlib
import Conjectures.Goldbach.Li2026.AnalyticEnvelope

open Filter Asymptotics

namespace Li2026

/-! ## 1. 两条 `rpow` 恒等式 -/

theorem rpow_quarter_sq (N : ℕ) (hN : 0 < N) :
    (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
  have h0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [← Real.rpow_add h0]
  norm_num

theorem rpow_three_quarter (N : ℕ) (hN : 0 < N) :
    (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) / (N : ℝ) ^ (1 / 4 : ℝ) := by
  have h0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h : (3 / 4 : ℝ) = 1 - 1 / 4 := by norm_num
  rw [h, Real.rpow_sub h0, Real.rpow_one]

/-! ## 2. 取整的两个界 -/

/-- ① `⌈N^{1/k}⌉₊ ≤ 2 N^{1/k}`（`N ≥ 1`，`k > 0`）。 -/
theorem ceil_rpow_le_two (N : ℕ) {k : ℝ} (hk : 0 < k) (hN : 1 ≤ N) :
    ((⌈((N : ℝ) ^ (1 / k))⌉₊ : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / k) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    have h : (0 : ℕ) < N := by omega
    exact_mod_cast h
  have hx0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 / k) := (Real.rpow_pos_of_pos hN0 _).le
  have hx1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / k) := by
    refine Real.one_le_rpow ?_ ?_
    · exact_mod_cast hN
    · positivity
  have hlt := Nat.ceil_lt_add_one hx0
  linarith

/-- ② `log ⌈N^{1/k}⌉₊ ≤ log 2 + (1/k)·log N`（`N ≥ 1`，`k > 0`）。 -/
theorem log_ceil_rpow_le (N : ℕ) {k : ℝ} (hk : 0 < k) (hN : 1 ≤ N) :
    Real.log (((⌈((N : ℝ) ^ (1 / k))⌉₊ : ℕ)) : ℝ)
      ≤ Real.log 2 + (1 / k) * Real.log (N : ℝ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    have h : (0 : ℕ) < N := by omega
    exact_mod_cast h
  have hx0 : (0 : ℝ) < (N : ℝ) ^ (1 / k) := Real.rpow_pos_of_pos hN0 _
  have hx1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / k) := by
    refine Real.one_le_rpow ?_ ?_
    · exact_mod_cast hN
    · positivity
  have hz1 : (1 : ℝ) ≤ (((⌈((N : ℝ) ^ (1 / k))⌉₊ : ℕ)) : ℝ) := by
    have hle := Nat.le_ceil ((N : ℝ) ^ (1 / k))
    linarith
  have hz0 : (0 : ℝ) < (((⌈((N : ℝ) ^ (1 / k))⌉₊ : ℕ)) : ℝ) := by linarith
  have hle : (((⌈((N : ℝ) ^ (1 / k))⌉₊ : ℕ)) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / k) :=
    ceil_rpow_le_two N hk hN
  calc Real.log ((((⌈((N : ℝ) ^ (1 / k))⌉₊ : ℕ)) : ℝ))
      ≤ Real.log (2 * (N : ℝ) ^ (1 / k)) := Real.log_le_log hz0 hle
    _ = Real.log 2 + (1 / k) * Real.log (N : ℝ) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hx0), Real.log_rpow hN0]

/-! ## 3. 四条纯算术小引理（无 `rpow` 原子） -/

/-- ③ `z ≤ 2a`、`0 ≤ z` ⇒ `z² ≤ 4a²`。 -/
theorem sq_le_four {z a : ℝ} (hz0 : 0 ≤ z) (hzle : z ≤ 2 * a) : z ^ 2 ≤ 4 * (a * a) := by
  have h1 : z * z ≤ (2 * a) * (2 * a) := mul_self_le_mul_self hz0 hzle
  have h2 : (2 * a) * (2 * a) = 4 * (a * a) := by ring
  have h3 : z ^ 2 = z * z := by ring
  linarith

/-- ④ `1 + log z ≤ 3L`。 -/
theorem one_add_log_le_three {z L : ℝ} (hz1 : 1 ≤ z) (hlog2 : Real.log 2 ≤ L) (hL1 : 1 ≤ L)
    (hlogz : Real.log z ≤ Real.log 2 + L / 4) : 1 + Real.log z ≤ 3 * L := by
  have h0 : (0 : ℝ) ≤ Real.log z := Real.log_nonneg hz1
  nlinarith

/-- ⑤ `1 + log z ≤ 3L`、`1 ≤ z` ⇒ `(1+log z)^4 ≤ 81L^4`。 -/
theorem pow4_le {z L : ℝ} (hz1 : 1 ≤ z) (h3L : 1 + Real.log z ≤ 3 * L) :
    (1 + Real.log z) ^ 4 ≤ 81 * L ^ 4 := by
  have h0 : (0 : ℝ) ≤ 1 + Real.log z := by
    have := Real.log_nonneg hz1
    linarith
  have h := pow_le_pow_left₀ h0 h3L 4
  have h81 : (3 * L) ^ 4 = 81 * L ^ 4 := by ring
  rw [h81] at h
  exact h

/-- ⑥ 主链：`z + z²(1+log z)^4 ≤ 512 a²L⁴`。 -/
theorem chain_bound {z a L : ℝ} (hz1 : 1 ≤ z) (ha1 : 1 ≤ a) (hL1 : 1 ≤ L)
    (hzle : z ≤ 2 * a) (hlog2 : Real.log 2 ≤ L)
    (hlogz : Real.log z ≤ Real.log 2 + L / 4) :
    z + z ^ 2 * (1 + Real.log z) ^ 4 ≤ 512 * (a * a) * L ^ 4 := by
  have hz0 : (0 : ℝ) < z := by linarith
  have h3L := one_add_log_le_three hz1 hlog2 hL1 hlogz
  have hpow4 := pow4_le hz1 h3L
  have hsq := sq_le_four hz0.le hzle
  have haa1 : (1 : ℝ) ≤ a * a := by nlinarith
  have hL41 : (1 : ℝ) ≤ L ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL1 4
    simpa using h
  have hprod : z ^ 2 * (1 + Real.log z) ^ 4 ≤ 324 * (a * a) * L ^ 4 := by
    have h := mul_le_mul hsq hpow4 (by positivity) (by positivity)
    have h2 : 4 * (a * a) * (81 * L ^ 4) = 324 * (a * a) * L ^ 4 := by ring
    linarith
  have hsmall : z ≤ 2 * (a * a) * L ^ 4 := by
    have h1 : (1 : ℝ) ≤ (a * a) * L ^ 4 := by nlinarith
    have h2 : (0 : ℝ) ≤ a := by linarith
    have h3 : a ≤ (a * a) * L ^ 4 := by nlinarith
    nlinarith
  have hbase : (0 : ℝ) ≤ (a * a) * L ^ 4 := by positivity
  nlinarith

/-! ## 4. 两条收口引理 -/

/-- ⑦ 由 `512L⁶ ≤ εa`（`a = N^{1/4}`）得 `512a²L⁴ ≤ εN^{3/4}/L²`。 -/
theorem final_le {N : ℕ} {ε L a : ℝ} (hN : 0 < N) (ha : a = (N : ℝ) ^ (1 / 4 : ℝ))
    (hL0 : 0 < L) (h512 : 512 * L ^ 6 ≤ ε * a) :
    512 * (a * a) * L ^ 4 ≤ ε * (N : ℝ) ^ (3 / 4 : ℝ) / L ^ 2 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have haa : a * a = (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [ha]
    exact rpow_quarter_sq N hN
  have ha0 : (0 : ℝ) < a := by
    rw [ha]
    exact Real.rpow_pos_of_pos hN0 _
  have h3 : a * (a * a) = (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [haa, ha]
    rw [← Real.rpow_add hN0]
    norm_num
  have hA : 512 * L ^ 6 * (a * a) ≤ ε * a * (a * a) :=
    mul_le_mul_of_nonneg_right h512 (mul_nonneg ha0.le ha0.le)
  have hB : ε * a * (a * a) = ε * (N : ℝ) ^ (3 / 4 : ℝ) := by
    calc ε * a * (a * a) = ε * (a * (a * a)) := by ring
      _ = ε * (N : ℝ) ^ (3 / 4 : ℝ) := by rw [h3]
  have hL2 : (0 : ℝ) < L ^ 2 := by positivity
  have h1 : 512 * (a * a) * L ^ 4 = 512 * L ^ 6 * (a * a) / L ^ 2 := by
    field_simp
  rw [h1, ← hB]
  exact div_le_div_of_nonneg_right hA hL2.le
/-! ## 5. 未完成部分（卡点记录，2026-12-12 第 59 步续二）

⑧ `err_term_ge`：`ε N^{3/4}/L² ≤ errTerm N ε p`（`p ≤ N^{1/4}`）。
按「不 `rw [errTerm]`、改用 `show`」的写法，`show` 之后的目标是

    ε * (↑N ^ (3 / 4)) / Real.log ↑N ^ 2 ≤ ε * (↑N / ↑p / Real.log ↑N ^ 2)

之后 `rw [rpow_three_quarter]` 再做一次 `div_le_div_of_nonneg_right` +
`mul_le_mul_of_nonneg_left`，仍然报

    (deterministic) timeout at whnf, maximum number of heartbeats (1000000) has been reached

即：**把该定理的 `maxHeartbeats` 提到 1,000,000 也不收敛**（整文件 72.3 s 后仍报错）。
结论：不是「常数慢」，而是 `Real.rpow`（本 fork 用 Cauchy 表示）在目标里出现时，
`whnf` 展开不终止。⑨ `growthBound_holds` 依赖 ⑧，故一并撤出。

下一步（不再在 Lean 侧碰 `Real.rpow` 的展开）：把 ⑧ 改成**抽象 `a` 的形式**——
`err_term_ge {N p : ℕ} {ε a : ℝ} (ha : a = N^{1/4}) (hp2 : (p:ℝ) ≤ a) : …`，
陈述里只出现 `a * (a * a)`（由 `h34 : N^{3/4} = a*(a*a)` 在调用处 `rw`），
这样 `whnf` 不需要展开任何 `Real.rpow`。 -/

end Li2026
