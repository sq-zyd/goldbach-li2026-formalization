/-
# S₂ 数值输入：`(6533916/1000000 : ℝ) ≤ (1236/50) · log(s-1)/s`

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
`main.tex:379-381`（式 (18)，与 S₁ 的 (17) 同式、只改上限 `1/11.49 → 1/6.18`）
与 `main.tex:389`：`S₂ ≥ 6.533916 · C(N) N/(log N)^2`。

## 归一化（与 S₁ 完全同一套，见 `S1PaperExpr.lean`）

* 括号 `(2/e^γ)(T0 - T1 + T2 - T3)` 中 `2/e^γ` 由 `buchstabF c u = c·buchstabF 1 u`、
  `buchstabf c u = c·buchstabf 1 u`（`DelayEquation.lean:596/599`）与 `c = 2e^γ` 精确相消；
* 在 `2 ≤ s ≤ 4` 上 `f₁(s) = log(s-1)/s`（平台 `Integrals.lean:512` `DelayData.minus_first`；
  `Buchstab.lean:211` 给 `f = 2e^γ·log(s-1)/s`）——`c = 1` 口径即本仓库 `buchstabf 1`；
* 归约后的常数：`(2/e^γ)·(1/ρ)·f(s) = (2/e^γ)·(309/50)·(2e^γ·log(s-1)/s) = 4·(309/50)·log(s-1)/s
  = (1236/50)·log(s-1)/s`（**系数不含 σ**；σ 只进入 `s = σ/ρ`）；
* `s = (19101/32000)·(309/50) = 5902209/1600000 = 3.688880625`（`S1S2ExpansionCop.lean:213`）。

## 证明（纯有理，无 γ、无浮点、无 `native_decide`）

`u = (s-2)/s = 2702209/5902209`，`(1+u)/(1-u) = s-1`，二阶 Padé 下界
（`padlog_lower 2`，`S1BuchstabFCert.lean:282`）：
`log(s-1) ≥ 2u + 2u³/3 = 0.97958...`，而所需下界
`L_need = (6533916/1000000)·s·50/1236 = 0.9750338243...`；余量 ≈ 0.0046。
最后 `(6533916/1000000)·s ≤ (1236/50)·log(s-1)` 除以 `s > 0`（`le_div_iff₀`）得结论。
-/
import Conjectures.Goldbach.Li2026.S1BuchstabFCert

namespace Li2026

/-- `s = (19101/32000) · (309/50) = 5902209/1600000`（`19101/32000` 是 `theta` 系数，
`309/50 = 1/ρ` 是 `N^{50/309}` 的倒数，见 `S1S2ExpansionCop.lean:213`）。 -/
theorem S2_s_eq : ((19101 / 32000 : ℝ) * (309 / 50)) = 5902209 / 1600000 := by
  norm_num

/-- `s - 1 = 4302209/1600000`。 -/
theorem S2_s_sub_one : ((5902209 / 1600000 : ℝ) - 1) = 4302209 / 1600000 := by
  norm_num

/-- 论文系数 `4·(309/50) = 1236/50`（`2/e^γ` 与 `f = 2e^γ·log(s-1)/s` 精确相消，
系数不含 σ）。 -/
theorem S2_coef_eq : ((1236 / 50 : ℝ)) = 4 * (309 / 50) := by
  norm_num

/-- 对数下界：`u = 2702209/5902209`，二阶 Padé 给
`2u + 2u³/3 ≤ log((1+u)/(1-u)) = log(s-1)`。 -/
theorem S2_log_lower :
    (2 * ((2702209 / 5902209 : ℝ) + (2702209 / 5902209 : ℝ) ^ 3 / 3))
      ≤ Real.log (4302209 / 1600000) := by
  have hu0 : (0 : ℝ) ≤ 2702209 / 5902209 := by norm_num
  have hu1 : (2702209 / 5902209 : ℝ) < 1 := by norm_num
  have h := padlog_lower 2 hu0 hu1
  have hsum : (∑ k ∈ Finset.range 2, (2702209 / 5902209 : ℝ) ^ (2 * k + 1) / (2 * k + 1))
      = (2702209 / 5902209 : ℝ) + (2702209 / 5902209 : ℝ) ^ 3 / 3 := by
    norm_num [Finset.sum_range_succ]
  have heq : (1 + 2702209 / 5902209 : ℝ) / (1 - 2702209 / 5902209) = 4302209 / 1600000 := by
    norm_num
  rw [hsum, heq] at h
  exact h

/-- **S₂ 的数值核心**：`(6533916/1000000 : ℝ) ≤ (1236/50) · log(s-1)/s`，
`s = 5902209/1600000`。 -/
theorem S2NumericCore_holds :
    (6533916 / 1000000 : ℝ) ≤
      (1236 / 50) * Real.log (5902209 / 1600000 - 1) / (5902209 / 1600000) := by
  have hs : (0 : ℝ) < (5902209 / 1600000 : ℝ) := by norm_num
  have hlog' : (2 * ((2702209 / 5902209 : ℝ) + (2702209 / 5902209 : ℝ) ^ 3 / 3))
      ≤ Real.log (5902209 / 1600000 - 1) := by
    rw [S2_s_sub_one]
    exact S2_log_lower
  have hkey : (6533916 / 1000000 : ℝ) * (5902209 / 1600000)
      ≤ (1236 / 50) * (2 * ((2702209 / 5902209 : ℝ) + (2702209 / 5902209 : ℝ) ^ 3 / 3)) := by
    norm_num
  have hmono : (1236 / 50) * (2 * ((2702209 / 5902209 : ℝ) + (2702209 / 5902209 : ℝ) ^ 3 / 3))
      ≤ (1236 / 50) * Real.log (5902209 / 1600000 - 1) :=
    mul_le_mul_of_nonneg_left hlog' (by norm_num)
  have hmain : (6533916 / 1000000 : ℝ) * (5902209 / 1600000)
      ≤ (1236 / 50) * Real.log (5902209 / 1600000 - 1) := le_trans hkey hmono
  rw [le_div_iff₀ hs]
  exact hmain

end Li2026
