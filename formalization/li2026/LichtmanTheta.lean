/-
Lichtman 2023 的显式分布水平函数 ϑ(t) 与 ϑ(t₁,t₂,t₃)。

来源：J. D. Lichtman, *Primes in arithmetic progressions to large moduli, and Goldbach beyond the
square-root barrier*, arXiv:2309.08522v1（即 Li 2026 的 `\cite{Lichtman3}`），本地源码
`C:\Users\zyd\goldbach\papers\lichtman3\primesAPGold2.tex`：

* `eq:thetat`（tex:1354-1358）：
  `ϑ(t) = ϑ_α(t) := min((1+t)/2, (1-(3/2-2θ)t)/(1+θ), 1-(αθ+3t)/2)`，
  平衡点 `μ = min((1-θ)/(4-3θ), (1-αθ)/4)`（tex:1359）；
* `eq:thetat123`（tex:1386-1393，Proposition `prop:piecewiseeta`）：
  `ϑ(t₁,t₂,t₃) := max{ ϑ(t₁), ϑ(t₂), ϑ(t₁+t₂), ϑ(t₁+t₂+t₃), w(t₁,t₂,t₃), w(t₁,t₃,t₂),
                         ψ(ϑ(t₁+t₃), t₁+2t₂+t₃), ψ(ϑ(t₂+t₃), 2t₁+t₂+t₃) }`，
  其中 `ψ(x,y) = x·1[x≥y]`，
  `w(t₁,t₂,t₃) = ψ(min{ ((5-4θ)-(3-4θ)t₃)/(8-6θ), (5-αθ-3t₃)/8, 1-2t₂ }, (1+t₁)/2)`。

本文件取 Li 2026 的 S₃ 所用的那一支：`α = 1`、`θ = 7/32`（Kim–Sarnak），此时
`μ₁ = (1-θ)/4 = 25/128`、`ϑ₁(μ₁) = 153/256`，且 `t > μ₁` 时 `min` 的较小者恒为
`1-(θ+3t)/2 = 57/64 - 3t/2`（另一候选 `(1-(3/2-2θ)t)/(1+θ)` 在 `t = μ₁` 处更大且斜率更平，
故交点右侧恒被后者压住）。

注意：`ϑ₁(t)` 对 `t > 19/32` 会变负，这是原公式的正常行为——论文只在 `t₁ ≤ μ₁`（`tex:1384`）
和 `t₁+t₂+t₃ ≤ 25/128 + 2/11.49 < 19/32` 的范围内使用它，所以本文件的 `pos` / `half_le`
都带了必要的区间假设。`25/128` 正是 Li 2026 的 (16) 的积分上限（`main.tex:400`），与
Lichtman 的平衡点 `μ₁` 是同一个数。
-/
import Mathlib

namespace Li2026

/-- 平衡点 `μ₁ = (1-θ)/4`，`θ = 7/32`（Lichtman3 tex:1359 在 `α = 1` 时的第二项）。 -/
noncomputable def mu1 : ℝ := 25 / 128

/-- 单变量分布水平 `ϑ₁(t)`（Lichtman3 tex:1361-1368 在 `α = 1`、`θ = 7/32` 下的分片形式）。 -/
noncomputable def thetaLevel (t : ℝ) : ℝ :=
  if t ≤ mu1 then (1 + t) / 2 else 57 / 64 - 3 * t / 2

/-- `ψ(x,y) = x·1[x≥y]`（Lichtman3 tex:1390）。 -/
noncomputable def psi (x y : ℝ) : ℝ := if y ≤ x then x else 0

/-- `w(t₁,t₂,t₃)`（Lichtman3 tex:1392）在 `α = 1`、`θ = 7/32` 下：
`((5-4θ)-(3-4θ)t₃)/(8-6θ) = (66-34t₃)/107`、`(5-θ-3t₃)/8 = 153/256 - 3t₃/8`。 -/
noncomputable def w3 (t1 t2 t3 : ℝ) : ℝ :=
  psi (min (min ((66 - 34 * t3) / 107) (153 / 256 - 3 * t3 / 8)) (1 - 2 * t2)) ((1 + t1) / 2)

/-- 三变量分布水平 `ϑ(t₁,t₂,t₃)`（Lichtman3 tex:1386-1393）：八项之 `max`。 -/
noncomputable def theta3 (t1 t2 t3 : ℝ) : ℝ :=
  max (max (max (thetaLevel t1) (thetaLevel t2))
           (max (thetaLevel (t1 + t2)) (thetaLevel (t1 + t2 + t3))))
      (max (max (w3 t1 t2 t3) (w3 t1 t3 t2))
           (max (psi (thetaLevel (t1 + t3)) (t1 + 2 * t2 + t3))
                (psi (thetaLevel (t2 + t3)) (2 * t1 + t2 + t3))))

/-- 平衡点处取到 `ϑ₁(μ₁) = (1+25/128)/2 = 153/256`（Lichtman3 tex:1360 附近的计算）。 -/
theorem thetaLevel_at_mu : thetaLevel mu1 = 153 / 256 := by
  unfold thetaLevel mu1
  norm_num

/-- `t ≤ μ₁` 时的分片值。 -/
theorem thetaLevel_of_le_mu {t : ℝ} (h : t ≤ mu1) : thetaLevel t = (1 + t) / 2 := by
  unfold thetaLevel
  simp [h]

/-- `μ₁ < t` 时的分片值。 -/
theorem thetaLevel_of_mu_lt {t : ℝ} (h : mu1 < t) : thetaLevel t = 57 / 64 - 3 * t / 2 := by
  unfold thetaLevel
  simp [not_le.mpr h]

/-- `ϑ₁(t) ≤ 1` 对一切 `t` 成立。 -/
theorem thetaLevel_le_one (t : ℝ) : thetaLevel t ≤ 1 := by
  by_cases h : t ≤ mu1
  · rw [thetaLevel_of_le_mu h]
    have hmu : mu1 ≤ 1 := by unfold mu1; norm_num
    linarith
  · have ht : mu1 < t := not_le.mp h
    rw [thetaLevel_of_mu_lt ht]
    unfold mu1 at ht
    linarith

/-- `0 < ϑ₁(t)` 在 `t ∈ (0, 19/32)` 上成立（`t ≥ 19/32` 时原公式会变负，论文不使用该区间）。 -/
theorem thetaLevel_pos {t : ℝ} (h0 : 0 < t) (h : t < 19 / 32) : 0 < thetaLevel t := by
  by_cases hh : t ≤ mu1
  · rw [thetaLevel_of_le_mu hh]; linarith
  · rw [thetaLevel_of_mu_lt (not_le.mp hh)]; linarith

/-- `1/2 ≤ ϑ₁(t)` 在 `t ∈ (0, 25/96]` 上成立（`25/96 = 0.2604…` 是 `57/64-3t/2 ≥ 1/2` 的临界点）。 -/
theorem thetaLevel_half_le {t : ℝ} (h0 : 0 < t) (h : t ≤ 25 / 96) : 1 / 2 ≤ thetaLevel t := by
  by_cases hh : t ≤ mu1
  · rw [thetaLevel_of_le_mu hh]; linarith
  · rw [thetaLevel_of_mu_lt (not_le.mp hh)]; linarith

/-- `t ≤ μ₁` 上 `ϑ₁` 单调递增（与 `(1+t)/2` 一致）。 -/
theorem thetaLevel_mono_on_left {t₁ t₂ : ℝ} (h1 : t₁ ≤ t₂) (h2 : t₂ ≤ mu1) :
    thetaLevel t₁ ≤ thetaLevel t₂ := by
  have h1' : t₁ ≤ mu1 := le_trans h1 h2
  rw [thetaLevel_of_le_mu h1', thetaLevel_of_le_mu h2]
  linarith

/-- `ϑ(t₁,t₂,t₃) ≥ ϑ(t₁)`：八项 `max` 的第一项。 -/
theorem theta3_ge_thetaLevel (t1 t2 t3 : ℝ) : thetaLevel t1 ≤ theta3 t1 t2 t3 := by
  unfold theta3
  refine le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)

/-- `ϑ(t₁,t₂,t₃) ≥ ϑ(t₂)`。 -/
theorem theta3_ge_thetaLevel_two (t1 t2 t3 : ℝ) : thetaLevel t2 ≤ theta3 t1 t2 t3 := by
  unfold theta3
  refine le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)

/-- `1/2 ≤ ϑ₁(t₁)` 时 `1/2 ≤ ϑ(t₁,t₂,t₃)`。 -/
theorem theta3_ge_half {t1 t2 t3 : ℝ} (h0 : 0 < t1) (h : t1 ≤ 25 / 96) :
    1 / 2 ≤ theta3 t1 t2 t3 :=
  le_trans (thetaLevel_half_le h0 h) (theta3_ge_thetaLevel t1 t2 t3)

/-- `0 < t₁ < 19/32` 时 `ϑ(t₁,t₂,t₃) > 0`。 -/
theorem theta3_pos {t1 t2 t3 : ℝ} (h0 : 0 < t1) (h : t1 < 19 / 32) : 0 < theta3 t1 t2 t3 :=
  lt_of_lt_of_le (thetaLevel_pos h0 h) (theta3_ge_thetaLevel t1 t2 t3)

end Li2026
