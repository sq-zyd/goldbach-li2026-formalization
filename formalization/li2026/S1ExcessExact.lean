/-
Li 2026 的 S₁ 数值部分：`ϑ(t₁,t₂,t₃)` 在论文积分域上的**精确三项形式**。

论文区域（`S1Measure.lean` 的 `s1A`、`s1B`）：

  `A = 1/500 ≤ t₃ ≤ t₂ ≤ t₁ ≤ B = 100/1149`

`theta3` 的权威定义在 `LichtmanTheta.lean` 里是八项 `max`。本文件证明：在该区域上，

  `ϑ(t₁,t₂,t₃) = max ( max ((1+t₁+t₂)/2) (153/256 - 3t₃/8) ) (ϑ₁(t₁+t₂+t₃))`，

也就是八项里只有三项能取到最大，而且这三项都是 `(t₁,t₂,t₃)` 的**仿射式**（`ϑ₁` 的分段点
`s+t₃ = μ₁ = 25/128` 在内部再分一次）。这是把 `T₃` 的积分拆成多面体、逐块精确积分的前提。

逐项说明（`θ₁ = ϑ₁(t₁)` 等记号）：
* `ϑ₁(t₁) ≤ (1+t₁)/2 ≤ (1+t₁+t₂)/2`：`thetaLevel_le_half_add` + `0 ≤ t₂`；
* `ϑ₁(t₂) ≤ (1+t₂)/2 ≤ (1+t₁+t₂)/2`：同上 + `0 ≤ t₁`；
* `ϑ₁(t₁+t₂) = (1+t₁+t₂)/2`：因为 `t₁+t₂ ≤ 2B ≤ μ₁`（`two_mul_s1B_le_mu1`）；
* `w(t₁,t₂,t₃) = 153/256 - 3t₃/8`：`ψ` 取到内部 `min`，`min` 取到第二支（见 `w3_eq_third`）；
* `w(t₁,t₃,t₂) ≤ 153/256 - 3t₂/8 ≤ 153/256 - 3t₃/8`：`w3_le_second` + `t₃ ≤ t₂`；
* `ψ(ϑ₁(t₁+t₃), t₁+2t₂+t₃) ≤ ϑ₁(t₁+t₃) ≤ (1+t₁+t₃)/2 ≤ (1+t₁+t₂)/2`：`t₃ ≤ t₂`；
* `ψ(ϑ₁(t₂+t₃), 2t₁+t₂+t₃) ≤ ϑ₁(t₂+t₃) ≤ (1+t₂+t₃)/2 ≤ (1+t₁+t₂)/2`：`t₃ ≤ t₁`。

数值（本文件只用到 `1/10` 这个粗界，全部由 `norm_num` 验证，与 Python 侧无关）：
`B = 100/1149 = 0.0870322019… < 1/10`，`2B = 0.1740644… < μ₁ = 0.1953125`。
-/
import Conjectures.Goldbach.Li2026.S1MeasureBands

namespace Li2026

/-! ## 上界用的三项：`θ₃` 的三个"候选" -/

/-- `ϑ₁(t₁+t₂+t₃)` 在左段（`t₁+t₂+t₃ ≤ μ₁`）的仿射值。 -/
theorem thetaLevel_sum_eq_left {t1 t2 t3 : ℝ} (h : t1 + t2 + t3 ≤ mu1) :
    thetaLevel (t1 + t2 + t3) = (1 + t1 + t2 + t3) / 2 := by
  rw [thetaLevel_of_le_mu h]
  ring

/-- `ϑ₁(t₁+t₂+t₃)` 在右段（`μ₁ < t₁+t₂+t₃`）的仿射值。 -/
theorem thetaLevel_sum_eq_right {t1 t2 t3 : ℝ} (h : mu1 < t1 + t2 + t3) :
    thetaLevel (t1 + t2 + t3) = 57 / 64 - 3 * (t1 + t2 + t3) / 2 :=
  thetaLevel_of_mu_lt h

/-- `θ₃` 的第 5 项 `w(t₁,t₂,t₃)` 不超过 `θ₃`（`max` 结构）。 -/
theorem theta3_ge_w3 (t1 t2 t3 : ℝ) : w3 t1 t2 t3 ≤ theta3 t1 t2 t3 := by
  unfold theta3
  exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)

/-- `θ₃` 的第 4 项 `ϑ₁(t₁+t₂+t₃)` 不超过 `θ₃`。 -/
theorem theta3_ge_thetaLevel_sum (t1 t2 t3 : ℝ) :
    thetaLevel (t1 + t2 + t3) ≤ theta3 t1 t2 t3 := by
  unfold theta3
  exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)

/-- 区域上 `w(t₁,t₂,t₃) = 153/256 - 3t₃/8`：`ψ` 的判据成立，且内部 `min` 取第二支。 -/
theorem w3_eq_third {t1 t2 t3 : ℝ}
    (h1 : 0 ≤ t1) (h1b : t1 ≤ s1B) (h2 : 0 ≤ t2) (h2b : t2 ≤ s1B)
    (h3 : 0 ≤ t3) (h3b : t3 ≤ s1B) :
    w3 t1 t2 t3 = 153 / 256 - 3 * t3 / 8 := by
  have h1' : t1 ≤ 1 / 10 := by
    have : s1B = 100 / 1149 := rfl
    rw [this] at h1b; linarith
  have h2' : t2 ≤ 1 / 10 := by
    have : s1B = 100 / 1149 := rfl
    rw [this] at h2b; linarith
  have h3' : t3 ≤ 1 / 10 := by
    have : s1B = 100 / 1149 := rfl
    rw [this] at h3b; linarith
  -- `ψ` 的判据：`(1+t₁)/2 ≤ min (min a b) c`
  have hb : (1 + t1) / 2 ≤ 153 / 256 - 3 * t3 / 8 := by nlinarith
  have ha : (1 + t1) / 2 ≤ (66 - 34 * t3) / 107 := by nlinarith
  have hc : (1 + t1) / 2 ≤ 1 - 2 * t2 := by nlinarith
  have hle : (1 + t1) / 2 ≤
      min (min ((66 - 34 * t3) / 107) (153 / 256 - 3 * t3 / 8)) (1 - 2 * t2) :=
    le_min (le_min ha hb) hc
  -- 内部 `min` 取第二支
  have hba : 153 / 256 - 3 * t3 / 8 ≤ (66 - 34 * t3) / 107 := by nlinarith
  have hbc : 153 / 256 - 3 * t3 / 8 ≤ 1 - 2 * t2 := by nlinarith
  unfold w3 psi
  rw [if_pos hle]
  rw [min_eq_right hba]
  exact min_eq_left hbc

/-! ## 主结构引理 -/

/-- **论文区域上 `ϑ` 的精确三项形式**（`S₁` 数值化的核心结构事实）：

`A ≤ t₃ ≤ t₂ ≤ t₁ ≤ B` 时 `ϑ(t₁,t₂,t₃) = max (max ((1+t₁+t₂)/2) (153/256-3t₃/8)) (ϑ₁(t₁+t₂+t₃))`。 -/
theorem theta3_eq_max_three {t1 t2 t3 : ℝ}
    (h1a : s1A ≤ t1) (h1b : t1 ≤ s1B) (h2b : t2 ≤ t1) (h3a : s1A ≤ t3) (h3b : t3 ≤ t2) :
    theta3 t1 t2 t3 = max (max ((1 + t1 + t2) / 2) (153 / 256 - 3 * t3 / 8))
      (thetaLevel (t1 + t2 + t3)) := by
  have hA0 : (0 : ℝ) < s1A := s1A_pos
  have h1 : 0 ≤ t1 := by linarith
  have h2 : 0 ≤ t2 := by linarith
  have h3 : 0 ≤ t3 := by linarith
  have h2B : t2 ≤ s1B := le_trans h2b h1b
  have h3B : t3 ≤ s1B := le_trans h3b h2B
  have h12 : t1 + t2 ≤ mu1 := by
    have h : t1 + t2 ≤ 2 * s1B := by linarith
    exact le_trans h two_mul_s1B_le_mu1
  have hA1eq : thetaLevel (t1 + t2) = (1 + t1 + t2) / 2 := by
    rw [thetaLevel_of_le_mu h12]
    ring
  have hA3eq : w3 t1 t2 t3 = 153 / 256 - 3 * t3 / 8 :=
    w3_eq_third h1 h1b h2 h2B h3 h3B
  -- `ψ` 两项的非负性
  have hpos1 : 0 ≤ thetaLevel (t1 + t3) := by
    refine le_of_lt (thetaLevel_pos (by linarith) ?_)
    have h : t1 + t3 ≤ 2 * s1B := by linarith
    have : 2 * s1B ≤ 1 / 5 := by
      have : s1B = 100 / 1149 := rfl
      rw [this]; norm_num
    linarith
  have hpos2 : 0 ≤ thetaLevel (t2 + t3) := by
    refine le_of_lt (thetaLevel_pos (by linarith) ?_)
    have h : t2 + t3 ≤ 2 * s1B := by linarith
    have : 2 * s1B ≤ 1 / 5 := by
      have : s1B = 100 / 1149 := rfl
      rw [this]; norm_num
    linarith
  -- `w(t₁,t₃,t₂) ≤ 153/256 - 3t₃/8` 所需的 `min` 非负
  have hx2 : 0 ≤ min (min ((66 - 34 * t2) / 107) (153 / 256 - 3 * t2 / 8)) (1 - 2 * t3) := by
    have h2' : t2 ≤ 1 / 10 := by
      have : s1B = 100 / 1149 := rfl
      rw [this] at h2B; linarith
    have h3' : t3 ≤ 1 / 10 := by
      have : s1B = 100 / 1149 := rfl
      rw [this] at h3B; linarith
    exact le_min (le_min (by nlinarith) (by nlinarith)) (by nlinarith)
  set R := max (max ((1 + t1 + t2) / 2) (153 / 256 - 3 * t3 / 8))
    (thetaLevel (t1 + t2 + t3)) with hR
  refine le_antisymm ?_ ?_
  · -- 八项都 `≤ R`
    have hA1R : (1 + t1 + t2) / 2 ≤ R := by
      rw [hR]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hA3R : 153 / 256 - 3 * t3 / 8 ≤ R := by
      rw [hR]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have hA2R : thetaLevel (t1 + t2 + t3) ≤ R := by
      rw [hR]; exact le_max_right _ _
    have hθ1 : thetaLevel t1 ≤ R :=
      le_trans (thetaLevel_le_half_add t1) (le_trans (by linarith) hA1R)
    have hθ2 : thetaLevel t2 ≤ R :=
      le_trans (thetaLevel_le_half_add t2) (le_trans (by linarith) hA1R)
    have hθ12 : thetaLevel (t1 + t2) ≤ R := by
      rw [hA1eq]; exact hA1R
    have hθs : thetaLevel (t1 + t2 + t3) ≤ R := hA2R
    have hw3a : w3 t1 t2 t3 ≤ R := by
      rw [hA3eq]; exact hA3R
    have hw3b : w3 t1 t3 t2 ≤ R :=
      le_trans (w3_le_second (t1 := t1) (t2 := t3) (t3 := t2) hx2)
        (le_trans (by linarith) hA3R)
    have hp1 : psi (thetaLevel (t1 + t3)) (t1 + 2 * t2 + t3) ≤ R :=
      le_trans (psi_le_left hpos1)
        (le_trans (thetaLevel_le_half_add (t1 + t3)) (le_trans (by linarith) hA1R))
    have hp2 : psi (thetaLevel (t2 + t3)) (2 * t1 + t2 + t3) ≤ R :=
      le_trans (psi_le_left hpos2)
        (le_trans (thetaLevel_le_half_add (t2 + t3)) (le_trans (by linarith) hA1R))
    unfold theta3
    exact max_le (max_le (max_le hθ1 hθ2) (max_le hθ12 hθs))
      (max_le (max_le hw3a hw3b) (max_le hp1 hp2))
  · -- 三项都 `≤ θ₃`
    have hA1 : (1 + t1 + t2) / 2 ≤ theta3 t1 t2 t3 := by
      rw [← hA1eq]; exact theta3_ge_level_pair_add t1 t2 t3
    have hA3 : 153 / 256 - 3 * t3 / 8 ≤ theta3 t1 t2 t3 := by
      rw [← hA3eq]; exact theta3_ge_w3 t1 t2 t3
    have hA2 : thetaLevel (t1 + t2 + t3) ≤ theta3 t1 t2 t3 :=
      theta3_ge_thetaLevel_sum t1 t2 t3
    rw [hR]
    exact max_le (max_le hA1 hA3) hA2

/-! ## 三项之间的分界（为后续逐块积分用） -/

/-- 三项取最大时的**等值线**。记 `s = t₁+t₂`、`A₁ = (1+s)/2`、`A₃ = 153/256 - 3t₃/8`：
* `A₁ = A₃ ⟺ s = 25/128 - 3t₃/4`；
* 左段（`s+t₃ ≤ μ₁`，此时 `A₂ = (1+s+t₃)/2`）里 `A₂ = A₃ ⟺ s = 25/128 - 7t₃/4`；
* 右段（`s+t₃ > μ₁`，此时 `A₂ = 57/64 - 3(s+t₃)/2`）里 `A₂ = A₃ ⟺ s = 25/128 - 3t₃/4`，
  **与 `A₁ = A₃` 是同一条线**；也就是说右段上 `A₂`（对 `s` 递减）与 `A₁`（对 `s` 递增）
  恰好在该线相交且都等于 `A₃`，故右段上 `max` 只取 `A₁` 或 `A₂`，`A₃` 永不单独胜出。
  更精确地：右段上 `A₂ ≥ A₃ ⟺ s ≤ 25/128 - 3t₃/4 ≤ s ⟺ A₁ ≥ A₃`，
  两者恰把右段分成 `A₂` 段与 `A₁` 段；
  左段上 `s ≤ μ₁ - t₃ < 25/128 - 3t₃/4`（`t₃ > 0`）恒有 `A₁ < A₃`，
  故左段上 `max` 只取 `A₂` 或 `A₃`。
* `ϑ₁` 的折点（`A₂` 段公式的切换处）在 `s + t₃ = μ₁`。 -/
theorem boundary_A1_eq_A3 {t1 t2 t3 : ℝ} (h1 : (1 + t1 + t2) / 2 = 153 / 256 - 3 * t3 / 8) :
    t1 + t2 = 25 / 128 - 3 * t3 / 4 := by
  linarith

theorem boundary_A2_eq_A3_right {t1 t2 t3 : ℝ} (hμ : mu1 < t1 + t2 + t3)
    (h2 : 57 / 64 - 3 * (t1 + t2 + t3) / 2 = 153 / 256 - 3 * t3 / 8) :
    t1 + t2 = 25 / 128 - 3 * t3 / 4 := by
  unfold mu1 at hμ
  linarith

end Li2026

#print axioms Li2026.theta3_eq_max_three
#print axioms Li2026.w3_eq_third
#print axioms Li2026.theta3_ge_w3
#print axioms Li2026.theta3_ge_thetaLevel_sum
#print axioms Li2026.thetaLevel_sum_eq_left
#print axioms Li2026.thetaLevel_sum_eq_right
#print axioms Li2026.boundary_A1_eq_A3
#print axioms Li2026.boundary_A2_eq_A3_right
