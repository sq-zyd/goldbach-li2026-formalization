/-
# S₁ 分带测度：`ϑ(t₁,t₂,t₃)` 的可证上界与分带包含关系

本文件只做纯代数（`max`/`if` 展开 + `linarith`），不涉及积分。它是分带测度
`μ_k = ∫∫∫_{E₃ ∈ [k,k')} 1/(t₁t₂t₃²)` 上界证明的代数前置件。

背景：`E₃ = (ϑ(t₁,t₂,t₃) − t₁ − t₂ − t₃)/t₃`，`F` 单调递减，所以若把 `F` 换成
阶梯函数（带 `[k,k')` 上取 `F(k)`），误差是 `Σ_k ∫_{E₃∈band}(F(k) − F(E₃))`；要把它
压到预算内，关键是把 `{E₃ ≥ k}` 包含进一个 `t₃` 的显式区间。

主引理 `theta3_le_pair_add_half`：在区域 `t₃ ≤ t₂ ≤ t₁`、`t₁+t₂ ≤ μ₁` 上
`ϑ(t₁,t₂,t₃) ≤ max ((1+t₁+t₂)/2 + t₃/2) (153/256 − 3t₃/8)`。
左支来自 `ϑ₁(t₁+t₂+t₃) = (1+t₁+t₂+t₃)/2`（`t₁+t₂+t₃ ≤ μ₁` 时精确）；
右支来自 `w(t₁,t₂,t₃) ≤ 153/256 − 3t₃/8`（`min` 的第二项）。

用它可得分带包含（`theta3_band_upper` / `theta3_band_lower`）：
`E₃ ∈ [k,k')` ⇒ `(1−t₁−t₂)/(2(k'+1)) < t₃ ≤ max ((1−t₁−t₂)/(2k+1))
((153/256−t₁−t₂)/(k+11/8))`。

注意（重要）：这些包含关系给出的 `μ_k` 上界**大于**先前预算表里的“真值”列——
后者来自 `lab/s1-paper-expr-numeric.py` 的一个替换变量 bug（`θ3(t₁,t₂,u)` 应为
`θ3(t₁,t₂,A/u)`，`u = A/t₃`）。修正后 `bracket = 12.902161…`（不是 `12.9022258`），
分带真值也更大；详见 `lab/s1-band-*.py` 与最终报告。本文件的定理与那个 bug 无关，
它们是对 Lean 原式 `S1paperT3` 的 `ϑ` 的逐点界。
-/
import Conjectures.Goldbach.Li2026.S1PaperExpr
import Conjectures.Goldbach.Li2026.S1Measure

namespace Li2026

open scoped intervalIntegral

/-! ## 基本逐点界 -/

/-- `ϑ₁(t) ≤ (1+t)/2` 对一切实数 `t` 成立。 -/
theorem thetaLevel_le_half_add (t : ℝ) : thetaLevel t ≤ (1 + t) / 2 := by
  by_cases h : t ≤ mu1
  · rw [thetaLevel_of_le_mu h]
  · have ht : mu1 < t := not_le.mp h
    rw [thetaLevel_of_mu_lt ht]
    unfold mu1 at ht
    linarith

/-- `ϑ₁(t) ≤ 153/256` 对一切实数 `t` 成立。 -/
theorem thetaLevel_le_153 (t : ℝ) : thetaLevel t ≤ 153 / 256 := by
  by_cases h : t ≤ mu1
  · rw [thetaLevel_of_le_mu h]
    unfold mu1 at h
    linarith
  · have ht : mu1 < t := not_le.mp h
    rw [thetaLevel_of_mu_lt ht]
    unfold mu1 at ht
    linarith

/-- `w(t₁,t₂,t₃) ≤ 153/256 − 3t₃/8`（当内部 `min` 非负时）。 -/
theorem w3_le_second {t1 t2 t3 : ℝ}
    (hx : 0 ≤ min (min ((66 - 34 * t3) / 107) (153 / 256 - 3 * t3 / 8)) (1 - 2 * t2)) :
    w3 t1 t2 t3 ≤ 153 / 256 - 3 * t3 / 8 := by
  unfold w3
  refine le_trans (psi_le_left hx) ?_
  exact le_trans (min_le_left _ _) (min_le_right _ _)

/-- `w(t₁,t₂,t₃) ≤ 153/256`（`t₃ ≥ 0`）。 -/
theorem w3_le_153 (t1 t2 t3 : ℝ) (h3 : 0 ≤ t3) : w3 t1 t2 t3 ≤ 153 / 256 := by
  unfold w3 psi
  by_cases h : (1 + t1) / 2 ≤ min (min ((66 - 34 * t3) / 107) (153 / 256 - 3 * t3 / 8)) (1 - 2 * t2)
  · rw [if_pos h]
    calc min (min ((66 - 34 * t3) / 107) (153 / 256 - 3 * t3 / 8)) (1 - 2 * t2)
        ≤ min ((66 - 34 * t3) / 107) (153 / 256 - 3 * t3 / 8) := min_le_left _ _
      _ ≤ 153 / 256 - 3 * t3 / 8 := min_le_right _ _
      _ ≤ 153 / 256 := by linarith
  · rw [if_neg h]
    norm_num

/-! ## 主上界 -/

/-- 区域 `t₃ ≤ t₂ ≤ t₁`、`t₁+t₂ ≤ μ₁` 上 `ϑ` 的显式上界。 -/
theorem theta3_le_pair_add_half {t1 t2 t3 : ℝ}
    (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) (ht : t3 ≤ t2)
    (h12 : t1 + t2 ≤ mu1)
    (hx1 : 0 ≤ min (min ((66 - 34 * t3) / 107) (153 / 256 - 3 * t3 / 8)) (1 - 2 * t2))
    (hx2 : 0 ≤ min (min ((66 - 34 * t2) / 107) (153 / 256 - 3 * t2 / 8)) (1 - 2 * t3))
    (hpos1 : 0 ≤ thetaLevel (t1 + t3)) (hpos2 : 0 ≤ thetaLevel (t2 + t3)) :
    theta3 t1 t2 t3 ≤ max ((1 + t1 + t2) / 2 + t3 / 2) (153 / 256 - 3 * t3 / 8) := by
  set M := max ((1 + t1 + t2) / 2 + t3 / 2) (153 / 256 - 3 * t3 / 8) with hM
  have hA : (1 + t1 + t2) / 2 + t3 / 2 ≤ M := le_max_left _ _
  have hB : 153 / 256 - 3 * t3 / 8 ≤ M := le_max_right _ _
  have hθ1 : thetaLevel t1 ≤ M := by
    refine le_trans (thetaLevel_le_half_add t1) (le_trans ?_ hA)
    linarith
  have hθ2 : thetaLevel t2 ≤ M := by
    refine le_trans (thetaLevel_le_half_add t2) (le_trans ?_ hA)
    linarith
  have hθ12 : thetaLevel (t1 + t2) ≤ M := by
    rw [thetaLevel_of_le_mu h12]
    refine le_trans ?_ hA
    linarith
  have hθs : thetaLevel (t1 + t2 + t3) ≤ M := by
    refine le_trans (thetaLevel_le_half_add (t1 + t2 + t3)) (le_trans ?_ hA)
    linarith
  have hw3a : w3 t1 t2 t3 ≤ M :=
    le_trans (w3_le_second hx1) hB
  have hw3b : w3 t1 t3 t2 ≤ M := by
    refine le_trans (le_trans (w3_le_second (t1 := t1) (t2 := t3) (t3 := t2) hx2) ?_) hB
    linarith
  have hpsi1 : psi (thetaLevel (t1 + t3)) (t1 + 2 * t2 + t3) ≤ M := by
    refine le_trans (psi_le_left hpos1) (le_trans (thetaLevel_le_half_add (t1 + t3)) (le_trans ?_ hA))
    linarith
  have hpsi2 : psi (thetaLevel (t2 + t3)) (2 * t1 + t2 + t3) ≤ M := by
    refine le_trans (psi_le_left hpos2) (le_trans (thetaLevel_le_half_add (t2 + t3)) (le_trans ?_ hA))
    linarith
  unfold theta3
  exact max_le
    (max_le (max_le hθ1 hθ2) (max_le hθ12 hθs))
    (max_le (max_le hw3a hw3b) (max_le hpsi1 hpsi2))

/-! ## 论文区域上的具体化 -/

/-- 论文区域 `s1A ≤ t₃ ≤ t₂ ≤ t₁ ≤ s1B` 上主引理的全部假设都成立。 -/
theorem theta3_le_pair_add_half_on {t1 t2 t3 : ℝ}
    (h1a : s1A ≤ t1) (h1b : t1 ≤ s1B) (h2a : s1A ≤ t2) (h2b : t2 ≤ t1)
    (h3a : s1A ≤ t3) (h3b : t3 ≤ t2) :
    theta3 t1 t2 t3 ≤ max ((1 + t1 + t2) / 2 + t3 / 2) (153 / 256 - 3 * t3 / 8) := by
  have hA0 : (0 : ℝ) < s1A := s1A_pos
  have hB0 : (0 : ℝ) < s1B := s1B_pos
  have h3le : t3 ≤ s1B := le_trans h3b (le_trans h2b h1b)
  have h2le : t2 ≤ s1B := le_trans h2b h1b
  have h12 : t1 + t2 ≤ mu1 := by
    have h2s : t1 + t2 ≤ 2 * s1B := by linarith
    exact le_trans h2s two_mul_s1B_le_mu1
  have hx1 : 0 ≤ min (min ((66 - 34 * t3) / 107) (153 / 256 - 3 * t3 / 8)) (1 - 2 * t2) := by
    have h66 : 0 ≤ (66 - 34 * t3) / 107 := by
      unfold s1B at h3le
      nlinarith
    have h153 : 0 ≤ 153 / 256 - 3 * t3 / 8 := by
      unfold s1B at h3le
      nlinarith
    have h12' : 0 ≤ 1 - 2 * t2 := by
      unfold s1B at h2le
      nlinarith
    exact le_min (le_min h66 h153) h12'
  have hx2 : 0 ≤ min (min ((66 - 34 * t2) / 107) (153 / 256 - 3 * t2 / 8)) (1 - 2 * t3) := by
    have h66 : 0 ≤ (66 - 34 * t2) / 107 := by
      unfold s1B at h2le
      nlinarith
    have h153 : 0 ≤ 153 / 256 - 3 * t2 / 8 := by
      unfold s1B at h2le
      nlinarith
    have h12' : 0 ≤ 1 - 2 * t3 := by
      unfold s1B at h3le
      nlinarith
    exact le_min (le_min h66 h153) h12'
  have hpos1 : 0 ≤ thetaLevel (t1 + t3) := by
    refine le_of_lt (thetaLevel_pos ?_ ?_)
    · linarith
    · unfold s1B at h1b h3le
      nlinarith
  have hpos2 : 0 ≤ thetaLevel (t2 + t3) := by
    refine le_of_lt (thetaLevel_pos ?_ ?_)
    · linarith
    · unfold s1B at h2le h3le
      nlinarith
  exact theta3_le_pair_add_half (le_of_lt (lt_of_lt_of_le hA0 h1a)) (le_of_lt (lt_of_lt_of_le hA0 h2a))
    (le_of_lt (lt_of_lt_of_le hA0 h3a)) h3b h12 hx1 hx2 hpos1 hpos2

/-! ## 分带包含关系 -/

/-- `E₃ ≥ k` ⇒ `t₃ ≤ max ((1−t₁−t₂)/(2k+1)) ((153/256−t₁−t₂)/(k+11/8))`。 -/
theorem theta3_band_upper {t1 t2 t3 k : ℝ}
    (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h3 : 0 < t3) (ht : t3 ≤ t2)
    (h12 : t1 + t2 ≤ mu1) (hk : 0 ≤ k)
    (hx1 : 0 ≤ min (min ((66 - 34 * t3) / 107) (153 / 256 - 3 * t3 / 8)) (1 - 2 * t2))
    (hx2 : 0 ≤ min (min ((66 - 34 * t2) / 107) (153 / 256 - 3 * t2 / 8)) (1 - 2 * t3))
    (hpos1 : 0 ≤ thetaLevel (t1 + t3)) (hpos2 : 0 ≤ thetaLevel (t2 + t3))
    (hE : k ≤ (theta3 t1 t2 t3 - t1 - t2 - t3) / t3) :
    t3 ≤ max ((1 - t1 - t2) / (2 * k + 1)) ((153 / 256 - t1 - t2) / (k + 11 / 8)) := by
  have h3pos : 0 < t3 := h3
  have hkey : t1 + t2 + (k + 1) * t3 ≤ theta3 t1 t2 t3 := by
    have := (le_div_iff₀ h3pos).mp hE
    nlinarith
  have hM := theta3_le_pair_add_half h1 h2 (le_of_lt h3) ht h12 hx1 hx2 hpos1 hpos2
  rcases le_max_iff.mp (le_trans hkey hM) with hcase | hcase
  · have hA : t3 ≤ (1 - t1 - t2) / (2 * k + 1) := by
      rw [le_div_iff₀ (by linarith : (0:ℝ) < 2 * k + 1)]
      nlinarith
    exact le_trans hA (le_max_left _ _)
  · have hB : t3 ≤ (153 / 256 - t1 - t2) / (k + 11 / 8) := by
      rw [le_div_iff₀ (by linarith : (0:ℝ) < k + 11 / 8)]
      nlinarith
    exact le_trans hB (le_max_right _ _)

/-- `E₃ < k'` ⇒ `t₃ > (1−t₁−t₂)/(2(k'+1))`。 -/
theorem theta3_band_lower {t1 t2 t3 kp : ℝ}
    (h3 : 0 < t3) (h12 : t1 + t2 ≤ mu1) (hkp : 0 ≤ kp)
    (hE : (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 < kp) :
    (1 - t1 - t2) / (2 * (kp + 1)) < t3 := by
  have hsum : t1 + t2 ≤ mu1 := h12
  have hlev : thetaLevel (t1 + t2) = (1 + (t1 + t2)) / 2 := thetaLevel_of_le_mu hsum
  have hge : thetaLevel (t1 + t2) ≤ theta3 t1 t2 t3 := theta3_ge_level_pair_add t1 t2 t3
  have hlt : theta3 t1 t2 t3 - t1 - t2 - t3 < kp * t3 := by
    have := (div_lt_iff₀ h3).mp hE
    linarith
  rw [div_lt_iff₀ (by linarith : (0:ℝ) < 2 * (kp + 1))]
  rw [hlev] at hge
  nlinarith

end Li2026
