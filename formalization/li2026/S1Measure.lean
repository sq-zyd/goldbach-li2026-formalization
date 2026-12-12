/-
S₁ 的「近区测度界」：论文 `main.tex:373-375` 的 (17) 式第三项的误差部分。

论文 (17) 式的第三项是

  `∫_{1/500}^{1/11.49} ∫_{1/500}^{t₁} ∫_{1/500}^{t₂} F(E₃)/(t₁t₂t₃²) dt₃dt₂dt₁`，
  `E₃ := (ϑ₁(t₁,t₂,t₃) − t₁ − t₂ − t₃)/t₃`。

因为 `F(E) → 1`（`F` 是 Iwaniec 时滞方程的解），这一项 = `∫∫∫ F(E₃)/(t₁t₂t₃²)`
与 `F ≡ 1` 时的几何量相差 `∫∫∫ (F(E₃) − 1)/(t₁t₂t₃²)`。数值上
`|F(E) − 1| ≤ 5.0e-6` 当 `E ≥ 7`，于是误差 ≤ `5e-6 · (全区域测度) + (F(5) − 1) · μ{E₃ ≤ 7}`
（后者用 `F` 在 `E ≥ 5` 上单调递减：`F − 1 ≤ F(5) − 1 = 1.74e-3`）。本文件证明的正是

  `s1T3Near := ∫∫∫_{E₃ ≤ 7} 1/(t₁t₂t₃²) ≤ 27`。

数值真值 `0.233494`（Gauss 256×64×64）。偏差预算只需要 `μ ≤ 28`，所以 `27` 足够；
`3/10` 那个更紧的目标做不到，因为最自然的初等包含区域
`{t₃ ≥ (1 − t₁ − t₂)/16}` 的测度已经是 `0.307396 > 3/10`（数值）。

证明只用两条初等包含关系（`ϑ` 是八项 `max`，故 `ϑ ≥ ϑ₁(t₁+t₂)`）：

* `E₃ ≤ 7` ⇒ `16t₃ ≥ 1 − t₁ − t₂`（用 `ϑ₁(s) = (1+s)/2`，`s = t₁ + t₂ ≤ 2/11.49 < μ₁`）；
* 再由 `t₃ ≤ t₂` 得 `1/t₃² ≤ 256/(1 − t₁ − t₂)²`，逐层积分得
  `μ ≤ 128·(1/(1−2/11.49) − 1/(1−2/500)) = 26.47 < 27`。

积分层只用「有界函数 ⇒ 积分 ≤ 常数 × 长度」（`interval_integral_le_of_le_const`），
不需要任何可积性/测度论假设；最后一层与 `∫ 256/(1−2x)²` 比较时才需要 FTC。
-/
import Conjectures.Goldbach.Li2026.LichtmanTheta

namespace Li2026

open scoped intervalIntegral

/-- 小筛界 `1/500`（(17) 式的内层筛界）。 -/
noncomputable def s1A : ℝ := 1 / 500

/-- 外层筛界 `1/11.49 = 100/1149`（(17) 式的外层）。 -/
noncomputable def s1B : ℝ := 100 / 1149

theorem s1A_pos : 0 < s1A := by unfold s1A; norm_num

theorem s1B_pos : 0 < s1B := by unfold s1B; norm_num

theorem s1A_le_s1B : s1A ≤ s1B := by unfold s1A s1B; norm_num

theorem s1B_lt_half : s1B < 1 / 2 := by unfold s1B; norm_num

theorem two_mul_s1B_lt_one : 2 * s1B < 1 := by unfold s1B; norm_num

theorem two_mul_s1B_le_mu1 : 2 * s1B ≤ mu1 := by unfold s1B mu1; norm_num

/-- `ϑ(t₁,t₂,t₃) ≥ ϑ₁(t₁+t₂)`：`ϑ` 是八项之 `max`，`ϑ₁(t₁+t₂)` 是其中一项。 -/
theorem theta3_ge_level_pair_add (t1 t2 t3 : ℝ) : thetaLevel (t1 + t2) ≤ theta3 t1 t2 t3 := by
  unfold theta3
  exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)

/-- 核心包含关系：`t₁ + t₂ ≤ 2/11.49`、`t₃ > 0`、`E₃ ≤ 7` ⇒ `16t₃ ≥ 1 − t₁ − t₂`。 -/
theorem sixteen_t3_ge {t1 t2 t3 : ℝ} (h3 : 0 < t3) (h12 : t1 + t2 ≤ 2 * s1B)
    (hE : (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7) : 1 - t1 - t2 ≤ 16 * t3 := by
  have hsum : t1 + t2 ≤ mu1 := le_trans h12 two_mul_s1B_le_mu1
  have hlev : thetaLevel (t1 + t2) = (1 + (t1 + t2)) / 2 := thetaLevel_of_le_mu hsum
  have h3le : thetaLevel (t1 + t2) ≤ theta3 t1 t2 t3 := theta3_ge_level_pair_add t1 t2 t3
  have hE' : theta3 t1 t2 t3 - t1 - t2 - t3 ≤ 7 * t3 := by
    have h := (div_le_iff₀ h3).mp hE
    linarith
  have hkey : (1 + (t1 + t2)) / 2 ≤ t1 + t2 + 8 * t3 := by
    rw [hlev] at h3le
    linarith
  linarith

/-- 内层积分（把 `1/(t₁t₂)` 因子提出来，见 `s1T3NearInner_raw`）。 -/
noncomputable def s1T3NearInner (t1 t2 : ℝ) : ℝ :=
  ∫ t3 in s1A..t2, (if (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7 then 1 / t3 ^ 2 else 0)

/-- 近区加权测度 `μ{E₃ ≤ 7}`（权重 `1/(t₁t₂t₃²)`）。 -/
noncomputable def s1T3Near : ℝ :=
  ∫ t1 in s1A..s1B, ∫ t2 in s1A..t1, ∫ t3 in s1A..t2,
    (if (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7 then 1 / (t1 * t2 * t3 ^ 2) else 0)

/-- 有界函数的区间积分界：`f ≤ C` ⇒ `∫ f ≤ C(b−a)`。不需要可积性假设。 -/
theorem interval_integral_le_of_le_const {a b C : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ f x) (hC : ∀ x ∈ Set.Icc a b, f x ≤ C) :
    ∫ x in a..b, f x ≤ C * (b - a) := by
  have hnorm : ∀ x ∈ Set.uIoc a b, ‖f x‖ ≤ C := by
    intro x hx
    have h1 : x ∈ Set.Ioc (min a b) (max a b) := hx
    rw [min_eq_left hab, max_eq_right hab] at h1
    have hmem : x ∈ Set.Icc a b := Set.Ioc_subset_Icc_self h1
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x hmem)]
    exact hC x hmem
  have hbound : ‖∫ x in a..b, f x‖ ≤ C * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  have hnn : 0 ≤ ∫ x in a..b, f x := intervalIntegral.integral_nonneg hab h0
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hbound
  have hval : ‖∫ x in a..b, f x‖ = ∫ x in a..b, f x := by
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [hval] at hbound
  exact hbound

theorem s1T3NearInner_nonneg {t1 t2 : ℝ} (h2 : s1A ≤ t2) : 0 ≤ s1T3NearInner t1 t2 := by
  unfold s1T3NearInner
  refine intervalIntegral.integral_nonneg h2 (fun t3 _ => ?_)
  by_cases hP : (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7
  · simp only [hP, if_true]
    exact div_nonneg zero_le_one (sq_nonneg t3)
  · simp [hP]

theorem s1T3NearInner_le {t1 t2 : ℝ} (h2 : s1A ≤ t2) (h12 : t1 + t2 ≤ 2 * s1B) :
    s1T3NearInner t1 t2 ≤ (t2 - s1A) * (256 / (1 - t1 - t2) ^ 2) := by
  have hpos12 : 0 < 1 - t1 - t2 := by
    have := two_mul_s1B_lt_one
    linarith
  have hC : ∀ t3 ∈ Set.Icc s1A t2,
      (if (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7 then 1 / t3 ^ 2 else 0)
        ≤ 256 / (1 - t1 - t2) ^ 2 := by
    intro t3 ht3
    by_cases hP : (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7
    · simp only [hP, if_true]
      have ht3pos : 0 < t3 := lt_of_lt_of_le s1A_pos ht3.1
      have h16 : 1 - t1 - t2 ≤ 16 * t3 := sixteen_t3_ge ht3pos h12 hP
      have hlo : 0 < (1 - t1 - t2) / 16 := by linarith
      have hge : (1 - t1 - t2) / 16 ≤ t3 := by linarith
      have hsq : ((1 - t1 - t2) / 16) ^ 2 ≤ t3 ^ 2 := by nlinarith
      have h1 : 1 / t3 ^ 2 ≤ 1 / ((1 - t1 - t2) / 16) ^ 2 :=
        one_div_le_one_div_of_le (pow_pos hlo 2) hsq
      have hkey : 1 / ((1 - t1 - t2) / 16) ^ 2 = 256 / (1 - t1 - t2) ^ 2 := by
        field_simp
        try ring
      rw [hkey] at h1
      exact h1
    · simp only [hP, if_false]
      exact div_nonneg (by norm_num) (sq_nonneg _)
  have h0 : ∀ t3 ∈ Set.Icc s1A t2,
      0 ≤ (if (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7 then 1 / t3 ^ 2 else 0) := by
    intro t3 _
    by_cases hP : (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7
    · simp only [hP, if_true]
      exact div_nonneg zero_le_one (sq_nonneg t3)
    · simp [hP]
  unfold s1T3NearInner
  simpa [mul_comm] using interval_integral_le_of_le_const h2 h0 hC

/-- 把 `1/(t₁t₂)` 因子提到内层积分外。 -/
theorem s1T3NearInner_raw {t1 t2 : ℝ} (h1 : t1 ≠ 0) (h2 : s1A ≤ t2) :
    (∫ t3 in s1A..t2, (if (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7 then
      1 / (t1 * t2 * t3 ^ 2) else 0)) = (1 / (t1 * t2)) * s1T3NearInner t1 t2 := by
  have ht2pos : 0 < t2 := lt_of_lt_of_le s1A_pos h2
  have hcongr : ∀ t3 ∈ Set.uIcc s1A t2,
      (1 / (t1 * t2)) *
          (if (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7 then 1 / t3 ^ 2 else 0)
        = (if (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7 then
            1 / (t1 * t2 * t3 ^ 2) else 0) := by
    intro t3 ht3
    have ht3mem : t3 ∈ Set.Icc s1A t2 := by
      rw [Set.uIcc_of_le h2] at ht3
      exact ht3
    have ht3pos : 0 < t3 := lt_of_lt_of_le s1A_pos ht3mem.1
    have ht2ne : t2 ≠ 0 := ne_of_gt ht2pos
    have ht3ne : t3 ≠ 0 := ne_of_gt ht3pos
    have hprod : t1 * t2 * t3 ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero h1 ht2ne) (pow_ne_zero 2 ht3ne)
    split_ifs with hP
    · field_simp [h1, ht2ne, ht3ne, hprod]
    · ring
  calc (∫ t3 in s1A..t2, (if (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7 then
          1 / (t1 * t2 * t3 ^ 2) else 0))
      = ∫ t3 in s1A..t2, (1 / (t1 * t2)) *
          (if (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7 then 1 / t3 ^ 2 else 0) :=
        (intervalIntegral.integral_congr hcongr).symm
    _ = (1 / (t1 * t2)) * s1T3NearInner t1 t2 := by
        rw [intervalIntegral.integral_const_mul]
        rfl

/-- 原始三重积分 = 拆因子后的嵌套形式。 -/
theorem s1T3Near_eq :
    s1T3Near
      = ∫ t1 in s1A..s1B, (1 / t1) * ∫ t2 in s1A..t1, (1 / t2) * s1T3NearInner t1 t2 := by
  unfold s1T3Near
  refine intervalIntegral.integral_congr (fun t1 ht1 => ?_)
  rw [Set.uIcc_of_le s1A_le_s1B] at ht1
  have ht1pos : 0 < t1 := lt_of_lt_of_le s1A_pos ht1.1
  have ht1ne : t1 ≠ 0 := ne_of_gt ht1pos
  have hstep : (∫ t2 in s1A..t1, ∫ t3 in s1A..t2,
        (if (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7 then
          1 / (t1 * t2 * t3 ^ 2) else 0))
      = ∫ t2 in s1A..t1, (1 / (t1 * t2)) * s1T3NearInner t1 t2 := by
    refine intervalIntegral.integral_congr (fun t2 ht2 => ?_)
    rw [Set.uIcc_of_le ht1.1] at ht2
    exact s1T3NearInner_raw ht1ne ht2.1
  rw [hstep]
  have hcongr : ∀ t2 ∈ Set.uIcc s1A t1,
      (1 / (t1 * t2)) * s1T3NearInner t1 t2
        = (1 / t1) * ((1 / t2) * s1T3NearInner t1 t2) := by
    intro t2 ht2
    rw [Set.uIcc_of_le ht1.1] at ht2
    have ht2pos : 0 < t2 := lt_of_lt_of_le s1A_pos ht2.1
    field_simp
    try ring
  calc (∫ t2 in s1A..t1, (1 / (t1 * t2)) * s1T3NearInner t1 t2)
      = ∫ t2 in s1A..t1, (1 / t1) * ((1 / t2) * s1T3NearInner t1 t2) :=
        intervalIntegral.integral_congr hcongr
    _ = (1 / t1) * ∫ t2 in s1A..t1, (1 / t2) * s1T3NearInner t1 t2 := by
        rw [intervalIntegral.integral_const_mul]

/-- `s1T3Near` 的被积函数在 `[1/500, 1/11.49]` 上逐点不超过 `256/(1−2t₁)²`。 -/
theorem s1T3Near_integrand_le {t1 : ℝ} (h1a : s1A ≤ t1) (h1b : t1 ≤ s1B) :
    (∫ t2 in s1A..t1, ∫ t3 in s1A..t2,
        (if (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7 then
          1 / (t1 * t2 * t3 ^ 2) else 0)) ≤ 256 / (1 - 2 * t1) ^ 2 := by
  have ht1pos : 0 < t1 := lt_of_lt_of_le s1A_pos h1a
  have ht1ne : t1 ≠ 0 := ne_of_gt ht1pos
  have hpos1 : 0 < 1 - 2 * t1 := by
    have := two_mul_s1B_lt_one
    linarith
  have hstep : (∫ t2 in s1A..t1, ∫ t3 in s1A..t2,
        (if (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7 then
          1 / (t1 * t2 * t3 ^ 2) else 0))
      = ∫ t2 in s1A..t1, (1 / (t1 * t2)) * s1T3NearInner t1 t2 := by
    refine intervalIntegral.integral_congr (fun t2 ht2 => ?_)
    rw [Set.uIcc_of_le h1a] at ht2
    exact s1T3NearInner_raw ht1ne ht2.1
  rw [hstep]
  have hC : ∀ t2 ∈ Set.Icc s1A t1,
      (1 / (t1 * t2)) * s1T3NearInner t1 t2 ≤ (1 / t1) * (256 / (1 - 2 * t1) ^ 2) := by
    intro t2 ht2
    have ht2pos : 0 < t2 := lt_of_lt_of_le s1A_pos ht2.1
    have h12 : t1 + t2 ≤ 2 * s1B := by linarith [h1b, ht2.2]
    have hinner := s1T3NearInner_le ht2.1 h12
    have hpos12 : 0 < 1 - t1 - t2 := by
      have := two_mul_s1B_lt_one
      linarith
    have hle12 : 1 - 2 * t1 ≤ 1 - t1 - t2 := by linarith [ht2.2]
    have hsqle : 1 / (1 - t1 - t2) ^ 2 ≤ 1 / (1 - 2 * t1) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hpos1 2) (by nlinarith)
    have hfac : (t2 - s1A) / t2 ≤ 1 := by
      rw [div_le_iff₀ ht2pos]
      linarith [ht2.1, s1A_pos]
    have hfacnn : 0 ≤ (t2 - s1A) / t2 := div_nonneg (by linarith [ht2.1]) (le_of_lt ht2pos)
    have hq : 256 / (1 - t1 - t2) ^ 2 ≤ 256 / (1 - 2 * t1) ^ 2 := by
      have h256 : (0 : ℝ) ≤ 256 := by norm_num
      calc 256 / (1 - t1 - t2) ^ 2 = 256 * (1 / (1 - t1 - t2) ^ 2) := by ring
        _ ≤ 256 * (1 / (1 - 2 * t1) ^ 2) := mul_le_mul_of_nonneg_left hsqle h256
        _ = 256 / (1 - 2 * t1) ^ 2 := by ring
    have h1 : (0 : ℝ) ≤ 1 / (t1 * t2) := by
      apply div_nonneg zero_le_one
      exact mul_nonneg (le_of_lt ht1pos) (le_of_lt ht2pos)
    have hcoef : (0 : ℝ) ≤ 256 / (1 - t1 - t2) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    calc (1 / (t1 * t2)) * s1T3NearInner t1 t2
        ≤ (1 / (t1 * t2)) * ((t2 - s1A) * (256 / (1 - t1 - t2) ^ 2)) :=
          mul_le_mul_of_nonneg_left hinner h1
      _ = (1 / t1) * ((t2 - s1A) / t2) * (256 / (1 - t1 - t2) ^ 2) := by
          field_simp
          try ring
      _ ≤ (1 / t1) * 1 * (256 / (1 - t1 - t2) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ hcoef
          apply mul_le_mul_of_nonneg_left hfac
          exact div_nonneg zero_le_one (le_of_lt ht1pos)
      _ ≤ (1 / t1) * 1 * (256 / (1 - 2 * t1) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hq
          exact mul_nonneg (div_nonneg zero_le_one (le_of_lt ht1pos)) zero_le_one
      _ = (1 / t1) * (256 / (1 - 2 * t1) ^ 2) := by ring
  have h0 : ∀ t2 ∈ Set.Icc s1A t1, 0 ≤ (1 / (t1 * t2)) * s1T3NearInner t1 t2 := by
    intro t2 ht2
    have ht2pos : 0 < t2 := lt_of_lt_of_le s1A_pos ht2.1
    exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg (le_of_lt ht1pos) (le_of_lt ht2pos)))
      (s1T3NearInner_nonneg ht2.1)
  have hmain : (∫ t2 in s1A..t1, (1 / (t1 * t2)) * s1T3NearInner t1 t2)
      ≤ ((1 / t1) * (256 / (1 - 2 * t1) ^ 2)) * (t1 - s1A) :=
    interval_integral_le_of_le_const h1a h0 hC
  have hfac2 : ((1 / t1) * (256 / (1 - 2 * t1) ^ 2)) * (t1 - s1A)
      ≤ 256 / (1 - 2 * t1) ^ 2 := by
    have hqnn : (0 : ℝ) ≤ 256 / (1 - 2 * t1) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    have hratio : (t1 - s1A) / t1 ≤ 1 := by
      rw [div_le_iff₀ ht1pos]
      linarith [h1a, s1A_pos]
    have heq : ((1 / t1) * (256 / (1 - 2 * t1) ^ 2)) * (t1 - s1A)
        = ((t1 - s1A) / t1) * (256 / (1 - 2 * t1) ^ 2) := by
      field_simp
      try ring
    rw [heq]
    calc ((t1 - s1A) / t1) * (256 / (1 - 2 * t1) ^ 2)
        ≤ 1 * (256 / (1 - 2 * t1) ^ 2) := mul_le_mul_of_nonneg_right hratio hqnn
      _ = 256 / (1 - 2 * t1) ^ 2 := one_mul _
  linarith [hmain, hfac2]

/-- `s1T3Near` 的被积函数非负（在 `[1/500, 1/11.49]` 上）。 -/
theorem s1T3Near_integrand_nonneg {t1 : ℝ} (h1a : s1A ≤ t1) :
    0 ≤ ∫ t2 in s1A..t1, ∫ t3 in s1A..t2,
        (if (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7 then
          1 / (t1 * t2 * t3 ^ 2) else 0) := by
  refine intervalIntegral.integral_nonneg h1a (fun t2 ht2 => ?_)
  refine intervalIntegral.integral_nonneg ht2.1 (fun t3 _ => ?_)
  by_cases hP : (theta3 t1 t2 t3 - t1 - t2 - t3) / t3 ≤ 7
  · simp only [hP, if_true]
    exact div_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (by linarith [ht2.1, s1A_pos]) (by linarith [ht2.1, s1A_pos]))
        (sq_nonneg t3))
  · simp [hP]

theorem s1T3Near_nonneg : 0 ≤ s1T3Near := by
  unfold s1T3Near
  refine intervalIntegral.integral_nonneg s1A_le_s1B (fun t1 ht1 => ?_)
  exact s1T3Near_integrand_nonneg ht1.1

theorem continuousOn_inv_one_sub_two :
    ContinuousOn (fun x : ℝ => 1 / (1 - 2 * x) ^ 2) (Set.uIcc s1A s1B) := by
  have hlin : ContinuousOn (fun x : ℝ => 1 - 2 * x) (Set.uIcc s1A s1B) :=
    continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
  have hsq : ContinuousOn (fun x : ℝ => (1 - 2 * x) ^ 2) (Set.uIcc s1A s1B) := hlin.pow 2
  have hne : ∀ x ∈ Set.uIcc s1A s1B, (1 - 2 * x) ^ 2 ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le s1A_le_s1B] at hx
    have hpos : 0 < 1 - 2 * x := by
      have := two_mul_s1B_lt_one
      linarith [hx.2]
    exact ne_of_gt (pow_pos hpos 2)
  exact continuousOn_const.div hsq hne

theorem intervalIntegrable_inv_one_sub_two :
    IntervalIntegrable (fun x : ℝ => 256 / (1 - 2 * x) ^ 2) MeasureTheory.volume s1A s1B := by
  have h : (fun x : ℝ => 256 / (1 - 2 * x) ^ 2)
      = fun x : ℝ => 256 * (1 / (1 - 2 * x) ^ 2) := by
    funext x
    ring
  rw [h]
  exact (continuousOn_inv_one_sub_two.const_mul 256).intervalIntegrable

theorem integral_inv_one_sub_two :
    ∫ x in s1A..s1B, 256 / (1 - 2 * x) ^ 2
      = 128 / (1 - 2 * s1B) - 128 / (1 - 2 * s1A) := by
  have hderiv : ∀ x ∈ Set.uIcc s1A s1B,
      HasDerivAt (fun y : ℝ => 128 * (1 - 2 * y)⁻¹) (256 / (1 - 2 * x) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le s1A_le_s1B] at hx
    have hpos : 0 < 1 - 2 * x := by
      have := two_mul_s1B_lt_one
      linarith [hx.2]
    have hmem : ∀ y : ℝ, 1 - 2 * y ≠ 0 → HasDerivAt (fun y : ℝ => (1 - 2 * y)⁻¹)
        (2 / (1 - 2 * y) ^ 2) y := by
      intro y hy
      have hlin : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) y := by
        have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 y := by
          simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
        have hsub : HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - fun y : ℝ => 2 * y) (0 - 2) y :=
          (hasDerivAt_const (x := y) (c := 1)).sub h2
        have hfun : ((fun _ : ℝ => (1 : ℝ)) - fun y : ℝ => 2 * y)
            = fun y : ℝ => 1 - 2 * y := rfl
        rw [hfun] at hsub
        exact hsub.congr_deriv (by norm_num)
      have hinv : HasDerivAt (fun y : ℝ => (1 - 2 * y)⁻¹) ((-(-2) : ℝ) / (1 - 2 * y) ^ 2) y :=
        hlin.inv hy
      have hval : ((-(-2)) : ℝ) / (1 - 2 * y) ^ 2 = 2 / (1 - 2 * y) ^ 2 := by
        norm_num
      rw [hval] at hinv
      exact hinv
    have hmul := (hmem x (ne_of_gt hpos)).const_mul 128
    refine hmul.congr_deriv ?_
    field_simp
    try ring
  have hint : IntervalIntegrable (fun x : ℝ => 256 / (1 - 2 * x) ^ 2) MeasureTheory.volume s1A s1B :=
    intervalIntegrable_inv_one_sub_two
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [div_eq_mul_inv]

theorem s1T3_near_measure_le : s1T3Near ≤ 27 := by
  have hnorm : ∀ x ∈ Set.uIoc s1A s1B, ‖∫ t2 in s1A..x, ∫ t3 in s1A..t2,
        (if (theta3 x t2 t3 - x - t2 - t3) / t3 ≤ 7 then
          1 / (x * t2 * t3 ^ 2) else 0)‖ ≤ 256 / (1 - 2 * x) ^ 2 := by
    intro x hx
    have h1 : x ∈ Set.Ioc (min s1A s1B) (max s1A s1B) := hx
    rw [min_eq_left s1A_le_s1B, max_eq_right s1A_le_s1B] at h1
    have hmem : x ∈ Set.Icc s1A s1B := Set.Ioc_subset_Icc_self h1
    have h0 : 0 ≤ ∫ t2 in s1A..x, ∫ t3 in s1A..t2,
        (if (theta3 x t2 t3 - x - t2 - t3) / t3 ≤ 7 then
          1 / (x * t2 * t3 ^ 2) else 0) := s1T3Near_integrand_nonneg hmem.1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact s1T3Near_integrand_le hmem.1 hmem.2
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioc s1A s1B →
      ‖∫ t2 in s1A..t, ∫ t3 in s1A..t2,
        (if (theta3 t t2 t3 - t - t2 - t3) / t3 ≤ 7 then
          1 / (t * t2 * t3 ^ 2) else 0)‖ ≤ 256 / (1 - 2 * t) ^ 2 :=
    Filter.Eventually.of_forall (fun t ht => by
      have ht' : t ∈ Set.uIoc s1A s1B := by
        simp only [Set.uIoc, min_eq_left s1A_le_s1B, max_eq_right s1A_le_s1B]
        exact ht
      exact hnorm t ht')
  have hbound := intervalIntegral.norm_integral_le_of_norm_le s1A_le_s1B
    hae intervalIntegrable_inv_one_sub_two
  have hnn := s1T3Near_nonneg
  change ‖s1T3Near‖ ≤ ∫ t in s1A..s1B, 256 / (1 - 2 * t) ^ 2 at hbound
  rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hbound
  rw [integral_inv_one_sub_two] at hbound
  have hnum : 128 / (1 - 2 * s1B) - 128 / (1 - 2 * s1A) ≤ 26.5 := by
    unfold s1A s1B
    norm_num
  linarith

end Li2026
