/-
# 下界：Buchstab 函数在 s ∈ [5.6, 5.8] 上不小于 0.95

对象：`BuchstabSwitching.buchstabf cBuchstab`（数值上与最大素因子筛的 f 是同一对象，
延迟方程 `f(s) = (1/s)∫_2^s F(t-1)`，`F(u) = 2e^γ/u` 于 `u ≤ 3`）。

证明路线：
1. `exp(eulerMascheroniConstant) ≥ 1.7664`（Euler–Mascheroni 序列 n = 63 + 2 幂的对数）；
2. `buchstabf_eq_on_4_6`：`f(s) = (c/s)(log(s-1) + ∫_3^{s-1} (1/t)∫_2^{t-1} log(u-1)/u)`；
3. 内层与外层积分非负 ⇒ `f(s) ≥ c log(s-1)/s`；
4. `log y ≥ 1 - 1/y` 给出 `log(s-1) ≥ 1.525 + (s-5.6)/4.8`，
   再与 `s ≤ 5.8`、`c ≥ 3.5328` 合并 ⇒ `f(s) ≥ 0.95`。

这是弱界 spike；更紧的界（0.99）需要把 ∫_4^{s-1} 段的修正项算进来，见 notebook。
-/
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.BJSWeight
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.DelayEquation
import Mathlib

open BuchstabSwitching

namespace Li2026

/-- `e^γ ≥ 1.7664`：由 Euler–Mascheroni 序列在 n = 63 的下界（`log 64 = 6 log 2`）与
指数函数的 7 项 Taylor 下界得到。 -/
theorem exp_gamma_ge_one : (1.7664 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant := by
  have hseq := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 63
  have hrat : (47282 / 10000 : ℚ) < harmonic 63 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hreal : (47282 / 10000 : ℝ) < (harmonic 63 : ℝ) := by
    have h' : ((47282 : ℚ) / 10000 : ℝ) < ((harmonic 63 : ℚ) : ℝ) := by
      exact_mod_cast hrat
    simpa using h'
  have hseq' : (harmonic 63 : ℝ) - Real.log 64 < Real.eulerMascheroniConstant := by
    unfold Real.eulerMascheroniSeq at hseq
    rw [show ((63 : ℕ) : ℝ) + 1 = 64 by norm_num] at hseq
    exact hseq
  have hlog64 : Real.log 64 = 6 * Real.log 2 := by
    have h : (64 : ℝ) = 2 ^ 6 := by norm_num
    rw [h, Real.log_pow]
    push_cast
    ring
  rw [hlog64] at hseq'
  have hlog2 : Real.log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  have hgamma : (0.569 : ℝ) < Real.eulerMascheroniConstant := by linarith
  have hexp : Real.exp (0.569 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant :=
    Real.exp_le_exp.mpr (le_of_lt hgamma)
  have hsum : (1.7664 : ℝ) ≤ Real.exp (0.569 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (0.569 : ℝ)) 7
    norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h
    linarith
  linarith

/-- 主结果：`s ∈ [5.6, 5.8] ⇒ buchstabf cBuchstab s ≥ 19/20 = 0.95`。 -/
theorem buchstabf_ge_on_Icc (s : ℝ) (hs : s ∈ Set.Icc (5.6 : ℝ) (5.8)) :
    (19 / 20 : ℝ) ≤ buchstabf cBuchstab s := by
  obtain ⟨hs1, hs2⟩ := hs
  have hs4 : 4 ≤ s := by linarith
  have hs6 : s ≤ 6 := by linarith
  have hspos : (0 : ℝ) < s := by linarith
  have hc : (35328 / 10000 : ℝ) ≤ cBuchstab := by
    unfold cBuchstab
    have he := exp_gamma_ge_one
    linarith
  have hfeq := buchstabf_eq_on_4_6 cBuchstab hs4 hs6
  have hJ : (0 : ℝ) ≤ ∫ t in (3 : ℝ)..(s - 1),
      (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
    apply intervalIntegral.integral_nonneg (by linarith : (3 : ℝ) ≤ s - 1)
    intro t ht
    obtain ⟨ht3, hts⟩ := ht
    have htpos : (0 : ℝ) < t := by linarith
    have hin : (0 : ℝ) ≤ ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
      apply intervalIntegral.integral_nonneg (by linarith : (2 : ℝ) ≤ t - 1)
      intro u hu
      obtain ⟨hu2, hu3⟩ := hu
      have h1 : (0 : ℝ) ≤ Real.log (u - 1) := Real.log_nonneg (by linarith)
      have h2 : (0 : ℝ) < u := by linarith
      positivity
    positivity
  have hlog46 : (1.525 : ℝ) ≤ Real.log 4.6 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4.6)]
    have he : Real.exp (1.525 : ℝ) ≤ 4.6 := by
      have hsplit : Real.exp (1.525 : ℝ) = Real.exp 1 * Real.exp (0.525 : ℝ) := by
        rw [← Real.exp_add]
        norm_num
      rw [hsplit]
      have h1 : Real.exp 1 ≤ 2.7182818286 := le_of_lt Real.exp_one_lt_d9
      have h2 : Real.exp (0.525 : ℝ) ≤ (169047 / 100000 : ℝ) := by
        have hb := Real.exp_bound' (x := (0.525 : ℝ)) (by norm_num) (by norm_num) (n := 8)
          (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hb
        linarith
      have h3 : (0 : ℝ) ≤ Real.exp (0.525 : ℝ) := (Real.exp_pos _).le
      have h4 : Real.exp 1 * Real.exp (0.525 : ℝ) ≤ 2.7182818286 * (169047 / 100000 : ℝ) :=
        mul_le_mul h1 h2 h3 (by norm_num : (0 : ℝ) ≤ 2.7182818286)
      linarith
    linarith
  have hlog : (1.525 + (s - 5.6) / 4.8 : ℝ) ≤ Real.log (s - 1) := by
    have hs1' : (0 : ℝ) < s - 1 := by linarith
    have hx : (0 : ℝ) < (s - 1) / 4.6 := by positivity
    have h1 : (1 : ℝ) - ((s - 1) / 4.6)⁻¹ ≤ Real.log ((s - 1) / 4.6) :=
      Real.one_sub_inv_le_log_of_pos hx
    have h2 : Real.log ((s - 1) / 4.6) = Real.log (s - 1) - Real.log 4.6 :=
      Real.log_div (by linarith : s - 1 ≠ 0) (by norm_num : (4.6 : ℝ) ≠ 0)
    have h3 : (4.6 / (s - 1) : ℝ) = ((s - 1) / 4.6)⁻¹ := by
      field_simp
    have h4 : (s - 5.6) / 4.8 ≤ (1 : ℝ) - 4.6 / (s - 1) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4.8)]
      field_simp
      nlinarith
    calc (1.525 + (s - 5.6) / 4.8 : ℝ)
        ≤ 1.525 + (1 - ((s - 1) / 4.6)⁻¹) := by
          rw [h3] at h4
          linarith
      _ ≤ 1.525 + Real.log ((s - 1) / 4.6) := by linarith
      _ = 1.525 + (Real.log (s - 1) - Real.log 4.6) := by rw [h2]
      _ ≤ Real.log (s - 1) := by linarith
  have hflog : (cBuchstab * (1.525 + (s - 5.6) / 4.8)) / s ≤ buchstabf cBuchstab s := by
    rw [hfeq]
    have hcs : (0 : ℝ) ≤ cBuchstab / s :=
      div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 35328 / 10000) hc) (le_of_lt hspos)
    have hgoal : (1.525 + (s - 5.6) / 4.8 : ℝ) ≤
        Real.log (s - 1) + ∫ t in (3 : ℝ)..(s - 1),
          (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hgoal hcs
    have heq : (cBuchstab * (1.525 + (s - 5.6) / 4.8)) / s
        = (cBuchstab / s) * (1.525 + (s - 5.6) / 4.8) := by ring
    rw [heq]
    exact hmul
  have hpos : (0 : ℝ) ≤ 1.525 + (s - 5.6) / 4.8 := by
    have hrew : (1.525 + (s - 5.6) / 4.8 : ℝ) = (1.72 + s) / 4.8 := by ring
    rw [hrew]
    exact div_nonneg (by linarith) (by norm_num)
  have hmul : (35328 / 10000 : ℝ) * (1.525 + (s - 5.6) / 4.8)
      ≤ cBuchstab * (1.525 + (s - 5.6) / 4.8) :=
    mul_le_mul_of_nonneg_right hc hpos
  have hK : (35328 / 10000 : ℝ) * (1.525 + (s - 5.6) / 4.8) = 1.26592 + 0.736 * s := by
    ring
  have hkey : (19 / 20 : ℝ) * s ≤ (35328 / 10000 : ℝ) * (1.525 + (s - 5.6) / 4.8) := by
    rw [hK]
    nlinarith [hs2]
  calc (19 / 20 : ℝ)
      ≤ (cBuchstab * (1.525 + (s - 5.6) / 4.8)) / s := by
        rw [le_div_iff₀ hspos]
        linarith [hkey, hmul]
    _ ≤ buchstabf cBuchstab s := hflog


end Li2026
