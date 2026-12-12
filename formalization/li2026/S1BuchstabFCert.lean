/-
# S1 的 Buchstab 系数证书（第一段）

`Li2026.S1SmallPrimeSplit` 与 `S1SplitRemainderBound` 的完整化需要 BJS 下界里
`buchstabf cBuchstab s` 在 `s = θ * (1149/100)` 处的正性与常数评估。本文件给出
第一段可复用的证书工具。

## 关键改写：γ 可以整体消掉

`cBuchstab = 2 * exp γ`，而 `buchstabf_smul` 给出 `buchstabf c s = c * buchstabf 1 s`。
因此

  `2 * exp (−γ) * buchstabf (2 exp γ) s = 4 * buchstabf 1 s`

（`two_exp_neg_gamma_mul_eq`）。论文 S₁ 常数是
`2 exp(−γ) * (1149/100) * f(θ·1149/100)`，故常数判定等价于对 `f_1 := buchstabf 1`
的纯数值不等式，**不需要任何 γ 的数值精度**。这一点很关键：Mathlib 只有
`1/2 < γ < 2/3`，仓库里更紧的 `e^{−γ} ∈ (0.56125, 0.5615]` 所在文件
（`Conjectures/TwinPrimes/ChenTailGrh.lean`、`Conjectures/QuadraticPrimes/LpfBaseline/LpfSieveCore.lean`）
都没有 olean、不可 import。

## 数值现状（`lab/bs13_fnum.py`，时滞递推 h = 1e-5，与 `[4,6]` 闭式交叉验证）

| 量 | 数值 |
|---|---|
| `f_1(5)` | 0.2802361416 |
| `f_1(6)` | 0.2807002820 |
| `F_1(5)` | 0.2812183266 |
| `f_1(6.8584528)` | 0.2807275494 |
| 上确界 `1/c ≈ lim f_1` | 0.28073290 |

论文常数 `12.902021` 等价于 `f_1(6.8584528) ≥ 0.2807228242`，真值余量只有
4.7e-6（相对 1.7e-5）。

## 本文件证了什么、还差什么

已证：
* `log_five_gt`：`1.386 < log 5`；
* `buchstabf_one_six_ge_log`：`log 5 / 6 ≤ buchstabf 1 6`（`[4,6]` 闭式 + 内层
  积分非负）；
* `buchstabf_one_six_ge`：`0.231 ≤ buchstabf 1 6`；
* `two_exp_neg_gamma_mul_eq` 与 `buchstabf_cBuchstab_ge`：常数因子至少
  `4 * 0.231 = 0.924`（只用于证明系数为正，不用于对齐论文常数）。

还差（下一段，需要 `[4,6]` 与 `[6,7]` 上的定量积分估计，量级 300–500 行）：
* `f_1(6) ≥ 0.28070`（需 `I := ∫_3^5 J(t−1)/t dt ≥ 0.074757`，`J(w) = ∫_2^w log(u−1)/u du`）；
* `F_1(6) ≥ 0.28076`；
* 最后用 `buchstabf_sandwich`（`Bjs/Sieve/BuchstabFunctions/Monotonicity.lean:453`，
  `a * f a + (s − a) * F (s − 1) ≤ s * f s`）取 `a = 6, s = 6.8584528`，
  配合 `F_1` 单调不增把 `F_1(s − 1)` 压到 `F_1(6)`，得到
  `f_1(6.8584528) ≥ 0.2807228`。
-/
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.DelayEquation
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.Monotonicity

namespace Li2026

open BuchstabSwitching intervalIntegral

/-- `1.386 < log 5`（由 `log 5 ≥ log 4 = 2 log 2` 与 `log 2 > 0.6931471803`）。 -/
theorem log_five_gt : (1.386 : ℝ) < Real.log 5 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hle : Real.log 4 ≤ Real.log 5 := by
    apply Real.log_le_log (by norm_num)
    norm_num
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  nlinarith [hle, h4, h2]

/-- `[4,6]` 闭式的内层双重积分非负，故 `f_1(6) ≥ log 5 / 6`。 -/
theorem buchstabf_one_six_ge_log : Real.log 5 / 6 ≤ buchstabf 1 6 := by
  have h := buchstabf_eq_on_4_6 (1 : ℝ) (by norm_num : (4 : ℝ) ≤ 6) (le_refl 6)
  have hinner : ∀ t ∈ Set.Icc (3 : ℝ) 5,
      0 ≤ (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
    intro t ht
    obtain ⟨ht3, ht5⟩ := ht
    have ht0 : 0 < t := by linarith
    have hb : (2 : ℝ) ≤ t - 1 := by linarith
    have hI : 0 ≤ ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
      refine intervalIntegral.integral_nonneg hb ?_
      intro u hu
      obtain ⟨hu2, hu3⟩ := hu
      have hlog : 0 ≤ Real.log (u - 1) := Real.log_nonneg (by linarith)
      have hu : 0 < u := by linarith
      exact div_nonneg hlog hu.le
    exact mul_nonneg (by positivity) hI
  have hI : 0 ≤ ∫ t in (3 : ℝ)..5,
      (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
    refine intervalIntegral.integral_nonneg (by norm_num) hinner
  rw [h]
  nlinarith [hI]

/-- `0.231 ≤ f_1(6)`。 -/
theorem buchstabf_one_six_ge : (0.231 : ℝ) ≤ buchstabf 1 6 := by
  have h1 : (0.231 : ℝ) ≤ Real.log 5 / 6 := by
    have := log_five_gt
    linarith
  linarith [buchstabf_one_six_ge_log]

/-- **γ 消去**：`2 exp(−γ) f(2 exp γ, s) = 4 f_1(s)`。 -/
theorem two_exp_neg_gamma_mul_eq (s : ℝ) :
    2 * Real.exp (-Real.eulerMascheroniConstant) *
        buchstabf (2 * Real.exp Real.eulerMascheroniConstant) s
      = 4 * buchstabf 1 s := by
  have hsm := buchstabf_smul (2 * Real.exp Real.eulerMascheroniConstant) s
  have hexp : Real.exp (-Real.eulerMascheroniConstant) *
      Real.exp Real.eulerMascheroniConstant = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hsm]
  calc 2 * Real.exp (-Real.eulerMascheroniConstant) *
        ((2 * Real.exp Real.eulerMascheroniConstant) * buchstabf 1 s)
      = (2 * 2) * (Real.exp (-Real.eulerMascheroniConstant) *
          Real.exp Real.eulerMascheroniConstant) * buchstabf 1 s := by ring
    _ = 4 * buchstabf 1 s := by rw [hexp]; ring

/-- 常数因子的正下界：`2 exp(−γ) f(2 exp γ, 6) ≥ 0.924`。 -/
theorem buchstabf_cBuchstab_ge_at_six :
    (0.924 : ℝ) ≤
      2 * Real.exp (-Real.eulerMascheroniConstant) *
        buchstabf (2 * Real.exp Real.eulerMascheroniConstant) 6 := by
  rw [two_exp_neg_gamma_mul_eq]
  have := buchstabf_one_six_ge
  linarith

/-- **走廊桥**：`s ∈ [6,7]` 时，只要拿到 `f_1(6)` 与 `F_1(6)` 的下界，就得到
`f_1(s)` 的下界。这是把定量积分估计（`f_1(6) ≥ 0.28070`、`F_1(6) ≥ 0.28076`）
与最终常数评估接起来的唯一缺口。 -/
theorem buchstabf_one_ge_of_bounds {s : ℝ} (hs6 : 6 ≤ s) {f6 F6 : ℝ}
    (hspos : 0 < s) (hf : f6 ≤ buchstabf 1 6) (hF : F6 ≤ buchstabF 1 (s - 1)) :
    (6 * f6 + (s - 6) * F6) / s ≤ buchstabf 1 s := by
  have hsand := (buchstabf_sandwich (c := 1) (by norm_num) (a := 6) (s := s)
    (by norm_num) hs6).1
  have h6 : 0 ≤ s - 6 := by linarith
  rw [div_le_iff₀ hspos]
  nlinarith [hsand, hf, hF, h6]

/-- Padé 下界： ≥ 1 时 2(v−1)/(v+1) ≤ log v（log v − 2(v−1)/(v+1) 的导数是
(v−1)^2/(v(v+1)^2) ≥ 0，在  = 1 处取零）。这是后续积分估计 ∫ log v/(v+1) 的基石。 -/
theorem log_pade_lower {v : ℝ} (hv : 1 ≤ v) : 2 * (v - 1) / (v + 1) ≤ Real.log v := by
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ => Real.log s - 2 * (s - 1) / (s + 1))
        (1 / t - 4 / (t + 1) ^ 2) t := by
    intro t ht
    have htpos : 0 < t := ht
    have h1 : HasDerivAt Real.log (1 / t) t := by
      simpa [one_div] using Real.hasDerivAt_log (ne_of_gt htpos)
    have hnum : HasDerivAt (fun s : ℝ => 2 * (s - 1)) (2 : ℝ) t := by
      simpa using ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul (2 : ℝ)
    have hden : HasDerivAt (fun s : ℝ => s + 1) (1 : ℝ) t := by
      simpa using (hasDerivAt_id t).add_const (1 : ℝ)
    have hden' : (t + 1) ≠ 0 := by linarith
    have h2 := hnum.div hden hden'
    have hv2 : (2 * (t + 1) - 2 * (t - 1) * 1) / (t + 1) ^ 2 = 4 / (t + 1) ^ 2 := by
      field_simp
      ring
    rw [hv2] at h2
    exact h1.sub h2
  have hmono : MonotoneOn (fun s : ℝ => Real.log s - 2 * (s - 1) / (s + 1))
      (Set.Ici (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ)) ?_ ?_ ?_
    · intro x hx
      have hx1 : (1 : ℝ) ≤ x := hx
      exact (hderiv x (Set.mem_Ioi.mpr (by linarith))).continuousAt.continuousWithinAt
    · intro x hx
      have hx1 : (1 : ℝ) < x := by
        have hmem : x ∈ interior (Set.Ici (1 : ℝ)) := hx
        rwa [interior_Ici] at hmem
      exact (hderiv x (Set.mem_Ioi.mpr (by linarith))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx1 : (1 : ℝ) < x := by
        have hmem : x ∈ interior (Set.Ici (1 : ℝ)) := hx
        rwa [interior_Ici] at hmem
      have hx0 : (0 : ℝ) < x := by linarith
      rw [(hderiv x (Set.mem_Ioi.mpr hx0)).deriv]
      have hnum : 0 ≤ (x - 1) ^ 2 := sq_nonneg _
      have hden : 0 < x * (x + 1) ^ 2 := by positivity
      have hkey : (1 : ℝ) / x - 4 / (x + 1) ^ 2 = (x - 1) ^ 2 / (x * (x + 1) ^ 2) := by
        field_simp
        ring
      rw [hkey]
      positivity
  have h1 : Real.log 1 - 2 * (1 - 1) / (1 + 1) = 0 := by norm_num
  have h2 : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.mpr (le_refl 1)
  have := hmono h2 hv hv
  linarith

/-- [3,5] 闭式的内层积分非负，故 F_1(5) ≥ 1/5。 -/
theorem buchstabF_one_five_ge : (1 / 5 : ℝ) ≤ buchstabF 1 5 := by
  have h := buchstabF_eq_on_3_5 (1 : ℝ) (by norm_num : (3 : ℝ) ≤ 5) (le_refl 5)
  have hI : 0 ≤ ∫ t in (2 : ℝ)..4, Real.log (t - 1) / t := by
    refine intervalIntegral.integral_nonneg (by norm_num) ?_
    intro u hu
    obtain ⟨hu2, hu4⟩ := hu
    exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  rw [h]
  nlinarith [hI]

end Li2026
