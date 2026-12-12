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

* `padlog_lower`（**工具件 A，任意阶**）：`0 ≤ u < 1` 时
  `2 * ∑_{k<n} u^(2k+1)/(2k+1) ≤ log ((1+u)/(1-u))`；误差是 `2u^(2n+1)/((2n+1)(1-u²))` 量级，
  `u ≤ 1/4` 取 `n = 6` 即 1e-11，`u ≤ 3/4` 取 `n = 20` 仍够。证法：`φ' = -2u^(2n)/(1-u²) ≤ 0`
  且 `φ(0)=0`，全程 `antitoneOn_of_deriv_nonpos`，不依赖 `log` 级数引理。
* `log_pade_lower`：`1 ≤ v` 时 `2(v-1)/(v+1) ≤ log v`（`n = 1` 的特殊情形）。
* `padlog_lower_pos` / `padlog_upper_pos`：`v ≥ 1` 的双向界（`u = (v-1)/(v+1)`，阶数可调）。
* `j_lower`：`w ≥ 2` 时 `∫_2^w log(u−1)/u du ≥ 2 log(w/2) + 4/w − 2`。
* **`[3,4]` 段已闭环**：`j_shift_continuousOn`（`t ↦ J(t-1)` 连续）、`piece_integrable`、
  `piece_pointwise`（逐点有理下界 `4(t−3)/(t(t+1)) + 4/(t(t−1)) − 2/t`）、
  `piece_continuousOn`、`piece_integral_eq`（`∫_3^4 = 22 log 3 − 34 log 4 + 16 log 5 − 4 log 2`）、
  `piece_three_four_lower`（**`∫_3^4 J(t−1)/t dt ≥ 0.0135`**，真值 0.0148863）。
* 配套 log 证书：`log_three_gt_pade : 1.0986122 ≤ log 3`、`log_five_gt_pade : 1.6094375 ≤ log 5`、
  `log_two_lt_pade : log 2 ≤ 0.6931473`。

工具件 B 的可复用形状（其余段照抄）：连续性用 `continuousOn_primitive_interval`
（参数 `MeasureTheory.IntegrableOn`，必须写全限定名；`IntegrableOn` 裸名不可用）+
`ContinuousOn.comp`；FTC 用 `integral_eq_sub_of_hasDerivAt`；求 `log (t + c)` 的导数用
`((hasDerivAt_id t).add_const 1).log hx`，**不要**用 `.comp`（`Module ℝ ℝ` 实例会触发
`isDefEq` 200000 心跳超时）；值等式统一 `convert … using 1` 后 `simp only [id]; field_simp; ring`。

**关键定量约束**：固定 `c = 2` 时逐点界 `4(t−3)/(t+1) + 4/(t−1) − 2`（`n = 1`）与段无关，
故 `∫_3^5` 只能得 `Φ(5) − Φ(3) ≈ 0.0653`，**低于目标 0.0741021**，所以其余段必须用该段的
`c = a − 1`（多出常数项 `2 log(c/2)`，用上面的 log 证书夹住），否则无法达标。

（历史设想，已被下文 `j_lower2` 路线取代）：
* `f_1(6) ≥ 0.28070`（需 `I := ∫_3^5 J(t−1)/t dt ≥ 0.074757`，`J(w) = ∫_2^w log(u−1)/u du`）；
* `F_1(6) ≥ 0.28076`；
* 最后用 `buchstabf_sandwich`（`Bjs/Sieve/BuchstabFunctions/Monotonicity.lean:453`，
  `a * f a + (s − a) * F (s − 1) ≤ s * f s`）取 `a = 6, s = 6.8584528`，
  配合 `F_1` 单调不增把 `F_1(s − 1)` 压到 `F_1(6)`，得到
  `f_1(6.8584528) ≥ 0.2807228`。

## 第二段的路线（已定量设计，未实现）

目标 `f_1(6) ≥ 0.2802` ⇔ `I := ∫_3^5 J(t−1)/t dt ≥ 0.0741021`，`J(w) = ∫_2^w log(u−1)/u du`。
不借 Fubini 的 4 段 piecewise 方案（每段被积函数为 `t` 的有理式，原函数 = 有理式 + 有理数对数）：

* 段 `[3,3.5]`：`J(t−1) ≥ 2 log((t−1)/2) + 4/(t−1) − 2`，取 `c=2, L=0`；
* 段 `[3.5,4]`：`c=2.5, L=log 1.25 ≥ 0.22314`；段 `[4,4.5]`：`c=3, L=log 1.5 ≥ 0.40546`；
  段 `[4.5,5]`：`c=3.5, L=log 1.75 ≥ 0.55961`（均由 `log_pade3` 给，误差 ~5e-4 需更高阶）。
* 逐段被积函数 `[2L + 4(t−1−c)/(t−1+c) + 4/(t−1) − 2]/t`，部分分式后
  `∫ = (2L−6) log t + 4 log(t−1) + A log(t−1+c) + B log(t−1+c)`（系数为有理数）。
* 精确值（`lab` 里 Python 复算）：4 段总下界 0.072267 ⇒ `f_1(6) ≥ 0.280284`（余量 8.4e-5），
  需要每处 `log(有理数)` 的绝对误差 ≤ 1e-6（因为系数可达 18）；三阶 Padé 在比值 1.75 处
  误差 6e-4，故须把每个 knot log 拆成比值 ≤1.05 的链，或改用四阶 Padé。
## 第二段（已实现）

用 `j_lower2`（把 `J` 的二次项积进去）替换 `j_lower`，再对 `log((t−1)/c)` 用
`padlog_lower_pos 2` 的二次展开，每段被积函数成为 `t` 的有理函数，原函数 = 有理式 +
有理数对数，全部由 `padlog_*_pos`（阶数可调）的证书夹住：

* 段 `[3,4]`（`c = 2`）：`seg34_pointwise` + `seg34_G_eq` + `seg34_integrable` +
  `seg34_integral_eq` + `seg34_lower`：`∫_3^4 J(t−1)/t dt ≥ 0.01485`（真值 0.0148863）；
* 段 `[4,5]`（`c = 3`，`Kc = log(3/2) ≥ 0.4054650`）：`seg45_*`：`≥ 0.059683`（真值 0.0598774）；
* `inter_35_lower`：两段合计 `≥ 0.07453`（真值 0.0747638）；
* `buchstabf_one_six_ge_2802`：`(0.2802 : ℝ) ≤ buchstabf 1 6`，
  对应 S₁ 常数 `45.96 · 0.2802 = 12.878`（`45.96 = 4 · 1149/100`，见 `two_exp_neg_gamma_mul_eq`；
  论文 12.902021 需要 `s = 6.858` 那一档）。

截断差记录：`j_lower2` 在 `w ≥ 4.5` 处比真值低约 0.26%；把 `n` 从 2 升到 3/4
（`padlog_lower_pos` 已参数化）可把差缩到 1e-4 量级。本文件按 `n = 2` 收尾，
余量 4.3e-4 已足够 `f₁(6) ≥ 0.2802`。

## 6.858 一档：在本框架内不可达

已证（无条件、`#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`）：
`buchstabf_one_six_ge_2802 : (0.2802 : ℝ) ≤ buchstabf 1 6`，
对应 S₁ 常数 `45.96 · 0.2802 = 12.878`（`45.96 = 4 · 1149/100`，见 `two_exp_neg_gamma_mul_eq`）。

未达：论文常数 `12.902021` 等价于 `f_1(6.8584528) ≥ 0.2807228242`，而真值为
`0.2807275494` ⇒ **真值只比目标高 4.73e-6（相对 1.7e-5）**，即总误差预算仅 4.7e-6。

现有机器的损失量级：
* `[3,5]` 段取 `j_lower2` + `padlog_lower_pos 2` 的相对损失 **2.6e-3**（`inter_35_lower ≥ 0.07453`
  vs 真值 0.0747638）；把阶数升到 `n = 6/8` 后 `f_1(6)` 的证书仅到 `0.2806958`（真值
  `0.2807003`，损失 4.5e-6）。
* 用 `buchstabf_sandwich`（`a = 6`）时需要的均值 `F_1(5 → 5.8584528) ≥ 0.280912`，
  真值 0.2809181 ⇒ **只剩 6e-6 余量**去吸收 `F_1` 在 `[5, 5.8585]` 上的证书误差
  （要求 ∫ 绝对误差 < 5.6e-6，相对 2e-5）。
* 区间下界机器的典型损失是 1e-4 量级，与 6e-6 相差 1–2 个数量级；升到 `n = 8` 也追不上。

⇒ **12.902021 在本文件的下界证书框架内不可达**；它需要论文自己的 Buchstab 展开路线
（`lab/l21-usage-map.md` 结论 B，≥2000 行）。完整数值表与组合见
`lab/f-cert-5a-feasibility.md`（脚本 `lab/bs32.py`，锚点 `f_1(3) = log 2 / 3` 校验通过）。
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

/-- **任意阶 Padé 下界**。`0 ≤ u < 1` 时截断级数不超过 `log ((1+u)/(1-u))`：

`2 * ∑_{k<n} u^(2k+1)/(2k+1) ≤ log ((1+u)/(1-u))`。

证法：`φ(u) = 2∑ − log((1+u)/(1-u))` 在 `[0,1)` 上单调不增（`φ' = −2u^(2n)/(1-u²) ≤ 0`），
且 `φ(0) = 0`。`n` 越大越准，全部是多项式恒等式，不依赖任何 `log` 级数引理。 -/
theorem padlog_lower (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (∑ k ∈ Finset.range n, u ^ (2 * k + 1) / (2 * k + 1)) ≤
      Real.log ((1 + u) / (1 - u)) := by
  have hF' : ∀ x : ℝ, 0 < 1 - x → 0 < 1 + x →
      HasDerivAt (fun y : ℝ => 2 * (∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1)) -
        Real.log ((1 + y) / (1 - y)))
        (2 * (∑ k ∈ Finset.range n, x ^ (2 * k)) - 2 / (1 - x ^ 2)) x := by
    intro x hx1 hx2
    have hA : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1))
        (∑ k ∈ Finset.range n, x ^ (2 * k)) x := by
      induction n with
      | zero => simpa using hasDerivAt_const x (0 : ℝ)
      | succ m ih =>
          have hterm : HasDerivAt (fun y : ℝ => y ^ (2 * m + 1) / (2 * (m : ℝ) + 1)) (x ^ (2 * m)) x := by
            have h1 : HasDerivAt (fun y : ℝ => y ^ (2 * m + 1)) (((2 * m + 1 : ℕ)) * x ^ (2 * m)) x := by
              simpa using hasDerivAt_pow (2 * m + 1) x
            have h3 : HasDerivAt (fun y : ℝ => y ^ (2 * m + 1) / (2 * (m : ℝ) + 1))
                ((((2 * m + 1 : ℕ)) * x ^ (2 * m)) / (2 * (m : ℝ) + 1)) x := h1.div_const _
            have heq : ((((2 * m + 1 : ℕ)) * x ^ (2 * m)) / (2 * (m : ℝ) + 1)) = x ^ (2 * m) := by
              have hk : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
              push_cast
              field_simp
            rw [heq] at h3
            exact h3
          have hstep : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range m, y ^ (2 * k + 1) / (2 * k + 1) +
              y ^ (2 * m + 1) / (2 * (m : ℝ) + 1)) (∑ k ∈ Finset.range m, x ^ (2 * k) + x ^ (2 * m)) x :=
            ih.add hterm
          simpa only [Finset.sum_range_succ] using hstep
    have hnum : HasDerivAt (fun y : ℝ => 1 + y) (1 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have hden : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hq : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
      have h := hnum.div hden (ne_of_gt hx1)
      convert h using 1
      field_simp
      ring
    have hv : (1 + x) / (1 - x) ≠ 0 := div_ne_zero (ne_of_gt hx2) (ne_of_gt hx1)
    have hlog := hq.log hv
    have hlog' : HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
      have heq : 2 / (1 - x) ^ 2 / ((1 + x) / (1 - x)) = 2 / (1 - x ^ 2) := by
        have hd : (1 - x) ≠ 0 := ne_of_gt hx1
        have hn : (1 + x) ≠ 0 := ne_of_gt hx2
        have hs : (1 - x ^ 2) ≠ 0 := by nlinarith
        field_simp [hd, hn, hs]
        ring
      rw [heq] at hlog
      exact hlog
    exact (hA.const_mul 2).sub hlog'
  have hcont : ContinuousOn (fun y : ℝ => 2 * (∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1)) -
      Real.log ((1 + y) / (1 - y))) (Set.Icc 0 u) := by
    intro y hy
    have hy1 : (0 : ℝ) < 1 - y := by linarith [hy.2]
    have hy2 : (0 : ℝ) < 1 + y := by linarith [hy.1]
    exact (hF' y hy1 hy2).continuousAt.continuousWithinAt
  have hderiv_int : DifferentiableOn ℝ (fun y : ℝ => 2 * (∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1)) -
      Real.log ((1 + y) / (1 - y))) (interior (Set.Icc (0 : ℝ) u)) := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hF' x (by linarith [hx.2]) (by linarith [hx.1])).differentiableAt.differentiableWithinAt
  have hsign : ∀ x ∈ interior (Set.Icc (0 : ℝ) u),
      deriv (fun y : ℝ => 2 * (∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1)) -
        Real.log ((1 + y) / (1 - y))) x ≤ 0 := by
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx0, hxu⟩ := hx
    have hx1 : (0 : ℝ) < 1 - x := by linarith
    rw [(hF' x hx1 (by linarith)).deriv]
    have hsq : (0 : ℝ) < 1 - x ^ 2 := by nlinarith
    have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, x ^ (2 * k)) * (1 - x ^ 2) = 1 - (x ^ 2) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, add_mul, ih, pow_mul, pow_succ]
          ring
    have hle : 2 * (∑ k ∈ Finset.range n, x ^ (2 * k)) ≤ 2 / (1 - x ^ 2) := by
      rw [le_div_iff₀ hsq]
      have h2 : (0 : ℝ) ≤ (x ^ 2) ^ n := by positivity
      nlinarith [hgeom n, h2]
    linarith
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) u) hcont hderiv_int hsign
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 u := Set.mem_Icc.mpr ⟨le_refl 0, hu0⟩
  have hmemu : u ∈ Set.Icc 0 u := Set.mem_Icc.mpr ⟨hu0, le_refl u⟩
  have hstep := hanti hmem0 hmemu hu0
  have hF0 : (fun y : ℝ => 2 * (∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1)) -
      Real.log ((1 + y) / (1 - y))) 0 = 0 := by
    simp
  have hFu : (fun y : ℝ => 2 * (∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1)) -
      Real.log ((1 + y) / (1 - y))) u ≤ 0 := by
    linarith [hstep, hF0]
  simpa using hFu

/-- **`v ≥ 1` 的 Padé 下界**：把 `padlog_lower` 的 `u = (v-1)/(v+1)` 代入（此时 `u ≥ 0`），
读作 `log v` 的多项式下界。`v` 为有理数时可直接用于区间算术。 -/
theorem padlog_lower_pos (n : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    2 * (∑ k ∈ Finset.range n, ((v - 1) / (v + 1)) ^ (2 * k + 1) / (2 * k + 1)) ≤
      Real.log v := by
  have hv1 : (0 : ℝ) < v + 1 := by linarith
  have hu0 : 0 ≤ (v - 1) / (v + 1) := div_nonneg (by linarith) (le_of_lt hv1)
  have hu1 : (v - 1) / (v + 1) < 1 := by
    rw [div_lt_one hv1]
    linarith
  have h := padlog_lower n hu0 hu1
  have hratio : (1 + (v - 1) / (v + 1)) / (1 - (v - 1) / (v + 1)) = v := by
    have hd : (1 - (v - 1) / (v + 1)) ≠ 0 := by
      have h1 : (v - 1) / (v + 1) < 1 := hu1
      linarith
    field_simp
    ring
  rwa [hratio] at h

/-- **`v ≥ 1` 的 Padé 上界**（带尾部余项，`c = 2/(2n+1)` 形式，便于 `HasDerivAt` 对齐）。 -/
theorem padlog_upper_aux (n : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (∑ k ∈ Finset.range n, u ^ (2 * k + 1) / (2 * k + 1)) +
        (2 / (((2 * n + 1 : ℕ)) : ℝ)) * (u ^ (2 * n + 1) * (1 - u ^ 2)⁻¹) := by
  have hG' : ∀ x : ℝ, 0 < 1 - x → 0 < 1 + x →
      HasDerivAt (fun y : ℝ => 2 * (∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1)) +
        (2 / (((2 * n + 1 : ℕ)) : ℝ)) * (y ^ (2 * n + 1) * (1 - y ^ 2)⁻¹) -
          Real.log ((1 + y) / (1 - y)))
        (2 * (∑ k ∈ Finset.range n, x ^ (2 * k)) + 2 * x ^ (2 * n) / (1 - x ^ 2) +
          4 * x ^ (2 * n + 2) / ((((2 * n + 1 : ℕ)) : ℝ) * (1 - x ^ 2) ^ 2) - 2 / (1 - x ^ 2)) x := by
    intro x hx1 hx2
    have hA : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1))
        (∑ k ∈ Finset.range n, x ^ (2 * k)) x := by
      induction n with
      | zero => simpa using hasDerivAt_const x (0 : ℝ)
      | succ m ih =>
          have hterm : HasDerivAt (fun y : ℝ => y ^ (2 * m + 1) / (2 * (m : ℝ) + 1)) (x ^ (2 * m)) x := by
            have h1 : HasDerivAt (fun y : ℝ => y ^ (2 * m + 1)) (((2 * m + 1 : ℕ)) * x ^ (2 * m)) x := by
              simpa using hasDerivAt_pow (2 * m + 1) x
            have h3 : HasDerivAt (fun y : ℝ => y ^ (2 * m + 1) / (2 * (m : ℝ) + 1))
                ((((2 * m + 1 : ℕ)) * x ^ (2 * m)) / (2 * (m : ℝ) + 1)) x := h1.div_const _
            have heq : ((((2 * m + 1 : ℕ)) * x ^ (2 * m)) / (2 * (m : ℝ) + 1)) = x ^ (2 * m) := by
              have hk : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
              push_cast
              field_simp
            rw [heq] at h3
            exact h3
          have hstep : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range m, y ^ (2 * k + 1) / (2 * k + 1) +
              y ^ (2 * m + 1) / (2 * (m : ℝ) + 1)) (∑ k ∈ Finset.range m, x ^ (2 * k) + x ^ (2 * m)) x :=
            ih.add hterm
          simpa only [Finset.sum_range_succ] using hstep
    have hinv : HasDerivAt (fun y : ℝ => (1 - y ^ 2)⁻¹) (2 * x / (1 - x ^ 2) ^ 2) x := by
      have hbase : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
      have hne : (1 - x ^ 2) ≠ 0 := by nlinarith
      have h := hbase.inv hne
      convert h using 1
      field_simp
    have hp : HasDerivAt (fun y : ℝ => y ^ (2 * n + 1)) ((((2 * n + 1 : ℕ)) : ℝ) * x ^ (2 * n)) x := by
      simpa using hasDerivAt_pow (2 * n + 1) x
    have hprod : HasDerivAt (fun y : ℝ => y ^ (2 * n + 1) * (1 - y ^ 2)⁻¹)
        ((((2 * n + 1 : ℕ)) : ℝ) * x ^ (2 * n) * (1 - x ^ 2)⁻¹ +
          x ^ (2 * n + 1) * (2 * x / (1 - x ^ 2) ^ 2)) x := hp.mul hinv
    have hT : HasDerivAt (fun y : ℝ => (2 / (((2 * n + 1 : ℕ)) : ℝ)) * (y ^ (2 * n + 1) * (1 - y ^ 2)⁻¹))
        ((2 / (((2 * n + 1 : ℕ)) : ℝ)) * ((((2 * n + 1 : ℕ)) : ℝ) * x ^ (2 * n) * (1 - x ^ 2)⁻¹ +
          x ^ (2 * n + 1) * (2 * x / (1 - x ^ 2) ^ 2))) x := hprod.const_mul _
    have hnum : HasDerivAt (fun y : ℝ => 1 + y) (1 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have hden : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hq : HasDerivAt (fun y : ℝ => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
      have h := hnum.div hden (ne_of_gt hx1)
      convert h using 1
      field_simp
      ring
    have hv : (1 + x) / (1 - x) ≠ 0 := div_ne_zero (ne_of_gt hx2) (ne_of_gt hx1)
    have hlog := hq.log hv
    have hlog' : HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
      have heq : 2 / (1 - x) ^ 2 / ((1 + x) / (1 - x)) = 2 / (1 - x ^ 2) := by
        have hd : (1 - x) ≠ 0 := ne_of_gt hx1
        have hn : (1 + x) ≠ 0 := ne_of_gt hx2
        have hs : (1 - x ^ 2) ≠ 0 := by nlinarith
        field_simp [hd, hn, hs]
        ring
      rw [heq] at hlog
      exact hlog
    have htot : HasDerivAt (fun y : ℝ => 2 * (∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1)) +
        (2 / (((2 * n + 1 : ℕ)) : ℝ)) * (y ^ (2 * n + 1) * (1 - y ^ 2)⁻¹) -
          Real.log ((1 + y) / (1 - y)))
        (2 * (∑ k ∈ Finset.range n, x ^ (2 * k)) +
          (2 / (((2 * n + 1 : ℕ)) : ℝ)) * ((((2 * n + 1 : ℕ)) : ℝ) * x ^ (2 * n) * (1 - x ^ 2)⁻¹ +
            x ^ (2 * n + 1) * (2 * x / (1 - x ^ 2) ^ 2)) - 2 / (1 - x ^ 2)) x :=
      ((hA.const_mul 2).add hT).sub hlog'
    convert htot using 1
    have hd : (1 - x ^ 2) ≠ 0 := by nlinarith
    have hn : ((((2 * n + 1 : ℕ)) : ℝ)) ≠ 0 := by positivity
    field_simp [hd, hn]
    ring
  have hcont : ContinuousOn (fun y : ℝ => 2 * (∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1)) +
      (2 / (((2 * n + 1 : ℕ)) : ℝ)) * (y ^ (2 * n + 1) * (1 - y ^ 2)⁻¹) -
        Real.log ((1 + y) / (1 - y))) (Set.Icc 0 u) := by
    intro y hy
    have hy1 : (0 : ℝ) < 1 - y := by linarith [hy.2]
    have hy2 : (0 : ℝ) < 1 + y := by linarith [hy.1]
    exact (hG' y hy1 hy2).continuousAt.continuousWithinAt
  have hderiv_int : DifferentiableOn ℝ (fun y : ℝ => 2 * (∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1)) +
      (2 / (((2 * n + 1 : ℕ)) : ℝ)) * (y ^ (2 * n + 1) * (1 - y ^ 2)⁻¹) -
        Real.log ((1 + y) / (1 - y))) (interior (Set.Icc (0 : ℝ) u)) := by
    intro x hx
    rw [interior_Icc] at hx
    exact (hG' x (by linarith [hx.2]) (by linarith [hx.1])).differentiableAt.differentiableWithinAt
  have hsign : ∀ x ∈ interior (Set.Icc (0 : ℝ) u),
      deriv (fun y : ℝ => 2 * (∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1)) +
        (2 / (((2 * n + 1 : ℕ)) : ℝ)) * (y ^ (2 * n + 1) * (1 - y ^ 2)⁻¹) -
          Real.log ((1 + y) / (1 - y))) x ≥ 0 := by
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx0, hxu⟩ := hx
    have hx1 : (0 : ℝ) < 1 - x := by linarith
    rw [(hG' x hx1 (by linarith)).deriv]
    have hsq : (0 : ℝ) < 1 - x ^ 2 := by nlinarith
    have hnpos : (0 : ℝ) < (((2 * n + 1 : ℕ)) : ℝ) := by positivity
    have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, x ^ (2 * k)) * (1 - x ^ 2) = 1 - (x ^ 2) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, add_mul, ih, pow_mul, pow_succ]
          ring
    have hkey : 2 * (∑ k ∈ Finset.range n, x ^ (2 * k)) + 2 * x ^ (2 * n) / (1 - x ^ 2) - 2 / (1 - x ^ 2) = 0 := by
      have hg2 : (x ^ 2) ^ n = x ^ (2 * n) := by rw [← pow_mul]
      have hgn := hgeom n
      rw [hg2] at hgn
      field_simp [ne_of_gt hsq]
      nlinarith [hgn]
    have htail : 0 ≤ 4 * x ^ (2 * n + 2) / ((((2 * n + 1 : ℕ)) : ℝ) * (1 - x ^ 2) ^ 2) := by
      have h1 : (0 : ℝ) ≤ 4 * x ^ (2 * n + 2) := by positivity
      have h2 : (0 : ℝ) < (((2 * n + 1 : ℕ)) : ℝ) * (1 - x ^ 2) ^ 2 := by positivity
      exact div_nonneg h1 (le_of_lt h2)
    linarith
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) u) hcont hderiv_int hsign
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 u := Set.mem_Icc.mpr ⟨le_refl 0, hu0⟩
  have hmemu : u ∈ Set.Icc 0 u := Set.mem_Icc.mpr ⟨hu0, le_refl u⟩
  have hstep := hmono hmem0 hmemu hu0
  have hG0 : (fun y : ℝ => 2 * (∑ k ∈ Finset.range n, y ^ (2 * k + 1) / (2 * k + 1)) +
      (2 / (((2 * n + 1 : ℕ)) : ℝ)) * (y ^ (2 * n + 1) * (1 - y ^ 2)⁻¹) -
        Real.log ((1 + y) / (1 - y))) 0 = 0 := by
    simp
  linarith [hstep, hG0]

/-- **`v ≥ 1` 的 Padé 上界**（商形式，便于区间算术引用）。 -/
theorem padlog_upper_pos (n : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    Real.log v ≤
      2 * (∑ k ∈ Finset.range n, ((v - 1) / (v + 1)) ^ (2 * k + 1) / (2 * k + 1)) +
        2 * (((v - 1) / (v + 1)) ^ (2 * n + 1)) /
          ((((2 * n + 1 : ℕ)) : ℝ) * (1 - ((v - 1) / (v + 1)) ^ 2)) := by
  have hv1 : (0 : ℝ) < v + 1 := by linarith
  have hu0 : 0 ≤ (v - 1) / (v + 1) := div_nonneg (by linarith) (le_of_lt hv1)
  have hu1 : (v - 1) / (v + 1) < 1 := by
    rw [div_lt_one hv1]
    linarith
  have h := padlog_upper_aux n hu0 hu1
  have hratio : (1 + (v - 1) / (v + 1)) / (1 - (v - 1) / (v + 1)) = v := by
    have hd : (1 - (v - 1) / (v + 1)) ≠ 0 := by
      have h1 : (v - 1) / (v + 1) < 1 := hu1
      linarith
    field_simp
    ring
  rw [hratio] at h
  convert h using 1
  field_simp

/-- **内层积分 `J` 的初等下界**：`w ≥ 2` 时
`∫_2^w log(u-1)/u ≥ 2 log(w/2) + 4/w - 2`。
证法：逐点 `log(u-1) ≥ 2(u-2)/u`（`log_pade_lower`），右端原函数 `2 log u + 4/u`。 -/
theorem j_lower (w : ℝ) (hw : 2 ≤ w) :
    2 * Real.log (w / 2) + 4 / w - 2 ≤ ∫ u in (2 : ℝ)..w, Real.log (u - 1) / u := by
  have hpt : ∀ u ∈ Set.Ioo (2 : ℝ) w, 2 * (u - 2) / u ^ 2 ≤ Real.log (u - 1) / u := by
    intro u hu
    obtain ⟨hu2, huw⟩ := hu
    have hu0 : (0 : ℝ) < u := by linarith
    have hx := log_pade_lower (v := u - 1) (by linarith : (1 : ℝ) ≤ u - 1)
    have heq : 2 * ((u - 1) - 1) / ((u - 1) + 1) = 2 * (u - 2) / u := by ring
    have h1 : 2 * (u - 2) / u ≤ Real.log (u - 1) := by linarith [hx, heq]
    have h2 : 2 * (u - 2) / u ^ 2 = (2 * (u - 2) / u) / u := by
      field_simp
    have h3 : (2 * (u - 2) / u) / u ≤ Real.log (u - 1) / u :=
      div_le_div_of_nonneg_right h1 (le_of_lt hu0)
    linarith [h2, h3]
  have huIcc : ∀ u ∈ Set.uIcc (2 : ℝ) w, (2 : ℝ) ≤ u := by
    intro u hu
    rw [Set.uIcc_of_le hw] at hu
    exact hu.1
  have hposIcc : ∀ u ∈ Set.uIcc (2 : ℝ) w, (0 : ℝ) < u := fun u hu => by linarith [huIcc u hu]
  have hc1 : ContinuousOn (fun u : ℝ => 2 * (u - 2) / u ^ 2) (Set.uIcc (2 : ℝ) w) :=
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div (continuousOn_id.pow 2)
      (fun u hu => by
        have h := hposIcc u hu
        exact pow_ne_zero 2 (ne_of_gt h))
  have hc2 : ContinuousOn (fun u : ℝ => Real.log (u - 1) / u) (Set.uIcc (2 : ℝ) w) :=
    (Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const) (by
        intro u hu
        show u - 1 ∈ {0}ᶜ
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hc
        have h2 := huIcc u hu
        linarith)).div continuousOn_id (fun u hu => ne_of_gt (hposIcc u hu))
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume) hw
    (hc1.intervalIntegrable) (hc2.intervalIntegrable) hpt
  have hderiv : ∀ u ∈ Set.uIcc (2 : ℝ) w,
      HasDerivAt (fun u : ℝ => 2 * Real.log u + 4 / u) (2 * (u - 2) / u ^ 2) u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := by
      rw [Set.uIcc_of_le hw] at hu
      linarith [hu.1]
    have hlogd : HasDerivAt (fun u : ℝ => Real.log u) (1 / u) u := by
      simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hu0)
    have hinvd : HasDerivAt (fun u : ℝ => 4 / u) (-(4 / u ^ 2)) u := by
      have h := (hasDerivAt_const (x := u) (c := (4 : ℝ))).div (hasDerivAt_id u) (ne_of_gt hu0)
      convert h using 1
      · funext y
        simp [div_eq_mul_inv, mul_comm]
      · simp only [id]
        field_simp
        ring
    have htot := (hlogd.const_mul 2).add hinvd
    convert htot using 1
    field_simp
    ring
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc1.intervalIntegrable)
  have hFv : ∫ u in (2 : ℝ)..w, 2 * (u - 2) / u ^ 2 = 2 * Real.log (w / 2) + 4 / w - 2 := by
    rw [hF]
    have hw0 : (0 : ℝ) < w := by linarith
    have hlogdiv : Real.log (w / 2) = Real.log w - Real.log 2 := Real.log_div (ne_of_gt hw0) (by norm_num)
    rw [hlogdiv]
    norm_num
    ring
  linarith [hmono, hFv]

/-! ## `[3, 4]` 段的积分桥

目标：`∫_3^4 J(t-1)/t dt ≥ 0.0135`，其中 `J(w) = ∫_2^w log(u-1)/u du`。
路线：`j_lower` 给 `J(t-1) ≥ 2 log((t-1)/2) + 4/(t-1) - 2`；
`padlog_lower_pos` 在 `n = 1` 给 `2 log((t-1)/2) ≥ 4 (t-3)/(t+1)`；
于是被积函数有有理下界 `4(t-3)/(t(t+1)) + 4/(t(t-1)) - 2/t`，
其原函数为 `-18 log t + 16 log(t+1) + 4 log(t-1)`。 -/

/-- `t ↦ J(t-1)` 在 `[3,4]` 上连续。 -/
theorem j_shift_continuousOn :
    ContinuousOn (fun t : ℝ => ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u) (Set.uIcc 3 4) := by
  have hc : ContinuousOn (fun u : ℝ => Real.log (u - 1) / u) (Set.uIcc (2 : ℝ) 3) := by
    have huIcc : ∀ u ∈ Set.uIcc (2 : ℝ) 3, (2 : ℝ) ≤ u := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at hu
      exact hu.1
    have hpos : ∀ u ∈ Set.uIcc (2 : ℝ) 3, (0 : ℝ) < u := fun u hu => by linarith [huIcc u hu]
    exact (Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const) (by
        intro u hu
        show u - 1 ∈ {0}ᶜ
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hc0
        have := huIcc u hu
        linarith)).div continuousOn_id (fun u hu => ne_of_gt (hpos u hu))
  have hInt : MeasureTheory.IntegrableOn (fun u : ℝ => Real.log (u - 1) / u) (Set.uIcc (2 : ℝ) 3)
      MeasureTheory.volume :=
    hc.integrableOn_compact isCompact_uIcc
  have hprim : ContinuousOn (fun s : ℝ => ∫ u in (2 : ℝ)..s, Real.log (u - 1) / u)
      (Set.uIcc (2 : ℝ) 3) :=
    continuousOn_primitive_interval hInt
  refine hprim.comp (continuous_id.sub continuous_const).continuousOn ?_
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at ht
  rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- `t ↦ J(t-1)/t` 在 `[3,4]` 上可积。 -/
theorem piece_integrable :
    IntervalIntegrable (fun t : ℝ => (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u)
      MeasureTheory.volume 3 4 := by
  have hpos : ∀ t ∈ Set.uIcc (3 : ℝ) 4, (0 : ℝ) < t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at ht
    linarith [ht.1]
  have hinv : ContinuousOn (fun t : ℝ => 1 / t) (Set.uIcc (3 : ℝ) 4) :=
    continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (hpos t ht))
  exact ContinuousOn.intervalIntegrable (hinv.mul j_shift_continuousOn)

/-- `[3,4]` 上被积函数的有理下界（`padlog_lower_pos 1` + `j_lower`）。 -/
theorem piece_pointwise {t : ℝ} (ht : t ∈ Set.Ioo 3 4) :
    (4 * (t - 3) / (t * (t + 1)) + 4 / (t * (t - 1)) - 2 / t) ≤
      (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
  have ht3 : (3 : ℝ) ≤ t := le_of_lt ht.1
  have ht0 : (0 : ℝ) < t := by linarith
  have hw : (2 : ℝ) ≤ t - 1 := by linarith
  have hj := j_lower (t - 1) hw
  have hv : (1 : ℝ) ≤ (t - 1) / 2 := by linarith
  have hp := padlog_lower_pos 1 (v := (t - 1) / 2) hv
  have hp' : 2 * (((t - 1) / 2 - 1) / ((t - 1) / 2 + 1)) ≤ Real.log ((t - 1) / 2) := by
    simpa using hp
  have hp2 : 4 * (((t - 1) / 2 - 1) / ((t - 1) / 2 + 1)) ≤ 2 * Real.log ((t - 1) / 2) := by
    linarith
  have hsum : 4 * (((t - 1) / 2 - 1) / ((t - 1) / 2 + 1)) + 4 / (t - 1) - 2 ≤
      ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
    linarith
  have hdiv : (4 * (((t - 1) / 2 - 1) / ((t - 1) / 2 + 1)) + 4 / (t - 1) - 2) / t ≤
      (∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u) / t :=
    div_le_div_of_nonneg_right hsum (le_of_lt ht0)
  have heq : (4 * (((t - 1) / 2 - 1) / ((t - 1) / 2 + 1)) + 4 / (t - 1) - 2) / t =
      4 * (t - 3) / (t * (t + 1)) + 4 / (t * (t - 1)) - 2 / t := by
    field_simp
    ring
  have hone : (∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u) / t =
      (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
    field_simp
  linarith [hdiv, heq.symm ▸ hdiv, hone ▸ hdiv]

/-- 有理下界函数的连续性（`[3,4]` 上无极点）。 -/
theorem piece_continuousOn :
    ContinuousOn (fun t : ℝ => 4 * (t - 3) / (t * (t + 1)) + 4 / (t * (t - 1)) - 2 / t)
      (Set.uIcc (3 : ℝ) 4) := by
  have ht0 : ∀ t ∈ Set.uIcc (3 : ℝ) 4, (0 : ℝ) < t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at ht
    linarith [ht.1]
  have hden1 : ∀ t ∈ Set.uIcc (3 : ℝ) 4, t * (t + 1) ≠ 0 := by
    intro t ht
    have h := ht0 t ht
    exact mul_ne_zero (ne_of_gt h) (by linarith)
  have hden2 : ∀ t ∈ Set.uIcc (3 : ℝ) 4, t * (t - 1) ≠ 0 := by
    intro t ht
    have h := ht0 t ht
    have h1 : (1 : ℝ) < t := by
      rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at ht
      linarith [ht.1]
    exact mul_ne_zero (ne_of_gt h) (by linarith)
  have hA : ContinuousOn (fun t : ℝ => 4 * (t - 3) / (t * (t + 1))) (Set.uIcc (3 : ℝ) 4) :=
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
      (continuousOn_id.mul (continuousOn_id.add continuousOn_const)) hden1
  have hB : ContinuousOn (fun t : ℝ => 4 / (t * (t - 1))) (Set.uIcc (3 : ℝ) 4) :=
    continuousOn_const.div (continuousOn_id.mul (continuousOn_id.sub continuousOn_const)) hden2
  have hC : ContinuousOn (fun t : ℝ => 2 / t) (Set.uIcc (3 : ℝ) 4) :=
    continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (ht0 t ht))
  exact (hA.add hB).sub hC

/-- 有理下界函数在 `[3,4]` 上的积分值：`22 log 3 - 34 log 4 + 16 log 5 - 4 log 2`。 -/
theorem piece_integral_eq :
    (∫ t in (3 : ℝ)..4, (4 * (t - 3) / (t * (t + 1)) + 4 / (t * (t - 1)) - 2 / t)) =
      ((-18) * Real.log 4 + 16 * Real.log 5 + 4 * Real.log 3) -
        ((-18) * Real.log 3 + 16 * Real.log 4 + 4 * Real.log 2) := by
  have hderiv : ∀ t ∈ Set.uIcc (3 : ℝ) 4,
      HasDerivAt
        (fun t : ℝ => (-18) * Real.log t + 16 * Real.log (t + 1) + 4 * Real.log (t - 1))
        (4 * (t - 3) / (t * (t + 1)) + 4 / (t * (t - 1)) - 2 / t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at ht
    have ht3 : (3 : ℝ) ≤ t := ht.1
    have ht0 : (0 : ℝ) < t := by linarith
    have h1 := (Real.hasDerivAt_log (ne_of_gt ht0)).const_mul (-18)
    have h2 := ((hasDerivAt_id t).add_const 1).log (by linarith : t + 1 ≠ 0) |>.const_mul 16
    have h3 := ((hasDerivAt_id t).sub_const 1).log (by linarith : t - 1 ≠ 0) |>.const_mul 4
    have htot := (h1.add h2).add h3
    convert htot using 1
    · funext y
      simp
    · simp only [id]
      field_simp [ne_of_gt ht0, (by linarith : t + 1 ≠ 0), (by linarith : t - 1 ≠ 0)]
      ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv piece_continuousOn.intervalIntegrable
  rw [h]
  norm_num

/-- `1.0986122 ≤ log 3`（`padlog_lower_pos`，`n = 10`，比值 `1/2`）。 -/
theorem log_three_gt_pade : (1.0986122 : ℝ) ≤ Real.log 3 := by
  have h := padlog_lower_pos 10 (v := 3) (by norm_num)
  have hnum :
      (1.0986122 : ℝ) ≤
        2 * (∑ k ∈ Finset.range 10, ((3 - 1 : ℝ) / (3 + 1)) ^ (2 * k + 1) / (2 * k + 1)) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- `1.6094375 ≤ log 5`（`padlog_lower_pos`，`n = 15`，比值 `2/3`）。 -/
theorem log_five_gt_pade : (1.6094375 : ℝ) ≤ Real.log 5 := by
  have h := padlog_lower_pos 15 (v := 5) (by norm_num)
  have hnum :
      (1.6094375 : ℝ) ≤
        2 * (∑ k ∈ Finset.range 15, ((5 - 1 : ℝ) / (5 + 1)) ^ (2 * k + 1) / (2 * k + 1)) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- `log 2 ≤ 0.6931473`（`padlog_upper_pos`，`n = 8`，比值 `1/3`）。 -/
theorem log_two_lt_pade : Real.log 2 ≤ (0.6931473 : ℝ) := by
  have h := padlog_upper_pos 8 (v := 2) (by norm_num)
  have hnum :
      2 * (∑ k ∈ Finset.range 8, ((2 - 1 : ℝ) / (2 + 1)) ^ (2 * k + 1) / (2 * k + 1)) +
          2 * (((2 - 1 : ℝ) / (2 + 1)) ^ (2 * 8 + 1)) /
            ((((2 * 8 + 1 : ℕ)) : ℝ) * (1 - ((2 - 1 : ℝ) / (2 + 1)) ^ 2)) ≤
        (0.6931473 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- `[3,4]` 段：`∫_3^4 J(t-1)/t dt ≥ 0.0135`（真值 0.0148863）。 -/
theorem piece_three_four_lower :
    (0.0135 : ℝ) ≤ ∫ t in (3 : ℝ)..4, (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume)
    (by norm_num : (3 : ℝ) ≤ 4) piece_continuousOn.intervalIntegrable piece_integrable
    (fun t ht => piece_pointwise ht)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [piece_integral_eq, h4] at hmono
  linarith [hmono, log_three_gt_pade, log_five_gt_pade, log_two_lt_pade]

/-! ## 段 `[9/2, 5]`（`c = 7/2`，常数项 `2 log(7/4)`）

`J(t−1) ≥ 2 log((t−1)/(7/2)) + 2 log(7/4) + 4/(t−1) − 2 ≥ 4u(t) + 1.11923 + 4/(t−1) − 2`，
其中 `u(t) = (t−9/2)/(t+5/2)`。有理下界被积函数为
`(1.11923 − 66/5)/t + (56/5)/(t+5/2) + 4/(t−1)`，
原函数 `Φ(t) = (1.11923 − 66/5) log t + (56/5) log(t+5/2) + 4 log(t−1)`；
数值 `∫_{9/2}^{5} ≥ 0.03`（真值 0.0355135）。 -/

/-- `2 log(7/4) ≥ 1.11923`（`padlog_lower_pos`，`n = 5`，比值 `3/11`）。 -/
theorem log_seven_fourths_two_gt : (1.11923 : ℝ) ≤ 2 * Real.log ((7 : ℝ) / 4) := by
  have h := padlog_lower_pos 5 (v := (7 : ℝ) / 4) (by norm_num)
  have hnum :
      (1.11923 : ℝ) ≤
        2 * (2 * (∑ k ∈ Finset.range 5,
          (((7 : ℝ) / 4 - 1) / ((7 : ℝ) / 4 + 1)) ^ (2 * k + 1) / (2 * k + 1))) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- `log(10/9) ≤ 0.1053606`（`padlog_upper_pos`，`n = 3`，比值 `1/19`）。 -/
theorem log_ten_ninths_lt : Real.log ((10 : ℝ) / 9) ≤ (0.1053606 : ℝ) := by
  have h := padlog_upper_pos 3 (v := (10 : ℝ) / 9) (by norm_num)
  have hnum :
      2 * (∑ k ∈ Finset.range 3,
          (((10 : ℝ) / 9 - 1) / ((10 : ℝ) / 9 + 1)) ^ (2 * k + 1) / (2 * k + 1)) +
        2 * ((((10 : ℝ) / 9 - 1) / ((10 : ℝ) / 9 + 1)) ^ (2 * 3 + 1)) /
          ((((2 * 3 + 1 : ℕ)) : ℝ) *
            (1 - (((10 : ℝ) / 9 - 1) / ((10 : ℝ) / 9 + 1)) ^ 2)) ≤
        (0.1053606 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- `log(15/14) ≥ 0.0689928`（`padlog_lower_pos`，`n = 3`，比值 `1/29`）。 -/
theorem log_fifteen_fourteenths_gt : (0.0689928 : ℝ) ≤ Real.log ((15 : ℝ) / 14) := by
  have h := padlog_lower_pos 3 (v := (15 : ℝ) / 14) (by norm_num)
  have hnum :
      (0.0689928 : ℝ) ≤
        2 * (∑ k ∈ Finset.range 3,
          (((15 : ℝ) / 14 - 1) / ((15 : ℝ) / 14 + 1)) ^ (2 * k + 1) / (2 * k + 1)) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- `log(8/7) ≥ 0.1335313`（`padlog_lower_pos`，`n = 3`，比值 `1/15`）。 -/
theorem log_eight_sevenths_gt : (0.1335313 : ℝ) ≤ Real.log ((8 : ℝ) / 7) := by
  have h := padlog_lower_pos 3 (v := (8 : ℝ) / 7) (by norm_num)
  have hnum :
      (0.1335313 : ℝ) ≤
        2 * (∑ k ∈ Finset.range 3,
          (((8 : ℝ) / 7 - 1) / ((8 : ℝ) / 7 + 1)) ^ (2 * k + 1) / (2 * k + 1)) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- `t ↦ J(t-1)` 在 `[a,b]`（`3 ≤ a ≤ b`）上连续。 -/
theorem j_shift_continuousOn_Icc {a b : ℝ} (h2 : 3 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u)
      (Set.uIcc a b) := by
  have hv : (2 : ℝ) ≤ b - 1 := by linarith
  have hc : ContinuousOn (fun u : ℝ => Real.log (u - 1) / u) (Set.uIcc (2 : ℝ) (b - 1)) := by
    have hge : ∀ u ∈ Set.uIcc (2 : ℝ) (b - 1), (2 : ℝ) ≤ u := by
      intro u hu
      rw [Set.uIcc_of_le hv] at hu
      exact hu.1
    refine (Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const) ?_).div
      continuousOn_id ?_
    · intro u hu
      have h := hge u hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hc0
      have hc1 : u - 1 = 0 := hc0
      linarith
    · intro u hu
      have h := hge u hu
      exact ne_of_gt (by linarith : (0 : ℝ) < u)
  have hInt : MeasureTheory.IntegrableOn (fun u : ℝ => Real.log (u - 1) / u)
      (Set.uIcc (2 : ℝ) (b - 1)) MeasureTheory.volume :=
    hc.integrableOn_compact isCompact_uIcc
  have hprim : ContinuousOn (fun s : ℝ => ∫ u in (2 : ℝ)..s, Real.log (u - 1) / u)
      (Set.uIcc (2 : ℝ) (b - 1)) := continuousOn_primitive_interval hInt
  refine hprim.comp (continuous_id.sub continuous_const).continuousOn ?_
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  rw [Set.uIcc_of_le hv]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- 段 `[9/2,5]` 的逐点有理下界。 -/
theorem piece_45_5_pointwise {t : ℝ} (ht : t ∈ Set.Ioo (9 / 2) 5) :
    ((1.11923 - 66 / 5) / t + (56 / 5) / (t + 5 / 2) + 4 / (t - 1)) ≤
      (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
  have ht0 : (0 : ℝ) < t := by linarith [ht.1]
  have ht1 : (0 : ℝ) < t - 1 := by linarith [ht.1]
  have ht2 : (0 : ℝ) < t + 5 / 2 := by linarith [ht.1]
  have hw : (2 : ℝ) ≤ t - 1 := by linarith [ht.1]
  have hj := j_lower (t - 1) hw
  have hpos : (0 : ℝ) < (t - 1) / (7 / 2) := div_pos ht1 (by norm_num)
  have hv : (1 : ℝ) ≤ (t - 1) / (7 / 2) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 7 / 2)]
    linarith [ht.1]
  have hp := padlog_lower_pos 1 (v := (t - 1) / (7 / 2)) hv
  have hp' : 2 * (((t - 1) / (7 / 2) - 1) / ((t - 1) / (7 / 2) + 1)) ≤
      Real.log ((t - 1) / (7 / 2)) := by
    simpa using hp
  have hsplit : Real.log ((t - 1) / 2) = Real.log ((t - 1) / (7 / 2)) + Real.log (7 / 4) := by
    have h1 : (t - 1) / 2 = (t - 1) / (7 / 2) * (7 / 4) := by
      field_simp
      ring
    rw [h1, Real.log_mul (ne_of_gt hpos) (by norm_num : ((7 : ℝ) / 4) ≠ 0)]
  have hlog :
      4 * (((t - 1) / (7 / 2) - 1) / ((t - 1) / (7 / 2) + 1)) + 1.11923 ≤
        2 * Real.log ((t - 1) / 2) := by
    rw [hsplit]
    linarith [hp', log_seven_fourths_two_gt]
  have hsum :
      4 * (((t - 1) / (7 / 2) - 1) / ((t - 1) / (7 / 2) + 1)) + 1.11923 + 4 / (t - 1) - 2 ≤
        ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt ht0)
  have heq :
      (4 * (((t - 1) / (7 / 2) - 1) / ((t - 1) / (7 / 2) + 1)) + 1.11923 + 4 / (t - 1) - 2) / t =
        (1.11923 - 66 / 5) / t + (56 / 5) / (t + 5 / 2) + 4 / (t - 1) := by
    field_simp [ne_of_gt ht0, ne_of_gt ht1, ne_of_gt ht2]
    ring
  have hone : (∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u) / t =
      (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
    field_simp
  rw [← heq, ← hone]
  exact hdiv

/-- 段 `[9/2,5]` 有理下界函数的连续性。 -/
theorem piece_45_5_continuousOn :
    ContinuousOn (fun t : ℝ => (1.11923 - 66 / 5) / t + (56 / 5) / (t + 5 / 2) + 4 / (t - 1))
      (Set.uIcc (9 / 2) 5) := by
  have hmem : ∀ t ∈ Set.uIcc (9 / 2) 5, (0 : ℝ) < t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (9 : ℝ) / 2 ≤ 5)] at ht
    linarith [ht.1]
  have hmem1 : ∀ t ∈ Set.uIcc (9 / 2) 5, (0 : ℝ) < t - 1 := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (9 : ℝ) / 2 ≤ 5)] at ht
    linarith [ht.1]
  have hmem2 : ∀ t ∈ Set.uIcc (9 / 2) 5, (0 : ℝ) < t + 5 / 2 := by
    intro t ht
    have h := hmem t ht
    linarith
  exact ((continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (hmem t ht))).add
    (continuousOn_const.div (continuousOn_id.add continuousOn_const)
      (fun t ht => ne_of_gt (hmem2 t ht)))).add
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun t ht => ne_of_gt (hmem1 t ht)))

/-- 段 `[9/2,5]` 被积函数的可积性。 -/
theorem piece_45_5_integrable :
    IntervalIntegrable (fun t : ℝ => (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u)
      MeasureTheory.volume (9 / 2) 5 := by
  have hpos : ∀ t ∈ Set.uIcc (9 / 2) 5, (0 : ℝ) < t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (9 : ℝ) / 2 ≤ 5)] at ht
    linarith [ht.1]
  have hinv : ContinuousOn (fun t : ℝ => 1 / t) (Set.uIcc (9 / 2) 5) :=
    continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (hpos t ht))
  exact ContinuousOn.intervalIntegrable
    (hinv.mul (j_shift_continuousOn_Icc (by norm_num : (3 : ℝ) ≤ 9 / 2) (by norm_num)))

/-! ## `j_lower2`：把 `log` 的二次项也积进去

`padlog_lower_pos 2` 在 `v = w` 处给 `log w ≥ 2(u + u³/3)`，`u = (w−1)/(w+1)`。
在 `J(w) = ∫_2^w log(u−1)/u du` 里代入 `v = u−1`：
`J(w) ≥ ∫_2^w [(8/3)/u − 8/u² + 8/u³ − 16/(3u⁴)] du`，
后者的原函数是 `jSharpPrim u = (8/3)log u + 8/u − 4/u² + 16/(9u³)`，于是
`j_lower2 : J(w) ≥ (8/3)log(w/2) + 8/w − 4/w² + 16/(9w³) − 29/9`。 -/

/-- `j_lower2` 的原函数（用可微性最省事的规范形）。 -/
noncomputable def jSharpPrim (u : ℝ) : ℝ :=
  (8 / 3) * Real.log u + 8 * u⁻¹ + (-4 : ℝ) * (u ^ 2)⁻¹ + (16 / 9 : ℝ) * (u ^ 3)⁻¹

/-- `jSharpPrim` 的导数。 -/
theorem jSharpPrim_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt jSharpPrim ((8 / 3) / u - 8 / u ^ 2 + 8 / u ^ 3 - 16 / (3 * u ^ 4)) u := by
  have h1 := (Real.hasDerivAt_log (ne_of_gt hu)).const_mul (8 / 3)
  have h2 := (hasDerivAt_inv (ne_of_gt hu)).const_mul 8
  have h3 := ((hasDerivAt_pow 2 u).inv (pow_ne_zero 2 (ne_of_gt hu))).const_mul (-4)
  have h4 := ((hasDerivAt_pow 3 u).inv (pow_ne_zero 3 (ne_of_gt hu))).const_mul (16 / 9)
  have hs := ((h1.add h2).add h3).add h4
  convert hs using 1
  · funext y
    simp only [jSharpPrim, Pi.add_apply, Pi.inv_apply]
  · field_simp <;> norm_num <;> ring

/-- `u ↦ log(u−1)/u` 在 `[2,w]` 上连续。 -/
theorem log_shift_div_continuousOn {w : ℝ} (hw : 2 ≤ w) :
    ContinuousOn (fun u : ℝ => Real.log (u - 1) / u) (Set.uIcc (2 : ℝ) w) := by
  have hge : ∀ u ∈ Set.uIcc (2 : ℝ) w, (2 : ℝ) ≤ u := by
    intro u hu
    rw [Set.uIcc_of_le hw] at hu
    exact hu.1
  refine (Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const) ?_).div
    continuousOn_id ?_
  · intro u hu
    have h := hge u hu
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hc0
    have hc1 : u - 1 = 0 := hc0
    linarith
  · intro u hu
    have h := hge u hu
    exact ne_of_gt (by linarith : (0 : ℝ) < u)

/-- `jSharpPrim` 的导数在 `[2,w]` 上连续。 -/
theorem jSharpPrim_continuousOn {w : ℝ} (hw : 2 ≤ w) :
    ContinuousOn (fun u : ℝ => (8 / 3) / u - 8 / u ^ 2 + 8 / u ^ 3 - 16 / (3 * u ^ 4))
      (Set.uIcc (2 : ℝ) w) := by
  have hge : ∀ u ∈ Set.uIcc (2 : ℝ) w, (2 : ℝ) ≤ u := by
    intro u hu
    rw [Set.uIcc_of_le hw] at hu
    exact hu.1
  have hnz : ∀ u ∈ Set.uIcc (2 : ℝ) w, u ≠ 0 := fun u hu => by
    have h := hge u hu
    linarith
  have hA : ContinuousOn (fun u : ℝ => (8 / 3) / u) (Set.uIcc (2 : ℝ) w) :=
    continuousOn_const.div continuousOn_id hnz
  have hB : ContinuousOn (fun u : ℝ => 8 / u ^ 2) (Set.uIcc (2 : ℝ) w) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun u hu => pow_ne_zero 2 (hnz u hu))
  have hC : ContinuousOn (fun u : ℝ => 8 / u ^ 3) (Set.uIcc (2 : ℝ) w) :=
    continuousOn_const.div (continuousOn_id.pow 3) (fun u hu => pow_ne_zero 3 (hnz u hu))
  have hD : ContinuousOn (fun u : ℝ => 16 / (3 * u ^ 4)) (Set.uIcc (2 : ℝ) w) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 4))
      (fun u hu => by
        have h := hnz u hu
        exact mul_ne_zero (show (3 : ℝ) ≠ 0 by norm_num) (pow_ne_zero 4 h))
  exact ((hA.sub hB).add hC).sub hD

/-- `J` 的二阶下界（`j_lower2`）。 -/
theorem j_lower2 (w : ℝ) (hw : 2 ≤ w) :
    (8 / 3) * Real.log (w / 2) + 8 / w - 4 / w ^ 2 + 16 / (9 * w ^ 3) - 29 / 9 ≤
      ∫ u in (2 : ℝ)..w, Real.log (u - 1) / u := by
  have hw0 : (0 : ℝ) < w := by linarith
  have hpt : ∀ u ∈ Set.Ioo (2 : ℝ) w,
      (8 / 3) / u - 8 / u ^ 2 + 8 / u ^ 3 - 16 / (3 * u ^ 4) ≤ Real.log (u - 1) / u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := by linarith [hu.1]
    have hv : (1 : ℝ) ≤ u - 1 := by linarith [hu.1]
    have hpad := padlog_lower_pos 2 (v := u - 1) hv
    have hpad' :
        2 * ((u - 1 - 1) / (u - 1 + 1) + ((u - 1 - 1) / (u - 1 + 1)) ^ 3 / 3) ≤
          Real.log (u - 1) := by
      have hpad2 := hpad
      norm_num [Finset.sum_range_succ] at hpad2
      simpa using hpad2
    have hdiv := div_le_div_of_nonneg_right hpad' (le_of_lt hu0)
    have hid :
        2 * ((u - 1 - 1) / (u - 1 + 1) + ((u - 1 - 1) / (u - 1 + 1)) ^ 3 / 3) / u =
          (8 / 3) / u - 8 / u ^ 2 + 8 / u ^ 3 - 16 / (3 * u ^ 4) := by
      field_simp [ne_of_gt hu0]
      ring
    rw [hid] at hdiv
    exact hdiv
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume) hw
    (jSharpPrim_continuousOn hw).intervalIntegrable
    (log_shift_div_continuousOn hw).intervalIntegrable
    (fun u hu => hpt u hu)
  have hderiv : ∀ u ∈ Set.uIcc (2 : ℝ) w,
      HasDerivAt jSharpPrim ((8 / 3) / u - 8 / u ^ 2 + 8 / u ^ 3 - 16 / (3 * u ^ 4)) u := by
    intro u hu
    rw [Set.uIcc_of_le hw] at hu
    exact jSharpPrim_hasDerivAt (by linarith [hu.1] : (0 : ℝ) < u)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (jSharpPrim_continuousOn hw).intervalIntegrable
  rw [hFTC] at hmono
  have hval : jSharpPrim w - jSharpPrim 2 =
      (8 / 3) * Real.log (w / 2) + 8 / w - 4 / w ^ 2 + 16 / (9 * w ^ 3) - 29 / 9 := by
    have hl : Real.log (w / 2) = Real.log w - Real.log 2 :=
      Real.log_div (ne_of_gt hw0) (by norm_num : (2 : ℝ) ≠ 0)
    rw [hl]
    simp only [jSharpPrim]
    field_simp [ne_of_gt hw0]
    ring
  linarith [hmono, hval]

/-! ## `j_lower3`：把 `log` 的三次项也积进去（工具件）

`padlog_lower_pos 3` 在 `v = w` 处给 `log w ≥ 2(u + u³/3 + u⁵/5)`，`u = (w−1)/(w+1)`。
在 `J(w) = ∫_2^w log(u−1)/u du` 里代入 `v = u−1`，被积函数的下界是

`(46/15)/u − 12/u² + 24/u³ − 112/(3u⁴) + 32/u⁵ − 64/(5u⁶)`，

原函数 `jSharpPrim3 u = (46/15)log u + 12/u − 12/u² + 112/(9u³) − 8/u⁴ + 64/(25u⁵)`，
于是

`j_lower3 : J(w) ≥ (46/15)log(w/2) + 12/w − 12/w² + 112/(9w³) − 8/w⁴ + 64/(25w⁵) − 1861/450`。

数值（Python 双方法，`scipy.quad` + 20 万点 Simpson，差 < 1e-14）：
`∫_3^4 ≥ 0.0148855951`、`∫_4^5 ≥ 0.0598559215`、合计 `≥ 0.0747415167`；
把本件接进分段证书可把 `f₁(6)` 抬到约 `0.2806965`，但 `0.2806` 已由 `j_lower2`
的 `inter_35_lower` 达到，故此处只登记工具件、不重证分段。 -/

/-- `j_lower3` 的原函数。 -/
noncomputable def jSharpPrim3 (u : ℝ) : ℝ :=
  (46 / 15) * Real.log u + 12 * u⁻¹ + (-12 : ℝ) * (u ^ 2)⁻¹ + (112 / 9 : ℝ) * (u ^ 3)⁻¹ +
    (-8 : ℝ) * (u ^ 4)⁻¹ + (64 / 25 : ℝ) * (u ^ 5)⁻¹

/-- `jSharpPrim3` 的导数。 -/
theorem jSharpPrim3_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt jSharpPrim3
      ((46 / 15) / u - 12 / u ^ 2 + 24 / u ^ 3 - 112 / (3 * u ^ 4) + 32 / u ^ 5 -
        64 / (5 * u ^ 6)) u := by
  have h1 := (Real.hasDerivAt_log (ne_of_gt hu)).const_mul (46 / 15)
  have h2 := (hasDerivAt_inv (ne_of_gt hu)).const_mul 12
  have h3 := ((hasDerivAt_pow 2 u).inv (pow_ne_zero 2 (ne_of_gt hu))).const_mul (-12)
  have h4 := ((hasDerivAt_pow 3 u).inv (pow_ne_zero 3 (ne_of_gt hu))).const_mul (112 / 9)
  have h5 := ((hasDerivAt_pow 4 u).inv (pow_ne_zero 4 (ne_of_gt hu))).const_mul (-8)
  have h6 := ((hasDerivAt_pow 5 u).inv (pow_ne_zero 5 (ne_of_gt hu))).const_mul (64 / 25)
  have hs := (((((h1.add h2).add h3).add h4).add h5).add h6)
  convert hs using 1
  · funext y
    simp only [jSharpPrim3, Pi.add_apply, Pi.inv_apply]
  · field_simp <;> norm_num <;> ring

/-- `jSharpPrim3` 的导数在 `[2,w]` 上连续。 -/
theorem jSharpPrim3_continuousOn {w : ℝ} (hw : 2 ≤ w) :
    ContinuousOn
      (fun u : ℝ => (46 / 15) / u - 12 / u ^ 2 + 24 / u ^ 3 - 112 / (3 * u ^ 4) +
        32 / u ^ 5 - 64 / (5 * u ^ 6))
      (Set.uIcc (2 : ℝ) w) := by
  have hge : ∀ u ∈ Set.uIcc (2 : ℝ) w, (2 : ℝ) ≤ u := by
    intro u hu
    rw [Set.uIcc_of_le hw] at hu
    exact hu.1
  have hnz : ∀ u ∈ Set.uIcc (2 : ℝ) w, u ≠ 0 := fun u hu => by
    have h := hge u hu
    linarith
  have hA : ContinuousOn (fun u : ℝ => (46 / 15) / u) (Set.uIcc (2 : ℝ) w) :=
    continuousOn_const.div continuousOn_id hnz
  have hB : ContinuousOn (fun u : ℝ => 12 / u ^ 2) (Set.uIcc (2 : ℝ) w) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun u hu => pow_ne_zero 2 (hnz u hu))
  have hC : ContinuousOn (fun u : ℝ => 24 / u ^ 3) (Set.uIcc (2 : ℝ) w) :=
    continuousOn_const.div (continuousOn_id.pow 3) (fun u hu => pow_ne_zero 3 (hnz u hu))
  have hD : ContinuousOn (fun u : ℝ => 112 / (3 * u ^ 4)) (Set.uIcc (2 : ℝ) w) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 4))
      (fun u hu => by
        have h := hnz u hu
        exact mul_ne_zero (show (3 : ℝ) ≠ 0 by norm_num) (pow_ne_zero 4 h))
  have hE : ContinuousOn (fun u : ℝ => 32 / u ^ 5) (Set.uIcc (2 : ℝ) w) :=
    continuousOn_const.div (continuousOn_id.pow 5) (fun u hu => pow_ne_zero 5 (hnz u hu))
  have hF : ContinuousOn (fun u : ℝ => 64 / (5 * u ^ 6)) (Set.uIcc (2 : ℝ) w) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 6))
      (fun u hu => by
        have h := hnz u hu
        exact mul_ne_zero (show (5 : ℝ) ≠ 0 by norm_num) (pow_ne_zero 6 h))
  exact (((((hA.sub hB).add hC).sub hD).add hE).sub hF)

/-- `J` 的三阶下界（`j_lower3`）。 -/
theorem j_lower3 (w : ℝ) (hw : 2 ≤ w) :
    (46 / 15) * Real.log (w / 2) + 12 / w - 12 / w ^ 2 + 112 / (9 * w ^ 3) - 8 / w ^ 4 +
        64 / (25 * w ^ 5) - 1861 / 450 ≤
      ∫ u in (2 : ℝ)..w, Real.log (u - 1) / u := by
  have hw0 : (0 : ℝ) < w := by linarith
  have hpt : ∀ u ∈ Set.Ioo (2 : ℝ) w,
      (46 / 15) / u - 12 / u ^ 2 + 24 / u ^ 3 - 112 / (3 * u ^ 4) + 32 / u ^ 5 -
        64 / (5 * u ^ 6) ≤ Real.log (u - 1) / u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := by linarith [hu.1]
    have hv : (1 : ℝ) ≤ u - 1 := by linarith [hu.1]
    have hpad := padlog_lower_pos 3 (v := u - 1) hv
    have hpad' :
        2 * ((u - 1 - 1) / (u - 1 + 1) + ((u - 1 - 1) / (u - 1 + 1)) ^ 3 / 3 +
          ((u - 1 - 1) / (u - 1 + 1)) ^ 5 / 5) ≤ Real.log (u - 1) := by
      have hpad2 := hpad
      norm_num [Finset.sum_range_succ] at hpad2
      simpa using hpad2
    have hdiv := div_le_div_of_nonneg_right hpad' (le_of_lt hu0)
    have hid :
        2 * ((u - 1 - 1) / (u - 1 + 1) + ((u - 1 - 1) / (u - 1 + 1)) ^ 3 / 3 +
          ((u - 1 - 1) / (u - 1 + 1)) ^ 5 / 5) / u =
          (46 / 15) / u - 12 / u ^ 2 + 24 / u ^ 3 - 112 / (3 * u ^ 4) + 32 / u ^ 5 -
            64 / (5 * u ^ 6) := by
      field_simp [ne_of_gt hu0]
      ring
    rw [hid] at hdiv
    exact hdiv
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume) hw
    (jSharpPrim3_continuousOn hw).intervalIntegrable
    (log_shift_div_continuousOn hw).intervalIntegrable
    (fun u hu => hpt u hu)
  have hderiv : ∀ u ∈ Set.uIcc (2 : ℝ) w,
      HasDerivAt jSharpPrim3
        ((46 / 15) / u - 12 / u ^ 2 + 24 / u ^ 3 - 112 / (3 * u ^ 4) + 32 / u ^ 5 -
          64 / (5 * u ^ 6)) u := by
    intro u hu
    rw [Set.uIcc_of_le hw] at hu
    exact jSharpPrim3_hasDerivAt (by linarith [hu.1] : (0 : ℝ) < u)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (jSharpPrim3_continuousOn hw).intervalIntegrable
  rw [hFTC] at hmono
  have hval : jSharpPrim3 w - jSharpPrim3 2 =
      (46 / 15) * Real.log (w / 2) + 12 / w - 12 / w ^ 2 + 112 / (9 * w ^ 3) - 8 / w ^ 4 +
        64 / (25 * w ^ 5) - 1861 / 450 := by
    have hl : Real.log (w / 2) = Real.log w - Real.log 2 :=
      Real.log_div (ne_of_gt hw0) (by norm_num : (2 : ℝ) ≠ 0)
    rw [hl]
    simp only [jSharpPrim3]
    field_simp [ne_of_gt hw0]
    ring
  linarith [hmono, hval]

/-- `log (4/3) ≤ 0.2876821`（`padlog_upper_pos 8`，比值 `1/7`）。 -/
theorem log_four_thirds_lt : Real.log ((4 : ℝ) / 3) ≤ (0.2876821 : ℝ) := by
  have h := padlog_upper_pos 8 (v := (4 : ℝ) / 3) (by norm_num)
  have hnum :
      2 * (∑ k ∈ Finset.range 8,
          (((4 : ℝ) / 3 - 1) / ((4 : ℝ) / 3 + 1)) ^ (2 * k + 1) / (2 * k + 1)) +
        2 * ((((4 : ℝ) / 3 - 1) / ((4 : ℝ) / 3 + 1)) ^ (2 * 8 + 1)) /
          ((((2 * 8 + 1 : ℕ)) : ℝ) * (1 - (((4 : ℝ) / 3 - 1) / ((4 : ℝ) / 3 + 1)) ^ 2)) ≤
        (0.2876821 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- `log (4/3) ≥ 0.2876820`（`padlog_lower_pos 8`）。 -/
theorem log_four_thirds_gt : (0.2876820 : ℝ) ≤ Real.log ((4 : ℝ) / 3) := by
  have h := padlog_lower_pos 8 (v := (4 : ℝ) / 3) (by norm_num)
  have hnum :
      (0.2876820 : ℝ) ≤
        2 * (∑ k ∈ Finset.range 8,
          (((4 : ℝ) / 3 - 1) / ((4 : ℝ) / 3 + 1)) ^ (2 * k + 1) / (2 * k + 1)) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- `log (3/2) ≥ 0.4054650`（`padlog_lower_pos 8`，比值 `1/5`）。 -/
theorem log_three_halves_gt : (0.4054650 : ℝ) ≤ Real.log ((3 : ℝ) / 2) := by
  have h := padlog_lower_pos 8 (v := (3 : ℝ) / 2) (by norm_num)
  have hnum :
      (0.4054650 : ℝ) ≤
        2 * (∑ k ∈ Finset.range 8,
          (((3 : ℝ) / 2 - 1) / ((3 : ℝ) / 2 + 1)) ^ (2 * k + 1) / (2 * k + 1)) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- `log (5/4) ≥ 0.2231435`（`padlog_lower_pos 8`，比值 `1/9`）。 -/
theorem log_five_fourths_gt : (0.2231435 : ℝ) ≤ Real.log ((5 : ℝ) / 4) := by
  have h := padlog_lower_pos 8 (v := (5 : ℝ) / 4) (by norm_num)
  have hnum :
      (0.2231435 : ℝ) ≤
        2 * (∑ k ∈ Finset.range 8,
          (((5 : ℝ) / 4 - 1) / ((5 : ℝ) / 4 + 1)) ^ (2 * k + 1) / (2 * k + 1)) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- `log (5/4) ≤ 0.2231436`（`padlog_upper_pos 8`）。 -/
theorem log_five_fourths_lt : Real.log ((5 : ℝ) / 4) ≤ (0.2231436 : ℝ) := by
  have h := padlog_upper_pos 8 (v := (5 : ℝ) / 4) (by norm_num)
  have hnum :
      2 * (∑ k ∈ Finset.range 8,
          (((5 : ℝ) / 4 - 1) / ((5 : ℝ) / 4 + 1)) ^ (2 * k + 1) / (2 * k + 1)) +
        2 * ((((5 : ℝ) / 4 - 1) / ((5 : ℝ) / 4 + 1)) ^ (2 * 8 + 1)) /
          ((((2 * 8 + 1 : ℕ)) : ℝ) * (1 - (((5 : ℝ) / 4 - 1) / ((5 : ℝ) / 4 + 1)) ^ 2)) ≤
        (0.2231436 : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- `log (7/6) ≥ 0.1541506`（`padlog_lower_pos 8`，比值 `1/13`）。 -/
theorem log_seven_sixths_gt : (0.1541506 : ℝ) ≤ Real.log ((7 : ℝ) / 6) := by
  have h := padlog_lower_pos 8 (v := (7 : ℝ) / 6) (by norm_num)
  have hnum :
      (0.1541506 : ℝ) ≤
        2 * (∑ k ∈ Finset.range 8,
          (((7 : ℝ) / 6 - 1) / ((7 : ℝ) / 6 + 1)) ^ (2 * k + 1) / (2 * k + 1)) := by
    norm_num [Finset.sum_range_succ]
  linarith

/-- 段 `[3,4]`：`n = 2` 有理下界被积函数的逐点估计（`c = 2`，`Kc = 0`）。 -/
theorem seg34_pointwise {t : ℝ} (ht : t ∈ Set.Ioo (3 : ℝ) 4) :
    (1 / t) * ((8 / 3) * (2 * (((t - 3) / (t + 1)) + ((t - 3) / (t + 1)) ^ 3 / 3)) +
        8 / (t - 1) - 4 / (t - 1) ^ 2 + 16 / (9 * (t - 1) ^ 3) - 29 / 9) ≤
      (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
  have ht3 : (3 : ℝ) ≤ t := le_of_lt ht.1
  have ht0 : (0 : ℝ) < t := by linarith
  have hw : (2 : ℝ) ≤ t - 1 := by linarith
  have hj := j_lower2 (t - 1) hw
  have hv : (1 : ℝ) ≤ (t - 1) / 2 := by linarith
  have hp := padlog_lower_pos 2 (v := (t - 1) / 2) hv
  have hp' :
      2 * (((t - 1) / 2 - 1) / ((t - 1) / 2 + 1) +
          (((t - 1) / 2 - 1) / ((t - 1) / 2 + 1)) ^ 3 / 3) ≤ Real.log ((t - 1) / 2) := by
    have hp2 := hp
    norm_num [Finset.sum_range_succ] at hp2
    simpa using hp2
  have hident : ((t - 1) / 2 - 1) / ((t - 1) / 2 + 1) = (t - 3) / (t + 1) := by
    field_simp
    ring
  have hmain :
      (8 / 3) * (2 * ((t - 3) / (t + 1) + ((t - 3) / (t + 1)) ^ 3 / 3)) + 8 / (t - 1) -
          4 / (t - 1) ^ 2 + 16 / (9 * (t - 1) ^ 3) - 29 / 9 ≤
        ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
    have h1 : (8 / 3) * (2 * ((t - 3) / (t + 1) + ((t - 3) / (t + 1)) ^ 3 / 3)) ≤
        (8 / 3) * Real.log ((t - 1) / 2) := by
      rw [← hident]
      exact mul_le_mul_of_nonneg_left hp' (by norm_num)
    linarith [hj, h1]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

/-- 段 `[3,4]` 的有理下界（`α` 展开后的规范形）。 -/
theorem seg34_G_eq {t : ℝ} (ht0 : 0 < t) (h1 : t - 1 ≠ 0) (h2 : t + 1 ≠ 0) :
    (1 / t) * ((8 / 3) * (2 * (((t - 3) / (t + 1)) + ((t - 3) / (t + 1)) ^ 3 / 3)) +
        8 / (t - 1) - 4 / (t - 1) ^ 2 + 16 / (9 * (t - 1) ^ 3) - 29 / 9) =
      ((-81 : ℝ) / t + (124 : ℝ) / 9 / (t - 1) + (640 : ℝ) / 9 / (t + 1) +
        (-52 : ℝ) / 9 / (t - 1) ^ 2 + (16 : ℝ) / 9 / (t - 1) ^ 3 +
        (256 : ℝ) / 9 / (t + 1) ^ 2 + (1024 : ℝ) / 9 / (t + 1) ^ 3) := by
  field_simp [ne_of_gt ht0, h1, h2]
  ring

/-- 段 `[3,4]` 的有理下界函数在 `[3,4]` 上连续。 -/
theorem seg34_continuousOn :
    ContinuousOn
      (fun t : ℝ => (-81 : ℝ) / t + (124 : ℝ) / 9 / (t - 1) + (640 : ℝ) / 9 / (t + 1) +
        (-52 : ℝ) / 9 / (t - 1) ^ 2 + (16 : ℝ) / 9 / (t - 1) ^ 3 +
        (256 : ℝ) / 9 / (t + 1) ^ 2 + (1024 : ℝ) / 9 / (t + 1) ^ 3)
      (Set.uIcc (3 : ℝ) 4) := by
  have hpos : ∀ t ∈ Set.uIcc (3 : ℝ) 4, (0 : ℝ) < t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at ht
    linarith [ht.1]
  have hpos1 : ∀ t ∈ Set.uIcc (3 : ℝ) 4, (0 : ℝ) < t - 1 := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at ht
    linarith [ht.1]
  have hpos2 : ∀ t ∈ Set.uIcc (3 : ℝ) 4, (0 : ℝ) < t + 1 := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at ht
    linarith [ht.1]
  have hA : ContinuousOn (fun t : ℝ => (-81 : ℝ) / t) (Set.uIcc (3 : ℝ) 4) :=
    continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (hpos t ht))
  have hB : ContinuousOn (fun t : ℝ => (124 : ℝ) / 9 / (t - 1)) (Set.uIcc (3 : ℝ) 4) :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun t ht => ne_of_gt (hpos1 t ht))
  have hC : ContinuousOn (fun t : ℝ => (640 : ℝ) / 9 / (t + 1)) (Set.uIcc (3 : ℝ) 4) :=
    continuousOn_const.div (continuousOn_id.add continuousOn_const)
      (fun t ht => ne_of_gt (hpos2 t ht))
  have hD : ContinuousOn (fun t : ℝ => (-52 : ℝ) / 9 / (t - 1) ^ 2) (Set.uIcc (3 : ℝ) 4) :=
    continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun t ht => pow_ne_zero 2 (ne_of_gt (hpos1 t ht)))
  have hE : ContinuousOn (fun t : ℝ => (16 : ℝ) / 9 / (t - 1) ^ 3) (Set.uIcc (3 : ℝ) 4) :=
    continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 3)
      (fun t ht => pow_ne_zero 3 (ne_of_gt (hpos1 t ht)))
  have hF : ContinuousOn (fun t : ℝ => (256 : ℝ) / 9 / (t + 1) ^ 2) (Set.uIcc (3 : ℝ) 4) :=
    continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
      (fun t ht => pow_ne_zero 2 (ne_of_gt (hpos2 t ht)))
  have hG : ContinuousOn (fun t : ℝ => (1024 : ℝ) / 9 / (t + 1) ^ 3) (Set.uIcc (3 : ℝ) 4) :=
    continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 3)
      (fun t ht => pow_ne_zero 3 (ne_of_gt (hpos2 t ht)))
  exact ((((((hA.add hB).add hC).add hD).add hE).add hF).add hG)

/-- 段 `[3,4]` 有理下界函数可积。 -/
theorem seg34_integrable :
    IntervalIntegrable
      (fun t : ℝ => (-81 : ℝ) / t + (124 : ℝ) / 9 / (t - 1) + (640 : ℝ) / 9 / (t + 1) +
        (-52 : ℝ) / 9 / (t - 1) ^ 2 + (16 : ℝ) / 9 / (t - 1) ^ 3 +
        (256 : ℝ) / 9 / (t + 1) ^ 2 + (1024 : ℝ) / 9 / (t + 1) ^ 3)
      MeasureTheory.volume 3 4 :=
  seg34_continuousOn.intervalIntegrable

/-- 段 `[3,4]` 的原函数（`j_lower2` 有理下界积分后的闭式）。 -/
noncomputable def seg34Prim (t : ℝ) : ℝ :=
  (-81) * Real.log t + (124 / 9) * Real.log (t - 1) + (640 / 9) * Real.log (t + 1) +
    (52 / 9) * (t - 1)⁻¹ - (8 / 9) * ((t - 1) ^ 2)⁻¹ - (256 / 9) * (t + 1)⁻¹ -
    (512 / 9) * ((t + 1) ^ 2)⁻¹

/-- `seg34Prim` 的导数。 -/
theorem seg34Prim_hasDerivAt {t : ℝ} (ht : 0 < t) (h1 : t - 1 ≠ 0) (h2 : t + 1 ≠ 0) :
    HasDerivAt seg34Prim
      ((-81 : ℝ) / t + (124 : ℝ) / 9 / (t - 1) + (640 : ℝ) / 9 / (t + 1) +
        (-52 : ℝ) / 9 / (t - 1) ^ 2 + (16 : ℝ) / 9 / (t - 1) ^ 3 +
        (256 : ℝ) / 9 / (t + 1) ^ 2 + (1024 : ℝ) / 9 / (t + 1) ^ 3) t := by
  have ha := (Real.hasDerivAt_log (ne_of_gt ht)).const_mul (-81)
  have hb := (((hasDerivAt_id t).sub_const 1).log h1).const_mul (124 / 9)
  have hc := (((hasDerivAt_id t).add_const 1).log h2).const_mul (640 / 9)
  have hg := (((hasDerivAt_id t).sub_const 1).inv h1).const_mul (52 / 9)
  have hd := ((((hasDerivAt_id t).sub_const 1).pow 2).inv (pow_ne_zero 2 h1)).const_mul (-(8 / 9))
  have he := (((hasDerivAt_id t).add_const 1).inv h2).const_mul (-(256 / 9))
  have hf := ((((hasDerivAt_id t).add_const 1).pow 2).inv (pow_ne_zero 2 h2)).const_mul (-(512 / 9))
  have hs := ((((((ha.add hb).add hc).add hg).add hd).add he).add hf)
  convert hs using 1
  · funext y
    simp only [seg34Prim, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, Pi.mul_apply, Pi.pow_apply, id]
    ring_nf
  · field_simp [ne_of_gt ht, h1, h2]
    norm_num
    ring

/-- 段 `[3,4]` 有理下界函数的积分值。 -/
theorem seg34_integral_eq :
    (∫ t in (3 : ℝ)..4,
        ((-81 : ℝ) / t + (124 : ℝ) / 9 / (t - 1) + (640 : ℝ) / 9 / (t + 1) +
          (-52 : ℝ) / 9 / (t - 1) ^ 2 + (16 : ℝ) / 9 / (t - 1) ^ 3 +
          (256 : ℝ) / 9 / (t + 1) ^ 2 + (1024 : ℝ) / 9 / (t + 1) ^ 3)) =
      ((-81) * Real.log 4 + (124 / 9) * Real.log (4 - 1) + (640 / 9) * Real.log (4 + 1) +
          (52 / 9) * (4 - 1)⁻¹ - (8 / 9) * ((4 - 1) ^ 2)⁻¹ - (256 / 9) * (4 + 1)⁻¹ -
          (512 / 9) * ((4 + 1) ^ 2)⁻¹) -
        ((-81) * Real.log 3 + (124 / 9) * Real.log (3 - 1) + (640 / 9) * Real.log (3 + 1) +
          (52 / 9) * (3 - 1)⁻¹ - (8 / 9) * ((3 - 1) ^ 2)⁻¹ - (256 / 9) * (3 + 1)⁻¹ -
          (512 / 9) * ((3 + 1) ^ 2)⁻¹) := by
  have hderiv : ∀ t ∈ Set.uIcc (3 : ℝ) 4, HasDerivAt seg34Prim
      ((-81 : ℝ) / t + (124 : ℝ) / 9 / (t - 1) + (640 : ℝ) / 9 / (t + 1) +
        (-52 : ℝ) / 9 / (t - 1) ^ 2 + (16 : ℝ) / 9 / (t - 1) ^ 3 +
        (256 : ℝ) / 9 / (t + 1) ^ 2 + (1024 : ℝ) / 9 / (t + 1) ^ 3) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at ht
    exact seg34Prim_hasDerivAt (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.1])
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv seg34_integrable
  rw [h]
  simp only [seg34Prim]
  try norm_num

/-- 段 `[3,4]`：`∫_3^4 J(t−1)/t dt ≥ 0.01485`（真值 0.0148622）。 -/
theorem seg34_lower :
    (0.01485 : ℝ) ≤ ∫ t in (3 : ℝ)..4, (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume)
    (by norm_num : (3 : ℝ) ≤ 4) seg34_continuousOn.intervalIntegrable piece_integrable
    (fun t ht => by
      rw [← seg34_G_eq (by linarith [ht.1] : (0 : ℝ) < t)
        (by linarith [ht.1] : t - 1 ≠ 0) (by linarith [ht.1] : t + 1 ≠ 0)]
      exact seg34_pointwise ht)
  have e1 : Real.log 4 - Real.log 3 = Real.log ((4 : ℝ) / 3) := by
    rw [← Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
  have e2 : Real.log 3 - Real.log 2 = Real.log ((3 : ℝ) / 2) := by
    rw [← Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  have e3 : Real.log 5 - Real.log 4 = Real.log ((5 : ℝ) / 4) := by
    rw [← Real.log_div (by norm_num : (5 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)]
  have hR : ((52 / 9) * (4 - 1)⁻¹ - (8 / 9) * ((4 - 1) ^ 2)⁻¹ - (256 / 9) * (4 + 1)⁻¹ -
        (512 / 9) * ((4 + 1) ^ 2)⁻¹ : ℝ) -
      ((52 / 9) * (3 - 1)⁻¹ - (8 / 9) * ((3 - 1) ^ 2)⁻¹ - (256 / 9) * (3 + 1)⁻¹ -
        (512 / 9) * ((3 + 1) ^ 2)⁻¹) = 3772 / 2025 := by
    norm_num
  have hA : (-81 : ℝ) * Real.log ((4 : ℝ) / 3) ≥ (-81) * (0.2876821 : ℝ) := by
    have hneg : (-81 : ℝ) < 0 := by norm_num
    have h := mul_le_mul_of_nonpos_left log_four_thirds_lt (le_of_lt hneg)
    linarith
  have hB : (124 / 9 : ℝ) * Real.log ((3 : ℝ) / 2) ≥ (124 / 9) * (0.4054650 : ℝ) :=
    mul_le_mul_of_nonneg_left log_three_halves_gt (by norm_num)
  have hC : (640 / 9 : ℝ) * Real.log ((5 : ℝ) / 4) ≥ (640 / 9) * (0.2231435 : ℝ) :=
    mul_le_mul_of_nonneg_left log_five_fourths_gt (by norm_num)
  rw [seg34_integral_eq] at hmono
  linarith [hmono, e1, e2, e3, hR, hA, hB, hC]

/-! ## 段 `[4,5]`（`c = 3`，`Kc = log(3/2) ≥ 0.4054650`） -/

/-- 段 `[4,5]`：`n = 2` 的有理下界被积函数的逐点估计。 -/
theorem seg45_pointwise {t : ℝ} (ht : t ∈ Set.Ioo (4 : ℝ) 5) :
    (1 / t) * ((8 / 3) * (2 * (((t - 4) / (t + 2)) + ((t - 4) / (t + 2)) ^ 3 / 3) +
          (4054650 : ℝ) / 10000000) +
        8 / (t - 1) - 4 / (t - 1) ^ 2 + 16 / (9 * (t - 1) ^ 3) - 29 / 9) ≤
      (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
  have ht4 : (4 : ℝ) ≤ t := le_of_lt ht.1
  have ht0 : (0 : ℝ) < t := by linarith
  have hw : (2 : ℝ) ≤ t - 1 := by linarith
  have hj := j_lower2 (t - 1) hw
  have hv : (1 : ℝ) ≤ (t - 1) / 3 := by linarith
  have hp := padlog_lower_pos 2 (v := (t - 1) / 3) hv
  have hp' :
      2 * (((t - 1) / 3 - 1) / ((t - 1) / 3 + 1) +
          (((t - 1) / 3 - 1) / ((t - 1) / 3 + 1)) ^ 3 / 3) ≤ Real.log ((t - 1) / 3) := by
    have hp2 := hp
    norm_num [Finset.sum_range_succ] at hp2
    simpa using hp2
  have hident : ((t - 1) / 3 - 1) / ((t - 1) / 3 + 1) = (t - 4) / (t + 2) := by
    field_simp
    ring
  have hsplit : Real.log ((t - 1) / 2) = Real.log ((t - 1) / 3) + Real.log ((3 : ℝ) / 2) := by
    have h1 : ((t - 1) / 3) * (3 / 2) = (t - 1) / 2 := by ring
    rw [← h1, Real.log_mul (by linarith : (t - 1) / 3 ≠ 0) (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
  have hmain :
      (8 / 3) * (2 * ((t - 4) / (t + 2) + ((t - 4) / (t + 2)) ^ 3 / 3) +
          (4054650 : ℝ) / 10000000) +
          8 / (t - 1) - 4 / (t - 1) ^ 2 + 16 / (9 * (t - 1) ^ 3) - 29 / 9 ≤
        ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
    have h1 : (8 / 3) * (2 * ((t - 4) / (t + 2) + ((t - 4) / (t + 2)) ^ 3 / 3) +
        (4054650 : ℝ) / 10000000) ≤ (8 / 3) * Real.log ((t - 1) / 2) := by
      rw [← hident, hsplit]
      have h2 : (4054650 : ℝ) / 10000000 ≤ Real.log ((3 : ℝ) / 2) := by
        have h := log_three_halves_gt
        norm_num at h ⊢
        linarith
      linarith [hp']
    linarith [hj, h1]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

/-- 段 `[4,5]` 的有理下界（`α = -9181721/225000 = -377/9 + (8/3)·0.4054650`）。 -/
theorem seg45_G_eq {t : ℝ} (ht0 : 0 < t) (h1 : t - 1 ≠ 0) (h2 : t + 2 ≠ 0) :
    (1 / t) * ((8 / 3) * (2 * (((t - 4) / (t + 2)) + ((t - 4) / (t + 2)) ^ 3 / 3) +
          (4054650 : ℝ) / 10000000) +
        8 / (t - 1) - 4 / (t - 1) ^ 2 + 16 / (9 * (t - 1) ^ 3) - 29 / 9) =
      ((-9181721 : ℝ) / 225000 / t + (124 : ℝ) / 9 / (t - 1) + 32 / (t + 2) +
        (-52 : ℝ) / 9 / (t - 1) ^ 2 + (16 : ℝ) / 9 / (t - 1) ^ 3 + 192 / (t + 2) ^ 3) := by
  field_simp [ne_of_gt ht0, h1, h2]
  ring

/-- 段 `[4,5]` 的有理下界函数在 `[4,5]` 上连续。 -/
theorem seg45_continuousOn :
    ContinuousOn
      (fun t : ℝ => (-9181721 : ℝ) / 225000 / t + (124 : ℝ) / 9 / (t - 1) + 32 / (t + 2) +
        (-52 : ℝ) / 9 / (t - 1) ^ 2 + (16 : ℝ) / 9 / (t - 1) ^ 3 + 192 / (t + 2) ^ 3)
      (Set.uIcc (4 : ℝ) 5) := by
  have hpos : ∀ t ∈ Set.uIcc (4 : ℝ) 5, (0 : ℝ) < t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (4 : ℝ) ≤ 5)] at ht
    linarith [ht.1]
  have hpos1 : ∀ t ∈ Set.uIcc (4 : ℝ) 5, (0 : ℝ) < t - 1 := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (4 : ℝ) ≤ 5)] at ht
    linarith [ht.1]
  have hpos2 : ∀ t ∈ Set.uIcc (4 : ℝ) 5, (0 : ℝ) < t + 2 := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (4 : ℝ) ≤ 5)] at ht
    linarith [ht.1]
  have hA : ContinuousOn (fun t : ℝ => (-9181721 : ℝ) / 225000 / t) (Set.uIcc (4 : ℝ) 5) :=
    continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (hpos t ht))
  have hB : ContinuousOn (fun t : ℝ => (124 : ℝ) / 9 / (t - 1)) (Set.uIcc (4 : ℝ) 5) :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun t ht => ne_of_gt (hpos1 t ht))
  have hC : ContinuousOn (fun t : ℝ => 32 / (t + 2)) (Set.uIcc (4 : ℝ) 5) :=
    continuousOn_const.div (continuousOn_id.add continuousOn_const)
      (fun t ht => ne_of_gt (hpos2 t ht))
  have hD : ContinuousOn (fun t : ℝ => (-52 : ℝ) / 9 / (t - 1) ^ 2) (Set.uIcc (4 : ℝ) 5) :=
    continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      (fun t ht => pow_ne_zero 2 (ne_of_gt (hpos1 t ht)))
  have hE : ContinuousOn (fun t : ℝ => (16 : ℝ) / 9 / (t - 1) ^ 3) (Set.uIcc (4 : ℝ) 5) :=
    continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 3)
      (fun t ht => pow_ne_zero 3 (ne_of_gt (hpos1 t ht)))
  have hF : ContinuousOn (fun t : ℝ => 192 / (t + 2) ^ 3) (Set.uIcc (4 : ℝ) 5) :=
    continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 3)
      (fun t ht => pow_ne_zero 3 (ne_of_gt (hpos2 t ht)))
  exact (((((hA.add hB).add hC).add hD).add hE).add hF)

/-- 段 `[4,5]` 有理下界函数可积。 -/
theorem seg45_integrable :
    IntervalIntegrable
      (fun t : ℝ => (-9181721 : ℝ) / 225000 / t + (124 : ℝ) / 9 / (t - 1) + 32 / (t + 2) +
        (-52 : ℝ) / 9 / (t - 1) ^ 2 + (16 : ℝ) / 9 / (t - 1) ^ 3 + 192 / (t + 2) ^ 3)
      MeasureTheory.volume 4 5 :=
  seg45_continuousOn.intervalIntegrable

/-- `t ↦ J(t−1)/t` 在 `[4,5]` 上可积。 -/
theorem seg45_shift_integrable :
    IntervalIntegrable
      (fun t : ℝ => (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u)
      MeasureTheory.volume 4 5 := by
  have hpos : ∀ t ∈ Set.uIcc (4 : ℝ) 5, (0 : ℝ) < t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (4 : ℝ) ≤ 5)] at ht
    linarith [ht.1]
  have hinv : ContinuousOn (fun t : ℝ => 1 / t) (Set.uIcc (4 : ℝ) 5) :=
    continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (hpos t ht))
  exact ContinuousOn.intervalIntegrable
    (hinv.mul (j_shift_continuousOn_Icc (by norm_num : (3 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 5)))

/-- 段 `[4,5]` 的原函数。 -/
noncomputable def seg45Prim (t : ℝ) : ℝ :=
  (-9181721 / 225000 : ℝ) * Real.log t + (124 / 9) * Real.log (t - 1) + 32 * Real.log (t + 2) +
    (52 / 9) * (t - 1)⁻¹ - (8 / 9) * ((t - 1) ^ 2)⁻¹ - 96 * ((t + 2) ^ 2)⁻¹

/-- `seg45Prim` 的导数。 -/
theorem seg45Prim_hasDerivAt {t : ℝ} (ht : 3 ≤ t) :
    HasDerivAt seg45Prim
      ((-9181721 : ℝ) / 225000 / t + (124 : ℝ) / 9 / (t - 1) + 32 / (t + 2) +
        (-52 : ℝ) / 9 / (t - 1) ^ 2 + (16 : ℝ) / 9 / (t - 1) ^ 3 + 192 / (t + 2) ^ 3) t := by
  have ht0 : (0 : ℝ) < t := by linarith
  have h1 : t - 1 ≠ 0 := by linarith
  have h2 : t + 2 ≠ 0 := by linarith
  have ha := (Real.hasDerivAt_log (ne_of_gt ht0)).const_mul (-9181721 / 225000)
  have hb := (((hasDerivAt_id t).sub_const 1).log h1).const_mul (124 / 9)
  have hc := (((hasDerivAt_id t).add_const 2).log h2).const_mul (32 : ℝ)
  have hf := (((hasDerivAt_id t).sub_const 1).inv h1).const_mul (52 / 9)
  have hd := ((((hasDerivAt_id t).sub_const 1).pow 2).inv (pow_ne_zero 2 h1)).const_mul (-(8 / 9))
  have he := ((((hasDerivAt_id t).add_const 2).pow 2).inv (pow_ne_zero 2 h2)).const_mul (-(96 : ℝ))
  have hs := (((((ha.add hb).add hc).add hf).add hd).add he)
  convert hs using 1
  · funext y
    simp only [seg45Prim, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, Pi.mul_apply, Pi.pow_apply, id]
    ring_nf
  · field_simp [ne_of_gt ht0, h1, h2]
    norm_num
    ring

/-- 段 `[4,5]` 有理下界函数的积分值。 -/
theorem seg45_integral_eq :
    (∫ t in (4 : ℝ)..5,
        ((-9181721 : ℝ) / 225000 / t + (124 : ℝ) / 9 / (t - 1) + 32 / (t + 2) +
          (-52 : ℝ) / 9 / (t - 1) ^ 2 + (16 : ℝ) / 9 / (t - 1) ^ 3 + 192 / (t + 2) ^ 3)) =
      ((-9181721 / 225000 : ℝ) * Real.log 5 + (124 / 9) * Real.log (5 - 1) +
          32 * Real.log (5 + 2) + (52 / 9) * (5 - 1)⁻¹ - (8 / 9) * ((5 - 1) ^ 2)⁻¹ -
          96 * ((5 + 2) ^ 2)⁻¹) -
        ((-9181721 / 225000 : ℝ) * Real.log 4 + (124 / 9) * Real.log (4 - 1) +
          32 * Real.log (4 + 2) + (52 / 9) * (4 - 1)⁻¹ - (8 / 9) * ((4 - 1) ^ 2)⁻¹ -
          96 * ((4 + 2) ^ 2)⁻¹) := by
  have hderiv : ∀ t ∈ Set.uIcc (4 : ℝ) 5, HasDerivAt seg45Prim
      ((-9181721 : ℝ) / 225000 / t + (124 : ℝ) / 9 / (t - 1) + 32 / (t + 2) +
        (-52 : ℝ) / 9 / (t - 1) ^ 2 + (16 : ℝ) / 9 / (t - 1) ^ 3 + 192 / (t + 2) ^ 3) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (4 : ℝ) ≤ 5)] at ht
    exact seg45Prim_hasDerivAt (by linarith [ht.1])
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv seg45_integrable
  rw [h]
  simp only [seg45Prim]
  try norm_num

/-- 段 `[4,5]`：`∫_4^5 J(t−1)/t dt ≥ 0.059683`（真值 0.0598774）。 -/
theorem seg45_lower :
    (0.059683 : ℝ) ≤ ∫ t in (4 : ℝ)..5, (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume)
    (by norm_num : (4 : ℝ) ≤ 5) seg45_continuousOn.intervalIntegrable seg45_shift_integrable
    (fun t ht => by
      rw [← seg45_G_eq (by linarith [ht.1] : (0 : ℝ) < t)
        (by linarith [ht.1] : t - 1 ≠ 0) (by linarith [ht.1] : t + 2 ≠ 0)]
      exact seg45_pointwise ht)
  have e1 : Real.log 5 - Real.log 4 = Real.log ((5 : ℝ) / 4) := by
    rw [← Real.log_div (by norm_num : (5 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)]
  have e2 : Real.log 4 - Real.log 3 = Real.log ((4 : ℝ) / 3) := by
    rw [← Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
  have e3 : Real.log 7 - Real.log 6 = Real.log ((7 : ℝ) / 6) := by
    rw [← Real.log_div (by norm_num : (7 : ℝ) ≠ 0) (by norm_num : (6 : ℝ) ≠ 0)]
  have hR : ((52 / 9) * (5 - 1)⁻¹ - (8 / 9) * ((5 - 1) ^ 2)⁻¹ - 96 * ((5 + 2) ^ 2)⁻¹ : ℝ) -
      ((52 / 9) * (4 - 1)⁻¹ - (8 / 9) * ((4 - 1) ^ 2)⁻¹ - 96 * ((4 + 2) ^ 2)⁻¹) = 2137 / 7938 := by
    norm_num
  have hA : (-9181721 : ℝ) / 225000 * Real.log ((5 : ℝ) / 4) ≥
      (-9181721 : ℝ) / 225000 * (0.2231436 : ℝ) := by
    have hneg : (-9181721 : ℝ) / 225000 < 0 := by norm_num
    have h := mul_le_mul_of_nonpos_left log_five_fourths_lt (le_of_lt hneg)
    linarith
  have hB : (124 / 9 : ℝ) * Real.log ((4 : ℝ) / 3) ≥ (124 / 9) * (0.2876820 : ℝ) :=
    mul_le_mul_of_nonneg_left log_four_thirds_gt (by norm_num)
  have hC : (32 : ℝ) * Real.log ((7 : ℝ) / 6) ≥ 32 * (0.1541506 : ℝ) :=
    mul_le_mul_of_nonneg_left log_seven_sixths_gt (by norm_num)
  rw [seg45_integral_eq] at hmono
  linarith [hmono, e1, e2, e3, hR, hA, hB, hC]

/-! ## 两段合计与 `f₁(6) ≥ 0.2802` -/

/-- 两段合计：`∫_3^5 J(t−1)/t dt ≥ 0.07453`（真值 0.0747638）。 -/
theorem inter_35_lower :
    (0.07453 : ℝ) ≤
      ∫ t in (3 : ℝ)..5, (1 / t) * ∫ u in (2 : ℝ)..(t - 1), Real.log (u - 1) / u := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals piece_integrable seg45_shift_integrable
  linarith [hadd, seg34_lower, seg45_lower]

/-- `f₁(6) ≥ 0.2802`（对应 S₁ 常数 `2 e^{−γ}·(1149/100)·0.2802 = 12.878`）。 -/
theorem buchstabf_one_six_ge_2802 : (0.2802 : ℝ) ≤ buchstabf 1 6 := by
  have h := buchstabf_eq_on_4_6 (1 : ℝ) (by norm_num : (4 : ℝ) ≤ 6) (le_refl 6)
  have h6 : (6 : ℝ) - 1 = 5 := by norm_num
  simp only [h6] at h
  rw [h]
  have hI := inter_35_lower
  have hlog : (1.6094375 : ℝ) ≤ Real.log 5 := log_five_gt_pade
  nlinarith [hI, hlog]

/-- `f₁(6) ≥ 0.2806`（对应 S₁ 常数 `45.96 · 0.2806 = 12.89638`）。

这是把 `buchstabf_one_six_ge_2802` 抬一档的版本。关键观察：
`0.2806` 只要求 `∫_3^5 ≥ 6·0.2806 − log 5 = 0.0741621`，而现有的
`inter_35_lower`（`≥ 0.07453`，`j_lower2` 机器）已经超过它，余量 `≈ 3.7e-4`，
因此**不需要**新的 `j_lower3` 与重证分段即可直接闭环。 -/
theorem buchstabf_one_six_ge_2806 : (0.2806 : ℝ) ≤ buchstabf 1 6 := by
  have h := buchstabf_eq_on_4_6 (1 : ℝ) (by norm_num : (4 : ℝ) ≤ 6) (le_refl 6)
  have h6 : (6 : ℝ) - 1 = 5 := by norm_num
  simp only [h6] at h
  rw [h]
  have hI := inter_35_lower
  have hlog : (1.6094375 : ℝ) ≤ Real.log 5 := log_five_gt_pade
  nlinarith [hI, hlog]

end Li2026
