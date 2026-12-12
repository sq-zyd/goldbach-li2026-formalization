import Conjectures.Goldbach.Li2026.S3ExpansionCop
import Conjectures.Goldbach.Li2026.S3BoundExpr
import Conjectures.Goldbach.Li2026.BuchstabData
import Conjectures.Goldbach.Li2026PaperImpliesFrozen

/-!
# `S₃` 数值桥：两条未证输入 → `S₃ ≤ 10.436523 · C(N)N/(log N)²`

本文件把 `S3BoundExpr.lean` 的定义与 (15) 的展开接起来。`S₃` 的口径以
`S3ExpansionCop.lean` 的 `S3winC` 为准：窗口 `N^{1/11.49} ≤ p < N^{25/128}` 来自 `l31`（`main.tex:295`），
**不是** `S3ofC`，也**不是**无窗口的 `S3sumC`（`main.tex:394` 左端；
它的 `p ≥ N^{25/128}` 尾巴约 `N log log N / log N`，量级远大于 `N/(log N)²`，
故 B3 只对窗口版负责；见 `lab/notebook-weakchen.md` 第 29/38 步、`lab/B3-plan.md` §1.4）。

两个缺口作为**假设**（`lab/blockers.md` B3/B4），不是公理：

* `sieve_le_integral : S3winC N ≤ S3bound N D` —— (15) 的 Buchstab 展开 + Iwaniec
  线性筛 + Chen 双筛的切换式，属研究级输入（B3）；
* `integral_le : s3main D ≤ 10.436523 · e^{-γ}/2` —— `main.tex:400-404` 的二维/三维
  数值积分，`main.tex:407` 说 "by numerical calculations"（B4）。

`main.tex:575-577` 的最终合成是**十五项带权组合**

`4D ≥ (3S₁+S₂+S₈+S₉+S₁₀) − (2S₃+S₄+S₅+S₆+S₇+2S₁₁+S₁₂+S₁₃+S₁₄+S₁₅)`，

`S₃` 只是其中一项（系数 `2`，在减号里），常数 `7.8912` 由 `Assembly.lean` 的
`combination_value`/`lower_aggregate`/`upper_aggregate`/`assembly_four_D` 负责。
**单独**把 `S₃` 卡到 `10.436523` 并不给出 `1.9728` —— 见本文件末的
`s3_weight_exceeds_final_constant`。

关于常数口径：`10.436523` 是 `C(N)N/(log N)²` 的系数，`C(N) = C₂·∏(l-1)/(l-2)`；
`S3BoundExpr.S3bound` 用 `CN N = C₂·chenC N` 编码（早期版本漏了 `C₂`，把 `S3bound`
高估了 `1/C₂ ≈ 1.5146` 倍）。
-/

namespace Li2026

open scoped intervalIntegral

/-- (16) 的两条未证输入：筛法给出 `S3winC ≤ S3bound`（B3），数值积分给出
`s3main ≤ 10.436523·e^{-γ}/2`（B4）。二者都是**假设参数**，不是公理。 -/
structure S3Certificate (N : ℕ) (D : IwaniecSieveData) : Prop where
  /-- B3：Chen 双筛 + switching + Buchstab 展开给出的 (16) 左端比较。 -/
  sieve_le_integral : S3winC N ≤ S3bound N D
  /-- B4：`main.tex:400-404` 的数值积分上界（`k = 12.3`，`H = H_{1/2}`，`h = h_{1/2}`）。 -/
  integral_le : s3main D ≤ (10.436523 : ℝ) * Real.exp (-Real.eulerMascheroniConstant) / 2

/-- **主定理**：两条输入 ⇒ `S3winC N ≤ 10.436523 · theta N`，即 `main.tex:405` 的
`S₃ ≤ 10.436523 · C(N)N/(log N)²`（这里 `C(N) = CN N = C₂·∏(l-1)/(l-2)`，`theta N` 与
`Li2026PaperImpliesFrozen.lean:49` 的定义相同）。 -/
theorem s3_le_constant {N : ℕ} {D : IwaniecSieveData}
    (hcert : S3Certificate N D) (_hN : 1 ≤ N) :
    S3winC N ≤ (10.436523 : ℝ) * theta N := by
  have hg : (0 : ℝ) < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  have hM : (2 / Real.exp Real.eulerMascheroniConstant)
        * ((10.436523 : ℝ) * Real.exp (-Real.eulerMascheroniConstant) / 2)
      = (10.436523 : ℝ)
        * (Real.exp (-Real.eulerMascheroniConstant)
            * Real.exp (-Real.eulerMascheroniConstant)) := by
    rw [Real.exp_neg]
    field_simp
  have hprod : (0 : ℝ) ≤ chenC N := by
    unfold chenC
    refine Finset.prod_nonneg ?_
    intro l hl
    have hl2 : 2 < l := (Finset.mem_filter.mp hl).2
    have hlR : (2 : ℝ) < (l : ℝ) := by exact_mod_cast hl2
    exact div_nonneg (by linarith) (by linarith)
  have hC : (0 : ℝ) ≤ CN N := by
    unfold CN
    exact mul_nonneg ChenCore.twinConst_pos.le hprod
  have hc : (0 : ℝ) ≤ CN N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    exact div_nonneg (mul_nonneg hC hN0) (sq_nonneg _)
  have htheta : theta N = CN N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    unfold theta CN chenC
    ring
  rw [htheta]
  have hstep : S3winC N
      ≤ (10.436523 : ℝ)
        * (Real.exp (-Real.eulerMascheroniConstant)
            * Real.exp (-Real.eulerMascheroniConstant))
        * (CN N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    calc S3winC N ≤ S3bound N D := hcert.sieve_le_integral
      _ = ((2 / Real.exp Real.eulerMascheroniConstant) * s3main D)
            * (CN N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
            unfold S3bound
            ring
      _ ≤ ((2 / Real.exp Real.eulerMascheroniConstant)
              * ((10.436523 : ℝ) * Real.exp (-Real.eulerMascheroniConstant) / 2))
            * (CN N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ hc
            exact mul_le_mul_of_nonneg_left hcert.integral_le
              (by positivity : (0 : ℝ) ≤ 2 / Real.exp Real.eulerMascheroniConstant)
      _ = _ := by rw [hM]
  have he : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have he0 : (0 : ℝ) ≤ Real.exp (-Real.eulerMascheroniConstant) := le_of_lt (Real.exp_pos _)
  have hsq : Real.exp (-Real.eulerMascheroniConstant)
      * Real.exp (-Real.eulerMascheroniConstant) ≤ 1 := by nlinarith
  calc S3winC N
      ≤ (10.436523 : ℝ)
        * (Real.exp (-Real.eulerMascheroniConstant)
            * Real.exp (-Real.eulerMascheroniConstant))
        * (CN N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := hstep
    _ ≤ (10.436523 : ℝ) * (CN N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
        have h10 : (0 : ℝ) ≤ 10.436523 := by norm_num
        nlinarith [mul_nonneg (mul_nonneg h10 hc) le_rfl, hc, hsq]

/-- 说明性算术事实：`main.tex:575-577` 的十五项组合是

`4D ≥ (3S₁+S₂+S₈+S₉+S₁₀) − (2S₃+S₄+S₅+S₆+S₇+2S₁₁+S₁₂+S₁₃+S₁₄+S₁₅)`，

其中 `S₃` 的**加权贡献**是 `2·10.436523 = 20.873046`，已经超过最终常数
`7891266/1000000 = 7.891266`。因此「单独把 `S₃` 卡到 `10.436523`」不可能直接给出
`19728/10000`：最终常数要靠十五项合计（`Conjectures/Goldbach/Li2026/Assembly.lean`
的 `combination_value`/`lower_aggregate`/`upper_aggregate`/`assembly_four_D`；
早期版本 `Conjectures/Goldbach/Li2026FinalAssembly.lean` 的 `final_assembly`/`four_D_ge`），
本文件只负责把 `S₃` 这一项接到 `10.436523·c`。 -/
theorem s3_weight_exceeds_final_constant :
    (7891266 / 1000000 : ℝ) < 2 * (10.436523 : ℝ) := by
  norm_num

/-! ## 去掉自由参数 `D`：`D = buchstabData` 的证书

`S3Certificate N D` 里的 `D : IwaniecSieveData` 是自由参数，任何错误的 `F/f` 也能满足它；
`BuchstabData.lean` 给出忠实实例 `buchstabData`（时滞方程解，`(sF)' = f(s-1)` 已证）后，
下面把证书固定在这个实例上，数值结论才真正锁定了 Iwaniec 的切换函数。
旧的带 `D` 版本 (`S3Certificate`/`s3_le_constant`) 全部保留，二者并存。 -/

/-- `D`-free version of `S3Certificate`: both inputs are now about the genuine
Buchstab delay-equation solutions. -/
structure S3Certificate' (N : ℕ) : Prop where
  /-- B3：Chen 双筛 + switching + Buchstab 展开给出的 (16) 左端比较（`D = buchstabData`）。 -/
  sieve_le_integral : S3winC N ≤ S3boundD N
  /-- B4：`main.tex:400-404` 的数值积分上界（`k = 12.3`，`H = H_{1/2}`，`h = h_{1/2}`）。 -/
  integral_le :
    s3main buchstabData
      ≤ (10.436523 : ℝ) * Real.exp (-Real.eulerMascheroniConstant) / 2

/-- **主定理（无自由参数）**：`S3Certificate' N` ⇒ `S3winC N ≤ 10.436523 · theta N`，
即 `main.tex:405` 的 `S₃ ≤ 10.436523 · C(N)N/(log N)²`，其中 `F/f` 固定为
`BuchstabData.buchstabData`，不再是任意满足结构体的数据。 -/
theorem s3_le_constant' {N : ℕ} (hcert : S3Certificate' N) (hN : 1 ≤ N) :
    S3winC N ≤ (10.436523 : ℝ) * theta N := by
  have h1 : S3winC N ≤ S3bound N buchstabData := by
    simpa only [S3boundD] using hcert.sieve_le_integral
  have h2 : s3main buchstabData
      ≤ (10.436523 : ℝ) * Real.exp (-Real.eulerMascheroniConstant) / 2 :=
    hcert.integral_le
  exact s3_le_constant (D := buchstabData) ⟨h1, h2⟩ hN

end Li2026
