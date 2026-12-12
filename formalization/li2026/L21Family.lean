/-
# `l21` 的**可引用**族形态：well-factorable 外部输入（Lichtman / Pascadi）

1. **不可引用**：`L21SmallModulus.L21SignedInput`（`L21SmallModulus.lean:172`）量化「任意」满足
   `|λ_N(q)| ≤ C₀·τ(q)` 的权族，严格强于 Lichtman 2023（arXiv:2309.08522）Thm 1.7，只作内部代理。
2. **可引用形态**：消费端用 `L21SignedInputFamily`（定义见 `L21SmallModulus.lean:193`），
   外部输入由本文件的具名谓词 `LichtmanFamilyBound` 供给（只给接口，不证）。
3. **桥**：`LichtmanFamilyBound`（水平 `19101/32000`）⇒ `L21SignedInputFamily`，见 `l21Family_of_lichtman`；
   与 `L21SignedInput.toFamilyUp`（`L21SmallModulus.lean:227`）同向，但不需要 well-factorable 谓词。
4. **水平余量**（论文 `main.tex:166` 需 `19101/32000 = 0.59690625`）。Lichtman 2023 有两个不同
   的量：Corollary 1.5 的 `66/107 ≈ 0.617` 只对**固定余类** `a`（误差带常数 `≪_{a,A,ε}`）；而
   **Theorem 1.7** 给 `153/256 ≈ 0.59765625`，且对余类**一致**（原文：*"as large as 153/256 ≈ 0.597
   with uniformity in the residue |a| < x^{1+ε}"*，脚注说明此处需要 Ramanujan–Petersson 方向的 `θ`，
   Kim–Sarnak 的 `θ ≤ 7/32` 仍然成立）。我们这里的余类是**移动**的 `a = N`，因此可用的只有
   `153/256`，余量 `153/256 − 19101/32000 = 3/4000 = 0.00075`；`66/107` 那条不能用（其证明依赖固定
   余类）。Pascadi 2025 Thm 1.3(ii) 的 `3/5 = 0.6` 明文只覆盖 upper-bound 权，且常数依赖 `a`。
   本文件取水平 `19101/32000`（`main.tex:187-190`，`r = 0`）。
-/
import Conjectures.Goldbach.Li2026.L21SmallModulus

namespace Li2026

open Filter

/-- **triply well-factorable 权**（水平 `D`），照 Pascadi 2025（arXiv:2505.00653）Def 5.1 与
Lichtman 2023（arXiv:2309.08522）Def 1.3/1.4 写：对水平的**每个**三因子分解 `D = D₁D₂D₃`
（`main.tex:163` 的 `D_r^well(D)`），权 `lam` 都是三条 1-bounded、分别支撑在 `qᵢ ≤ Dᵢ` 上的
序列的三重卷积 `lam q = ∑_{q₁q₂q₃ = q} α q₁ · β q₂ · γ q₃`。

这就是论文 `main.tex:187-190` 里 `λ̃±` 所属的权类（`q = bc`、`c | P(N^{1/500})` 的分解条件）；
取分解 `(D, 1, 1)` 可得支撑（`q ≥ 1` 时 `lam q ≠ 0 → q ≤ D`），故不再单列支撑字段。
注意本谓词**只用于陈述外部输入**，本文件不对它做任何数学证明。 -/
structure IsWellFactorable61 (D : ℝ) (lam : ℕ → ℝ) : Prop where
  decomp : ∀ D₁ D₂ D₃ : ℝ, 1 ≤ D₁ → 1 ≤ D₂ → 1 ≤ D₃ → D₁ * D₂ * D₃ = D →
    ∃ α β γ : ℕ → ℝ,
      (∀ q : ℕ, |α q| ≤ 1) ∧ (∀ q : ℕ, |β q| ≤ 1) ∧ (∀ q : ℕ, |γ q| ≤ 1) ∧
      (∀ q : ℕ, α q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ D₁) ∧
      (∀ q : ℕ, β q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ D₂) ∧
      (∀ q : ℕ, γ q ≠ 0 → 1 ≤ q ∧ (q : ℝ) ≤ D₃) ∧
      ∀ q : ℕ, 1 ≤ q →
        lam q = ∑ x ∈ q.divisors, ∑ y ∈ (q / x).divisors,
          α x * β y * γ (q / (x * y))

/-- **具名外部输入**：权族 `lam N q` 在水平 `level` 上满足 `l21` 型的分布估计（论文
`main.tex:187-190`，`r = 0`、`u = 1/500`；`main.tex:166` 给出最大可能水平 `19101/32000`）。

逐字引 **Lichtman 2023（arXiv:2309.08522）Theorem 1.7**：对 triply well-factorable 权
（同文 Def 1.3/1.4），水平 `66/107`，
`|∑_{q ≤ D} λ_q Δ_N(q)| ≪ N (log N)^{−A}`，且对剩余类 `a` 一致，其中
`Δ_N(q) = π(N; q, a) − π(N)/φ(q)`。
逐字引 **Pascadi 2025（arXiv:2505.00653）Theorem 1.3(ii) / 5.4**：对 upper-bound 与
lower-bound well-factorable 线性筛权（同文 Def 5.1），水平 `3/5`，同样的 `N (log N)^{−A}` 界。

字段写成**带符号**和 `∑ λ_N(q)·(π(N;q,N) − li2(N)/φ(q))`（`li2` 替换 `π(N)`，同一主项，
见 `ChenProgressionsNThirtieth/Core.lean:47`），与 `L21SignedInputFamily` 的求和口径逐字一致。
**刻意不用** `∑ λ_N(q)·apError N q`：`apError` 是互素剩余类上的**极大** AP 误差，把绝对值
塞进和式后严格强于 Lichtman Thm 1.7 / Pascadi Thm 1.3(ii)，会重犯 `L21SignedInput` 的错。

本结构是**外部输入**：本文件只把它当作假设，不证、不加公理。 -/
structure LichtmanFamilyBound (lam : ℕ → ℕ → ℝ) (level : ℝ) : Prop where
  bound : by
    classical
    exact ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      |∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ level⌋₊).filter
          (fun q => smoothModulus N q ∧ Nat.Coprime q N),
        lam N q * ((ChenCore.primeAPCount (N : ℝ) q (Nat.mod N q) : ℝ)
          - ChenCore.li2 (N : ℝ) / ((q.totient : ℕ) : ℝ))|
        ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A)

/-- **桥**：Lichtman / Pascadi 型外部输入（水平 `19101/32000`）蕴含论文形态的族输入
`L21SignedInputFamily`（`main.tex:187-190`，`r = 0`、`u = 1/500`；定义见
`L21SmallModulus.lean:193`）。

两个符号各取一个常数，合并成 `max C_up C_down`；`C` 允许依赖 `A` 与各自的权族。
与 `L21SignedInput.toFamilyUp`（`L21SmallModulus.lean:227`）方向相同，区别是本定理
**不需要** `WellFactorableFamily` 谓词：`LichtmanFamilyBound` 已对具体族直接给出带符号界。 -/
theorem l21Family_of_lichtman {lamUp lamDown : ℕ → ℕ → ℝ}
    (hUp : LichtmanFamilyBound lamUp ((19101 : ℝ) / 32000))
    (hDown : LichtmanFamilyBound lamDown ((19101 : ℝ) / 32000)) :
    L21SignedInputFamily lamUp lamDown := by
  classical
  intro A hA
  obtain ⟨CU, hCU, hNU⟩ := hUp.bound A hA
  obtain ⟨CD, hCD, hND⟩ := hDown.bound A hA
  refine ⟨max CU CD, lt_of_lt_of_le hCU (le_max_left _ _), ?_⟩
  filter_upwards [hNU, hND] with N hU hD
  have hlog : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ (-A) :=
    Real.rpow_nonneg (Real.log_natCast_nonneg N) _
  constructor
  · refine hU.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left CU CD) (by positivity)) hlog
  · refine hD.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right CU CD) (by positivity)) hlog

/-- 水平数值（论文 `main.tex:166`）：`19101/32000 = 0.59690625`。 -/
theorem l21Level_value : ((19101 : ℝ) / 32000) = 0.59690625 := by norm_num

/-- **可用的** Lichtman 2023 水平：Theorem 1.7 的 `153/256 ≈ 0.59765625`，对余类一致
（`|a| < x^{1+ε}`）。我们的余数是移动的 `a = N`，所以只能用这一条。 -/
theorem l21Level_margin_lichtman :
    (153 : ℝ) / 256 - 19101 / 32000 = 3 / 4000 := by norm_num

/-- 余量 `3/4000 = 0.00075` 为正，即 `19101/32000 < 153/256`（`main.tex:166` 的水位确实在 Thm 1.7 之下）。 -/
theorem l21Level_margin_lichtman_pos : (0 : ℝ) < (153 : ℝ) / 256 - 19101 / 32000 := by
  rw [l21Level_margin_lichtman]; norm_num

/-- 参考：Corollary 1.5 的 `66/107 ≈ 0.617` 只对**固定**余类成立，不能用于 `a = N`；此处仅记录数值。 -/
theorem l21Level_cor115_fixedResidue :
    (66 : ℝ) / 107 - 19101 / 32000 = 68193 / 3424000 := by norm_num

/-- 参考：Pascadi 2025（arXiv:2505.00653）Thm 1.3(ii) 的 `3/5 = 0.6`，只覆盖 upper-bound 权。 -/
theorem l21Level_margin_pascadi : (3 : ℝ) / 5 - 19101 / 32000 = 99 / 32000 := by norm_num

#print axioms l21Family_of_lichtman

end Li2026
