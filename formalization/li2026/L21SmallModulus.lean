/-
# 论文形态的 `l21` 输入：小模数 `q | P(N^{1/500})`

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
source `papers/li2026-src/main.tex`.

## 论文原文（`main.tex:187-190`，Lemma `l21`，`r = 0`、`u = 1/500`）

> If `r = 0` and `u = 1/500`, this simplifies as
> `∑_{q ≤ N^{19101/32000}, q | P(N^{1/500}), (q,N)=1} λ̃±(q) (π(N; q, N) − π(N)/φ(q)) ≪ N/(log N)^A`.

配套事实：`main.tex:161` `θ_1 = 7/32`（Kim–Sarnak）；`main.tex:166` 明确
**maximum possible distribution level here is `19101/32000 ≈ 0.5969`**；`main.tex:383`
`ϑ_{1/500} = 19101/32000`。

下标 `1/500` 指的就是这里的**小筛界** `u = 1/500`：求和只跑 `N^{1/500}`-光滑模数。
`r` 是模数 well-factorable 分解 `d = b c`（`b = p₁ ⋯ p_r`，`c | P(p_r)`）里的大素因子
个数，`r = 0` 即模数完全 `N^{1/500}`-光滑。

## 为什么必须是权族（Yiffyi，Discussion #10325 第 5 点）

筛权 `λ̃^±(q)` 实际依赖 `N` 的截点 `N^{1/500}`，因此它不是一条固定的序列 `λ(q)`，
而是**权族** `λ_N(q)`；相应地，外部输入必须**同时约束「well-factorable 分解」与
「水平」**，不能只写一个固定 `λ` 的单一渐近式。仅用「固定 `λ` + `|λ(q)| ≤ C₀·τ(q)`」
（`L21WeightBound`）不足以表达 `N ↦ λ_N` 的依赖：截点 `N^{1/500}` 随 `N` 变，权本身
也随之变。

（以上为转引：原始讨论在本仓库之外，此处按任务书给出的表述记录要点。）

## 本文件

* `L21SmallInput`：上述命题在**本仓库口径**下的写法：把 `λ̃±` 的加权和换成逐模数的极大
  AP 误差乘 `τ(q)`（即 `weightedApError`，其底层 `ChenCore.maxPrimeAPError` 就是
  `π(N;q,a) − li2(N)/φ(q)` 对互素剩余类的极大值，见
  `ChenProgressionsNThirtieth/Core.lean:107-114`）。这是**极大值/非负**形态。
* `L21SignedInput`（**权族版**，本文件的主输入）：保留论文的**带符号**和
  `∑ λ_N(q)·(π(N;q,N) − li2(N)/φ(q))`，对**整族** `λ_N(q)` 一致地要求
  `N·(log N)^{−A}` 的界；量化域由 `WellFactorableFamily` 给出
  （支撑 = `N^{1/500}`-光滑、水平 = `19101/32000`、权有界 = `C₀·τ(q)`）。
* `L21SignedInputFixed`：旧的**固定权**版本（`λ : ℕ → ℝ`），仅为兼容保留并标
  `@[deprecated]`；`L21SignedInput.toFixed` 说明权族版在 well-factorable 假设下蕴含它。

**这是具名输入，只给接口，不证**：数学出处是论文 `l21`（经 Kim–Sarnak `θ = 7/32`
达到 `19101/32000`）。今后所有对外陈述只允许用这个形态，不用
`ApDistributionOfL21.L21Input`（那是全模数加强版，仅内部脚手架）。

This file: no placeholder proofs, no new axioms; the only inputs are the named
`L21SmallInput` and the weight-family `L21SignedInput`.
-/
import Conjectures.Goldbach.Li2026.ApDistributionOfL21

namespace Li2026

open Filter

/-- `p ≤ N^{1/500}` 的素数集（论文 `P(N^{1/500})` 的支撑）。 -/
noncomputable def smallSmoothPrimes (N : ℕ) : Finset ℕ :=
  (Finset.range (Nat.ceil ((N : ℝ) ^ ((1 : ℝ) / 500)))).filter (fun p : ℕ => p.Prime)

/-- `q` 是 `N^{1/500}`-光滑的，即 `q ∣ P(N^{1/500})`，`P(y) = ∏_{p ≤ y} p`。 -/
noncomputable def smoothModulus (N q : ℕ) : Prop := q ∣ ∏ p ∈ smallSmoothPrimes N, p

/-- **论文形态**的 `l21` 输入（`main.tex:187-190`，`r = 0`、`u = 1/500`）：具名输入，只给接口。 -/
noncomputable def L21SmallInput : Prop := by
  classical
  exact ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ ((19101 : ℝ) / 32000)⌋₊).filter (fun q => smoothModulus N q),
      weightedApError N q) ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A)

/-- `19101/32000` 的数值位置（论文 `main.tex:166`）。 -/
theorem theta_l21_value_small : ((19101 : ℝ) / 32000) = 0.59690625 := by norm_num

/-- 权序列的取值上界：论文的 `λ̃±` 满足 `|λ̃±(q)| ≤ C₀·τ(q)`（Iwaniec 线性筛的权有界）。
固定权版本的配套谓词，权族版见 `WellFactorableFamily`。 -/
def L21WeightBound (lam : ℕ → ℝ) (C₀ : ℝ) : Prop :=
  ∀ q : ℕ, |lam q| ≤ C₀ * (q.divisors.card : ℝ)

/-- **well-factorable 权族**：`lam N q` 是第 `N` 个问题的筛权（截点 `N^{1/500}` 随 `N` 变，
故权必须是一族 `λ_N`，不是固定序列）。

本文件只处理 `r = 0`（模数完全 `N^{1/500}`-光滑）；此时论文的 well-factorable 分解
`d = b c`（`b = p₁ ⋯ p_r`、`c | P(p_r)`）退化为 `b = 1`，于是条件写成：

* **支撑 / 分解**：`lam N q ≠ 0 → q | P(N^{1/500})` 且 `(q, N) = 1`；
* **水平**：`lam N q ≠ 0 → q ≤ N^{19101/32000}`（`main.tex:166` 的最大可能水平）；
* **权有界**：`|lam N q| ≤ C₀·τ(q)`（Iwaniec 线性筛权的界，同 `L21WeightBound`）。 -/
noncomputable def WellFactorableFamily (lam : ℕ → ℕ → ℝ) : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ N q : ℕ, lam N q ≠ 0 →
    q ≤ ⌊(N : ℝ) ^ ((19101 : ℝ) / 32000)⌋₊ ∧
      smoothModulus N q ∧ Nat.Coprime q N ∧ |lam N q| ≤ C₀ * (q.divisors.card : ℝ)

/-- **论文形态**的 `l21` **带符号**输入，**权族版**（`main.tex:187-190`，`r = 0`、`u = 1/500`）。

对照论文：`Δ_N(q) = π(N; q, N) − π(N)/φ(q)`（本文件用 `li2(N)` 代替 `π(N)`，同一主项的
积分形式，见 `ChenProgressionsNThirtieth/Core.lean:47`），求和限制在
`q | P(N^{1/500})`、`q ≤ N^{19101/32000}`，且 **`(q, N) = 1`**（论文原文写得明白）。

与旧版（`L21SignedInputFixed`）的唯一区别：权是**族** `lam : ℕ → ℕ → ℝ`，
`lam N q` 是第 `N` 个问题的权；`N` 通过截点 `N^{1/500}` 进入权本身，故不能提前固定。

**为什么必须这样（2026-12-13 修正）**：Yiffyi 指出筛权依赖 `N` 的截点，固定
`λ(q)` 无法表达；而「任意固定 `λ` + `|λ| ≤ τ」又会退化成逐项绝对值估计（取
`λ q = τ(q)·sgn Δ_N(q)` 即与论文的带符号和不等价）。权族版把 `N` 的依赖显式化，
并由 `WellFactorableFamily` 同时约束 well-factorable 分解与水平 `19101/32000`。 -/
noncomputable def L21SignedInput : Prop := by
  classical
  exact ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ (lam : ℕ → ℕ → ℝ), WellFactorableFamily lam →
    |∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ ((19101 : ℝ) / 32000)⌋₊).filter
        (fun q => smoothModulus N q ∧ Nat.Coprime q N),
      lam N q * ((ChenCore.primeAPCount (N : ℝ) q (Nat.mod N q) : ℝ)
        - ChenCore.li2 (N : ℝ) / ((q.totient : ℕ) : ℝ))|
      ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A)

/-- 旧的**固定权** `l21` 带符号输入（`λ : ℕ → ℝ`，不随 `N` 变）。

已弃用：截点 `N^{1/500}` 使筛权实际是权族 `λ_N(q)`，请用权族版 `L21SignedInput`。
本定义仅为兼容下游而保留（`@[deprecated]`），在 `WellFactorableFamily` 假设下由
`L21SignedInput.toFixed` 得到。 -/
@[deprecated "已改用权族版 L21SignedInput（筛权依赖 N 的截点 N^(1/500)）" (since := "2026-12-13")]
noncomputable def L21SignedInputFixed (lam : ℕ → ℝ) : Prop := by
  classical
  exact ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    |∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ ((19101 : ℝ) / 32000)⌋₊).filter
        (fun q => smoothModulus N q ∧ Nat.Coprime q N),
      lam q * ((ChenCore.primeAPCount (N : ℝ) q (Nat.mod N q) : ℝ)
        - ChenCore.li2 (N : ℝ) / ((q.totient : ℕ) : ℝ))|
      ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A)

/-- 权族版蕴含旧的固定权版：取常权族 `fun _ => lam`，再要求它满足 well-factorable 条件。 -/
theorem L21SignedInput.toFixed (h : L21SignedInput) {lam : ℕ → ℝ}
    (hlam : WellFactorableFamily (fun _ => lam)) : L21SignedInputFixed lam := by
  classical
  intro A hA
  obtain ⟨C, hC, hN⟩ := h A hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [hN] with N hN
  have hconst : |∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ ((19101 : ℝ) / 32000)⌋₊).filter
        (fun q => smoothModulus N q ∧ Nat.Coprime q N),
      (fun _ => lam) N q * ((ChenCore.primeAPCount (N : ℝ) q (Nat.mod N q) : ℝ)
        - ChenCore.li2 (N : ℝ) / ((q.totient : ℕ) : ℝ))|
      ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) :=
    hN (fun _ => lam) hlam
  simpa only [] using hconst

/-- 零权族满足 well-factorable 条件：`L21SignedInput` 的量化域非空。 -/
theorem wellFactorableFamily_zero : WellFactorableFamily (fun _ _ => 0) := by
  refine ⟨1, by norm_num, ?_⟩
  intro N q hq
  exact absurd rfl hq

#print axioms L21SmallInput
#print axioms L21SignedInput
#print axioms L21SignedInput.toFixed

end Li2026
