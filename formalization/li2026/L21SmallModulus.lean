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

## 量词修正（2026-12-13，外部专家指出）

旧版把振幅常数 `C₀` 藏在 `WellFactorableFamily` 内部的 `∃` 里，而最终的 `C`
出现在族之前：

`∃ C, ∀ᶠ N, ∀ λ, (∃ C₀ > 0, …) → |∑ λ_N(q)·Δ_N(q)| ≤ C·N·(log N)^{−A}`。

取 `λ_N ≡ M·1_{q=1}`（`M` 任意大）时前件总成立（`C₀ := M`），于是
`M·|π(N) − li2(N)| ≤ C·N·(log N)^{−A}` 对一切 `M` 成立，强迫 `π(N) = li2(N)`——
这是假命题。修正：振幅参数提到外面，`WellFactorableFamily C₀ lam` 由使用者显式给定
`C₀`，`L21SignedInput` 写成 `∀ A > 0, ∀ C₀ > 0, ∃ C > 0, …`，允许 `C` 依赖 `A` 与
`C₀`。这正是论文 `main.tex:187-190` 的情形：`λ̃^±` 是**一个**具体的权族，其振幅界
`C₀` 固定，而界里的 `≪` 常数当然可以依赖它。

## 抽象族版只是代理（消费端请用 `L21SignedInputFamily`）

即便修正了量词，`L21SignedInput` 仍然允许**任意**满足「支撑 + 点态大小
`|λ_N(q)| ≤ C₀·τ(q)`」的权族；点态大小与符号无关，因此可以取
`λ_N(q) = C₀·τ(q)·sgn(Δ_N(q))`（`Δ_N(q) = π(N;q,N) − li2(N)/φ(q)`），
代入即得**逐项绝对值**的和 `∑ τ(q)·|Δ_N(q)| ≪ N·(log N)^{−A}`。这比论文对
具体 `λ̃^±` 的单个带符号和强得多，所以抽象族版只能当**代理**，不能当论文的
字面输入。

论文真正需要的是具体的 Iwaniec well-factorable 族 `λ̃^±`（`main.tex:187-190`）。
Lichtman, *Primes in arithmetic progressions to large moduli, and Goldbach beyond the
square-root barrier*, arXiv:2309.08522，把这类族定义为**具体的分解条件**：
Def 1.3（well-factorable of level `Q`）要求对任意 `Q = Q₁Q₂` 存在 1-bounded 序列
`γ^{(1)}, γ^{(2)}`（分别支撑在 `q_i ≤ Q_i` 上）使 `λ = γ^{(1)} ∗ γ^{(2)}`
（即 `λ_q = ∑_{q = q₁q₂} γ^{(1)}_{q₁} γ^{(2)}_{q₂}`）；Def 1.4
（triply well-factorable，Maynard 用到的更强版本）把 `Q` 分成三个因子
`Q₁Q₂Q₃`、用三个 1-bounded 序列卷积。也就是说，well-factorable 是对**一个给定族**
的结构要求，而不是「所有满足点态界的有界族」；本文件的 `WellFactorableFamily`
只刻画了它在 `r = 0` 情形下的**支撑 / 水平 / 点态大小**影子，丢掉了卷积结构。

因此结论端（消费端）应使用 **`L21SignedInputFamily lamUp lamDown`**：它把两个具体
族作为参数固定下来，只要求各自的带符号和满足 `N·(log N)^{−A}`，与论文的字面陈述
一致。`L21SignedInput.toFamilyUp` 说明：当一个具体族恰有振幅界 `C₀` 时，抽象版
可以推出它——这条桥只是兼容性说明，不是论文的数学内容。

## 本文件

* `L21SmallInput`：上述命题在**本仓库口径**下的写法：把 `λ̃±` 的加权和换成逐模数的极大
  AP 误差乘 `τ(q)`（即 `weightedApError`，其底层 `ChenCore.maxPrimeAPError` 就是
  `π(N;q,a) − li2(N)/φ(q)` 对互素剩余类的极大值，见
  `ChenProgressionsNThirtieth/Core.lean:107-114`）。这是**极大值/非负**形态。
* `L21SignedInput`（**权族版**，本文件的抽象代理输入）：保留论文的**带符号**和
  `∑ λ_N(q)·(π(N;q,N) − li2(N)/φ(q))`，对**整族** `λ_N(q)` 一致地要求
  `N·(log N)^{−A}` 的界；振幅 `C₀` 由使用者先给定（`WellFactorableFamily C₀ lam`），
  常数 `C` 可依赖 `A` 与 `C₀`。量化域中支撑 = `N^{1/500}`-光滑、水平 = `19101/32000`、
  权有界 = `C₀·τ(q)`。注意它比论文强，只是代理，见上文。
* `L21SignedInputFamily`（**诚实版**，消费端应该用这个）：把论文里的两个具体族
  `λ̃⁺, λ̃⁻` 作为参数 `lamUp, lamDown` 固定下来，只对它们要求带符号的
  `N·(log N)^{−A}` 界（一个 `C` 同时管两个符号）。
* `L21SignedInputFixed`：旧的**固定权**版本（`λ : ℕ → ℝ`），仅为兼容保留并标
  `@[deprecated]`；`L21SignedInput.toFixed` 说明权族版在 well-factorable 假设下蕴含它。

**这是具名输入，只给接口，不证**：数学出处是论文 `l21`（经 Kim–Sarnak `θ = 7/32`
达到 `19101/32000`）。今后所有对外陈述只允许用这个形态，不用
`ApDistributionOfL21.L21Input`（那是全模数加强版，仅内部脚手架）。

## 两个符号的含义（2026-12-13，外部专家 yjzxkxdn 指出后补）

`lamUp`/`lamDown` 对应的是论文的上下**筛权** `λ̃⁺, λ̃⁻`（`main.tex:187-190`），
标准归一化下**两条在 `q = 1` 都取 1**；它们**不是** `λ` 与 `−λ` 的关系，
所以「用 `lamDown` 承担绝对值」是错的。取绝对值的正确做法：对任意一条实权
`λ`，若 `(g₁,g₂,g₃)` 是某个分割的见证，则 `(−g₁,g₂,g₃)` 是 `−λ` 的见证
（支撑、振幅不变），再由 `S_N(−λ) = −S_N(λ)` 得 `|S_N(λ)|` 的界，最后分别
实例化到 `λ̃⁺` 与 `λ̃⁻`。消费端因此仍只收**两条具体权**。

## 水平余量

`θ = 7/32` 时 Lichtman (1.7) 的水平余量为 `153/256 − 19101/32000 = 3/4000`；
卷积见证必须覆盖**真正进入和式的权**，包括 `q ∣ P(N^{1/500})` 这一限制，
不能只在「素因子都小于 `N^{1/500}`」的自由子集上给见证。

This file: no placeholder proofs, no new axioms; the only inputs are the named
`L21SmallInput` and the weight-family `L21SignedInput`, plus the honest
`L21SignedInputFamily` interface used at the conclusion end.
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

/-- **well-factorable 权族**（振幅参数 `C₀` 显式给出）：`lam N q` 是第 `N` 个问题的筛权
（截点 `N^{1/500}` 随 `N` 变，故权必须是一族 `λ_N`，不是固定序列）；`C₀` 是这族的
振幅常数，**由使用者在 `L21SignedInput` 里先量化**（见文件头的「量词修正」）。

本文件只处理 `r = 0`（模数完全 `N^{1/500}`-光滑）；此时论文的 well-factorable 分解
`d = b c`（`b = p₁ ⋯ p_r`、`c | P(p_r)`）退化为 `b = 1`，于是条件写成：

* **支撑 / 分解**：`lam N q ≠ 0 → q | P(N^{1/500})` 且 `(q, N) = 1`；
* **水平**：`lam N q ≠ 0 → q ≤ N^{19101/32000}`（`main.tex:166` 的最大可能水平）；
* **权有界**：`|lam N q| ≤ C₀·τ(q)`（Iwaniec 线性筛权的界，同 `L21WeightBound`）。

注意这个谓词只刻画「支撑 + 点态大小」，**不是** Lichtman arXiv:2309.08522 Def 1.3/1.4
的 Well-factorable 分解条件；它比论文需要的强（见文件头「抽象族版只是代理」）。 -/
noncomputable def WellFactorableFamily (C₀ : ℝ) (lam : ℕ → ℕ → ℝ) : Prop :=
  0 < C₀ ∧ ∀ N q : ℕ, lam N q ≠ 0 →
    q ≤ ⌊(N : ℝ) ^ ((19101 : ℝ) / 32000)⌋₊ ∧
      smoothModulus N q ∧ Nat.Coprime q N ∧ |lam N q| ≤ C₀ * (q.divisors.card : ℝ)

/-- **论文形态**的 `l21` **带符号**输入，**权族版**（`main.tex:187-190`，`r = 0`、`u = 1/500`）。

对照论文：`Δ_N(q) = π(N; q, N) − π(N)/φ(q)`（本文件用 `li2(N)` 代替 `π(N)`，同一主项的
积分形式，见 `ChenProgressionsNThirtieth/Core.lean:47`），求和限制在
`q | P(N^{1/500})`、`q ≤ N^{19101/32000}`，且 **`(q, N) = 1`**（论文原文写得明白）。

量词形态（2026-12-13 修正）：`∀ A > 0, ∀ C₀ > 0, ∃ C > 0, ∀ᶠ N, ∀ lam,
WellFactorableFamily C₀ lam → |…| ≤ C·N·(log N)^{−A}`。振幅 `C₀` **先于** `C`，
所以 `C` 允许依赖 `C₀` 与 `A`；这堵住了「取 `lam ≡ M·1_{q=1}`、`C₀ := M` 再令
`M → ∞` 逼出 `π(N) = li2(N)`」的旧漏洞。

与旧版（`L21SignedInputFixed`）的区别：权是**族** `lam : ℕ → ℕ → ℝ`，
`lam N q` 是第 `N` 个问题的权；`N` 通过截点 `N^{1/500}` 进入权本身，故不能提前固定。

**这只是代理**：谓词允许任意满足点态界 `|λ_N(q)| ≤ C₀·τ(q)` 的族，取
`λ_N(q) = C₀·τ(q)·sgn(Δ_N(q))` 就得到逐项绝对值和，比论文对具体 `λ̃^±` 的陈述强；
结论端请用 `L21SignedInputFamily`。 -/
noncomputable def L21SignedInput : Prop := by
  classical
  exact ∀ A : ℝ, 0 < A → ∀ C₀ : ℝ, 0 < C₀ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ (lam : ℕ → ℕ → ℝ), WellFactorableFamily C₀ lam →
    |∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ ((19101 : ℝ) / 32000)⌋₊).filter
        (fun q => smoothModulus N q ∧ Nat.Coprime q N),
      lam N q * ((ChenCore.primeAPCount (N : ℝ) q (Nat.mod N q) : ℝ)
        - ChenCore.li2 (N : ℝ) / ((q.totient : ℕ) : ℝ))|
      ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A)

/-- **论文形态**的 `l21` 带符号输入，**诚实版**：把两个具体族 `lamUp, lamDown`
（论文的 `λ̃⁺` 与 `λ̃⁻`）作为参数固定下来，只要求各自的和满足 `N·(log N)^{−A}`。

与 `L21SignedInput` 的区别：这里不再对「所有满足点态界的族」量化，而是**只**对给定的
两个具体 Iwaniec well-factorable 族要求带符号的界——这正是 `main.tex:187-190` 的字面
陈述（Lichtman arXiv:2309.08522 Def 1.3/1.4 的 well-factorable 族是具体族，不是
「所有有界族」）。一个常数 `C` 同时管两个符号。

求和的 `q` 跑 `L21SignedInput` 同一个水平集（`q ≤ N^{19101/32000}`、
`q | P(N^{1/500})`、`(q,N)=1`），故 `lamUp`/`lamDown` 在该集合外的取值不进入和式；
集合内 `lam = 0` 的项自动消失，因此这等价于「只在各自支撑上求和」。 -/
noncomputable def L21SignedInputFamily (lamUp lamDown : ℕ → ℕ → ℝ) : Prop := by
  classical
  exact ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    |∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ ((19101 : ℝ) / 32000)⌋₊).filter
        (fun q => smoothModulus N q ∧ Nat.Coprime q N),
      lamUp N q * ((ChenCore.primeAPCount (N : ℝ) q (Nat.mod N q) : ℝ)
        - ChenCore.li2 (N : ℝ) / ((q.totient : ℕ) : ℝ))|
      ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) ∧
    |∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ ((19101 : ℝ) / 32000)⌋₊).filter
        (fun q => smoothModulus N q ∧ Nat.Coprime q N),
      lamDown N q * ((ChenCore.primeAPCount (N : ℝ) q (Nat.mod N q) : ℝ)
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

/-- **桥**：抽象族版 `L21SignedInput` 蕴含诚实版 `L21SignedInputFamily`。

若两个具体族 `lamUp, lamDown` 都满足「振幅 `C₀` 下的 well-factorable 条件」，
则对每个 `A > 0`，抽象版分别给出两个常数 `C_up, C_down`；取 `max` 即可用一个
常数同时管两个符号。反过来不成立，所以这只是兼容性说明（见文件头）。 -/
theorem L21SignedInput.toFamilyUp (h : L21SignedInput) {C₀ : ℝ} (hC₀ : 0 < C₀)
    {lamUp lamDown : ℕ → ℕ → ℝ}
    (hUp : WellFactorableFamily C₀ lamUp) (hDown : WellFactorableFamily C₀ lamDown) :
    L21SignedInputFamily lamUp lamDown := by
  classical
  intro A hA
  obtain ⟨CU, hCU, hNU⟩ := h A hA C₀ hC₀
  obtain ⟨CD, hCD, hND⟩ := h A hA C₀ hC₀
  refine ⟨max CU CD, lt_of_lt_of_le hCU (le_max_left _ _), ?_⟩
  filter_upwards [hNU, hND] with N hU hD
  have hL : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ (-A) :=
    Real.rpow_nonneg (Real.log_natCast_nonneg N) _
  have hUp' : CU * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A)
      ≤ max CU CD * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left CU CD) (by positivity)) hL
  have hDn' : CD * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A)
      ≤ max CU CD * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right CU CD) (by positivity)) hL
  exact ⟨le_trans (hU lamUp hUp) hUp', le_trans (hD lamDown hDown) hDn'⟩

/-- 权族版蕴含旧的固定权版：取常权族 `fun _ => lam`，再要求它满足 well-factorable 条件
（振幅参数 `C₀` 由调用者给出）。 -/
theorem L21SignedInput.toFixed (h : L21SignedInput) {C₀ : ℝ} (hC₀ : 0 < C₀)
    {lam : ℕ → ℝ} (hlam : WellFactorableFamily C₀ (fun _ => lam)) :
    L21SignedInputFixed lam := by
  classical
  intro A hA
  obtain ⟨C, hC, hN⟩ := h A hA C₀ hC₀
  refine ⟨C, hC, ?_⟩
  filter_upwards [hN] with N hN
  have hconst : |∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ ((19101 : ℝ) / 32000)⌋₊).filter
        (fun q => smoothModulus N q ∧ Nat.Coprime q N),
      (fun _ => lam) N q * ((ChenCore.primeAPCount (N : ℝ) q (Nat.mod N q) : ℝ)
        - ChenCore.li2 (N : ℝ) / ((q.totient : ℕ) : ℝ))|
      ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) :=
    hN (fun _ => lam) hlam
  simpa only [] using hconst

/-- 零权族满足 well-factorable 条件（振幅取 `1`）：`L21SignedInput` 的量化域非空。 -/
theorem wellFactorableFamily_zero : WellFactorableFamily 1 (fun _ _ => 0) := by
  refine ⟨by norm_num, ?_⟩
  intro N q hq
  exact absurd rfl hq

#print axioms L21SmallInput
#print axioms L21SignedInput
#print axioms L21SignedInputFamily
#print axioms L21SignedInput.toFamilyUp
#print axioms L21SignedInput.toFixed

end Li2026
