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

## 本文件

`L21SmallInput` 是上述命题在**本仓库口径**下的写法：把 `λ̃±` 的加权和换成逐模数的极大
AP 误差乘 `τ(q)`（即 `weightedApError`，其底层 `ChenCore.maxPrimeAPError` 就是
`π(N;q,a) − li2(N)/φ(q)` 对互素剩余类的极大值，见
`ChenProgressionsNThirtieth/Core.lean:107-114`）。

**这是具名输入，只给接口，不证**：数学出处是论文 `l21`（经 Kim–Sarnak `θ = 7/32`
达到 `19101/32000`）。今后所有对外陈述只允许用这个形态，不用
`ApDistributionOfL21.L21Input`（那是全模数加强版，仅内部脚手架）。

This file: no placeholder proofs, no new axioms; the only input is the named `L21SmallInput`.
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

/-- 论文 (11)(12) 的**带符号** l21 形态：λ̃± 的具体组合被吸收进任意满足 |w q| ≤ τ(q)
的权序列，绝对值在外面。

对照论文 main.tex:187-190：Δ_N(q) = π(N; q, N) − π(N)/φ(q)，本文件用 li2(N) 代替 π(N)
（同一主项的积分形式，见 ChenProgressionsNThirtieth/Core.lean:47）；求和限制在
q | P(N^{1/500})、q ≤ N^{19101/32000}。论文在 §2 用 well-factorable 权重的双线性估计、
在 §4（main.tex:371-381）把它接到 Buchstab 四段展开上，**全程只要求带符号和**
|∑ λ̃±(q) Δ_N(q)| ≪ N/(log N)^A，而不是 BJS iRemMinus 那种逐项绝对值和。这个带符号
形态严格弱于逐项绝对值，正是论文真正使用的输入。 -/
noncomputable def L21SignedInput : Prop := by
  classical
  exact ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    ∀ w : ℕ → ℝ, (∀ q : ℕ, |w q| ≤ (q.divisors.card : ℝ)) →
      |∑ q ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ ((19101 : ℝ) / 32000)⌋₊).filter (fun q => smoothModulus N q),
        w q * ((ChenCore.primeAPCount (N : ℝ) q (Nat.mod N q) : ℝ)
          - ChenCore.li2 (N : ℝ) / ((q.totient : ℕ) : ℝ))|
        ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A)

end Li2026
