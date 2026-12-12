import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.Li2026.S1Parametric
import Conjectures.Goldbach.Li2026.S1ParametricSum

/-!
# `ApDistributionSum` 的论文来源：Lichtman 的分布水平 19101/32000（`l21`）

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
source `papers/li2026-src/main.tex`.

## 论文原文

`main.tex:160-191`（Lemma `l21` 的 `r = 0`、`u = 1/500` 情形，`main.tex:187-190`）：

> If `r = 0` and `u = 1/500`, this simplifies as
> `∑_{q ≤ N^{19101/32000}, q | P(N^{1/500}), (q,N)=1} λ̃±(q) (π(N; q, N) − π(N)/φ(q)) ≪ N/(log N)^A`.

其中 `main.tex:161`：`θ_1 = 7/32` 来自 Kim–Sarnak；`main.tex:166` 明确 **maximum possible
distribution level here is 19101/32000 ≈ 0.5969**。`main.tex:383` 进一步写
`ϑ_{1/500} = 19101/32000`。

## 本文件的输入

`L21Input` 是上述命题在**本仓库口径**下的写法：把 `λ̃±` 的加权和换成对每个模数取极大
AP 误差并乘 `τ(q)`（`weightedApError` 的极大形式，`ChenCore.maxPrimeAPError` 就是
`π(N;q,a) − li2(N)/φ(q)` 的极大值，见 `ChenProgressionsNThirtieth/Core.lean:113`）。
**这是具名输入，不证**：它的数学出处是 Lichtman 的分布定理（论文 `l21`，经
Kim–Sarnak `θ = 7/32` 达到 `19101/32000`）。

**警告（口径，勿用于对外陈述）**：本文件里的 `L21Input` 是 **`l21` 的加强版（全模数）**，
不是论文形态。论文 `l21` 在 `r = 0`、`u = 1/500` 时的求和只对满足 `q | P(N^{1/500})`
的模数取（`main.tex:187-190`），而 `L21Input` 对所有 `d ≤ N^θ` 求和，严格更强。
论文形态的输入见 `Li2026/L21SmallModulus.lean` 的 `L21SmallInput`（且有
`l21SmallInput_of_l21Input` 说明本文件的加强版蕴含它）。因此本文件的 `L21Input`
只作**内部脚手架**保留，不得作为「论文已给」对外陈述。

背景：本仓库的 S1 走 Iwaniec 线性筛的直接路线（筛层 `N^{100/1149}`，余项模数 `d` 的
素因子可达 `N^{100/1149}`），确实需要全模数形式；若严格只允许论文形态，必须改走论文
`main.tex:359-390` 的 Buchstab 展开路线（估计 2000 行量级）。

This file: no placeholder proofs, no new axioms; the only input is the named `L21Input`.
-/

namespace Li2026

open Filter

/-- **`L21Input`（具名输入，不证）**：论文 `main.tex:161-191` Lemma `l21`（`r = 0`、
`u = 1/500` 情形）的分布水平命题，水平为 `19101/32000`（Kim–Sarnak `θ_1 = 7/32`）。

写法：对每个模态 `q ≤ N^{19101/32000}` 取 `π(N;q,N) − li2(N)/φ(q)` 的极大值并乘 `τ(q)`，
即本仓库 `weightedApError` 的极大端点形式。 -/
def L21Input : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    (∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ((19101 : ℝ) / 32000)⌋₊,
        ((q.divisors.card : ℝ)) * ChenCore.maxPrimeAPError (N : ℝ) q) ≤
      C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A)

/-- `19101/32000` 就是论文的 `ϑ_{1/500}`（`main.tex:383`），数值 `0.59690625`。 -/
theorem theta_l21_value : ((19101 : ℝ) / 32000) = 0.59690625 := by norm_num

/-- `19101/32000` 与 S1 所需的筛层 `100/1149` 的关系：`100/1149 < 19101/32000 ≤ 1`。 -/
theorem theta_l21_range : (100 : ℝ) / 1149 < (19101 : ℝ) / 32000 ∧ (19101 : ℝ) / 32000 ≤ 1 :=
  ⟨by norm_num, by norm_num⟩

/-- **`L21Input` ⇒ `ApDistributionSum (19101/32000)`**。

与 `ApDistributionOfBV.apDistributionSum_of_bv` 同样的一步：`weightedApError N d =
τ(d)·max 0 (maxPrimeAPError N d)`，而 `maxPrimeAPError ≥ 0`，所以逐项不超过
`τ(d)·maxPrimeAPError N d`。 -/
theorem apDistributionSum_of_l21 (h : L21Input) : ApDistributionSum ((19101 : ℝ) / 32000) := by
  intro A hA
  obtain ⟨C, hC, hbound⟩ := h A hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with N hN
  refine le_trans ?_ hN
  refine Finset.sum_le_sum fun d _ => ?_
  have hnp : 0 ≤ ChenCore.maxPrimeAPError (N : ℝ) d := PrimeBV.maxPrimeAPError_nonneg (N : ℝ) d
  have hmax : max 0 (ChenCore.maxPrimeAPError (N : ℝ) d) = ChenCore.maxPrimeAPError (N : ℝ) d :=
    max_eq_right hnp
  simp only [weightedApError, apError, hmax]
  exact le_rfl

/-- **`L21Input` ⇒ `SieveRemainderBound (19101/32000)`**：接上
`S1ParametricSum.sieveRemainderBound_of_apDistributionSum`（纯求和估计，只要求
`100/1149 < θ ≤ 1`）。 -/
theorem sieveRemainderBound_of_l21 (h : L21Input) : SieveRemainderBound ((19101 : ℝ) / 32000) :=
  sieveRemainderBound_of_apDistributionSum (by norm_num) (by norm_num)
    (apDistributionSum_of_l21 h)

end Li2026

/-!
## 覆盖范围

* `L21Input` 是**唯一未证前提**（具名输入），其余全部真证。
* `19101/32000 = 0.59690625`；`s1LowerBound` 的 Buchstab 参数为
  `s = (19101/32000)·(1149/100) = 6.8584528…`，`buchstabf cBuchstab s = 0.99999219…`，
  常数 `2e^{−γ}·(1149/100)·f(s) = 12.902238 ≥ 12.902021`（论文值，`main.tex:385`）。
-/
