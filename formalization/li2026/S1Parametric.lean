/-
# `S₁` 下界对 AP 分布水平的参数化接口

论文 Li 2026 的 `S₁ ≥ 12.902021 · theta N`（`main.tex:385`）本质上是两步引用：
BJS/Wu 的线性筛下界（主项 + 剩余项）与 Lichtman 的 AP 素数分布水平。本文件把
**分布水平写成参数 `θ`**，形如
`SieveLowerInstantiation` 的样板（参见同目录
`SynthLichtmanPascadiParametricGoldbachUpperBound.lean` 的 `∀ θ, ...` 写法）：
深层结果一行不重证，只把它的输入写成带参数的前提。

## 本文件给出的东西

1. `ApDistribution θ`：**唯一新前提**。模数到 `N ^ θ` 时，AP 素数计数的误差按
   `log ^ (-A)` 衰减（带 `τ(d)` 权）。底层误差取仓库的 `ChenCore.maxPrimeAPError`。
2. `ApDistributionSum θ`：同一前提的**求和形式**（`∑_{d ≤ N^θ} τ(d) · apError`），
   这是线性筛剩余项 `riRemMinus` 真正吃进去的形状（与
   `ChenSmallBVTransfer.lean` 里 `∑ r ∈ Icc 1 ⌊u^(1/4)⌋₊, maxPrimeAPError u r ≤ ...`
   同一类型）。`ApDistributionSum.toApDistribution` 给出二者的单向桥。
3. 常数：`buchstabLowerFactor θ = buchstabf cBuchstab (θ · 1149/100)` 是 BJS 下界
   里的 Buchstab 因子（水平 `s = log D / log z = θ · 1149/100`），
   `s1Constant θ = 2 · exp(-γ) · (1149/100) · buchstabLowerFactor θ`。
   `θ = 1` 时 `s1Constant 1 = 12.9023389…`（`s1MainTerm` 的极限乘 `f(11.49) = 1 - 1.6e-9`）；
   `θ = 1/2` 时 `s = 5.745`，`f ≈ 0.9967`，故约 `12.86`。
   注意：本文件**不**断言任何 `exp(-γ)` 的数值精度，`s1Constant` 保持为符号表达式。
4. `S1ParametricConclusion θ c`：目标结论的形状，以及把任何常数 `c ≥ 12902021/1000000`
   的结论接回 `S1LowerBoundEv` 的接线定理 `S1LowerBoundEv_of_param`。

## 尚缺的两步（本文件不假设它们为真，也没有 `sorry`）

* **缺口 A（逐项桥）**：把 `BuchstabSwitching.sieveRem (aSet N) 1 (gProd chenG) d`
  化成 `AP 误差 + 主项修正`。对奇数无平方因子 `d`（素因子取自 `siftPrimes N 1 z`）
  有 `gProd chenG d = 1 / φ(d)`（样板：`GuptaMurty1984ArtinPrimitiveRootFiniteSet.lean:1166`
  的 `gProd_chenG_eq_inv_totient`），于是
  `sieveRem d = (#{p ∈ aSet N : d ∣ N - p} - li2 N / φ(d)) + (li2 N / φ(d) - #aSet N / φ(d))`，
  两项分别由 `maxPrimeAPError N d`（`d > 1`）与 `maxPrimeAPError N 1`（`d = 1`）控制。
* **缺口 B（求和）**：`riRemMinus (aSet N) 1 (gProd chenG) ∅ P' D`（`D = N^θ`）的
  `T ⊆ P'` 求和被 `∑_{d ≤ D} τ(d) · apError N d` 控制（`T ↦ ∏ T` 单射，套数 ≤ `D`，
  样板：`GuptaMurty1984ArtinPrimitiveRootFiniteSet.lean:1197` 的 `riRemMinus_bound`），
  再由 `ApDistributionSum θ` 吸收进 `C · N · log ^ (-A) N`。

有了 A 与 B，`BjsBridge.lower_explicit`
（`ChenProgressionsNThirtieth/BjsBridge.lean:34`，Buchstab 级数前提已在那里消去，
比裸的 `Bjs/Sieve/LinearSieveBJS/Theorem6.lean:208` 更好用）直接给
`sieveCount (aSet N) 1 (siftPrimes N 1 z) ≥ (buchstabf cBuchstab s - 误差) · sieveMass · eulerProd - riRemMinus`；
主项那一半**已经无条件落地**：`S1MainTermAsymptotic.tendsto_s1MainTerm_ratio`
（极限 `2 e^{-γ} · 1149/100`）、`s1MainTermGap_of_const`、`s1MainTerm_ge_125`
（`hγ : |exp(-γ) - 0.5614594| ≤ 1e-6` 下 `(125/10) * theta N ≤ s1MainTerm N`），
再用 `s1MainTerm_eq_sieveMass_mul_eulerProd`（本文件）对齐到 `sieveMass · eulerProd`、
`S1of_eq_sieveCount`（`SieveLowerInstantiation.lean:130`）收尾。
即：**A、B 补上就得到 `S1ParametricConclusion θ (s1Constant 修正后常数)`**。
-/
import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.BJSWeight
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.Monotonicity
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.LinearSieveInduction.FiniteTermination
import Conjectures.Goldbach.Li2026.SieveLowerInstantiation
import Conjectures.Goldbach.Li2026.S1MainTermAsymptotic

namespace Li2026

open Filter

/-! ## 1. AP 分布水平 -/

/-- 单模数的 AP 误差。取 `ChenCore.maxPrimeAPError`（`ChenProgressionsNThirtieth/Core.lean:113`
的 `sSup` 形式）；外层 `max 0` 只是为了让非负性不需要额外论证 `sSup`，在真实值非负时二者相等，
故任何对 `apError` 的估计都是对 `maxPrimeAPError` 的估计。 -/
noncomputable def apError (N d : ℕ) : ℝ := max 0 (ChenCore.maxPrimeAPError (N : ℝ) d)

theorem apError_nonneg (N d : ℕ) : 0 ≤ apError N d := le_max_left _ _

theorem maxPrimeAPError_le_apError (N d : ℕ) :
    ChenCore.maxPrimeAPError (N : ℝ) d ≤ apError N d := le_max_right _ _

/-- `τ(d)` 权下的 AP 误差。 -/
noncomputable def weightedApError (N d : ℕ) : ℝ := ((d.divisors.card : ℝ)) * apError N d

theorem weightedApError_nonneg (N d : ℕ) : 0 ≤ weightedApError N d :=
  mul_nonneg (by positivity) (apError_nonneg N d)

/-- **唯一新前提（点值版，仅供陈述）**：AP 素数分布在水平 `θ` 上按 `log ^ (-A)` 衰减（逐模数、`τ(d)` 权）。

注意：点值版**不足以**推出 `SieveRemainderBound θ`——把它对 `N^θ` 个模数求和只得到
`N^{1+θ} · log ^ (-A) N`，对任何 `A` 都不能被 `N · log ^ (-A') N` 吸收
（`N^{θ} · log ^ (-A) N → ∞`）。实际主定理请用下面的求和版 `ApDistributionSum`。 -/
def ApDistribution (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ d : ℕ, d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊ →
      weightedApError N d ≤ C * (N : ℝ) * (Real.log N) ^ (-A)

/-- 同一前提的**求和形式**：线性筛剩余项 `riRemMinus` 需要的正是这个形状。 -/
def ApDistributionSum (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    (∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, weightedApError N d)
      ≤ C * (N : ℝ) * (Real.log N) ^ (-A)

/-- 求和形式蕴含逐模数形式（单项不超过非负项之和）。 -/
theorem ApDistributionSum.toApDistribution {θ : ℝ} (h : ApDistributionSum θ) :
    ApDistribution θ := by
  intro A hA
  obtain ⟨C, hC, hN⟩ := h A hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [hN] with N hsum
  intro d hd
  exact (Finset.single_le_sum (f := fun e => weightedApError N e)
    (fun e _ => weightedApError_nonneg N e) hd).trans hsum

/-- 水平越小前提越弱：`ApDistribution` 对 `θ` 单调（`θ' ≤ θ` 时成立）。 -/
theorem ApDistribution.mono {θ θ' : ℝ} (h : ApDistribution θ) (hθ : θ' ≤ θ) :
    ApDistribution θ' := by
  intro A hA
  obtain ⟨C, hC, hN⟩ := h A hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [hN, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  intro d hd
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hdle : ((d : ℝ)) ≤ (N : ℝ) ^ θ :=
    le_trans ((Nat.le_floor_iff (Real.rpow_nonneg (by positivity) θ')).mp
        (Finset.mem_Icc.mp hd).2)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hθ)
  exact hN d (Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hdle⟩)

/-- 求和形式的同一单调性。 -/
theorem ApDistributionSum.mono {θ θ' : ℝ} (h : ApDistributionSum θ) (hθ : θ' ≤ θ) :
    ApDistributionSum θ' := by
  intro A hA
  obtain ⟨C, hC, hN⟩ := h A hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [hN, eventually_ge_atTop (1 : ℕ)] with N hsum hN1
  have hfloor : ⌊(N : ℝ) ^ θ'⌋₊ ≤ ⌊(N : ℝ) ^ θ⌋₊ := by
    refine Nat.le_floor ?_
    exact le_trans (Nat.floor_le (Real.rpow_nonneg (by positivity) θ'))
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hθ)
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun e _ _ => weightedApError_nonneg N e)).trans hsum
  intro e he
  exact Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp he).1, le_trans (Finset.mem_Icc.mp he).2 hfloor⟩

/-! ## 2. 常数：Buchstab 因子与 `s₁` 常数 -/

/-- BJS 下界里的 Buchstab 因子，水平 `s = log D / log z = θ · (1149/100)`
（`z = N ^ (100/1149)`，见 `SieveLowerInstantiation.lean:97` 的 `log_ratio`）。 -/
noncomputable def buchstabLowerFactor (θ : ℝ) : ℝ :=
  BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab (θ * (1149 / 100))

/-- `S₁` 下界的常数：`2 · e^{-γ} · (1149/100) · f(θ · 1149/100)`。
`2 e^{-γ} · 1149/100` 是主项极限（`s1MainTerm` 的极限，θ 无关），`f` 是 BJS 给的
Buchstab 修正；后面还要扣掉 BJS 的显式误差项 `ε · C₂ · e² · h_bjs s`（阈值见
`SieveLowerInstantiation.BjsBracketGap`，数值余量约 `8e-6`，故 `s1Constant θ` 是上界而非可达到值）。 -/
noncomputable def s1Constant (θ : ℝ) : ℝ :=
  (2 * Real.exp (-Real.eulerMascheroniConstant) * (1149 / 100)) * buchstabLowerFactor θ

/-- 常数对 `θ` 单调递增（Buchstab 函数单调）。 -/
theorem s1Constant_mono {θ θ' : ℝ} (hθ : 0 < θ) (h : θ ≤ θ') :
    s1Constant θ ≤ s1Constant θ' := by
  have hx : θ * (1149 / 100) ∈ Set.Ioi (0 : ℝ) := by
    have : (0 : ℝ) < θ * (1149 / 100) := by positivity
    exact this
  have hy : θ' * (1149 / 100) ∈ Set.Ioi (0 : ℝ) := by
    have : (0 : ℝ) < θ' * (1149 / 100) := by
      have : (0 : ℝ) < θ' := lt_of_lt_of_le hθ h
      positivity
    exact this
  have hxy : θ * (1149 / 100) ≤ θ' * (1149 / 100) := by
    have : (0 : ℝ) ≤ 1149 / 100 := by norm_num
    exact mul_le_mul_of_nonneg_right h this
  have hf := (BuchstabSwitching.buchstabf_monotoneOn
    (c := BuchstabSwitching.cBuchstab) BuchstabSwitching.cBuchstab_pos) hx hy hxy
  have hK : (0 : ℝ) ≤ 2 * Real.exp (-Real.eulerMascheroniConstant) * (1149 / 100) := by
    positivity
  exact mul_le_mul_of_nonneg_left hf hK

/-! ## 3. 与 BJS 线性筛接口对接的形状 -/

/-- BJS 主项 `s1MainTerm N = #𝒜 · ∏ (1 - chenG p)` 就是线性筛里的
`sieveMass · eulerProd`（同一对象换写法）；这是 `S1MainTermAsymptotic` 的主项定理
与 `BjsBridge.lower_explicit` 主项对接的那一行。 -/
theorem s1MainTerm_eq_sieveMass_mul_eulerProd (N : ℕ) :
    s1MainTerm N =
      BuchstabSwitching.sieveMass (aSet N) (fun _ => 1) *
        BuchstabSwitching.eulerProd ChenCore.chenG
          (ChenCore.siftPrimes N 1 (s1Level N)) := by
  rw [s1MainTerm, BuchstabSwitching.sieveMass_const_one]
  rfl

/-- BJS 线性筛在水平 `θ` 的剩余项（`D = N ^ θ`，`Q = ∅`，
`P' = siftPrimes N 1 (N ^ (100/1149))`，`a = 1`，`g = chenG`）。
它是 `ApDistribution θ` 唯一需要打到的对象：缺口 A（`sieveRem` 逐项桥）+ 缺口 B（`T ↦ ∏ T`
求和）把它压成 `∑_{d ≤ N^θ} τ(d) · apError N d`。 -/
noncomputable def sieveRemainder (θ : ℝ) (N : ℕ) : ℝ :=
  BuchstabSwitching.riRemMinus (aSet N) (fun _ => 1)
    (BuchstabSwitching.gProd ChenCore.chenG) ∅
    (ChenCore.siftPrimes N 1 (s1Level N)) ((N : ℝ) ^ θ)

/-- 缺口 A + B 的**准确形状**：剩余项被 `C · N · log ^ (-A) N` 吸收。
`BjsBridge.lower_explicit`（`ChenProgressionsNThirtieth/BjsBridge.lean:34`，Buchstab 级数前提
已在那里被消去，且有 olean）把下界写成
`(buchstabf cBuchstab s - ε C₂ e² h_bjs s) · sieveMass · eulerProd - riRemMinus ≤ sieveCount`，
所以只要 `SieveRemainderBound θ`，剩余项就被主项的任意小比例吃掉。 -/
def SieveRemainderBound (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    sieveRemainder θ N ≤ C * (N : ℝ) * (Real.log N) ^ (-A)

/-! ## 4. 目标结论的形状与接线 -/

/-- 参数化结论：常数 `c` 在水平 `θ` 下成立（`∀ᶠ N`，因为主项的 `o(1)` 有起点）。
`θ` 只用来记录所用前提的水平，结论本身只是一个数值不等式。 -/
def S1ParametricConclusion (_θ c : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, c * theta N ≤ (S1of N : ℝ)

/-- 任何常数不小于论文常数 `12902021/1000000` 的参数化结论都给出 `S1LowerBoundEv`。
这条接线让参数化结论可以直接替换 `MainChain.LiInputs.S1_ge` 的取值。 -/
theorem S1LowerBoundEv_of_param {θ c : ℝ}
    (hc : (12902021 / 1000000 : ℝ) ≤ c) (h : S1ParametricConclusion θ c) :
    S1LowerBoundEv := by
  filter_upwards [h] with N hN
  unfold S1LowerBound
  have hθ := theta_nonneg N
  have : (12902021 / 1000000 : ℝ) * theta N ≤ c * theta N :=
    mul_le_mul_of_nonneg_right hc hθ
  linarith

end Li2026
