import Conjectures.Goldbach.Li2026.S1Parametric
import Conjectures.Goldbach.Li2026.S1ParametricMain
import Conjectures.Goldbach.Li2026.S1ParametricSum
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.LinearSieveBJS.Theorem6

/-!
# Li 2026, S1: BJS 接线层（条件主定理）

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*.

本文件把 `S1Parametric.s1Constant`（BC 主项常数）、`S1ParametricMain`（`sieveRem_aSet_eq`、
主项展开）与 `S1ParametricSum`（`SieveRemainderBound`、`sieveRemainderBound_of_apDistributionSum`）
同 BJS 线性筛下界（`ChenProgressionsNThirtieth.BjsBridge.lower_explicit`）接到一起。

## 本文件证明的内容（全部真证，无占位证明）

1. `s1of_eq_sieveCount_s1Level`：`S1of N = sieveCount (aSet N) 1 (siftPrimes N 1 (s1Level N))`。
2. `bjsDeficit θ ε`：BJS 误差项 `ε · C2_bjs c ε · e² · h_bjs s`（`s = θ·1149/100`）。
3. `S1BjsPremises θ ε η`：**两个**数学前提（每个都注明出处）：
   * `hSieveLower`：BJS 观察值下界（`lower_explicit` 对 `Q=∅`、`a≡1`、`g=gProd chenG`、
     `P'=siftPrimes N 1 (s1Level N)`、`D=(N:ℝ)^θ` 的实例），主项写成 `s1MainTerm`；
   * `hMainTermGap`：主项与 `theta` 的比较，`(2e^{−γ}·1149/100 − η)·theta ≤ s1MainTerm`
     （出处：`S1MainTermAsymptotic.s1MainTermGap_of_const`，取 `c = L − η < L`）。
4. `s1LowerBound_of_bjsPremises`（**条件主定理**）：
   `((bf − d)·(L − η))·theta − sieveRemainder ≤ S1of`，其中 `bf = buchstabf cBuchstab s`、
   `d = bjsDeficit θ ε`、`L = 2e^{−γ}·1149/100`。

## 为什么常数不是 `s1Constant θ`（断点，精确写出）

目标形状要求 `s1Constant θ · theta N ≤ S1of N`，其中 `s1Constant θ = bf·L`（见
`s1Constant_eq_bjs`）。但 BJS 只给
`(bf − d)·s1MainTerm − rem ≤ S1of`，而 `s1MainTerm ≥ (L − η)·theta`（`η > 0` 任意小数）。
两者相乘后
`(bf − d)(L − η) = bf·L − (bf·η + d·(L − η))`（`s1Constant_sub_bjsPremises_const`），
即常数必然亏掉 `bf·η + d·(L − η) > 0`（`d = ε·C2_bjs·e²·h_bjs`，`ε > 0`）。
把 `ε` 取小并不能消除亏损：`lower_explicit` 里 `ε` 既是 `hCond` 的参数（`K = 1+ε`），
又是误差项参数，`ε → 0` 时 `d → 0` 但 `η` 仍需 `> 0`（`s1MainTermGap_of_const` 要求
`c = L − η` **严格**小于 `L`）。要使 `bf·L` 精确成立，需要 BJS 的更强形式：
`fHat` 级数求和**恰好**等于 `buchstabf`（仓库只有 `buchstabSeriesPremise_proved` 的
`HasSum` 方向，见 `Theorem6.bjs_linear_sieve_lower` 的 `hf_sum`），且主项用
`L·theta` 的上界而非 `(L − η)`。见文末 `## 还差哪一行`。

This file: no placeholder proofs, no new axioms, no native evaluation.
-/

namespace Li2026

noncomputable section

/-! ## 1. `S1of` 就是 `aSet N` 上的线性筛计数 -/

/-- `S1of N` 即 `aSet N` 上、筛集 `siftPrimes N 1 (s1Level N)` 的线性筛计数
（`S1of_eq_sieveCount` 与 `s1Level` 定义）。 -/
theorem s1of_eq_sieveCount_s1Level (N : ℕ) :
    (S1of N : ℝ) =
      BuchstabSwitching.sieveCount (aSet N) (fun _ => 1)
        (ChenCore.siftPrimes N 1 (s1Level N)) := by
  rw [Li2026.S1of_eq_sieveCount]
  rfl

/-! ## 2. BJS 误差因子与主项常数 -/

/-- BJS 下界中的误差因子 `ε · C2_bjs c ε · e² · h_bjs s`，`s = θ·1149/100`。 -/
noncomputable def bjsDeficit (θ ε : ℝ) : ℝ :=
  ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε * Real.exp 2 *
    BuchstabSwitching.h_bjs (θ * (1149 / 100))

/-- BJS 的 Buchstab 因子 `buchstabf cBuchstab s`（等于 `buchstabLowerFactor θ`）。 -/
noncomputable def bjsBuchstabFactor (θ : ℝ) : ℝ :=
  BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab (θ * (1149 / 100))

/-- 主项极限常数 `L = 2e^{−γ}·1149/100`（`tendsto_s1MainTerm_ratio` 的极限）。 -/
noncomputable def bjsMainConst : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant) * (1149 / 100)

/-- `s1Constant θ = bjsBuchstabFactor θ · bjsMainConst`（两常数只是乘法次序不同）。 -/
theorem s1Constant_eq_bjs (θ : ℝ) :
    s1Constant θ = bjsBuchstabFactor θ * bjsMainConst := by
  unfold s1Constant bjsBuchstabFactor bjsMainConst buchstabLowerFactor
  ring

/-! ## 3. BJS 前提结构（两个字段，各注出处） -/

/-- **BJS 接线前提**：`θ`、`ε ∈ (0, 1/74]`、`η > 0`。

* `hSieveLower`：BJS 观察值下界
  `(bf − bjsDeficit θ ε)·s1MainTerm N − sieveRemainder θ N ≤ S1of N`。
  出处：`ChenProgressionsNThirtieth.BjsBridge.lower_explicit`（`Q = ∅`、`a ≡ 1`、
  `g = gProd ChenCore.chenG`、`P' = siftPrimes N 1 (s1Level N)`、`z = s1Level N`、
  `D = (N:ℝ)^θ`、`s = log D / log z = θ·1149/100`），配合
  `S1Parametric.s1MainTerm_eq_sieveMass_mul_eulerProd` 把
  `sieveMass·eulerProd` 换成 `s1MainTerm`。
  **注意**：把这一步写成字段而不是直接调用 `lower_explicit` 的原因见文末
  「还差哪一行」第 1 条（`AllLevelsMertensCond` 在完整 `siftPrimes` 上不成立）。
* `hMainTermGap`：`(L − η)·theta N ≤ s1MainTerm N`。出处：
  `S1MainTermAsymptotic.s1MainTermGap_of_const`（取 `c = L − η < L`）。 -/
structure S1BjsPremises (θ ε η : ℝ) : Prop where
  hSieveLower :
    ∀ᶠ (N : ℕ) in Filter.atTop,
      (bjsBuchstabFactor θ - bjsDeficit θ ε) * s1MainTerm N - sieveRemainder θ N ≤
        (S1of N : ℝ)
  hMainTermGap :
    ∀ᶠ (N : ℕ) in Filter.atTop, (bjsMainConst - η) * theta N ≤ s1MainTerm N

/-! ## 4. 条件主定理（真证） -/

/-- **S1 主定理（BJS 条件版）**：在 `S1BjsPremises θ ε η` 与 `0 ≤ bf − bjsDeficit θ ε` 下，
`(bf − bjsDeficit θ ε)·(L − η)·theta N − sieveRemainder θ N ≤ S1of N` 最终成立。

证明：把 `hMainTermGap` 两边乘 `(bf − d) ≥ 0`，与 `hSieveLower` 合并。 -/
theorem s1LowerBound_of_bjsPremises (θ ε η : ℝ)
    (_hη : 0 < η) (hA : 0 ≤ bjsBuchstabFactor θ - bjsDeficit θ ε)
    (h : S1BjsPremises θ ε η) :
    ∀ᶠ (N : ℕ) in Filter.atTop,
      (bjsBuchstabFactor θ - bjsDeficit θ ε) * (bjsMainConst - η) * theta N -
          sieveRemainder θ N ≤
        (S1of N : ℝ) := by
  have hlower := h.hSieveLower
  have hgap := h.hMainTermGap
  filter_upwards [hlower, hgap] with N hN hG
  have hA' : (0 : ℝ) ≤ bjsBuchstabFactor θ - bjsDeficit θ ε := hA
  have hmul : (bjsBuchstabFactor θ - bjsDeficit θ ε) * ((bjsMainConst - η) * theta N) ≤
      (bjsBuchstabFactor θ - bjsDeficit θ ε) * s1MainTerm N :=
    mul_le_mul_of_nonneg_left hG hA'
  have hsplit : (bjsBuchstabFactor θ - bjsDeficit θ ε) * (bjsMainConst - η) * theta N =
      (bjsBuchstabFactor θ - bjsDeficit θ ε) * ((bjsMainConst - η) * theta N) := by
    ring
  linarith [hmul, hN, hsplit]

/-- **缺口账目**：`bf·L` 与可达常数 `(bf − d)(L − η)` 之差为 `bf·η + d·(L − η)`。 -/
theorem s1Constant_sub_bjsPremises_const (θ ε η : ℝ) :
    bjsBuchstabFactor θ * bjsMainConst -
        (bjsBuchstabFactor θ - bjsDeficit θ ε) * (bjsMainConst - η) =
      bjsBuchstabFactor θ * η + bjsDeficit θ ε * (bjsMainConst - η) := by
  ring

/-- 若 `bf ≥ 0`、`d ≥ 0`、`η ≥ 0`、`L − η ≥ 0`，则可达常数不超过 `bf·L`。 -/
theorem bjsPremises_const_le (θ ε η : ℝ)
    (hb : 0 ≤ bjsBuchstabFactor θ)
    (hd : 0 ≤ bjsDeficit θ ε) (hη : 0 ≤ η) (hL : 0 ≤ bjsMainConst - η) :
    (bjsBuchstabFactor θ - bjsDeficit θ ε) * (bjsMainConst - η) ≤
      bjsBuchstabFactor θ * bjsMainConst := by
  have heq : (bjsBuchstabFactor θ - bjsDeficit θ ε) * (bjsMainConst - η) =
      bjsBuchstabFactor θ * bjsMainConst -
        (bjsBuchstabFactor θ * η + bjsDeficit θ ε * (bjsMainConst - η)) := by
    ring
  rw [heq]
  nlinarith [mul_nonneg hb hη, mul_nonneg hd hL]

/-- **与 BJS 原始结论的接口**：把 `lower_explicit` 的原始左端
（`(bf − d)·(sieveMass·eulerProd) − riRemMinus ≤ sieveCount`）翻译成
`S1BjsPremises.hSieveLower` 的形状。只用到两次已证改写
（`s1MainTerm_eq_sieveMass_mul_eulerProd`、`s1of_eq_sieveCount_s1Level`）。
也就是说：`S1BjsPremises` 的第一个字段**不是**新的数学事实，
它恰是 `BjsBridge.lower_explicit` 在这一具体实例上的结论。 -/
theorem sieveLower_of_bjsRaw (θ ε : ℝ)
    (h : ∀ᶠ (N : ℕ) in Filter.atTop,
      (bjsBuchstabFactor θ - bjsDeficit θ ε) *
          (BuchstabSwitching.sieveMass (aSet N) (fun _ => 1) *
            BuchstabSwitching.eulerProd ChenCore.chenG
              (ChenCore.siftPrimes N 1 (s1Level N))) -
        BuchstabSwitching.riRemMinus (aSet N) (fun _ => 1)
          (BuchstabSwitching.gProd ChenCore.chenG) ∅
          (ChenCore.siftPrimes N 1 (s1Level N)) ((N : ℝ) ^ θ) ≤
        BuchstabSwitching.sieveCount (aSet N) (fun _ => 1)
          (ChenCore.siftPrimes N 1 (s1Level N))) :
    ∀ᶠ (N : ℕ) in Filter.atTop,
      (bjsBuchstabFactor θ - bjsDeficit θ ε) * s1MainTerm N - sieveRemainder θ N ≤
        (S1of N : ℝ) := by
  filter_upwards [h] with N hN
  rw [s1MainTerm_eq_sieveMass_mul_eulerProd]
  unfold sieveRemainder
  rw [s1of_eq_sieveCount_s1Level]
  exact hN

end

end Li2026

/-!
## 还差哪一行

1. **`hSieveLower` 不是免费的**。直接调用 `BjsBridge.lower_explicit` 需要
   `hCond : AllLevelsMertensCond ChenCore.chenG (siftPrimes N 1 (s1Level N)) (1+ε)`。
   仓库只有 `ChenMertens.chen_allLevelsMertensCond`，它给的是**截断集**
   `{p ∈ siftPrimes N 1 z : u₀ ≤ p}`（`u₀ ≥ e^{10.1}`）上的条件（`K = 1+ε`）。
   完整 `siftPrimes` 上的条件在 `w ∈ (1, 3]` 处**数值上为假**：取 `w = 3`、`z₁ → ∞`，
   `sieveV g (siftPrimes.filter (p < 3)) = 1`（`p = 2` 的因子 `1 − chenG 2 = 1`），
   而右边 `≈ (1+ε)·(log z₁/log 3)·∏_{3≤p<z₁}(1 − 1/(p−1)) ≈ 1.01·0.91·0.84 ≈ 0.77 < 1`
   （`∏_{3≤p<z₁}(1−1/(p−1)) = ∏(p−2)/(p−1) ~ 0.84/log z₁`）。
   所以 `hCond` 只能按 BJS 原文「从 `u₀` 起」使用，即筛集必须是 `p ≥ u₀` 的子集，
   而目标 `sieveCount` 的筛集是全部 `p < z`。这是本文件的主要断点。
   补法：要么证一个 `K > 1` 的完整集版本（数值上应成立，如 `K = 2`），
   那需要重做 `lower_explicit` 的归纳（`K` 被钉在 `1+ε`）；
   要么证 BJS 截断版对「去掉小素数后」的观察值给出下界，再与小素数部分单独处理。
2. **`0 ≤ bf − bjsDeficit θ ε`（即 `hA`）未证**：需要 `C2_bjs` 与 `h_bjs` 的显式数值上界，
   仓库里只有 `h_bjs_nonneg`。
3. **精确常数 `bf·L`**：即便上面两条都补齐，`S1BjsPremises` 只给
   `(bf − d)(L − η) < bf·L`（`bjsPremises_const_le`），亏损 `bf·η + d·(L − η) > 0`。
   要得到 `s1Constant θ = bf·L`，需要主项 `≥ L·theta` 的版本（`s1MainTermGap_of_const`
   只给严格小于 `L` 的常数）与 `d = 0` 的 BJS 形式；仓库里都没有。
-/
