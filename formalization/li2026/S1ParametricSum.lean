/-
Copyright (c) 2026 The Goldbach contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Goldbach contributors
-/
import Conjectures.Goldbach.Li2026.S1ParametricMain
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenSmallPrimeInput

/-!
# `S₁` 参数化剩余项：求和形式（缺口 A + B 的 sum 版）

本文件把 `S1Parametric.sieveRemainder θ`（即
`riRemMinus (aSet N) 1 (gProd chenG) ∅ (siftPrimes N 1 (s1Level N)) (N^θ)`）
逐步压成 `ApDistributionSum θ` 能吃下的形状。

已完成（本文件内，全部真证）：

1. `primeAPError_le_apError`：单点 AP 误差 ≤ `apError`。依赖
   `ChenSmallPrimeInput` 的 `bddAbove_primeAPError_image` 与 `primeAPError_le_maxPrimeAPError`
   （与 `PrimeBV.lean` 同一批引理；本机没有 `PrimeBV.olean`，故用这份已有源码的副本）。
2. `coprime_mod`：`Nat.Coprime N d → Nat.Coprime (N % d) d`；这是把
   `primeAPCount N d (N % d)` 对进 `primeAPError N d`（后者只对互素剩余类取 `sup'`）的关键。
3. `abs_sieveRem_aSet_le_apError`：**缺口 A 的逐项定量版**，
   `|sieveRem (aSet N) 1 (gProd chenG) (∏T)| ≤ apError N (∏T) + (1/φ(∏T)) · apError N 1`
   （`T ⊆ siftPrimes N 1 z`），由 `S1ParametricMain.sieveRem_aSet_eq` 的精确改写 + 三角不等式得到。
4. `sieveRemainder_eq_powerset_sum`：把 `riRemMinus`（`Q = ∅`）展开成对
   `T ∈ (siftPrimes N 1 z).powerset.filter (DMinus (N^θ))` 的单重求和。
5. `sieveRemainder_le_sum_apError`：合并 3 与 4。

## 仍缺的一步（文件末尾有详细说明）

把 `∑_{T} [apError N (∏T) + (1/φ(∏T)) · apError N 1]` 用 `ApDistributionSum θ` 吸收成
`C · N · log^(-A) N`。
-/

namespace Li2026

open Filter Finset

/-! ## 1. 单点 AP 误差 ≤ `apError` -/

/-- `ChenCore.primeAPError N d` 不超过 `apError N d`。
`apError N d = max 0 (maxPrimeAPError N d)`，而 `maxPrimeAPError` 是
`primeAPError · d` 在 `Icc 0 N` 上的 `sSup`；`N ∈ Icc 0 N` 且 `sSup` 有上界。 -/
theorem primeAPError_le_apError (N d : ℕ) :
    ChenCore.primeAPError (N : ℝ) d ≤ apError N d := by
  have h1 : ChenCore.primeAPError (N : ℝ) d ≤ ChenCore.maxPrimeAPError (N : ℝ) d :=
    ChenMoving.SmallPrimeInput.primeAPError_le_maxPrimeAPError (Nat.cast_nonneg N) le_rfl d
  exact h1.trans (maxPrimeAPError_le_apError N d)

/-- `Nat.Coprime (N % d) d` 由 `Nat.Coprime N d` 得到（`ZMod.coprime_mod_iff_coprime`）。 -/
theorem coprime_mod {N d : ℕ} (h : Nat.Coprime N d) : Nat.Coprime (N % d) d :=
  (ZMod.coprime_mod_iff_coprime N d).mpr h

/-- `p ∈ siftPrimes N 1 z` 的内容：素数、`> 2`、不整除 `N`。 -/
theorem mem_siftPrimes {N p : ℕ} {z : ℝ} (hp : p ∈ ChenCore.siftPrimes N 1 z) :
    p.Prime ∧ 2 < p ∧ ¬ p ∣ N := by
  unfold ChenCore.siftPrimes at hp
  obtain ⟨-, hP, h2, hnd⟩ := Finset.mem_filter.mp hp
  exact ⟨hP, h2, by simpa using hnd⟩

/-- `siftPrimes N 1 z` 的有限子集的乘积与 `N` 互素。 -/
theorem coprime_prod_siftPrimes {N : ℕ} {z : ℝ} {T : Finset ℕ}
    (hT : ∀ p ∈ T, p ∈ ChenCore.siftPrimes N 1 z) : Nat.Coprime N (∏ p ∈ T, p) :=
  Nat.Coprime.prod_right fun p hp =>
    ((Nat.Prime.coprime_iff_not_dvd (mem_siftPrimes (hT p hp)).1).mpr
      (mem_siftPrimes (hT p hp)).2.2).symm

/-! ## 3. 缺口 B 的求和前提：`T ↦ ∏T` 单射 -/

/-- 只由素数组成的有限集，其乘积唯一决定该集合（平方自由性）。这是把
`∑_{T ⊆ P'} f (∏T)` 改写成 `∑_{d ≤ N^θ} f d` 的前提（`ApDistributionSum` 的形状）。 -/
theorem prod_injOn_of_prime {T₁ T₂ : Finset ℕ}
    (h₁ : ∀ p ∈ T₁, p.Prime) (h₂ : ∀ p ∈ T₂, p.Prime)
    (h : ∏ p ∈ T₁, p = ∏ p ∈ T₂, p) : T₁ = T₂ := by
  have h1 := Nat.primeFactors_prod h₁
  have h2 := Nat.primeFactors_prod h₂
  rw [h, h2] at h1
  exact h1.symm

/-- **`DMinus` 的单子集乘积界**：筛水平 `D = N^θ`（`N ≥ 2`，`0 ≤ θ`）下，
`DMinus` 允许的（素数）子集 `T` 满足 `∏T ≤ ⌊N^θ⌋₊`。

`|T| ≥ 2` 用 `BuchstabSwitching.DMinus_prod_lt_of_card_ne_one`（Rosser–Iwaniec 权重
在奇数下标给出 `∏T · p² < D`）；`|T| = 0` 时 `∏∅ = 1 ≤ N^θ`；`|T| = 1` 时 `DMinus`
（`i = 0` 非奇数下标）给不出任何约束，故把该情形作为显式假设 `hlevel` 传入——
对 `T ⊆ siftPrimes N 1 (s1Level N)` 它可由 `s1Level N = N ^ (100/1149) ≤ N^θ`
（`100/1149 < θ`）与 `p < ⌈s1Level N⌉` 推出，见后续文件。 -/
theorem prod_le_floor_pow_of_dminus {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (hN : 2 ≤ N)
    {T : Finset ℕ} (hD : BuchstabSwitching.DMinus ((N : ℝ) ^ θ) T)
    (hlevel : ∀ p ∈ T, (p : ℝ) ≤ (N : ℝ) ^ θ) :
    (∏ p ∈ T, p : ℝ) ≤ ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hDlt : (1 : ℝ) < (N : ℝ) ^ θ := Real.one_lt_rpow hN1 hθ
  rcases T.eq_empty_or_nonempty with hT | hne
  · rw [hT, Finset.prod_empty]
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ θ := Real.one_le_rpow hN1.le hθ.le
    exact_mod_cast Nat.le_floor h1
  · by_cases hc : T.card = 1
    · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hc
      have hq := hlevel q (Finset.mem_singleton_self q)
      rw [Finset.prod_singleton]
      exact_mod_cast Nat.le_floor hq
    · have hlt : (∏ p ∈ T, p : ℝ) < (N : ℝ) ^ θ :=
        BuchstabSwitching.DMinus_prod_lt_of_card_ne_one ((N : ℝ) ^ θ) T hDlt hc hD
      have hlt' : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (N : ℝ) ^ θ := by
        push_cast
        exact hlt.le
      have hnf : (∏ p ∈ T, p) ≤ ⌊(N : ℝ) ^ θ⌋₊ := Nat.le_floor hlt'
      have hcast : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast hnf
      simpa [Nat.cast_prod] using hcast

/-! ## 4. 缺口 A 的逐项定量版 -/

/-- **缺口 A 的逐项核心（定量）**：对 `d = ∏ p ∈ T, p`（`T ⊆ siftPrimes N 1 z`），
线性筛剩余项被两项 AP 误差控制：
`|sieveRem d| ≤ apError N d + (1/φ(d)) · apError N 1`。

证明：`sieveRem_aSet_eq` 给出
`sieveRem d = (A_d - li2 N/φ(d)) - (1/φ(d))·(A_1 - li2 N)`；三角不等式后
* `d` 项用 `abs_primeAPCount_sub_li2_le_primeAPError`，需要 `Nat.Coprime (N % d) d`
  （`d` 的素因子都来自 `siftPrimes`，故 `p ∤ N`，从而 `Nat.Coprime N d`）；
* `1` 项平凡（`N % 1 = 0`，`φ(1) = 1`）。 -/
theorem abs_sieveRem_aSet_le_apError (N : ℕ) {T : Finset ℕ}
    (hT : ∀ q ∈ T, q ∈ ChenCore.siftPrimes N 1 (s1Level N)) :
    |BuchstabSwitching.sieveRem (aSet N) (fun _ => 1)
        (BuchstabSwitching.gProd ChenCore.chenG) (∏ q ∈ T, q)|
      ≤ apError N (∏ q ∈ T, q)
        + (1 / (((∏ q ∈ T, q).totient : ℕ) : ℝ)) * apError N 1 := by
  have hspec : ∀ q ∈ T, q.Prime ∧ 2 < q := fun q hq =>
    ⟨(mem_siftPrimes (hT q hq)).1, (mem_siftPrimes (hT q hq)).2.1⟩
  have hd0 : 0 < ∏ q ∈ T, q := Finset.prod_pos fun q hq => (hspec q hq).1.pos
  have hφpos : (0 : ℝ) < (((∏ q ∈ T, q).totient : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hd0
  have hφnn : (0 : ℝ) ≤ 1 / (((∏ q ∈ T, q).totient : ℕ) : ℝ) :=
    div_nonneg zero_le_one hφpos.le
  have hmod : Nat.mod N (∏ q ∈ T, q) < ∏ q ∈ T, q := Nat.mod_lt N hd0
  have hcop : Nat.Coprime (Nat.mod N (∏ q ∈ T, q)) (∏ q ∈ T, q) :=
    coprime_mod (coprime_prod_siftPrimes hT)
  have h1 : |(ChenCore.primeAPCount (N : ℝ) (∏ q ∈ T, q)
        (Nat.mod N (∏ q ∈ T, q)) : ℝ)
      - ChenCore.li2 (N : ℝ) / (((∏ q ∈ T, q).totient : ℕ) : ℝ)|
      ≤ ChenCore.primeAPError (N : ℝ) (∏ q ∈ T, q) :=
    ChenMoving.SmallPrimeInput.abs_primeAPCount_sub_li2_le_primeAPError (N : ℝ) hmod hcop
  have h2 : |(ChenCore.primeAPCount (N : ℝ) 1 0 : ℝ) - ChenCore.li2 (N : ℝ)|
      ≤ ChenCore.primeAPError (N : ℝ) 1 := by
    have h := ChenMoving.SmallPrimeInput.abs_primeAPCount_sub_li2_le_primeAPError (N : ℝ)
      (q := 1) (c := 0) (by norm_num) (Nat.coprime_one_right 0)
    simpa using h
  rw [sieveRem_aSet_eq N hspec]
  have htri : |((ChenCore.primeAPCount (N : ℝ) (∏ q ∈ T, q)
          (Nat.mod N (∏ q ∈ T, q)) : ℝ)
        - ChenCore.li2 (N : ℝ) / (((∏ q ∈ T, q).totient : ℕ) : ℝ))
      - (1 / (((∏ q ∈ T, q).totient : ℕ) : ℝ))
          * ((ChenCore.primeAPCount (N : ℝ) 1 0 : ℝ) - ChenCore.li2 (N : ℝ))|
      ≤ |(ChenCore.primeAPCount (N : ℝ) (∏ q ∈ T, q)
            (Nat.mod N (∏ q ∈ T, q)) : ℝ)
          - ChenCore.li2 (N : ℝ) / (((∏ q ∈ T, q).totient : ℕ) : ℝ)|
        + |(1 / (((∏ q ∈ T, q).totient : ℕ) : ℝ))
            * ((ChenCore.primeAPCount (N : ℝ) 1 0 : ℝ) - ChenCore.li2 (N : ℝ))| := by
    rw [abs_le]
    constructor <;>
      nlinarith [le_abs_self ((ChenCore.primeAPCount (N : ℝ) (∏ q ∈ T, q)
            (Nat.mod N (∏ q ∈ T, q)) : ℝ)
          - ChenCore.li2 (N : ℝ) / (((∏ q ∈ T, q).totient : ℕ) : ℝ)),
        neg_abs_le ((ChenCore.primeAPCount (N : ℝ) (∏ q ∈ T, q)
            (Nat.mod N (∏ q ∈ T, q)) : ℝ)
          - ChenCore.li2 (N : ℝ) / (((∏ q ∈ T, q).totient : ℕ) : ℝ)),
        le_abs_self ((1 / (((∏ q ∈ T, q).totient : ℕ) : ℝ))
            * ((ChenCore.primeAPCount (N : ℝ) 1 0 : ℝ) - ChenCore.li2 (N : ℝ))),
        neg_abs_le ((1 / (((∏ q ∈ T, q).totient : ℕ) : ℝ))
            * ((ChenCore.primeAPCount (N : ℝ) 1 0 : ℝ) - ChenCore.li2 (N : ℝ)))]
  have h3 : (1 / (((∏ q ∈ T, q).totient : ℕ) : ℝ))
      * |(ChenCore.primeAPCount (N : ℝ) 1 0 : ℝ) - ChenCore.li2 (N : ℝ)|
      = |(1 / (((∏ q ∈ T, q).totient : ℕ) : ℝ))
          * ((ChenCore.primeAPCount (N : ℝ) 1 0 : ℝ) - ChenCore.li2 (N : ℝ))| := by
    rw [abs_mul, abs_of_nonneg hφnn]
  have h4 : |(ChenCore.primeAPCount (N : ℝ) (∏ q ∈ T, q)
        (Nat.mod N (∏ q ∈ T, q)) : ℝ)
      - ChenCore.li2 (N : ℝ) / (((∏ q ∈ T, q).totient : ℕ) : ℝ)|
      ≤ apError N (∏ q ∈ T, q) := h1.trans (primeAPError_le_apError N (∏ q ∈ T, q))
  have h5 : (1 / (((∏ q ∈ T, q).totient : ℕ) : ℝ))
      * |(ChenCore.primeAPCount (N : ℝ) 1 0 : ℝ) - ChenCore.li2 (N : ℝ)|
      ≤ (1 / (((∏ q ∈ T, q).totient : ℕ) : ℝ)) * apError N 1 :=
    mul_le_mul_of_nonneg_left (h2.trans (primeAPError_le_apError N 1)) hφnn
  linarith [htri, h3, h4, h5]

/-! ## 3. `riRemMinus` 在 `Q = ∅` 时的展开 -/

/-- `sieveRemainder θ N` 是对 `T ∈ (siftPrimes N 1 z).powerset.filter (DMinus (N^θ))`
的单重求和（`Q = ∅` 只留一项）。 -/
theorem sieveRemainder_eq_powerset_sum (θ : ℝ) (N : ℕ) :
    sieveRemainder θ N
      = ∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
            (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)),
          |BuchstabSwitching.sieveRem (aSet N) (fun _ => 1)
            (BuchstabSwitching.gProd ChenCore.chenG) (∏ p ∈ T, p)| := by
  unfold sieveRemainder BuchstabSwitching.riRemMinus
  simp

/-- **缺口 A + B 的求和归约**：`sieveRemainder θ N` 被逐项 AP 误差和在幂集上控制。 -/
theorem sieveRemainder_le_sum_apError (θ : ℝ) (N : ℕ) :
    sieveRemainder θ N
      ≤ ∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
            (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)),
          (apError N (∏ p ∈ T, p)
            + (1 / (((∏ p ∈ T, p).totient : ℕ) : ℝ)) * apError N 1) := by
  rw [sieveRemainder_eq_powerset_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  have hsub : T ⊆ ChenCore.siftPrimes N 1 (s1Level N) :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  exact abs_sieveRem_aSet_le_apError N fun q hq => hsub hq

/-! ## 4. 缺口 ②：`∑ 1/φ` 的初等界（无 Mertens 输入）

上级指定的初等链：`1/(p−1) ≤ 2/p` 逐项相乘得
`1/φ(∏T) = ∏_{q∈T} 1/(q−1) ≤ ∏_{q∈T} 2/q = 2^{|T|}/(∏T)`；
又 `∏T` 平方自由，故 `τ(∏T) = 2^{|T|} = (∏T).divisors.card`，于是右端正是 `τ(∏T)/(∏T)`。 -/

/-- `p ≥ 2` 时 `1/(p−1) ≤ 2/p`（等价于 `p ≤ 2(p−1)`）。 -/
theorem one_div_pred_le_two_div (p : ℕ) (hp : 2 ≤ p) :
    (1 : ℝ) / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have ha : (0 : ℝ) < (p : ℝ) / 2 := by linarith
  have hle : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
  have h1 : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 / ((p : ℝ) / 2) :=
    one_div_le_one_div_of_le ha hle
  have h2 : (1 : ℝ) / ((p : ℝ) / 2) = 2 / (p : ℝ) := by field_simp
  rw [h2] at h1
  exact h1

/-- **`T` 中素数乘积的 Euler 函数**：`φ(∏T) = ∏_{q∈T}(q−1)`（对素数集合归纳，
`Nat.totient_mul` + `Nat.totient_prime`；互素性来自 `a ∉ s` 且元素都是素数）。 -/
theorem prod_totient_eq_prod_pred (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hT' : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
      have hpa : a.Prime := hT a (Finset.mem_insert_self a s)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        rw [Nat.Prime.coprime_iff_not_dvd hpa]
        intro hdvd
        have hmem : a ∈ (∏ p ∈ s, p).primeFactors :=
          Nat.mem_primeFactors.mpr
            ⟨hpa, hdvd, Finset.prod_ne_zero_iff.mpr fun p hp => (hT' p hp).pos.ne'⟩
        rw [Nat.primeFactors_prod hT'] at hmem
        exact ha hmem
      have hL : (∏ p ∈ insert a s, p).totient = a.totient * (∏ p ∈ s, p).totient := by
        rw [Finset.prod_insert ha, Nat.totient_mul hcop]
      have hR : (∏ p ∈ insert a s, (p - 1)) = (a - 1) * ∏ p ∈ s, (p - 1) := by
        rw [Finset.prod_insert ha]
      rw [hL, hR, Nat.totient_prime hpa, ih hT']

/- **`T` 中素数乘积的除数个数** `τ(∏T) = 2^{|T|}`：**本版未证**。本 Mathlib 没有
`Finset.card_mul`（`Finset ℕ` 点积的基数引理）；`Nat.divisors_mul` 只给
`(a*m).divisors = a.divisors * m.divisors`，无基数推论。补法：显式构造
`{1,a} × m.divisors → a.divisors * m.divisors`、`(u,v) ↦ u*v` 的单射
（用 `a ∤ m` 排除 `u = a, u' = 1`），再配 `Finset.card_image_of_injOn`。
本文件只证到 `∏_{q∈T} 2/q = 2^{|T|}/(∏T)`，未把它改写成 `τ(∏T)/(∏T)`。 -/
/-- 逐项 `1/(p−1) ≤ 2/p` 的乘积比较（单独成篇，避免主定理里 `hT` 被归纳假设带走）。 -/
theorem prod_one_div_pred_le_prod_two_div (T : Finset ℕ) (h2 : ∀ p ∈ T, 2 < p) :
    ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) ≤ ∏ p ∈ T, (2 : ℝ) / (p : ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h2' : ∀ p ∈ s, 2 < p := fun p hp => h2 p (Finset.mem_insert_of_mem hp)
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine mul_le_mul (one_div_pred_le_two_div a (h2 a (Finset.mem_insert_self a s)).le)
        (ih h2') (Finset.prod_nonneg fun p hp => div_nonneg zero_le_one (by
          have h : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (h2' p hp).le
          linarith)) (div_nonneg (by norm_num) (by positivity))
/-- **缺口 ② 的核心不等式**（全初等，无 Mertens 输入）：
`1/φ(∏T) ≤ 2^{|T|}/(∏T) = τ(∏T)/(∏T)`，对元素素数 `> 2` 的 `T`。 -/
theorem inv_totient_prod_le_two_pow_div (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (h2 : ∀ p ∈ T, 2 < p) :
    (1 : ℝ) / (((∏ p ∈ T, p).totient : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) := by
  have hφ : ((∏ p ∈ T, p).totient : ℝ) = ((∏ p ∈ T, (p - 1) : ℕ) : ℝ) := by
    rw [prod_totient_eq_prod_pred T hT]
  have hcast : ((∏ p ∈ T, (p - 1) : ℕ) : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (show 1 ≤ p by have := (hT p hp).two_le; omega)]
    norm_num
  have hone : (1 : ℝ) / (((∏ p ∈ T, (p - 1) : ℕ) : ℝ))
      = ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) := by
    rw [hcast, Finset.prod_div_distrib]
    simp
  have hprod_le : ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1)
      ≤ ∏ p ∈ T, (2 : ℝ) / (p : ℝ) :=
    prod_one_div_pred_le_prod_two_div T h2

  have htwo : (∏ p ∈ T, (2 : ℝ) / (p : ℝ))
      = (2 : ℝ) ^ T.card / (∏ p ∈ T, (p : ℝ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const]
  rw [hφ, hone]
  exact hprod_le.trans (le_of_eq htwo)

/-! ## 6. 缺口 B 收口：`s1Level ≤ N^θ`，幂集和压到 `Icc 1 ⌊N^θ⌋` 上 -/

/-- `s1Level N > 0`。 -/
theorem s1Level_pos {N : ℕ} (hN : 1 ≤ N) : 0 < s1Level N := by
  unfold s1Level
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

/-- `p ∈ siftPrimes N 1 z` 的规模界 `p ≤ z`（`siftPrimes` 按 `range ⌈z⌉` 筛）。 -/
theorem mem_siftPrimes_le {N p : ℕ} {z : ℝ} (hzp : 0 ≤ z)
    (hp : p ∈ ChenCore.siftPrimes N 1 z) : (p : ℝ) ≤ z := by
  unfold ChenCore.siftPrimes at hp
  have hprange : p < Nat.ceil z := by
    simpa using (Finset.mem_filter.mp hp).1
  have hpR : (p : ℝ) + 1 ≤ (⌈z⌉₊ : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hprange
  have hceil : (⌈z⌉₊ : ℝ) < z + 1 := Nat.ceil_lt_add_one hzp
  linarith

/-- `100/1149 < θ`、`N ≥ 1` 时 `s1Level N ≤ N^θ`。 -/
theorem s1Level_le_rpow (N : ℕ) {θ : ℝ} (hθ : (100 / 1149 : ℝ) < θ) (hN : 1 ≤ N) :
    s1Level N ≤ (N : ℝ) ^ θ := by
  unfold s1Level
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hθ.le

/-- **缺口 B（求和版）**：幂集上的 AP 误差和被 `Icc 1 ⌊N^θ⌋` 上的 `τ`-权 AP 误差和吸收
（`T ↦ ∏T` 单射 + `∏T ≤ ⌊N^θ⌋₊` + `1 ≤ τ`）。 -/
theorem sum_apError_le_sum_weightedApError {θ : ℝ} (hθ : (100 / 1149 : ℝ) < θ) {N : ℕ}
    (hN : 2 ≤ N) :
    (∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
        (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)), apError N (∏ p ∈ T, p))
      ≤ ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, weightedApError N d := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  -- step 1：`apError ≤ τ · apError`
  have hstep1 : (∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
        (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)), apError N (∏ p ∈ T, p))
      ≤ ∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
        (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)), weightedApError N (∏ p ∈ T, p) := by
    refine Finset.sum_le_sum fun T hT => ?_
    have hsub : T ⊆ ChenCore.siftPrimes N 1 (s1Level N) :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hne : (∏ p ∈ T, p) ≠ 0 :=
      (Finset.prod_pos fun p hp => (mem_siftPrimes (hsub hp)).1.pos).ne'
    have hone : 1 ∈ (∏ p ∈ T, p).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hne⟩
    have hcard : (1 : ℝ) ≤ (((∏ p ∈ T, p).divisors.card : ℕ) : ℝ) := by
      have hpos : 0 < (∏ p ∈ T, p).divisors.card := Finset.card_pos.mpr ⟨1, hone⟩
      exact_mod_cast hpos
    rw [weightedApError]
    exact le_mul_of_one_le_left (apError_nonneg N _) hcard
  -- step 2：单射改写 + 落在 `Icc 1 ⌊N^θ⌋₊` 内
  have hstep2 : (∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
        (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)), weightedApError N (∏ p ∈ T, p))
      ≤ ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, weightedApError N d := by
    set S : Finset (Finset ℕ) := (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
      (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)) with hS
    have hinj : Set.InjOn (fun T => ∏ p ∈ T, p) (S : Set (Finset ℕ)) := by
      intro T hT T' hT' heq
      refine prod_injOn_of_prime
        (fun p hp => (mem_siftPrimes (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hp)).1)
        (fun p hp => (mem_siftPrimes (Finset.mem_powerset.mp (Finset.mem_filter.mp hT').1 hp)).1) heq
    rw [← Finset.sum_image (f := fun d => weightedApError N d) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro d hd
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hd
      have hsub : T ⊆ ChenCore.siftPrimes N 1 (s1Level N) :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hD : BuchstabSwitching.DMinus ((N : ℝ) ^ θ) T := (Finset.mem_filter.mp hT).2
      have hlevel : ∀ p ∈ T, (p : ℝ) ≤ (N : ℝ) ^ θ := fun p hp =>
        (mem_siftPrimes_le (le_of_lt (s1Level_pos (by omega : 1 ≤ N))) (hsub hp)).trans
          (s1Level_le_rpow N hθ (by omega : 1 ≤ N))
      have hle : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) := by
        simpa [Nat.cast_prod] using
          prod_le_floor_pow_of_dminus (by linarith : (0 : ℝ) < θ) hN hD hlevel
      have hle' : (∏ p ∈ T, p) ≤ ⌊(N : ℝ) ^ θ⌋₊ := by exact_mod_cast hle
      have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (mem_siftPrimes (hsub hp)).1.pos
      exact Finset.mem_Icc.mpr ⟨hpos, hle'⟩
    · intro d _ _
      exact weightedApError_nonneg N d
  exact hstep1.trans hstep2
/-- **step 3**：幂集上的 AP 误差和最终被 `ApDistributionSum θ` 的 `A` 档吸收。 -/
theorem eventually_sum_apError_le {θ : ℝ} (hθ : (100 / 1149 : ℝ) < θ) (h : ApDistributionSum θ)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop,
      (∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
        (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)), apError N (∏ p ∈ T, p))
        ≤ C * (N : ℝ) * (Real.log N) ^ (-A) := by
  obtain ⟨C, hC, hNev⟩ := h A hA
  exact ⟨C, hC, by
    filter_upwards [hNev, eventually_ge_atTop 2] with N hsum hN
    exact (sum_apError_le_sum_weightedApError hθ hN).trans hsum⟩

/-! ## 7. step 4 的基石：`2^{|T|} ≤ τ(∏T)`（`τ` 控制幂集大小） -/

/-- 素因子互异的有限集 `T`：`2^{|T|} ≤ τ(∏T)`（`∏` 在 `T.powerset` 上单射，像全在 `τ` 集合里）。 -/
theorem two_pow_card_le_divisors_card {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    2 ^ T.card ≤ (∏ p ∈ T, p).divisors.card := by
  have hne : (∏ p ∈ T, p) ≠ 0 :=
    (Finset.prod_pos fun p hp => (hT p hp).pos).ne'
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (T.powerset : Set (Finset ℕ)) := by
    intro S hS S' hS' heq
    exact prod_injOn_of_prime (fun p hp => hT p (Finset.mem_powerset.mp hS hp))
      (fun p hp => hT p (Finset.mem_powerset.mp hS' hp)) heq
  have hcard : (T.powerset.image (fun S => ∏ p ∈ S, p)).card = T.powerset.card :=
    Finset.card_image_of_injOn hinj
  have hsub : (T.powerset.image (fun S => ∏ p ∈ S, p)) ⊆ (∏ p ∈ T, p).divisors := by
    intro d hd
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hd
    have hSp : S ⊆ T := Finset.mem_powerset.mp hS
    have hdvd : (∏ p ∈ S, p) ∣ ∏ p ∈ T, p := by
      refine ⟨∏ p ∈ T \ S, p, ?_⟩
      rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSp]
    exact Nat.mem_divisors.mpr ⟨hdvd, hne⟩
  calc 2 ^ T.card = T.powerset.card := (Finset.card_powerset T).symm
    _ = (T.powerset.image (fun S => ∏ p ∈ S, p)).card := hcard.symm
    _ ≤ (∏ p ∈ T, p).divisors.card := Finset.card_le_card hsub
/-! ## 8. 调和数锚点（step 4 的 `(1 + log Q)²` 来源） -/

/-- `Icc 1 Q` 上的倒数和 = Mathlib 的调和数（ℝ 化）。 -/
theorem sum_Icc_one_div_eq_harmonic (Q : ℕ) :
    (∑ d ∈ Finset.Icc 1 Q, ((d : ℕ) : ℝ)⁻¹) = (harmonic Q : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rfl

/-- `∑_{d ∈ Icc 1 Q} 1/d ≤ 1 + log Q`。 -/
theorem sum_Icc_one_div_le_one_add_log (Q : ℕ) :
    (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℕ)) ≤ 1 + Real.log (Q : ℕ) := by
  have h : (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d : ℕ)) = (harmonic Q : ℝ) := by
    rw [← sum_Icc_one_div_eq_harmonic]
    exact Finset.sum_congr rfl fun d _ => by rw [one_div]
  rw [h]
  exact harmonic_le_one_add_log Q
/-- step 4 的落盘：`∑_T τ(∏T)/(∏T) ≤ ∑_{d ∈ Icc 1 ⌊N^θ⌋} τ(d)/d`（`T ↦ ∏T` 单射 + 非负项集和单调）。 -/
theorem sum_tau_div_le_sum_Icc {θ : ℝ} (hθ : (100 / 1149 : ℝ) < θ) {N : ℕ} (hN : 2 ≤ N) :
    (∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
        (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)),
        ((∏ p ∈ T, p).divisors.card : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ))
      ≤ ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, (d.divisors.card : ℝ) / (d : ℝ) := by
  set S : Finset (Finset ℕ) := (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
      (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)) with hS
  have hinj : Set.InjOn (fun T => (∏ p ∈ T, p : ℕ)) (S : Set (Finset ℕ)) := by
    intro T hT T' hT' heq
    refine prod_injOn_of_prime
      (fun p hp => (mem_siftPrimes (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hp)).1)
      (fun p hp => (mem_siftPrimes (Finset.mem_powerset.mp (Finset.mem_filter.mp hT').1 hp)).1) heq
  rw [← Finset.sum_image (f := fun (d : ℕ) => (d.divisors.card : ℝ) / (d : ℝ)) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro d hd
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hd
    have hsub : T ⊆ ChenCore.siftPrimes N 1 (s1Level N) :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hD : BuchstabSwitching.DMinus ((N : ℝ) ^ θ) T := (Finset.mem_filter.mp hT).2
    have hlevel : ∀ p ∈ T, (p : ℝ) ≤ (N : ℝ) ^ θ := fun p hp =>
      (mem_siftPrimes_le (le_of_lt (s1Level_pos (by omega : 1 ≤ N))) (hsub hp)).trans
        (s1Level_le_rpow N hθ (by omega : 1 ≤ N))
    have hle : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) := by
      simpa [Nat.cast_prod] using
        prod_le_floor_pow_of_dminus (by linarith : (0 : ℝ) < θ) hN hD hlevel
    have hle' : (∏ p ∈ T, p) ≤ ⌊(N : ℝ) ^ θ⌋₊ := by exact_mod_cast hle
    have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (mem_siftPrimes (hsub hp)).1.pos
    exact Finset.mem_Icc.mpr ⟨hpos, hle'⟩
  · intro d _ _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-! ## 9. step 4 的解析核：`∑_{d≤Q} τ(d)/d ≤ (1+log Q)²`（双计数） -/

/-- 固定 `a ≥ 1`：`a` 的倍数 `d ≤ Q` 上的 `1/d` 和被 `(1/a)·H_Q` 控制
（`d = a*m ↦ m` 单射 + 非负项集和单调 + 提出 `1/a`）。 -/
theorem sum_filter_dvd_one_div_le (Q a : ℕ) (ha : 1 ≤ a) :
    (∑ d ∈ (Finset.Icc 1 Q).filter (fun d => a ∣ d), (1 : ℝ) / (d : ℕ))
      ≤ (1 / (a : ℝ)) * (∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / (m : ℕ)) := by
  have hsub : (Finset.Icc 1 Q).filter (fun d => a ∣ d) ⊆ (Finset.Icc 1 Q).image (fun m => a * m) := by
    intro d hd
    obtain ⟨hdQ, had⟩ := Finset.mem_filter.mp hd
    obtain ⟨m, rfl⟩ := had
    have hd1 : 1 ≤ a * m := (Finset.mem_Icc.mp hdQ).1
    have hdQ' : a * m ≤ Q := (Finset.mem_Icc.mp hdQ).2
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmp
      · rw [hm0, Nat.mul_zero] at hd1; omega
      · exact hmp
    have hmQ : m ≤ Q := by
      calc m = 1 * m := (one_mul m).symm
        _ ≤ a * m := Nat.mul_le_mul_right m ha
        _ ≤ Q := hdQ'
    exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmQ⟩, rfl⟩
  have hinj : Set.InjOn (fun m : ℕ => a * m) ((Finset.Icc 1 Q : Finset ℕ) : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.mul_left_cancel (by omega : 0 < a) hxy
  calc (∑ d ∈ (Finset.Icc 1 Q).filter (fun d => a ∣ d), (1 : ℝ) / (d : ℕ))
      ≤ ∑ d ∈ (Finset.Icc 1 Q).image (fun m => a * m), (1 : ℝ) / (d : ℕ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
          div_nonneg zero_le_one (Nat.cast_nonneg _)
    _ = ∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / ((a * m : ℕ) : ℝ) := by
        rw [Finset.sum_image (f := fun (d : ℕ) => (1 : ℝ) / (d : ℕ)) hinj]
    _ = (1 / (a : ℝ)) * ∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / (m : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hc : ((a * m : ℕ) : ℝ) = (a : ℝ) * (m : ℝ) := by push_cast; ring
        rw [hc]
        have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        field_simp

/-- `τ(d)/d = ∑_{a ∣ d} 1/d`（`d ≥ 1`）。 -/
theorem tau_div_eq_sum_divisors (d : ℕ) (hd : 1 ≤ d) :
    (d.divisors.card : ℝ) / (d : ℝ) = ∑ a ∈ d.divisors, (1 : ℝ) / (d : ℕ) := by
  rw [div_eq_mul_inv, Finset.sum_const, nsmul_eq_mul]
  congr 1
  simp [one_div]

/-- `d ≥ 1` 时 `d.divisors ⊆ (Icc 1 Q).filter (· ∣ d)`（`Q ≥ d`）。 -/
theorem divisors_subset_filter_dvd {d Q : ℕ} (hd : d ∈ Finset.Icc 1 Q) :
    d.divisors ⊆ (Finset.Icc 1 Q).filter (fun a => a ∣ d) := by
  intro a ha
  obtain ⟨had, hne⟩ := Nat.mem_divisors.mp ha
  have hdpos : 0 < d := by
    have := (Finset.mem_Icc.mp hd).1; omega
  have hapos : 0 < a := Nat.pos_of_dvd_of_pos had hdpos
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hapos, le_trans (Nat.le_of_dvd hdpos had) (Finset.mem_Icc.mp hd).2⟩, had⟩

/-- **step 4 的解析核**：`∑_{d ∈ Icc 1 Q} τ(d)/d ≤ (∑ 1/d)² ≤ (1+log Q)²`。 -/
theorem sum_tau_div_le_sq (Q : ℕ) :
    (∑ d ∈ Finset.Icc 1 Q, (d.divisors.card : ℝ) / (d : ℝ)) ≤ (1 + Real.log (Q : ℕ)) ^ 2 := by
  have hHnn : 0 ≤ ∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / (m : ℕ) :=
    Finset.sum_nonneg fun m _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hH : (∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / (m : ℕ)) ≤ 1 + Real.log (Q : ℕ) :=
    sum_Icc_one_div_le_one_add_log Q
  have step1 : (∑ d ∈ Finset.Icc 1 Q, (d.divisors.card : ℝ) / (d : ℝ))
      = ∑ d ∈ Finset.Icc 1 Q, ∑ a ∈ d.divisors, (1 : ℝ) / (d : ℕ) := by
    refine Finset.sum_congr rfl fun d hd => tau_div_eq_sum_divisors d (Finset.mem_Icc.mp hd).1
  have step2 : (∑ d ∈ Finset.Icc 1 Q, ∑ a ∈ d.divisors, (1 : ℝ) / (d : ℕ))
      = ∑ a ∈ Finset.Icc 1 Q, ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => a ∣ d), (1 : ℝ) / (d : ℕ) := by
    have h1 : ∀ d ∈ Finset.Icc 1 Q,
        (∑ a ∈ d.divisors, (1 : ℝ) / (d : ℕ))
          = ∑ a ∈ Finset.Icc 1 Q, if a ∣ d then (1 : ℝ) / (d : ℕ) else 0 := by
      intro d hd
      have hset : d.divisors = (Finset.Icc 1 Q).filter (fun a => a ∣ d) := by
        apply Finset.ext
        intro a
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨had, hne⟩
          have hdpos : 0 < d := by
            have := (Finset.mem_Icc.mp hd).1; omega
          exact ⟨⟨Nat.pos_of_dvd_of_pos had hdpos,
            le_trans (Nat.le_of_dvd hdpos had) (Finset.mem_Icc.mp hd).2⟩, had⟩
        · rintro ⟨-, had⟩
          exact ⟨had, by have := (Finset.mem_Icc.mp hd).1; omega⟩
      rw [hset, ← Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
  calc (∑ d ∈ Finset.Icc 1 Q, (d.divisors.card : ℝ) / (d : ℝ))
      = ∑ d ∈ Finset.Icc 1 Q, ∑ a ∈ d.divisors, (1 : ℝ) / (d : ℕ) := step1
    _ = ∑ a ∈ Finset.Icc 1 Q, ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => a ∣ d), (1 : ℝ) / (d : ℕ) := step2
    _ ≤ ∑ a ∈ Finset.Icc 1 Q, (1 / (a : ℝ)) * (∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / (m : ℕ)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        exact sum_filter_dvd_one_div_le Q a (Finset.mem_Icc.mp ha).1
    _ = (∑ a ∈ Finset.Icc 1 Q, (1 / (a : ℝ))) * (∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / (m : ℕ)) := by
        rw [Finset.sum_mul]
    _ ≤ (1 + Real.log (Q : ℕ)) * (1 + Real.log (Q : ℕ)) := by
        have hA : (∑ a ∈ Finset.Icc 1 Q, (1 / (a : ℝ))) = ∑ a ∈ Finset.Icc 1 Q, (1 : ℝ) / (a : ℕ) :=
          Finset.sum_congr rfl fun a _ => by norm_num
        rw [hA]
        have hlog : (0 : ℝ) ≤ 1 + Real.log (Q : ℕ) := by
          rcases Q with _ | Q'
          · simp [Real.log_zero]
          · have : (0 : ℝ) ≤ Real.log ((Q' + 1 : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le Q'))
            linarith
        exact mul_le_mul hH hH hHnn hlog
    _ = (1 + Real.log (Q : ℕ)) ^ 2 := by ring
/-- `1/φ(∏T) ≤ τ(∏T)/(∏T)`（素数集 `T` 的元素 `> 2`）。 -/
theorem inv_totient_le_tau_div {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (h2 : ∀ p ∈ T, 2 < p) :
    (1 : ℝ) / (((∏ p ∈ T, p).totient : ℕ) : ℝ)
      ≤ ((∏ p ∈ T, p).divisors.card : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ) := by
  have hprodpos : (0 : ℝ) < ((∏ p ∈ T, p : ℕ) : ℝ) :=
    by exact_mod_cast Finset.prod_pos (fun p hp => (hT p hp).pos)
  have hcast : ((∏ p ∈ T, p : ℕ) : ℝ) = ∏ p ∈ T, (p : ℝ) := by rw [Nat.cast_prod]
  have hinv := inv_totient_prod_le_two_pow_div T hT h2
  rw [← hcast] at hinv
  have hle : ((2 : ℝ) ^ T.card) ≤ ((∏ p ∈ T, p).divisors.card : ℝ) :=
    by exact_mod_cast two_pow_card_le_divisors_card hT
  exact hinv.trans (div_le_div_of_nonneg_right hle hprodpos.le)

/-- **step 4**：`∑_T (1/φ(∏T))·apError N 1 ≤ (1+log⌊N^θ⌋)²·apError N 1`。 -/
theorem sum_inv_totient_mul_le_sq {θ : ℝ} (hθ : (100 / 1149 : ℝ) < θ) {N : ℕ} (hN : 2 ≤ N) :
    (∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
        (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)),
        (1 / (((∏ p ∈ T, p).totient : ℕ) : ℝ)) * apError N 1)
      ≤ (1 + Real.log (⌊(N : ℝ) ^ θ⌋₊ : ℕ)) ^ 2 * apError N 1 := by
  have hae : 0 ≤ apError N 1 := apError_nonneg N 1
  have hstep1 : (∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
        (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)),
        (1 / (((∏ p ∈ T, p).totient : ℕ) : ℝ)) * apError N 1)
      ≤ ∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
        (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)),
        (((∏ p ∈ T, p).divisors.card : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * apError N 1 := by
    refine Finset.sum_le_sum fun T hT => ?_
    have hsub : T ⊆ ChenCore.siftPrimes N 1 (s1Level N) :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    exact mul_le_mul_of_nonneg_right
      (inv_totient_le_tau_div (fun p hp => (mem_siftPrimes (hsub hp)).1)
        (fun p hp => (mem_siftPrimes (hsub hp)).2.1)) hae
  calc (∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
        (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)),
        (1 / (((∏ p ∈ T, p).totient : ℕ) : ℝ)) * apError N 1)
      ≤ ∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
        (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)),
        (((∏ p ∈ T, p).divisors.card : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) * apError N 1 := hstep1
    _ = ((∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
        (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)),
        ((∏ p ∈ T, p).divisors.card : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ))) * apError N 1 := by
        rw [Finset.sum_mul]
    _ ≤ (∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, (d.divisors.card : ℝ) / (d : ℝ)) * apError N 1 :=
        mul_le_mul_of_nonneg_right (sum_tau_div_le_sum_Icc hθ hN) hae
    _ ≤ (1 + Real.log (⌊(N : ℝ) ^ θ⌋₊ : ℕ)) ^ 2 * apError N 1 :=
        mul_le_mul_of_nonneg_right (sum_tau_div_le_sq _) hae
/-- `x^4 * x^(-(n+4)) = x^(-n)`。 -/
theorem rpow_four_mul_rpow_neg_add_four {x : ℝ} (hx : 0 < x) (n : ℝ) :
    x ^ 4 * x ^ (-(n + 4)) = x ^ (-n) := by
  rw [← Real.rpow_natCast x 4, ← Real.rpow_add hx]
  congr 1
  ring

/-- 对 `θ ≤ 1`：`(1 + log⌊N^θ⌋)² ≤ (log N)⁴`（`N` 充分大）。 -/
theorem eventually_log_level_sq_le_log_pow_four {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∀ᶠ N : ℕ in atTop,
      (1 + Real.log (⌊(N : ℝ) ^ θ⌋₊ : ℕ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 4 := by
  have hlog2ev : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 3, hlog2ev] with N hN hlog2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ θ := Real.one_le_rpow hN1 hθ.le
  have hQ1 : 1 ≤ ⌊(N : ℝ) ^ θ⌋₊ := Nat.le_floor (by simpa using hpow1)
  have hQle : ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
    have hstep : ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ θ :=
      Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) θ))
    have hθ1' : (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hθ1
    rw [Real.rpow_one] at hθ1'
    linarith
  have hQpos : (0 : ℝ) < ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) := by
    have : (0 : ℕ) < ⌊(N : ℝ) ^ θ⌋₊ := by omega
    exact_mod_cast this
  have hlog_le : Real.log ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hQpos hQle
  have hone1 : 1 + Real.log ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
  have hone2 : (0 : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
  have hone0 : (0 : ℝ) ≤ 1 + Real.log ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) ≤ Real.log ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hQ1)
    linarith
  have hsquares : (1 + Real.log ((⌊(N : ℝ) ^ θ⌋₊ : ℕ) : ℝ)) ^ 2
      ≤ (1 + Real.log (N : ℝ)) ^ 2 := by
    nlinarith [mul_le_mul hone1 hone1 hone0 hone2]
  have hfac : (Real.log (N : ℝ)) ^ 4 - (1 + Real.log (N : ℝ)) ^ 2
      = ((Real.log (N : ℝ)) ^ 2 - Real.log (N : ℝ) - 1) * ((Real.log (N : ℝ)) ^ 2 + Real.log (N : ℝ) + 1) := by
    ring
  have hf1 : (0 : ℝ) < (Real.log (N : ℝ)) ^ 2 - Real.log (N : ℝ) - 1 := by nlinarith [hlog2]
  have hf2 : (0 : ℝ) < (Real.log (N : ℝ)) ^ 2 + Real.log (N : ℝ) + 1 := by nlinarith [hlog2]
  linarith [mul_pos hf1 hf2, hfac]

/-- **step 5**：`ApDistributionSum θ → SieveRemainderBound θ`（`θ ≤ 1`）。 -/
theorem sieveRemainderBound_of_apDistributionSum {θ : ℝ} (hθ : (100 / 1149 : ℝ) < θ)
    (hθ1 : θ ≤ 1) (h : ApDistributionSum θ) : SieveRemainderBound θ := by
  intro A hA
  obtain ⟨C₁, hC₁pos, hC₁⟩ := eventually_sum_apError_le hθ h (A := A + 4) (by linarith)
  obtain ⟨C₂, hC₂pos, hC₂⟩ := h (A + 4) (by linarith)
  refine ⟨C₁ + C₂ + 1, by linarith, ?_⟩
  have hlog2ev : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)
  filter_upwards [hC₁, hC₂, eventually_ge_atTop 2, hlog2ev,
    eventually_log_level_sq_le_log_pow_four (by linarith : (0 : ℝ) < θ) hθ1] with N hA_sum hA_weighted hN hlog2 hlog4
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogNpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hQ1 : 1 ≤ ⌊(N : ℝ) ^ θ⌋₊ := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    exact Nat.le_floor (by simpa using (Real.one_le_rpow hN1 (by linarith : (0 : ℝ) ≤ θ)))
  have hd1 : (1 : ℕ) ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, hQ1⟩
  have hsingle : apError N 1 ≤ ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, weightedApError N d := by
    have heq : apError N 1 = weightedApError N 1 := by
      unfold weightedApError
      rw [Nat.divisors_one]
      norm_num
    rw [heq]
    exact Finset.single_le_sum (f := fun d => weightedApError N d)
      (fun i _ => weightedApError_nonneg N i) hd1
  have hAp1 : apError N 1 ≤ C₂ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + 4)) := hsingle.trans hA_weighted
  have hsplit : sieveRemainder θ N
      ≤ (∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
          (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)), apError N (∏ p ∈ T, p))
        + ∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
          (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)),
          (1 / (((∏ p ∈ T, p).totient : ℕ) : ℝ)) * apError N 1 := by
    refine (sieveRemainder_le_sum_apError θ N).trans ?_
    rw [Finset.sum_add_distrib]
  have hstepB := sum_inv_totient_mul_le_sq (θ := θ) hθ (N := N) (by omega : 2 ≤ N)
  have hmul4 : (Real.log (N : ℝ)) ^ 4 * (Real.log (N : ℝ)) ^ (-(A + 4))
      = (Real.log (N : ℝ)) ^ (-A) := rpow_four_mul_rpow_neg_add_four hlogNpos A
  have hLpos : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ (-(A + 4)) := le_of_lt (Real.rpow_pos_of_pos hlogNpos _)
  have hTpos : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ (-A) := le_of_lt (Real.rpow_pos_of_pos hlogNpos _)
  have hLET : (Real.log (N : ℝ)) ^ (-(A + 4)) ≤ (Real.log (N : ℝ)) ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  calc sieveRemainder θ N
      ≤ (∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
          (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)), apError N (∏ p ∈ T, p))
        + ∑ T ∈ (ChenCore.siftPrimes N 1 (s1Level N)).powerset.filter
          (BuchstabSwitching.DMinus ((N : ℝ) ^ θ)),
          (1 / (((∏ p ∈ T, p).totient : ℕ) : ℝ)) * apError N 1 := hsplit
    _ ≤ C₁ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + 4))
        + (1 + Real.log (⌊(N : ℝ) ^ θ⌋₊ : ℕ)) ^ 2 * apError N 1 := add_le_add hA_sum hstepB
    _ ≤ C₁ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + 4))
        + (1 + Real.log (⌊(N : ℝ) ^ θ⌋₊ : ℕ)) ^ 2
          * (C₂ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + 4))) := by
        gcongr
    _ ≤ C₁ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + 4))
        + (Real.log (N : ℝ)) ^ 4 * (C₂ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + 4))) := by
        gcongr
    _ = C₁ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + 4))
        + C₂ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
        have hprod : (Real.log (N : ℝ)) ^ 4 * (C₂ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + 4)))
            = C₂ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
          calc (Real.log (N : ℝ)) ^ 4 * (C₂ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + 4)))
              = C₂ * (N : ℝ) * ((Real.log (N : ℝ)) ^ 4 * (Real.log (N : ℝ)) ^ (-(A + 4))) := by ring
            _ = C₂ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by rw [hmul4]
        rw [hprod]
    _ ≤ C₁ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A)
        + C₂ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
        have hle : C₁ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + 4))
            ≤ C₁ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
          calc C₁ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(A + 4))
              = (C₁ * (N : ℝ)) * (Real.log (N : ℝ)) ^ (-(A + 4)) := by ring
            _ ≤ (C₁ * (N : ℝ)) * (Real.log (N : ℝ)) ^ (-A) :=
                mul_le_mul_of_nonneg_left hLET (by positivity)
        linarith
    _ ≤ (C₁ + C₂ + 1) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) := by
        have hNT : (0 : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-A) :=
          mul_nonneg (le_of_lt hNpos) hTpos
        nlinarith [hNT]
/-! ## 5. 状态与剩余缺口（2026-12-12 晚）

本文件已把上级的 ①→⑤ 全链证通（真证，无 sorry）：

1. `sieveRemainder_eq_powerset_sum`、`sieveRemainder_le_sum_apError`：BJS 剩余项按 powerset 求和并拆成
   `apError N (∏T) + (1/φ(∏T))·apError N 1`；
2. step 1-3：`sum_apError_le_sum_weightedApError`、`two_pow_card_le_divisors_card`（`2^{|T|} ≤ τ(∏T)`）、
   `eventually_sum_apError_le`（取 `ApDistributionSum θ` 的 A 档）；
3. `one_div_pred_le_two_div` … `prod_one_div_pred_le_prod_two_div`、`inv_totient_prod_le_two_pow_div`、
   `inv_totient_le_tau_div`：`1/φ(∏T) ≤ τ(∏T)/(∏T)`；
4. step 4：`sum_tau_div_le_sum_Icc`、`sum_tau_div_le_sq`（`∑_{d≤Q} τ(d)/d ≤ (1+log Q)²`，双计数 +
   `harmonic_le_one_add_log`）、`sum_inv_totient_mul_le_sq`；
5. step 5：`sieveRemainderBound_of_apDistributionSum : 100/1149 < θ → θ ≤ 1 → ApDistributionSum θ →
   SieveRemainderBound θ`（`A' = A − 4`；log 记账用 `rpow_four_mul_rpow_neg_add_four` 与
   `eventually_log_level_sq_le_log_pow_four`）。

**剩余（step 6，本轮未做，缺口是接线不是数学）**：`SieveRemainderBound θ` →
`s1LowerBound_of_apDistributionSum`。仓库里 BJS 的 `lower_explicit` 给的是 `S1of` 的下界
（主项 − 剩余项，`Conjectures/Goldbach/ChenProgressionsNThirtieth/BjsBridge.lean` 一线），
而本文件的 `sieveRemainder θ N` 是 `riRemMinus (aSet N) (fun _ => 1) (gProd chenG) Q P' D`。
缺的那一行是把两者口径对齐、拼出形如 `S1of N ≥ 主项 − sieveRemainder θ N` 的引理；
接上后由 `S1MainTermAsymptotic.lean` 的 `tendsto_s1MainTerm_ratio` / `s1MainTermGap_of_const`
即可完成 step 6。
-/

end Li2026