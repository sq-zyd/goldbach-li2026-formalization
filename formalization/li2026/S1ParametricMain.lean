/-
Copyright (c) 2026 The Goldbach contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Goldbach contributors
-/
import Conjectures.Goldbach.Li2026.S1Parametric

/-!
# `S₁` 参数化剩余项：从线性筛剩余到等差数列误差

`S1Parametric.sieveRemainder θ N` 是 BJS 线性筛在水平 `θ` 的剩余项
`riRemMinus (aSet N) 1 (gProd chenG) ∅ (siftPrimes N 1 (s1Level N)) (N^θ)`，
即对 `T ⊆ P'`（满足 `DMinus (N^θ)`）求 `|sieveRem (aSet N) 1 (gProd chenG) (∏ p ∈ T, p)|` 之和。

本文件把被求和的每一项**精确**改写为两项等差数列误差之差：

`sieveRem d = (A_d - li2 N / φ(d)) - (1 / φ(d)) * (A_1 - li2 N)`，

其中 `A_d = primeAPCount N d (N % d)` 是 `𝒜 = {N - p : p ≤ N 素数}` 中被 `d` 整除的个数，
`A_1 = primeAPCount N 1 0 = #𝒜`，`φ` 是 Euler 函数。这一步用到

* `aSet N` 是 `p ↦ N - p` 在素数上的像（`p ≤ N` 时单射），
* `d ∣ N - p ↔ p % d = N % d`（`p ≤ N`，`d > 0`），
* `gProd chenG (∏ p ∈ T, p) = 1 / φ(∏ p ∈ T, p)`（`T` 中元素都是大于 `2` 的素数）。

## 覆盖范围（本文件证到什么程度）

`|sieveRem d| ≤ apError N d + (1/φ(d)) * apError N 1` 这一步需要
`primeAPError N d ≤ apError N d = max 0 (maxPrimeAPError N d)`，而 `maxPrimeAPError` 是
`sSup` 且 `PrimeBV.olean` 在本地不存在（`PrimeBV.primeAPError_le_maxPrimeAPError` 无法 import），
故本文件**没有**包含这一步，见文件末尾的「还差什么」。
-/

namespace Li2026

open Finset

/-! ## 1. `gProd chenG` 在无平方素数积上等于 `1 / φ` -/

/-- 有限个大于 `2` 的素数之积 `d = ∏ p ∈ T, p` 满足
`gProd chenG d = 1 / φ(d)`（`chenG p = 1/(p-1)`，且 `d` 无平方因子、素因子恰为 `T`）。

陈述与证明来自 `GuptaMurty1984ArtinPrimitiveRootFiniteSet.lean:1166` 的同名 `private` 引理
（那里不可 import，故在此重建）。 -/
theorem gProd_chenG_eq_inv_totient {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime ∧ 2 < q) :
    BuchstabSwitching.gProd ChenCore.chenG (∏ q ∈ T, q) = 1 / (((∏ q ∈ T, q).totient : ℕ) : ℝ) := by
  induction T using Finset.induction_on with
  | empty =>
      simp [BuchstabSwitching.gProd]
  | insert q s hqs ih =>
      have hq := hT q (Finset.mem_insert_self q s)
      have hs : ∀ r ∈ s, r.Prime ∧ 2 < r := fun r hr => hT r (Finset.mem_insert_of_mem hr)
      have hcop : Nat.Coprime q (∏ r ∈ s, r) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hrp := (hs r hr).1
        exact (Nat.Prime.coprime_iff_not_dvd hq.1).mpr fun hd =>
          hqs (((Nat.prime_dvd_prime_iff_eq hq.1 hrp).mp hd) ▸ hr)
      have hs_ne : ∏ r ∈ s, r ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r hr => (hs r hr).1.ne_zero
      rw [Finset.prod_insert hqs, Nat.totient_mul hcop, Nat.totient_prime hq.1]
      unfold BuchstabSwitching.gProd
      rw [Nat.primeFactors_mul hq.1.ne_zero hs_ne, hq.1.primeFactors]
      have hnotmem : q ∉ (∏ r ∈ s, r).primeFactors := by
        intro hmem
        have hd := Nat.dvd_of_mem_primeFactors hmem
        exact (Nat.Prime.coprime_iff_not_dvd hq.1).mp hcop hd
      rw [Finset.union_comm, Finset.union_singleton, Finset.prod_insert hnotmem]
      have ih' : ∏ p ∈ (∏ r ∈ s, r).primeFactors, ChenCore.chenG p =
          1 / (((∏ r ∈ s, r).totient : ℕ) : ℝ) := ih hs
      rw [ih']
      simp only [ChenCore.chenG, hq.2, ↓reduceIte]
      have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := Nat.cast_sub hq.1.one_le
      push_cast
      rw [hq1, one_div_mul_one_div]

/-! ## 2. `𝒜 = aSet N` 的整除计数就是等差数列素数计数 -/

/-- 对 `p ≤ N`，`d` 整除 `N - p` 当且仅当 `p` 与 `N` 模 `d` 同余。 -/
theorem dvd_sub_iff_mod_eq {N p d : ℕ} (hp : p ≤ N) :
    d ∣ N - p ↔ Nat.mod p d = Nat.mod N d := by
  constructor
  · intro h
    have h0 : Nat.mod (N - p) d = 0 := Nat.mod_eq_zero_of_dvd h
    have hsplit : N - p + p = N := Nat.sub_add_cancel hp
    calc Nat.mod p d = Nat.mod (Nat.mod (N - p) d + Nat.mod p d) d := by
          rw [h0, Nat.zero_add]
          exact (Nat.mod_mod p d).symm
      _ = Nat.mod ((N - p) + p) d := (Nat.add_mod _ _ _).symm
      _ = Nat.mod N d := by rw [hsplit]
  · intro h
    exact (Nat.modEq_iff_dvd' hp).mp (show p ≡ N [MOD d] from h)

/-- `primeAPCount` 就是 `Icc 1 N` 里满足同余条件的素数个数（按定义展开）。 -/
theorem primeAPCount_eq_card_filter (N d : ℕ) :
    ChenCore.primeAPCount (N : ℝ) d (Nat.mod N d)
      = ((Icc 1 N).filter (fun p => p.Prime ∧ Nat.mod p d = Nat.mod N d)).card := by
  unfold ChenCore.primeAPCount
  rw [Nat.floor_natCast]

/-- `𝒜 = aSet N` 中被 `d` 整除的元素个数（即线性筛的 `sieveDivMass`）等于
等差数列 `N mod d` 中的素数个数 `primeAPCount N d (N % d)`。 -/
theorem sieveDivMass_aSet_eq_primeAPCount (N d : ℕ) (_hd : 0 < d) :
    BuchstabSwitching.sieveDivMass (aSet N) (fun _ => 1) d
      = (ChenCore.primeAPCount (N : ℝ) d (Nat.mod N d) : ℝ) := by
  rw [BuchstabSwitching.sieveDivMass_const_one]
  have hcard : ((Icc 1 N).filter (fun p => p.Prime ∧ Nat.mod p d = Nat.mod N d)).card
      = ((aSet N).filter (fun n => d ∣ n)).card := by
    refine Finset.card_bij (fun p _ => N - p) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hpP, hpm⟩ := Finset.mem_filter.mp hp
      have hpN : p ≤ N := (Finset.mem_Icc.mp hp1).2
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [aSet_mem]
        exact ⟨p, hpP, hpN, rfl⟩
      · exact (dvd_sub_iff_mod_eq hpN).mpr hpm
    · intro p1 hp1 p2 hp2 heq
      have h1 : p1 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
      have h2 : p2 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).2
      omega
    · intro b hb
      obtain ⟨hbm, hbd⟩ := Finset.mem_filter.mp hb
      obtain ⟨p, hpP, hpN, hpb⟩ := aSet_mem.mp hbm
      refine ⟨p, ?_, hpb.symm⟩
      have hp1le : 1 ≤ p := le_trans (by norm_num) hpP.two_le
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1le, hpN⟩, hpP, ?_⟩
      exact (dvd_sub_iff_mod_eq hpN).mp (hpb ▸ hbd)
  rw [← hcard]
  congr 1
  exact (primeAPCount_eq_card_filter N d).symm

/-- `𝒜 = aSet N` 的总量：`sieveMass (aSet N) 1 = primeAPCount N 1 0`。 -/
theorem sieveMass_aSet_eq_primeAPCount (N : ℕ) :
    BuchstabSwitching.sieveMass (aSet N) (fun _ => 1) = (ChenCore.primeAPCount (N : ℝ) 1 0 : ℝ) := by
  rw [BuchstabSwitching.sieveMass_const_one]
  have h := sieveDivMass_aSet_eq_primeAPCount N 1 one_pos
  have h1 : Nat.mod N 1 = 0 := Nat.mod_one N
  rw [BuchstabSwitching.sieveDivMass_const_one, h1] at h
  simpa using h

/-! ## 3. `sieveRem` 的精确改写 -/

/-- **缺口 A 的逐项核心**：`sieveRem` 在 `d = ∏ p ∈ T, p` 处等于两项等差数列误差之差。 -/
theorem sieveRem_aSet_eq (N : ℕ) {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime ∧ 2 < q) :
    BuchstabSwitching.sieveRem (aSet N) (fun _ => 1)
        (BuchstabSwitching.gProd ChenCore.chenG) (∏ q ∈ T, q)
      = ((ChenCore.primeAPCount (N : ℝ) (∏ q ∈ T, q) (Nat.mod N (∏ q ∈ T, q)) : ℝ)
            - ChenCore.li2 (N : ℝ) / (((∏ q ∈ T, q).totient : ℕ) : ℝ))
          - (1 / (((∏ q ∈ T, q).totient : ℕ) : ℝ))
              * ((ChenCore.primeAPCount (N : ℝ) 1 0 : ℝ) - ChenCore.li2 (N : ℝ)) := by
  have hd : 0 < ∏ q ∈ T, q := Finset.prod_pos fun q hq => (hT q hq).1.pos
  rw [BuchstabSwitching.sieveRem, gProd_chenG_eq_inv_totient hT,
    sieveDivMass_aSet_eq_primeAPCount N _ hd, sieveMass_aSet_eq_primeAPCount]
  ring

/-! ## 4. 缺口 B 的逐素数原料：`√p ≤ p - 1` -/

/-- 素数 `p > 2` 满足 `√p ≤ p - 1`（即 `p ≤ (p-1)²`）。这是
`φ(d) = ∏_{p∣d}(p-1) ≥ ∏_{p∣d} √p = √d` 的逐素数版本，
用于把 `d = ∏ p ∈ T, p` 上的 `1/φ(d)` 压成 `1/√d`。 -/
theorem sqrt_le_prime_sub_one {p : ℕ} (_hp : p.Prime) (hp2 : 2 < p) :
    Real.sqrt (p : ℝ) ≤ (p : ℝ) - 1 := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    have : 3 ≤ p := hp2
    exact_mod_cast this
  have hnn : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have hsq : (p : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  calc Real.sqrt (p : ℝ) ≤ Real.sqrt (((p : ℝ) - 1) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |(p : ℝ) - 1| := Real.sqrt_sq_eq_abs ((p : ℝ) - 1)
    _ = (p : ℝ) - 1 := abs_of_nonneg hnn

/-- 有限个大于 `2` 的素数之积 `d = ∏ p ∈ T, p` 满足 `√d ≤ ∏ p ∈ T, (p-1) = φ(d)`。 -/
theorem prod_sqrt_le_prod_prime_sub_one {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime ∧ 2 < q) :
    ∏ q ∈ T, Real.sqrt (q : ℝ) ≤ ∏ q ∈ T, ((q : ℝ) - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have haT : a.Prime ∧ 2 < a := hT a (Finset.mem_insert_self a s)
      have hsT : ∀ q ∈ s, q.Prime ∧ 2 < q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
      have h1 : Real.sqrt (a : ℝ) ≤ (a : ℝ) - 1 := sqrt_le_prime_sub_one haT.1 haT.2
      have h3 : (0 : ℝ) ≤ ∏ q ∈ s, Real.sqrt (q : ℝ) :=
        Finset.prod_nonneg fun q _ => Real.sqrt_nonneg (q : ℝ)
      have h4 : (0 : ℝ) ≤ (a : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (a : ℝ) := by
          have : 3 ≤ a := haT.2
          exact_mod_cast this
        linarith
      exact mul_le_mul h1 (ih hsT) h3 h4

/-! ## 5. 还差什么（本文件到此为止，缺的是下面几步） -/

/-
缺口 A 剩三行（都在 `sieveRem_aSet_eq` 之后）：

1. `gcd (N % d) d = 1`。`primeAPError N d` 是对**互素**的 `c` 取的
   `sup'`（`ChenCore.Core.lean:107`：`(range q).filter (Nat.Coprime · q)`），
   而 `sieveRem_aSet_eq` 里的 `A_d = primeAPCount N d (N % d)` 用的是
   `c = N % d`。要把 `|A_d - li2 N / φ(d)|` 压到 `primeAPError N d`，必须
   `Nat.Coprime (N % d) d`。对单元素 `T = {p}`：由 `siftPrimes`（`Core.lean:61`）
   的 `¬ p ∣ N * d` 得 `p ∤ N`、`p > 2`，故 `gcd (N % p) p = 1`。一般 `d` 需
   `d` 无平方且 `(d, 2N) = 1`——这正是 BJS 桥（`BjsBridge.lower_explicit`，
   `ChenProgressionsNThirtieth/BjsBridge.lean:34`）里对 `d ∈ DMinus` 的假设。

2. `primeAPError N d ≤ apError N d`。`apError N d = max 0 (maxPrimeAPError N d)`
   （`S1Parametric.lean:69`），`maxPrimeAPError X d = sSup (image (primeAPError · d) (Icc 0 X))`
   （`Core.lean:113`）。需要
   * `BddAbove (Set.image (fun x => primeAPError x d) (Set.Icc 0 N))`，
   * `primeAPError N d ≤ maxPrimeAPError N d`（即 `le_csSup`，`x = N ∈ Icc 0 N`）。
   仓库里这两个引理叫 `PrimeBV.bddAbove_primeAPError_image`、`PrimeBV.primeAPError_le_maxPrimeAPError`
   （`ChenProgressionsNThirtieth/PrimeBV.lean:120,140`），但**本机没有 `PrimeBV.olean`**
   （`PrimeBV.lean` 依赖 `Conjectures.TwinPrimes.UnconditionalShort`，后者也无 olean），
   所以本文件**没有**把它们抄进来。抄进来只需再补 `PrimeBV.primeAPError_le_trivial`
   （要用 `primeAPCount_le_floor`、`li2_nonneg`、`li2_le_div_log_two`，三个也都在 `PrimeBV.lean` 里）。

3. 三角不等式与求和：逐项得
   `|sieveRem d| ≤ apError N d + (1/φ d) * apError N 1`，
   再对 `T` 求和。求和侧需要
   * `T ↦ ∏ p ∈ T, p` 在 `{T : ∀ p ∈ T, p ∈ siftPrimes N 1 (s1Level N)}` 上**单射**
     （素数分解唯一），故和可改写为 `∑_{d ∈ D} |sieveRem d|`，`D` 是 `P'` 的子集积集合；
   * `d = ∏ p ∈ T, p` 满足 `d ≤ (N:ℝ)^θ`（`DMinus` 条件），且 `d` 无平方；
   * 把 `∑_{d ∈ D} (1/φ d)` 压成 `(1 + log (N^θ))^2`（用 `∑_{d≤Q} τ(d)/d ≤ (∑_{d≤Q} 1/d)^2`
     与 `Real.harmonic_le_one_add_log`，见 `Mathlib/Analysis/SpecialFunctions/Harmonic/Bounds.lean:32`），
     再乘 `apError N 1`。

缺口 A' 的**正确前提**是 `ApDistributionSum θ`（`S1Parametric.lean` 里的求和形式），
不是点值的 `ApDistribution θ`：点值界 `τ(d) apError N d ≤ C N log^{-A}N` 对 `N^θ` 个 `d`
求和只给 `N^{1+θ} log^{-A}N`，对任何 `A` 都不能被 `N log^{-A'}N` 吸收
（`N^θ log^{-A}N → ∞`）。步 3 完成后，`ApDistributionSum θ` 直接给出 `SieveRemainderBound θ`；
反过来从 `ApDistributionSum` 到点值只需 `Finset.single_le_sum`（`d = 1` 一项）。
-/

end Li2026
