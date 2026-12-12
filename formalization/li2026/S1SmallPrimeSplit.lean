/-
# `S₁` 的小素数拆分（BJS 线性筛下界直接实例化）

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
arXiv:2405.05727, `main.tex:385` (`S₁ ≥ 12.902021·c`).

本文件把 `ChenProgressionsNThirtieth/SieveDirectAux.lean:700` 的 BJS 线性筛**下界**
`lower_explicit_with_X`（一条对任意 `z, D, X` 的抽象下界）实例化到 S₁：

* `I := Li2026.aSet N`，`a := fun _ => 1`（`sieveMass = aSet 的基数`），
  `g := ChenCore.chenG`；
* 筛水平 `z := Li2026.s1Level N = N^{100/1149}`（论文的 `N^{1/11.49}`），
  `D := N^{200/1149}`（于是 `z² = D`），`X := #(aSet N)`；
* 小素数进 `Q := {p ∈ siftPrimes N 1 z | (p:ℝ) < u₀}`，其余进 `P'`，
  `u₀` 来自 `ChenMertens.chen_allLevelsMertensCond`（截断集上的 Mertens 条件，`K = 1+ε`）；
* 结论：`(bf(2) - η)·s1MainTerm N - riRemX … ≤ S₁of N`
  （`log D / log z = 2`，故 Buchstab 变量落在 `2` 上）。

## 相对上游的唯一改动

`ChenProgressionsNThirtieth/SieveDirect.lean:300` 的 `private theorem
single_tuple_sieve_bound` 去掉了 `private` 一词（本地 vendoring 补丁，仅改可见性，
便于将来复用该行界）；本文件的主证明直接使用 `SieveDirectAux.lean:700` 的公开引理
`lower_explicit_with_X`，不依赖该补丁。`SieveDirect.olean` 因此从补丁后的源重建。

## 常数损失（docstring 义务）

`η = ε · C₂(ε) · e² · h_bjs(2)`，其中 `ε ≤ 1/74`；`bf(2) - η` 与 `bf(2)` 的差是 O(ε)，
无法消去（`C₂(ε) > 0`、`h_bjs(2) > 0`）。论文的 `12.902021` 需要 `ε → 0` 的无损极限，
本文件不做。

## 余项

结论里保留 Brent–Jutting–Sunley 的显式余项 `riRemX I a (gProd chenG) X Q P' (DMinus D)`
（未换名、未上界）。它与 `BuchstabSwitching.sieveRemainder` 同源（`sieveDivMass - g·X`），
故「压成 `C·N·log^{-A}N`」的标准路线是 `S1ParametricSum.lean` 的那条链；但该链的三条引理
（`sieveRemainder_le_sum_apError`、`sum_apError_le_sum_weightedApError`、
`eventually_sum_apError_le`）都只覆盖 `Q = ∅`、且 `D`-条件作用于**整个子集** `T` 的情形，
本文件因 Mertens 条件必须拆小素数块（`Q ≠ ∅`），`D`-条件只作用于大素数部分 `P'`，
索引集不同，无法直接套。要闭合还差一条「`Q`-拆分版」：

`riRemX I 1 (gProd chenG) (#I) Q P' (DMinus D) ≤ ∑_{d ≤ N^θ} τ(d)·apError N d`（`θ = 200/1149`），

之后即可用 `S1ParametricSum.eventually_sum_apError_le`（注意 `100/1149 < 200/1149 ≤ 1`，
水平条件满足）。另一小缺口：取定 `ε = 1/74` 时需 `0 < bf(2) - η`（数值上显然，
Lean 侧需 `buchstabLowerFactor` 的一个下界引理）。
-/

import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Conjectures.Goldbach.Li2026.Interface
import Conjectures.Goldbach.Li2026.S1MainTermAsymptotic

open scoped BigOperators
open Finset

namespace Li2026

/-! ## 1. 计数与筛集的桥 -/

/-- 权重全为 `1` 的筛计数就是过滤后集合的基数。 -/
theorem sieveCount_one_eq_card (I P : Finset ℕ) :
    BuchstabSwitching.sieveCount I (fun _ => 1) P
      = ((I.filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) := by
  unfold BuchstabSwitching.sieveCount
  simp

/-- `siftPrimes N 1 z` 与 `siftedCop` 所用的奇素数集（`p ≠ 2` 且 `(p,N)=1`）一致。 -/
theorem mem_siftPrimes_iff (N : ℕ) {z : ℝ} {p : ℕ} :
    p ∈ ChenCore.siftPrimes N 1 z ↔
      p ∈ (Finset.range ⌈z⌉₊).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N) := by
  constructor
  · intro hp
    obtain ⟨hpr, h2, hdvd⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hpr, ?_, ?_⟩
    · omega
    · rw [Nat.Prime.coprime_iff_not_dvd hpr]; simpa using hdvd
  · intro hp
    obtain ⟨hpr, hne2, hcop⟩ := (Finset.mem_filter.mp hp).2
    have h2 : 2 < p := by
      have h2le := hpr.two_le
      omega
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hpr, h2, ?_⟩
    rw [Nat.Prime.coprime_iff_not_dvd hpr] at hcop
    simpa using hcop

/-- 在 S₁ 的筛集上，`sieveCount` 就是论文的 `S(𝒜;𝒫(N),z)`。 -/
theorem sieveCount_siftPrimes_eq_S_C (N : ℕ) (z : ℝ) :
    BuchstabSwitching.sieveCount (aSet N) (fun _ => 1) (ChenCore.siftPrimes N 1 z)
      = ((siftedCop (aSet N) N z).card : ℝ) := by
  classical
  rw [sieveCount_one_eq_card]
  have hcard : (aSet N).filter (fun n => ∀ p ∈ ChenCore.siftPrimes N 1 z, ¬ p ∣ n)
      = siftedCop (aSet N) N z := by
    unfold siftedCop
    refine Finset.filter_congr ?_
    intro n _
    refine forall_congr' fun p => ?_
    rw [mem_siftPrimes_iff]
  rw [hcard]

/-! ## 2. `chenG` 的初等界 -/

/-- `chenG p = 1/(p-1) ∈ [0,1]` 对素数 `p > 2`。 -/
theorem chenG_nonneg_and_le_one {p : ℕ} (_hp : p.Prime) (h2 : 2 < p) :
    0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p ≤ 1 := by
  have hp3 : 3 ≤ p := by omega
  have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hy : 0 < ((p : ℝ) - 1) := by linarith
  unfold ChenCore.chenG
  rw [ite_eq_left h2]
  constructor
  · positivity
  · rw [div_le_one hy]; linarith

/-- `0 ≤ eulerProd chenG P`（`P` 由奇素数组成）。 -/
theorem eulerProd_chenG_nonneg {P : Finset ℕ} (h : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    0 ≤ BuchstabSwitching.eulerProd ChenCore.chenG P := by
  unfold BuchstabSwitching.eulerProd
  refine Finset.prod_nonneg fun p hp => ?_
  have := chenG_nonneg_and_le_one (h p hp).1 (h p hp).2
  linarith [this.1, this.2]

/-! ## 3. BJS 行下界在 S₁ 上的实例化 -/

/-- **主定理（带显式余项）**：对任意 `0 < ε ≤ 1/74`，存在 `u₀`（Mertens 截断点）
与 `N₀`，使得对所有 `N ≥ N₀`：

`(bf(2) - ε·C₂(ε)·e²·h_bjs(2))·s1MainTerm N - riRemX(…) ≤ S₁of N`。

其中小素数 `Q = {p ∈ siftPrimes N 1 (s1Level N) | (p:ℝ) < u₀}` 与其余
`P' = {p ∈ siftPrimes N 1 (s1Level N) | u₀ ≤ p}` 的并就是 S₁ 的整个筛集，
`riRemX` 的 `X` 取 `#(aSet N)`（与 `sieveMass` 一致），`D = N^{200/1149}`。 -/
theorem s1LowerBound_with_riRem (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 74) :
    ∃ u₀ : ℝ, Real.exp 10.1 ≤ u₀ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab 2
          - ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε
              * Real.exp 2 * BuchstabSwitching.h_bjs 2) * s1MainTerm N
        - SieveDirect.riRemX (aSet N) (fun _ => 1) (BuchstabSwitching.gProd ChenCore.chenG)
            ((aSet N).card : ℝ)
            ((ChenCore.siftPrimes N 1 (s1Level N)).filter (fun p => (p : ℝ) < u₀))
            ((ChenCore.siftPrimes N 1 (s1Level N)).filter (fun p => u₀ ≤ p))
            (BuchstabSwitching.DMinus ((N : ℝ) ^ (200 / 1149 : ℝ)))
        ≤ S1of N := by
  obtain ⟨u₀, hu₀, hMert⟩ := ChenMertens.chen_allLevelsMertensCond hε0
  refine ⟨u₀, hu₀, 2, ?_⟩
  intro N hN
  classical
  -- 小素数 / 大素数拆分
  set Pz : Finset ℕ := ChenCore.siftPrimes N 1 (s1Level N) with hPzdef
  set Q : Finset ℕ := Pz.filter (fun p => (p : ℝ) < u₀) with hQdef
  set P' : Finset ℕ := Pz.filter (fun p => u₀ ≤ p) with hP'def
  have hunion : Q ∪ P' = Pz := by
    ext p
    rw [Finset.mem_union]
    constructor
    · rintro (hp | hp)
      · exact (Finset.mem_filter.mp hp).1
      · exact (Finset.mem_filter.mp hp).1
    · intro hp
      rw [hQdef, hP'def]
      by_cases h : (p : ℝ) < u₀
      · exact Or.inl (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hp, not_lt.mp h⟩)
  have hdisj : Disjoint Q P' := by
    refine Finset.disjoint_left.mpr fun p hpQ hpP => ?_
    rw [hQdef] at hpQ; rw [hP'def] at hpP
    exact absurd (Finset.mem_filter.mp hpQ).2 (not_lt_of_ge (Finset.mem_filter.mp hpP).2)
  have hprime : ∀ p ∈ Q ∪ P', p.Prime := by
    intro p hp
    rw [hunion] at hp
    exact (Finset.mem_filter.mp hp).2.1
  have hQ_V : 0 ≤ BuchstabSwitching.eulerProd ChenCore.chenG Q := by
    refine eulerProd_chenG_nonneg fun p hp => ?_
    rw [hQdef] at hp
    have hpz := (Finset.mem_filter.mp hp).1
    obtain ⟨hpr, h2, _⟩ := (Finset.mem_filter.mp hpz).2
    exact ⟨hpr, h2⟩
  have hP'_lt : ∀ p ∈ P', (p : ℝ) < s1Level N := by
    intro p hp
    rw [hP'def] at hp
    have hpz := (Finset.mem_filter.mp hp).1
    have hprange : p < Nat.ceil (s1Level N) := Finset.mem_range.mp (Finset.mem_filter.mp hpz).1
    have hznn : (0 : ℝ) ≤ s1Level N := by
      rw [s1Level]; exact Real.rpow_nonneg (by positivity) _
    have hceil : ((Nat.ceil (s1Level N) : ℕ) : ℝ) < s1Level N + 1 :=
      Nat.ceil_lt_add_one hznn
    have hp1 : ((p : ℕ) : ℝ) + 1 ≤ (Nat.ceil (s1Level N) : ℝ) := by
      have : p + 1 ≤ Nat.ceil (s1Level N) := by omega
      exact_mod_cast this
    linarith
  have hg : ∀ p ∈ P', 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p ≤ 1 := by
    intro p hp
    rw [hP'def] at hp
    have hpz := (Finset.mem_filter.mp hp).1
    obtain ⟨hpr, h2, _⟩ := (Finset.mem_filter.mp hpz).2
    exact chenG_nonneg_and_le_one hpr h2
  have hCond : BuchstabSwitching.AllLevelsMertensCond ChenCore.chenG P' (1 + ε) := by
    have hthis := hMert N 1 (s1Level N)
    rw [hP'def, hPzdef]
    exact hthis
  have hX : (0 : ℝ) ≤ ((aSet N).card : ℝ) := by positivity
  have hz : 1 < s1Level N := by
    rw [s1Level]
    refine Real.one_lt_rpow ?_ ?_
    · exact_mod_cast (by omega : 1 < N)
    · norm_num
  have hz2 : (s1Level N) ^ 2 ≤ (N : ℝ) ^ (200 / 1149 : ℝ) := by
    have h1 : (s1Level N) ^ 2 = (N : ℝ) ^ ((100 / 1149 : ℝ) * 2) := by
      rw [s1Level, ← Real.rpow_natCast ((N : ℝ) ^ (100 / 1149 : ℝ)) 2]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (N : ℝ))]
      norm_num
    rw [h1]
    refine Real.rpow_le_rpow_of_exponent_le ?_ ?_
    · exact_mod_cast (by omega : 1 ≤ N)
    · norm_num
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hs_eq : Real.log ((N : ℝ) ^ (200 / 1149 : ℝ)) / Real.log (s1Level N) = 2 := by
    rw [s1Level]
    rw [Real.log_rpow (by positivity : (0 : ℝ) < (N : ℝ)),
      Real.log_rpow (by positivity : (0 : ℝ) < (N : ℝ))]
    rw [div_eq_iff (by positivity : ((100 : ℝ) / 1149) * Real.log (N : ℝ) ≠ 0)]
    ring
  have hlb := SieveDirect.lower_explicit_with_X (I := aSet N) (Q := Q) (P' := P')
    (a := fun _ => 1) (g := ChenCore.chenG) (X := ((aSet N).card : ℝ))
    (z := s1Level N) (D := (N : ℝ) ^ (200 / 1149 : ℝ)) (ε := ε)
    hdisj hX hz hz2 hε0 hε (fun _ _ => by norm_num) hprime hQ_V hP'_lt hg hCond
  rw [hs_eq] at hlb
  -- 主项：`X · eulerProd = s1MainTerm`
  have hmain : ((aSet N).card : ℝ) * BuchstabSwitching.eulerProd ChenCore.chenG (Q ∪ P')
      = s1MainTerm N := by
    rw [hunion, hPzdef]
    unfold Li2026.s1MainTerm BuchstabSwitching.eulerProd
    rfl
  -- 计数项：`sieveCount = S1of`
  have hcnt : BuchstabSwitching.sieveCount (aSet N) (fun _ => 1) (Q ∪ P') = S1of N := by
    rw [hunion, hPzdef, sieveCount_siftPrimes_eq_S_C]
    rfl
  simp only [] at hlb
  rw [hQdef, hP'def, hPzdef] at hlb
  rw [← hmain, ← hcnt]
  rw [hQdef, hP'def, hPzdef]
  rw [← mul_assoc]
  exact hlb

end Li2026
