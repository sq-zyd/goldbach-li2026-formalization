/-
S1 分裂版剩余项桥（S1SplitRemainderBound.lean）

目标（上级 2026-12-12 晚指令）：把 **分裂版**剩余项

  `SieveDirect.riRemX (aSet N) 1 (gProd chenG) X Q P' (DMinus D)`

（`Q` = 小素数部分、`P'` = 大素数部分、`D = N^θ/(∏Q)`，Yiffyi 的 `D_sieve` 口径）
压成 `∑_{d ≤ ⌊N^θ⌋} (apError N d + (1/φ(d))·apError N 1)`，以便下一步用
`ApDistributionSum θ` 吸收成 `C·N·log^{-A}N`。

关键结构（上级指出的简化，已在 `riRemX_split_le_sum_Icc_apError` 中落实）：
`(S, T) ↦ ∏(S ∪ T)` 在 `Disjoint Q P'` 下是单射（`S = (S∪T) ∩ Q`、`T = (S∪T) \ Q`），
且 `∏(S∪T) = (∏S)·(∏T) ≤ (∏Q)·D ≤ N^θ`。因此「分裂版按 (S,T) 求和」≤
「`Icc 1 ⌊N^θ⌋` 上单个 d 的求和」，不存在 `τ(d)` 重数——逐项界用
`Li2026.abs_sieveRem_aSet_le_apError`（`S1ParametricSum.lean:125`）即可，不用绕
`SieveDirect.tupleRemSum`。

## 覆盖范围
- `riRemX_split_le_sum_Icc_apError`：对任意 `θ : ℝ`、`N : ℕ`、`D : ℝ`、`Q P' : Finset ℕ`
  成立，假设为
  (i) `Q ⊆ siftPrimes N 1 (s1Level N)`、`P' ⊆ siftPrimes N 1 (s1Level N)`；
  (ii) `Disjoint Q P'`；
  (iii) `∀ T ∈ P'.powerset.filter (DMinus D), (∏T : ℝ) ≤ D`（`DMinus` 只在 `|T| ≥ 2`
       时给出 `∏T·p² < D`，`|T| = 1` 无约束，故这一条显式给出）；
  (iv) `(∏Q : ℝ) · D ≤ N^θ`。
- 全部真证，无占位证明、无新公理。

## 还差哪几行（下一步，已定位）
1. 求和吸收：需要 `∑_{d ∈ Icc 1 ⌊N^θ⌋} 1/φ(d) ≤ (1 + log ⌊N^θ⌋)²`。来源：
   `1/φ(d) ≤ τ(d)/d`（对任意 `d ≥ 1`：`φ(d) = d·∏_{p|d}(1−1/p) ≥ d/2^{ω(d)}`，
   且 `2^{ω(d)} ≤ τ(d)`），再加已有的 `Li2026.sum_tau_div_le_sq`。第二步才是把
   `∑_{d∈Icc} weightedApError N d` 用 `ApDistributionSum θ` 的 `A+4` 档吸收（照抄
   `S1ParametricSum.lean:667-740` 的 log 记账）。
2. `hTle` 的常规来源：`|T| ≥ 2` 用 `BuchstabSwitching.DMinus_prod_lt_of_card_ne_one`，
   `|T| = 1` 需 `p ≤ D` 型水平假设（即 `prod_le_floor_pow_of_dminus` 的 `hlevel`）。
3. 接回 `S1SmallPrimeSplit.s1LowerBound_with_riRem`（在 `X := sieveMass (aSet N) 1`、
   `W := DMinus D` 时 `riRemX = riRemMinus`，见 `riRemX_eq_riRemMinus`）。
-/
import Conjectures.Goldbach.Li2026.S1ParametricSum
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux

namespace Li2026

open scoped BigOperators
open Filter

/-! ## 1. 分裂版与 `riRemMinus` 是同一个项 -/

/-- 取 `X := sieveMass I a`、`W := DMinus D` 时，`SieveDirect.riRemX` 与
`BuchstabSwitching.riRemMinus` 逐项相同（只是 `sieveRem` 展开）。 -/
theorem riRemX_eq_riRemMinus (I : Finset ℕ) (a : ℕ → ℝ) (g : ℕ → ℝ) (Q P' : Finset ℕ)
    (D : ℝ) :
    SieveDirect.riRemX I a g (BuchstabSwitching.sieveMass I a) Q P'
        (BuchstabSwitching.DMinus D)
      = BuchstabSwitching.riRemMinus I a g Q P' D := by
  classical
  unfold SieveDirect.riRemX BuchstabSwitching.riRemMinus
  simp only [BuchstabSwitching.sieveRem]

/-! ## 2. 分裂版剩余项 ≤ `Icc 1 ⌊N^θ⌋` 上的逐项 AP 误差和 -/

/-- **本轮主定理**：分裂版剩余项被 `Icc 1 ⌊N^θ⌋` 上的逐项和吸收
（`(S,T) ↦ ∏(S∪T)` 单射，无 `τ` 重数）。 -/
theorem riRemX_split_le_sum_Icc_apError {N : ℕ} {θ D : ℝ} {Q P' : Finset ℕ}
    (hQsub : Q ⊆ ChenCore.siftPrimes N 1 (s1Level N))
    (hPsub : P' ⊆ ChenCore.siftPrimes N 1 (s1Level N))
    (hdisj : Disjoint Q P')
    (hTle : ∀ T ∈ P'.powerset.filter (BuchstabSwitching.DMinus D), ((∏ p ∈ T, p : ℕ) : ℝ) ≤ D)
    (hB : (∏ q ∈ Q, (q : ℝ)) * D ≤ (N : ℝ) ^ θ) :
    SieveDirect.riRemX (aSet N) (fun _ => 1) (BuchstabSwitching.gProd ChenCore.chenG)
        (BuchstabSwitching.sieveMass (aSet N) (fun _ => 1)) Q P'
        (BuchstabSwitching.DMinus D)
      ≤ ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊,
          (apError N d + (1 / ((d.totient : ℕ) : ℝ)) * apError N 1) := by
  classical
  set Tf : Finset (Finset ℕ) := P'.powerset.filter (BuchstabSwitching.DMinus D) with hTf
  have hinter : Q ∩ P' = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
  -- 每个 `(S,T)` 项 ≤ 逐项界
  have hstep1 :
      SieveDirect.riRemX (aSet N) (fun _ => 1) (BuchstabSwitching.gProd ChenCore.chenG)
          (BuchstabSwitching.sieveMass (aSet N) (fun _ => 1)) Q P'
          (BuchstabSwitching.DMinus D)
        ≤ ∑ ST ∈ Q.powerset.product Tf,
            (apError N (∏ p ∈ ST.1 ∪ ST.2, p)
              + (1 / (((∏ p ∈ ST.1 ∪ ST.2, p).totient : ℕ) : ℝ)) * apError N 1) := by
    unfold SieveDirect.riRemX
    rw [← Finset.sum_product (s := Q.powerset) (t := Tf)
      (f := fun ST : Finset ℕ × Finset ℕ =>
        |BuchstabSwitching.sieveDivMass (aSet N) (fun _ => 1) (∏ p ∈ ST.1 ∪ ST.2, p)
          - BuchstabSwitching.gProd ChenCore.chenG (∏ p ∈ ST.1 ∪ ST.2, p)
            * BuchstabSwitching.sieveMass (aSet N) (fun _ => 1)|)]
    refine Finset.sum_le_sum fun ST hST => ?_
    obtain ⟨S, T⟩ := ST
    obtain ⟨hS, hT⟩ := Finset.mem_product.mp hST
    have hSQ : S ⊆ Q := Finset.mem_powerset.mp hS
    have hTP : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hsub : ∀ q ∈ S ∪ T, q ∈ ChenCore.siftPrimes N 1 (s1Level N) := by
      intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · exact hQsub (hSQ hq)
      · exact hPsub (hTP hq)
    have hterm := abs_sieveRem_aSet_le_apError N hsub
    simpa only [BuchstabSwitching.sieveRem] using hterm
  -- 单射：`(S,T) ↦ ∏(S∪T)`
  have hinj : Set.InjOn (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p)
      ↑(Q.powerset.product Tf) := by
    intro ST₁ hST₁ ST₂ hST₂ heq
    obtain ⟨S₁, T₁⟩ := ST₁
    obtain ⟨S₂, T₂⟩ := ST₂
    obtain ⟨hS₁, hT₁⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hST₁)
    obtain ⟨hS₂, hT₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hST₂)
    have hS₁Q : S₁ ⊆ Q := Finset.mem_powerset.mp hS₁
    have hS₂Q : S₂ ⊆ Q := Finset.mem_powerset.mp hS₂
    have hT₁P : T₁ ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
    have hT₂P : T₂ ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
    have hU₁ : ∀ q ∈ S₁ ∪ T₁, q ∈ ChenCore.siftPrimes N 1 (s1Level N) := by
      intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · exact hQsub (hS₁Q hq)
      · exact hPsub (hT₁P hq)
    have hU₂ : ∀ q ∈ S₂ ∪ T₂, q ∈ ChenCore.siftPrimes N 1 (s1Level N) := by
      intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · exact hQsub (hS₂Q hq)
      · exact hPsub (hT₂P hq)
    have hUeq : S₁ ∪ T₁ = S₂ ∪ T₂ :=
      prod_injOn_of_prime (fun p hp => (mem_siftPrimes (hU₁ p hp)).1)
        (fun p hp => (mem_siftPrimes (hU₂ p hp)).1) heq
    have hS : S₁ = S₂ := by
      ext p
      constructor
      · intro hp
        have hpU : p ∈ S₂ ∪ T₂ := hUeq ▸ Finset.mem_union_left T₁ hp
        rcases Finset.mem_union.mp hpU with h | h
        · exact h
        · exfalso
          have h1 : p ∈ Q := hS₁Q hp
          have h2 : p ∈ P' := hT₂P h
          have h3 : p ∈ Q ∩ P' := Finset.mem_inter.mpr ⟨h1, h2⟩
          rw [hinter] at h3
          exact Finset.notMem_empty p h3
      · intro hp
        have hpU : p ∈ S₁ ∪ T₁ := hUeq ▸ Finset.mem_union_left T₂ hp
        rcases Finset.mem_union.mp hpU with h | h
        · exact h
        · exfalso
          have h1 : p ∈ Q := hS₂Q hp
          have h2 : p ∈ P' := hT₁P h
          have h3 : p ∈ Q ∩ P' := Finset.mem_inter.mpr ⟨h1, h2⟩
          rw [hinter] at h3
          exact Finset.notMem_empty p h3
    have hT : T₁ = T₂ := by
      ext p
      constructor
      · intro hp
        have hpU : p ∈ S₁ ∪ T₁ := Finset.mem_union_right S₁ hp
        have hpU' : p ∈ S₂ ∪ T₂ := hUeq ▸ hpU
        rcases Finset.mem_union.mp hpU' with h | h
        · exfalso
          have h1 : p ∈ Q := hS₂Q h
          have h2 : p ∈ P' := hT₁P hp
          have h3 : p ∈ Q ∩ P' := Finset.mem_inter.mpr ⟨h1, h2⟩
          rw [hinter] at h3
          exact Finset.notMem_empty p h3
        · exact h
      · intro hp
        have hpU : p ∈ S₂ ∪ T₂ := Finset.mem_union_right S₂ hp
        have hpU' : p ∈ S₁ ∪ T₁ := hUeq ▸ hpU
        rcases Finset.mem_union.mp hpU' with h | h
        · exfalso
          have h1 : p ∈ Q := hS₁Q h
          have h2 : p ∈ P' := hT₂P hp
          have h3 : p ∈ Q ∩ P' := Finset.mem_inter.mpr ⟨h1, h2⟩
          rw [hinter] at h3
          exact Finset.notMem_empty p h3
        · exact h
    exact Prod.ext hS hT
  -- 改写为像上的和
  have hstep2 :
      (∑ ST ∈ Q.powerset.product Tf,
          (apError N (∏ p ∈ ST.1 ∪ ST.2, p)
            + (1 / (((∏ p ∈ ST.1 ∪ ST.2, p).totient : ℕ) : ℝ)) * apError N 1))
        = ∑ d ∈ (Q.powerset.product Tf).image
            (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p),
            (apError N d + (1 / ((d.totient : ℕ) : ℝ)) * apError N 1) := by
    rw [Finset.sum_image hinj]
  -- 像落在 `Icc 1 ⌊N^θ⌋` 内
  have hstep3 :
      (∑ d ∈ (Q.powerset.product Tf).image
            (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p),
            (apError N d + (1 / ((d.totient : ℕ) : ℝ)) * apError N 1))
        ≤ ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊,
            (apError N d + (1 / ((d.totient : ℕ) : ℝ)) * apError N 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro d hd
      obtain ⟨ST, hST, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨S, T⟩ := ST
      obtain ⟨hS, hT⟩ := Finset.mem_product.mp hST
      have hSQ : S ⊆ Q := Finset.mem_powerset.mp hS
      have hTP : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hTprod : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ D := hTle T hT
      have hdisjST : Disjoint S T := hdisj.mono hSQ hTP
      -- `∏(S∪T) = (∏S)·(∏T)`
      have hunion : ((∏ p ∈ S ∪ T, p : ℕ) : ℝ)
          = ((∏ p ∈ S, p : ℕ) : ℝ) * ((∏ p ∈ T, p : ℕ) : ℝ) := by
        rw [Finset.prod_union hdisjST, Nat.cast_mul]
      -- `∏S ≤ ∏Q`（S ⊆ Q ⇒ `∏S ∣ ∏Q`，ℕ 上转成 ≤）
      have hSle : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ ((∏ q ∈ Q, q : ℕ) : ℝ) := by
        have hposQ : 0 < ∏ q ∈ Q, q :=
          Finset.prod_pos fun q hq => (mem_siftPrimes (hQsub hq)).1.pos
        have hdvd : (∏ p ∈ S, p) ∣ (∏ q ∈ Q, q) := by
          refine ⟨∏ p ∈ Q \ S, p, ?_⟩
          rw [mul_comm, ← Finset.prod_sdiff hSQ]
        have hnat : (∏ p ∈ S, p) ≤ (∏ q ∈ Q, q) := Nat.le_of_dvd hposQ hdvd
        exact_mod_cast hnat
      have hprod_le : ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) ≤ (N : ℝ) ^ θ := by
        rw [hunion]
        calc ((∏ p ∈ S, p : ℕ) : ℝ) * ((∏ p ∈ T, p : ℕ) : ℝ)
            ≤ ((∏ q ∈ Q, q : ℕ) : ℝ) * D := by
              exact mul_le_mul hSle hTprod (Nat.cast_nonneg _) (by positivity)
          _ = (∏ q ∈ Q, (q : ℝ)) * D := by rw [Nat.cast_prod]
          _ ≤ (N : ℝ) ^ θ := hB
      have hle_floor : (∏ p ∈ S ∪ T, p : ℕ) ≤ ⌊(N : ℝ) ^ θ⌋₊ := Nat.le_floor hprod_le
      have hpos : 0 < ∏ p ∈ S ∪ T, p :=
        Finset.prod_pos fun p hp => by
          rcases Finset.mem_union.mp hp with hp | hp
          · exact (mem_siftPrimes (hQsub (hSQ hp))).1.pos
          · exact (mem_siftPrimes (hPsub (hTP hp))).1.pos
      exact Finset.mem_Icc.mpr ⟨hpos, hle_floor⟩
    · intro d _ _
      refine add_nonneg (apError_nonneg N d) ?_
      exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (apError_nonneg N 1)
  calc SieveDirect.riRemX (aSet N) (fun _ => 1) (BuchstabSwitching.gProd ChenCore.chenG)
        (BuchstabSwitching.sieveMass (aSet N) (fun _ => 1)) Q P'
        (BuchstabSwitching.DMinus D)
      ≤ ∑ ST ∈ Q.powerset.product Tf,
          (apError N (∏ p ∈ ST.1 ∪ ST.2, p)
            + (1 / (((∏ p ∈ ST.1 ∪ ST.2, p).totient : ℕ) : ℝ)) * apError N 1) := hstep1
    _ = ∑ d ∈ (Q.powerset.product Tf).image
          (fun ST : Finset ℕ × Finset ℕ => ∏ p ∈ ST.1 ∪ ST.2, p),
          (apError N d + (1 / ((d.totient : ℕ) : ℝ)) * apError N 1) := hstep2
    _ ≤ ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊,
          (apError N d + (1 / ((d.totient : ℕ) : ℝ)) * apError N 1) := hstep3

/-! ## 3. 状态

`riRemX_eq_riRemMinus`（口径桥）与 `riRemX_split_le_sum_Icc_apError`（分裂版上界）已真证。
下一步（文件头「还差哪几行」）：①`∑_{d∈Icc 1 Q} 1/φ(d) ≤ (1+log Q)²` 与
`ApDistributionSum` 吸收；②`hTle` 的常规来源；③接回 `S1SmallPrimeSplit`。 -/

end Li2026
