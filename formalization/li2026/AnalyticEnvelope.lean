/-
# `hnumeric` 的解析化：`LongUniq` 链上最后一条数值前提

`LinkPremises.hnumeric` 里有一项 `1/sieveProd N z`（线性筛主项的倒数）和一个 `z²(1+log z)⁴`
（Selberg 形状的误差项）。本文件把这部分**变成定理**：只要筛级 `z` 增长得比 `N^{3/4}` 慢
（`z ≲ N^{1/11.49}`，即论文的切换参数 `k ≥ 11.49`），那么

  `1/sieveProd N z + z²(1+log z)⁴ ≤ errTerm N ε p`（最终成立）

——除了一条**显式的增长前提** `GrowthBound`（即下面 `hnumeric_eventually_of_growth` 的 `hgr`）。

## 手算（路标）

`z = N^{1/k}`、`k ≥ 11.49`，于是 `z²(log z)⁴ ≲ N^{2/k}(log N)⁴`，而
`errTerm = ε N/(p log²N) ≥ ε N^{3/4}/log²N`（用 `p ≤ N^{1/4}`）。比值

  `N^{2/k}(log N)⁴ · log²N / N^{3/4} = (log N)⁶ / N^{a}`，`a = 3/4 − 2/k ≥ 3/4 − 2/11.49 > 0.17`，

而 `(log N)⁶ = o(N^{a})`（Mathlib: `isLittleO_log_rpow_rpow_atTop`），故比值 `→ 0`。
另一项 `1/sieveProd ≤ z`（见 `inv_sieveProd_le`，初等：筛积是 `∏_{j<z-3}(1−1/(j+3))` 的子积，
后者伸缩为 `2/(z−1)`）也被 `z²(log z)⁴` 吃掉。

## 状态

- 已证（初等）：`prod_shift_telescope`、`prod_le_prod_of_subset_of_mem_Icc`、
  `sieveProd_ge_two_div`、`inv_sieveProd_le`；归约 `hnumeric_eventually_of_growth`。
- **未证（唯一具名前提）**：`GrowthBound k ε z p`——
  `(z N : ℝ) ≤ errTerm N ε (p N)` 最终成立。它就是上面手算的「`(log N)⁶/N^a → 0`」，
  Lean 里需要的零件清单：`isLittleO_log_rpow_rpow_atTop`、`IsLittleO.tendsto_div_nhds_zero`、
  `Tendsto.mul`、`Real.rpow_add/sub/mul`、`Real.log_rpow`、`Nat.ceil_lt_add_one`（把
  `z = zLoN N k = ⌈N^{1/k}⌉₊` 换成实数界 `z ≤ 2N^{1/k}`）。这条没有硬数学内容，
  但按当前时间盒没有做完，如实留成前提。
-/
import Mathlib
import Conjectures.Goldbach.Li2026.SelbergLink

open Filter Asymptotics
open scoped BigOperators

namespace Li2026

/-! ## 1. 初等部分：`1/sieveProd ≤ z` -/

/-- 伸缩积：`∏_{j<m} (1 − 1/(j+3)) = 2/(m+2)`。 -/
theorem prod_shift_telescope (m : ℕ) :
    (∏ j ∈ Finset.range m, (1 - 1 / ((j : ℝ) + 3))) = 2 / ((m : ℝ) + 2) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (m : ℝ) + 2 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 3 ≠ 0 := by positivity
    have h3 : (m : ℝ) + 3 = (m : ℝ) + 2 + 1 := by ring
    push_cast
    field_simp
    ring

/-- 子集上的乘积不小于全集上的乘积（所有因子在 `[0,1]` 内时）。 -/
theorem prod_le_prod_of_subset_of_mem_Icc {s t : Finset ℕ} (hst : s ⊆ t) {f : ℕ → ℝ}
    (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, f i ≤ 1) :
    (∏ i ∈ t, f i) ≤ ∏ i ∈ s, f i := by
  classical
  have hsplit : (∏ i ∈ t, f i) = (∏ i ∈ t \ s, f i) * (∏ i ∈ s, f i) :=
    (Finset.prod_sdiff hst).symm
  have hle1 : (∏ i ∈ t \ s, f i) ≤ 1 :=
    prod_le_one_of_le_one
      (fun i hi => h0 i (Finset.mem_sdiff.mp hi).1)
      (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)
  have hs0 : (0 : ℝ) ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg (fun i hi => h0 i (hst hi))
  have hpos : (0 : ℝ) ≤ ∏ i ∈ t \ s, f i :=
    Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_sdiff.mp hi).1)
  nlinarith [hsplit, hle1, hs0, hpos]

/-- 筛积的下界：`sieveProd N z ≥ 2/(z−1)`（`z ≥ 3`）。 -/
theorem sieveProd_ge_two_div (N z : ℕ) (hz : 3 ≤ z) :
    (2 : ℝ) / ((z : ℝ) - 1) ≤ sieveProd N z := by
  classical
  have hzf : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hz1 : (0 : ℝ) < (z : ℝ) - 1 := by linarith
  -- `sieveProd` 的下标集
  set s : Finset ℕ :=
    (Finset.range z).filter (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N) with hs
  -- 全集的像 `{3, …, z−1}`
  set t : Finset ℕ := (Finset.range (z - 3)).image (fun j => j + 3) with ht
  have hsieve : sieveProd N z = ∏ q ∈ s, (1 - 1 / ((q : ℝ))) := by
    unfold sieveProd
    rw [hs]
  have hsub : s ⊆ t := by
    intro q hq
    obtain ⟨hqrange, hqP, hq2, _⟩ := Finset.mem_filter.mp hq
    have hqz : q < z := Finset.mem_range.mp hqrange
    have hq3 : 3 ≤ q := by
      rcases lt_or_eq_of_le hqP.two_le with h | h
      · omega
      · exact absurd h.symm hq2
    refine Finset.mem_image.mpr ⟨q - 3, Finset.mem_range.mpr (by omega), by omega⟩
  have h0 : ∀ i ∈ t, (0 : ℝ) ≤ 1 - 1 / ((i : ℝ)) := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    have hj : (3 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) := by
      have : (3 : ℕ) ≤ j + 3 := by omega
      exact_mod_cast this
    have : 1 / (((j + 3 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have h1 : ∀ i ∈ t, 1 - 1 / ((i : ℝ)) ≤ 1 := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    have hj : (0 : ℝ) < ((j + 3 : ℕ) : ℝ) := by
      have : (0 : ℕ) < j + 3 := by omega
      exact_mod_cast this
    have : (0 : ℝ) ≤ 1 / (((j + 3 : ℕ) : ℝ)) := by positivity
    linarith
  have hprod_t : (∏ i ∈ t, (1 - 1 / ((i : ℝ)))) = 2 / ((z : ℝ) - 1) := by
    rw [ht, Finset.prod_image (fun a _ b _ hab => by omega)]
    have himage : (∏ j ∈ Finset.range (z - 3), (1 - 1 / (((j + 3 : ℕ) : ℝ))))
        = ∏ j ∈ Finset.range (z - 3), (1 - 1 / ((j : ℝ) + 3)) := by
      refine Finset.prod_congr rfl ?_
      intro j _
      push_cast
      ring_nf
    rw [himage, prod_shift_telescope]
    have hcast : ((z - 3 : ℕ) : ℝ) = (z : ℝ) - 3 := by
      push_cast [Nat.cast_sub hz]
      ring
    rw [hcast]
    rw [show (2 : ℝ) / ((z : ℝ) - 3 + 2) = 2 / ((z : ℝ) - 1) from by ring_nf]
  have := prod_le_prod_of_subset_of_mem_Icc hsub h0 h1
  rw [hsieve]
  calc (2 : ℝ) / ((z : ℝ) - 1) = ∏ i ∈ t, (1 - 1 / ((i : ℝ))) := hprod_t.symm
    _ ≤ ∏ i ∈ s, (1 - 1 / ((i : ℝ))) := this

/-- `1/sieveProd N z ≤ z`（`z ≥ 3`）。 -/
theorem inv_sieveProd_le (N z : ℕ) (hz : 3 ≤ z) : (1 : ℝ) / sieveProd N z ≤ (z : ℝ) := by
  have hpos : (0 : ℝ) < sieveProd N z := sieveProd_pos N z
  have hge : (2 : ℝ) / ((z : ℝ) - 1) ≤ sieveProd N z := sieveProd_ge_two_div N z hz
  have hzf : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hz1 : (0 : ℝ) < (z : ℝ) - 1 := by linarith
  have hmul : (2 : ℝ) ≤ sieveProd N z * ((z : ℝ) - 1) := by
    rw [div_le_iff₀ hz1] at hge
    linarith
  rw [div_le_iff₀ hpos]
  nlinarith [hmul, hpos, hzf]

/-! ## 2. 增长前提与主定理 -/

/-- 增长前提：筛级 `z N` 本身已被误差项 `errTerm` 吃掉。手算见文件头。
（这是本文件唯一未证的命题；`z = ⌈N^{1/k}⌉₊` 时它就是 `(log N)⁶ = o(N^{3/4−2/k})` 的
整块组装。） -/
def GrowthBound (ε : ℝ) (z p : ℕ → ℕ) : Prop :=
  ∀ᶠ N in atTop,
    (z N : ℝ) + (z N : ℝ) ^ 2 * (1 + Real.log ((z N : ℕ) : ℝ)) ^ 4 ≤ errTerm N ε (p N)

/-- **主定理（在增长前提下）**：`hnumeric` 的 `1/sieveProd + z²(log z)⁴` 部分成立。 -/
theorem hnumeric_eventually_of_growth (ε : ℝ) (_hε : 0 < ε) (z p : ℕ → ℕ)
    (hz3 : ∀ᶠ N in atTop, 3 ≤ z N) (hgr : GrowthBound ε z p) :
    ∀ᶠ N in atTop,
      (1 : ℝ) / sieveProd N (z N)
        + (z N : ℝ) ^ 2 * (1 + Real.log ((z N : ℕ) : ℝ)) ^ 4 ≤ errTerm N ε (p N) := by
  filter_upwards [hz3, hgr] with N h3 hg
  have hz1 : (1 : ℝ) ≤ ((z N : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ z N := by omega
    exact_mod_cast this
  have hinv : (1 : ℝ) / sieveProd N (z N) ≤ ((z N : ℕ) : ℝ) := inv_sieveProd_le N (z N) h3
  have hlog : (0 : ℝ) ≤ Real.log ((z N : ℕ) : ℝ) := Real.log_nonneg hz1
  have hpow1 : (1 : ℝ) ≤ (1 + Real.log ((z N : ℕ) : ℝ)) ^ 4 := by
    have hle : (1 : ℝ) ≤ 1 + Real.log ((z N : ℕ) : ℝ) := by linarith
    calc (1 : ℝ) = 1 ^ 4 := by norm_num
      _ ≤ (1 + Real.log ((z N : ℕ) : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hle 4
  have hzsq : ((z N : ℕ) : ℝ) ≤ ((z N : ℕ) : ℝ) ^ 2 := by
    nlinarith [hz1]
  have hz2 : ((z N : ℕ) : ℝ) ≤ ((z N : ℕ) : ℝ) ^ 2 * (1 + Real.log ((z N : ℕ) : ℝ)) ^ 4 := by
    have h0 : (0 : ℝ) ≤ ((z N : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith [hzsq, hpow1, h0]
  linarith [hinv, hg]

/-- 增长核心引理：`(log N)^n / N^a → 0`（`a > 0`）。这是 `GrowthBound` 里唯一有分析内容的
一步；把它单独提出来，方便以后组装（组装还需要把 `z = ⌈N^{1/k}⌉₊` 与 `z²(1+log z)⁴` 换成
`N^{2/k}(log N)^4` 的显式界，以及 `p ≤ N^{1/4}` 推出 `errTerm ≥ εN^{3/4}/log²N`）。 -/
theorem tendsto_log_pow_div_rpow (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ n / (N : ℝ) ^ a) atTop (nhds 0) := by
  have hhalf : (0 : ℝ) < a / 2 := by linarith
  have hlo : (fun x : ℝ => Real.log x ^ ((n : ℝ))) =o[atTop]
      (fun x : ℝ => x ^ (a / 2)) := isLittleO_log_rpow_rpow_atTop _ hhalf
  have hdiv : Tendsto (fun x : ℝ => Real.log x ^ ((n : ℝ)) / x ^ (a / 2)) atTop (nhds 0) :=
    hlo.tendsto_div_nhds_zero
  have hcomp : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ ((n : ℝ)) / (N : ℝ) ^ (a / 2))
      atTop (nhds 0) := hdiv.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ) ^ (a / 2))⁻¹) atTop (nhds 0) := by
    have htop : Tendsto (fun x : ℝ => x ^ (a / 2)) atTop atTop :=
      tendsto_rpow_atTop hhalf
    exact (htop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hmul : Tendsto
      (fun N : ℕ => (Real.log (N : ℝ) ^ ((n : ℝ)) / (N : ℝ) ^ (a / 2))
        * ((N : ℝ) ^ (a / 2))⁻¹) atTop (nhds 0) := by
    simpa using hcomp.mul hinv
  have heq : ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ) ^ ((n : ℝ)) / (N : ℝ) ^ (a / 2)) * ((N : ℝ) ^ (a / 2))⁻¹
        = Real.log (N : ℝ) ^ n / (N : ℝ) ^ a := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by
      have : (0 : ℕ) < N := by omega
      exact_mod_cast this
    have h1 : ((N : ℝ) ^ (a * 2⁻¹))⁻¹ = (N : ℝ) ^ (-(a * 2⁻¹)) :=
      (Real.rpow_neg hN0.le (a * 2⁻¹)).symm
    have hsq : (N : ℝ) ^ (-(a * 2⁻¹)) * (N : ℝ) ^ (-(a * 2⁻¹)) = (N : ℝ) ^ (-a) := by
      rw [← Real.rpow_add hN0]
      ring_nf
    rw [Real.rpow_natCast, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, h1, hsq,
      Real.rpow_neg hN0.le a, div_eq_mul_inv]
  exact Filter.Tendsto.congr' heq hmul

end Li2026
