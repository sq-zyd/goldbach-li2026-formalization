/-
# `SelbergLink`: 把 Selberg 形上界的 `D = normalizer` 接到 `D = sieveProd`

`B3Interface.lean` 把每个素数段的主项写成 `segMain N p z = (N/p) * (sieveProd N z)⁻¹`，
而 `SelbergLinear.selbergShape_of_remEnvelope` 给的是 `SelbergShapeBound N p z (normalizer …)`。
本文件把两者接上，使 `B3PerPrime.lo_le` 只剩三件：`rem` 包络（`main.tex:295` / `l31` 的
分布输入）、加权误差和、以及一条**显式**数值不等式（`main.tex:399-405`，(16) 的常数）。

**一处必须纠正的直觉**：`normalizer (linSieve N p z (squarefree_primorialCopN N z)) z` **不等于** `sieveProd N z`，
连量级都不同 —— 全和不截断时 `normalizer = (sieveProd)⁻¹`，截断后它只是变小。
（反例：`N = 1, z = 12` 时 `sieveProd = 0.4155844…`、`normalizer = 2.0166666…`。）
真正需要的、且**无条件成立**的是不等式 `sieveProd ≤ normalizer`：`sieveProd ≤ 1 ≤ normalizer`
（`1` 来自 `d = 1` 那一项），它恰好把 `D` 换向所需要的 `D' ≤ D` 供上。

状态：`B3` = 切换恒等式（已证，`S3winC_eq_expansion`）+ `rem` 包络（文献级，见
`B3Sieve.ApLinearFormRem`）+ 本文件的 `lo_le_of_selberg_sieveProd` 所需的**数值前提**。
-/
import Conjectures.Goldbach.Li2026.SelbergLinear

namespace Li2026

open scoped BigOperators
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal

/-- `primorialCopN N z` 是正的（它是若干素数之积）。 -/
theorem primorialCopN_pos (N z : ℕ) : 0 < primorialCopN N z := by
  unfold primorialCopN
  refine Finset.prod_pos ?_
  intro q hq
  obtain ⟨_, hqP, _, _⟩ := Finset.mem_filter.mp hq
  exact hqP.pos

/-- `sieveProd N z = ∏ (1 - 1/q)` 是正的（每个因子 `1 - 1/q ∈ (0,1)`）。 -/
theorem sieveProd_pos (N z : ℕ) : 0 < sieveProd N z := by
  unfold sieveProd
  refine Finset.prod_pos ?_
  intro q hq
  obtain ⟨_, hqP, _, _⟩ := Finset.mem_filter.mp hq
  have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqP.two_le
  have hlt : (1 : ℝ) / (q : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

/-- 因子都在 `[0,1]` 里的实数乘积 `≤ 1`（`Finset.prod_le_one` 要 `MulLeftMono ℝ`，
这个类型类在 ℝ 上不存在，所以单独给一个实数版）。 -/
theorem prod_le_one_of_le_one {s : Finset ℕ} {f : ℕ → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h0a : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have h1a : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have ihs : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ s, f i ≤ f a * 1 := mul_le_mul_of_nonneg_left ihs h0a
      _ = f a := mul_one _
      _ ≤ 1 := h1a

/-- `sieveProd N z ≤ 1`（空积为 `1`，其余每个因子 `≤ 1`）。 -/
theorem sieveProd_le_one (N z : ℕ) : sieveProd N z ≤ 1 := by
  unfold sieveProd
  refine prod_le_one_of_le_one ?_ ?_
  · intro q hq
    obtain ⟨_, hqP, _, _⟩ := Finset.mem_filter.mp hq
    have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqP.two_le
    have h0 : (0 : ℝ) ≤ (1 : ℝ) / (q : ℝ) := by positivity
    have h1 : (1 : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  · intro q _
    have h0 : (0 : ℝ) ≤ (1 : ℝ) / (q : ℝ) := by positivity
    linarith

/-- `1 ≤ normalizer (linSieve N p z (squarefree_primorialCopN N z)) z`：`d = 1` 那一项就是 `selbergTerms 1 = 1`。 -/
theorem one_le_normalizer (N p z : ℕ) (hz : 1 ≤ z) :
    1 ≤ normalizer (linSieve N p z (squarefree_primorialCopN N z)) z := by
  unfold normalizer
  have h1 : (1 : ℕ) ∈ (primorialCopN N z).divisors := by
    rw [Nat.mem_divisors]
    exact ⟨one_dvd _, (primorialCopN_pos N z).ne'⟩
  have hterm : (if (1 : ℕ) ≤ z then (linSieve N p z (squarefree_primorialCopN N z)).selbergTerms 1 else 0) = 1 := by
    rw [ite_eq_left hz, BoundingSieve.selbergTerms_apply]
    have hpf : Nat.primeFactors 1 = ∅ := by simp
    rw [hpf]
    simp only [Finset.prod_empty, mul_one]
    change linDensity 1 = 1
    simp [linDensity]
  have hnonneg : ∀ d ∈ (primorialCopN N z).divisors,
      0 ≤ (if d ≤ z then (linSieve N p z (squarefree_primorialCopN N z)).selbergTerms d else 0) := by
    intro d hd
    split_ifs with hdz
    · exact (BoundingSieve.selbergTerms_pos (Nat.dvd_of_mem_divisors hd)).le
    · exact le_rfl
  have := Finset.single_le_sum hnonneg h1
  rwa [hterm] at this

/-- **真正需要的那条（无条件）**：`sieveProd ≤ normalizer`。 -/
theorem sieveProd_le_normalizer (N p z : ℕ) 
    (hz : 1 ≤ z) :
    sieveProd N z ≤ normalizer (linSieve N p z (squarefree_primorialCopN N z)) z :=
  (sieveProd_le_one N z).trans (one_le_normalizer N p z hz)

/-- `SelbergShapeBound` 对 `D` 单调：`D` 变小（下界变宽）结论仍成立。 -/
theorem selbergShape_mono {N p z : ℕ} {D D' : ℝ} (h : SelbergShapeBound N p z D)
    (hX : 0 ≤ (N : ℝ) / (p : ℝ)) (hD : D' ≤ D) (hD' : 0 < D') :
    SelbergShapeBound N p z D' := by
  refine SelbergShapeBound.mk ?_
  refine h.bound.trans ?_
  exact add_le_add (div_le_div_of_nonneg_left hX hD' hD) le_rfl

/-- **`SelbergShapeBound N p z (sieveProd N z)`**：把 `D` 从 `normalizer` 换成 `sieveProd`。 -/
theorem selbergShape_sieveProd (N p z : ℕ) 
    (hz : 1 ≤ z) (hp : 0 < p) (err : ℕ → ℝ)
    (hrem : ∀ d ∈ (primorialCopN N z).divisors, |(linSieve N p z (squarefree_primorialCopN N z)).rem d| ≤ err d)
    (hsum : (∑ d ∈ (primorialCopN N z).divisors,
        |BoundingSieve.lambdaSquared (optimalWeight (linSieve N p z (squarefree_primorialCopN N z)) z) d| * err d)
      ≤ (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4)
    (hcard : ((AD (aSet N) p).card : ℝ) ≤ (N : ℝ) / (p : ℝ)) :
    SelbergShapeBound N p z (sieveProd N z) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hX : 0 ≤ (N : ℝ) / (p : ℝ) :=
    div_nonneg (by positivity) hpR.le
  exact selbergShape_mono (selbergShape_of_remEnvelope N p z (squarefree_primorialCopN N z) hz err hrem hsum hcard)
    hX (sieveProd_le_normalizer N p z hz) (sieveProd_pos N z)

/-- **`lo_le_of_selberg` 的 `sieveProd` 版本**：`B3PerPrime.lo_le` 的一个单点实例。

剩下的前提只有三件，全部是显式形状：
1. `hrem` + `hsum`：`rem` 的包络与加权误差和（`main.tex:295` / `l31` 的分布输入，文献级）；
2. `hcard`：`#(AD (aSet N) p) ≤ N/p`（初等）；
3. `hnumeric`：`(N/p)/sieveProd + z²(1+log z)⁴ ≤ segMain N p z + errTerm N ε p`（数值，即 (16)）。 -/
theorem lo_le_of_selberg_sieveProd {N p z : ℕ} {ε : ℝ}
    (hz : 1 ≤ z) (hp : 0 < p) (err : ℕ → ℝ)
    (hrem : ∀ d ∈ (primorialCopN N z).divisors, |(linSieve N p z (squarefree_primorialCopN N z)).rem d| ≤ err d)
    (hsum : (∑ d ∈ (primorialCopN N z).divisors,
        |BoundingSieve.lambdaSquared (optimalWeight (linSieve N p z (squarefree_primorialCopN N z)) z) d| * err d)
      ≤ (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4)
    (hcard : ((AD (aSet N) p).card : ℝ) ≤ (N : ℝ) / (p : ℝ))
    (hnumeric : (N : ℝ) / (p : ℝ) / (sieveProd N z)
        + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4
      ≤ segMain N p z + errTerm N ε p) :
    (S_C (AD (aSet N) p) N ((z : ℕ) : ℝ) : ℝ) ≤ segMain N p z + errTerm N ε p :=
  lo_le_of_selberg
    (selbergShape_sieveProd N p z hz hp err hrem hsum hcard) hnumeric

end Li2026
