/-
# 线性密度的 Selberg 上界筛：B3 第 4 步（`SelbergShapeBound` 的证明侧）

`B3Sieve.SelbergShapeBound N p z D` 断言
`S_C (AD (aSet N) p) N z ≤ (N/p)/D + z²(1+log z)⁴`。
本文件把它架在 `BoundingSieve`（Mathlib `NumberTheory/SelbergSieve.lean`）上，
局部密度取**线性**的 `linDensity d = 1/d`（不是仓库里那个二次的
`goldbachSieveDensity`），从而

* `linSieve N p z`：支撑集 `AD (aSet N) p`、权重 1、密度 `1/d`；
* `linSieve_siftedSum`：`siftedSum = #{a ∈ AD (aSet N) p : (a, ∏_{q<z} q) = 1}`；
* `coprime_primorialCopN_iff`：`(a, primorialCopN N z) = 1 ↔ 筛集条件`，于是 siftedSum
  就是 `S_C`；
* `existsUnique_zmod_mul` / `card_solutions_eq_one`：线性同余 `p*m ≡ N (mod d)`
  （`(p,d)=1`）的根数**恰为 1**——这是线性密度 `1/d` 的来源；
* `selbergShape_of_remEnvelope`：只要 `rem` 有显式包络 `err` 且 `∑|λ_d|·err_d ≤ z²(1+log z)⁴`，
  就有 `SelbergShapeBound N p z (normalizer …)`。

**剩余外部输入**（与 `ApLinearFormRem` 同一件事）：`rem d = #{a ∈ 𝒜 : d ∣ a} - nu d · #𝒜`
在筛商上就是 `N - p*m` 在 `m ≡ 0 (mod d)` 里的素数分布偏差；仓库没有分布水平 `> 1/2` 的
陈述，故这里只能把它当**显式包络**接收，不伪造。另：`normalizer = ∏(1-1/q)^{-1}` 的
算术计算（`denominator` 那类）本文件没有做，`SelbergShapeBound` 的 `D` 取 `normalizer`
本身；与 `sieveProd` 的等同留作下一步。
-/
import Conjectures.Goldbach.Li2026.B3Sieve
import Conjectures.TwinPrimes.CofactorTwoLinearSieve

namespace Li2026

open scoped BigOperators
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal

/-- 线性密度：`nu d = 1/d`（`0 ↦ 0`）。筛商上的密度，与二次的 `goldbachSieveDensity` 相反。 -/
noncomputable def linDensity : ArithmeticFunction ℝ where
  toFun d := ((d : ℝ))⁻¹
  map_zero' := by simp

@[simp] theorem linDensity_apply (d : ℕ) : linDensity d = ((d : ℝ))⁻¹ := rfl

theorem linDensity_isMultiplicative : linDensity.IsMultiplicative := by
  refine ⟨by simp [linDensity], ?_⟩
  intro m n _
  change ((m * n : ℕ) : ℝ)⁻¹ = ((m : ℕ) : ℝ)⁻¹ * ((n : ℕ) : ℝ)⁻¹
  rw [Nat.cast_mul, mul_inv]

theorem linDensity_prime_pos {q : ℕ} (hq : q.Prime) : 0 < linDensity q := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  simpa using inv_pos.mpr hq0

theorem linDensity_prime_lt_one {q : ℕ} (hq : q.Prime) : linDensity q < 1 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  simpa using inv_lt_one_of_one_lt₀ hq1

/-- 线性同余 `p*m ≡ N (mod d)`（`(p,d)=1`）的解**唯一**：根数 = 1。 -/
theorem existsUnique_zmod_mul {d p N : ℕ} (hcop : Nat.Coprime p d) :
    ∃! m : ZMod d, (p : ZMod d) * m = (N : ZMod d) := by
  have hunit : IsUnit ((p : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime p d).mpr hcop
  obtain ⟨u, hu⟩ := hunit.exists_left_inv
  refine ⟨u * (N : ZMod d), ?_, ?_⟩
  · calc (p : ZMod d) * (u * (N : ZMod d))
        = ((p : ZMod d) * u) * (N : ZMod d) := by rw [mul_assoc]
      _ = ((u : ZMod d) * (p : ZMod d)) * (N : ZMod d) := by rw [mul_comm (p : ZMod d) u]
      _ = 1 * (N : ZMod d) := by rw [hu]
      _ = (N : ZMod d) := one_mul _
  · intro m hm
    calc m = 1 * m := (one_mul m).symm
      _ = ((u : ZMod d) * (p : ZMod d)) * m := by rw [hu]
      _ = (u : ZMod d) * ((p : ZMod d) * m) := by rw [mul_assoc]
      _ = (u : ZMod d) * (N : ZMod d) := by rw [hm]

/-- 根数的计数形式：模 `d` 下解集恰一个元素。 -/
theorem card_solutions_eq_one {d p N : ℕ} [NeZero d] (hcop : Nat.Coprime p d) :
    (Finset.univ.filter (fun m : ZMod d => (p : ZMod d) * m = (N : ZMod d))).card = 1 := by
  obtain ⟨m, hm, huniq⟩ := existsUnique_zmod_mul hcop
  rw [Finset.card_eq_one]
  refine ⟨m, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hx => huniq x hx, fun hx => hx ▸ hm⟩

/-- 以 `AD (aSet N) p` 为支撑集、密度 `1/d` 的 Selberg 筛。 -/
noncomputable def linSieve (N p z : ℕ) (hP : Squarefree (primorialCopN N z)) :
    BoundingSieve where
  support := AD (aSet N) p
  prodPrimes := primorialCopN N z
  prodPrimes_squarefree := hP
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := ((AD (aSet N) p).card : ℝ)
  nu := linDensity
  nu_mult := linDensity_isMultiplicative
  nu_pos_of_prime := fun _q hq _ => linDensity_prime_pos hq
  nu_lt_one_of_prime := fun _q hq _ => linDensity_prime_lt_one hq

/-- `primorialCopN N z` 与 `a` 互素，当且仅当 `a` 不被筛集里任何素数整除。 -/
theorem coprime_primorialCopN_iff {N z a : ℕ} :
    Nat.Coprime a (primorialCopN N z) ↔
      ∀ q ∈ (Finset.range z).filter (fun q : ℕ => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N),
        ¬ q ∣ a := by
  constructor
  · intro h q hq hqa
    obtain ⟨_, hqP, _, _⟩ := Finset.mem_filter.mp hq
    have hqPprod : q ∣ primorialCopN N z := by
      unfold primorialCopN
      exact Finset.dvd_prod_of_mem _ hq
    have hcq : q.Coprime a := (Nat.Coprime.coprime_dvd_right hqPprod h).symm
    exact (hqP.coprime_iff_not_dvd).mp hcq hqa
  · intro h
    rw [Nat.coprime_comm]
    unfold primorialCopN
    refine Nat.Coprime.prod_left ?_
    intro q hq
    have hqP : q.Prime := (Finset.mem_filter.mp hq).2.1
    exact (hqP.coprime_iff_not_dvd).mpr (h q hq)

/-- `siftedSum` 就是我们的筛计数 `S_C`。 -/
theorem linSieve_siftedSum (N p z : ℕ) (hP : Squarefree (primorialCopN N z)) :
    (linSieve N p z hP).siftedSum =
      ((siftedCop (AD (aSet N) p) N (z : ℝ)).card : ℝ) := by
  have hsum : (linSieve N p z hP).siftedSum
      = (((AD (aSet N) p).filter (fun d => Nat.Coprime (primorialCopN N z) d)).card : ℝ) := by
    rw [BoundingSieve.siftedSum]
    simp only [linSieve]
    exact Finset.sum_boole _ _
  rw [hsum, Nat.cast_inj]
  congr 1
  simp only [siftedCop]
  apply Finset.filter_congr
  intro a _
  rw [Nat.ceil_natCast, Nat.coprime_comm]
  exact coprime_primorialCopN_iff

/-- **Selberg 形上界**：`rem` 包络 + 加权误差和，推出 `SelbergShapeBound`（`D = normalizer`）。 -/
theorem selbergShape_of_remEnvelope (N p z : ℕ) (hP : Squarefree (primorialCopN N z))
    (hz : 1 ≤ z) (err : ℕ → ℝ)
    (hrem : ∀ d ∈ (primorialCopN N z).divisors, |(linSieve N p z hP).rem d| ≤ err d)
    (hsum : (∑ d ∈ (primorialCopN N z).divisors,
        |BoundingSieve.lambdaSquared (optimalWeight (linSieve N p z hP) z) d| * err d)
      ≤ (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4)
    (hcard : ((AD (aSet N) p).card : ℝ) ≤ (N : ℝ) / (p : ℝ)) :
    SelbergShapeBound N p z (normalizer (linSieve N p z hP) z) := by
  have hpos : 0 < normalizer (linSieve N p z hP) z := normalizer_pos _ hz
  have herrSum : (linSieve N p z hP).errSum
      (BoundingSieve.lambdaSquared (optimalWeight (linSieve N p z hP) z))
      ≤ ∑ d ∈ (primorialCopN N z).divisors,
          |BoundingSieve.lambdaSquared (optimalWeight (linSieve N p z hP) z) d| * err d := by
    rw [BoundingSieve.errSum]
    exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hrem d hd) (abs_nonneg _)
  have hmain : (linSieve N p z hP).siftedSum
      ≤ ((AD (aSet N) p).card : ℝ) / normalizer (linSieve N p z hP) z
        + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 :=
    (siftedSum_le (linSieve N p z hP) hz).trans (add_le_add le_rfl (herrSum.trans hsum))
  have hdiv : ((AD (aSet N) p).card : ℝ) / normalizer (linSieve N p z hP) z
      ≤ (N : ℝ) / (p : ℝ) / normalizer (linSieve N p z hP) z :=
    by gcongr
  refine SelbergShapeBound.mk ?_
  simp only [S_C]
  rw [← linSieve_siftedSum N p z hP]
  exact hmain.trans (add_le_add hdiv le_rfl)

end Li2026
