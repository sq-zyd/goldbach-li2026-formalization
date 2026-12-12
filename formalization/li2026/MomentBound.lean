import Conjectures.Goldbach.Li2026.ErrSum

/-!
# 矩 `divisorMoment` 的乘法结构：`∑_{d | P} τ(d)²/d = ∏_{p | P} (1 + 4/p)`

`ErrSum.MomentBound` 说 `divisorMoment N z ≤ z²(1+log z)⁴`。本文件把 `divisorMoment` 写成
**乘积**（父路线第 1、2 步）：

* `card_divisors_eq_two_pow`：平方自由 `n` 的 `τ(n) = 2^{ω(n)}`；
* `sum_divisors_eq_sum_powerset`：平方自由 `P` 上 `∑_{d | P} f d = ∑_{t ⊆ P.primeFactors} f(∏_{p∈t} p)`；
* `divisorMoment_eq_prod`：`divisorMoment N z = ∏_{p ∈ P.primeFactors} (1 + 4/p)`。

第 3 步（把乘积卡到 `16 z²`，靠奇数 telescoping）在 `divisorMoment_le_sq` 里，见文件末。
-/

namespace Li2026

open scoped BigOperators

/-- 平方自由的 `n` 的除子个数是 `2 ^ ω(n)`。 -/
theorem card_divisors_eq_two_pow {n : ℕ} (hn : Squarefree n) (h0 : n ≠ 0) :
    n.divisors.card = 2 ^ n.primeFactors.card := by
  rw [Nat.card_divisors h0]
  have h1 : ∀ p ∈ n.primeFactors, n.factorization p + 1 = 2 := by
    intro p hp
    have hpf : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p := hpf.factorization_pos_of_dvd h0 hdvd
    have hle : n.factorization p ≤ 1 := by
      by_contra hc
      push Not at hc
      have h2 : p ^ 2 ∣ n := (hpf.pow_dvd_iff_le_factorization h0).mpr (by omega)
      exact (Nat.squarefree_iff_prime_squarefree.mp hn) p hpf (by simpa [pow_two] using h2)
    omega
  rw [Finset.prod_congr rfl h1, Finset.prod_const]

/-- 平方自由 `P` 的除子与「素因子集合」一一对应：`d ↦ d.primeFactors`，逆映射 `t ↦ ∏_{p∈t} p`。 -/
theorem squarefree_of_dvd {d P : ℕ} (hP : Squarefree P) (h : d ∣ P) : Squarefree d := by
  rw [Nat.squarefree_iff_prime_squarefree] at hP ⊢
  intro x hx hxx
  refine hP x hx ?_
  have h2 : x ^ 2 ∣ d := by simpa [pow_two] using hxx
  simpa [pow_two] using h2.trans h

/-- 平方自由 `P` 上，除子求和 = 素因子子集的子集求和。 -/
theorem sum_divisors_eq_sum_powerset {P : ℕ} (hP : Squarefree P) (h0 : P ≠ 0)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors, f d) = ∑ t ∈ P.primeFactors.powerset, f (∏ p ∈ t, p) := by
  refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) h0)
  · intro d1 hd1 d2 hd2 heq
    have h1 : Squarefree d1 := squarefree_of_dvd hP (Nat.dvd_of_mem_divisors hd1)
    have h2 : Squarefree d2 := squarefree_of_dvd hP (Nat.dvd_of_mem_divisors hd2)
    rw [← Nat.prod_primeFactors_of_squarefree h1, ← Nat.prod_primeFactors_of_squarefree h2, heq]
  · intro t ht
    refine ⟨∏ p ∈ t, p, ?_, ?_⟩
    · rw [Nat.mem_divisors]
      refine ⟨?_, h0⟩
      rw [← Nat.prod_primeFactors_of_squarefree hP]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht)
    · rw [Nat.primeFactors_prod]
      intro p hp
      exact Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp)
  · intro d hd
    exact congrArg f (Nat.prod_primeFactors_of_squarefree
      (squarefree_of_dvd hP (Nat.dvd_of_mem_divisors hd))).symm

/-- 素数之积（互不相同）平方自由：`∏_{p∈t} p` 的素因子恰是 `t`，故可用
`Nat.squarefree_prod_primeFactors` 只对「素因子集之积」成立这一事实。 -/
theorem squarefree_prod_of_primes {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    Squarefree (∏ p ∈ t, p) := by
  have hpf : (∏ p ∈ t, p).primeFactors = t := Nat.primeFactors_prod ht
  have h := Nat.squarefree_prod_primeFactors (∏ p ∈ t, p)
  rwa [hpf] at h

/-- 单个体积项：`τ(∏_{p∈t} p)² / ∏_{p∈t} p = ∏_{p∈t} (4/p)`（`t` 全是素数）。 -/
theorem tau_sq_div_prod_eq {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    (((∏ p ∈ t, p).divisors.card : ℝ)) ^ 2 / (((∏ p ∈ t, p : ℕ) : ℝ))
      = ∏ p ∈ t, (4 / (p : ℝ)) := by
  have hne : ∀ p ∈ t, p ≠ 0 := fun p hp => (ht p hp).ne_zero
  have hd0 : (∏ p ∈ t, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hpf : (∏ p ∈ t, p).primeFactors = t := Nat.primeFactors_prod ht
  have hsq : Squarefree (∏ p ∈ t, p) := squarefree_prod_of_primes ht
  have hcard : ((∏ p ∈ t, p).divisors.card : ℝ) = (2 : ℝ) ^ t.card := by
    rw [card_divisors_eq_two_pow hsq hd0, hpf]
    push_cast
    ring
  have hprodR : ((∏ p ∈ t, p : ℕ) : ℝ) = ∏ p ∈ t, (p : ℝ) := by push_cast; ring
  rw [hcard, hprodR, Finset.prod_div_distrib, Finset.prod_const]
  have hpow : ((2 : ℝ) ^ t.card) ^ 2 = (4 : ℝ) ^ t.card := by
    have h1 : ((2 : ℝ) ^ t.card) ^ 2 = (2 : ℝ) ^ (t.card * 2) := by rw [← pow_mul]
    have h2 : (4 : ℝ) ^ t.card = (2 : ℝ) ^ (2 * t.card) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h1, h2, Nat.mul_comm]
  rw [hpow]

/-- **矩的乘法形式**：`divisorMoment N z = ∏_{p | P} (1 + 4/p)`。 -/
theorem divisorMoment_eq_prod (N z : ℕ) :
    divisorMoment N z = ∏ p ∈ (primorialCopN N z).primeFactors, (1 + 4 / (p : ℝ)) := by
  have h0 : primorialCopN N z ≠ 0 := (squarefree_primorialCopN N z).ne_zero
  unfold divisorMoment
  rw [sum_divisors_eq_sum_powerset (squarefree_primorialCopN N z) h0]
  rw [Finset.prod_one_add (f := fun p : ℕ => 4 / (p : ℝ))]
  refine Finset.sum_congr rfl ?_
  intro t ht
  exact tau_sq_div_prod_eq (fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp))

/-- `primorialCopN` 的素因子集就是那个过滤集。 -/
theorem primeFactors_primorialCopN (N z : ℕ) :
    (primorialCopN N z).primeFactors
      = (Finset.range z).filter (fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N) := by
  have ht : ∀ p ∈ (Finset.range z).filter (fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N), p.Prime := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  simpa [primorialCopN] using Nat.primeFactors_prod ht

/-- 奇数的比值积：`∏_{j<m} (2j+5)/(2j+1) = (2m+1)(2m+3)/3`（归纳）。 -/
theorem prod_odd_ratio (m : ℕ) :
    (∏ j ∈ Finset.range m, ((2 * (j : ℝ) + 5) / (2 * (j : ℝ) + 1)))
      = ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)) / 3 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- 数值辅助：乘积非负（不用 `Finset.prod_nonneg`，本 fork 的 ℝ 缺 `MulLeftMono` 实例）。 -/
theorem prod_nonneg' {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_nonneg (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- 数值辅助：因子都 ≥ 1 的乘积 ≥ 1。 -/
theorem one_le_prod' {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := h a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    nlinarith [h1, h2]

/-- 子集扩张：因子都 ≥ 1 时，乘积关于子集单调。 -/
theorem prod_le_prod_of_subset_of_one_le' {s t : Finset ℕ} (hst : s ⊆ t) {f : ℕ → ℝ}
    (h1 : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  classical
  have hsplit : (∏ x ∈ t \ s, f x) * (∏ x ∈ s, f x) = ∏ x ∈ t, f x := Finset.prod_sdiff hst
  have hone : 1 ≤ ∏ x ∈ t \ s, f x :=
    one_le_prod' (fun i hi => h1 i (Finset.mem_sdiff.mp hi).1)
  have hnonneg : 0 ≤ ∏ x ∈ s, f x :=
    prod_nonneg' (fun i hi => le_trans zero_le_one (h1 i (hst hi)))
  have hstep : ∏ x ∈ s, f x ≤ (∏ x ∈ t \ s, f x) * (∏ x ∈ s, f x) :=
    le_mul_of_one_le_left hnonneg hone
  exact hstep.trans (le_of_eq hsplit)

/-- 素因子（≤z、奇）都落在 `{2j+1 : j < z}` 里，故乘积被比值积控制。 -/
theorem prod_le_odd_image (N z : ℕ) :
    (∏ p ∈ (Finset.range z).filter (fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N),
        (1 + 4 / (p : ℝ)))
      ≤ ∏ j ∈ Finset.range z, ((2 * (j : ℝ) + 5) / (2 * (j : ℝ) + 1)) := by
  classical
  have hsub : (Finset.range z).filter (fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N)
      ⊆ (Finset.range z).image (fun j : ℕ => 2 * j + 1) := by
    intro p hp
    obtain ⟨hpz, hpr, hne2, _⟩ := Finset.mem_filter.mp hp
    have hpz' : p < z := Finset.mem_range.mp hpz
    rcases hpr.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hne2
    · have hdiv : 2 * (p / 2) + p % 2 = p := Nat.div_add_mod p 2
      rw [hodd] at hdiv
      refine Finset.mem_image.mpr ⟨p / 2, ?_, ?_⟩
      · exact Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.div_le_self p 2) hpz')
      · exact hdiv
  have hstep : (∏ p ∈ (Finset.range z).filter (fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N),
        (1 + 4 / (p : ℝ)))
      ≤ ∏ k ∈ (Finset.range z).image (fun j : ℕ => 2 * j + 1), (1 + 4 / (k : ℝ)) := by
    refine prod_le_prod_of_subset_of_one_le' hsub ?_
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    have hcast : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hpos : (0 : ℝ) ≤ 2 * (j : ℝ) + 1 := by positivity
    have h4 : (0 : ℝ) ≤ 4 / (2 * (j : ℝ) + 1) := div_nonneg (by norm_num) hpos
    linarith
  have himage : (∏ k ∈ (Finset.range z).image (fun j : ℕ => 2 * j + 1), (1 + 4 / (k : ℝ)))
      = ∏ j ∈ Finset.range z, (1 + 4 / (2 * (j : ℝ) + 1)) := by
    rw [Finset.prod_image (g := fun j : ℕ => 2 * j + 1) (f := fun k : ℕ => 1 + 4 / (k : ℝ))]
    · refine Finset.prod_congr rfl ?_
      intro j _
      push_cast
      ring
    · intro a _ b _ hab
      have h2 : 2 * a = 2 * b := Nat.succ.inj hab
      exact Nat.mul_left_cancel (by norm_num) h2
  have hratio : (∏ j ∈ Finset.range z, (1 + 4 / (2 * (j : ℝ) + 1)))
      = ∏ j ∈ Finset.range z, ((2 * (j : ℝ) + 5) / (2 * (j : ℝ) + 1)) := by
    refine Finset.prod_congr rfl ?_
    intro j _
    have h1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  calc (∏ p ∈ (Finset.range z).filter (fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N),
        (1 + 4 / (p : ℝ)))
      ≤ ∏ k ∈ (Finset.range z).image (fun j : ℕ => 2 * j + 1), (1 + 4 / (k : ℝ)) := hstep
    _ = ∏ j ∈ Finset.range z, (1 + 4 / (2 * (j : ℝ) + 1)) := himage
    _ = ∏ j ∈ Finset.range z, ((2 * (j : ℝ) + 5) / (2 * (j : ℝ) + 1)) := hratio

/-- **矩的显式上界**：`divisorMoment N z ≤ 16 z²`（`z ≥ 1`）。 -/
theorem divisorMoment_le_sixteen_sq (N z : ℕ) (hz : 1 ≤ z) :
    divisorMoment N z ≤ 16 * (z : ℝ) ^ 2 := by
  rw [divisorMoment_eq_prod N z, primeFactors_primorialCopN]
  refine (prod_le_odd_image N z).trans ?_
  rw [prod_odd_ratio z]
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hz0 : (0 : ℝ) ≤ (z : ℝ) := by linarith
  nlinarith [sq_nonneg ((z : ℝ) - 1), hz1, hz0]

/-- **`MomentBound` 现在是无条件定理**（`z ≥ 3`）：由 `16 z²` 与 `log z ≥ 1` 得到
（`z ≥ 3 > e` ⇒ `1 + log z ≥ 2` ⇒ `(1+log z)^4 ≥ 16`）。 -/
theorem momentBound_holds (N z : ℕ) (hz : 3 ≤ z) : MomentBound N z := by
  refine ⟨(divisorMoment_le_sixteen_sq N z (by omega)).trans ?_⟩
  have hz3 : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hzpos : (0 : ℝ) < (z : ℝ) := by linarith
  have hlog : (1 : ℝ) ≤ Real.log (z : ℝ) := by
    rw [Real.le_log_iff_exp_le hzpos]
    calc Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_three
      _ ≤ (z : ℝ) := hz3
  have h2 : (2 : ℝ) ≤ 1 + Real.log (z : ℝ) := by linarith
  have h16 : (16 : ℝ) ≤ (1 + Real.log (z : ℝ)) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 4
    have h' : (2 : ℝ) ^ 4 = 16 := by norm_num
    linarith [h']
  have hz2 : (0 : ℝ) ≤ (z : ℝ) ^ 2 := sq_nonneg _
  nlinarith [h16, hz2]

/-- **`B3PerPrime.lo_le` 的最终单点形式**：矩前提已被定理消掉，只剩
`hrem`（`rem` 的包络）、`hcoef`（误差系数可吸收）、`hnumeric`（数值，(16)）。 -/
theorem lo_le_of_moment_sixteen {N p z : ℕ} {ε : ℝ} (hz3 : 3 ≤ z) (hN : 2 ≤ N) (hp : 0 < p)
    (hε : 0 ≤ ε) (hcoef : ε * (N : ℝ) / ((p : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤ 1)
    (hrem : ∀ d ∈ (primorialCopN N z).divisors,
      |(linSieve N p z (squarefree_primorialCopN N z)).rem d| ≤ errOf N p z ε d)
    (hnumeric : ((N : ℝ) / (p : ℝ) + 1) / sieveProd N z
        + (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4 ≤ segMain N p z + errTerm N ε p) :
    (S_C (AD (aSet N) p) N ((z : ℕ) : ℝ) : ℝ) ≤ segMain N p z + errTerm N ε p :=
  lo_le_of_errOf (by omega) hN hp hε hrem hcoef (momentBound_holds N z hz3) hnumeric

end Li2026
