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
theorem divisorMoment_eq_prod (N z : ℕ) (hP : Squarefree (primorialCopN N z)) :
    divisorMoment N z = ∏ p ∈ (primorialCopN N z).primeFactors, (1 + 4 / (p : ℝ)) := by
  have h0 : primorialCopN N z ≠ 0 := hP.ne_zero
  unfold divisorMoment
  rw [sum_divisors_eq_sum_powerset hP h0]
  rw [Finset.prod_one_add (f := fun p : ℕ => 4 / (p : ℝ))]
  refine Finset.sum_congr rfl ?_
  intro t ht
  exact tau_sq_div_prod_eq (fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp))

end Li2026
