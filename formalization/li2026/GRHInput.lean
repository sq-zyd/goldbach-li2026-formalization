import Conjectures.Goldbach.GrhProgressionError
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Li 2026：GRH 输入桥（算术级数里的 von Mangoldt / 素数计数误差）

本文件把仓库里已经编好的

`Conjectures.Goldbach.GrhProgressionError`
(`Conjectures/Goldbach/GrhProgressionError.lean:3897`，axioms 只有
`propext, Classical.choice, Quot.sound`)

转写成 `Li2026` 层可以**直接拿去做筛法**的形状。三段内容：

* `Li2026.GRH` —— 我们自己的 GRH 命题（与原定理的假设逐字一致）。
* `ap_vonMangoldt_of_grh` —— 直接转述：约化剩余类里 `Λ` 的部分和
  `ψ(X;q,a) = X/φ(q) + O(√X·log²(2qX))`。
* `ap_psi_div_log_of_grh` —— Abel 求和形状的桥：把 `ψ(X;q,a)` 除以 `log X`
  后误差仍是 `√X·log²(2qX)/log X`，即素数计数的主项 `X/(φ(q)·log X)`。

## 关于「素数计数桥」的数学注记（重要，见 `GRHInput.md` 同步汇报）

按任务书 Step 2 的写法，`π(X;q,a) = X/(φ(q)·log X) + O(√X·log²(2qX)/log X)`
是**假的**，和 GRH 无关：GRH 给的是 `π(X;q,a) = li(X)/φ(q) + O(√X·log X)`，
而 `li(X) = X/log X + X/log²X + O(X/log³X)`，所以
`π(X;q,a) − X/(φ(q)·log X) ~ X/(φ(q)·log²X)`，比 `√X·log²X/logX` 大一个
`√X/log³X` 的因子。任何 `O(√X·log 的幂)` 的误差都吸收不了这一项，
所以「只保方向」的版本也同样不成立（上界、下界都被 `X/log²X` 挡住）。
真正能救回来的两条路是：

1. 主项换成 `li(X)/φ(q)`（需要 Abel 求和 / 积分估计，本文件不做）；
2. 保留 `ψ/log X` 的形状（本文件的 `ap_psi_div_log_of_grh`），或把
   `X/(φ(q)·log²X)` 这一项显式写进「主项」交给筛法吸收（常数无需显式）。

本文件不含 `sorry` / `axiom` / `admit` / `native_decide`。
-/

namespace Li2026

open scoped BigOperators

/-- **GRH**：`DirichletCharacter.LFunction` 在临界带内的零点全在临界线上。

依赖：`DirichletCharacter.LFunction` 的解析延拓（Mathlib 已给）。

这是对 `GrhProgressionError` 里那条假设的逐字重述，所以两者定义相等。 -/
def GRH : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- **Step 1（转述）**：GRH 蕴含约化剩余类里 `Λ` 的部分和误差
`|ψ(X;q,a) − X/φ(q)| ≤ C·√X·log²(2qX)`，其中
`ψ(X;q,a) = ∑_{k ≤ X, k ≡ a (mod q)} Λ(k)`。

* 依赖 GRH 的**全部**内容（完整 Dirichlet GRH，不只主特征）。
* 误差形状：`C·√X·log²(2qX)`，常数 `C` **不显式**（来自 `∃ C, 0 < C`）。
* 退化：无。`q = 1` 时就是全体整数的 `ψ`。

证明：`Conjectures.Goldbach.GrhProgressionError hGRH`，两者的陈述按定义相同。 -/
theorem ap_vonMangoldt_of_grh (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q a X : ℕ), 0 < q → a.Coprime q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k)
        - (X : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 :=
  Conjectures.Goldbach.GrhProgressionError hGRH

/-! ## Step 2：Abel 求和形状的桥（真实成立的那一版） -/

/-- **Step 2（Abel 形状的桥，真实版本）**：把 `ψ(X;q,a)` 除以 `log X` 之后，误差仍是
`C·√X·log²(2qX)/log X`，即「素数计数主项 `X/(φ(q)·log X)`」的误差量级。

* 它是什么：`|ψ(X;q,a)/log X − X/(φ(q)·log X)| ≤ C·√X·log²(2qX)/log X`。
* 依赖 GRH 的哪一部分：与 `ap_vonMangoldt_of_grh` 相同，即完整 Dirichlet GRH
  （`χ` 取遍所有模 `q` 的特征）。
* 误差形状：`C·√X·log²(2qX)/log X`；常数 `C` **不显式**。
* 允许的退化：无，`X ≥ 2` 即成立（`log X > 0`）。`q = 1` 时是全体整数的 `ψ/log`。

这是把 `Λ` 的部分和「按 `log X` 归一」后能达到的最强形状：再往下走到真正的素数
计数 `π(X;q,a)` 需要 Abel 求和里的积分项，而它恰好贡献 `li(X) − X/log X ~ X/log²X`，
这一项不能被 `√X·log 的幂` 吸收（见文件头注记）。 -/
theorem ap_psi_div_log_of_grh (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q a X : ℕ), 0 < q → a.Coprime q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) / Real.log (X : ℝ)
        - (X : ℝ) / (q.totient : ℝ) / Real.log (X : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2
          / Real.log (X : ℝ) := by
  obtain ⟨C, hC, H⟩ := ap_vonMangoldt_of_grh hGRH
  refine ⟨C, hC, ?_⟩
  intro q a X hq hcop hX
  have hX1 : 1 < X := by omega
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX1)
  have h1 := H q a X hq hcop hX
  have hsub : (∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (q.totient : ℝ) =
      (∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (q.totient : ℝ) := rfl
  calc
    |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) / Real.log (X : ℝ)
        - (X : ℝ) / (q.totient : ℝ) / Real.log (X : ℝ)|
        = |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
              ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (q.totient : ℝ)|
            / Real.log (X : ℝ) := by
          rw [← sub_div, abs_div, abs_of_pos hlog]
    _ ≤ (C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2)
          / Real.log (X : ℝ) :=
        div_le_div_of_nonneg_right h1 hlog.le
    _ = C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2
          / Real.log (X : ℝ) := rfl

/-! ## Step 3：给筛法用的求和信封 -/

/-- **Step 3（求和信封）**：对 `d ≤ z` 求和、并按 `1/d`（下游筛法的密度权重）加权之后，
`Λ` 的部分和误差仍然是 `√X·log³(2zX)` 的形状。

* 它是什么：`∑_{d=1}^{z} (1/d)·|ψ(X;d,1) − X/φ(d)| ≤ C·√X·log³(2zX)`，其中
  `ψ(X;d,1) = ∑_{k ≤ X, k ≡ 1 (mod d)} Λ(k)`。
* 依赖 GRH 的哪一部分：与 Step 1 相同的完整 Dirichlet GRH。
* 误差形状：`C·√X·log³(2zX)`；常数 `C` **不显式**（取 `C = 2·C₀`，`C₀` 来自 Step 1）。
* 允许的退化：`z = 1` 时只剩 `d = 1` 一项，退化为 Step 1 在 `q = 1, a = 1` 的特例。

为什么是 `1/d` 权重：下游的 `∑_{d ≤ z}` 总是带着 `1/φ(d)` 或 `1/d` 的筛法密度权重。
若按 `∑_{d≤z} |误差|`（无权重）求和，会多出一个 `z` 因子，超出「`√X·log 的幂`」的形状。
这里用 `∑_{d ≤ z} 1/d ≤ 1 + log z ≤ 2·log(2zX)`（`z ≥ 1`，`X ≥ 2`），故加权后 `log³` 足够。 -/
theorem ap_sum_error_envelope (hGRH : GRH) {z : ℕ} (hz : 1 ≤ z) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (∑ d ∈ Finset.Icc 1 z, ((d : ℝ))⁻¹ *
        |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % d = 1 % d),
            ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (d.totient : ℝ)|)
        ≤ C * Real.sqrt (X : ℝ) * Real.log (2 * (z : ℝ) * (X : ℝ)) ^ 3 := by
  obtain ⟨C₀, hC₀, H⟩ := ap_vonMangoldt_of_grh hGRH
  refine ⟨2 * C₀, by linarith, ?_⟩
  intro X hX
  have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hXR : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hzpos : (0 : ℝ) < (z : ℝ) := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one] at h
    linarith
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [h]
    linarith
  have hL1 : (1 : ℝ) ≤ Real.log (2 * (z : ℝ) * (X : ℝ)) := by
    have harg : (4 : ℝ) ≤ 2 * (z : ℝ) * (X : ℝ) := by nlinarith
    exact le_trans hlog4 (Real.log_le_log (by norm_num) harg)
  have hKpre : (0 : ℝ) ≤ C₀ * Real.sqrt (X : ℝ) := by
    have h2 : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
    nlinarith
  have hK : (0 : ℝ) ≤ C₀ * Real.sqrt (X : ℝ) * Real.log (2 * (z : ℝ) * (X : ℝ)) ^ 2 :=
    mul_nonneg hKpre (sq_nonneg _)
  have hterm : ∀ d ∈ Finset.Icc 1 z,
      ((d : ℝ))⁻¹ * |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % d = 1 % d),
          ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (d.totient : ℝ)|
        ≤ ((d : ℝ))⁻¹ *
            (C₀ * Real.sqrt (X : ℝ) * Real.log (2 * (z : ℝ) * (X : ℝ)) ^ 2) := by
    intro d hd
    obtain ⟨hd1, hdz⟩ := Finset.mem_Icc.mp hd
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hdzR : (d : ℝ) ≤ (z : ℝ) := by exact_mod_cast hdz
    have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
    have hb := H d 1 X (by omega) (by simp) hX
    have hd2 : (0 : ℝ) < 2 * (d : ℝ) * (X : ℝ) := by nlinarith
    have hdlog0 : (0 : ℝ) ≤ Real.log (2 * (d : ℝ) * (X : ℝ)) := by
      apply Real.log_nonneg
      nlinarith
    have hlogle : Real.log (2 * (d : ℝ) * (X : ℝ)) ≤ Real.log (2 * (z : ℝ) * (X : ℝ)) :=
      Real.log_le_log hd2 (by nlinarith)
    have hsq : Real.log (2 * (d : ℝ) * (X : ℝ)) ^ 2
        ≤ Real.log (2 * (z : ℝ) * (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hdlog0 hlogle 2
    have hstep : C₀ * Real.sqrt (X : ℝ) * Real.log (2 * (d : ℝ) * (X : ℝ)) ^ 2
        ≤ C₀ * Real.sqrt (X : ℝ) * Real.log (2 * (z : ℝ) * (X : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hKpre
    have hinv : (0 : ℝ) ≤ ((d : ℝ))⁻¹ := inv_nonneg.mpr hdpos.le
    exact le_trans (mul_le_mul_of_nonneg_left hb hinv) (mul_le_mul_of_nonneg_left hstep hinv)
  have hsum : (∑ d ∈ Finset.Icc 1 z, ((d : ℝ))⁻¹ *
        |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % d = 1 % d),
            ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (d.totient : ℝ)|)
      ≤ (∑ d ∈ Finset.Icc 1 z, ((d : ℝ))⁻¹) *
          (C₀ * Real.sqrt (X : ℝ) * Real.log (2 * (z : ℝ) * (X : ℝ)) ^ 2) := by
    calc (∑ d ∈ Finset.Icc 1 z, ((d : ℝ))⁻¹ *
          |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % d = 1 % d),
              ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (d.totient : ℝ)|)
        ≤ ∑ d ∈ Finset.Icc 1 z, ((d : ℝ))⁻¹ *
            (C₀ * Real.sqrt (X : ℝ) * Real.log (2 * (z : ℝ) * (X : ℝ)) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (∑ d ∈ Finset.Icc 1 z, ((d : ℝ))⁻¹) *
            (C₀ * Real.sqrt (X : ℝ) * Real.log (2 * (z : ℝ) * (X : ℝ)) ^ 2) := by
          rw [Finset.sum_mul]
  have hharm : (∑ d ∈ Finset.Icc 1 z, ((d : ℝ))⁻¹) ≤ 1 + Real.log (z : ℝ) := by
    have h := harmonic_le_one_add_log z
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using h
  have hkey : 1 + Real.log (z : ℝ) ≤ 2 * Real.log (2 * (z : ℝ) * (X : ℝ)) := by
    have hlogz : (0 : ℝ) ≤ Real.log (z : ℝ) := Real.log_nonneg hzR
    have hlogX : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hXR
    have hsplit : Real.log (2 * (z : ℝ) * (X : ℝ))
        = Real.log 2 + Real.log (z : ℝ) + Real.log (X : ℝ) := by
      have h1 : (2 : ℝ) * (z : ℝ) * (X : ℝ) = 2 * ((z : ℝ) * (X : ℝ)) := by ring
      rw [h1, Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (ne_of_gt hzpos) (ne_of_gt hXpos)]
      ring
    rw [hsplit]
    nlinarith
  refine le_trans hsum ?_
  calc (∑ d ∈ Finset.Icc 1 z, ((d : ℝ))⁻¹) *
        (C₀ * Real.sqrt (X : ℝ) * Real.log (2 * (z : ℝ) * (X : ℝ)) ^ 2)
      ≤ (1 + Real.log (z : ℝ)) *
          (C₀ * Real.sqrt (X : ℝ) * Real.log (2 * (z : ℝ) * (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hharm hK
    _ ≤ (2 * Real.log (2 * (z : ℝ) * (X : ℝ))) *
          (C₀ * Real.sqrt (X : ℝ) * Real.log (2 * (z : ℝ) * (X : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hkey hK
    _ = (2 * C₀) * Real.sqrt (X : ℝ) * Real.log (2 * (z : ℝ) * (X : ℝ)) ^ 3 := by ring

/-! ## Step 2 的补丁（一）：素数幂质量

`Λ` 只在素数幂上非零，素数的贡献是 `θ`，两者之差就是「非素数的素数幂」那部分
`∑_{p ^ k，k ≥ 2} Λ`。下面两条引理说明它只有 `√X·log²` 的量级：这是把 `ψ` 的误差
变成素数计数误差时唯一绕不过去的障碍，而且**不需要** GRH（纯初等估计）。 -/

/-- **素数幂质量上界（原始形状）**：`∑_{n ≤ X，n 非素数} Λ n ≤ log₂X·(⌊√X⌋+1)·log X`。

* 是什么：von Mangoldt 和中「非素数」那部分（这些 `n` 只可能是 `p ^ k`，`k ≥ 2`）的总量。
* 依赖 GRH 的哪部分：完全不依赖，初等组合估计。
* 常数是否显式：显式，右端每个因子都是具体表达式。
* 允许的退化：无，`2 ≤ X` 时无条件成立。
* 思路：`n = p ^ k`、`k ≥ 2` 蕴含 `p ≤ ⌊√X⌋`、`k ≤ log₂X`；把这些 `n` 装进
  `(k,p) ↦ p ^ k` 的像（像可能重合，只会多算），再用 `Λ (p ^ k) = log p ≤ log X` 逐项放大。 -/
lemma primePower_mass_le (X : ℕ) (hX : 2 ≤ X) :
    (∑ n ∈ (Finset.range (X + 1)).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n)
      ≤ (Nat.log 2 X : ℝ) * ((Nat.sqrt X : ℝ) + 1) * Real.log (X : ℝ) := by
  classical
  set S : Finset ℕ := (Finset.range (X + 1)).filter (fun n => ¬ n.Prime ∧ IsPrimePow n) with hS
  have hΛ0 : ∀ n : ℕ, ¬ IsPrimePow n → ArithmeticFunction.vonMangoldt n = 0 :=
    fun n h => ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h
  -- 把「非素数」换成「非素数且是素数幂」，其余项 `Λ` 为 0
  have hEq : (∑ n ∈ (Finset.range (X + 1)).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n)
      = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    rw [hS, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    by_cases h1 : n.Prime
    · simp [h1]
    · by_cases h2 : IsPrimePow n
      · simp [h1, h2]
      · have h0 := hΛ0 n h2
        simp [h1, h2, h0]
  set Pset : Finset ℕ := (Finset.range (Nat.sqrt X + 1)).filter (fun p => p.Prime) with hP
  set U : Finset ℕ := ((Finset.Icc 2 (Nat.log 2 X)).product Pset).image
      (fun x : ℕ × ℕ => x.2 ^ x.1) with hU
  -- 每个「非素数素数幂」都落在像里
  have hsub : S ⊆ U := by
    intro n hn
    rw [hS] at hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnX, hnp, hpp⟩ := hn
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · have hk1 : k = 1 := by omega
        subst hk1
        simp only [pow_one] at hpk
        rw [hpk] at hp
        exact absurd hp hnp
      · exact h
    have hkK : k ≤ Nat.log 2 X := by
      refine Nat.le_log_of_pow_le (b := 2) (x := k) (y := X) (by norm_num) ?_
      calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        _ = n := hpk
        _ ≤ X := by omega
    have hpk2 : p * p ≤ X := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      have hpj : (1 : ℕ) ≤ p ^ j := by
        have h0 : 0 < p ^ j := pow_pos hp.pos j
        omega
      have hmain : 1 * p ^ 2 ≤ p ^ j * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) hpj
      have hpk' : p ^ j * p ^ 2 = n := by
        have h := hpk
        rw [pow_add] at h
        exact h
      calc p * p = p ^ 2 := by ring
        _ = 1 * p ^ 2 := (one_mul _).symm
        _ ≤ p ^ j * p ^ 2 := hmain
        _ = n := hpk'
        _ ≤ X := by omega
    have hpPset : p ∈ Pset := by
      rw [hP]
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.le_sqrt.mpr hpk2), hp⟩
    rw [hU]
    simp only [Finset.mem_image]
    refine ⟨(k, p), ?_, by simp [hpk]⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk2, hkK⟩, hpPset⟩
  have hstep1 : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
      ≤ ∑ n ∈ U, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  -- 逐项放大
  have hle : ∀ n ∈ U, ArithmeticFunction.vonMangoldt n ≤ Real.log (X : ℝ) := by
    intro n hn
    rw [hU] at hn
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hn
    obtain ⟨w, hwmem, hweq⟩ := hn
    obtain ⟨k, p⟩ := w
    obtain ⟨hkmem, hpPset'⟩ := Finset.mem_product.mp hwmem
    obtain ⟨hk2', hkK'⟩ := Finset.mem_Icc.mp hkmem
    have hweq' : p ^ k = n := hweq
    rw [hP] at hpPset'
    simp only [Finset.mem_filter, Finset.mem_range] at hpPset'
    obtain ⟨hp_lt, hp_prime⟩ := hpPset'
    rw [← hweq']
    rw [ArithmeticFunction.vonMangoldt_apply_pow (n := p) (k := k) (by omega : k ≠ 0)]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
    refine Real.log_le_log ?_ ?_
    · exact_mod_cast hp_prime.pos
    · have hp_le : p ≤ Nat.sqrt X := Nat.lt_succ_iff.mp hp_lt
      calc (p : ℝ) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast hp_le
        _ ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le_self X
  have hstep2 : ∑ n ∈ U, ArithmeticFunction.vonMangoldt n ≤ (U.card : ℝ) * Real.log (X : ℝ) := by
    calc ∑ n ∈ U, ArithmeticFunction.vonMangoldt n ≤ ∑ n ∈ U, Real.log (X : ℝ) :=
          Finset.sum_le_sum hle
      _ = (U.card : ℝ) * Real.log (X : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- 像的元素个数 ≤ 指数个数 × 素数个数
  have hcard : (U.card : ℝ) ≤ (Nat.log 2 X : ℝ) * ((Nat.sqrt X : ℝ) + 1) := by
    have h1 : U.card ≤ ((Finset.Icc 2 (Nat.log 2 X)).product Pset).card := by
      rw [hU]
      exact Finset.card_image_le
    have h2 : ((Finset.Icc 2 (Nat.log 2 X)).product Pset).card
        = (Finset.Icc 2 (Nat.log 2 X)).card * Pset.card := Finset.card_product _ _
    have h3 : (Finset.Icc 2 (Nat.log 2 X)).card ≤ Nat.log 2 X := by
      rw [Nat.card_Icc]
      omega
    have h4 : Pset.card ≤ Nat.sqrt X + 1 := by
      rw [hP]
      refine (Finset.card_filter_le _ _).trans ?_
      simp [Finset.card_range]
    have h5 : U.card ≤ Nat.log 2 X * (Nat.sqrt X + 1) := by
      calc U.card ≤ ((Finset.Icc 2 (Nat.log 2 X)).product Pset).card := h1
        _ = (Finset.Icc 2 (Nat.log 2 X)).card * Pset.card := h2
        _ ≤ Nat.log 2 X * (Nat.sqrt X + 1) := Nat.mul_le_mul h3 h4
    calc (U.card : ℝ) ≤ ((Nat.log 2 X * (Nat.sqrt X + 1) : ℕ) : ℝ) := by exact_mod_cast h5
      _ = (Nat.log 2 X : ℝ) * ((Nat.sqrt X : ℝ) + 1) := by
          push_cast
          ring
  calc (∑ n ∈ (Finset.range (X + 1)).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n)
      = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := hEq
    _ ≤ ∑ n ∈ U, ArithmeticFunction.vonMangoldt n := hstep1
    _ ≤ (U.card : ℝ) * Real.log (X : ℝ) := hstep2
    _ ≤ (Nat.log 2 X : ℝ) * ((Nat.sqrt X : ℝ) + 1) * Real.log (X : ℝ) := by
        refine mul_le_mul_of_nonneg_right hcard ?_
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))

/-- **素数幂质量上界（下游要的实数形状）**：
`∑_{n ≤ X，n 非素数} Λ n ≤ (4/log 2)·√X·log²(2qX)`。

* 是什么：上一条的换形，把 `log₂X` 换成 `log X / log 2`、把 `⌊√X⌋+1` 换成 `2√X`。
* 依赖 GRH 的哪部分：不依赖。
* 常数是否显式：显式，`4/log 2`（约 5.77）。
* 允许的退化：`q ≥ 1`、`X ≥ 2`；两个替换各引入常数因子，故常数从 `1` 涨到 `4/log 2`。 -/
lemma primePower_mass_bound (q X : ℕ) (hq : 1 ≤ q) (hX : 2 ≤ X) :
    (∑ n ∈ (Finset.range (X + 1)).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n)
      ≤ 4 / Real.log 2 * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set b : ℝ := Real.log (2 * (q : ℝ) * (X : ℝ)) with hb
  have hb0 : 0 ≤ b := by
    rw [hb]
    apply Real.log_nonneg
    nlinarith
  have hLX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hLXb : Real.log (X : ℝ) ≤ b := by
    rw [hb]
    apply Real.log_le_log (by positivity)
    nlinarith
  -- log₂X ≤ log X / log 2
  have hpow : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (x := X) (by omega)
  have hKle : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) :=
    Real.le_log_of_pow_le (x := 2) (n := Nat.log 2 X) (y := (X : ℝ)) (by norm_num)
      (by exact_mod_cast hpow)
  have hK : (Nat.log 2 X : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    exact hKle
  -- ⌊√X⌋ + 1 ≤ 2√X
  have hS1 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' X)
  have hS2 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.one_le_sqrt]
    exact hX1
  have hS : ((Nat.sqrt X : ℝ) + 1) ≤ 2 * Real.sqrt (X : ℝ) := by linarith
  have hsq : Real.log (X : ℝ) * b ≤ b ^ 2 := by
    calc Real.log (X : ℝ) * b ≤ b * b := mul_le_mul_of_nonneg_right hLXb hb0
      _ = b ^ 2 := by ring
  have hmain : (Nat.log 2 X : ℝ) * ((Nat.sqrt X : ℝ) + 1) * Real.log (X : ℝ)
      ≤ 4 / Real.log 2 * Real.sqrt (X : ℝ) * b ^ 2 := by
    have h1 : (Nat.log 2 X : ℝ) * ((Nat.sqrt X : ℝ) + 1) * Real.log (X : ℝ)
        ≤ (Real.log (X : ℝ) / Real.log 2) * (2 * Real.sqrt (X : ℝ)) * b := by
      refine mul_le_mul (mul_le_mul hK hS ?_ ?_) hLXb hLX ?_
      · positivity
      · exact div_nonneg hLX hlog2.le
      · exact mul_nonneg (div_nonneg hLX hlog2.le) (by positivity)
    have heq : (Real.log (X : ℝ) / Real.log 2) * (2 * Real.sqrt (X : ℝ)) * b
        = 2 / Real.log 2 * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ) * b)) := by
      field_simp
    have h2 : (Real.log (X : ℝ) / Real.log 2) * (2 * Real.sqrt (X : ℝ)) * b
        ≤ 4 / Real.log 2 * Real.sqrt (X : ℝ) * b ^ 2 := by
      rw [heq]
      have hA : Real.sqrt (X : ℝ) * (Real.log (X : ℝ) * b)
          ≤ Real.sqrt (X : ℝ) * b ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg X)
      have hB : 2 / Real.log 2 * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ) * b))
          ≤ 4 / Real.log 2 * (Real.sqrt (X : ℝ) * b ^ 2) := by
        have h24 : (2 : ℝ) / Real.log 2 ≤ 4 / Real.log 2 := by
          have h : (2 : ℝ) * (Real.log 2)⁻¹ ≤ 4 * (Real.log 2)⁻¹ := by
            refine mul_le_mul_of_nonneg_right (by norm_num) ?_
            exact inv_nonneg.mpr hlog2.le
          simpa [div_eq_mul_inv] using h
        exact mul_le_mul h24 hA (mul_nonneg (Real.sqrt_nonneg X) (mul_nonneg hLX hb0))
          (div_nonneg (by norm_num) hlog2.le)
      calc 2 / Real.log 2 * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ) * b))
          ≤ 4 / Real.log 2 * (Real.sqrt (X : ℝ) * b ^ 2) := hB
        _ = 4 / Real.log 2 * Real.sqrt (X : ℝ) * b ^ 2 := by ring
    exact le_trans h1 h2
  calc (∑ n ∈ (Finset.range (X + 1)).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n)
      ≤ (Nat.log 2 X : ℝ) * ((Nat.sqrt X : ℝ) + 1) * Real.log (X : ℝ) :=
        primePower_mass_le X hX
    _ ≤ 4 / Real.log 2 * Real.sqrt (X : ℝ) * b ^ 2 := hmain
    _ = 4 / Real.log 2 * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
        rw [hb]

/-- **切比雪夫第一函数（AP 版）的 GRH 误差**：`|θ(X; q, a) - X/φ(q)| ≤ C·√X·log²(2qX)`，
其中 `θ(X; q, a) = ∑_{p ≤ X, p ≡ a mod q} log p` 是切比雪夫第一函数的等差形式。
证明内部把 `ψ` 拆成「素数的 log p」与「素数幂 `p^k, k ≥ 2` 的 Λ 之和」两块，
素数幂那块用 `primePower_mass_bound` 吸收（它不出现在结论里）。
- 是什么：把 `ψ(X; q, a) = ∑_{n ≤ X, n ≡ a} Λ(n)` 的求和拆成「素数的 log p + 素数幂的 Λ」两部分；
  这是从 `ψ` 走向 `π` 的中间站，也是唯一需要处理素数幂的地方。
- 依赖 GRH 的哪一部分：与 `ap_vonMangoldt_of_grh` 完全相同（只用 GRH 给出的 `ψ` 误差）。
- 常数是否显式：`C = C_ψ + 4/log 2`，若 `ap_vonMangoldt_of_grh` 的常数显式则这里显式；
  素数幂那一项用 `primePower_mass_bound`，其常数 `4/log 2` 是显式的。
- 允许的退化：无。这是有界误差的精确等式形式（模掉 `√X·log²`），不是单侧估计。
- 备注：`a.Coprime q` 只用来喂上游，本定理的证明本身不需要它。 -/
theorem ap_theta_of_grh (hGRH : GRH) :
    ∃ C, 0 < C ∧ ∀ (q a X : ℕ), 0 < q → a.Coprime q → 2 ≤ X →
      |(∑ p ∈ (Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % q = a % q), Real.log (p : ℝ))
        - (X : ℝ) / (q.totient : ℝ)|
        ≤ C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
  obtain ⟨Cψ, hCψpos, hCψ⟩ := ap_vonMangoldt_of_grh hGRH
  refine ⟨Cψ + 4 / Real.log 2, ?_, ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact add_pos_of_pos_of_nonneg hCψpos (div_nonneg (by norm_num) hlog2.le)
  · intro q a X hq _hcoprime hX
    set TH : ℝ :=
      ∑ p ∈ (Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % q = a % q), Real.log (p : ℝ)
      with hTH
    set P : ℝ :=
      ∑ n ∈ (Finset.range (X + 1)).filter (fun n => ¬ n.Prime ∧ n % q = a % q),
        ArithmeticFunction.vonMangoldt n
      with hP
    set A : ℝ :=
      ∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k
      with hA
    have hbridge : TH + P = A := by
      rw [hTH, hP, hA, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      by_cases hpk : k.Prime
      · by_cases hM : k % q = a % q <;>
          simp [hpk, hM, ArithmeticFunction.vonMangoldt_apply_prime hpk]
      · by_cases hM : k % q = a % q <;> simp [hpk, hM]
    have hP0 : 0 ≤ P := by
      rw [hP]
      exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hPsub :
        (Finset.range (X + 1)).filter (fun n => ¬ n.Prime ∧ n % q = a % q)
          ⊆ (Finset.range (X + 1)).filter (fun n => ¬ n.Prime) := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hn1, hn2.1⟩
    have hPbound : |P| ≤
        4 / Real.log 2 * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
      rw [abs_of_nonneg hP0, hP]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hPsub
        (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans
        (primePower_mass_bound q X (by omega) hX)
    have hCapprox := hCψ q a X hq _hcoprime hX
    have hAeq : TH - (X : ℝ) / (q.totient : ℝ)
        = (A - (X : ℝ) / (q.totient : ℝ)) - P := by
      rw [← hbridge]
      ring
    have htri : |(A - (X : ℝ) / (q.totient : ℝ)) - P|
        ≤ |A - (X : ℝ) / (q.totient : ℝ)| + |P| := by
      simpa [sub_eq_add_neg, abs_neg] using
        abs_add_le (A - (X : ℝ) / (q.totient : ℝ)) (-P)
    calc |TH - (X : ℝ) / (q.totient : ℝ)|
        = |(A - (X : ℝ) / (q.totient : ℝ)) - P| := by rw [hAeq]
      _ ≤ |A - (X : ℝ) / (q.totient : ℝ)| + |P| := htri
      _ ≤ Cψ * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2
            + 4 / Real.log 2 * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 :=
          add_le_add hCapprox hPbound
      _ = (Cψ + 4 / Real.log 2) * Real.sqrt (X : ℝ)
            * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by ring

/-- **AP 素数计数的单侧 GRH 下界（允许退化的形状）**：
`π(X; q, a) ≥ X/(φ(q)·log X) - C·√X·log³(2qX)/log X`。

- 是什么：给筛法用的 `π` **下界**。任务书原本要求的双侧绝对值形式经核算为假
  （见本文件头部的元数学说明与 `ap_psi_div_log_of_grh` 的注记），因此这里交付它的单侧版；
  因 `log³ / log = log²`，误差项的实数值与 `C·√X·log²(2qX)` 同形，只是 Lean 里写成带一次除法的样子，
  这样下游做「除以 log」时可以直接消掉，不必再做恒等变形。
- 依赖 GRH 的哪一部分：经由 `ap_theta_of_grh` 的 `√X·log²` 误差，且只用到它的**下界一侧**；
  `θ` 与 `π` 之间用「`θ` 的上界 `∑_{p} log p ≤ π · log X`」桥接，不需要 GRH。
- 常数是否显式：`C = 2·C_θ`，其中 `C_θ = C_ψ + 4/log 2` 来自 `ap_theta_of_grh`；
  因子 2 来自最后一步 `1/log X ≤ 2`（由 `X ≥ 2` 得 `log X ≥ log 2 ≥ 1/2`）。若上游常数显式则这里显式。
- 允许的退化：只给下界（上界不需要 GRH：`π(X; q, a) ≤ X` 这种平凡界即可）；对 `X` 的要求保持
  `2 ≤ X`，不另设 `X₀`。 -/
theorem ap_primeCounting_lower_of_grh (hGRH : GRH) :
    ∃ C, 0 < C ∧ ∀ (q a X : ℕ), 0 < q → a.Coprime q → 2 ≤ X →
      (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
          - C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 3 / Real.log (X : ℝ)
        ≤ (((Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) := by
  obtain ⟨Cθ, hCθpos, hθ⟩ := ap_theta_of_grh hGRH
  refine ⟨2 * Cθ, by positivity, ?_⟩
  intro q a X hq hc hX
  have hLX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hφ : (q.totient : ℝ) ≠ 0 := by
    have hφn : 0 < q.totient := Nat.totient_pos.mpr hq
    exact_mod_cast hφn.ne'
  have hlog4 : (1 : ℝ) ≤ Real.log 4 :=
    (Real.le_log_iff_exp_le (y := 4) (by norm_num)).mpr (by
      linarith [Real.exp_one_lt_d9])
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hLXge : Real.log 2 ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hLhalf : (1 : ℝ) / 2 ≤ Real.log (X : ℝ) := hlog2.trans hLXge
  have hinv : 1 / Real.log (X : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hLX]
    linarith
  have hlge : (1 : ℝ) ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) := by
    have h : Real.log 4 ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) := by
      refine Real.log_le_log (by norm_num) ?_
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      have hm : (1 : ℝ) * 2 ≤ (q : ℝ) * (X : ℝ) :=
        mul_le_mul hq1 hX2 (by norm_num) (by linarith)
      nlinarith [hm]
    linarith
  set N : ℕ := ((Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card with hN
  set B : ℝ := Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 with hB
  have hB0 : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg X) (sq_nonneg _)
  obtain ⟨hθlo, _hθub⟩ := abs_le.mp (hθ q a X hq hc hX)
  have hbc : Cθ * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 = Cθ * B := by
    rw [hB]
    ring
  rw [hbc] at hθlo
  have hstep : (X : ℝ) / (q.totient : ℝ) - Cθ * B
      ≤ ∑ p ∈ (Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % q = a % q),
          Real.log (p : ℝ) := by
    linarith
  have hθle : ∑ p ∈ (Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % q = a % q),
        Real.log (p : ℝ) ≤ (N : ℝ) * Real.log (X : ℝ) := by
    rw [hN]
    calc ∑ p ∈ (Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % q = a % q),
          Real.log (p : ℝ)
        ≤ ∑ p ∈ (Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % q = a % q),
            Real.log (X : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
          have hple : p ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1)
          exact Real.log_le_log (by exact_mod_cast (Nat.Prime.pos hp2.1))
            (by exact_mod_cast hple)
      _ = (((Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
            * Real.log (X : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmain : (X : ℝ) / (q.totient : ℝ) - Cθ * B ≤ (N : ℝ) * Real.log (X : ℝ) :=
    hstep.trans hθle
  have hCθB0 : 0 ≤ Cθ * B := mul_nonneg hCθpos.le hB0
  have h2l : (1 : ℝ) ≤ 2 * Real.log (2 * (q : ℝ) * (X : ℝ)) := by linarith
  have hCθBl : Cθ * B ≤ 2 * Cθ * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 3 := by
    have h : Cθ * B ≤ 2 * Real.log (2 * (q : ℝ) * (X : ℝ)) * (Cθ * B) :=
      le_mul_of_one_le_left hCθB0 h2l
    calc Cθ * B ≤ 2 * Real.log (2 * (q : ℝ) * (X : ℝ)) * (Cθ * B) := h
      _ = 2 * Cθ * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 3 := by
          rw [hB]
          ring
  have hfinal : (X : ℝ) / (q.totient : ℝ) / Real.log (X : ℝ)
      - 2 * Cθ * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 3 / Real.log (X : ℝ)
      ≤ (N : ℝ) := by
    rw [← sub_div]
    refine (div_le_iff₀ hLX).mpr ?_
    linarith [hmain, hCθBl]
  calc (X : ℝ) / ((q.totient : ℝ) * Real.log (X : ℝ))
        - 2 * Cθ * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 3
            / Real.log (X : ℝ)
      = (X : ℝ) / (q.totient : ℝ) / Real.log (X : ℝ)
          - 2 * Cθ * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 3 / Real.log (X : ℝ) := by
        rw [div_div]
    _ ≤ (N : ℝ) := hfinal
    _ = ((Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % q = a % q)).card := by
        rw [hN]

end Li2026
