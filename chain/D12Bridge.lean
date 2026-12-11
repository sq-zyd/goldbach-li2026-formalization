import Mathlib
import Conjectures.Goldbach.Li2026Chain.PaperImpliesFrozen

/-!
# Bridge: `D_{1,2}` vs the platform's `W`

Independent verification (produced by a second AI, then recompiled here) of the
one-element gap between the paper's counter and the platform's set:

* `D_{1,2}` (paper eq. (1), `main.tex:97`): `p <= N` prime, `N - p = P_2`;
  `1` **is** a `P_2` (zero prime factors), so `p = N - 1` counts.
* `W` (platform statement): `N = p + r*q` with `q` prime, hence `N - p >= 2`,
  so `p = N - 1` does **not** count.

Consequently `D_{1,2}` and `W` differ by at most one element, and the direction
needed to transfer a lower bound is `D12 N <= W N + 1`, proved below as
`D12_le_W_succ`. Both directions are machine-checked, no `sorry`, no `axiom`.
-/

/-!
# 独立复核 Q1：`D_{1,2}` 与 `W` 的精确关系

`Li2026PaperImpliesFrozen.lean` 把 `paperThm` 写成关于 `W` 的下界，但论文 Thm 1.1
是关于 `D_{1,2}` 的。二者**不是同一集合**：

* `D_{1,2}`（`main.tex:95-98`）：`p ≤ N` 素数，`N-p = P_2`，其中 `P_2` = 至多 2 个素因子（计重数）。
  **`1` 是 `P_2`**（零个素因子），故 `p = N-1` 计入 `D_{1,2}`。
* `W`（平台原文）：`N = p + r*q`，`q` 素数 ⇒ `N - p ≥ 2`，**`p = N-1` 不计入**。

因此 `W` 与 `D_{1,2}` 差恰好至多一个元素。方向至关重要：
要由 `D_{1,2}` 的下界推出 `W` 的下界，需要的是 `D12 N ≤ W N + 1`。
本文件证明这两个方向的精确刻画。
-/

open Li2026
open scoped BigOperators

namespace Li2026Chain

/-- 论文 `D_{1,2}`：`p ≤ N` 素数，`N-p = 1` 或 `N-p` 素数或 `N-p = r*q`（r,q 素数）。 -/
noncomputable def D12 (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter (fun p : ℕ =>
    p.Prime ∧ (N - p = 1 ∨ (N - p).Prime ∨
      ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N - p = r * q))).card

/-- 方向一：`W N ≤ D12 N`（`W` 是 `D_{1,2}` 的子集计数）。 -/
theorem W_le_D12 (N : ℕ) : W N ≤ D12 N := by
  classical
  unfold W D12
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  rcases hp with ⟨hlt, hprime, r, q, hr, hq, hle, hN⟩
  refine ⟨hlt, hprime, ?_⟩
  rcases hr with rfl | hrp
  · exact Or.inr (Or.inl (by
      have hqeq : N - p = q := by omega
      rw [hqeq]
      exact hq))
  · exact Or.inr (Or.inr ⟨r, q, hrp, hq, hle, by omega⟩)

/-- 方向二（关键）：`D12 N ≤ W N + 1`。
唯一可能不落入 `W` 的 `p` 是 `N - p = 1`，即 `p = N-1`，至多一个元素。 -/
theorem D12_le_W_succ (N : ℕ) : D12 N ≤ W N + 1 := by
  classical
  -- 关键包含：A \ B ⊆ {p : N - p = 1}
  have hsub : ∀ p : ℕ, p.Prime → p ≤ N →
      (N - p = 1 ∨ (N - p).Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N - p = r * q) →
      p ∉ ((Finset.range (N + 1)).filter (fun p : ℕ =>
        p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ N = p + r * q)) →
      N - p = 1 := by
    intro p hprime hle hcond hnotB
    rcases hcond with h1 | hprime_np | ⟨r, q, hr, hq, hqr, hN⟩
    · exact h1
    · -- N - p 素数：取 r = 1, q = N - p
      exfalso; apply hnotB
      simp only [Finset.mem_filter, Finset.mem_range, hprime, true_and]
      have hlt : p < N + 1 := by omega
      simp only [hlt, true_and]
      refine ⟨1, N - p, Or.inl rfl, hprime_np, ?_, by omega⟩
      have hq2 : 2 ≤ N - p := by
        have hne1 : N - p ≠ 1 := by
          intro hc; rw [hc] at hprime_np; exact absurd hprime_np (by decide)
        have hne0 : N - p ≠ 0 := by
          intro hc; rw [hc] at hprime_np; exact absurd hprime_np (by decide)
        omega
      omega
    · -- N - p = r*q
      exfalso; apply hnotB
      simp only [Finset.mem_filter, Finset.mem_range, hprime, true_and]
      have hlt : p < N + 1 := by omega
      simp only [hlt, true_and]
      exact ⟨r, q, Or.inr hr, hq, hqr, by omega⟩
  -- A ⊆ B ∪ {N-1}
  unfold D12 W
  have hAB : ((Finset.range (N + 1)).filter (fun p : ℕ =>
      p.Prime ∧ (N - p = 1 ∨ (N - p).Prime ∨
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N - p = r * q)))
      ⊆ ((Finset.range (N + 1)).filter (fun p : ℕ =>
        p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ N = p + r * q))
      ∪ ({N - 1} : Finset ℕ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton] at hp ⊢
    rcases hp with ⟨hlt, hprime, hcond⟩
    have hle : p ≤ N := by omega
    by_cases hmem : p ∈ ((Finset.range (N + 1)).filter (fun p : ℕ =>
        p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ N = p + r * q))
    · left
      simp only [Finset.mem_filter, Finset.mem_range] at hmem ⊢
      exact ⟨hmem.1, hmem.2⟩
    · right
      have h1 : N - p = 1 := hsub p hprime hle hcond hmem
      omega
  calc ((Finset.range (N + 1)).filter (fun p : ℕ =>
        p.Prime ∧ (N - p = 1 ∨ (N - p).Prime ∨
          ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N - p = r * q))).card
      ≤ (((Finset.range (N + 1)).filter (fun p : ℕ =>
          p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ N = p + r * q))
        ∪ ({N - 1} : Finset ℕ)).card := Finset.card_le_card hAB
    _ ≤ ((Finset.range (N + 1)).filter (fun p : ℕ =>
          p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ N = p + r * q)).card
        + ({N - 1} : Finset ℕ).card := Finset.card_union_le _ _
    _ = ((Finset.range (N + 1)).filter (fun p : ℕ =>
          p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ N = p + r * q)).card + 1 := by
        rw [Finset.card_singleton]

end Li2026Chain

#print axioms Li2026Chain.W_le_D12
#print axioms Li2026Chain.D12_le_W_succ
