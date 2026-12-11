import Mathlib
import Conjectures.Goldbach.Li2026Chain.PaperImpliesFrozen
import Conjectures.Goldbach.Li2026Chain.D12Bridge

/-!
# Honest encoding of the paper's Theorem 1.1

The file `chain/PaperImpliesFrozen.lean` states its hypothesis directly about
`W`, which is *stronger* than the paper (the paper bounds `D_{1,2}`). This file
repairs that: `paperThmHonest` is the faithful form (about `D12`), and
`honest_implies_frozen` derives the frozen statement from it.

The step `theta N -> infinity` is a genuine mathematical fact
(`theta N = C(N) * N / (log N)^2` and `C(N) >= twinConst > 0`), but it is **not
proved here**: it enters as the explicit hypothesis `thetaUnbounded`. Nothing is
faked - the hypothesis is visible in the statement, not hidden in an axiom.
-/

open Li2026
open Filter
open scoped BigOperators

namespace Li2026Chain

/-- 论文 Thm 1.1 的**忠实**编码：关于 `D_{1,2}`，不是关于 `W`。 -/
def paperThmHonest : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N → (19728 / 10000 : ℝ) * theta N ≤ (D12 N : ℝ)

/-- 缺口：`theta` 无界（`theta N = C(N)·N/(log N)²`，`C(N) ≥ twinConst ≥ 1/2`）。
这是真实数学事实，本文件将其作为显式假设，不假装已证。 -/
def thetaUnbounded : Prop :=
  ∀ M : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ theta N

/-- 论文命题 + `theta` 无界 ⟹ `Frozen`。这是对交接文档缺失一步的修补。
用 `TmpGap.D12_le_W_succ`：`D12 N ≤ W N + 1`，故 `W N ≥ D12 N − 1`，
差 1 被 `eps·theta N ≥ 1` 吸收。 -/
theorem honest_implies_frozen (h : paperThmHonest) (hu : thetaUnbounded) : Frozen := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hu (1 / ε)
  have hN₁' : ∀ᶠ N : ℕ in atTop, 1 ≤ ε * theta N := by
    refine Filter.eventually_atTop.mpr ⟨N₁, fun N hN => ?_⟩
    have hM := hN₁ N hN
    have := (div_le_iff₀ hε).mp hM  -- 1/eps ≤ theta N ⟹ 1 ≤ theta N * eps
    linarith
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp h
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp hN₁'
  refine Filter.eventually_atTop.mpr ⟨max N₂ N₃, fun N hN hEven => ?_⟩
  have hD := hN₂ N (le_of_max_le_left hN) hEven   -- 1.9728·θ ≤ D12
  have hE := hN₃ N (le_of_max_le_right hN)         -- 1 ≤ ε·θ
  have hW : (D12 N : ℝ) ≤ (W N : ℝ) + 1 := by
    exact_mod_cast D12_le_W_succ N
  have hconst : (19728 / 10000 : ℝ) = 1233 / 625 := by norm_num
  -- (1233/625 − ε)·θ = 19728/10000·θ − ε·θ ≤ 19728/10000·θ − 1 ≤ D12 − 1 ≤ W
  have hstep : (1233 / 625 - ε) * theta N + 1 ≤ (19728 / 10000 : ℝ) * theta N := by
    rw [hconst]; linarith
  linarith

end Li2026Chain

#print axioms Li2026Chain.honest_implies_frozen
