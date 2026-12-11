import Mathlib
import Conjectures.Goldbach.Li2026Chain.PaperImpliesFrozen

/-!
# Li 2026 Thm 1.1 and the frozen proposition: the `D_{1,2}` bridge

`Li2026PaperImpliesFrozen.lean` states `paperThm` as a lower bound for `W`, but the paper's
Theorem 1.1 (`main.tex:115-119`) is about the counter `D_{1,2}` of eq. (1) (`main.tex:97`):

* `D_{1,2}(N) = |{p <= N : p prime, N - p = P_2}|`, where `P_2` is "at most two prime
  factors, counted with multiplicity".  `1` is a `P_2` (zero prime factors), so `p = N - 1`
  **is** counted in `D_{1,2}`.
* `W N` (platform frozen statement) requires `N = p + r * q` with `q` prime, hence
  `N - p >= 2`: `p = N - 1` is **not** counted.

The two counts therefore differ by at most the single element `p = N - 1`.  This file makes
that precise in both directions:

* `W_le_D12 : W N <= D12 N` (the `W` set is contained in the `D_{1,2}` set);
* `D12_le_W_succ : D12 N <= W N + 1` (the only possible extra element is `p = N - 1`).

The direction needed to derive the frozen statement from the paper is the second one.  The
resulting constant loss is `1`, which is absorbed by `eps * theta N` because `theta` is
unbounded (`Li2026.theta_unbounded`, proved in `Li2026PaperImpliesFrozen.lean`).  Hence

`paperThmHonest` (the faithful encoding of Thm 1.1, about `D_{1,2}`) implies `Frozen`.

No `sorry`, no `axiom`.
-/

open Filter
open scoped BigOperators

namespace Li2026

/-- The paper's counter `D_{1,2}` (eq. (1), `main.tex:97`): primes `p <= N` such that `N - p`
is `1`, a prime, or a product of two primes.

For `N - p = r * q` we may assume `r <= q` (canonical representation), so this is exactly the
paper's `N - p = P_2`.  (The `r = 1` case, i.e. `N - p` prime, is listed separately so that
membership is decided by a decidable predicate.) -/
noncomputable def D12 (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter (fun p : ℕ =>
    p.Prime ∧ (N - p = 1 ∨ (N - p).Prime ∨
      ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N - p = r * q))).card

/-- Direction one: `W N <= D12 N`; every `p` counted by `W` is also counted by `D_{1,2}`. -/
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

/-- Direction two (the key one): `D12 N <= W N + 1`.  The only possible `p` counted by
`D_{1,2}` but not by `W` is the one with `N - p = 1`, i.e. `p = N - 1`. -/
theorem D12_le_W_succ (N : ℕ) : D12 N ≤ W N + 1 := by
  classical
  -- Key inclusion: `D_{1,2} \ W ⊆ {N - 1}`.
  have hsub : ∀ p : ℕ, p.Prime → p ≤ N →
      (N - p = 1 ∨ (N - p).Prime ∨ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r ≤ q ∧ N - p = r * q) →
      p ∉ ((Finset.range (N + 1)).filter (fun p : ℕ =>
        p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ N = p + r * q)) →
      N - p = 1 := by
    intro p hprime hle hcond hnotB
    rcases hcond with h1 | hprime_np | ⟨r, q, hr, hq, hqr, hN⟩
    · exact h1
    · -- `N - p` is prime: take `r = 1`, `q = N - p`.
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
    · -- `N - p = r * q`
      exfalso; apply hnotB
      simp only [Finset.mem_filter, Finset.mem_range, hprime, true_and]
      have hlt : p < N + 1 := by omega
      simp only [hlt, true_and]
      exact ⟨r, q, Or.inr hr, hq, hqr, by omega⟩
  -- `D_{1,2} ⊆ W ∪ {N - 1}`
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

/-! ## The faithful form of Theorem 1.1 and its implication -/

/-- The faithful encoding of paper Thm 1.1 (`main.tex:115-119`): the bound is about the
paper's counter `D_{1,2}` (eq. (1), `main.tex:97`), not about `W`. -/
def paperThmHonest : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N → (19728 / 10000 : ℝ) * theta N ≤ (D12 N : ℝ)

/-- **The faithful paper statement implies the frozen proposition.**

`D12 N <= W N + 1` (`D12_le_W_succ`) gives `W N >= D12 N - 1`, and the loss of `1` is absorbed
by `eps * theta N` because `theta N -> +infinity` (`Li2026.theta_unbounded`).  No extra
hypothesis is needed. -/
theorem honest_implies_frozen (h : paperThmHonest) : Frozen := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := theta_unbounded (1 / ε)
  have hN₁' : ∀ᶠ N : ℕ in atTop, 1 ≤ ε * theta N := by
    refine eventually_atTop.mpr ⟨N₁, fun N hN => ?_⟩
    have hM := hN₁ N hN
    have := (div_le_iff₀ hε).mp hM
    nlinarith
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp h
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hN₁'
  refine eventually_atTop.mpr ⟨max N₂ N₃, fun N hN hEven => ?_⟩
  have hD := hN₂ N (le_of_max_le_left hN) hEven
  have hE := hN₃ N (le_of_max_le_right hN)
  have hW : (D12 N : ℝ) ≤ (W N : ℝ) + 1 := by
    exact_mod_cast D12_le_W_succ N
  have hconst : (19728 / 10000 : ℝ) = 1233 / 625 := by norm_num
  have hstep : (1233 / 625 - ε) * theta N + 1 ≤ (19728 / 10000 : ℝ) * theta N := by
    rw [hconst]; linarith
  linarith

end Li2026
