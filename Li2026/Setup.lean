import Mathlib

/-!
# Li 2026, §3: the sieve notation

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins
II*, §3 "Weighted sieve method" (`main.tex`, lines 274-289).

We record the notation faithfully:

* `𝒫 = {p : (p,2) = 1}` — the odd primes (`IsOddPrime`);
* `P(z) = ∏_{p ∈ 𝒫, p < z} p` — the odd primorial below `z` (`PrimorialOdd`);
* `𝒜 = {N − p : p ≤ N}` (`aSet`), `ℬ = {p + 2 : p ≤ x}` (`bSet`);
* `𝒜_d = {a ∈ 𝒜 : a ≡ 0 mod d}` (`AD`);
* `S(𝒜; 𝒫, z) = # {a ∈ 𝒜 : (a, P(z)) = 1}` (`S`).

Everything here is `ℕ`-valued counting; the analytic content of the paper starts in
`Li2026/Thresholds.lean` (range bookkeeping) and `Li2026/FinalAssembly.lean`.

This file: no `sorry`, no axioms.
-/

namespace Li2026

/-- The paper's `𝒫`: the odd primes. -/
def IsOddPrime (p : ℕ) : Prop := p.Prime ∧ p ≠ 2

instance (p : ℕ) : Decidable (IsOddPrime p) := by
  unfold IsOddPrime; infer_instance

@[simp] theorem isOddPrime_iff {p : ℕ} : IsOddPrime p ↔ p.Prime ∧ p ≠ 2 := Iff.rfl

theorem isOddPrime_of_prime_ne_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : IsOddPrime p :=
  ⟨hp, h2⟩

/-- The paper's `P(z) = ∏_{p ∈ 𝒫, p < z} p` (an odd primorial). -/
def PrimorialOdd (z : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range z).filter (fun p => p.Prime ∧ p ≠ 2), p

/-- The paper's `S(𝒜; 𝒫, z) = Σ_{a ∈ 𝒜, (a, P(z)) = 1} 1`. -/
def S (A : Finset ℕ) (z : ℕ) : ℕ :=
  (A.filter fun a => Nat.Coprime a (PrimorialOdd z)).card

/-- The paper's `𝒜 = {N − p : p ≤ N}`. -/
def aSet (N : ℕ) : Finset ℕ :=
  ((Finset.range (N + 1)).filter (fun p => p.Prime)).image (fun p => N - p)

/-- The paper's `ℬ = {p + 2 : p ≤ x}`. -/
def bSet (x : ℕ) : Finset ℕ :=
  ((Finset.range (x + 1)).filter (fun p => p.Prime)).image (fun p => p + 2)

/-- The paper's `𝒜_d = {a ∈ 𝒜 : a ≡ 0 (mod d)}`. -/
def AD (A : Finset ℕ) (d : ℕ) : Finset ℕ := A.filter (fun a => d ∣ a)

/-! ## Basic structure of the primorial -/

@[simp] theorem primorialOdd_zero : PrimorialOdd 0 = 1 := by
  unfold PrimorialOdd
  simp

theorem primorialOdd_pos (z : ℕ) : 0 < PrimorialOdd z := by
  unfold PrimorialOdd
  exact Finset.prod_pos (fun p hp => Nat.pos_of_ne_zero (by
    simp only [Finset.mem_filter] at hp
    exact hp.2.1.ne_zero))

/-- `P` is monotone in `z` (in the divisibility sense). -/
theorem primorialOdd_dvd {z₁ z₂ : ℕ} (h : z₁ ≤ z₂) : PrimorialOdd z₁ ∣ PrimorialOdd z₂ := by
  unfold PrimorialOdd
  refine Finset.prod_dvd_prod_of_subset _ _ (fun p => p) ?_
  exact Finset.filter_subset_filter _ (Finset.range_mono h)

/-! ## Monotonicity of `S` -/

theorem S_le_card (A : Finset ℕ) (z : ℕ) : S A z ≤ A.card :=
  Finset.card_filter_le _ _

/-- `S` is monotone in the count set. -/
theorem S_mono_A {A₁ A₂ : Finset ℕ} (h : A₁ ⊆ A₂) (z : ℕ) : S A₁ z ≤ S A₂ z := by
  unfold S
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- Filter monotonicity, proved here since Mathlib has no `Finset.filter_mono`. -/
theorem filter_mono {α : Type*} {s : Finset α} {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ a ∈ s, p a → q a) : s.filter p ⊆ s.filter q := by
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, h a ha.1 ha.2⟩

/-- `S` is antitone in the sieve level `z`: a larger level removes more elements. -/
theorem S_anti_z {z₁ z₂ : ℕ} (h : z₁ ≤ z₂) (A : Finset ℕ) : S A z₂ ≤ S A z₁ := by
  unfold S
  exact Finset.card_le_card (filter_mono (fun a _ ha =>
    Nat.Coprime.coprime_dvd_right (primorialOdd_dvd h) ha))

@[simp] theorem S_zero (A : Finset ℕ) : S A 0 = A.card := by
  unfold S PrimorialOdd
  simp

/-- `S` as a sum of indicators, the form in which the paper's terms are added. -/
theorem S_eq_sum (A : Finset ℕ) (z : ℕ) :
    S A z = ∑ a ∈ A, if Nat.Coprime a (PrimorialOdd z) then 1 else 0 := by
  unfold S
  rw [Finset.card_filter]

/-! ## The sets `𝒜` and `ℬ` -/

theorem aSet_mem {N a : ℕ} : a ∈ aSet N ↔ ∃ p, p.Prime ∧ p ≤ N ∧ a = N - p := by
  unfold aSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨p, ⟨hp_lt, hp⟩, hpa⟩
    exact ⟨p, hp, Nat.le_of_lt_succ hp_lt, hpa.symm⟩
  · rintro ⟨p, hp, hpN, hpa⟩
    exact ⟨p, ⟨Nat.lt_succ_of_le hpN, hp⟩, hpa.symm⟩

theorem bSet_mem {x b : ℕ} : b ∈ bSet x ↔ ∃ p, p.Prime ∧ p ≤ x ∧ b = p + 2 := by
  unfold bSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨p, ⟨hp_lt, hp⟩, hpb⟩
    exact ⟨p, hp, Nat.le_of_lt_succ hp_lt, hpb.symm⟩
  · rintro ⟨p, hp, hpN, hpb⟩
    exact ⟨p, ⟨Nat.lt_succ_of_le hpN, hp⟩, hpb.symm⟩

theorem AD_mem {A : Finset ℕ} {d a : ℕ} : a ∈ AD A d ↔ a ∈ A ∧ d ∣ a := by
  unfold AD
  simp

theorem AD_subset (A : Finset ℕ) (d : ℕ) : AD A d ⊆ A := by
  intro a ha
  exact (AD_mem.mp ha).1

/-- `S(𝒜_p; 𝒫, z)` of the paper is `S (AD 𝒜 p) z`. -/
theorem S_sub (A : Finset ℕ) (d z : ℕ) : S (AD A d) z ≤ S A z :=
  S_mono_A (AD_subset A d) z

end Li2026
