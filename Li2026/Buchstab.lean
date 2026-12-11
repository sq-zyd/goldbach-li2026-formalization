import Conjectures.Goldbach.Li2026.Setup

/-!
# Buchstab: the exact sieving identity

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins
II*, `main.tex` §2 (`S(𝒜;𝒫,z)`), §3 (Lemma `l31`), §4 line 361.

The *Buchstab identity* is the decomposition of the sifted set when one odd prime `p`
is brought into the sieve:

`S(𝒜;z) = S(𝒜;z extended by p) + #{a ∈ 𝒜 : (a,P(z)) = 1, p ∣ a}`,

and the last term is re-indexed as `#{m : pm ∈ 𝒜, (m,P(p)) = 1}` by writing `a = pm`.

Both halves are proved here in their exact forms; only the *sum over an interval of
primes* (iterating the identity from `p = z₁` up to `z₂`) is not built yet.

This file: no `sorry`, no axioms.
-/

namespace Li2026

/-- The sifted set `{a ∈ A : (a, P(z)) = 1}`. -/
def sifted (A : Finset ℕ) (z : ℕ) : Finset ℕ :=
  A.filter (fun a => Nat.Coprime a (PrimorialOdd z))

theorem S_eq_card (A : Finset ℕ) (z : ℕ) : S A z = (sifted A z).card := rfl

/-! ## Extending the primorial by one prime -/

theorem range_succ_insert (p : ℕ) : Finset.range (p + 1) = insert p (Finset.range p) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_insert]
  omega

theorem primorialOdd_succ {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    PrimorialOdd (p + 1) = PrimorialOdd p * p := by
  unfold PrimorialOdd
  rw [range_succ_insert p, Finset.filter_insert]
  have hmem : p ∉ (Finset.range p).filter (fun q => q.Prime ∧ q ≠ 2) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  split_ifs with hcond
  · rw [Finset.prod_insert hmem]
    ring
  · exact absurd ⟨hp, h2⟩ hcond

theorem coprime_primorialOdd_succ {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (a : ℕ) :
    Nat.Coprime a (PrimorialOdd (p + 1))
      ↔ Nat.Coprime a (PrimorialOdd p) ∧ Nat.Coprime a p := by
  rw [primorialOdd_succ hp h2, Nat.coprime_mul_iff_right]

theorem coprime_prime_primorialOdd {p : ℕ} (hp : p.Prime) :
    Nat.Coprime p (PrimorialOdd p) := by
  unfold PrimorialOdd
  rw [Nat.coprime_prod_right_iff]
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_range] at hq
  have hqp : q.Prime := hq.2.1
  have hlt : q < p := hq.1
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hdiv
  rcases hqp.eq_one_or_self_of_dvd p hdiv with h1 | heq
  · exact hp.ne_one h1
  · omega

/-! ## The one-prime Buchstab step -/

/-- `Pa = {a/p : a ∈ A, p ∣ a}`: the `p`-reduced set. -/
def divA (A : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (A.filter (fun a => p ∣ a)).image (fun a => a / p)

theorem dvd_primorialOdd_succ {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    p ∣ PrimorialOdd (p + 1) := by
  rw [primorialOdd_succ hp h2]
  exact dvd_mul_left p (PrimorialOdd p)

theorem primorialOdd_dvd_succ {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    PrimorialOdd p ∣ PrimorialOdd (p + 1) := by
  rw [primorialOdd_succ hp h2]
  exact dvd_mul_right (PrimorialOdd p) p

theorem sifted_subset_sifted_prev {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (A : Finset ℕ) :
    sifted A (p + 1) ⊆ sifted A p := by
  intro a ha
  simp only [sifted, Finset.mem_filter] at ha ⊢
  refine ⟨ha.1, ?_⟩
  exact Nat.Coprime.coprime_dvd_right (primorialOdd_dvd_succ hp h2) ha.2

/-- The extra elements are exactly those divisible by `p`. -/
theorem sifted_diff_eq {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (A : Finset ℕ) :
    sifted A p
      = sifted A (p + 1) ∪ (sifted A p).filter (fun a => p ∣ a) := by
  ext a
  simp only [Finset.mem_union, Finset.mem_filter, sifted]
  constructor
  · rintro ⟨haA, hcp⟩
    by_cases h : Nat.Coprime a (PrimorialOdd (p + 1))
    · exact Or.inl ⟨haA, h⟩
    · have hdiv : p ∣ a := by
        by_contra hndiv
        apply h
        rw [coprime_primorialOdd_succ hp h2]
        exact ⟨hcp, ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndiv).symm⟩
      exact Or.inr ⟨⟨haA, hcp⟩, hdiv⟩
  · rintro (⟨haA, hcp⟩ | ⟨⟨haA, hcp⟩, _hdiv⟩)
    · exact ⟨haA, Nat.Coprime.coprime_dvd_right (primorialOdd_dvd_succ hp h2) hcp⟩
    · exact ⟨haA, hcp⟩

theorem disjoint_sifted_succ {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (A : Finset ℕ) :
    Disjoint (sifted A (p + 1)) ((sifted A p).filter (fun a => p ∣ a)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [Finset.mem_filter, sifted] at ha hb
  have hcpp : Nat.Coprime a p := Nat.Coprime.coprime_dvd_right (dvd_primorialOdd_succ hp h2) ha.2
  have hpa : Nat.Coprime p a := hcpp.symm
  rw [Nat.Prime.coprime_iff_not_dvd hp] at hpa
  exact hpa hb.2

/-- **Buchstab, one prime** (`main.tex` 361): sieving by `p` on top of `z` removes
exactly the elements divisible by `p`. -/
theorem S_succ {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (A : Finset ℕ) :
    S A p = S A (p + 1) + ((sifted A p).filter (fun a => p ∣ a)).card := by
  calc S A p = (sifted A p).card := rfl
    _ = (sifted A (p + 1) ∪ (sifted A p).filter (fun a => p ∣ a)).card := by
          conv_lhs => rw [sifted_diff_eq hp h2 A]
    _ = (sifted A (p + 1)).card + ((sifted A p).filter (fun a => p ∣ a)).card := by
          rw [Finset.card_union_of_disjoint (disjoint_sifted_succ hp h2 A)]
    _ = S A (p + 1) + ((sifted A p).filter (fun a => p ∣ a)).card := rfl

/-- The removed part, re-indexed through `a = p·m` (`main.tex` §3: `𝒜_p`). -/
theorem diff_card_eq {p : ℕ} (hp : p.Prime) (_h2 : p ≠ 2) (A : Finset ℕ) :
    ((sifted A p).filter (fun a => p ∣ a)).card = (sifted (divA A p) p).card := by
  set s : Finset ℕ := (sifted A p).filter (fun a => p ∣ a) with hsdef
  set f : ℕ → ℕ := fun a => a / p with hfdef
  have hinj : Set.InjOn f ↑s := by
    intro a ha b hb hab
    have hda : p ∣ a := by
      have h : a ∈ (sifted A p).filter (fun a => p ∣ a) := by simpa [hsdef] using ha
      exact (Finset.mem_filter.mp h).2
    have hdb : p ∣ b := by
      have h : b ∈ (sifted A p).filter (fun a => p ∣ a) := by simpa [hsdef] using hb
      exact (Finset.mem_filter.mp h).2
    have ea : p * (a / p) = a := Nat.mul_div_cancel' hda
    have eb : p * (b / p) = b := Nat.mul_div_cancel' hdb
    simp only [hfdef] at hab
    rw [← ea, ← eb, hab]
  have himage : s.image f = (divA A p).filter (fun m => Nat.Coprime m (PrimorialOdd p)) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, divA, sifted, hsdef, hfdef]
    constructor
    · rintro ⟨a, ⟨⟨haA, hcp⟩, hdiv⟩, rfl⟩
      refine ⟨⟨a, ⟨haA, hdiv⟩, rfl⟩, ?_⟩
      have e : p * (a / p) = a := Nat.mul_div_cancel' hdiv
      have hdvd : a / p ∣ a := ⟨p, by rw [Nat.mul_comm]; exact e.symm⟩
      exact Nat.Coprime.coprime_dvd_left hdvd hcp
    · rintro ⟨⟨a, ⟨haA, hdiv⟩, rfl⟩, hcm⟩
      have e : p * (a / p) = a := Nat.mul_div_cancel' hdiv
      refine ⟨a, ⟨⟨haA, ?_⟩, hdiv⟩, rfl⟩
      rw [← e, Nat.coprime_mul_iff_left]
      exact ⟨coprime_prime_primorialOdd hp, hcm⟩
  calc ((sifted A p).filter (fun a => p ∣ a)).card
      = s.card := by rw [hsdef]
    _ = (s.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ = ((divA A p).filter (fun m => Nat.Coprime m (PrimorialOdd p))).card := by rw [himage]
    _ = (sifted (divA A p) p).card := rfl

end Li2026
