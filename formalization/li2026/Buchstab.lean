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

/-! ## The Iwaniec linear-sieve functions `F`, `f` (Buchstab functions)

`main.tex:400-404` writes the integrand of (16) through the linear-sieve pair `F`, `f`
and the double-sieve pair `H`, `h`.  Mathlib has no Buchstab function
(`grep -r Buchstab` over Mathlib is empty).  The elementary ranges are:

* `F(u) = 2 e^γ / u` for `1 ≤ u ≤ 3`, `F(u) = 0` for `u < 1`;
* `f(u) = 2 e^γ log (u - 1) / u` for `2 ≤ u ≤ 4`, `f(u) = 0` for `u < 2`.

Away from those ranges `F` is determined by the differential--difference recurrence
`(u F(u))' = F(u - 1)` (`u > 3`, boundary value `F(3) = 2e^γ/3`); solving that recurrence
is *not* done here.  `IwaniecSieveData` carries `F`, `f` **and** the recurrence as
parameters (never as axioms), so (16) can be stated with them.  The piecewise bounds on
`[2.0, 4.9]` that the paper tabulates are for `H`, `h` and live in `HhTable.lean`
(`Li2026.H`, `Li2026.h`).

Note: `f ≠ -F'` in general (at `u = 3.5`, `f(3.5) = 2e^γ log 2.5/3.5 ≈ 0.524 e^γ` while
`-F'(3.5) ≈ -0.029 e^γ` with the recurrence above), so no derivative relation is asserted.
-/

/-- `F(u) = 2e^γ/u` on `1 ≤ u ≤ 3`, `0` below `1` (Iwaniec linear sieve, `main.tex:400`). -/
noncomputable def buchstabF (u : ℝ) : ℝ :=
  if u < 1 then 0 else 2 * Real.exp Real.eulerMascheroniConstant / u

/-- `f(u) = 2e^γ log (u-1)/u` on `2 ≤ u ≤ 4`, `0` below `2`. -/
noncomputable def buchstabf (u : ℝ) : ℝ :=
  if u < 2 then 0
  else 2 * Real.exp Real.eulerMascheroniConstant * Real.log (u - 1) / u

theorem buchstabF_of_lt_one {u : ℝ} (h : u < 1) : buchstabF u = 0 := by
  unfold buchstabF
  rw [if_pos h]

theorem buchstabF_of_one_le {u : ℝ} (h : 1 ≤ u) :
    buchstabF u = 2 * Real.exp Real.eulerMascheroniConstant / u := by
  unfold buchstabF
  rw [if_neg (not_lt.mpr h)]

theorem buchstabf_of_lt_two {u : ℝ} (h : u < 2) : buchstabf u = 0 := by
  unfold buchstabf
  rw [if_pos h]

theorem buchstabf_of_two_le {u : ℝ} (h : 2 ≤ u) :
    buchstabf u = 2 * Real.exp Real.eulerMascheroniConstant * Real.log (u - 1) / u := by
  unfold buchstabf
  rw [if_neg (not_lt.mpr h)]

theorem buchstabF_pos {u : ℝ} (h : 1 ≤ u) : 0 < buchstabF u := by
  rw [buchstabF_of_one_le h]
  have hu : (0 : ℝ) < u := by linarith
  have hexp : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  positivity

theorem buchstabf_nonneg {u : ℝ} (h : 2 ≤ u) : 0 ≤ buchstabf u := by
  rw [buchstabf_of_two_le h]
  have hu : (0 : ℝ) < u := by linarith
  have hexp : 0 ≤ Real.exp Real.eulerMascheroniConstant := (Real.exp_pos _).le
  have hlog : 0 ≤ Real.log (u - 1) := Real.log_nonneg (by linarith)
  exact div_nonneg (mul_nonneg (by positivity) hlog) hu.le

/-- The linear-sieve pair `F`, `f` with the properties used in (16).  All fields are
**parameters**: nothing here is an axiom, and no instance is claimed in this file.

The domain of `f_pos` and the right--hand side of `F_recurrence` were corrected (they were
unsatisfiable for Iwaniec's pair): the paper's `f` vanishes on `(0,2]`
(`main.tex:346`), so positivity of `f` can only be demanded on `(2,∞)`; and the delay
equation is `(sF)' = f(s-1)`, not `F(s-1)`.  The two candidate right sides already differ
at `u = 5/2` by a factor `2.5` (`Li2026.buchstabfi_two_lt_buchstabFI_two` in
`S1PaperExpr.lean`). -/
structure IwaniecSieveData where
  F : ℝ → ℝ
  f : ℝ → ℝ
  F_eq : ∀ u : ℝ, 1 ≤ u → u ≤ 3 → F u = buchstabF u
  f_eq : ∀ u : ℝ, 2 ≤ u → u ≤ 4 → f u = buchstabf u
  F_nonneg : ∀ u : ℝ, 1 ≤ u → 0 ≤ F u
  f_nonneg : ∀ u : ℝ, 2 ≤ u → 0 ≤ f u
  /-- Positivity of `F` (excludes the degenerate `F ≡ 0` reading of (16)). -/
  F_pos : ∀ u : ℝ, 0 < u → 0 < F u
  /-- Positivity of `f` on `(2,∞)` (excludes the degenerate `f ≡ 0` reading of (16)); note
  that the genuine `f` vanishes on `(0,2]` (`main.tex:346`). -/
  f_pos : ∀ u : ℝ, 2 < u → 0 < f u
  /-- The Iwaniec delay equation `(sF)' = f(s-1)` for `s > 3` (`main.tex:347-348`). -/
  F_recurrence : ∀ u : ℝ, 3 < u → HasDerivAt (fun v => v * F v) (f (u - 1)) u

end Li2026
