import Conjectures.Goldbach.Li2026.Interface
import Conjectures.Goldbach.Li2026.SieveCop

/-!
# Li 2026: the Cop-layer four-segment expansion of `S₁`, `S₂` (equations (13), (14))

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
`main.tex:361-369`.

This is the **parallel layer** to `S1S2Expansion.lean`: the sieve set is
`𝒫(N) = {p : (p, N) = 1}` (`main.tex:281-282`), implemented in `SieveCop.lean` as
`siftedCop`/`S_C`.  The prime windows carry the paper's `(p, N) = 1` condition; the one
real difference from the all-odd-primes layer is that a level step at a prime `p` with
`(p, N) ≠ 1` changes nothing (`SieveCop.siftedCop_succ_of_not_coprime`).

Main results:

* `S_C_eq_expansion3` — the abstract four-segment identity
  `S(𝒜;zHi) = S(𝒜;zLo) − ∑_q S(𝒜_q;zLo) + ∑_{q,r} S(𝒜_{qr};zLo) − ∑_{q,r,s} S(𝒜_{qrs};s)`,
  with `q`, `r`, `s` running over the N-filtered prime windows.
* `S1ofC`/`S2ofC` and `S1ofC_eq_expansion`/`S2ofC_eq_expansion` — (13)/(14) as
  equalities, with lower level `N^{1/500}` and upper levels `N^{100/1149}` / `N^{50/309}`.

This file: no `sorry`, no axioms.
-/

namespace Li2026

/-- First-level prime window with the paper's `(p,N) = 1` condition. -/
noncomputable def QsetC (N : ℕ) (zLo zHi : ℝ) : Finset ℕ :=
  (Finset.Ico ⌈zLo⌉₊ ⌈zHi⌉₊).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N)

/-- Second-level prime window `[zLo, q)` with `(p,N) = 1`. -/
noncomputable def RsetC (N : ℕ) (zLo : ℝ) (q : ℕ) : Finset ℕ :=
  (Finset.Ico ⌈zLo⌉₊ q).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N)

/-- Third-level prime window `[zLo, r)` with `(p,N) = 1` (kept a separate `def` so that
the (15) signature reads with `p₃`). -/
noncomputable def SsetC (N : ℕ) (zLo : ℝ) (r : ℕ) : Finset ℕ :=
  (Finset.Ico ⌈zLo⌉₊ r).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N)

/-- Real and ceiling levels give the same cop-sieved set. -/
theorem siftedCop_ceil (A : Finset ℕ) (N : ℕ) (z : ℝ) :
    siftedCop A N z = siftedCop A N ((⌈z⌉₊ : ℕ) : ℝ) := by
  unfold siftedCop
  simp only [Nat.ceil_natCast]

/-- `S_C` at a real level equals `S_C` at the ceiling level. -/
theorem S_C_ceil (A : Finset ℕ) (N : ℕ) (z : ℝ) :
    S_C A N z = S_C A N ((⌈z⌉₊ : ℕ) : ℝ) := by
  unfold S_C
  rw [siftedCop_ceil A N z]

/-- **The one-level step** (real-valued, additive form): at the integer level `k`,
passing from `k+1` to `k` adds back the multiples of `k` exactly when `k` is a sieve
prime (`k` odd prime with `(k,N) = 1`); otherwise the sieve does not change. -/
theorem S_C_stepR (A : Finset ℕ) (N k : ℕ) :
    (S_C A N (k : ℝ) : ℝ)
      = (S_C A N (((k + 1 : ℕ) : ℝ)) : ℝ)
        + (if k.Prime ∧ k ≠ 2 ∧ Nat.Coprime k N then (S_C (AD A k) N (k : ℝ) : ℝ) else 0) := by
  by_cases hcond : k.Prime ∧ k ≠ 2 ∧ Nat.Coprime k N
  · rw [ite_eq_left hcond]
    have hs : siftedCop A N (((k + 1 : ℕ) : ℝ)) = siftedCop A N (k : ℝ) \ AD A k := by
      have h := siftedCop_succ_of_coprime (A := A) (N := N) (p := k) hcond.1 hcond.2.1 hcond.2.2
      simpa [AD] using h
    have hcard : (siftedCop A N (k : ℝ)).card
        = (siftedCop A N (((k + 1 : ℕ) : ℝ))).card
          + ((siftedCop A N (k : ℝ)) ∩ (AD A k)).card := by
      rw [hs]
      exact (Finset.card_sdiff_add_card_inter _ _).symm
    have hinter : (siftedCop A N (k : ℝ)) ∩ AD A k = siftedCop (AD A k) N (k : ℝ) := by
      ext a
      simp only [siftedCop, AD, Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨haA, hconda⟩, hdiv⟩
        exact ⟨⟨haA, hdiv.2⟩, hconda⟩
      · rintro ⟨⟨haA, hdiv⟩, hconda⟩
        exact ⟨⟨haA, hconda⟩, ⟨haA, hdiv⟩⟩
    have hfinal : (siftedCop A N (k : ℝ)).card
        = (siftedCop A N (((k + 1 : ℕ) : ℝ))).card + (siftedCop (AD A k) N (k : ℝ)).card := by
      rw [hcard, hinter]
    unfold S_C
    exact_mod_cast hfinal
  · rw [ite_eq_right hcond, add_zero]
    have hs : siftedCop A N (((k + 1 : ℕ) : ℝ)) = siftedCop A N (k : ℝ) := by
      have hPr : (Finset.range (k + 1)).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N)
          = (Finset.range k).filter (fun p => p.Prime ∧ p ≠ 2 ∧ Nat.Coprime p N) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hp1, hp2⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hp1) with hlt | heq
          · exact ⟨hlt, hp2⟩
          · subst heq
            exact absurd hp2 hcond
        · rintro ⟨hp1, hp2⟩
          exact ⟨Nat.lt_succ_of_lt hp1, hp2⟩
      unfold siftedCop
      rw [Nat.ceil_natCast, Nat.ceil_natCast, hPr]
    unfold S_C
    rw [hs]

/-- **Telescoping over the level window**: the count at `b` plus one removal per sieve
prime of `[a,b)` gives the count at `a`. -/
theorem S_C_add_sumR (A : Finset ℕ) (N : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (S_C A N (a : ℝ) : ℝ)
      = (S_C A N (b : ℝ) : ℝ)
        + ∑ k ∈ Finset.Ico a b,
            (if k.Prime ∧ k ≠ 2 ∧ Nat.Coprime k N then (S_C (AD A k) N (k : ℝ) : ℝ) else 0) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
      rw [ih, S_C_stepR]
      rw [Finset.sum_Ico_succ_top hab]
      ring

/-- **Two-segment identity** (real levels, ceiling-normalised): descending from `zHi`
to `zLo` removes exactly the sieve primes of the window. -/
theorem S_C_eq_sub_sum (A : Finset ℕ) (N : ℕ) (zLo zHi : ℝ) (hz : zLo ≤ zHi) :
    (S_C A N zHi : ℝ)
      = (S_C A N zLo : ℝ)
        - ∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N (q : ℝ) : ℝ) := by
  have h := S_C_add_sumR A N (Nat.ceil_mono hz)
  have hsum : (∑ k ∈ Finset.Ico ⌈zLo⌉₊ ⌈zHi⌉₊,
        (if k.Prime ∧ k ≠ 2 ∧ Nat.Coprime k N then (S_C (AD A k) N (k : ℝ) : ℝ) else 0))
      = ∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N (q : ℝ) : ℝ) := by
    rw [show QsetC N zLo zHi
          = (Finset.Ico ⌈zLo⌉₊ ⌈zHi⌉₊).filter (fun q => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N)
          from rfl]
    exact (Finset.sum_filter (fun q => q.Prime ∧ q ≠ 2 ∧ Nat.Coprime q N)
      (fun q => (S_C (AD A q) N (q : ℝ) : ℝ))).symm
  rw [S_C_ceil A N zLo, S_C_ceil A N zHi]
  linarith [h, hsum]

/-- **Four-segment expansion** (the abstract form of (13)/(14) in the Cop layer). -/
theorem S_C_eq_expansion3 (A : Finset ℕ) (N : ℕ) (zLo zHi : ℝ) (hz : zLo ≤ zHi) :
    (S_C A N zHi : ℝ)
      = (S_C A N zLo : ℝ)
        - ∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N zLo : ℝ)
        + ∑ q ∈ QsetC N zLo zHi, ∑ r ∈ RsetC N zLo q, (S_C (AD (AD A q) r) N zLo : ℝ)
        - ∑ q ∈ QsetC N zLo zHi, ∑ r ∈ RsetC N zLo q, ∑ s ∈ SsetC N zLo r,
            (S_C (AD (AD (AD A q) r) s) N (s : ℝ) : ℝ) := by
  have h1 := S_C_eq_sub_sum A N zLo zHi hz
  have hbase : ∀ q ∈ QsetC N zLo zHi,
      (S_C (AD A q) N (q : ℝ) : ℝ)
        = (S_C (AD A q) N zLo : ℝ)
          - ∑ r ∈ RsetC N zLo q, (S_C (AD (AD A q) r) N (r : ℝ) : ℝ) := by
    intro q hq
    have hq_ge : zLo ≤ (q : ℝ) := by
      have h' : ⌈zLo⌉₊ ≤ q := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
      exact le_trans (Nat.le_ceil zLo) (by exact_mod_cast h')
    have hstep := S_C_eq_sub_sum (AD A q) N zLo (q : ℝ) hq_ge
    rw [hstep]
    have hset : QsetC N zLo (q : ℝ) = RsetC N zLo q := by
      unfold QsetC RsetC
      rw [Nat.ceil_natCast]
    rw [hset]
  have hdeep : ∀ q ∈ QsetC N zLo zHi, ∀ r ∈ RsetC N zLo q,
      (S_C (AD (AD A q) r) N (r : ℝ) : ℝ)
        = (S_C (AD (AD A q) r) N zLo : ℝ)
          - ∑ s ∈ SsetC N zLo r, (S_C (AD (AD (AD A q) r) s) N (s : ℝ) : ℝ) := by
    intro q _ r hr
    have hr_ge : zLo ≤ (r : ℝ) := by
      have h' : ⌈zLo⌉₊ ≤ r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
      exact le_trans (Nat.le_ceil zLo) (by exact_mod_cast h')
    have hstep := S_C_eq_sub_sum (AD (AD A q) r) N zLo (r : ℝ) hr_ge
    rw [hstep]
    have hset : QsetC N zLo (r : ℝ) = SsetC N zLo r := by
      unfold QsetC SsetC
      rw [Nat.ceil_natCast]
    rw [hset]
  calc (S_C A N zHi : ℝ)
      = (S_C A N zLo : ℝ) - ∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N (q : ℝ) : ℝ) := h1
    _ = (S_C A N zLo : ℝ)
          - ∑ q ∈ QsetC N zLo zHi,
              ((S_C (AD A q) N zLo : ℝ)
                - ∑ r ∈ RsetC N zLo q, (S_C (AD (AD A q) r) N (r : ℝ) : ℝ)) := by
          rw [Finset.sum_congr rfl hbase]
    _ = (S_C A N zLo : ℝ)
          - ((∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N zLo : ℝ))
              - ∑ q ∈ QsetC N zLo zHi, ∑ r ∈ RsetC N zLo q,
                  (S_C (AD (AD A q) r) N (r : ℝ) : ℝ)) := by
          rw [Finset.sum_sub_distrib]
    _ = (S_C A N zLo : ℝ)
          - ∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N zLo : ℝ)
          + ∑ q ∈ QsetC N zLo zHi, ∑ r ∈ RsetC N zLo q,
              (S_C (AD (AD A q) r) N (r : ℝ) : ℝ) := by
          ring
    _ = (S_C A N zLo : ℝ)
          - ∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N zLo : ℝ)
          + ∑ q ∈ QsetC N zLo zHi, ∑ r ∈ RsetC N zLo q,
              ((S_C (AD (AD A q) r) N zLo : ℝ)
                - ∑ s ∈ SsetC N zLo r, (S_C (AD (AD (AD A q) r) s) N (s : ℝ) : ℝ)) := by
          rw [Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (hdeep q hq))]
    _ = (S_C A N zLo : ℝ)
          - ∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N zLo : ℝ)
          + ((∑ q ∈ QsetC N zLo zHi, ∑ r ∈ RsetC N zLo q,
                (S_C (AD (AD A q) r) N zLo : ℝ))
              - ∑ q ∈ QsetC N zLo zHi, ∑ r ∈ RsetC N zLo q, ∑ s ∈ SsetC N zLo r,
                  (S_C (AD (AD (AD A q) r) s) N (s : ℝ) : ℝ)) := by
          simp only [Finset.sum_sub_distrib]
    _ = (S_C A N zLo : ℝ)
          - ∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N zLo : ℝ)
          + ∑ q ∈ QsetC N zLo zHi, ∑ r ∈ RsetC N zLo q, (S_C (AD (AD A q) r) N zLo : ℝ)
          - ∑ q ∈ QsetC N zLo zHi, ∑ r ∈ RsetC N zLo q, ∑ s ∈ SsetC N zLo r,
              (S_C (AD (AD (AD A q) r) s) N (s : ℝ) : ℝ) := by
          ring

/-- `S₁` in the Cop layer: `S(𝒜; 𝒫(N), N^{1/11.49})`. -/
noncomputable def S1ofC (N : ℕ) : ℝ := (S_C (aSet N) N ((N : ℝ) ^ (100 / 1149 : ℝ)) : ℝ)

/-- `S₂` in the Cop layer: `S(𝒜; 𝒫(N), N^{1/6.18})`. -/
noncomputable def S2ofC (N : ℕ) : ℝ := (S_C (aSet N) N ((N : ℝ) ^ (50 / 309 : ℝ)) : ℝ)

/-- `S₁expC`: the four-segment expression of (13), `k = 11.49`. -/
noncomputable def S1expC (N : ℕ) : ℝ :=
  (S_C (aSet N) N ((N : ℝ) ^ ((1 : ℝ) / 500)) : ℝ)
    - ∑ q ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / 500)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
        (S_C (AD (aSet N) q) N ((N : ℝ) ^ ((1 : ℝ) / 500)) : ℝ)
    + ∑ q ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / 500)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
        ∑ r ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / 500)) q,
          (S_C (AD (AD (aSet N) q) r) N ((N : ℝ) ^ ((1 : ℝ) / 500)) : ℝ)
    - ∑ q ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / 500)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
        ∑ r ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / 500)) q,
          ∑ s ∈ SsetC N ((N : ℝ) ^ ((1 : ℝ) / 500)) r,
            (S_C (AD (AD (AD (aSet N) q) r) s) N (s : ℝ) : ℝ)

/-- `S₂expC`: the four-segment expression of (14), `k = 6.18 = 309/50`. -/
noncomputable def S2expC (N : ℕ) : ℝ :=
  (S_C (aSet N) N ((N : ℝ) ^ ((1 : ℝ) / 500)) : ℝ)
    - ∑ q ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / 500)) ((N : ℝ) ^ (50 / 309 : ℝ)),
        (S_C (AD (aSet N) q) N ((N : ℝ) ^ ((1 : ℝ) / 500)) : ℝ)
    + ∑ q ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / 500)) ((N : ℝ) ^ (50 / 309 : ℝ)),
        ∑ r ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / 500)) q,
          (S_C (AD (AD (aSet N) q) r) N ((N : ℝ) ^ ((1 : ℝ) / 500)) : ℝ)
    - ∑ q ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / 500)) ((N : ℝ) ^ (50 / 309 : ℝ)),
        ∑ r ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / 500)) q,
          ∑ s ∈ SsetC N ((N : ℝ) ^ ((1 : ℝ) / 500)) r,
            (S_C (AD (AD (AD (aSet N) q) r) s) N (s : ℝ) : ℝ)

/-- **Equation (13) in the Cop layer**: `S₁ = S(𝒜;𝒫(N),N^{1/11.49})` equals the
four-segment expression with lower level `N^{1/500}`. -/
theorem S1ofC_eq_expansion (N : ℕ) (hN : 1 ≤ N) : S1ofC N = S1expC N := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz : (N : ℝ) ^ ((1 : ℝ) / 500) ≤ (N : ℝ) ^ (100 / 1149 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    norm_num
  unfold S1ofC S1expC
  exact S_C_eq_expansion3 (aSet N) N _ _ hz

/-- **Equation (14) in the Cop layer**: `S₂ = S(𝒜;𝒫(N),N^{1/6.18})` equals the
four-segment expression with lower level `N^{1/500}`. -/
theorem S2ofC_eq_expansion (N : ℕ) (hN : 1 ≤ N) : S2ofC N = S2expC N := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz : (N : ℝ) ^ ((1 : ℝ) / 500) ≤ (N : ℝ) ^ (50 / 309 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    norm_num
  unfold S2ofC S2expC
  exact S_C_eq_expansion3 (aSet N) N _ _ hz

end Li2026