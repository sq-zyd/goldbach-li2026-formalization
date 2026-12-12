import Conjectures.Goldbach.Li2026.Interface
import Conjectures.Goldbach.Li2026.BuchstabIdentity

/-!
# Li 2026: the expansion of `S₃` into `LO − MID + HI` (equation (15))

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
`main.tex:392-397` (equation (15)).

The paper's (15), verbatim (`main.tex:393-396`):

  `∑_{p,(p,N)=1} S(𝒜_p;𝒫(N),N^{1/11.49})`
  `  = ∑_{p,(p,N)=1} S(𝒜_p;𝒫(N),N^{1/k})`
  `    − ∑_{p₁, N^{1/k} ≤ p₂ < N^{1/11.49}, (p₁p₂,N)=1} S(𝒜_{p₁p₂};𝒫(N),N^{1/k})`
  `    + ∑_{p₁, N^{1/k} ≤ p₃ < p₂ < N^{1/11.49}} S(𝒜_{p₁p₂p₃};𝒫(N),p₃)`.

Bottom line: (15) is an **exact identity** — two applications of the two-level
Buchstab identity (`BuchstabIdentity.S_eq_sub_sum_removed`) to `𝒜_p = AD (aSet N) p`,
with the *tails* `N^{1/k}` (LO), `N^{1/k}` (MID) and `p₃` (HI).  The `≤` used later for
`S₃ ≤ 10.436523·c` (`NumericEvaluations.S3_le`) is a *subsequent* estimate of this
identity, not a weakening of the identity itself.

Main results:

* `S_le_S_of_le_tail` — the sieve count is antitone in the level
  (`z₁ ≤ z₂ ⇒ S(A;z₂) ≤ S(A;z₁)`), the paper's `l21` monotonicity in the easy direction.
* `removed_le_S_R` — the single-layer drop at `p` is dominated by the two-level count
  at the lower level.
* `S_eq_sub_sum_le` — the direction *actually* implied by Buchstab:
  `S(𝒜;zLo) − ∑_q S(𝒜_q;zLo) ≤ S(𝒜;zHi)`; equivalently `S₃ ≥ LO − MID`.
* `S_eq_expansion` — the exact two-level expansion
  `S(𝒜;zHi) = S(𝒜;zLo) − ∑_q S(𝒜_q;zLo) + ∑_{q,r} S(𝒜_{qr};r)`.
* `S3of_eq_expansion` — (15) itself: `S3of N = S3lo N k − S3mid N k + S3hi N k`
  for `1 ≤ N`, `k ≥ 11.49` (hence `S3of N ≤ …`, the requested shape), plus the two
  consequences `S3lo − S3mid ≤ S3of` and `0 ≤ S3hi`.

This file: no `sorry`, no axioms.
-/

namespace Li2026

/-- The odd-prime window `[zLo, zHi)` of the first Buchstab step: integers `p` with
`⌈zLo⌉₊ ≤ p < ⌈zHi⌉₊`, prime and `≠ 2` (`main.tex:294-296`). -/
noncomputable def Qset (zLo zHi : ℝ) : Finset ℕ :=
  (Finset.Ico ⌈zLo⌉₊ ⌈zHi⌉₊).filter (fun p => p.Prime ∧ p ≠ 2)

/-- The odd-prime window `[zLo, q)` of the second Buchstab step, cut by the previous
level `q` (`main.tex:396`: `N^{1/k} ≤ p₃ < p₂`). -/
noncomputable def Rset (zLo : ℝ) (q : ℕ) : Finset ℕ :=
  (Finset.Ico ⌈zLo⌉₊ q).filter (fun p => p.Prime ∧ p ≠ 2)

/-- **Monotonicity of the sieve in the level**: a larger level removes more, so the
count decreases (`l21`'s easy direction: `S(A;𝒫(N),z₁) ≥ S(A;𝒫(N),z₂)` for `z₁ ≤ z₂`). -/
theorem S_le_S_of_le_tail {A : Finset ℕ} {z₁ z₂ : ℝ} (h : z₁ ≤ z₂) :
    S_R A 0 z₂ ≤ S_R A 0 z₁ := by
  rw [S_R_eq_S_ceil, S_R_eq_S_ceil]
  exact S_anti_z (Nat.ceil_mono h) A

/-- **The single-layer drop is a two-level count** (`main.tex:294-296`):
`removed A 0 q = S(𝒜_q; 𝒫(N), q)`, and since `zLo ≤ q` on the window, this is at most
`S(𝒜_q; 𝒫(N), zLo)`. -/
theorem removed_le_S_R {A : Finset ℕ} {q : ℕ} {zLo : ℝ} (hq : zLo ≤ (q : ℝ)) :
    (removed A 0 q : ℝ) ≤ (S_R (AD A q) 0 zLo : ℝ) := by
  rw [removed_eq_S_R_filter]
  show (S_R (AD A q) 0 (q : ℝ) : ℝ) ≤ (S_R (AD A q) 0 zLo : ℝ)
  exact_mod_cast S_le_S_of_le_tail hq

/-- **The direction actually proved by Buchstab** (the parent's `S_eq_sub_sum_le`,
with the correct inequality sign — the honest statement is `≥`, not `=`):

`S(𝒜;zLo) − ∑_{q} S(𝒜_q;zLo)  ≤  S(𝒜;zHi)`.

Equivalently, for `S₃`: `LO − MID ≤ S₃`.  The equality of (15) needs the `HI` term
added back; see `S_eq_expansion`. -/
theorem S_eq_sub_sum_le (A : Finset ℕ) (zLo zHi : ℝ) (hz : zLo ≤ zHi) :
    (S_R A 0 zLo : ℝ) - ∑ q ∈ Qset zLo zHi, (S_R (AD A q) 0 zLo : ℝ)
      ≤ (S_R A 0 zHi : ℝ) := by
  have hQ : (S_R A 0 zHi : ℝ)
      = (S_R A 0 zLo : ℝ) - ∑ q ∈ Qset zLo zHi, (removed A 0 q : ℝ) :=
    S_eq_sub_sum_removed A zLo zHi hz
  have hterm : ∀ q ∈ Qset zLo zHi,
      (removed A 0 q : ℝ) ≤ (S_R (AD A q) 0 zLo : ℝ) := by
    intro q hq
    have h1 : ⌈zLo⌉₊ ≤ q := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
    exact removed_le_S_R (le_trans (Nat.le_ceil zLo) (by exact_mod_cast h1))
  have hsum : ∑ q ∈ Qset zLo zHi, (removed A 0 q : ℝ)
      ≤ ∑ q ∈ Qset zLo zHi, (S_R (AD A q) 0 zLo : ℝ) := Finset.sum_le_sum hterm
  linarith

/-- **The exact two-level expansion** (`main.tex:394-396`, two Buchstab steps):

`S(𝒜;zHi) = S(𝒜;zLo) − ∑_{q} S(𝒜_q;zLo) + ∑_{q,r} S(𝒜_{qr};r)`,

where `q` runs over the odd primes of `[zLo, zHi)` and `r` over the odd primes of
`[zLo, q)`.  This is precisely the `LO − MID + HI` shape of (15) at the level of one
fixed `p₁`. -/
theorem S_eq_expansion (A : Finset ℕ) (zLo zHi : ℝ) (hz : zLo ≤ zHi) :
    (S_R A 0 zHi : ℝ)
      = (S_R A 0 zLo : ℝ)
        - ∑ q ∈ Qset zLo zHi, (S_R (AD A q) 0 zLo : ℝ)
        + ∑ q ∈ Qset zLo zHi, ∑ r ∈ Rset zLo q, (S_R (AD (AD A q) r) 0 (r : ℝ) : ℝ) := by
  have hQ := S_eq_sub_sum_removed A zLo zHi hz
  have h1 : ∑ q ∈ Qset zLo zHi, (removed A 0 q : ℝ)
      = ∑ q ∈ Qset zLo zHi, (S_R (AD A q) 0 (q : ℝ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro q _
    rw [removed_eq_S_R_filter]
    rfl
  have h2 : ∀ q ∈ Qset zLo zHi,
      (S_R (AD A q) 0 (q : ℝ) : ℝ)
        = (S_R (AD A q) 0 zLo : ℝ)
          - ∑ r ∈ Rset zLo q, (S_R (AD (AD A q) r) 0 (r : ℝ) : ℝ) := by
    intro q hq
    have hq_ge : zLo ≤ (q : ℝ) := by
      have h1' : ⌈zLo⌉₊ ≤ q := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
      exact le_trans (Nat.le_ceil zLo) (by exact_mod_cast h1')
    have htwo := S_eq_sub_sum_removed (AD A q) zLo (q : ℝ) hq_ge
    rw [htwo]
    have hsum : (∑ r ∈ (Finset.Ico ⌈zLo⌉₊ ⌈(q : ℝ)⌉₊).filter (fun p => p.Prime ∧ p ≠ 2), (removed (AD A q) 0 r : ℝ))
        = ∑ r ∈ Rset zLo q, (S_R (AD (AD A q) r) 0 (r : ℝ) : ℝ) := by
      rw [show Rset zLo q = (Finset.Ico ⌈zLo⌉₊ ⌈(q : ℝ)⌉₊).filter (fun p => p.Prime ∧ p ≠ 2) by
            simp [Rset]]
      apply Finset.sum_congr rfl
      intro r _
      rw [removed_eq_S_R_filter]
      rfl
    rw [hsum]
  calc (S_R A 0 zHi : ℝ)
      = (S_R A 0 zLo : ℝ) - ∑ q ∈ Qset zLo zHi, (S_R (AD A q) 0 (q : ℝ) : ℝ) := by
          rw [← h1]
          exact hQ
    _ = (S_R A 0 zLo : ℝ)
          - ∑ q ∈ Qset zLo zHi,
              ((S_R (AD A q) 0 zLo : ℝ)
                - ∑ r ∈ Rset zLo q, (S_R (AD (AD A q) r) 0 (r : ℝ) : ℝ)) := by
          rw [Finset.sum_congr rfl h2]
    _ = (S_R A 0 zLo : ℝ)
          - ∑ q ∈ Qset zLo zHi, (S_R (AD A q) 0 zLo : ℝ)
          + ∑ q ∈ Qset zLo zHi, ∑ r ∈ Rset zLo q,
              (S_R (AD (AD A q) r) 0 (r : ℝ) : ℝ) := by
          rw [Finset.sum_sub_distrib]
          ring

/-- The summation set of (15)'s left-hand side: `p ≤ N`, `p` prime, `(p,N) = 1`. -/
def Pset (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N)

/-- `S3of` is the sum over `Pset N` (`Interface.lean:253`, definitional). -/
theorem S3of_eq_sum_Pset (N : ℕ) :
    S3of N = ∑ p ∈ Pset N, (S_R (AD (aSet N) p) N ((N : ℝ) ^ (100 / 1149 : ℝ)) : ℝ) :=
  rfl

/-- The `LO` term of (15): `∑_{p} S(𝒜_p; 𝒫(N), N^{1/k})`. -/
noncomputable def S3lo (N : ℕ) (k : ℝ) : ℝ :=
  ∑ p ∈ Pset N, (S_R (AD (aSet N) p) 0 ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)

/-- The `MID` term of (15): `∑_{p₁, N^{1/k} ≤ p₂ < N^{1/11.49}} S(𝒜_{p₁p₂}; 𝒫(N), N^{1/k})`
(tail `N^{1/k}` — this is where (15) differs from a naive three-level identity). -/
noncomputable def S3mid (N : ℕ) (k : ℝ) : ℝ :=
  ∑ p ∈ Pset N, ∑ q ∈ Qset ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
    (S_R (AD (AD (aSet N) p) q) 0 ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)

/-- The `HI` term of (15): `∑_{N^{1/k} ≤ p₃ < p₂ < N^{1/11.49}} S(𝒜_{p₁p₂p₃}; 𝒫(N), p₃)`
— three primes, tail `p₃`. -/
noncomputable def S3hi (N : ℕ) (k : ℝ) : ℝ :=
  ∑ p ∈ Pset N, ∑ q ∈ Qset ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
    ∑ r ∈ Rset ((N : ℝ) ^ ((1 : ℝ) / k)) q,
      (S_R (AD (AD (AD (aSet N) p) q) r) 0 (r : ℝ) : ℝ)

/-- **Equation (15) of `main.tex`, as a Lean equality**: for `1 ≤ N` and `k ≥ 11.49`
the left side `S3of` is exactly `LO − MID + HI`.  (No `(1+o(1))`: the identity is
exact; only the estimate of `HI` and `LO`, `MID` is analytic.) -/
theorem S3of_eq_expansion (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 11.49 ≤ k) :
    S3of N = S3lo N k - S3mid N k + S3hi N k := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz : (N : ℝ) ^ ((1 : ℝ) / k) ≤ (N : ℝ) ^ ((100 : ℝ) / 1149) := by
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    calc (1 : ℝ) / k ≤ (1 : ℝ) / 11.49 := one_div_le_one_div_of_le (by norm_num) hk
      _ = (100 : ℝ) / 1149 := by norm_num
  rw [S3of_eq_sum_Pset]
  trans ∑ p ∈ Pset N,
      ((S_R (AD (aSet N) p) 0 ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
        - ∑ q ∈ Qset ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
            (S_R (AD (AD (aSet N) p) q) 0 ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
        + ∑ q ∈ Qset ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
            ∑ r ∈ Rset ((N : ℝ) ^ ((1 : ℝ) / k)) q,
              (S_R (AD (AD (AD (aSet N) p) q) r) 0 (r : ℝ) : ℝ))
  · exact Finset.sum_congr rfl
      (fun p _ => S_eq_expansion (AD (aSet N) p) _ _ hz)
  · simp only [S3lo, S3mid, S3hi, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The requested shape `S3of N ≤ LO − MID + HI` (immediate from the exact identity). -/
theorem S3of_le_expansion (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 11.49 ≤ k) :
    S3of N ≤ S3lo N k - S3mid N k + S3hi N k :=
  le_of_eq (S3of_eq_expansion N hN k hk)

/-- `HI` is a sum of natural-number counts, hence nonnegative. -/
theorem S3hi_nonneg (N : ℕ) (k : ℝ) : 0 ≤ S3hi N k := by
  unfold S3hi
  apply Finset.sum_nonneg
  intro p _
  apply Finset.sum_nonneg
  intro q _
  apply Finset.sum_nonneg
  intro r _
  exact Nat.cast_nonneg _

/-- Consequence used by the paper's lower bound: `LO − MID ≤ S₃`. -/
theorem S3lo_sub_S3mid_le_S3of (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 11.49 ≤ k) :
    S3lo N k - S3mid N k ≤ S3of N := by
  have h := S3of_eq_expansion N hN k hk
  have h0 := S3hi_nonneg N k
  linarith

end Li2026