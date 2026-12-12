import Conjectures.Goldbach.Li2026.Interface
import Conjectures.Goldbach.Li2026.SieveCop
import Conjectures.Goldbach.Li2026.S1S2ExpansionCop

/-!
# Li 2026: the Cop-layer expansion of `S₃` (equation (15) of `main.tex`)

Paper: Runbo Li, *On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
`main.tex:392-397` (equation (15)).

The paper's (15), verbatim (`main.tex:393-396`):

  `∑_{p,(p,N)=1} S(𝒜_p;𝒫(N),N^{1/11.49})`
  `  = ∑_{p,(p,N)=1} S(𝒜_p;𝒫(N),N^{1/k})`
  `    − ∑_{p₁, N^{1/k} ≤ p₂ < N^{1/11.49}, (p₁p₂,N)=1} S(𝒜_{p₁p₂};𝒫(N),N^{1/k})`
  `    + ∑_{p₁, N^{1/k} ≤ p₃ < p₂ < N^{1/11.49}} S(𝒜_{p₁p₂p₃};𝒫(N),p₃)`.

This is the Cop-layer analogue of `S3Expansion.lean`: the sieve set is `𝒫(N)` and the
level steps are `SieveCop.siftedCop`'s; the expansions reuse
`S1S2ExpansionCop.S_C_eq_sub_sum` (the telescoped two-level identity) and
`QsetC`/`RsetC`/`SsetC`, never redefined here.

Two groups of objects:

* the **single-set** objects `S3ofC`/`S3loC`/`S3midC`/`S3hiC` for
  `S(𝒜; 𝒫(N), N^{25/128})`, `S(𝒜; 𝒫(N), N^{1/k})` and the two Buchstab corrections;
  `S3ofC_eq_expansion` is the exact identity `S3ofC = S3loC − S3midC + S3hiC`;
* the **genuine (15) object** `S3sumC` (the sum over `p` with `(p,N) = 1` of
  `S(𝒜_p; 𝒫(N), N^{1/11.49})`, i.e. the Cop-layer version of `S3Expansion.S3of`), with
  `S3sumC_eq_expansion` the exact identity of (15) itself.  These are kept separate on
  purpose: `S3ofC` is a single sieve count, while (15)'s left-hand side is a sum over
  `p`; only `S3sumC` is that sum.

This file: no `sorry`, no axioms.
-/

namespace Li2026

/-- **Monotonicity of the cop-sieve count in the level**: a larger level removes more. -/
theorem S_C_le_S_C_of_le_tail {A : Finset ℕ} {N : ℕ} {z₁ z₂ : ℝ} (h : z₁ ≤ z₂) :
    S_C A N z₂ ≤ S_C A N z₁ := by
  unfold S_C
  exact Finset.card_le_card (siftedCop_anti h)

/-- The single-layer drop at the level `q`: elements of `A` divisible by `q` that survive
the sieve up to the level `q`.  This is the cop-layer analogue of
`Interval.removed A N q`. -/
noncomputable def removedCop (A : Finset ℕ) (N q : ℕ) : ℕ :=
  ((siftedCop A N (q : ℝ)).filter (fun a => q ∣ a)).card

/-- The drop at the level `q` is exactly the two-level count at the level `q`. -/
theorem removedCop_eq_S_C_filter (A : Finset ℕ) (N q : ℕ) :
    removedCop A N q = S_C (A.filter (fun a => q ∣ a)) N (q : ℝ) := by
  unfold removedCop S_C
  congr 1
  ext a
  simp only [siftedCop, Finset.mem_filter]
  tauto

/-- **The single-layer drop is dominated by the count at the lower level** (`main.tex:294-296`):
for `zLo ≤ q`, the drop at `q` is at most `S(𝒜_q; 𝒫(N), zLo)`. -/
theorem removedCop_le_S_C {A : Finset ℕ} {N : ℕ} {q : ℕ} {zLo : ℝ} (hq : zLo ≤ (q : ℝ)) :
    (removedCop A N q : ℝ) ≤ (S_C (AD A q) N zLo : ℝ) := by
  rw [removedCop_eq_S_C_filter]
  have hle : S_C (A.filter (fun a => q ∣ a)) N (q : ℝ) ≤ S_C (A.filter (fun a => q ∣ a)) N zLo :=
    S_C_le_S_C_of_le_tail hq
  exact_mod_cast hle

/-- **Telescoped two-level identity, drop form** (the cop-layer analogue of
`BuchstabIdentity.S_eq_sub_sum_removed`):
`S(𝒜;zHi) = S(𝒜;zLo) − ∑_q removedCop 𝒜 q`. -/
theorem S_C_eq_sub_sum_removed (A : Finset ℕ) (N : ℕ) (zLo zHi : ℝ) (hz : zLo ≤ zHi) :
    (S_C A N zHi : ℝ)
      = (S_C A N zLo : ℝ) - ∑ q ∈ QsetC N zLo zHi, (removedCop A N q : ℝ) := by
  have h := S_C_eq_sub_sum A N zLo zHi hz
  rw [h]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [removedCop_eq_S_C_filter]
  rfl

/-- **The direction actually implied by Buchstab** (`main.tex:394`):
`S(𝒜;zLo) − ∑_q S(𝒜_q;zLo) ≤ S(𝒜;zHi)`, i.e. `LO − MID ≤ S₃`. -/
theorem S_C_eq_sub_sum_le (A : Finset ℕ) (N : ℕ) (zLo zHi : ℝ) (hz : zLo ≤ zHi) :
    (S_C A N zLo : ℝ) - ∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N zLo : ℝ)
      ≤ (S_C A N zHi : ℝ) := by
  have hQ := S_C_eq_sub_sum_removed A N zLo zHi hz
  have hterm : ∀ q ∈ QsetC N zLo zHi,
      (removedCop A N q : ℝ) ≤ (S_C (AD A q) N zLo : ℝ) := by
    intro q hq
    have h1 : ⌈zLo⌉₊ ≤ q := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
    exact removedCop_le_S_C (le_trans (Nat.le_ceil zLo) (by exact_mod_cast h1))
  have hsum : ∑ q ∈ QsetC N zLo zHi, (removedCop A N q : ℝ)
      ≤ ∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N zLo : ℝ) := Finset.sum_le_sum hterm
  linarith

/-- **The exact two-level expansion with tail `p₂`** (two Buchstab steps, `main.tex:394-396`):

`S(𝒜;zHi) = S(𝒜;zLo) − ∑_q S(𝒜_q;zLo) + ∑_{q,r} S(𝒜_{qr}; r)`,

with `q` running over the sieve primes of `[zLo, zHi)` and `r` over those of `[zLo, q)`.
This is the `LO − MID + HI` shape of (15) at the level of one fixed `p₁`. -/
theorem S_C_eq_expansion2 (A : Finset ℕ) (N : ℕ) (zLo zHi : ℝ) (hz : zLo ≤ zHi) :
    (S_C A N zHi : ℝ)
      = (S_C A N zLo : ℝ)
        - ∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N zLo : ℝ)
        + ∑ q ∈ QsetC N zLo zHi, ∑ r ∈ RsetC N zLo q, (S_C (AD (AD A q) r) N (r : ℝ) : ℝ) := by
  have hQ := S_C_eq_sub_sum_removed A N zLo zHi hz
  have h1 : ∑ q ∈ QsetC N zLo zHi, (removedCop A N q : ℝ)
      = ∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N (q : ℝ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro q _
    rw [removedCop_eq_S_C_filter]
    rfl
  have h2 : ∀ q ∈ QsetC N zLo zHi,
      (S_C (AD A q) N (q : ℝ) : ℝ)
        = (S_C (AD A q) N zLo : ℝ)
          - ∑ r ∈ RsetC N zLo q, (S_C (AD (AD A q) r) N (r : ℝ) : ℝ) := by
    intro q hq
    have hq_ge : zLo ≤ (q : ℝ) := by
      have h1' : ⌈zLo⌉₊ ≤ q := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
      exact le_trans (Nat.le_ceil zLo) (by exact_mod_cast h1')
    have htwo := S_C_eq_sub_sum (AD A q) N zLo (q : ℝ) hq_ge
    rw [htwo]
    have hset : QsetC N zLo (q : ℝ) = RsetC N zLo q := by
      unfold QsetC RsetC
      rw [Nat.ceil_natCast]
    rw [hset]
  calc (S_C A N zHi : ℝ)
      = (S_C A N zLo : ℝ) - ∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N (q : ℝ) : ℝ) := by
          rw [← h1]
          exact hQ
    _ = (S_C A N zLo : ℝ)
          - ∑ q ∈ QsetC N zLo zHi,
              ((S_C (AD A q) N zLo : ℝ)
                - ∑ r ∈ RsetC N zLo q, (S_C (AD (AD A q) r) N (r : ℝ) : ℝ)) := by
          rw [Finset.sum_congr rfl h2]
    _ = (S_C A N zLo : ℝ)
          - ∑ q ∈ QsetC N zLo zHi, (S_C (AD A q) N zLo : ℝ)
          + ∑ q ∈ QsetC N zLo zHi, ∑ r ∈ RsetC N zLo q,
              (S_C (AD (AD A q) r) N (r : ℝ) : ℝ) := by
          rw [Finset.sum_sub_distrib]
          ring

/-- Single-筛 count `S(𝒜; 𝒫(N), N^{25/128})` — **辅助对象**：`S₃` 的正式口径是
`S3sumC`（(15) 的左端，`main.tex:394`），本对象只用于配套的单层恒等式。 -/
noncomputable def S3ofC (N : ℕ) : ℝ := (S_C (aSet N) N ((N : ℝ) ^ (25 / 128 : ℝ)) : ℝ)

/-- The `LO` term: `S(𝒜; 𝒫(N), N^{1/k})`. -/
noncomputable def S3loC (N : ℕ) (k : ℝ) : ℝ :=
  (S_C (aSet N) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)

/-- The `MID` term: `∑_{N^{1/k} ≤ p₁ < N^{25/128}, (p₁,N)=1} S(𝒜_{p₁}; 𝒫(N), N^{1/k})`. -/
noncomputable def S3midC (N : ℕ) (k : ℝ) : ℝ :=
  ∑ p1 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (25 / 128 : ℝ)),
    (S_C (AD (aSet N) p1) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)

/-- The `HI` term: `∑_{N^{1/k} ≤ p₂ < p₁ < N^{25/128}, (p₁p₂,N)=1} S(𝒜_{p₁p₂}; 𝒫(N), p₂)`. -/
noncomputable def S3hiC (N : ℕ) (k : ℝ) : ℝ :=
  ∑ p1 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (25 / 128 : ℝ)),
    ∑ p2 ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) p1,
      (S_C (AD (AD (aSet N) p1) p2) N (p2 : ℝ) : ℝ)

/-- **The exact single-set identity**: for `1 ≤ N` and `k ≥ 11.49`,
`S3ofC = S3loC − S3midC + S3hiC`. -/
theorem S3ofC_eq_expansion (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 11.49 ≤ k) :
    S3ofC N = S3loC N k - S3midC N k + S3hiC N k := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz : (N : ℝ) ^ ((1 : ℝ) / k) ≤ (N : ℝ) ^ (25 / 128 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    calc (1 : ℝ) / k ≤ (1 : ℝ) / 11.49 := one_div_le_one_div_of_le (by norm_num) hk
      _ ≤ (25 : ℝ) / 128 := by norm_num
  unfold S3ofC S3loC S3midC S3hiC
  exact S_C_eq_expansion2 (aSet N) N _ _ hz

/-- The `≤` shape of the identity. -/
theorem S3ofC_le_expansion (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 11.49 ≤ k) :
    S3ofC N ≤ S3loC N k - S3midC N k + S3hiC N k :=
  le_of_eq (S3ofC_eq_expansion N hN k hk)

/-- `HI` is a sum of natural-number counts, hence nonnegative. -/
theorem S3hiC_nonneg (N : ℕ) (k : ℝ) : 0 ≤ S3hiC N k := by
  unfold S3hiC
  apply Finset.sum_nonneg
  intro p1 _
  apply Finset.sum_nonneg
  intro p2 _
  exact Nat.cast_nonneg _

/-- Consequence used by the paper's lower bound: `LO − MID ≤ S₃`. -/
theorem S3loC_sub_S3midC_le_S3ofC (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 11.49 ≤ k) :
    S3loC N k - S3midC N k ≤ S3ofC N := by
  have h := S3ofC_eq_expansion N hN k hk
  have h0 := S3hiC_nonneg N k
  linarith

/-- The summation set of (15)'s left-hand side: `p ≤ N`, `p` prime, `(p,N) = 1`. -/
def PsetC (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Coprime p N)

/-- **The genuine left-hand side of (15)**: `∑_{p ≤ N, (p,N)=1} S(𝒜_p; 𝒫(N), N^{1/11.49})`
(the Cop-layer version of `S3Expansion.S3of`, and of `Interface.S3of`).  **This is the
**无窗口的中间量**（`main.tex:394` 左端）：`l31`（`main.tex:295`）的 `S₃` 带窗口
`N^{1/11.49} ≤ p < N^{25/128}`，对应的对象是 `S3winC`。本对象**不是** (16) 的对象，
**勿用于 B3**：它的 `p ≥ N^{25/128}` 尾巴约 `N log log N / log N`，量级远大于
`N/(log N)²`（见 `lab/notebook-weakchen.md` 第 38 步与 `lab/B3-plan.md` §1.4）。 -/
noncomputable def S3sumC (N : ℕ) : ℝ :=
  ∑ p ∈ PsetC N, (S_C (AD (aSet N) p) N ((N : ℝ) ^ (100 / 1149 : ℝ)) : ℝ)

/-- The `LO` sum of (15): `∑_p S(𝒜_p; 𝒫(N), N^{1/k})`. -/
noncomputable def S3loSumC (N : ℕ) (k : ℝ) : ℝ :=
  ∑ p ∈ PsetC N, (S_C (AD (aSet N) p) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)

/-- The `MID` double sum of (15):
`∑_{p₁} ∑_{N^{1/k} ≤ p₂ < N^{1/11.49}, (p₁p₂,N)=1} S(𝒜_{p₁p₂}; 𝒫(N), N^{1/k})`. -/
noncomputable def S3midSumC (N : ℕ) (k : ℝ) : ℝ :=
  ∑ p1 ∈ PsetC N,
    ∑ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
      (S_C (AD (AD (aSet N) p1) p2) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)

/-- The `HI` triple sum of (15):
`∑_{p₁} ∑_{p₂} ∑_{p₃ < p₂} S(𝒜_{p₁p₂p₃}; 𝒫(N), p₃)`. -/
noncomputable def S3hiSumC (N : ℕ) (k : ℝ) : ℝ :=
  ∑ p1 ∈ PsetC N,
    ∑ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
      ∑ p3 ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) p2,
        (S_C (AD (AD (AD (aSet N) p1) p2) p3) N (p3 : ℝ) : ℝ)

/-- **Equation (15) itself, as an exact Lean identity**:
`S3sumC N = S3loSumC N k − S3midSumC N k + S3hiSumC N k` for `1 ≤ N`, `k ≥ 11.49`. -/
theorem S3sumC_eq_expansion (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 11.49 ≤ k) :
    S3sumC N = S3loSumC N k - S3midSumC N k + S3hiSumC N k := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz : (N : ℝ) ^ ((1 : ℝ) / k) ≤ (N : ℝ) ^ (100 / 1149 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    calc (1 : ℝ) / k ≤ (1 : ℝ) / 11.49 := one_div_le_one_div_of_le (by norm_num) hk
      _ = (100 : ℝ) / 1149 := by norm_num
  unfold S3sumC S3loSumC S3midSumC S3hiSumC
  trans ∑ p ∈ PsetC N,
      ((S_C (AD (aSet N) p) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
        - ∑ q ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
            (S_C (AD (AD (aSet N) p) q) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
        + ∑ q ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
            ∑ r ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) q,
              (S_C (AD (AD (AD (aSet N) p) q) r) N (r : ℝ) : ℝ))
  · exact Finset.sum_congr rfl
      (fun p _ => S_C_eq_expansion2 (AD (aSet N) p) N _ _ hz)
  · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

-- ---------------------------------------------------------------- window (l31, main.tex:295)

/-- The prime window of `l31` (`main.tex:295`): `N^{1/11.49} ≤ p < N^{25/128}` with `(p,N) = 1`.

`Finset.range ⌈N^{25/128}⌉₊` encodes `p < N^{25/128}` exactly for integer `p`
(`Nat.lt_ceil`), and `100/1149 = 1/11.49` exactly. -/
noncomputable def PsetWinC (N : ℕ) : Finset ℕ :=
  (Finset.range ⌈(N : ℝ) ^ (25 / 128 : ℝ)⌉₊).filter
    (fun p => p.Prime ∧ Nat.Coprime p N ∧ (N : ℝ) ^ (100 / 1149 : ℝ) ≤ (p : ℝ))

/-- **`S₃` of `l31`** (`main.tex:295`): the **windowed** sum
`∑_{N^{1/11.49} ≤ p < N^{25/128}, (p,N)=1} S(𝒜_p; 𝒫(N), N^{1/11.49})`.

This — and not the unwindowed `S3sumC` — is the object that (16) bounds (`main.tex:400`
integrates `t₁ = log p / log N` over `(1/11.49, 25/128)`, i.e. exactly this window). -/
noncomputable def S3winC (N : ℕ) : ℝ :=
  ∑ p ∈ PsetWinC N, (S_C (AD (aSet N) p) N ((N : ℝ) ^ (100 / 1149 : ℝ)) : ℝ)

/-- The `LO` sum of the windowed (15): `∑_{p ∈ window} S(𝒜_p; 𝒫(N), N^{1/k})`. -/
noncomputable def S3loWinC (N : ℕ) (k : ℝ) : ℝ :=
  ∑ p ∈ PsetWinC N, (S_C (AD (aSet N) p) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)

/-- The `MID` double sum of the windowed (15). -/
noncomputable def S3midWinC (N : ℕ) (k : ℝ) : ℝ :=
  ∑ p1 ∈ PsetWinC N,
    ∑ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
      (S_C (AD (AD (aSet N) p1) p2) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)

/-- The `HI` triple sum of the windowed (15). -/
noncomputable def S3hiWinC (N : ℕ) (k : ℝ) : ℝ :=
  ∑ p1 ∈ PsetWinC N,
    ∑ p2 ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
      ∑ p3 ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) p2,
        (S_C (AD (AD (AD (aSet N) p1) p2) p3) N (p3 : ℝ) : ℝ)

/-- **The windowed (15) as an exact Lean identity**:
`S3winC N = S3loWinC N k − S3midWinC N k + S3hiWinC N k` for `1 ≤ N`, `k ≥ 11.49`
(the window only restricts the outer `p`-sum, so the Buchstab algebra is unchanged). -/
theorem S3winC_eq_expansion (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 11.49 ≤ k) :
    S3winC N = S3loWinC N k - S3midWinC N k + S3hiWinC N k := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz : (N : ℝ) ^ ((1 : ℝ) / k) ≤ (N : ℝ) ^ (100 / 1149 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    calc (1 : ℝ) / k ≤ (1 : ℝ) / 11.49 := one_div_le_one_div_of_le (by norm_num) hk
      _ = (100 : ℝ) / 1149 := by norm_num
  unfold S3winC S3loWinC S3midWinC S3hiWinC
  trans ∑ p ∈ PsetWinC N,
      ((S_C (AD (aSet N) p) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
        - ∑ q ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
            (S_C (AD (AD (aSet N) p) q) N ((N : ℝ) ^ ((1 : ℝ) / k)) : ℝ)
        + ∑ q ∈ QsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) ((N : ℝ) ^ (100 / 1149 : ℝ)),
            ∑ r ∈ RsetC N ((N : ℝ) ^ ((1 : ℝ) / k)) q,
              (S_C (AD (AD (AD (aSet N) p) q) r) N (r : ℝ) : ℝ))
  · exact Finset.sum_congr rfl
      (fun p _ => S_C_eq_expansion2 (AD (aSet N) p) N _ _ hz)
  · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

end Li2026
