import Conjectures.Goldbach.Li2026.SieveLowerInstantiation
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Mathlib

/-!
# Li 2026: the `S1` main term has the exact constant `2 * exp (-gamma) * (1149 / 100)`

This file closes the "main term gap" of `Conjectures/Goldbach/Li2026/SieveLowerInstantiation.lean`
(where it is recorded as the hypothesis `Li2026.BjsProductGap`) by proving the *exact* asymptotic
of the naive main term

`S1MainTerm N = #A_N * prod_{q in siftPrimes N 1 z} (1 - 1/(q-1))`,   `z = N^(100/1149)`,

against the main term `theta N = C_2 * C(N) * N / (log N)^2` of the paper.  The result is

`S1MainTerm N / theta N -> 2 * exp (-gamma) * (1149 / 100)`,

and numerically

`2 * exp (-gamma) * (1149 / 100) = 12.90233893236702120255881107589444048...`

## The literal `BjsProductGap` is false

`BjsProductGap` requires `(12902339 / 1000000) * theta N <= S1MainTerm N` eventually.  But
`12902339 / 1000000 = 12.902339` is **larger** than the limit above by

* absolute `6.7632978e-8`,
* relative `5.241916e-9`.

The local factor `C(N)` of `theta` cancels exactly against the removal of the primes `q | N`
in the product (`chenC` versus `twinConst`), so this discrepancy is not an error term: it is
a mismatch of the constant, and no amount of sharpening the error bounds repairs it.
`theorem_bjsProductGap_false` below records this: assuming the (numerically true) upper bound
`exp (-gamma) < 0.561459484` one gets the contradiction, hence `BjsProductGap` is refutable.
The largest constant of the shape `m / 10^6` below the limit is `12902338 / 1000000`.

## What is proved here

* `aSet_card_eq_primeCounting` : `#A_N = pi (N)` exactly (the subtraction `N - p` is injective
  on primes `p <= N` because `p = N - (N - p)`).
* `tendsto_s1MainTerm_ratio` : the exact asymptotic, with no numerical input at all.
* `s1MainTermGap_of_const` : for every `c < 2 * exp (-gamma) * (1149 / 100)`, eventually
  `c * theta N <= S1MainTerm N`.
* `s1MainTerm_ge_129023` : with the numerical input
  `|exp (-gamma) - 0.5614594| <= 1/1000000` (precision chosen in the statement of the task;
  the centre `0.5614594` alone is too low by `8.36e-8`, so the interval form is used with
  the lower end `0.5614584`, which gives `12.902314032`; this is enough for `12.9023`) one
  gets the constant `129023 / 10000 = 12.9023`.
* `s1MainTerm_ge_125` : with the same input, the constant `125 / 10 = 12.5`.
* `bjsProductGap_false` : assuming `exp (-gamma) < 0.561459484` (a numerical input, still to be
  established by interval arithmetic outside this file), `BjsProductGap` is false.

The only numerical input used in `s1MainTerm_ge_129023` and `s1MainTerm_ge_125` is `hγ` in their
statement; the exact asymptotic `tendsto_s1MainTerm_ratio` is unconditional.
-/

set_option maxHeartbeats 1000000

namespace Li2026

open Filter
open scoped BigOperators Topology Asymptotics

/-! ## 0. The two functions compared -/

/-- The sieve level `z = N ^ (100 / 1149)` used in `BjsProductGap`. -/
noncomputable def s1Level (N : ℕ) : ℝ := (N : ℝ) ^ (100 / 1149 : ℝ)

/-- The naive main term `#A_N * prod (1 - 1/(q - 1))` of `BjsProductGap`. -/
noncomputable def s1MainTerm (N : ℕ) : ℝ :=
  ((aSet N).card : ℝ) * ∏ q ∈ ChenCore.siftPrimes N 1 (s1Level N), (1 - ChenCore.chenG q)

/-- `s1MainTerm` is definitionally the product appearing in `BjsProductGap`. -/
theorem s1MainTerm_eq_explicit (N : ℕ) :
    s1MainTerm N = ((aSet N).card : ℝ) *
      ∏ q ∈ ChenCore.siftPrimes N 1 ((N : ℝ) ^ (100 / 1149 : ℝ)), (1 - ChenCore.chenG q) := rfl

/-- The main term is nonnegative. -/
theorem s1MainTerm_nonneg (N : ℕ) : 0 ≤ s1MainTerm N := by
  unfold s1MainTerm
  refine mul_nonneg (by positivity) (Finset.prod_nonneg ?_)
  intro q hq
  have hq2 : 2 < q := (Finset.mem_filter.mp hq).2.2.1
  have hqR : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
  have hq0 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hle : 1 / ((q : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hq0]
    linarith
  rw [ChenCore.chenG, ite_eq_left hq2]
  linarith

/-! ## 1. `#A_N = pi (N)` -/

/-- The counting set `aSet N` has `pi N` elements: the map `p ↦ N - p` is injective on the
primes `p <= N` (from `N - a = N - b` with `a, b <= N` one recovers `a = b`). -/
theorem aSet_card_eq_primeCounting (N : ℕ) : (aSet N).card = Nat.primeCounting N := by
  have hinj : Set.InjOn (fun p : ℕ => N - p)
      ↑((Finset.range (N + 1)).filter (fun p : ℕ => p.Prime)) := by
    intro a ha b hb hab
    have haN : a ≤ N := by
      have hmem : a ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime) := by
        simpa using ha
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
    have hbN : b ≤ N := by
      have hmem : b ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime) := by
        simpa using hb
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
    have hab' : N - a = N - b := hab
    omega
  rw [aSet, Finset.card_image_of_injOn hinj]
  rw [← Nat.primesLE_card_eq_primeCounting N, Nat.primesLE_eq_filter_range]

/-! ## 2. `theta` and the two local factors at `2 * N` -/

/-- `theta N` in the normalised form `C_2 * C(N) * N / (log N)^2`, with `theta`'s product
identified with `ChenCore.singularFactor N 1`. -/
theorem theta_eq_singularFactor (N : ℕ) :
    theta N = ChenCore.singularFactor N 1 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  rw [theta_eq_mainScale]
  simp only [ChenCore.mainScale, Nat.totient_one, Nat.cast_one, one_mul]

/-- For a prime `p > 2`, `p ∣ 2 * N ↔ p ∣ N`. -/
theorem prime_dvd_two_mul_iff {p N : ℕ} (hpp : p.Prime) (h2 : 2 < p) :
    p ∣ 2 * N ↔ p ∣ N := by
  constructor
  · intro h
    rcases hpp.dvd_mul.mp h with h' | h'
    · exact absurd (Nat.le_of_dvd (by norm_num) h') (by omega)
    · exact h'
  · intro h
    exact dvd_mul_of_dvd_right h 2

/-- The singular factor at `2 * N` equals the one at `N`: the prime factor `2` is removed by
the filter `2 < p`. -/
theorem singularFactor_two_mul (N : ℕ) :
    ChenCore.singularFactor (2 * N) 1 = ChenCore.singularFactor N 1 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · have hpf : (2 * N).primeFactors.filter (fun p => 2 < p) =
        N.primeFactors.filter (fun p => 2 < p) := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hpp, hdvd, _⟩, h2⟩
        exact ⟨⟨hpp, (prime_dvd_two_mul_iff hpp h2).mp hdvd, hN.ne'⟩, h2⟩
      · rintro ⟨⟨hpp, hdvd, _⟩, h2⟩
        exact ⟨⟨hpp, (prime_dvd_two_mul_iff hpp h2).mpr hdvd,
          mul_ne_zero (by norm_num) hN.ne'⟩, h2⟩
    simp only [ChenCore.singularFactor, Nat.mul_one]
    rw [hpf]

/-- The sifting primes of `2 * N` and of `N` (at `d = 1`) coincide. -/
theorem siftPrimes_two_mul (N : ℕ) (z : ℝ) :
    ChenCore.siftPrimes (2 * N) 1 z = ChenCore.siftPrimes N 1 z := by
  ext p
  simp only [ChenCore.siftPrimes, Finset.mem_filter, Finset.mem_range, Nat.mul_one]
  constructor
  · rintro ⟨hm, hpp, h2, hnd⟩
    exact ⟨hm, hpp, h2, fun hd => hnd (dvd_mul_of_dvd_right hd 2)⟩
  · rintro ⟨hm, hpp, h2, hnd⟩
    exact ⟨hm, hpp, h2, fun hd => hnd ((prime_dvd_two_mul_iff hpp h2).mp hd)⟩

/-! ## 3. The level `N ^ (100/1149)` versus the two ends of `chen_eulerProd_asymp_mul` -/

/-- `z = N ^ (100/1149)` is below `2 * N` for `N >= 2`, the upper end of the admissible range
of `chen_eulerProd_asymp_mul`. -/
theorem s1Level_le_two_mul (N : ℕ) (hN : 2 ≤ N) : s1Level N ≤ ((2 * N : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  calc s1Level N = (N : ℝ) ^ (100 / 1149 : ℝ) := rfl
    _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = (N : ℝ) := Real.rpow_one _
    _ ≤ ((2 * N : ℕ) : ℝ) := by
        push_cast
        linarith

/-- `z = N ^ (100/1149)` dominates `(2 * N) ^ (t0 / 2)` for `N >= 2`, the lower end of the
admissible range of `chen_eulerProd_asymp_mul`, since `t0 / 2 = 0.0315 < 100/1149` and
`2 ^ (t0/2) <= N ^ (100/1149 - t0/2)`. -/
theorem rpow_two_mul_le_s1Level (N : ℕ) (hN : 2 ≤ N) :
    ((2 * N : ℕ) : ℝ) ^ (ChenCore.t0 / 2) ≤ s1Level N := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  have hb : (0 : ℝ) ≤ (100 / 1149 : ℝ) - ChenCore.t0 / 2 := by
    unfold ChenCore.t0; norm_num
  have ht2 : ChenCore.t0 / 2 ≤ (100 / 1149 : ℝ) - ChenCore.t0 / 2 := by
    unfold ChenCore.t0; norm_num
  have h2le : (2 : ℝ) ^ (ChenCore.t0 / 2) ≤ (N : ℝ) ^ ((100 / 1149 : ℝ) - ChenCore.t0 / 2) := by
    calc (2 : ℝ) ^ (ChenCore.t0 / 2) ≤ (2 : ℝ) ^ ((100 / 1149 : ℝ) - ChenCore.t0 / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
      _ ≤ (N : ℝ) ^ ((100 / 1149 : ℝ) - ChenCore.t0 / 2) :=
          Real.rpow_le_rpow (by norm_num) hN2 hb
  calc ((2 * N : ℕ) : ℝ) ^ (ChenCore.t0 / 2)
      = (2 * (N : ℝ)) ^ (ChenCore.t0 / 2) := by rw [hcast]
    _ = (2 : ℝ) ^ (ChenCore.t0 / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) :=
        Real.mul_rpow (by norm_num) hNpos.le
    _ ≤ (N : ℝ) ^ ((100 / 1149 : ℝ) - ChenCore.t0 / 2) * (N : ℝ) ^ (ChenCore.t0 / 2) := by
        exact mul_le_mul_of_nonneg_right h2le (Real.rpow_pos_of_pos hNpos _).le
    _ = (N : ℝ) ^ (ChenCore.t0 / 2) * (N : ℝ) ^ ((100 / 1149 : ℝ) - ChenCore.t0 / 2) := by ring
    _ = (N : ℝ) ^ (ChenCore.t0 / 2 + ((100 / 1149 : ℝ) - ChenCore.t0 / 2)) := by
        rw [Real.rpow_add hNpos]
    _ = s1Level N := by
        rw [show ChenCore.t0 / 2 + ((100 / 1149 : ℝ) - ChenCore.t0 / 2) = 100 / 1149 by ring]
        rfl

/-! ## 4. The exact ratio, as a pure identity of real numbers -/

/-- The algebraic identity behind the asymptotic: the ratio `S1MainTerm N / theta N` is the
product of the three normalised pieces `pi N log N / N`, the Mertens product normalised by
`2 * C_2 * C(N) * exp (-gamma) / log z`, and the constant `2 * exp (-gamma) * (1149 / 100)`
(using `log N / log z = 1149 / 100`). -/
theorem s1MainTerm_ratio_eq (N : ℕ) (hN : 2 ≤ N) :
    s1MainTerm N / theta N =
      ((Nat.primeCounting N : ℝ) * Real.log (N : ℝ) / (N : ℝ)) *
        ((∏ q ∈ ChenCore.siftPrimes N 1 (s1Level N), (1 - ChenCore.chenG q)) /
          (2 * ChenCore.singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) /
            Real.log (s1Level N))) *
        (2 * Real.exp (-Real.eulerMascheroniConstant) * (1149 / 100)) := by
  rw [s1MainTerm, aSet_card_eq_primeCounting, theta_eq_singularFactor]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN : Real.log (N : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
  have hz1 : 1 < s1Level N := Real.one_lt_rpow hN1 (by norm_num)
  have hlogz : Real.log (s1Level N) ≠ 0 := (Real.log_pos hz1).ne'
  have hSF : ChenCore.singularFactor N 1 ≠ 0 := (ChenCore.singularFactor_pos N 1).ne'
  have he : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 := (Real.exp_pos _).ne'
  have hratio : Real.log (N : ℝ) / Real.log (s1Level N) = 1149 / 100 := log_ratio N hN
  rw [← hratio]
  field_simp

/-! ## 5. The three normalised pieces -/

/-- The prime counting normalisation: `pi N * log N / N -> 1`.  This is the prime number
theorem `Nat.isEquivalent_primeCounting` composed with `Nat.cast : ℕ -> ℝ`. -/
theorem tendsto_primeCounting_mul_log_div :
    Tendsto (fun N : ℕ => (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) / (N : ℝ))
      atTop (𝓝 1) := by
  have hcomp : (fun N : ℕ => (Nat.primeCounting N : ℝ)) ~[atTop]
      (fun N : ℕ => (N : ℝ) / Real.log (N : ℝ)) := by
    have h := Nat.isEquivalent_primeCounting.comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, Nat.floor_natCast] using h
  have hne : ∀ᶠ N : ℕ in atTop, (N : ℝ) / Real.log (N : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have h0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1 : (N : ℝ) ≠ 1 := by
      have h : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
      linarith
    exact div_ne_zero h0.ne' (Real.log_ne_zero_of_pos_of_ne_one h0 h1)
  have h2 : Tendsto
      (fun N : ℕ => (Nat.primeCounting N : ℝ) / ((N : ℝ) / Real.log (N : ℝ)))
      atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hcomp
  refine Filter.Tendsto.congr' ?_ h2
  filter_upwards [eventually_ge_atTop 2] with N hN
  have h0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1 : (N : ℝ) ≠ 1 := by
    have h : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    linarith
  have hl : Real.log (N : ℝ) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one h0 h1
  field_simp

/-- The product normalisation: `chen_eulerProd_asymp_mul` at the base `2 * N` (so that `N` is
automatically even) gives the convergence of the product divided by
`2 * C_2 * C(N) * exp (-gamma) / log z` to `1`. -/
theorem tendsto_s1Product_normalized :
    Tendsto (fun N : ℕ =>
      (∏ q ∈ ChenCore.siftPrimes N 1 (s1Level N), (1 - ChenCore.chenG q)) /
        (2 * ChenCore.singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) /
          Real.log (s1Level N))) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := ChenMertens.chen_eulerProd_asymp_mul (ε / 2) (by linarith)
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hz1 : 1 < s1Level N := Real.one_lt_rpow hN1 (by norm_num)
  have hzpos : 0 < Real.log (s1Level N) := Real.log_pos hz1
  set E : ℝ := ∏ q ∈ ChenCore.siftPrimes N 1 (s1Level N), (1 - ChenCore.chenG q) with hEdef
  set M : ℝ := 2 * ChenCore.singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) /
    Real.log (s1Level N) with hMdef
  have hMpos : 0 < M := by
    rw [hMdef]
    exact div_pos (mul_pos (mul_pos (by norm_num) (ChenCore.singularFactor_pos N 1))
      (Real.exp_pos _)) hzpos
  have hm := hN₀ (2 * N) 1 (s1Level N) (by omega) (even_two_mul N) le_rfl
    (by rw [one_pow]; omega)
    (rpow_two_mul_le_s1Level N hN2) (s1Level_le_two_mul N hN2)
  have hm' : |E - M| ≤ (ε / 2) * M := by
    have hSF : ChenCore.singularFactor (2 * N) 1 = ChenCore.singularFactor N 1 :=
      singularFactor_two_mul N
    have hE2 : BuchstabSwitching.eulerProd ChenCore.chenG
        (ChenCore.siftPrimes (2 * N) 1 (s1Level N)) = E := by
      rw [hEdef]
      simp only [BuchstabSwitching.eulerProd]
      rw [siftPrimes_two_mul]
    simpa only [hE2, hSF, ← hMdef] using hm
  rw [Real.dist_eq]
  have hdiv : E / M - 1 = (E - M) / M := by
    field_simp [hMpos.ne']
  rw [hdiv, abs_div, abs_of_pos hMpos]
  have hstep : |E - M| / M ≤ (ε / 2) * M / M :=
    div_le_div_of_nonneg_right hm' hMpos.le
  have hfin : (ε / 2) * M / M = ε / 2 := by
    field_simp [hMpos.ne']
  linarith [hstep, hfin]

/-! ## 6. The exact asymptotic -/

/-- **The main term identity**: `S1MainTerm N / theta N` tends to
`2 * exp (-gamma) * (1149 / 100) = 12.90233893236702...`.  No numerical input is used. -/
theorem tendsto_s1MainTerm_ratio :
    Tendsto (fun N : ℕ => s1MainTerm N / theta N) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant) * (1149 / 100 : ℝ))) := by
  have hFG : Tendsto (fun N : ℕ =>
      ((Nat.primeCounting N : ℝ) * Real.log (N : ℝ) / (N : ℝ)) *
        ((∏ q ∈ ChenCore.siftPrimes N 1 (s1Level N), (1 - ChenCore.chenG q)) /
          (2 * ChenCore.singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) /
            Real.log (s1Level N)))) atTop (𝓝 (1 * 1)) :=
    tendsto_primeCounting_mul_log_div.mul tendsto_s1Product_normalized
  have hC : Tendsto (fun _ : ℕ =>
      2 * Real.exp (-Real.eulerMascheroniConstant) * (1149 / 100 : ℝ)) atTop
      (𝓝 (2 * Real.exp (-Real.eulerMascheroniConstant) * (1149 / 100 : ℝ))) :=
    tendsto_const_nhds
  have hall := hFG.mul hC
  have hev : (fun N : ℕ =>
        ((Nat.primeCounting N : ℝ) * Real.log (N : ℝ) / (N : ℝ)) *
          ((∏ q ∈ ChenCore.siftPrimes N 1 (s1Level N), (1 - ChenCore.chenG q)) /
            (2 * ChenCore.singularFactor N 1 * Real.exp (-Real.eulerMascheroniConstant) /
              Real.log (s1Level N))) *
          (2 * Real.exp (-Real.eulerMascheroniConstant) * (1149 / 100 : ℝ)))
      =ᶠ[atTop] (fun N : ℕ => s1MainTerm N / theta N) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact (s1MainTerm_ratio_eq N hN).symm
  have hfinal : Tendsto (fun N : ℕ => s1MainTerm N / theta N) atTop
      (𝓝 ((1 * 1) * (2 * Real.exp (-Real.eulerMascheroniConstant) * (1149 / 100 : ℝ)))) :=
    Filter.Tendsto.congr' hev hall
  simpa using hfinal

/-! ## 7. Eventual lower bounds -/

/-- For every constant strictly below the limit, `c * theta N <= S1MainTerm N` eventually. -/
theorem s1MainTermGap_of_const {c : ℝ}
    (hc : c < 2 * Real.exp (-Real.eulerMascheroniConstant) * (1149 / 100 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, c * theta N ≤ s1MainTerm N := by
  have hε : 0 < 2 * Real.exp (-Real.eulerMascheroniConstant) * (1149 / 100 : ℝ) - c := by
    linarith
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp tendsto_s1MainTerm_ratio)
    (2 * Real.exp (-Real.eulerMascheroniConstant) * (1149 / 100 : ℝ) - c) hε
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hlt : c < s1MainTerm N / theta N := by
    have hd := hN₀ N hN
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  rcases eq_or_lt_of_le (theta_nonneg N) with h0 | h0
  · rw [← h0, mul_zero]
    exact s1MainTerm_nonneg N
  · have hmain : s1MainTerm N = (s1MainTerm N / theta N) * theta N := by
      field_simp [h0.ne']
    rw [hmain]
    exact mul_le_mul_of_nonneg_right hlt.le h0.le

/-- With the numerical input `|exp (-gamma) - 0.5614594| <= 1/1000000` one gets the constant
`129023 / 10000 = 12.9023`: the lower end of the interval for `exp (-gamma)` is `0.5614584`,
and `2 * 0.5614584 * (1149/100) = 12.902314032 > 12.9023`. -/
theorem s1MainTerm_ge_129023
    (hγ : |Real.exp (-(Real.eulerMascheroniConstant)) - 0.5614594| ≤ 1 / 1000000) :
    ∀ᶠ N : ℕ in atTop, (129023 / 10000 : ℝ) * theta N ≤ s1MainTerm N := by
  refine s1MainTermGap_of_const ?_
  have h1 : (0.5614594 : ℝ) - 1 / 1000000 ≤ Real.exp (-(Real.eulerMascheroniConstant)) := by
    linarith [(abs_le.mp hγ).1]
  have hconst : (129023 / 10000 : ℝ) <
      2 * ((0.5614594 : ℝ) - 1 / 1000000) * (1149 / 100) := by norm_num
  nlinarith [h1, hconst]

/-- With the same numerical input one gets the constant `125 / 10 = 12.5`. -/
theorem s1MainTerm_ge_125
    (hγ : |Real.exp (-(Real.eulerMascheroniConstant)) - 0.5614594| ≤ 1 / 1000000) :
    ∀ᶠ N : ℕ in atTop, (125 / 10 : ℝ) * theta N ≤ s1MainTerm N := by
  refine s1MainTermGap_of_const ?_
  have h1 : (0.5614594 : ℝ) - 1 / 1000000 ≤ Real.exp (-(Real.eulerMascheroniConstant)) := by
    linarith [(abs_le.mp hγ).1]
  have hconst : (125 / 10 : ℝ) < 2 * ((0.5614594 : ℝ) - 1 / 1000000) * (1149 / 100) := by
    norm_num
  nlinarith [h1, hconst]

/-! ## 8. The literal `BjsProductGap` is false -/

/-- The upper bound `exp (-gamma) < 0.561459484` (numerical input, to be established by interval
arithmetic outside this file) refutes `BjsProductGap`: then
`2 * exp (-gamma) * (1149 / 100) < 12.90233894232 < 12902339 / 1000000`, while the ratio tends
to the left-hand side and `theta` is eventually positive. -/
theorem bjsProductGap_false
    (h : Real.exp (-(Real.eulerMascheroniConstant)) < 0.561459484) :
    ¬ BjsProductGap := by
  intro hB
  have hL : 2 * Real.exp (-(Real.eulerMascheroniConstant)) * (1149 / 100 : ℝ) <
      (12902339 / 1000000 : ℝ) := by
    have hpos : (0 : ℝ) ≤ Real.exp (-(Real.eulerMascheroniConstant)) := (Real.exp_pos _).le
    nlinarith [h]
  have hlt : ∀ᶠ N : ℕ in atTop, s1MainTerm N / theta N < (12902339 / 1000000 : ℝ) := by
    have hε : 0 < (12902339 / 1000000 : ℝ) -
        2 * Real.exp (-(Real.eulerMascheroniConstant)) * (1149 / 100 : ℝ) := by linarith
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp tendsto_s1MainTerm_ratio)
      ((12902339 / 1000000 : ℝ) -
        2 * Real.exp (-(Real.eulerMascheroniConstant)) * (1149 / 100 : ℝ)) hε
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hd := hN₀ N hN
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2]
  have hposTheta : ∀ᶠ N : ℕ in atTop, 0 < theta N := by
    filter_upwards [eventually_ge_atTop 3] with N hN
    rw [theta_eq_singularFactor]
    have hSF : 0 < ChenCore.singularFactor N 1 := ChenCore.singularFactor_pos N 1
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hsq : 0 < (Real.log (N : ℝ)) ^ 2 := by positivity
    exact div_pos (mul_pos hSF hN0) hsq
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hB.and (hlt.and hposTheta))
  obtain ⟨hBge, hltM, hposM⟩ := hM M le_rfl
  have hBge' : (12902339 / 1000000 : ℝ) * theta M ≤ s1MainTerm M := hBge
  have hmainlt : s1MainTerm M < (12902339 / 1000000 : ℝ) * theta M := by
    rw [div_lt_iff₀ hposM] at hltM
    exact hltM
  linarith

end Li2026
