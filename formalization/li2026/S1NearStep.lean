/-
Copyright: formalization of the numerical S₁ input of Li (2026), main.tex:373-385.

# Delayed-Buchstab step lemmas for the near part of T₃

`main.tex:373-381` (eq. (17)) expresses `T₃` through `F(χ/t₃)` with `χ = ϑ₁ − t₁ − t₂ − t₃`,
`F = BuchstabF c`, `f = Buchstabf c`.  The near part of `T₃` (where the argument is `< 12`)
is certified by a Picard-style recursion on the delay pair

`(s·F(s))' = f(s−1)`, `(s·f(s))' = F(s−1)`

together with the integral identities `buchstabF_integral_eq` and `buchstabf_integral_eq`.
This file provides the two step inequalities that turn those identities into a forward
recursion with all coefficients positive:

* `buchstabf_integral_step_upper`: `∫_u^{u+h} f ≤ h·f(u) + h²/(2u)·F(u−1)` for `2 ≤ u`,
* `buchstabF_step_upper`        : `(s+h)·F(s+h) ≤ s·F(s) + h·f(s−1) + h²/(2(s−1))·F(s−2)`.

No concavity of `f` and no derivative of `F`/`f` is used: the needed pointwise slope bound
follows from `v·f(v) − u·f(u) = ∫_u^v F(t−1)` and antitonicity of `F` alone.
Everything is stated for a general `c > 0`; the numerical certificate uses `c = 1` and
`c = cBuchstab = 2e^γ` (linear scaling `buchstabF_smul`).
-/
import Conjectures.Goldbach.Li2026.S1PaperExpr
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.Monotonicity
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.DelayEquation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open intervalIntegral
open scoped BigOperators

namespace S1Near

/-- Pointwise slope bound: for `2 ≤ u ≤ v`, `f(v) ≤ f(u) + (v−u)·F(u−1)/u`.
Only uses the delay identity `v·f(v) − u·f(u) = ∫_u^v F(t−1)` and antitonicity of `F`. -/
theorem buchstabf_pointwise_le_slope {c : ℝ} (hc : 0 < c) {u v : ℝ} (hu : 0 < u)
    (hu2 : 2 ≤ u) (huv : u ≤ v) :
    BuchstabSwitching.buchstabf c v
      ≤ BuchstabSwitching.buchstabf c u
        + (v - u) * (BuchstabSwitching.buchstabF c (u - 1) / u) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hFp : 0 ≤ BuchstabSwitching.buchstabF c (u - 1) := by
    have := BuchstabSwitching.buchstabF_pos hc (by linarith : (0 : ℝ) < u - 1)
    linarith
  have hfu : 0 ≤ BuchstabSwitching.buchstabf c u :=
    BuchstabSwitching.buchstabf_nonneg (le_of_lt hc) u
  have hid : v * BuchstabSwitching.buchstabf c v - u * BuchstabSwitching.buchstabf c u
      = ∫ t in u..v, BuchstabSwitching.buchstabF c (t - 1) :=
    BuchstabSwitching.buchstabf_integral_eq c hu2 huv
  have hii : IntervalIntegrable (fun t : ℝ => BuchstabSwitching.buchstabF c (t - 1))
      MeasureTheory.volume u v :=
    BuchstabSwitching.buchstab_intervalIntegrable_shift
      (BuchstabSwitching.buchstabF_continuousOn c) (by linarith) (by linarith)
  have hmono : ∀ t ∈ Set.Icc u v, BuchstabSwitching.buchstabF c (t - 1)
      ≤ BuchstabSwitching.buchstabF c (u - 1) := by
    intro t ht
    have ht1 : t - 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith [ht.1, hu2])
    have hu1 : u - 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
    exact BuchstabSwitching.buchstabF_antitoneOn hc hu1 ht1 (by linarith [ht.1])
  have hbound : ∫ t in u..v, BuchstabSwitching.buchstabF c (t - 1)
      ≤ ∫ _t in u..v, BuchstabSwitching.buchstabF c (u - 1) := by
    refine intervalIntegral.integral_mono_on (by linarith) hii
      intervalIntegrable_const hmono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
  have hmain : v * BuchstabSwitching.buchstabf c v
      ≤ u * BuchstabSwitching.buchstabf c u + (v - u) * BuchstabSwitching.buchstabF c (u - 1) := by
    linarith [hid, hbound]
  have hdiv : BuchstabSwitching.buchstabf c v
      ≤ (u * BuchstabSwitching.buchstabf c u
          + (v - u) * BuchstabSwitching.buchstabF c (u - 1)) / v := by
    rw [le_div_iff₀ hv]
    linarith
  refine le_trans hdiv ?_
  set A : ℝ := u * BuchstabSwitching.buchstabf c u
    + (v - u) * BuchstabSwitching.buchstabF c (u - 1) with hAdef
  have hA0 : 0 ≤ A := by
    have h1 : 0 ≤ (v - u) * BuchstabSwitching.buchstabF c (u - 1) := mul_nonneg (by linarith) hFp
    have h2 : 0 ≤ u * BuchstabSwitching.buchstabf c u := mul_nonneg hu.le hfu
    rw [hAdef]; linarith
  have huv' : 0 < u * v := mul_pos hu hv
  have hmul : A / v * (u * v) ≤ A / u * (u * v) := by
    have h1 : A / v * (u * v) = A * u := by field_simp
    have h2 : A / u * (u * v) = A * v := by field_simp
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left huv hA0
  have hstep : A / v ≤ A / u := (mul_le_mul_iff_of_pos_right huv').mp hmul
  have heq : A / u = BuchstabSwitching.buchstabf c u
      + (v - u) * (BuchstabSwitching.buchstabF c (u - 1) / u) := by
    rw [hAdef]; field_simp
  rw [heq] at hstep
  exact hstep

/-- Integral step: `∫_u^{u+h} f ≤ h·f(u) + h²/(2u)·F(u−1)` for `2 ≤ u`, `0 ≤ h`. -/
theorem buchstabf_integral_step_upper {c : ℝ} (hc : 0 < c) {u h : ℝ} (hu : 0 < u)
    (hu2 : 2 ≤ u) (hh : 0 ≤ h) :
    ∫ v in u..(u + h), BuchstabSwitching.buchstabf c v
      ≤ h * BuchstabSwitching.buchstabf c u
        + (h ^ 2 / (2 * u)) * BuchstabSwitching.buchstabF c (u - 1) := by
  have hcont : ContinuousOn (fun v : ℝ => BuchstabSwitching.buchstabf c v)
      (Set.uIcc u (u + h)) := by
    have hsub : Set.uIcc u (u + h) ⊆ Set.Ioi (0 : ℝ) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact Set.mem_Ioi.mpr (by linarith [ht.1])
    exact (BuchstabSwitching.buchstabf_continuousOn c).mono hsub
  have hmono : ∀ v ∈ Set.Icc u (u + h),
      BuchstabSwitching.buchstabf c v
        ≤ BuchstabSwitching.buchstabf c u
          + (v - u) * (BuchstabSwitching.buchstabF c (u - 1) / u) := by
    intro v hv
    exact buchstabf_pointwise_le_slope hc hu hu2 hv.1
  have hbound : ∫ v in u..(u + h), BuchstabSwitching.buchstabf c v
      ≤ ∫ v in u..(u + h),
          (BuchstabSwitching.buchstabf c u
            + (v - u) * (BuchstabSwitching.buchstabF c (u - 1) / u)) := by
    refine intervalIntegral.integral_mono_on (by linarith) hcont.intervalIntegrable ?_ hmono
    exact ((continuousOn_const.add
      ((continuousOn_id.sub continuousOn_const).mul continuousOn_const))).intervalIntegrable
  have hcompute :
      ∫ v in u..(u + h),
          (BuchstabSwitching.buchstabf c u
            + (v - u) * (BuchstabSwitching.buchstabF c (u - 1) / u))
        = h * BuchstabSwitching.buchstabf c u
          + (h ^ 2 / (2 * u)) * BuchstabSwitching.buchstabF c (u - 1) := by
    have hia : IntervalIntegrable (fun _ : ℝ => BuchstabSwitching.buchstabf c u)
        MeasureTheory.volume u (u + h) := continuous_const.intervalIntegrable _ _
    have hib : IntervalIntegrable
        (fun v : ℝ => (v - u) * (BuchstabSwitching.buchstabF c (u - 1) / u))
        MeasureTheory.volume u (u + h) :=
      ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hia hib]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_sub intervalIntegrable_id (continuous_const.intervalIntegrable _ _)]
    rw [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  linarith [hbound, hcompute]

/-- F-step: `(s+h)·F(s+h) ≤ s·F(s) + h·f(s−1) + h²/(2(s−1))·F(s−2)` for `3 ≤ s`, `0 ≤ h`. -/
theorem buchstabF_step_upper {c : ℝ} (hc : 0 < c) {s h : ℝ} (hs : 3 ≤ s) (hh : 0 ≤ h) :
    (s + h) * BuchstabSwitching.buchstabF c (s + h)
      ≤ s * BuchstabSwitching.buchstabF c s
        + h * BuchstabSwitching.buchstabf c (s - 1)
        + (h ^ 2 / (2 * (s - 1))) * BuchstabSwitching.buchstabF c (s - 2) := by
  have hs0 : (0 : ℝ) < s := by linarith
  have hid : (s + h) * BuchstabSwitching.buchstabF c (s + h)
      - s * BuchstabSwitching.buchstabF c s
      = ∫ t in s..(s + h), BuchstabSwitching.buchstabf c (t - 1) :=
    BuchstabSwitching.buchstabF_integral_eq c (by linarith : (2 : ℝ) ≤ s) (by linarith)
  have hstep := buchstabf_integral_step_upper hc (by linarith : (0 : ℝ) < s - 1)
    (by linarith : (2 : ℝ) ≤ s - 1) hh
  have hsub : ∫ t in s..(s + h), BuchstabSwitching.buchstabf c (t - 1)
      = ∫ w in (s - 1)..(s - 1 + h), BuchstabSwitching.buchstabf c w := by
    have := intervalIntegral.integral_comp_sub_right (d := 1)
      (f := fun w => BuchstabSwitching.buchstabf c w) (a := s) (b := s + h)
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  rw [hsub] at hid
  have hss : s - 1 - 1 = s - 2 := by ring
  rw [hss] at hstep
  linarith [hid, hstep]

end S1Near
