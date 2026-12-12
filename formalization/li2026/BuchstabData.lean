/-
Copyright (c) 2026 The Goldbach formalization contributors.
Released under Apache 2.0 license.

# A faithful instance of `Li2026.IwaniecSieveData`

`Li2026.IwaniecSieveData` (see `Conjectures/Goldbach/Li2026/Buchstab.lean`) records the
Iwaniec switching functions `F, f` together with their two defining properties
(`main.tex:345-349`): the closed forms on `[1,3]` resp. `[2,4]` and the delay equation
`(sF)' = f(s-1)`.  This file instantiates the structure with the *genuine* functions
`BuchstabSwitching.buchstabF cBuchstab` and `BuchstabSwitching.buchstabf cBuchstab`
(the solution of the delay system, with `cBuchstab = 2 * exp γ`, see
`Bjs/Sieve/BuchstabFunctions/DelayEquation.lean`), replacing the naive closed forms
`Li2026.buchstabF / Li2026.buchstabf` which are only correct on `[1,3]` resp. `[2,4]`.

The only non-trivial field is `F_recurrence`: on `(k, k+1]` the step identity
`buchstabF_step_all` writes `v * F v = k * F k + ∫_{k}^{v} f(t-1) dt`, and the
fundamental theorem of calculus gives `(vF)' = f(v-1)`.

Every step is proved; only the three standard axioms are used.
-/
import Conjectures.Goldbach.Li2026.Buchstab
import Conjectures.Goldbach.Li2026.S3BoundExpr
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.BJSWeight
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.DelayEquation
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.Monotonicity

namespace Li2026

open Filter

open scoped Topology

/-- The genuine `F` of the Buchstab delay system, normalised by `cBuchstab = 2 e^γ`. -/
noncomputable abbrev buchstabFD (u : ℝ) : ℝ :=
  BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab u

/-- The genuine `f` of the Buchstab delay system, normalised by `cBuchstab = 2 e^γ`. -/
noncomputable abbrev buchstabfd (u : ℝ) : ℝ :=
  BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab u

theorem cBuchstab_eq_two_exp :
    BuchstabSwitching.cBuchstab = 2 * Real.exp Real.eulerMascheroniConstant := rfl

theorem cBuchstab_pos : 0 < BuchstabSwitching.cBuchstab := by
  rw [cBuchstab_eq_two_exp]
  positivity

/-- On `[1,3]` the genuine `F` is the naive `2e^γ / u`. -/
theorem buchstabFD_eq_naive {u : ℝ} (h1 : 1 ≤ u) (h3 : u ≤ 3) :
    buchstabFD u = buchstabF u := by
  rw [buchstabFD, BuchstabSwitching.buchstabF_on_zero_three _ (by linarith) h3,
    buchstabF_of_one_le h1, cBuchstab_eq_two_exp]

theorem buchstabfd_eq_naive {u : ℝ} (h2 : 2 ≤ u) (h4 : u ≤ 4) :
    buchstabfd u = buchstabf u := by
  rw [buchstabfd, BuchstabSwitching.buchstabf_eq_on_2_4 _ h2 h4,
    buchstabf_of_two_le h2, cBuchstab_eq_two_exp]

theorem buchstabFD_nonneg {u : ℝ} (h1 : 1 ≤ u) : 0 ≤ buchstabFD u :=
  le_of_lt (BuchstabSwitching.buchstabF_pos cBuchstab_pos (by linarith))

theorem buchstabfd_nonneg (u : ℝ) : 0 ≤ buchstabfd u :=
  BuchstabSwitching.buchstabf_nonneg (le_of_lt cBuchstab_pos) u

theorem buchstabFD_pos {u : ℝ} (hu : 0 < u) : 0 < buchstabFD u :=
  BuchstabSwitching.buchstabF_pos cBuchstab_pos hu

/-- The genuine `f` is positive for `u > 2` (it vanishes on `(0,2]`, `main.tex:346`). -/
theorem buchstabfd_pos {u : ℝ} (hu : 2 < u) : 0 < buchstabfd u := by
  by_cases h3 : u ≤ 3
  · unfold buchstabfd
    rw [BuchstabSwitching.buchstabf_eq_on_2_4 _ (by linarith) (by linarith)]
    have hl : 0 < Real.log (u - 1) := Real.log_pos (by linarith)
    have hc := cBuchstab_pos
    positivity
  · push Not at h3
    have hmono : BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab 3 ≤ buchstabfd u :=
      BuchstabSwitching.buchstabf_monotoneOn_zero cBuchstab_pos
        (by show (0 : ℝ) ≤ 3; norm_num) (by show (0 : ℝ) ≤ u; linarith) h3.le
    have h3v : 0 < BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab 3 := by
      rw [BuchstabSwitching.buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num)]
      have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hc := cBuchstab_pos
      positivity
    linarith

/-- **The Iwaniec delay equation** `(sF)' = f(s-1)` for `s > 3`, i.e. the field
`F_recurrence` of `IwaniecSieveData`.  Proof: on `(k, k+1]` with `k = ⌊u⌋`,
`v * F v = k * F k + ∫_k^v f(t-1)` by `buchstabF_step_all`; differentiate by FTC. -/
theorem buchstabFD_hasDerivAt {u : ℝ} (hu : 3 < u) :
    HasDerivAt (fun v : ℝ => v * buchstabFD v) (buchstabfd (u - 1)) u := by
  have hu1 : (1 : ℝ) < u := by linarith
  have hu2 : (2 : ℝ) < u := by linarith
  have hEq : (fun v : ℝ => v * buchstabFD v) =ᶠ[𝓝 u]
      (fun v : ℝ => 2 * buchstabFD 2 + ∫ t in (2 : ℝ)..v, buchstabfd (t - 1)) := by
    filter_upwards [Ioi_mem_nhds hu2] with v hv
    have hidt :=
      BuchstabSwitching.buchstabF_integral_eq_from_two BuchstabSwitching.cBuchstab (le_of_lt hv)
    show v * buchstabFD v = _
    simp only [buchstabFD, buchstabfd] at hidt ⊢
    linarith
  have hcontd : ContinuousOn (fun t : ℝ => buchstabfd (t - 1)) (Set.Ioi 1) :=
    (BuchstabSwitching.buchstabf_continuousOn BuchstabSwitching.cBuchstab).comp
      (continuousOn_id.sub continuousOn_const) (fun t ht => by
        simp only [Set.mem_Ioi] at ht ⊢
        linarith)
  have hcont : ContinuousAt (fun t : ℝ => buchstabfd (t - 1)) u :=
    hcontd.continuousAt (Ioi_mem_nhds hu1)
  have hmeas : StronglyMeasurableAtFilter (fun t : ℝ => buchstabfd (t - 1)) (𝓝 u)
      MeasureTheory.volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hcontd u hu1
  have hInt : IntervalIntegrable (fun t : ℝ => buchstabfd (t - 1)) MeasureTheory.volume
      (2 : ℝ) u :=
    BuchstabSwitching.buchstab_intervalIntegrable_shift
      (BuchstabSwitching.buchstabf_continuousOn BuchstabSwitching.cBuchstab)
      (by norm_num) hu1
  have hder : HasDerivAt (fun v : ℝ => ∫ t in (2 : ℝ)..v, buchstabfd (t - 1))
      (buchstabfd (u - 1)) u :=
    intervalIntegral.integral_hasDerivAt_right hInt hmeas hcont
  have hder2 : HasDerivAt
      (fun v : ℝ => 2 * buchstabFD 2 + ∫ t in (2 : ℝ)..v, buchstabfd (t - 1))
      (buchstabfd (u - 1)) u := by
    have h := hder.const_add (2 * buchstabFD 2)
    simpa only [add_comm] using h
  exact hder2.congr_of_eventuallyEq hEq

/-- **A faithful instantiation of Iwaniec's sieve data**: the switching functions of
Iwaniec's linear sieve are the solutions of the Buchstab delay system, and the delay
equation `(sF)' = f(s-1)` is `buchstabFD_hasDerivAt`. -/
noncomputable def buchstabData : IwaniecSieveData where
  F := buchstabFD
  f := buchstabfd
  F_eq := fun _ h1 h3 => buchstabFD_eq_naive h1 h3
  f_eq := fun _ h2 h4 => buchstabfd_eq_naive h2 h4
  F_nonneg := fun _ h1 => buchstabFD_nonneg h1
  f_nonneg := fun u _ => buchstabfd_nonneg u
  F_pos := fun _ hu => buchstabFD_pos hu
  f_pos := fun _ hu => buchstabfd_pos hu
  F_recurrence := fun _ hu => buchstabFD_hasDerivAt hu

/-- **The genuine data plugs into the existing S₃ machinery**: with `buchstabData` there is
no free structure parameter left in the (16)-bound `S3bound`. -/
theorem S3bound_buchstabData (N : ℕ) :
    S3bound N buchstabData
      = (2 / Real.exp Real.eulerMascheroniConstant) * s3main buchstabData * CN N
        * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
  S3bound_eq N buchstabData

/-- **(16) 的上界，自由参数已消去**：`S3bound N buchstabData`。

放在本文件而不是 `S3BoundExpr.lean`，是因为 `buchstabData` 依赖 `S3BoundExpr`
（要用其中的 `S3bound`/`s3main`），反向 import 会成环。类型 `ℕ → ℝ`，与
`S3bound N D` 的关系是定义的展开：`S3boundD N = S3bound N buchstabData`。 -/
noncomputable def S3boundD (N : ℕ) : ℝ := S3bound N buchstabData

end Li2026
