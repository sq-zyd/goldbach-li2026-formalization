import Conjectures.Goldbach.Li2026.S1BuchstabFCert
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.DelayEquation

/-!
# Base certificates for the `S₁` far zone: the Buchstab integral `J`

This file starts the "base" block of the `12.8` tier: numerical certificates for the
Iwaniec functions `F, f` at `s = 4, 5, 6, 7`, which are needed to propagate the
deviation `|F - 1|, |f - 1|` to the far zone `u ≥ 7` of `S1paperT3`.

## What is certified here (γ-free core)

`main.tex:345-349` defines the pair by the delay system.  On `[3,5]` the value of `F` is
the closed form (`DelayEquation.lean:469`)

`F(s) = (c/s) * (1 + ∫ t in 2..(s-1), log (t-1)/t)`,

so `F(4)`, `F(5)` are controlled by the single integral

`J(w) = ∫_2^w log (u-1)/u du`,  `J(3), J(4)`.

Everything at level `≥ 6` is *nested*: `F(6)` needs `∫_4^5 f`, and `f` on `[4,5]` is
itself a double integral.  The reusable core is therefore `J` together with a *sharp,
rational* two-sided evaluation of it, which this file provides:

* `Kint r = ∫_0^r log ((1+u)/(1-u))/(1-u) du`;
* the Möbius substitution `Jint w = Kint ((w-2)/w)` (`Jint_eq_Kint`, `1 < w`);
* `Plog m s = ∫_0^s u^m/(1-u) du` (`integral_pow_div_one_sub`);
* the truncated geometric series (`padlog_lower_pos` / `padlog_upper_pos` of
  `S1BuchstabFCert.lean`, applied with `v = (1+u)/(1-u)`) gives the two-sided bound
  `Jpad K r ≤ Kint r ≤ Jpad K r + 2 r^(2K+2)/((2K+1)(2K+2)(1-r²)(1-r))`
  (`Kint_ge_pade`, `Kint_le_pade`).

The truncation tail at `r ≤ 3/5`, `K = 12` is `2 (3/5)^26/(25·26·(16/25)·(2/5)) < 1e-9`,
so these bounds give `J(3)`, `J(4)` to `1e-9` — far inside the `2e-7` accuracy that the
far-zone plan needs.

## What is *not* here

The numerical values `J(3) ≥ 0.1472207`, `J(4) ≥ 0.40609…` and the passage to
`F(4), F(5), f(5)` are the next step; they need the log certificates
`log (3/2)`, `log 2` at `1e-9`, which are produced by the same `padlog_*_pos` machinery.
-/

noncomputable section

open BuchstabSwitching
open Filter
open scoped intervalIntegral

set_option maxHeartbeats 1000000

namespace Li2026

/-- `Kint r = ∫_0^r log ((1+u)/(1-u))/(1-u) du`, the `J`-integral in its Möbius variable
`u = (v-1)/(v+1)`. -/
def Kint (r : ℝ) : ℝ := ∫ u in (0 : ℝ)..r, Real.log ((1 + u) / (1 - u)) / (1 - u)

/-- `Jint w = ∫_2^w log (u-1)/u du`, the integral appearing in the closed form of `F` on
`[3,5]` (`DelayEquation.lean:469`). -/
def Jint (w : ℝ) : ℝ := ∫ u in (2 : ℝ)..w, Real.log (u - 1) / u

/-- The integrand of `Kint` is continuous on `(-1,1)`. -/
theorem continuousOn_Kint_integrand :
    ContinuousOn (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / (1 - u)) (Set.Ioo (-1) 1) := by
  have h1 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, (0 : ℝ) < 1 + u := fun u hu => by linarith [hu.1]
  have h2 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, (0 : ℝ) < 1 - u := fun u hu => by linarith [hu.2]
  have hnum : ContinuousOn (fun u : ℝ => (1 + u) / (1 - u)) (Set.Ioo (-1 : ℝ) 1) :=
    (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
      (fun u hu => ne_of_gt (h2 u hu))
  have hlog : ContinuousOn (fun u : ℝ => Real.log ((1 + u) / (1 - u))) (Set.Ioo (-1 : ℝ) 1) :=
    Real.continuousOn_log.comp hnum (fun u hu => by
      show (1 + u) / (1 - u) ≠ 0
      exact div_ne_zero (ne_of_gt (h1 u hu)) (ne_of_gt (h2 u hu)))
  exact hlog.div (continuousOn_const.sub continuousOn_id) (fun u hu => ne_of_gt (h2 u hu))

/-- `Kint` has the expected derivative on `(-1,1)`. -/
theorem Kint_hasDerivAt {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Kint (Real.log ((1 + r) / (1 - r)) / (1 - r)) r := by
  have hcont : ContinuousOn (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / (1 - u))
      (Set.uIcc (0 : ℝ) r) :=
    continuousOn_Kint_integrand.mono (fun u hu => by
      rw [Set.mem_uIcc] at hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.mem_Ioo.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · exact Set.mem_Ioo.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hi : IntervalIntegrable (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / (1 - u))
      MeasureTheory.volume 0 r := hcont.intervalIntegrable
  have hca : ContinuousAt (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / (1 - u)) r :=
    continuousOn_Kint_integrand.continuousAt ((isOpen_Ioo).mem_nhds hr)
  have hmeas : StronglyMeasurableAtFilter (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / (1 - u))
      (nhds r) MeasureTheory.volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo continuousOn_Kint_integrand r hr
  exact intervalIntegral.integral_hasDerivAt_right hi hmeas hca

/-- The integrand of `Jint` is continuous on `(1,∞)`. -/
theorem continuousOn_Jint_integrand :
    ContinuousOn (fun u : ℝ => Real.log (u - 1) / u) (Set.Ioi (1 : ℝ)) := by
  have h1 : ∀ u ∈ Set.Ioi (1 : ℝ), (1 : ℝ) < u := fun u hu => hu
  have hpos : ∀ u ∈ Set.Ioi (1 : ℝ), (0 : ℝ) < u - 1 := fun u hu => by linarith [h1 u hu]
  have hlog : ContinuousOn (fun u : ℝ => Real.log (u - 1)) (Set.Ioi (1 : ℝ)) :=
    Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const) (fun u hu => by
      show u - 1 ≠ 0
      exact ne_of_gt (hpos u hu))
  exact hlog.div continuousOn_id (fun u hu => by
    have := h1 u hu
    linarith)

/-- `Jint` has derivative `log (w-1)/w` for `w > 1`. -/
theorem Jint_hasDerivAt {w : ℝ} (hw : 1 < w) :
    HasDerivAt Jint (Real.log (w - 1) / w) w := by
  have hcont : ContinuousOn (fun u : ℝ => Real.log (u - 1) / u) (Set.uIcc (2 : ℝ) w) :=
    continuousOn_Jint_integrand.mono (fun u hu => by
      rw [Set.mem_uIcc] at hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.mem_Ioi.mpr (by linarith [h1])
      · exact Set.mem_Ioi.mpr (by linarith [h2]))
  have hi : IntervalIntegrable (fun u : ℝ => Real.log (u - 1) / u) MeasureTheory.volume 2 w :=
    hcont.intervalIntegrable
  have hca : ContinuousAt (fun u : ℝ => Real.log (u - 1) / u) w :=
    continuousOn_Jint_integrand.continuousAt (Ioi_mem_nhds hw)
  have hmeas : StronglyMeasurableAtFilter (fun u : ℝ => Real.log (u - 1) / u)
      (nhds w) MeasureTheory.volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi continuousOn_Jint_integrand w hw
  exact intervalIntegral.integral_hasDerivAt_right hi hmeas hca

/-- The Möbius map `w ↦ (w-2)/w` sends `(1,∞)` into `(-1,1)`. -/
theorem mob_mem {w : ℝ} (hw : 1 < w) : (w - 2) / w ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hw0 : (0 : ℝ) < w := by linarith
  constructor
  · rw [lt_div_iff₀ hw0]
    linarith
  · rw [div_lt_one hw0]
    linarith

/-- Derivative of the Möbius map. -/
theorem mob_hasDerivAt {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt (fun y : ℝ => (y - 2) / y) (2 / w ^ 2) w := by
  have hinv : HasDerivAt (fun y : ℝ => (y : ℝ)⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw
  have hmul : HasDerivAt (fun y : ℝ => 2 * (y : ℝ)⁻¹) (2 * (-(w ^ 2)⁻¹)) w := hinv.const_mul 2
  have hsub : HasDerivAt (fun y : ℝ => 1 - 2 * (y : ℝ)⁻¹) (-(2 * (-(w ^ 2)⁻¹))) w :=
    hmul.const_sub 1
  have hval : -(2 * (-(w ^ 2)⁻¹)) = 2 / w ^ 2 := by
    field_simp
  rw [hval] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw] with y hy
  field_simp

/-- **The Möbius substitution**: for `w > 1`,
`J(w) = ∫_0^{(w-2)/w} log ((1+u)/(1-u))/(1-u) du`. -/
theorem Jint_eq_Kint {w : ℝ} (hw : 1 < w) : Jint w = Kint ((w - 2) / w) := by
  have hw0 : w ≠ 0 := ne_of_gt (by linarith)
  have hd : w ∈ Set.Ioi (1 : ℝ) := Set.mem_Ioi.mpr hw
  have hderiv : ∀ x ∈ Set.Ioi (1 : ℝ), deriv (fun y => Jint y - Kint ((y - 2) / y)) x = 0 := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : x ≠ 0 := ne_of_gt (by linarith)
    have hJ : HasDerivAt Jint (Real.log (x - 1) / x) x := Jint_hasDerivAt hx1
    have hm : HasDerivAt (fun y : ℝ => (y - 2) / y) (2 / x ^ 2) x := mob_hasDerivAt hx0
    have hKi : HasDerivAt Kint
        (Real.log ((1 + (x - 2) / x) / (1 - (x - 2) / x)) / (1 - (x - 2) / x)) ((x - 2) / x) :=
      Kint_hasDerivAt (mob_mem hx1)
    have hK : HasDerivAt (fun y : ℝ => Kint ((y - 2) / y))
        (Real.log ((1 + (x - 2) / x) / (1 - (x - 2) / x)) / (1 - (x - 2) / x) * (2 / x ^ 2)) x :=
      HasDerivAt.comp (x := x) (h := fun y : ℝ => (y - 2) / y) hKi hm
    have hdiff : HasDerivAt (fun y => Jint y - Kint ((y - 2) / y))
        (Real.log (x - 1) / x -
          Real.log ((1 + (x - 2) / x) / (1 - (x - 2) / x)) / (1 - (x - 2) / x) * (2 / x ^ 2)) x :=
      hJ.sub hK
    rw [hdiff.deriv]
    have hden : (1 : ℝ) - (x - 2) / x = 2 / x := by field_simp; ring
    have hnum : (1 + (x - 2) / x) / (2 / x) = x - 1 := by
      field_simp
      ring
    rw [hden, hnum]
    field_simp
    ring
  have hdiffOn : DifferentiableOn ℝ (fun y => Jint y - Kint ((y - 2) / y)) (Set.Ioi (1 : ℝ)) := by
    intro x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : x ≠ 0 := ne_of_gt (by linarith)
    have hJ : HasDerivAt Jint (Real.log (x - 1) / x) x := Jint_hasDerivAt hx1
    have hm : HasDerivAt (fun y : ℝ => (y - 2) / y) (2 / x ^ 2) x := mob_hasDerivAt hx0
    have hKi : HasDerivAt Kint
        (Real.log ((1 + (x - 2) / x) / (1 - (x - 2) / x)) / (1 - (x - 2) / x)) ((x - 2) / x) :=
      Kint_hasDerivAt (mob_mem hx1)
    have hK : HasDerivAt (fun y : ℝ => Kint ((y - 2) / y))
        (Real.log ((1 + (x - 2) / x) / (1 - (x - 2) / x)) / (1 - (x - 2) / x) * (2 / x ^ 2)) x :=
      HasDerivAt.comp (x := x) (h := fun y : ℝ => (y - 2) / y) hKi hm
    exact (hJ.sub hK).differentiableAt.differentiableWithinAt
  have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiffOn hderiv
    (show (2 : ℝ) ∈ Set.Ioi (1 : ℝ) by norm_num) hd
  change Jint 2 - Kint ((2 - 2) / 2) = Jint w - Kint ((w - 2) / w) at hconst
  have h2 : Jint 2 = 0 := by simp [Jint]
  have h2' : Kint ((2 - 2) / 2) = 0 := by
    have h : ((2 : ℝ) - 2) / 2 = 0 := by norm_num
    rw [h]
    simp [Kint]
  rw [h2, h2'] at hconst
  linarith

/-- `Plog m s = -log (1-s) - ∑_{j<m} s^(j+1)/(j+1) = ∫_0^s u^m/(1-u) du`. -/
def Plog (m : ℕ) (s : ℝ) : ℝ :=
  -Real.log (1 - s) - ∑ j ∈ Finset.range m, s ^ (j + 1) / ((j : ℝ) + 1)

/-- Derivative of `Plog`. -/
theorem Plog_hasDerivAt (m : ℕ) {s : ℝ} (hs : s < 1) :
    HasDerivAt (Plog m) (s ^ m / (1 - s)) s := by
  induction m with
  | zero =>
      have hinner : HasDerivAt (fun y : ℝ => (1 : ℝ) - y) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
      have hne : (1 : ℝ) - s ≠ 0 := by linarith
      have hlog : HasDerivAt (fun y : ℝ => Real.log ((1 : ℝ) - y)) ((-1) / ((1 : ℝ) - s)) s :=
        hinner.log hne
      have hneg : HasDerivAt (fun y : ℝ => -Real.log ((1 : ℝ) - y))
          (-((-1) / ((1 : ℝ) - s))) s :=
        hlog.neg
      have hgoal : (fun y : ℝ => -Real.log ((1 : ℝ) - y)) = Plog 0 := by
        funext y
        simp [Plog]
      rw [hgoal] at hneg
      refine hneg.congr_deriv ?_
      field_simp
  | succ m ih =>
      have hterm : HasDerivAt (fun y : ℝ => y ^ (m + 1) / ((m : ℝ) + 1))
          (((m : ℝ) + 1) * s ^ m / ((m : ℝ) + 1)) s := by
        have hp : HasDerivAt (fun y : ℝ => y ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * s ^ m) s :=
          hasDerivAt_pow (m + 1) s
        have := hp.div_const ((m : ℝ) + 1)
        convert this using 1
        push_cast
        ring
      have hsub := ih.sub hterm
      have hval : s ^ m / (1 - s) - ((m : ℝ) + 1) * s ^ m / ((m : ℝ) + 1)
          = s ^ (m + 1) / (1 - s) := by
        have hcoef : ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        ring
      have hfun : Plog (m + 1)
          = fun y : ℝ => Plog m y - y ^ (m + 1) / ((m : ℝ) + 1) := by
        funext y
        simp only [Plog, Finset.sum_range_succ]
        ring
      rw [hfun, ← hval]
      exact hsub

/-- Continuity of `u ↦ u^m/(1-u)` on an interval lying below `1`. -/
theorem continuousOn_pow_div_one_sub (m : ℕ) {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    ContinuousOn (fun u : ℝ => u ^ m / (1 - u)) (Set.uIcc a b) := by
  have hnum : ContinuousOn (fun u : ℝ => u ^ m) (Set.uIcc a b) := continuousOn_id.pow m
  have hden : ContinuousOn (fun u : ℝ => (1 : ℝ) - u) (Set.uIcc a b) :=
    ContinuousOn.congr ((continuousOn_const (c := (1 : ℝ))).sub
      (continuousOn_id : ContinuousOn (fun u : ℝ => u) (Set.uIcc a b)))
      (fun x _ => rfl)
  refine ContinuousOn.div hnum hden ?_
  intro u hu
  rw [Set.uIcc_of_le hab] at hu
  have hu1 : u < 1 := by linarith [hu.2, hb]
  have hpos : (0 : ℝ) < 1 - u := by linarith
  exact ne_of_gt hpos

/-- **`Plog` is the antiderivative of `u^m/(1-u)`**. -/
theorem integral_pow_div_one_sub (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∫ u in (0 : ℝ)..s, u ^ m / (1 - u) = Plog m s := by
  have hcont : ContinuousOn (fun u : ℝ => u ^ m / (1 - u)) (Set.uIcc (0 : ℝ) s) :=
    continuousOn_pow_div_one_sub m hs0 hs1
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) s, HasDerivAt (Plog m) (x ^ m / (1 - x)) x := by
    intro x hx
    rw [Set.uIcc_of_le hs0] at hx
    exact Plog_hasDerivAt m (by linarith [hx.2])
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hFTC]
  have h0 : Plog m 0 = 0 := by simp [Plog]
  rw [h0]
  ring

/-- The geometric-series truncation of `Kint`: the `K`-term lower bound. -/
def Jpad (K : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, (2 / (2 * (k : ℝ) + 1)) * Plog (2 * k + 1) r

/-- Pointwise Padé step: on `0 ≤ u < 1`,
`∑ k < K, (2/(2k+1)) * u^(2k+1)/(1-u) ≤ log ((1+u)/(1-u))/(1-u)`. -/
theorem pade_pointwise (K : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (∑ k ∈ Finset.range K, (2 / (2 * (k : ℝ) + 1)) * (u ^ (2 * k + 1) / (1 - u)))
      ≤ Real.log ((1 + u) / (1 - u)) / (1 - u) := by
  have hv1 : (1 : ℝ) ≤ (1 + u) / (1 - u) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hpad := padlog_lower_pos K hv1
  have hratio : ((1 + u) / (1 - u) - 1) / ((1 + u) / (1 - u) + 1) = u := by
    have h1 : (0 : ℝ) < 1 - u := by linarith
    field_simp
    ring
  rw [hratio] at hpad
  have hpos : (0 : ℝ) < 1 - u := by linarith
  have hsum : (∑ k ∈ Finset.range K, (2 / (2 * (k : ℝ) + 1)) * (u ^ (2 * k + 1) / (1 - u)))
      = 2 * (∑ k ∈ Finset.range K, u ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) / (1 - u) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  rw [hsum]
  exact div_le_div_of_nonneg_right hpad (le_of_lt hpos)

/-- **Lower Padé bound for `Kint`.** -/
theorem Kint_ge_pade (K : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Jpad K r ≤ Kint r := by
  have hpt : ∀ u ∈ Set.Ioo (0 : ℝ) r,
      (∑ k ∈ Finset.range K, (2 / (2 * (k : ℝ) + 1)) * (u ^ (2 * k + 1) / (1 - u)))
        ≤ Real.log ((1 + u) / (1 - u)) / (1 - u) := by
    intro u hu
    exact pade_pointwise K (le_of_lt hu.1) (by linarith [hu.2])
  have hi1 : IntervalIntegrable (fun u : ℝ => ∑ k ∈ Finset.range K,
      (2 / (2 * (k : ℝ) + 1)) * (u ^ (2 * k + 1) / (1 - u))) MeasureTheory.volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_finsetSum _ (fun k _ => ?_)
    exact ContinuousOn.mul continuousOn_const (continuousOn_pow_div_one_sub (2 * k + 1) hr0 hr1)
  have hi2 : IntervalIntegrable (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / (1 - u))
      MeasureTheory.volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_Kint_integrand.mono (fun u hu => ?_)
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩
    · exact Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume)
    hr0 hi1 hi2 hpt
  have hright : (∫ u in (0 : ℝ)..r, ∑ k ∈ Finset.range K,
      (2 / (2 * (k : ℝ) + 1)) * (u ^ (2 * k + 1) / (1 - u))) = Jpad K r := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl ?_
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_pow_div_one_sub (2 * k + 1) hr0 hr1]
    · intro k _
      exact (ContinuousOn.mul continuousOn_const
        (continuousOn_pow_div_one_sub (2 * k + 1) hr0 hr1)).intervalIntegrable
  rw [hright] at hmono
  exact hmono

/-- **Upper Padé bound for `Kint`.**

With `K` terms of the truncated series,
`Kint r ≤ Jpad K r + 2 r^(2K+2)/((2K+1)(2K+2)(1-r²)(1-r))`; the tail is the integral of the
explicit Padé remainder, bounded by its value at `u = r`. -/
theorem Kint_le_pade (K : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Kint r ≤ Jpad K r + 2 * r ^ (2 * K + 2) /
      (((2 * (K : ℝ) + 1) * (2 * (K : ℝ) + 2)) * (1 - r ^ 2) * (1 - r)) := by
  have hr1pos : (0 : ℝ) < 1 - r := by linarith
  have hr2pos : (0 : ℝ) < 1 - r ^ 2 := by nlinarith
  set C : ℝ := 2 / ((2 * (K : ℝ) + 1) * (1 - r ^ 2) * (1 - r)) with hCdef
  have hpt : ∀ u ∈ Set.Ioo (0 : ℝ) r,
      Real.log ((1 + u) / (1 - u)) / (1 - u)
        ≤ (∑ k ∈ Finset.range K, (2 / (2 * (k : ℝ) + 1)) * (u ^ (2 * k + 1) / (1 - u)))
          + C * u ^ (2 * K + 1) := by
    intro u hu
    have hu1 : u < 1 := by linarith [hu.2]
    have hupos : (0 : ℝ) < 1 - u := by linarith
    have hu2pos : (0 : ℝ) < 1 - u ^ 2 := by nlinarith [hu.1, hu1]
    have hv1 : (1 : ℝ) ≤ (1 + u) / (1 - u) := by
      rw [le_div_iff₀ hupos]
      nlinarith [hu.1]
    have hratio : ((1 + u) / (1 - u) - 1) / ((1 + u) / (1 - u) + 1) = u := by
      field_simp
      ring
    have hpad := padlog_upper_pos K hv1
    rw [hratio] at hpad
    have hpad' : Real.log ((1 + u) / (1 - u))
        ≤ 2 * (∑ k ∈ Finset.range K, u ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
          + 2 * u ^ (2 * K + 1) / ((2 * (K : ℝ) + 1) * (1 - u ^ 2)) := by
      have h := hpad
      push_cast at h
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using h
    have hsum : (∑ k ∈ Finset.range K, (2 / (2 * (k : ℝ) + 1)) * (u ^ (2 * k + 1) / (1 - u)))
        = 2 * (∑ k ∈ Finset.range K, u ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) / (1 - u) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    have hstep : Real.log ((1 + u) / (1 - u)) / (1 - u)
        ≤ (2 * (∑ k ∈ Finset.range K, u ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
            + 2 * u ^ (2 * K + 1) / ((2 * (K : ℝ) + 1) * (1 - u ^ 2))) / (1 - u) := by
      rw [div_le_div_iff_of_pos_right hupos]
      exact hpad'
    have htail : (2 * u ^ (2 * K + 1) / ((2 * (K : ℝ) + 1) * (1 - u ^ 2))) / (1 - u)
        ≤ C * u ^ (2 * K + 1) := by
      have h1 : (1 : ℝ) - r ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hr1]
      have h2 : (1 : ℝ) - r ≤ 1 - u := by linarith [hu.2]
      have h3 : (0 : ℝ) ≤ 2 * (K : ℝ) + 1 := by positivity
      have h7 : (0 : ℝ) ≤ 1 - u := le_of_lt hupos
      have hA : (0 : ℝ) ≤ (2 * (K : ℝ) + 1) * (1 - r ^ 2) := by positivity
      have hden_le : (2 * (K : ℝ) + 1) * (1 - r ^ 2) * (1 - r)
          ≤ (2 * (K : ℝ) + 1) * (1 - u ^ 2) * (1 - u) := by
        have hm1 : (2 * (K : ℝ) + 1) * (1 - r ^ 2) * (1 - r)
            ≤ (2 * (K : ℝ) + 1) * (1 - r ^ 2) * (1 - u) :=
          mul_le_mul_of_nonneg_left h2 hA
        have hm2 : (2 * (K : ℝ) + 1) * (1 - r ^ 2) * (1 - u)
            ≤ (2 * (K : ℝ) + 1) * (1 - u ^ 2) * (1 - u) := by
          have hle : (2 * (K : ℝ) + 1) * (1 - r ^ 2) ≤ (2 * (K : ℝ) + 1) * (1 - u ^ 2) :=
            mul_le_mul_of_nonneg_left h1 h3
          exact mul_le_mul_of_nonneg_right hle h7
        linarith [hm1, hm2]
      have hden_pos : (0 : ℝ) < (2 * (K : ℝ) + 1) * (1 - r ^ 2) * (1 - r) := by positivity
      have hinv : 1 / ((2 * (K : ℝ) + 1) * (1 - u ^ 2) * (1 - u))
          ≤ 1 / ((2 * (K : ℝ) + 1) * (1 - r ^ 2) * (1 - r)) :=
        one_div_le_one_div_of_le hden_pos hden_le
      have hnum : (0 : ℝ) ≤ 2 * u ^ (2 * K + 1) :=
        mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hu.1) _)
      rw [hCdef]
      calc (2 * u ^ (2 * K + 1) / ((2 * (K : ℝ) + 1) * (1 - u ^ 2))) / (1 - u)
          = (2 * u ^ (2 * K + 1)) * (1 / ((2 * (K : ℝ) + 1) * (1 - u ^ 2) * (1 - u))) := by
            field_simp
        _ ≤ (2 * u ^ (2 * K + 1)) * (1 / ((2 * (K : ℝ) + 1) * (1 - r ^ 2) * (1 - r))) :=
            mul_le_mul_of_nonneg_left hinv hnum
        _ = 2 / ((2 * (K : ℝ) + 1) * (1 - r ^ 2) * (1 - r)) * u ^ (2 * K + 1) := by
            field_simp
    calc Real.log ((1 + u) / (1 - u)) / (1 - u)
        ≤ (2 * (∑ k ∈ Finset.range K, u ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
            + 2 * u ^ (2 * K + 1) / ((2 * (K : ℝ) + 1) * (1 - u ^ 2))) / (1 - u) := hstep
      _ = 2 * (∑ k ∈ Finset.range K, u ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) / (1 - u)
            + (2 * u ^ (2 * K + 1) / ((2 * (K : ℝ) + 1) * (1 - u ^ 2))) / (1 - u) := by
            rw [add_div]
      _ ≤ 2 * (∑ k ∈ Finset.range K, u ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) / (1 - u)
            + C * u ^ (2 * K + 1) := by linarith [htail]
      _ = (∑ k ∈ Finset.range K, (2 / (2 * (k : ℝ) + 1)) * (u ^ (2 * k + 1) / (1 - u)))
            + C * u ^ (2 * K + 1) := by rw [hsum]
  have hcont1 : ContinuousOn (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / (1 - u))
      (Set.uIcc (0 : ℝ) r) := by
    refine continuousOn_Kint_integrand.mono (fun u hu => ?_)
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩
    · exact Set.mem_Ioo.mpr ⟨by linarith, by linarith⟩
  have hi1 : IntervalIntegrable (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / (1 - u))
      MeasureTheory.volume 0 r := hcont1.intervalIntegrable
  have hcont_sum : ContinuousOn (fun u : ℝ => ∑ k ∈ Finset.range K,
      (2 / (2 * (k : ℝ) + 1)) * (u ^ (2 * k + 1) / (1 - u))) (Set.uIcc (0 : ℝ) r) := by
    refine continuousOn_finsetSum _ (fun k _ => ?_)
    exact ContinuousOn.mul continuousOn_const (continuousOn_pow_div_one_sub (2 * k + 1) hr0 hr1)
  have hcont_pow : ContinuousOn (fun u : ℝ => C * u ^ (2 * K + 1)) (Set.uIcc (0 : ℝ) r) :=
    (continuousOn_id.pow (2 * K + 1)).const_mul C
  have hi_sum : IntervalIntegrable (fun u : ℝ => ∑ k ∈ Finset.range K,
      (2 / (2 * (k : ℝ) + 1)) * (u ^ (2 * k + 1) / (1 - u))) MeasureTheory.volume 0 r :=
    hcont_sum.intervalIntegrable
  have hi_pow : IntervalIntegrable (fun u : ℝ => C * u ^ (2 * K + 1))
      MeasureTheory.volume 0 r := hcont_pow.intervalIntegrable
  have hi2 : IntervalIntegrable (fun u : ℝ =>
      (∑ k ∈ Finset.range K, (2 / (2 * (k : ℝ) + 1)) * (u ^ (2 * k + 1) / (1 - u)))
        + C * u ^ (2 * K + 1)) MeasureTheory.volume 0 r :=
    (hcont_sum.add hcont_pow).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume)
    hr0 hi1 hi2 hpt
  have hR : (∫ u in (0 : ℝ)..r,
      ((∑ k ∈ Finset.range K, (2 / (2 * (k : ℝ) + 1)) * (u ^ (2 * k + 1) / (1 - u)))
        + C * u ^ (2 * K + 1)))
      = Jpad K r + C * (r ^ (2 * K + 2) / (2 * (K : ℝ) + 2)) := by
    rw [intervalIntegral.integral_add hi_sum hi_pow]
    congr 1
    · rw [intervalIntegral.integral_finsetSum]
      · rw [Jpad]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [intervalIntegral.integral_const_mul, integral_pow_div_one_sub (2 * k + 1) hr0 hr1]
      · intro k _
        exact (ContinuousOn.mul continuousOn_const
          (continuousOn_pow_div_one_sub (2 * k + 1) hr0 hr1)).intervalIntegrable
    · rw [intervalIntegral.integral_const_mul]
      congr 1
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) r,
          HasDerivAt (fun y : ℝ => y ^ (2 * K + 2) / (2 * (K : ℝ) + 2)) (u ^ (2 * K + 1)) u := by
        intro u _
        have hp : HasDerivAt (fun y : ℝ => y ^ (2 * K + 2))
            (((2 * K + 2 : ℕ) : ℝ) * u ^ (2 * K + 1)) u := hasDerivAt_pow (2 * K + 2) u
        have h := hp.div_const (2 * (K : ℝ) + 2)
        convert h using 1
        push_cast
        field_simp
      have hcont : ContinuousOn (fun y : ℝ => y ^ (2 * K + 1)) (Set.uIcc (0 : ℝ) r) :=
        continuousOn_id.pow _
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      rw [hFTC]
      have h0 : (0 : ℝ) ^ (2 * K + 2) / (2 * (K : ℝ) + 2) = 0 := by
        have hne : 2 * K + 2 ≠ 0 := by omega
        rw [zero_pow hne]
        ring
      rw [h0]
      ring
  calc Kint r = ∫ u in (0 : ℝ)..r, Real.log ((1 + u) / (1 - u)) / (1 - u) := rfl
    _ ≤ ∫ u in (0 : ℝ)..r,
        ((∑ k ∈ Finset.range K, (2 / (2 * (k : ℝ) + 1)) * (u ^ (2 * k + 1) / (1 - u)))
          + C * u ^ (2 * K + 1)) := hmono
    _ = Jpad K r + C * (r ^ (2 * K + 2) / (2 * (K : ℝ) + 2)) := hR
    _ = Jpad K r + 2 * r ^ (2 * K + 2) /
          (((2 * (K : ℝ) + 1) * (2 * (K : ℝ) + 2)) * (1 - r ^ 2) * (1 - r)) := by
        rw [hCdef]
        field_simp

/-! ### Numeric base certificates: `log (3/2)`, `log 2`, `J(3)`, `J(4)` -/

/-- `log (3/2)` to eight digits. -/
theorem log_three_halves_bounds :
    (40546510 : ℝ) / 100000000 ≤ Real.log ((3 : ℝ) / 2) ∧
      Real.log ((3 : ℝ) / 2) ≤ (40546511 : ℝ) / 100000000 := by
  have hlo := padlog_lower_pos 10 (v := (3 : ℝ) / 2) (by norm_num)
  have hhi := padlog_upper_pos 10 (v := (3 : ℝ) / 2) (by norm_num)
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith [hlo]
  · linarith [hhi]

/-- `log 2` to eight digits. -/
theorem log_two_bounds :
    (69314718 : ℝ) / 100000000 ≤ Real.log 2 ∧ Real.log 2 ≤ (69314719 : ℝ) / 100000000 := by
  have hlo := padlog_lower_pos 10 (v := (2 : ℝ)) (by norm_num)
  have hhi := padlog_upper_pos 10 (v := (2 : ℝ)) (by norm_num)
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith [hlo]
  · linarith [hhi]

theorem log_two_thirds_eq : Real.log ((2 : ℝ) / 3) = -Real.log ((3 : ℝ) / 2) := by
  have h := Real.log_inv ((3 : ℝ) / 2)
  rw [show ((3 : ℝ) / 2)⁻¹ = (2 : ℝ) / 3 by norm_num] at h
  exact h

theorem log_half_eq : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
  have h := Real.log_inv (2 : ℝ)
  rw [show ((2 : ℝ))⁻¹ = (1 : ℝ) / 2 by norm_num] at h
  exact h

/-- `Jpad 6 (1/3)` to seven digits (the true `J(3) = 0.1472207`). -/
theorem Jpad_six_third_bounds :
    (1472206 : ℝ) / 10000000 ≤ Jpad 6 ((1 : ℝ) / 3) ∧
      Jpad 6 ((1 : ℝ) / 3) ≤ (1472207 : ℝ) / 10000000 := by
  have h2 := log_two_thirds_eq
  constructor
  · simp only [Jpad, Plog]
    norm_num [Finset.sum_range_succ]
    rw [h2]
    ring_nf
    linarith [log_three_halves_bounds.1, log_three_halves_bounds.2]
  · simp only [Jpad, Plog]
    norm_num [Finset.sum_range_succ]
    rw [h2]
    ring_nf
    linarith [log_three_halves_bounds.1, log_three_halves_bounds.2]

/-- `Jpad 6 (1/2)` to seven digits (the true `J(4) = 0.4060916`). -/
theorem Jpad_six_half_bounds :
    (4060900 : ℝ) / 10000000 ≤ Jpad 6 ((1 : ℝ) / 2) ∧
      Jpad 6 ((1 : ℝ) / 2) ≤ (4060902 : ℝ) / 10000000 := by
  have h2 := log_half_eq
  constructor
  · simp only [Jpad, Plog]
    norm_num [Finset.sum_range_succ]
    rw [h2]
    ring_nf
    linarith [log_two_bounds.1, log_two_bounds.2]
  · simp only [Jpad, Plog]
    norm_num [Finset.sum_range_succ]
    rw [h2]
    ring_nf
    linarith [log_two_bounds.1, log_two_bounds.2]

/-- The Padé tail at `r = 1/3`, `K = 6`, is below `1e-8`. -/
theorem pade_tail_third :
    2 * ((1 : ℝ) / 3) ^ (2 * 6 + 2) /
        (((2 * (6 : ℝ) + 1) * (2 * (6 : ℝ) + 2)) * (1 - ((1 : ℝ) / 3) ^ 2)
          * (1 - (1 : ℝ) / 3)) ≤ 1 / 100000000 := by
  norm_num

/-- The Padé tail at `r = 1/2`, `K = 6`, is below `2e-6`. -/
theorem pade_tail_half :
    2 * ((1 : ℝ) / 2) ^ (2 * 6 + 2) /
        (((2 * (6 : ℝ) + 1) * (2 * (6 : ℝ) + 2)) * (1 - ((1 : ℝ) / 2) ^ 2)
          * (1 - (1 : ℝ) / 2)) ≤ 2 / 1000000 := by
  norm_num

/-- `J(3) = ∫_2^3 log(u-1)/u du` to within `1e-7`. -/
theorem Jint_three_bounds :
    (1472206 : ℝ) / 10000000 ≤ Jint 3 ∧ Jint 3 ≤ (1472208 : ℝ) / 10000000 := by
  have hK : Jint 3 = Kint ((1 : ℝ) / 3) := by
    have h := Jint_eq_Kint (w := 3) (by norm_num)
    norm_num at h
    exact h
  have hge := Kint_ge_pade 6 (r := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have hle := Kint_le_pade 6 (r := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have hJp := Jpad_six_third_bounds
  have ht := pade_tail_third
  rw [hK]
  constructor
  · linarith [hge, hJp.1]
  · linarith [hle, hJp.2, ht]

/-- `J(4) = ∫_2^4 log(u-1)/u du` to within `3e-6`. -/
theorem Jint_four_bounds :
    (4060900 : ℝ) / 10000000 ≤ Jint 4 ∧ Jint 4 ≤ (4060923 : ℝ) / 10000000 := by
  have hK : Jint 4 = Kint ((1 : ℝ) / 2) := by
    have h := Jint_eq_Kint (w := 4) (by norm_num)
    norm_num at h
    exact h
  have hge := Kint_ge_pade 6 (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  have hle := Kint_le_pade 6 (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  have hJp := Jpad_six_half_bounds
  have ht := pade_tail_half
  rw [hK]
  constructor
  · linarith [hge, hJp.1]
  · linarith [hle, hJp.2, ht]

/-- `F(4) = (1 + J(3))/4` in the unnormalised (`c = 1`) Buchstab normalisation. -/
theorem buchstabF_one_four_bounds :
    (2868051 : ℝ) / 10000000 ≤ buchstabF 1 4 ∧ buchstabF 1 4 ≤ (2868053 : ℝ) / 10000000 := by
  have h := buchstabF_eq_on_3_5 (1 : ℝ) (s := 4) (by norm_num) (by norm_num)
  have hJ := Jint_three_bounds
  have hEq : (∫ (t : ℝ) in (2 : ℝ)..(4 - 1), Real.log (t - 1) / t) = Jint 3 := by
    rw [show (4 : ℝ) - 1 = 3 by norm_num]
    rfl
  rw [h, hEq]
  constructor <;> nlinarith [hJ.1, hJ.2]

/-- `F(5) = (1 + J(4))/5` into the range `(0.2812179, 0.2812185)`. -/
theorem buchstabF_one_five_bounds :
    (2812179 : ℝ) / 10000000 ≤ buchstabF 1 5 ∧ buchstabF 1 5 ≤ (2812185 : ℝ) / 10000000 := by
  have h := buchstabF_eq_on_3_5 (1 : ℝ) (s := 5) (by norm_num) (by norm_num)
  have hJ := Jint_four_bounds
  have hEq : (∫ (t : ℝ) in (2 : ℝ)..(5 - 1), Real.log (t - 1) / t) = Jint 4 := by
    rw [show (5 : ℝ) - 1 = 4 by norm_num]
    rfl
  rw [h, hEq]
  constructor <;> nlinarith [hJ.1, hJ.2]

/-! ### The two delay-equation integrals in the `c = 1` normalisation -/

theorem buchstabf_one_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (buchstabf 1) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine (buchstabf_continuousOn 1).mono ?_
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha ht.1)

theorem buchstabF_one_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (buchstabF 1) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  refine (buchstabF_continuousOn 1).mono ?_
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha ht.1)

/-- `s f₁(s) = ∫_1^{s-1} F₁` for `s ≥ 2` (the delay equation plus `f₁ = 0` on `(0,2]`). -/
theorem buchstabf_one_mul_eq_integral {s : ℝ} (hs : 2 ≤ s) :
    s * buchstabf 1 s = ∫ t in (1 : ℝ)..(s - 1), buchstabF 1 t := by
  have h := buchstabf_integral_eq_from_two (1 : ℝ) hs
  rw [buchstabf_le_two (1 : ℝ) (le_refl 2), mul_zero, sub_zero] at h
  rw [h, intervalIntegral.integral_comp_sub_right (fun t => buchstabF 1 t) (d := (1 : ℝ))]
  norm_num

/-- `s F₁(s) = 1 + ∫_1^{s-1} f₁` for `s ≥ 2`. -/
theorem buchstabF_one_mul_eq_integral {s : ℝ} (hs : 2 ≤ s) :
    s * buchstabF 1 s = 1 + ∫ t in (1 : ℝ)..(s - 1), buchstabf 1 t := by
  have h := buchstabF_integral_eq_from_two (1 : ℝ) hs
  have hF2 : buchstabF 1 2 = 1 / 2 :=
    buchstabF_on_zero_three (1 : ℝ) (s := 2) (by norm_num) (by norm_num)
  rw [hF2] at h
  rw [intervalIntegral.integral_comp_sub_right (fun t => buchstabf 1 t) (d := (1 : ℝ))] at h
  have hsub : (2 : ℝ) - 1 = 1 := by norm_num
  rw [hsub] at h
  linarith [h]

/-- `F₁ = 1/t` on `(0,3]`. -/
theorem buchstabF_one_eq_inv {t : ℝ} (ht0 : 0 < t) (ht3 : t ≤ 3) :
    buchstabF 1 t = t⁻¹ := by
  rw [buchstabF_on_zero_three (1 : ℝ) ht0 ht3, one_div]

/-- `∫_1^3 F₁ = log 3`. -/
theorem integral_buchstabF_one_one_three :
    (∫ t in (1 : ℝ)..3, buchstabF 1 t) = Real.log 3 := by
  have hcongr : (∫ t in (1 : ℝ)..3, buchstabF 1 t) = ∫ t in (1 : ℝ)..3, t⁻¹ := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact buchstabF_one_eq_inv (by linarith [ht.1]) (by linarith [ht.2])
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) 3, HasDerivAt Real.log t⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact Real.hasDerivAt_log (ne_of_gt (by linarith [ht.1]))
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume 1 3 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_id.inv₀ ?_
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [id]
    exact ne_of_gt (by linarith [ht.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- `∫_1^2 f₁ = 0` (since `f₁ = 0` on `(0,2]`). -/
theorem integral_buchstabf_one_one_two :
    (∫ t in (1 : ℝ)..2, buchstabf 1 t) = 0 := by
  have hcongr : (∫ t in (1 : ℝ)..2, buchstabf 1 t) = ∫ t in (1 : ℝ)..2, (0 : ℝ) := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact buchstabf_le_two (1 : ℝ) (by linarith [ht.2])
  rw [hcongr, intervalIntegral.integral_zero]

/-- `∫_2^3 f₁ = J(3)`. -/
theorem integral_buchstabf_one_two_three :
    (∫ t in (2 : ℝ)..3, buchstabf 1 t) = Jint 3 := by
  refine intervalIntegral.integral_congr ?_
  intro t ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  rw [buchstabf_eq_on_2_4 (1 : ℝ) (by linarith [ht.1]) (by linarith [ht.2]), one_mul]

/-- `∫_3^4 f₁ = J(4) - J(3)`. -/
theorem integral_buchstabf_one_three_four :
    (∫ t in (3 : ℝ)..4, buchstabf 1 t) = Jint 4 - Jint 3 := by
  have h34 : (∫ t in (3 : ℝ)..4, buchstabf 1 t) = ∫ t in (3 : ℝ)..4, Real.log (t - 1) / t := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [buchstabf_eq_on_2_4 (1 : ℝ) (by linarith [ht.1]) (by linarith [ht.2]), one_mul]
  have hInt : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ => Real.log (t - 1) / t) MeasureTheory.volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    refine (Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const) ?_).div
      continuousOn_id ?_
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Pi.sub_apply, id]
      linarith [ht.1]
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      exact ne_of_gt (by linarith [ht.1])
  rw [h34, Jint, Jint]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hInt 2 3 (by norm_num) (by norm_num)) (hInt 3 4 (by norm_num) (by norm_num))]
  ring

/-- `7 F₁(7) = 1 + J(4) + ∫_4^6 f₁`. -/
theorem buchstabF_one_seven_eq :
    7 * buchstabF 1 7 = 1 + Jint 4 + ∫ t in (4 : ℝ)..6, buchstabf 1 t := by
  have h := buchstabF_one_mul_eq_integral (s := 7) (by norm_num)
  have h12 := integral_buchstabf_one_one_two
  have h23 := integral_buchstabf_one_two_three
  have h34 := integral_buchstabf_one_three_four
  have hsplit1 : (∫ t in (2 : ℝ)..6, buchstabf 1 t)
      = (∫ t in (2 : ℝ)..4, buchstabf 1 t) + ∫ t in (4 : ℝ)..6, buchstabf 1 t := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabf_one_intervalIntegrable (by norm_num) (by norm_num))
      (buchstabf_one_intervalIntegrable (by norm_num) (by norm_num))]
  have hsplit2 : (∫ t in (2 : ℝ)..4, buchstabf 1 t)
      = (∫ t in (2 : ℝ)..3, buchstabf 1 t) + ∫ t in (3 : ℝ)..4, buchstabf 1 t := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabf_one_intervalIntegrable (by norm_num) (by norm_num))
      (buchstabf_one_intervalIntegrable (by norm_num) (by norm_num))]
  have hsplit0 : (∫ t in (1 : ℝ)..6, buchstabf 1 t)
      = (∫ t in (1 : ℝ)..2, buchstabf 1 t) + ∫ t in (2 : ℝ)..6, buchstabf 1 t := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabf_one_intervalIntegrable (by norm_num) (by norm_num))
      (buchstabf_one_intervalIntegrable (by norm_num) (by norm_num))]
  rw [h, show (7 : ℝ) - 1 = 6 by norm_num, hsplit0, h12, hsplit1, hsplit2, h23, h34]
  ring

end Li2026
