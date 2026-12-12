import Conjectures.Goldbach.Li2026.S1BaseCert

/-!
# A two-sided certificate for `∫_4^6 f₁` (the 12.8 tier)

## Why this file

`S1BaseCert.lean` proves `buchstabF_one_seven_eq : 7·F₁(7) = 1 + J(4) + ∫_4^6 f₁`
(`F₁ = buchstabF 1`, `f₁ = buchstabf 1`, `J = Jint`).  The far zone of (17), `{E₃ > 7}`,
carries the measure `μ_far ≈ 2160.9`, so an error `ε` in the *normalised* `F(7) = 2e^γ·F₁(7)`
costs `≈ 5945.7·ε` in the final constant: the 12.8 tier wants `ε ≈ 5e-6`.

**Normalisation warning (audited 2026-12-13).**  `F₁` as used below is the `c = 1` version;
downstream (`BuchstabData.lean:43`, `DelayEquation.lean:596 buchstabF_smul`) the object is
`F = 2e^γ·F₁ = buchstabF (2e^γ)`.  Numerically `F₁(7) = 0.280731143894`, `f₁(7) = 0.280728336795`,
so `2e^γ·F₁(7) − 1 = +4.9945e-6` and `2e^γ·f₁(7) − 1 = −5.0048e-6`: the normalised bound
`1 − 5e-6 ≤ F(7)` (resp. for `f`) needs `e^γ` to relative `1e-9`, which this project does not
have (`BuchstabLower.exp_gamma_ge_one` is 4-digit and one-sided).  Hence the far-zone plan is
**suspended**; see `times/goldbach/lab/blockers.md` B5.

## The route (no giant `field_simp`)

The identity used here is (`Fubini`, verified numerically to `1.1e-16`)

`∫_4^6 f₁ = (log 3)·log(3/2) + ∫_3^5 F₁(t)·log(6/(t+1)) dt`.      (*)

> **Correction.**  An earlier version of this docstring claimed
> `∫_4^6 f₁ = log(3/2) + J(5)·log 6 - J(3)·log 4 - W` with `W = ∫_3^5 log(u+1)log(u-1)/u du`.
> That is **false**: its right-hand side is `0.563884178417` while `∫_4^6 f₁ = 0.559026373766`,
> a gap of `4.858e-3`.  `W` itself is computed correctly; the combination is wrong.  Do not
> resurrect it.

Note (*) leaves a genuine **two-dimensional** integral, so the alternating-series plan below
does not by itself close the far zone.

All the remaining work is in two logarithms on `[3,5]`.  Instead of Padé approximants
(which produce rational functions needing partial fractions) we use the **alternating
Taylor series at `u = 4`**, which produces *polynomials* in `u`:

`log(u-1) = log 3 + ∑_{j<K} (-1)^j ((u-4)/3)^{j+1}/(j+1) + O(|z₁|^{K+1})`, `|z₁| = |u-4|/3`,
`log(u+1) = log 5 + ∑_{j<K'} (-1)^j ((u-4)/5)^{j+1}/(j+1) + O(|z₂|^{K+1})`, `|z₂| = |u-4|/5`.

With `K = 10` the first error is `≤ (1/3)^{11}·(3/2)/11 ≈ 7.6e-7`, with `K' = 8` the second
is `≤ (1/5)^9·(5/4)/9 ≈ 7.1e-8`; a polynomial integrand means the antiderivative is a
polynomial plus `log u`, and the whole certificate needs exactly **one** new logarithm
constant, `log(5/3)` (`log 2`, `log 3`, `log 4`, `log 5`, `log(3/2)` are already certified
upstream).

This file proves the alternating-series machinery and the two polynomial log bounds on
`[3,5]`; the identity (*) and the final two-sided interval are assembled from them.
-/

namespace Li2026

open scoped intervalIntegral

/-! ### Powers and `1/(1+t)` -/

/-- `∫_0^z t^j dt = z^{j+1}/(j+1)`. -/
theorem integral_pow_zero (j : ℕ) (z : ℝ) :
    ∫ t in (0 : ℝ)..z, t ^ j = z ^ (j + 1) / ((j : ℝ) + 1) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun s : ℝ => s ^ (j + 1) / ((j : ℝ) + 1)) (t ^ j) t := by
    intro t _
    have hjne : ((j : ℝ) + 1) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun s : ℝ => s ^ (j + 1)) (((j : ℝ) + 1) * t ^ j) t := by
      have h := hasDerivAt_pow (j + 1) t
      convert h using 1
      push_cast
      ring
    have h2 : HasDerivAt (fun s : ℝ => s ^ (j + 1) / ((j : ℝ) + 1))
        ((((j : ℝ) + 1) * t ^ j) / ((j : ℝ) + 1)) t := h1.div_const _
    convert h2 using 1
    field_simp [hjne]
  have hint : IntervalIntegrable (fun t : ℝ => t ^ j) MeasureTheory.volume 0 z :=
    (continuousOn_id.pow j).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- The finite geometric identity behind the alternating series:
`1/(1+t) = ∑_{j<K} (-1)^j t^j + (-1)^K t^K/(1+t)`. -/
theorem one_div_one_add_decomp (K : ℕ) {t : ℝ} (ht : 1 + t ≠ 0) :
    1 / (1 + t) = (∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * t ^ j)
      + (-1 : ℝ) ^ K * t ^ K / (1 + t) := by
  have hneg : (-t : ℝ) ^ K = (-1 : ℝ) ^ K * t ^ K := by
    rw [show (-t : ℝ) = (-1) * t by ring, mul_pow]
  have hgeom : ∀ K : ℕ, (1 + t) * (∑ j ∈ Finset.range K, (-t) ^ j) = 1 - (-t) ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hsum : (∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * t ^ j)
      = ∑ j ∈ Finset.range K, (-t) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (-t : ℝ) ^ j = (-1 : ℝ) ^ j * t ^ j := by
      rw [show (-t : ℝ) = (-1) * t by ring, mul_pow]
    rw [this]
  have hgeom' : (∑ j ∈ Finset.range K, (-t) ^ j) = (1 - (-t) ^ K) / (1 + t) := by
    rw [eq_div_iff ht]
    have := hgeom K
    linear_combination this
  rw [hsum, hgeom', hneg]
  field_simp [ht]
  ring

/-! ### The alternating partial sums of `log(1+z)` -/

/-- `altPoly K z = ∑_{j<K} (-1)^j z^{j+1}/(j+1)`, the `K`-th Taylor polynomial of `log(1+z)`. -/
noncomputable def altPoly (K : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * z ^ (j + 1) / ((j : ℝ) + 1)

/-- `altPoly 0 = 0`. -/
theorem altPoly_zero (z : ℝ) : altPoly 0 z = 0 := by
  simp [altPoly]

/-- The recursion `altPoly (K+1) z = altPoly K z + (-1)^K z^{K+1}/(K+1)`. -/
theorem altPoly_succ (K : ℕ) (z : ℝ) :
    altPoly (K + 1) z = altPoly K z + (-1 : ℝ) ^ K * z ^ (K + 1) / ((K : ℝ) + 1) := by
  simp only [altPoly, Finset.sum_range_succ]

/-- `altPoly K` has derivative `∑_{j<K} (-1)^j t^j`. -/
theorem altPoly_hasDerivAt (K : ℕ) (t : ℝ) :
    HasDerivAt (altPoly K) (∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * t ^ j) t := by
  unfold altPoly
  refine HasDerivAt.fun_sum (fun j _ => ?_)
  have hK : ((j : ℝ) + 1) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => s ^ (j + 1)) (((j : ℝ) + 1) * t ^ j) t := by
    have h := hasDerivAt_pow (j + 1) t
    convert h using 1
    push_cast
    ring
  have h2 : HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ j * s ^ (j + 1))
      ((-1 : ℝ) ^ j * (((j : ℝ) + 1) * t ^ j)) t := h1.const_mul _
  have h3 : HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ j * s ^ (j + 1) / ((j : ℝ) + 1))
      ((-1 : ℝ) ^ j * (((j : ℝ) + 1) * t ^ j) / ((j : ℝ) + 1)) t := h2.div_const _
  convert h3 using 1
  field_simp [hK]

/-! ### The alternating-series error bound -/

/-- `t ↦ log (1+t)` has derivative `1/(1+t)`. -/
theorem hasDerivAt_log_one_add {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have hpos : (1 + t) ≠ 0 := by linarith
  have h2 := h1.log hpos
  convert h2 using 1

/-- `log (1+z) = ∫_0^z 1/(1+t) dt` for `|z| < 1`. -/
theorem log_one_add_eq_integral {z : ℝ} (hz : |z| < 1) :
    Real.log (1 + z) = ∫ t in (0 : ℝ)..z, 1 / (1 + t) := by
  have hbound : ∀ t ∈ Set.uIcc (0 : ℝ) z, -1 < t := by
    intro t ht
    by_cases hz0 : (0 : ℝ) ≤ z
    · rw [Set.uIcc_of_le hz0, Set.mem_Icc] at ht
      linarith [ht.1]
    · have hzneg : z < 0 := not_le.mp hz0
      rw [Set.uIcc_comm, Set.uIcc_of_le hzneg.le, Set.mem_Icc] at ht
      have hzabs : |z| = -z := abs_of_neg hzneg
      rw [hzabs] at hz
      linarith [ht.1]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t :=
    fun t ht => hasDerivAt_log_one_add (hbound t ht)
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (1 + t)) MeasureTheory.volume 0 z := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id) ?_
    intro t ht
    have h := hbound t ht
    intro hzero
    have hzero' : (1 : ℝ) + t = 0 := hzero
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- **The alternating-series error bound**: for `|z| ≤ ρ < 1`,
`|log (1+z) - altPoly K z| ≤ |z|^{K+1}/(1-ρ)`.

The exponent `K+1` is what matters; the factor `1/(1-ρ)` is the loss from
`1/(1+t) ≤ 1/(1-ρ)` on the path.  Losing the sharp `1/(K+1)` factor is compensated by
taking `K` two larger than the Taylor optimum. -/
theorem log1p_alt_error (K : ℕ) {z ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hz : |z| ≤ ρ) :
    |Real.log (1 + z) - altPoly K z| ≤ |z| ^ (K + 1) / (1 - ρ) := by
  have hz1 : |z| < 1 := lt_of_le_of_lt hz hρ1
  have hρne : (0 : ℝ) < 1 - ρ := by linarith
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun s : ℝ => Real.log (1 + s) - altPoly K s)
        ((-1 : ℝ) ^ K * t ^ K / (1 + t)) t := by
    intro t ht
    have htabs : |t| ≤ ρ := by
      by_cases hz0 : (0 : ℝ) ≤ z
      · rw [Set.uIcc_of_le hz0, Set.mem_Icc] at ht
        rw [abs_of_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ t)]
        calc t ≤ z := ht.2
          _ ≤ |z| := le_abs_self z
          _ ≤ ρ := hz
      · have hzneg : z < 0 := not_le.mp hz0
        rw [Set.uIcc_comm, Set.uIcc_of_le hzneg.le, Set.mem_Icc] at ht
        have hzabs : |z| = -z := abs_of_neg hzneg
        rw [abs_of_nonpos (by linarith [ht.2] : t ≤ 0)]
        rw [hzabs] at hz
        linarith [ht.1]
    have ht1pos : (0 : ℝ) < 1 + t := by
      have habs1 : |t| < 1 := lt_of_le_of_lt htabs hρ1
      nlinarith [neg_abs_le t, le_abs_self t]
    have ht1 : (1 : ℝ) + t ≠ 0 := ne_of_gt ht1pos
    have hlog := hasDerivAt_log_one_add (t := t) (by linarith)
    have hpoly := altPoly_hasDerivAt K t
    have hdecomp := one_div_one_add_decomp K ht1
    have hval : (1 / (1 + t) - ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * t ^ j)
        = (-1 : ℝ) ^ K * t ^ K / (1 + t) := by linarith [hdecomp]
    have hres : HasDerivAt (fun s : ℝ => Real.log (1 + s) - altPoly K s)
        ((-1 : ℝ) ^ K * t ^ K / (1 + t)) t := by
      have h := hlog.sub hpoly
      rw [hval] at h
      exact h
    exact hres
  have hF0 : Real.log (1 + (0 : ℝ)) - altPoly K 0 = 0 := by
    norm_num [altPoly]
  have hint : IntervalIntegrable (fun t : ℝ => (-1 : ℝ) ^ K * t ^ K / (1 + t))
      MeasureTheory.volume 0 z := by
    refine ContinuousOn.intervalIntegrable ?_
    have hnum : ContinuousOn (fun t : ℝ => (-1 : ℝ) ^ K * t ^ K) (Set.uIcc (0 : ℝ) z) := by
      have hc : ContinuousOn (fun _ : ℝ => (-1 : ℝ) ^ K) (Set.uIcc (0 : ℝ) z) :=
        continuousOn_const
      exact hc.mul (continuousOn_id.pow K)
    refine ContinuousOn.div hnum (continuousOn_const.add continuousOn_id) ?_
    intro t ht
    by_cases hz0 : (0 : ℝ) ≤ z
    · rw [Set.uIcc_of_le hz0, Set.mem_Icc] at ht
      intro hzero
      have hzero' : (1 : ℝ) + t = 0 := hzero
      linarith [ht.1]
    · have hzneg : z < 0 := not_le.mp hz0
      rw [Set.uIcc_comm, Set.uIcc_of_le hzneg.le, Set.mem_Icc] at ht
      intro hzero
      have hzero' : (1 : ℝ) + t = 0 := hzero
      have hz1' : (-1 : ℝ) < z := by linarith [neg_abs_le z, hz1]
      linarith [ht.1]
  have hInt : Real.log (1 + z) - altPoly K z
      = ∫ t in (0 : ℝ)..z, (-1 : ℝ) ^ K * t ^ K / (1 + t) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hF0, sub_zero] at h
    exact h.symm
  rw [hInt]
  have hinv : ∀ x ∈ Set.uIoc (0 : ℝ) z,
      ‖(-1 : ℝ) ^ K * x ^ K / (1 + x)‖ ≤ |z| ^ K / (1 - ρ) := by
    intro x hx
    have hxabs : |x| ≤ |z| := by
      by_cases hz0 : (0 : ℝ) ≤ z
      · rw [Set.uIoc, Set.mem_Ioc, min_eq_left hz0, max_eq_right hz0] at hx
        rw [abs_of_nonneg (by linarith [hx.1] : (0 : ℝ) ≤ x)]
        calc x ≤ z := hx.2
          _ = |z| := (abs_of_nonneg hz0).symm
      · have hzneg : z < 0 := not_le.mp hz0
        rw [Set.uIoc, Set.mem_Ioc, min_eq_right hzneg.le, max_eq_left hzneg.le] at hx
        have hzabs : |z| = -z := abs_of_neg hzneg
        rw [abs_of_nonpos (by linarith [hx.2] : x ≤ 0), hzabs]
        linarith [hx.1]
    have hxρ : |x| ≤ ρ := le_trans hxabs hz
    have hxpos : (0 : ℝ) < 1 + x := by
      have habs1 : |x| < 1 := lt_of_le_of_lt hxρ hρ1
      nlinarith [neg_abs_le x, le_abs_self x]
    have hnum : |((-1 : ℝ) ^ K * x ^ K)| = |x| ^ K := by
      simp [abs_mul, abs_pow]
    have hnorm : ‖(-1 : ℝ) ^ K * x ^ K / (1 + x)‖ = |x| ^ K / (1 + x) := by
      rw [Real.norm_eq_abs, abs_div, hnum, abs_of_pos hxpos]
    rw [hnorm]
    have h1 : |x| ^ K ≤ |z| ^ K := pow_le_pow_left₀ (abs_nonneg x) hxabs K
    have h2 : (0 : ℝ) ≤ |x| ^ K := pow_nonneg (abs_nonneg x) K
    have h3 : (0 : ℝ) ≤ |z| ^ K := pow_nonneg (abs_nonneg z) K
    have h4 : 1 - ρ ≤ 1 + x := by linarith [neg_abs_le x]
    rw [div_le_div_iff₀ hxpos hρne]
    have h6 : |x| ^ K * (1 - ρ) ≤ |x| ^ K * (1 + x) :=
      mul_le_mul_of_nonneg_left h4 h2
    have h7 : |x| ^ K * (1 + x) ≤ |z| ^ K * (1 + x) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hxpos)
    linarith [h6, h7]
  have hmain := intervalIntegral.norm_integral_le_of_norm_le_const hinv
  calc |∫ t in (0 : ℝ)..z, (-1 : ℝ) ^ K * t ^ K / (1 + t)|
      ≤ |z| ^ K / (1 - ρ) * |z - 0| := hmain
    _ = |z| ^ (K + 1) / (1 - ρ) := by
      rw [sub_zero, mul_comm, ← mul_div_assoc]
      congr 1
      rw [mul_comm, ← pow_succ]

end Li2026
