import Conjectures.Goldbach.Li2026.S1FarCert

set_option maxHeartbeats 1000000

open scoped intervalIntegral

namespace Li2026

/-!
## `W`-certificate: reusable pieces, and the `A` integral

This file is the first half of the decomposition
`∫_4^6 f₁ = log 3 * log(3/2) + A + B` (the derivation of the identity lives in
`S1FarCert.lean`).  It is frozen at the `A` half; **everything built on `Ipow`/`Rm` is
route-independent** and is meant to be reused by `B` and by any later certificate of the
same shape.

### Reusable pieces

* `noncomputable def Ipow (m : ℕ) : ℝ := ∫ t in (3:ℝ)..5, (t-4)^m / t` — the common gadget.
  * `Ipow_zero : Ipow 0 = Real.log (5/3)`.
  * `Ipow_succ (m) : Ipow (m+1) = (1 - (-1)^(m+1))/((m:ℝ)+1) - 4 * Ipow m`
    (from `(t-4)^(m+1) = (t-4)^m*(t-4)` and integration by parts; uses
    `integral_pow_neg_one_one`).
  * `Ipow_eq (m) : Ipow m = Rm m + (-4)^m * Real.log (5/3)`.
  * `intervalIntegrable_Ipow_term (m) : IntervalIntegrable (fun t => (t-4)^m/t) volume 3 5`,
    `intervalIntegrable_pow_shift (m)` (the same with `t^m` in place of `(t-4)^m/t`).
  * Dependencies: only `integral_pow_neg_one_one` / `integral_pow_zero` /
    `intervalIntegrable_pow_self` (`∫_(-1)^1 s^j` and `∫_a^b s^j`), all proved here.
    No `Buchstab`/`padlog` input.  Scope: any finite rational combination
    `∑ c_j * Ipow (j+1)`, which is what a truncated power series of `log(1+z)`,
    `z = (t-4)/5`, produces on `t ∈ [3,5]`.

* `Rm : ℕ → ℝ` — the rational part of `Ipow`, same recurrence, `Rm 0 = 0`.
  Finite sums of `Rm` are evaluated by `norm_num [Finset.sum_range_succ, Rm]`.

* `Aint := ∫_3^5 log(6/(t+1))/t` and `Asint := ∫_3^5 log(1+(t-4)/5)/t`
  (deliberately **not** named `Jint`: `S1BaseCert.Jint` is the unrelated `∫_2^w log(u-1)/u`).
  `Acoef j = (-1)^j/((j:ℝ)+1) * (1/5)^(j+1)`, `Jval = ∑_{j<12} Acoef j * Ipow (j+1)`,
  `Cerr = (5/4)*(1/5)^13`.  Chain: `Aint_split : Aint = log(6/5)*log(5/3) - Asint`,
  `Asint_error : |Asint - Jval| ≤ 2/3 * Cerr`, `Jval_eq` (exact rationals),
  then `Aint_bounds : |Aint - 1053729432/10000000000| ≤ 1/100000000`
  (true value `0.105372943212942...`).  `log(5/3)`/`log(6/5)` come from
  `S1BaseCert.padlog_lower_pos/upper_pos` at `n = 12`, to 1e-9.

### The `J_eq_series` shape (planned for the `B` half, not yet in this file)

Per review, the derivative identity must be the *main* theorem and the series only a
corollary, so that an endpoint/q convergence issue can never block the certificate:

  `HasDerivAt (fun t => Jint t) (Real.log (t-1)/t) t`   for `1 < t`

where `Jint t = ∫_2^t log(u-1)/u du` (`S1BaseCert.Jint`), together with the pointwise
alternating expansion of `log(u-1)` about `u = 4` and `S1BaseCert.log1p_alt_error`-style
truncation.  `J(5)` then follows as `J(4) + ∫_4^5`, and `B` becomes another rational
combination of `Ipow` (34 terms: `J(3)`, `J(4)` and the `(t-4)^j`-expansion of
`J(t-1)*log(6/(t+1))*t`).
-/

theorem intervalIntegrable_pow_self (j : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => s ^ j) MeasureTheory.volume a b :=
  ((continuousOn_id.pow j).mono (Set.subset_univ _)).intervalIntegrable

theorem integral_pow_neg_one_zero (j : ℕ) :
    (∫ s in (-1 : ℝ)..0, s ^ j) = -((-1 : ℝ) ^ (j + 1) / ((j : ℝ) + 1)) := by
  rw [intervalIntegral.integral_symm (0 : ℝ) (-1 : ℝ), integral_pow_zero j (-1 : ℝ)]

theorem integral_pow_neg_one_one (j : ℕ) :
    (∫ s in (-1 : ℝ)..1, s ^ j) = (1 - (-1 : ℝ) ^ (j + 1)) / ((j : ℝ) + 1) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_pow_self j (-1) 0) (intervalIntegrable_pow_self j 0 1)]
  rw [integral_pow_neg_one_zero j, integral_pow_zero j (1 : ℝ)]
  have h1 : (1 : ℝ) ^ (j + 1) = 1 := one_pow _
  rw [h1]
  field_simp
  ring

/-- `Ipow m = ∫_3^5 (t-4)^m / t dt`. -/
noncomputable def Ipow (m : ℕ) : ℝ := ∫ t in (3 : ℝ)..5, (t - 4) ^ m / t

theorem intervalIntegrable_Ipow_term (m : ℕ) :
    IntervalIntegrable (fun t : ℝ => (t - 4) ^ m / t) MeasureTheory.volume 3 5 := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ((continuousOn_id.sub continuousOn_const).pow m).div continuousOn_id ?_
  intro t ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  show t ≠ 0
  linarith [ht.1]

theorem intervalIntegrable_pow_shift (m : ℕ) :
    IntervalIntegrable (fun t : ℝ => (t - 4) ^ m) MeasureTheory.volume 3 5 :=
  ((continuousOn_id.sub continuousOn_const).pow m).intervalIntegrable

/-- `∫_3^5 dt/t = log(5/3)`. -/
theorem Ipow_zero : Ipow 0 = Real.log (5 / 3) := by
  have hcongr : Ipow 0 = ∫ t in (3 : ℝ)..5, t⁻¹ := by
    refine intervalIntegral.integral_congr ?_
    intro t _
    show (t - 4) ^ 0 / t = t⁻¹
    rw [pow_zero, one_div]
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (3 : ℝ) 5, HasDerivAt Real.log t⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact Real.hasDerivAt_log (ne_of_gt (by linarith [ht.1]))
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume 3 5 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_id.inv₀ ?_
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    show t ≠ 0
    exact ne_of_gt (by linarith [ht.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    Real.log_div (by norm_num) (by norm_num)]

/-- The one-step recurrence for `Ipow`. -/
theorem Ipow_succ (m : ℕ) :
    Ipow (m + 1) = (1 - (-1 : ℝ) ^ (m + 1)) / ((m : ℝ) + 1) - 4 * Ipow m := by
  have hcongr : Ipow (m + 1) = ∫ t in (3 : ℝ)..5, ((t - 4) ^ m - 4 * ((t - 4) ^ m / t)) := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    show (t - 4) ^ (m + 1) / t = (t - 4) ^ m - 4 * ((t - 4) ^ m / t)
    field_simp
    ring
  rw [hcongr,
    intervalIntegral.integral_sub (intervalIntegrable_pow_shift m)
      ((intervalIntegrable_Ipow_term m).const_mul 4),
    intervalIntegral.integral_const_mul]
  have hpow : (∫ t in (3 : ℝ)..5, (t - 4) ^ m) = (1 - (-1 : ℝ) ^ (m + 1)) / ((m : ℝ) + 1) := by
    rw [intervalIntegral.integral_comp_sub_right (fun s : ℝ => s ^ m) (4 : ℝ)]
    have h34 : (3 : ℝ) - 4 = -1 := by norm_num
    have h54 : (5 : ℝ) - 4 = 1 := by norm_num
    rw [h34, h54]
    exact integral_pow_neg_one_one m
  rw [hpow]
  simp only [Ipow]

/-- The rational part of `Ipow m`, by the same recurrence. -/
noncomputable def Rm : ℕ → ℝ
  | 0 => 0
  | (m + 1) => (1 - (-1 : ℝ) ^ (m + 1)) / ((m : ℝ) + 1) - 4 * Rm m

theorem Ipow_eq (m : ℕ) : Ipow m = Rm m + (-4 : ℝ) ^ m * Real.log (5 / 3) := by
  induction m with
  | zero => simp [Ipow_zero, Rm]
  | succ m ih =>
    rw [Ipow_succ, ih]
    simp only [Rm]
    ring

/-! ### Chunk 2: the `A` integral

`A = ∫_3^5 log(6/(t+1))/t dt = log(6/5)·log(5/3) - ∫_3^5 log(1+(t-4)/5)/t dt`,
the second integral being evaluated by the alternating series of `log(1+z)`
at `z = (t-4)/5` (`|z| ≤ 1/5`). -/

/-- `log(5/3)` to 1e-9. -/
theorem log_five_thirds_bounds :
    (5108256236 / 10000000000 : ℝ) ≤ Real.log (5 / 3) ∧
      Real.log (5 / 3) ≤ 5108256239 / 10000000000 := by
  have hlo := padlog_lower_pos 12 (v := (5 : ℝ) / 3) (by norm_num)
  have hhi := padlog_upper_pos 12 (v := (5 : ℝ) / 3) (by norm_num)
  have hz : ((5 : ℝ) / 3 - 1) / ((5 : ℝ) / 3 + 1) = 1 / 4 := by norm_num
  rw [hz] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor <;> linarith

/-- `log(6/5)` to 1e-9. -/
theorem log_six_fifths_bounds :
    (1823215567 / 10000000000 : ℝ) ≤ Real.log (6 / 5) ∧
      Real.log (6 / 5) ≤ 1823215569 / 10000000000 := by
  have hlo := padlog_lower_pos 12 (v := (6 : ℝ) / 5) (by norm_num)
  have hhi := padlog_upper_pos 12 (v := (6 : ℝ) / 5) (by norm_num)
  have hz : ((6 : ℝ) / 5 - 1) / ((6 : ℝ) / 5 + 1) = 1 / 11 := by norm_num
  rw [hz] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor <;> linarith

/-- `A = ∫_3^5 log(6/(t+1))/t dt`. -/
noncomputable def Aint : ℝ := ∫ t in (3 : ℝ)..5, Real.log (6 / (t + 1)) / t

/-- `J = ∫_3^5 log(1+(t-4)/5)/t dt`, the series-evaluated part of `A`. -/
noncomputable def Asint : ℝ := ∫ t in (3 : ℝ)..5, Real.log (1 + (t - 4) / 5) / t

/-- Coefficients of the alternating series, times the scale `5^-(j+1)`. -/
noncomputable def Acoef (j : ℕ) : ℝ := (-1 : ℝ) ^ j / ((j : ℝ) + 1) * (1 / 5) ^ (j + 1)

/-- The truncated series value of `J`. -/
noncomputable def Jval : ℝ := ∑ j ∈ Finset.range 12, Acoef j * Ipow (j + 1)

/-- Pointwise truncation budget of the series. -/
noncomputable def Cerr : ℝ := (5 / 4) * (1 / 5) ^ 13

theorem log_six_div_eq {t : ℝ} (ht : 0 < t + 1) :
    Real.log (6 / (t + 1)) = Real.log (6 / 5) - Real.log (1 + (t - 4) / 5) := by
  have h45 : (1 : ℝ) + (t - 4) / 5 = (t + 1) / 5 := by
    field_simp
    ring
  rw [h45, Real.log_div (by norm_num : (6 : ℝ) ≠ 0) (ne_of_gt ht),
    Real.log_div (by norm_num : (6 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0),
    Real.log_div (ne_of_gt ht) (by norm_num : (5 : ℝ) ≠ 0)]
  ring

theorem continuousOn_inv_three_five : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc 3 5) := by
  refine continuousOn_id.inv₀ ?_
  intro t ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  show t ≠ 0
  exact ne_of_gt (by linarith [ht.1])

theorem integral_inv_three_five : (∫ t in (3 : ℝ)..5, t⁻¹) = Real.log (5 / 3) := by
  have hderiv : ∀ t ∈ Set.uIcc (3 : ℝ) 5, HasDerivAt Real.log t⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact Real.hasDerivAt_log (ne_of_gt (by linarith [ht.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuousOn_inv_three_five.intervalIntegrable),
    Real.log_div (by norm_num) (by norm_num)]

theorem continuousOn_log1p_div_five :
    ContinuousOn (fun t : ℝ => Real.log (1 + (t - 4) / 5)) (Set.uIcc 3 5) := by
  refine Real.continuousOn_log.comp ?_ ?_
  · exact continuousOn_const.add ((continuousOn_id.sub continuousOn_const).div_const (5 : ℝ))
  · intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    linarith [hx.1, hx.2]

theorem continuousOn_log1p_div_five_div_self :
    ContinuousOn (fun t : ℝ => Real.log (1 + (t - 4) / 5) / t) (Set.uIcc 3 5) := by
  refine ContinuousOn.div continuousOn_log1p_div_five continuousOn_id ?_
  intro t ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  show t ≠ 0
  exact ne_of_gt (by linarith [ht.1])

theorem continuousOn_log_six_div_self :
    ContinuousOn (fun t : ℝ => Real.log (6 / (t + 1)) / t) (Set.uIcc 3 5) := by
  refine ContinuousOn.div ?_ continuousOn_id ?_
  · refine Real.continuousOn_log.comp ?_ ?_
    · exact continuousOn_const.div (continuousOn_id.add continuousOn_const) (by
        intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx
        show x + 1 ≠ 0
        linarith [hx.1])
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact div_ne_zero (by norm_num) (by linarith [hx.1])
  · intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    show t ≠ 0
    exact ne_of_gt (by linarith [ht.1])

theorem Aint_split : Aint = Real.log (6 / 5) * Real.log (5 / 3) - Asint := by
  have hpt : ∀ t ∈ Set.uIcc (3 : ℝ) 5,
      Real.log (6 / (t + 1)) / t
        = Real.log (6 / 5) * t⁻¹ - Real.log (1 + (t - 4) / 5) / t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [log_six_div_eq (by linarith [ht.1])]
    field_simp
  have hcongr : Aint = ∫ t in (3 : ℝ)..5,
      (Real.log (6 / 5) * t⁻¹ - Real.log (1 + (t - 4) / 5) / t) := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    exact hpt t ht
  rw [hcongr]
  have hfun : (fun t : ℝ => Real.log (6 / 5) * t⁻¹ - Real.log (1 + (t - 4) / 5) / t)
      = ((fun _ : ℝ => Real.log (6 / 5)) * (fun t : ℝ => t⁻¹))
        - (fun t : ℝ => Real.log (1 + (t - 4) / 5) / t) := rfl
  rw [hfun]
  change (∫ x in (3 : ℝ)..5, Real.log (6 / 5) * x⁻¹ - Real.log (1 + (x - 4) / 5) / x)
      = Real.log (6 / 5) * Real.log (5 / 3) - Asint
  have hsub : (∫ x in (3 : ℝ)..5, Real.log (6 / 5) * x⁻¹ - Real.log (1 + (x - 4) / 5) / x)
      = (∫ x in (3 : ℝ)..5, Real.log (6 / 5) * x⁻¹)
        - ∫ x in (3 : ℝ)..5, Real.log (1 + (x - 4) / 5) / x := by
    simpa only [Pi.mul_apply, Pi.sub_apply] using intervalIntegral.integral_sub
      ((continuousOn_const.mul continuousOn_inv_three_five).intervalIntegrable)
      continuousOn_log1p_div_five_div_self.intervalIntegrable
  rw [hsub, intervalIntegral.integral_const_mul, integral_inv_three_five]
  rfl

theorem altPoly_div_five_eq {t : ℝ} (ht : t ≠ 0) :
    altPoly 12 ((t - 4) / 5) / t
      = ∑ j ∈ Finset.range 12, Acoef j * ((t - 4) ^ (j + 1) / t) := by
  unfold altPoly Acoef
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [div_pow]
  have h5 : ((5 : ℝ)) ^ (j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hj : ((j : ℝ) + 1) ≠ 0 := by
    have h0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  field_simp
  have h5j : (5 : ℝ) ^ (j + 1) * (1 / 5 : ℝ) ^ (j + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [mul_assoc, h5j, mul_one]

theorem Jval_eq :
    Jval = 469699922345411 / 586241455078125
      - (269419031404 / 169189453125) * Real.log (5 / 3) := by
  unfold Jval Acoef
  simp only [Ipow_eq, mul_add]
  rw [Finset.sum_add_distrib]
  norm_num [Finset.sum_range_succ, Rm]
  ring_nf

theorem Jval_eq_integral :
    Jval = ∫ t in (3 : ℝ)..5, altPoly 12 ((t - 4) / 5) / t := by
  unfold Jval
  rw [show (∑ j ∈ Finset.range 12, Acoef j * Ipow (j + 1))
      = ∑ j ∈ Finset.range 12,
          ∫ t in (3 : ℝ)..5, Acoef j * ((t - 4) ^ (j + 1) / t) from by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [intervalIntegral.integral_const_mul]
    rfl]
  rw [← intervalIntegral.integral_finsetSum
    (fun i _ => (intervalIntegrable_Ipow_term (i + 1)).const_mul (Acoef i))]
  refine intervalIntegral.integral_congr ?_
  intro t ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  exact (altPoly_div_five_eq (ne_of_gt (by linarith [ht.1]))).symm

theorem continuousOn_altPoly_div_self :
    ContinuousOn (fun t : ℝ => altPoly 12 ((t - 4) / 5) / t) (Set.uIcc 3 5) := by
  have hcont : Continuous (altPoly 12) :=
    continuous_iff_continuousAt.2 (fun x => (altPoly_hasDerivAt 12 x).continuousAt)
  refine ContinuousOn.div ((hcont.comp ?_).continuousOn) continuousOn_id ?_
  · exact (continuous_id.sub continuous_const).div_const (5 : ℝ)
  · intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    show t ≠ 0
    exact ne_of_gt (by linarith [ht.1])

theorem Asint_error : |Asint - Jval| ≤ 2 / 3 * Cerr := by
  have hsplit : Asint - Jval
      = ∫ t in (3 : ℝ)..5,
          (Real.log (1 + (t - 4) / 5) - altPoly 12 ((t - 4) / 5)) / t := by
    have hA : Asint = ∫ t in (3 : ℝ)..5, Real.log (1 + (t - 4) / 5) / t := rfl
    rw [hA, Jval_eq_integral, ← intervalIntegral.integral_sub
      continuousOn_log1p_div_five_div_self.intervalIntegrable
      continuousOn_altPoly_div_self.intervalIntegrable]
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    field_simp
  rw [hsplit]
  have hC : (0 : ℝ) ≤ Cerr := by
    rw [Cerr]
    positivity
  have hbound : ∀ x ∈ Set.uIoc (3 : ℝ) 5,
      ‖(Real.log (1 + (x - 4) / 5) - altPoly 12 ((x - 4) / 5)) / x‖ ≤ Cerr / 3 := by
    intro x hx
    simp only [Set.uIoc, min_eq_left (by norm_num : (3:ℝ) ≤ 5),
      max_eq_right (by norm_num : (3:ℝ) ≤ 5)] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx3 : 3 ≤ x := le_of_lt hx.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hx0]
    have hlog : |Real.log (1 + (x - 4) / 5) - altPoly 12 ((x - 4) / 5)| ≤ Cerr := by
      have hz : |(x - 4) / 5| ≤ 1 / 5 := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2]
      have herr := log1p_alt_error 12 (ρ := 1 / 5) (by norm_num) (by norm_num) hz
      refine le_trans herr ?_
      calc |(x - 4) / 5| ^ 13 / (1 - 1 / 5) ≤ (1 / 5 : ℝ) ^ 13 / (1 - 1 / 5) := by
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            exact pow_le_pow_left₀ (abs_nonneg _) hz 13
        _ = Cerr := by
            rw [Cerr]
            norm_num
    calc |Real.log (1 + (x - 4) / 5) - altPoly 12 ((x - 4) / 5)| / x
        ≤ Cerr / x := by
          refine div_le_div_of_nonneg_right hlog (le_of_lt hx0)
      _ ≤ Cerr / 3 := by
          have hinv : x⁻¹ ≤ (3 : ℝ)⁻¹ := by
            have h := one_div_le_one_div_of_le (a := (3 : ℝ)) (b := x) (by norm_num) hx3
            simpa only [one_div] using h
          calc Cerr / x = Cerr * x⁻¹ := by rw [div_eq_mul_inv]
            _ ≤ Cerr * (3 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv hC
            _ = Cerr / 3 := by rw [div_eq_mul_inv]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => (Real.log (1 + (t - 4) / 5) - altPoly 12 ((t - 4) / 5)) / t)
    (a := (3 : ℝ)) (b := 5) (C := Cerr / 3) hbound
  rw [Real.norm_eq_abs] at h
  calc |∫ t in (3 : ℝ)..5,
        (Real.log (1 + (t - 4) / 5) - altPoly 12 ((t - 4) / 5)) / t| ≤ Cerr / 3 * |5 - 3| := h
    _ = 2 / 3 * Cerr := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 - 3)]
        ring

/-- Triangle inequality for four terms. -/
theorem abs_four_add_le (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le a b
  have h2 := abs_add_le (a + b) c
  have h3 := abs_add_le (a + b + c) d
  linarith

/-- **The `A` certificate.**  `A = 0.105372943212942...` to absolute error `1e-8`. -/
theorem Aint_bounds : |Aint - 1053729432 / 10000000000| ≤ 1 / 100000000 := by
  have ha := log_six_fifths_bounds
  have hL := log_five_thirds_bounds
  have hJ := Asint_error
  have hCerr : (2 : ℝ) / 3 * Cerr ≤ 1 / 1000000000 := by
    rw [Cerr]
    norm_num
  have hdecomp : Real.log (6 / 5) * Real.log (5 / 3)
        - 469699922345411 / 586241455078125
        + (269419031404 / 169189453125) * Real.log (5 / 3)
        - 1053729432 / 10000000000
      = (Real.log (6 / 5) - 1823215568 / 10000000000) * Real.log (5 / 3)
        + (1823215568 / 10000000000) * (Real.log (5 / 3) - 5108256237 / 10000000000)
        + (269419031404 / 169189453125) * (Real.log (5 / 3) - 5108256237 / 10000000000)
        + ((1823215568 / 10000000000) * (5108256237 / 10000000000)
            - 469699922345411 / 586241455078125
            + (269419031404 / 169189453125) * (5108256237 / 10000000000)
            - 1053729432 / 10000000000) := by
    ring
  have hsplit : Aint - 1053729432 / 10000000000
      = (Real.log (6 / 5) * Real.log (5 / 3)
          - 469699922345411 / 586241455078125
          + (269419031404 / 169189453125) * Real.log (5 / 3)
          - 1053729432 / 10000000000) - (Asint - Jval) := by
    rw [Aint_split, Jval_eq]
    ring
  have hE : |Real.log (6 / 5) * Real.log (5 / 3)
        - 469699922345411 / 586241455078125
        + (269419031404 / 169189453125) * Real.log (5 / 3)
        - 1053729432 / 10000000000| ≤ 5 / 1000000000 := by
    rw [hdecomp]
    set X1 : ℝ := (Real.log (6 / 5) - 1823215568 / 10000000000) * Real.log (5 / 3) with hX1
    set X2 : ℝ := (1823215568 / 10000000000) * (Real.log (5 / 3) - 5108256237 / 10000000000)
      with hX2
    set X3 : ℝ := (269419031404 / 169189453125) * (Real.log (5 / 3) - 5108256237 / 10000000000)
      with hX3
    set X4 : ℝ := (1823215568 / 10000000000) * (5108256237 / 10000000000)
            - 469699922345411 / 586241455078125
            + (269419031404 / 169189453125) * (5108256237 / 10000000000)
            - 1053729432 / 10000000000 with hX4
    have ha' : |Real.log (6 / 5) - 1823215568 / 10000000000| ≤ 1 / 10000000000 := by
      rw [abs_le]
      constructor <;> linarith [ha.1, ha.2]
    have hL' : |Real.log (5 / 3) - 5108256237 / 10000000000| ≤ 2 / 10000000000 := by
      rw [abs_le]
      constructor <;> linarith [hL.1, hL.2]
    have hLabs : |Real.log (5 / 3)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hL.1, hL.2]
    have t1 : |X1| ≤ 1 / 10000000000 := by
      rw [hX1, abs_mul]
      exact le_trans (mul_le_mul ha' hLabs (abs_nonneg _) (by norm_num)) (by norm_num)
    have t2 : |X2| ≤ 2 / 10000000000 := by
      rw [hX2, abs_mul]
      have h1 : |(1823215568 / 10000000000 : ℝ)| ≤ 1 := by
        rw [abs_le]
        norm_num
      exact le_trans (mul_le_mul h1 hL' (abs_nonneg _) (by norm_num)) (by norm_num)
    have t3 : |X3| ≤ 4 / 10000000000 := by
      rw [hX3, abs_mul]
      have h1 : |(269419031404 / 169189453125 : ℝ)| ≤ 2 := by
        rw [abs_le]
        norm_num
      exact le_trans (mul_le_mul h1 hL' (abs_nonneg _) (by norm_num)) (by norm_num)
    have t4 : |X4| ≤ 4 / 1000000000 := by
      rw [hX4, abs_le]
      constructor <;> norm_num
    calc |X1 + X2 + X3 + X4| ≤ |X1| + |X2| + |X3| + |X4| := abs_four_add_le _ _ _ _
      _ ≤ 5 / 1000000000 := by linarith
  rw [hsplit]
  have htri : |(Real.log (6 / 5) * Real.log (5 / 3)
          - 469699922345411 / 586241455078125
          + (269419031404 / 169189453125) * Real.log (5 / 3)
          - 1053729432 / 10000000000) - (Asint - Jval)|
      ≤ |Real.log (6 / 5) * Real.log (5 / 3)
          - 469699922345411 / 586241455078125
          + (269419031404 / 169189453125) * Real.log (5 / 3)
          - 1053729432 / 10000000000| + |Asint - Jval| := by
    have h := abs_add_le (Real.log (6 / 5) * Real.log (5 / 3)
          - 469699922345411 / 586241455078125
          + (269419031404 / 169189453125) * Real.log (5 / 3)
          - 1053729432 / 10000000000) (-(Asint - Jval))
    rw [abs_neg] at h
    exact h
  linarith

end Li2026
