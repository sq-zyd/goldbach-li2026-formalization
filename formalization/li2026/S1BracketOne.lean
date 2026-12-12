import Conjectures.Goldbach.Li2026.S1PaperExpr

/-!
# Li 2026, equation (17): the `c = 1` form of the bracket

The paper's bracket is
`S1paperBracket = (2/e^γ) * (T0 - T1 + T2 - T3)`, where the four terms are built from
`BuchstabSwitching.buchstabF cBuchstab` and `BuchstabSwitching.buchstabf cBuchstab` with
`cBuchstab = 2 * e^γ` (`Bjs/Sieve/BuchstabFunctions/BJSWeight.lean:25`).

Since `buchstabF c s = c * buchstabF 1 s` and `buchstabf c s = c * buchstabf 1 s`
(`DelayEquation.lean:596` and `:599`), the factor `cBuchstab = 2 e^γ` factors out of every
term of (17), and it cancels *exactly* against the prefactor `2/e^γ`:

`S1paperBracket = (2/e^γ) * cBuchstab * (T0₁ - T1₁ + T2₁ - T3₁) = 4 * S1bracket1`.

No bound (not even the positivity) of `γ` is needed for this; only `exp_ne_zero`. Everything
below is therefore stated for the `c = 1` functions, and the numerics only have to produce

`(12902021/1000000)/4 = 322550525/100000000 ≤ S1bracket1`.

Paper reference: `papers/li2026-src/main.tex:373-375` (equation (17)); the numeric input is
`main.tex:383-385`.
-/

namespace Li2026

open scoped intervalIntegral

/-- First term of (17) in the `c = 1` normalization: `500 * f₁(500 * θ_{1/500})`. -/
noncomputable def S1T0one : ℝ := 500 * BuchstabSwitching.buchstabf 1 (500 * thetaL21)

/-- Second term of (17) in the `c = 1` normalization, without the minus sign. -/
noncomputable def S1T1one : ℝ :=
  500 * ∫ t in (1 / 500 : ℝ)..(1 / 11.49 : ℝ),
    BuchstabSwitching.buchstabF 1 (500 * (theta3 t (1 / 500) (1 / 500) - t)) / t

/-- Third term of (17) in the `c = 1` normalization. -/
noncomputable def S1T2one : ℝ :=
  500 * ∫ t₁ in (1 / 500 : ℝ)..(1 / 11.49 : ℝ),
    ∫ t₂ in (1 / 500 : ℝ)..t₁,
      BuchstabSwitching.buchstabf 1 (500 * (theta3 t₁ t₂ (1 / 500) - t₁ - t₂)) / (t₁ * t₂)

/-- Fourth term of (17) in the `c = 1` normalization, without the minus sign. -/
noncomputable def S1T3one : ℝ :=
  ∫ t₁ in (1 / 500 : ℝ)..(1 / 11.49 : ℝ),
    ∫ t₂ in (1 / 500 : ℝ)..t₁,
      ∫ t₃ in (1 / 500 : ℝ)..t₂,
        BuchstabSwitching.buchstabF 1 ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) /
          (t₁ * t₂ * t₃ ^ 2)

/-- The bracket of (17) in the `c = 1` normalization: `T0₁ - T1₁ + T2₁ - T3₁`.  This is the
quantity that the rational envelope certifies (`main.tex:383-385`). -/
noncomputable def S1bracket1 : ℝ := S1T0one - S1T1one + S1T2one - S1T3one

/-- `cBuchstab` is `2 e^γ` (definitional unfolding). -/
theorem cBuchstab_eq_two_exp_gamma :
    BuchstabSwitching.cBuchstab = 2 * Real.exp Real.eulerMascheroniConstant := rfl

/-- The first term factors: `T0 = cBuchstab * T0₁`. -/
theorem S1paperT0_eq : S1paperT0 = BuchstabSwitching.cBuchstab * S1T0one := by
  unfold S1paperT0 S1T0one
  unfold buchstabfi
  rw [BuchstabSwitching.buchstabf_smul]
  ring

/-- The second term factors: `T1 = cBuchstab * T1₁`. -/
theorem S1paperT1_eq : S1paperT1 = BuchstabSwitching.cBuchstab * S1T1one := by
  unfold S1paperT1 S1T1one
  have hfun :
      (fun t : ℝ =>
          BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab
              (500 * (theta3 t (1 / 500) (1 / 500) - t)) / t)
        = fun t : ℝ =>
          BuchstabSwitching.cBuchstab *
            (BuchstabSwitching.buchstabF 1 (500 * (theta3 t (1 / 500) (1 / 500) - t)) / t) := by
    funext t
    rw [BuchstabSwitching.buchstabF_smul]
    ring
  unfold buchstabFI
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

/-- The third term factors: `T2 = cBuchstab * T2₁`. -/
theorem S1paperT2_eq : S1paperT2 = BuchstabSwitching.cBuchstab * S1T2one := by
  unfold S1paperT2 S1T2one
  have hinner : ∀ t₁ : ℝ,
      (∫ t₂ in (1 / 500 : ℝ)..t₁,
          BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab
              (500 * (theta3 t₁ t₂ (1 / 500) - t₁ - t₂)) / (t₁ * t₂))
        = BuchstabSwitching.cBuchstab *
          ∫ t₂ in (1 / 500 : ℝ)..t₁,
            BuchstabSwitching.buchstabf 1 (500 * (theta3 t₁ t₂ (1 / 500) - t₁ - t₂)) /
              (t₁ * t₂) := by
    intro t₁
    have hfun :
        (fun t₂ : ℝ =>
            BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab
                (500 * (theta3 t₁ t₂ (1 / 500) - t₁ - t₂)) / (t₁ * t₂))
          = fun t₂ : ℝ =>
            BuchstabSwitching.cBuchstab *
              (BuchstabSwitching.buchstabf 1 (500 * (theta3 t₁ t₂ (1 / 500) - t₁ - t₂)) /
                (t₁ * t₂)) := by
      funext t₂
      rw [BuchstabSwitching.buchstabf_smul]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have houter :
      (fun t₁ : ℝ =>
          ∫ t₂ in (1 / 500 : ℝ)..t₁,
            BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab
                (500 * (theta3 t₁ t₂ (1 / 500) - t₁ - t₂)) / (t₁ * t₂))
        = fun t₁ : ℝ =>
          BuchstabSwitching.cBuchstab *
            ∫ t₂ in (1 / 500 : ℝ)..t₁,
              BuchstabSwitching.buchstabf 1 (500 * (theta3 t₁ t₂ (1 / 500) - t₁ - t₂)) /
                (t₁ * t₂) := by
    funext t₁
    exact hinner t₁
  unfold buchstabfi
  rw [houter, intervalIntegral.integral_const_mul]
  ring

/-- The fourth term factors: `T3 = cBuchstab * T3₁`. -/
theorem S1paperT3_eq : S1paperT3 = BuchstabSwitching.cBuchstab * S1T3one := by
  unfold S1paperT3 S1T3one
  -- pull the constant out of the innermost integral first
  have hinner3 : ∀ t₁ t₂ : ℝ,
      (∫ t₃ in (1 / 500 : ℝ)..t₂,
          BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab
              ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) / (t₁ * t₂ * t₃ ^ 2))
        = BuchstabSwitching.cBuchstab *
          ∫ t₃ in (1 / 500 : ℝ)..t₂,
            BuchstabSwitching.buchstabF 1 ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) /
              (t₁ * t₂ * t₃ ^ 2) := by
    intro t₁ t₂
    have hfun :
        (fun t₃ : ℝ =>
            BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab
                ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) / (t₁ * t₂ * t₃ ^ 2))
          = fun t₃ : ℝ =>
            BuchstabSwitching.cBuchstab *
              (BuchstabSwitching.buchstabF 1 ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) /
                (t₁ * t₂ * t₃ ^ 2)) := by
      funext t₃
      rw [BuchstabSwitching.buchstabF_smul]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hmid2 : ∀ t₁ : ℝ,
      (∫ t₂ in (1 / 500 : ℝ)..t₁,
          ∫ t₃ in (1 / 500 : ℝ)..t₂,
            BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab
                ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) / (t₁ * t₂ * t₃ ^ 2))
        = BuchstabSwitching.cBuchstab *
          ∫ t₂ in (1 / 500 : ℝ)..t₁,
            ∫ t₃ in (1 / 500 : ℝ)..t₂,
              BuchstabSwitching.buchstabF 1 ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) /
                (t₁ * t₂ * t₃ ^ 2) := by
    intro t₁
    have hfun :
        (fun t₂ : ℝ =>
            ∫ t₃ in (1 / 500 : ℝ)..t₂,
              BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab
                  ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) / (t₁ * t₂ * t₃ ^ 2))
          = fun t₂ : ℝ =>
            BuchstabSwitching.cBuchstab *
              ∫ t₃ in (1 / 500 : ℝ)..t₂,
                BuchstabSwitching.buchstabF 1 ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) /
                  (t₁ * t₂ * t₃ ^ 2) := by
      funext t₂
      exact hinner3 t₁ t₂
    rw [hfun, intervalIntegral.integral_const_mul]
  have houter :
      (fun t₁ : ℝ =>
          ∫ t₂ in (1 / 500 : ℝ)..t₁,
            ∫ t₃ in (1 / 500 : ℝ)..t₂,
              BuchstabSwitching.buchstabF BuchstabSwitching.cBuchstab
                  ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) / (t₁ * t₂ * t₃ ^ 2))
        = fun t₁ : ℝ =>
          BuchstabSwitching.cBuchstab *
            ∫ t₂ in (1 / 500 : ℝ)..t₁,
              ∫ t₃ in (1 / 500 : ℝ)..t₂,
                BuchstabSwitching.buchstabF 1 ((theta3 t₁ t₂ t₃ - t₁ - t₂ - t₃) / t₃) /
                  (t₁ * t₂ * t₃ ^ 2) := by
    funext t₁
    exact hmid2 t₁
  unfold buchstabFI
  rw [houter, intervalIntegral.integral_const_mul]

/-- The four-term combination of (17) factors as `cBuchstab * S1bracket1`. -/
theorem S1paperBracket_terms_eq :
    S1paperT0 - S1paperT1 + S1paperT2 - S1paperT3
      = BuchstabSwitching.cBuchstab * S1bracket1 := by
  rw [S1paperT0_eq, S1paperT1_eq, S1paperT2_eq, S1paperT3_eq]
  unfold S1bracket1
  ring

/-- **Step 0 of the numeric input**: the `γ`-dependent prefactor cancels exactly, and the paper's
bracket is four times the `c = 1` bracket.  No decimal bound on `γ` is involved. -/
theorem S1paperBracket_eq_four_mul : S1paperBracket = 4 * S1bracket1 := by
  unfold S1paperBracket
  rw [S1paperBracket_terms_eq]
  have hcoef :
      (2 / Real.exp Real.eulerMascheroniConstant) *
          (2 * Real.exp Real.eulerMascheroniConstant) = 4 := by
    field_simp
    norm_num
  calc
    (2 / Real.exp Real.eulerMascheroniConstant) *
          (BuchstabSwitching.cBuchstab * S1bracket1)
        = ((2 / Real.exp Real.eulerMascheroniConstant) *
            (2 * Real.exp Real.eulerMascheroniConstant)) * S1bracket1 := by
          rw [cBuchstab_eq_two_exp_gamma]
          ring
    _ = 4 * S1bracket1 := by rw [hcoef]

/-- The numeric target transported to the `c = 1` normalization: `main.tex:385` says
`12.902021`, and `12902021/4000000 = 322550525/100000000`. -/
theorem S1paperBracket_ge_iff :
    (12902021 / 1000000 : ℝ) ≤ S1paperBracket ↔
      (322550525 / 100000000 : ℝ) ≤ S1bracket1 := by
  rw [S1paperBracket_eq_four_mul]
  constructor <;> intro h <;> linarith

end Li2026
