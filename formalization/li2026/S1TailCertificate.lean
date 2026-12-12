import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.Monotonicity
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.BuchstabFunctions.BJSWeight
import Conjectures.Goldbach.Li2026.S1BaseCert

/-!
# S₁, `T₃`: the far-tail decay certificate

This file starts the machine-checked replacement of the numeric input of Li 2026,
*On Chen's theorem, Goldbach's conjecture and almost prime twins II*,
`papers/li2026-src/main.tex:373-375`, equation (17), in particular the third term

```
T3 = ∫∫∫ F(ϑ₁(t₁,t₂,t₃) - t₁-t₂-t₃)/t₃) / (t₁ t₂ t₃²) ,
     over 1/500 ≤ t₃ ≤ t₂ ≤ t₁ ≤ 1/11.49
```

with `F = buchstabF cBuchstab`, `cBuchstab = 2e^γ` (`BJSWeight.lean:25`).  Writing
`F₁ = buchstabF 1`, `f₁ = buchstabf 1`, `δ = 1/(2e^γ)`, one has `F = 2e^γ F₁`,
`F(u) → 1`, `f(u) → 1` as `u → ∞`, and the decay needed for the *far* part of `T₃`
(`u := (ϑ₁ - Σt)/t₃ ≥ 12`) is controlled by the difference

```
Δ₁(s) = F₁(s) - f₁(s)  (  = buchstabDiff 1 s  )
```

which is what this file bounds.  Plan of the three steps, all in `c = 1` units
(so no `γ` enters): `Δ` is antitone (`buchstabDiff_antitoneOn_one`), it satisfies the
renewal inequality `(s-1)Δ(s) ≤ Δ(s-1)` (`buchstabDiff_mul_le_previous`, from the
self-averaging identity `buchstabDiff_self_integral` of `Monotonicity.lean`), hence by
induction `Δ(12) ≤ Δ(4)/(4·5···11) ≤ 1.83·10^{-9}`, where the anchor `Δ(4) ≤ 0.0121523`
is machine-checked from the closed form `f₁(4) = log 3/4` (`DelayEquation.lean:438`)
and the certified `F₁(4) ∈ [2868051,2868053]/10⁷` (`S1BaseCert.lean:613`).

The two closing lemmas turn this into the pointwise bound for `F - 1` that the far
part of `T₃` consumes: one conditional on the certified anchor `F(12) ≤ 1 + 6.5·10^{-9}`,
one from `Δ` directly (the only remaining input there is `f₁(u) ≤ δ`, i.e. `f ≤ 1` in
`cBuchstab` units — the JR-type bound `jr1965f_le_one` of `RoughFifthMass`, which is not
available in this build).  Both are stated as explicit hypotheses, never as `sorry`.
-/

namespace Li2026

open BuchstabSwitching

/-! ## 1.  `Δ` is antitone on `[1, ∞)` -/

theorem buchstabDiff_antitoneOn_one {c : ℝ} (hc : 0 < c) :
    AntitoneOn (buchstabDiff c) (Set.Ici 1) := by
  intro a ha b hb hab
  have hF : buchstabF c b ≤ buchstabF c a :=
    buchstabF_antitoneOn_one hc ha hb hab
  have hf : buchstabf c a ≤ buchstabf c b :=
    buchstabf_monotoneOn_zero (c := c) hc (Set.mem_Ici.mpr (zero_le_one.trans ha)) (Set.mem_Ici.mpr (zero_le_one.trans hb)) hab
  simp only [buchstabDiff]
  linarith

/-! ## 2.  The renewal step (s-1)Δ(s) ≤ Δ(s-1) -/

theorem buchstabDiff_mul_le_previous {c : ℝ} (hc : 0 < c) {s : ℝ} (hs : 3 ≤ s) :
    (s - 1) * buchstabDiff c s ≤ buchstabDiff c (s - 1) := by
  have hs2 : (2 : ℝ) ≤ s := by linarith
  have hs10 : (1 : ℝ) ≤ s - 1 := by linarith
  have hanti := buchstabDiff_antitoneOn_one hc
  have hself := buchstabDiff_self_integral c hs2
  have hcont : ContinuousOn (fun t : ℝ => t * buchstabDiff c t) (Set.Ioi 0) :=
    continuousOn_id.mul ((buchstabF_continuousOn c).sub (buchstabf_continuousOn c))
  have huicc : Set.uIcc (s - 1) s ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact Set.mem_Ioi.mpr (by linarith [hx.1])
  have hi : IntervalIntegrable (fun t : ℝ => t * buchstabDiff c t) MeasureTheory.volume
      (s - 1) s := (hcont.mono huicc).intervalIntegrable
  have hle : ∫ t in (s - 1)..s, t * buchstabDiff c t
      ≤ ∫ t in (s - 1)..s, s * buchstabDiff c (s - 1) := by
    refine intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const ?_
    intro t ht
    have ht0 : (1 : ℝ) ≤ t := le_trans hs10 ht.1
    have hΔ : buchstabDiff c t ≤ buchstabDiff c (s - 1) := hanti hs10 ht0 ht.1
    have hΔ0 : 0 ≤ buchstabDiff c t := by
      have hlt := buchstabf_lt_buchstabF hc (by linarith : (0 : ℝ) < t)
      simp only [buchstabDiff]
      linarith
    have h1 : t * buchstabDiff c t ≤ s * buchstabDiff c t :=
      mul_le_mul_of_nonneg_right ht.2 hΔ0
    have h2 : s * buchstabDiff c t ≤ s * buchstabDiff c (s - 1) :=
      mul_le_mul_of_nonneg_left hΔ (by linarith)
    linarith
  have hconst : ∫ t in (s - 1)..s, s * buchstabDiff c (s - 1)
      = s * buchstabDiff c (s - 1) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [hconst] at hle
  have hmain : (s - 1) * (s * buchstabDiff c s) ≤ s * buchstabDiff c (s - 1) := by
    linarith [hself, hle]
  have hs0 : (0 : ℝ) < s := by linarith
  have hkey : s * ((s - 1) * buchstabDiff c s) ≤ s * buchstabDiff c (s - 1) := by
    nlinarith [hmain]
  exact (mul_le_mul_iff_of_pos_left hs0).mp hkey

/-! ## 3.  The anchor `Δ(4) ≤ 0.0121523` -/

theorem log_three_bounds :
    (109861228 : ℝ) / 10 ^ 8 ≤ Real.log 3 ∧ Real.log 3 ≤ (109861230 : ℝ) / 10 ^ 8 := by
  have h2 := log_two_bounds
  have hh := log_three_halves_bounds
  have hmul : Real.log (2 * ((3 : ℝ) / 2)) = Real.log 2 + Real.log ((3 : ℝ) / 2) :=
    Real.log_mul (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * ((3 : ℝ) / 2) = 3 by norm_num] at hmul
  constructor <;> linarith [hmul, h2.1, h2.2, hh.1, hh.2]

theorem buchstabDiff_one_four_le : buchstabDiff 1 4 ≤ (121523 : ℝ) / 10 ^ 7 := by
  have hF := buchstabF_one_four_bounds.2
  have hlog := log_three_bounds.1
  have hf4 : buchstabf 1 4 = Real.log 3 / 4 := by
    rw [buchstabf_eq_on_2_4 1 (by norm_num) (by norm_num)]
    norm_num
  simp only [buchstabDiff, hf4]
  linarith [hF, hlog]

/-! ## 4.  The factorial table `Δ(12) ≤ 1.827·10^{-9}` -/

theorem buchstabDiff_one_twelve_le : buchstabDiff 1 12 ≤ (1827 : ℝ) / 10 ^ 12 := by
  have step : ∀ s : ℝ, 3 ≤ s → (s - 1) * buchstabDiff 1 s ≤ buchstabDiff 1 (s - 1) :=
    fun s hs => buchstabDiff_mul_le_previous (c := 1) zero_lt_one hs
  have h5 : 4 * buchstabDiff 1 5 ≤ buchstabDiff 1 4 := by
    have h := step 5 (by norm_num)
    rw [show (5 : ℝ) - 1 = 4 from by norm_num] at h
    exact h
  have h6 : 5 * buchstabDiff 1 6 ≤ buchstabDiff 1 5 := by
    have h := step 6 (by norm_num)
    rw [show (6 : ℝ) - 1 = 5 from by norm_num] at h
    exact h
  have h7 : 6 * buchstabDiff 1 7 ≤ buchstabDiff 1 6 := by
    have h := step 7 (by norm_num)
    rw [show (7 : ℝ) - 1 = 6 from by norm_num] at h
    exact h
  have h8 : 7 * buchstabDiff 1 8 ≤ buchstabDiff 1 7 := by
    have h := step 8 (by norm_num)
    rw [show (8 : ℝ) - 1 = 7 from by norm_num] at h
    exact h
  have h9 : 8 * buchstabDiff 1 9 ≤ buchstabDiff 1 8 := by
    have h := step 9 (by norm_num)
    rw [show (9 : ℝ) - 1 = 8 from by norm_num] at h
    exact h
  have h10 : 9 * buchstabDiff 1 10 ≤ buchstabDiff 1 9 := by
    have h := step 10 (by norm_num)
    rw [show (10 : ℝ) - 1 = 9 from by norm_num] at h
    exact h
  have h11 : 10 * buchstabDiff 1 11 ≤ buchstabDiff 1 10 := by
    have h := step 11 (by norm_num)
    rw [show (11 : ℝ) - 1 = 10 from by norm_num] at h
    exact h
  have h12 : 11 * buchstabDiff 1 12 ≤ buchstabDiff 1 11 := by
    have h := step 12 (by norm_num)
    rw [show (12 : ℝ) - 1 = 11 from by norm_num] at h
    exact h
  have h4 := buchstabDiff_one_four_le
  have h4' : buchstabDiff 1 4 ≤ (121523 : ℝ) / 10 ^ 7 := h4
  have h5' : buchstabDiff 1 5 ≤ (121523 : ℝ) / 10 ^ 7 / 4 := by linarith [h4', h5]
  have h6' : buchstabDiff 1 6 ≤ (121523 : ℝ) / 10 ^ 7 / 20 := by linarith [h5', h6]
  have h7' : buchstabDiff 1 7 ≤ (121523 : ℝ) / 10 ^ 7 / 120 := by linarith [h6', h7]
  have h8' : buchstabDiff 1 8 ≤ (121523 : ℝ) / 10 ^ 7 / 840 := by linarith [h7', h8]
  have h9' : buchstabDiff 1 9 ≤ (121523 : ℝ) / 10 ^ 7 / 6720 := by linarith [h8', h9]
  have h10' : buchstabDiff 1 10 ≤ (121523 : ℝ) / 10 ^ 7 / 60480 := by linarith [h9', h10]
  have h11' : buchstabDiff 1 11 ≤ (121523 : ℝ) / 10 ^ 7 / 604800 := by linarith [h10', h11]
  have h12' : buchstabDiff 1 12 ≤ (121523 : ℝ) / 10 ^ 7 / 6652800 := by linarith [h11', h12]
  linarith [h12']

/-! ## 5.  From `Δ` to `F - 1` on the far range `u ≥ 12`

Far part of `T₃`: `T₃` splits at `u = 12` into the near part (`u < 12`, handled by the
Padé/Picard chain of `S1NearChain`) and the far part, where `u ≥ 12` and therefore, by
`buchstabDiff_one_twelve_le`, `Δ₁(u) ≤ 1.827·10^{-9}`.  The closing step is
`F - 1 = 2e^γ (F₁ - δ) ≤ 2e^γ (F₁ - f₁)`, which needs `f₁(u) ≤ δ = 1/(2e^γ)`
(the JR-type `f ≤ 1`), carried as an explicit hypothesis below.  Alternatively, the
anchor `F(12) ≤ 1 + 6.5·10^{-9}` gives the same bound by monotonicity alone.
-/

theorem buchstabF_cBuchstab_sub_one_le_of_anchor {u : ℝ} (hu : 12 ≤ u)
    (h12 : buchstabF cBuchstab 12 ≤ 1 + (651 : ℝ) / 10 ^ 11) :
    buchstabF cBuchstab u - 1 ≤ (651 : ℝ) / 10 ^ 11 := by
  have hanti := buchstabF_antitoneOn cBuchstab_pos
  have hu0 : (0 : ℝ) < u := by linarith
  have h : buchstabF cBuchstab u ≤ buchstabF cBuchstab 12 :=
    hanti (by norm_num : (0 : ℝ) < 12) hu0 hu
  linarith

theorem buchstabF_cBuchstab_sub_one_le_diff {u : ℝ}
    (hf : buchstabf 1 u ≤ 1 / (2 * Real.exp Real.eulerMascheroniConstant)) :
    buchstabF cBuchstab u - 1
      ≤ 2 * Real.exp Real.eulerMascheroniConstant * buchstabDiff 1 u := by
  have he : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  have h2 : 2 * Real.exp Real.eulerMascheroniConstant * buchstabf 1 u ≤ 1 := by
    have hmul : 0 < 2 * Real.exp Real.eulerMascheroniConstant := by positivity
    calc 2 * Real.exp Real.eulerMascheroniConstant * buchstabf 1 u
        ≤ 2 * Real.exp Real.eulerMascheroniConstant
            * (1 / (2 * Real.exp Real.eulerMascheroniConstant)) :=
          mul_le_mul_of_nonneg_left hf hmul.le
      _ = 1 := by field_simp
  have hF : buchstabF cBuchstab u
      = 2 * Real.exp Real.eulerMascheroniConstant * buchstabF 1 u := by
    rw [show cBuchstab = 2 * Real.exp Real.eulerMascheroniConstant from rfl, buchstabF_smul]
  have hD : buchstabDiff 1 u = buchstabF 1 u - buchstabf 1 u := rfl
  rw [hF, hD]
  linarith

end Li2026
