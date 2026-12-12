import Conjectures.Goldbach.Li2026.Buchstab
import Conjectures.Goldbach.Li2026.HhTable

/-!
# Li 2026, equation (16): the numeric bound for `S₃` as an expression

`main.tex:399-405` bounds `S₃` (the double-sieve term of §4) by

`(1+o(1)) · (2/e^γ) · ∫_{1/11.49}^{25/128} min( A(t), inf_{k∈[11.49,500]} B_k(t) ) dt
   · C(N) N / (log N)^2`,

where `A` is the `k = 11.49` branch, `B_k` the general branch (each an `F`/`f`/`H`/`h`
expression with inner integrals over `t₂, t₃`), and `C(N) = ∏_{l|N, l>2} (l-1)/(l-2)`
(the constant `C₂` is absorbed into the numerical factor).  In this file the right-hand
side is coded as a definition, `S3bound`, with

* the **linear-sieve pair** `F`, `f` taken from a parameter `IwaniecSieveData`
  (`Buchstab.lean`),
* the **double-sieve pair** `H`, `h` taken from `HhTable.lean` (piecewise tables over
  `[2.0, 4.9]`, `main.tex:411-477`),
* the **distribution-level input** `ϑ₁` taken from a parameter `LichtmanInput`
  (`l21`, `main.tex:167`; `ϑ_{1/500} = 19101/32000`).

Nothing here asserts any analytic estimate: both structures are **parameters**, and
`(1+o(1))` is dropped (it is the `o(1)` of the estimate, not a factor).  Two facts are
*not* provided by this file and are recorded in `lab/blockers.md` as B3/B4:

* `S3of N ≤ S3bound N D L` — the Buchstab expansion (15) together with Iwaniec's linear
  sieve and the double sieve (research-level);
* `S3bound N D L ≤ 10.436523 · (C(N) N / (log N)^2)` — a strict 2D/3D numerical
  integration (interval arithmetic + monotonicity; the paper says "by numerical
  calculations").
-/

namespace Li2026

open scoped intervalIntegral

/-- The distribution-level information from `l21` (`main.tex:167`) that enters (16):
`ϑ₁(a, b, c)` for `a < b ≤ c`, and the value `ϑ_{1/500} = 19101/32000`.  This is a
**parameter**, never an axiom. -/
structure LichtmanInput where
  theta1 : ℝ → ℝ → ℝ → ℝ
  theta500 : ℝ
  htheta500 : theta500 = 19101 / 32000

/-- `C(N) = ∏_{l | N, l > 2} (l - 1)/(l - 2)` (`main.tex:182`); the constant `C₂` is
absorbed in the numerical factor of (16). -/
noncomputable def chenC (N : ℕ) : ℝ :=
  ∏ l ∈ N.primeFactors.filter (fun l => 2 < l), ((l : ℝ) - 1) / ((l : ℝ) - 2)

/-- First branch of the `min` in (16) (`main.tex:400-401`), i.e. `k = 11.49`. -/
noncomputable def branch1 (D : IwaniecSieveData) (L : LichtmanInput) (t : ℝ) : ℝ :=
  11.49 * D.F (11.49 * (L.theta1 t (1 / 11.49) (1 / 11.49) - t)) / t
    - 22.98 * Real.exp Real.eulerMascheroniConstant
        * H (11.49 * (1 / 2 - t)) / (11.49 * (1 / 2 - t) * t)

/-- Second branch of the `min` in (16) (`main.tex:401-404`), one value of `k`. -/
noncomputable def branch2 (D : IwaniecSieveData) (L : LichtmanInput) (k t : ℝ) : ℝ :=
  k * D.F (k * (L.theta1 t (1 / k) (1 / k) - t)) / t
    - 2 * k * Real.exp Real.eulerMascheroniConstant
        * H (k * (1 / 2 - t)) / (k * (1 / 2 - t) * t)
    - k * (∫ t₂ in (1 / k)..(1 / 11.49),
        D.f (k * (L.theta1 t t₂ (1 / k) - t - t₂)) / (t * t₂))
    - 2 * k * Real.exp Real.eulerMascheroniConstant
        * (∫ t₂ in (1 / k)..(1 / 11.49),
            h (k * (1 / 2 - t - t₂)) / ((k * (1 / 2 - t - t₂)) * t * t₂))
    + (∫ t₂ in (1 / k)..(1 / 11.49),
        ∫ t₃ in (1 / k)..t₂,
          D.F ((L.theta1 t t₂ t₃ - t - t₂ - t₃) / t₃) / (t * t₂ * t₃ ^ 2))

/-- The integrand of (16): the minimum of the `k = 11.49` branch and the infimum over
`k ∈ [11.49, 500]` (`main.tex:400-404`, "we take a minimum").

Note on the `k` range: the `sInf` shape follows the paper verbatim, but numerically the
infimum over all of `[11.49, 500]` is *not* what the paper uses (`branch2` decreases in
`k`, the infimum sits at `k = 500` and is large negative).  See
`times/goldbach/lab/weakchen-encoding-map.md` §7-bis: numerically `k` must be restricted
to the range around `12.3` actually used by the paper (there `(2/e^γ)∫min ≈ 10.465`
against the paper's `10.436523`). -/
noncomputable def s3integrand (D : IwaniecSieveData) (L : LichtmanInput) (t : ℝ) : ℝ :=
  min (branch1 D L t) (sInf ((fun k => branch2 D L k t) '' Set.Icc (11.49 : ℝ) 500))

/-- The inner integral of (16), `t = t₁ ∈ (1/11.49, 25/128)` (`main.tex:400`). -/
noncomputable def s3main (D : IwaniecSieveData) (L : LichtmanInput) : ℝ :=
  ∫ t in (1 / 11.49 : ℝ)..(25 / 128 : ℝ), s3integrand D L t

/-- **(16)** (`main.tex:399-405`), with the `(1+o(1))` dropped. -/
noncomputable def S3bound (N : ℕ) (D : IwaniecSieveData) (L : LichtmanInput) : ℝ :=
  (2 / Real.exp Real.eulerMascheroniConstant) * s3main D L
    * (chenC N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2)

/-- Structural lemma: `S3bound` has the shape `(2/e^γ) · ∫ min · (C(N)N/(log N)^2)`. -/
theorem S3bound_eq (N : ℕ) (D : IwaniecSieveData) (L : LichtmanInput) :
    S3bound N D L
      = (2 / Real.exp Real.eulerMascheroniConstant) * s3main D L * chenC N
        * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
  unfold S3bound
  ring

end Li2026
