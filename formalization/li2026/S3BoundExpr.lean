import Conjectures.Goldbach.Li2026.Buchstab
import Conjectures.Goldbach.Li2026.HhTable
import Conjectures.Goldbach.Li2026.LichtmanTheta
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core

/-!
# Li 2026, equation (16): the numeric bound for `S₃` as an expression

`main.tex:399-405` bounds `S₃` (the double-sieve term of §4) by

`(1+o(1)) · (2/e^γ) · ∫_{1/11.49}^{25/128} min( A(t), inf_{k∈[11.49,500]} B_k(t) ) dt
   · C(N) N / (log N)^2`,

where `A` is the `k = 11.49` branch, `B_k` the general branch (each an `F`/`f`/`H`/`h`
expression with inner integrals over `t₂, t₃`), and `C(N) = C₂ · ∏_{l|N, l>2} (l-1)/(l-2)`
(`main.tex:106`).  **The factor `C₂ = 0.6601618…` is part of `C(N)`** — an earlier version of
this file wrote only the product `∏(l-1)/(l-2)` and thereby overestimated `S3bound` by
`1/C₂ ≈ 1.5146`; the definition `CN` below fixes this.  In this file the right-hand
side is coded as a definition, `S3bound`, with

* the **linear-sieve pair** `F`, `f` taken from a parameter `IwaniecSieveData`
  (`Buchstab.lean`),
* the **double-sieve pair** `H`, `h` taken from `HhTable.lean` (piecewise tables over
  `[2.0, 4.9]`, `main.tex:411-477`),
* the **distribution-level function** `ϑ₁` taken to be the *explicit* Lichtman function
  `theta3` of `LichtmanTheta.lean` (`α = 1`, `θ = 7/32`; Lichtman3 `eq:thetat123`,
  tex:1386-1393), evaluated at `(t₁, 1/11.49, 1/11.49)` and `(t₁, t₂, 1/k)` exactly as
  `main.tex:400-404` writes it.

**History.**  The first version kept `ϑ₁` as an arbitrary parameter `LichtmanInput`
(because Li 2026 only says "similar to those in [Lichtman3]" and gives no formula).
That reason is gone: `LichtmanTheta.lean` formalizes Lichtman's Proposition and proves
the basic bounds, so the constant-`ϑ₁` parameter was removed — keeping it would have
been a deliberate deviation from the paper.  The old signature is recoverable from git
history and from the published snapshot (`formalization/li2026/S3BoundExpr.lean` in the
public repository); no `…Legacy` copy is kept so that there is exactly one encoding.

Nothing here asserts any analytic estimate: `IwaniecSieveData` is still a **parameter**,
and `(1+o(1))` is dropped (it is the `o(1)` of the estimate, not a factor).  Two facts are
*not* provided by this file and are recorded in `lab/blockers.md` as B3/B4:

* `S3sumC N ≤ S3bound N D` — the Buchstab expansion (15) together with Iwaniec's linear
  sieve and the double sieve (research-level);
* `s3main D ≤ 10.436523 · e^{-γ}/2` — a strict 2D/3D numerical integration (interval
  arithmetic + monotonicity; the paper says "by numerical calculations").  Our own
  numerical check gives `10.4376 ± 0.001`, i.e. agreement to one part in ten thousand, not a
  strict
  confirmation; see `times/goldbach/lab/s3-numeric-check.md` §6.
-/

namespace Li2026

open scoped intervalIntegral

/-- `C(N) = ∏_{l | N, l > 2} (l - 1)/(l - 2)` (`main.tex:182`), i.e. the local product
alone; it does **not** contain the twin-prime constant `C₂`.  The full constant of (16) is
`CN` below. -/
noncomputable def chenC (N : ℕ) : ℝ :=
  ∏ l ∈ N.primeFactors.filter (fun l => 2 < l), ((l : ℝ) - 1) / ((l : ℝ) - 2)

/-- `C(N) = C₂ · ∏_{l | N, l > 2} (l - 1)/(l - 2)` (`main.tex:106`), the constant in
`theta N = C(N) N/(log N)^2` (`Li2026PaperImpliesFrozen.lean:49`); the factor
`C₂ = ChenCore.twinConst` is essential (the numerical constant `10.436523` of (16) is
stated *with* it). -/
noncomputable def CN (N : ℕ) : ℝ := ChenCore.twinConst * chenC N

/-- First branch of the `min` in (16) (`main.tex:400-401`), i.e. `k = 11.49`.
`ϑ₁` is the explicit Lichtman function at `(t, 1/11.49, 1/11.49)`. -/
noncomputable def branch1 (D : IwaniecSieveData) (t : ℝ) : ℝ :=
  11.49 * D.F (11.49 * (theta3 t (1 / 11.49) (1 / 11.49) - t)) / t
    - 22.98 * Real.exp Real.eulerMascheroniConstant
        * H (11.49 * (1 / 2 - t)) / (11.49 * (1 / 2 - t) * t)

/-- Second branch of the `min` in (16) (`main.tex:401-404`), one value of `k`.
`ϑ₁` is the explicit Lichtman function at `(t, 1/k, 1/k)` and `(t, t₂, 1/k)`. -/
noncomputable def branch2 (D : IwaniecSieveData) (k t : ℝ) : ℝ :=
  k * D.F (k * (theta3 t (1 / k) (1 / k) - t)) / t
    - 2 * k * Real.exp Real.eulerMascheroniConstant
        * H (k * (1 / 2 - t)) / (k * (1 / 2 - t) * t)
    - k * (∫ t₂ in (1 / k)..(1 / 11.49),
        D.f (k * (theta3 t t₂ (1 / k) - t - t₂)) / (t * t₂))
    - 2 * k * Real.exp Real.eulerMascheroniConstant
        * (∫ t₂ in (1 / k)..(1 / 11.49),
            h (k * (1 / 2 - t - t₂)) / ((k * (1 / 2 - t - t₂)) * t * t₂))
    + (∫ t₂ in (1 / k)..(1 / 11.49),
        ∫ t₃ in (1 / k)..t₂,
          D.F ((theta3 t t₂ t₃ - t - t₂ - t₃) / t₃) / (t * t₂ * t₃ ^ 2))

/-- The integrand of (16): the minimum of the `k = 11.49` branch and the infimum over
`k ∈ [11.49, 500]` (`main.tex:400-404`, "we take a minimum").

On the `k` range: the `sInf` shape follows the paper verbatim.  Numerically the infimum
is *not* attained at the right end: with the explicit `theta3` the quantity
`∫ B_k` increases only mildly in `k` (`10.43774` at `k = 11.49` … `10.49823` at
`k = 500`), and the pointwise minimum over `k ∈ [11.49, 500]` integrates to
`10.4376 ± 0.001`, against the paper's `10.436523` (agreement to one part in ten thousand, our
value slightly
higher).  See `times/goldbach/lab/weakchen-encoding-map.md` §7-bis and
`times/goldbach/lab/s3-numeric-check.md` §6. -/
noncomputable def s3integrand (D : IwaniecSieveData) (t : ℝ) : ℝ :=
  min (branch1 D t) (sInf ((fun k => branch2 D k t) '' Set.Icc (11.49 : ℝ) 500))

/-- The inner integral of (16), `t = t₁ ∈ (1/11.49, 25/128)` (`main.tex:400`). -/
noncomputable def s3main (D : IwaniecSieveData) : ℝ :=
  ∫ t in (1 / 11.49 : ℝ)..(25 / 128 : ℝ), s3integrand D t

/-- **(16)** (`main.tex:399-405`), with the `(1+o(1))` dropped.

Note the constant: `10.436523` is the coefficient of `C(N) N/(log N)^2` with
`C(N) = C₂ · ∏(l-1)/(l-2)`, **not** of `∏(l-1)/(l-2) · N/(log N)^2` (the difference is the
factor `C₂ = 0.6601618…`). -/
noncomputable def S3bound (N : ℕ) (D : IwaniecSieveData) : ℝ :=
  (2 / Real.exp Real.eulerMascheroniConstant) * s3main D
    * (CN N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2)

/-- Structural lemma: `S3bound` has the shape `(2/e^γ) · ∫ min · (C(N)N/(log N)^2)`,
where `C(N) = CN N = C₂ · ∏(l-1)/(l-2)`. -/
theorem S3bound_eq (N : ℕ) (D : IwaniecSieveData) :
    S3bound N D
      = (2 / Real.exp Real.eulerMascheroniConstant) * s3main D * CN N
        * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
  unfold S3bound
  ring

/-! ### Bounds for `theta3` on the integration range

These are the two facts about the explicit Lichtman function that the numerical
integration needs: positivity (so that the `F`/`f` arguments are in range) and the
trivial upper bound `ϑ ≤ 1` (so that the level never exceeds the trivial one). -/

/-- `ψ(x,y) ≤ max x 0`; in particular `ψ(x,y) ≤ x` when `x ≥ 0`. -/
theorem psi_le_left {x y : ℝ} (hx : 0 ≤ x) : psi x y ≤ x := by
  unfold psi
  split_ifs with h
  · exact le_rfl
  · exact hx

/-- `ψ(x,y) ≥ 0` when `x ≥ 0`. -/
theorem psi_nonneg {x y : ℝ} (hx : 0 ≤ x) : 0 ≤ psi x y := by
  unfold psi
  split_ifs with h
  · exact hx
  · exact le_rfl

/-- `ψ(x,y) ≤ 1` when `x ≤ 1`. -/
theorem psi_le_one {x y : ℝ} (hx : x ≤ 1) : psi x y ≤ 1 := by
  unfold psi
  split_ifs with h
  · exact hx
  · norm_num

/-- `w(t₁,t₂,t₃) ≤ 1` for `t₂, t₃ ≥ 0` (its second argument `1 - 2t₂ ≤ 1`). -/
theorem w3_le_one {t1 t2 t3 : ℝ} (h2 : 0 ≤ t2) (_h3 : 0 ≤ t3) : w3 t1 t2 t3 ≤ 1 := by
  unfold w3
  have hmin : min (min ((66 - 34 * t3) / 107) (153 / 256 - 3 * t3 / 8)) (1 - 2 * t2)
      ≤ 1 - 2 * t2 := min_le_right _ _
  unfold psi
  split_ifs with h
  · linarith
  · norm_num

/-- `ϑ(t₁,t₂,t₃) ≤ 1` for `t₂, t₃ ≥ 0`: all eight candidates are `≤ 1`. -/
theorem theta3_le_one {t1 t2 t3 : ℝ} (h2 : 0 ≤ t2) (h3 : 0 ≤ t3) :
    theta3 t1 t2 t3 ≤ 1 := by
  unfold theta3
  refine max_le ?_ ?_
  · exact max_le (max_le (thetaLevel_le_one t1) (thetaLevel_le_one t2))
      (max_le (thetaLevel_le_one (t1 + t2)) (thetaLevel_le_one (t1 + t2 + t3)))
  · exact max_le (max_le (w3_le_one h2 h3) (w3_le_one h3 h2))
      (max_le (psi_le_one (thetaLevel_le_one (t1 + t3)))
        (psi_le_one (thetaLevel_le_one (t2 + t3))))

/-- `0 < ϑ₁(t, 1/11.49, 1/11.49)` for `t ∈ (0, 25/128]` (the paper's range). -/
theorem theta3_pos_on {t : ℝ} (h0 : 0 < t) (h : t ≤ 25 / 128) :
    0 < theta3 t (1 / 11.49) (1 / 11.49) := by
  refine theta3_pos h0 ?_
  linarith

/-- `ϑ₁(t, t₂, 1/11.49) ≤ 1` for `t₂ ≥ 0` (the paper's range). -/
theorem theta3_le_one_on {t t₂ : ℝ} (h2 : 0 ≤ t₂) :
    theta3 t t₂ (1 / 11.49) ≤ 1 :=
  theta3_le_one h2 (by norm_num)

/-- `1/2 ≤ ϑ₁(t, t₂, t₃)` for `t ∈ (0, 25/96]` — the level is above the trivial `1/2`. -/
theorem theta3_half_le_on {t t₂ t₃ : ℝ} (h0 : 0 < t) (h : t ≤ 25 / 96) :
    1 / 2 ≤ theta3 t t₂ t₃ :=
  theta3_ge_half h0 h

end Li2026
