# numerics/

Standalone, dependency-light scripts that reproduce the numerical constants used in the Lean formalization. **These scripts are the untrusted numerical side**: they produce the candidate numbers that the Lean development must then certify. Nothing here is part of the Lean build.

## Requirements

* Python 3.8+
* `numpy`

No other dependency, no data files, no network access.

```bash
pip install numpy
python numerics/s1_paper_expr.py --check
```

Runs in about 5 seconds on an ordinary laptop.

## `s1_paper_expr.py` — the constant of equation (17)

Reproduces `bracket = (2/e^gamma) * (T0 - T1 + T2 - T3)` of

> Li, *Better constants for Chen's theorem*, equation (17) (`main.tex:373-375`),
> whose numerical value is stated on `main.tex:385` as **12.902021**
> ("By numerical calculations we get").

with `a = 1/500`, `b = 1/11.49`, `theta_L21 = 19101/32000` and

```
T0 = 500 * f(500 * theta_L21)
T1 = 500 * int_a^b  F(500*(theta3(t,a,a) - t))            / t         dt
T2 = 500 * int_a^b int_a^t1  f(500*(theta3(t1,t2,a) - t1-t2)) / (t1 t2)  dt2 dt1
T3 =      int_a^b int_a^t1 int_a^t2
             F((theta3(t1,t2,t3) - t1-t2-t3)/t3) / (t1 t2 t3^2) dt3 dt2 dt1
```

`F`, `f` are the Buchstab functions, obtained by solving the delay equations

```
(s F(s))' = f(s-1),   (s f(s))' = F(s-1),   s > 2,
F(s) = c/s,  f(s) = c*log(s-1)/s  on [2,3],  c = 2 e^gamma
```

with RK4 (`h = 1/1024`). The naive closed forms are valid only on the first interval; using them at the arguments that occur in (17) (all >= 228) is wrong by two orders of magnitude, which is the single most common way to get this computation wrong. `theta3` is a literal port of `Li2026.LichtmanTheta` (Lichtman 2023).

### Expected output

```
T0 = 500.000000304
T1 = 1886.565504403
T2 = 3559.129400333
T3 = 2161.073996917
bracket = 12.902225874      (paper: 12.902021, script: 12.902225878)
relative difference to the paper: 1.59e-05
...
ALL CHECKS PASSED
```

### Why our value is slightly *larger* than the paper's

`12.902225878 / 12.902021 - 1 = 1.59e-5`. This is not a numerical error:

* three of the four terms are effectively closed-form — `F` and `f` equal 1 to within `1e-9` at every argument >= 200, so `T1 = 500*log(500/11.49)` and `T2 = 500*log^2(500/11.49)/2` analytically;
* `T3`, the only genuinely numerical term, is stable to `1e-9` under refinement (`python numerics/s1_paper_expr.py --refine`);
* the pure "geometric" combination `500 * (1/11.49)` corresponds to `bracket = 12.902338932`; the true value sits `1.13e-4` below it, entirely because `F > 1` on the region where the third variable is small.

So the paper's `12.902021` is a conservative rounding of a value near `12.902226`. For the formalization this is convenient: the goal is a *lower* bound of `12.902021`, and the true value leaves a margin of `2.05e-4`.

### Sanity anchors

The script also prints `F/c` and `f/c` at `s = 5, 6, 6.8584528`; these should match

```
f(5) = 0.2802361416   f(6) = 0.2807002820   F(5) = 0.2812183266
f(6.8584528) = 0.2807275494
```

The first is the classical anchor `f(3) = log 2 / 3` carried forward by the delay equation; it is the standard cross-check for any Buchstab solver.

## Status

* `s1_paper_expr.py` — reproduces the constant of (17); used for the S1 numeric input.
* Lean side: `formalization/li2026/S1PaperExpr.lean` states (17) as `S1paperBracket` / `S1paperExpr` and isolates the numeric evaluation as the named input `S1NumericInput` (`main.tex:383`).
* The scripts for the S2 (`6.533916`) and S3 (`10.436523`) constants are not published here yet.

## `s2_paper_expr.py` — the S2 analogue (level 50/309)

Same four-term Buchstab expansion as the S1 script (main.tex:373-375), only the
sieve limits change: `a = 1/500`, `b = 1/6.18`.  Run

    python s2_paper_expr.py --check

Expected: `T0 = 500.000000304`, `T1 = 2196.644914783`, `T2 = 4825.248878835`,
`T3 = 3122.785262944`, `bracket = 6.533930180`; the paper (main.tex:389) states
`6.533916`, so our value is `+2.17e-6` relative (the paper is again slightly
conservative).

### A subtlety worth flagging (it bit us twice)

`T3` must be integrated over `t3` in the original variable.  Writing
`t1 = A e^x`, `t2 = A e^y`, `t3 = A e^z` gives

    dt1 dt2 dt3 / (t1 t2 t3^2) = dx dy e^{-z} dz / A ,   0 <= z <= y <= x <= L,

which is what both scripts now do.  An earlier version substituted `u = A/t3`,
wrote `theta3(t1, t2, u)` (forgetting `t3 = A/u`) and dropped the `-t3` in the
numerator; that shifts `bracket` by `5.8e-5` (S1) and `5.4e-2` (S2) and makes the
S2 bracket look `0.8%` too large.  If your scripts disagree with the paper by a
percent in S2 but agree in S1, check this substitution first.
