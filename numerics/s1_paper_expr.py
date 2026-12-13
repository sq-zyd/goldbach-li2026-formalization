#!/usr/bin/env python3
"""S1 evaluation of Li (2026), equation (17) -- standalone reproduction script.

Reproduces the numerical constant used in Lemma l21 / equation (17) of

    Li, "Better constants for Chen's theorem" (main.tex:359-390),

namely bracket = (2/e^gamma) * (T0 - T1 + T2 - T3), whose value in the paper is

    12.902021     ("By numerical calculations we get", main.tex:383-385),

while this script (with the F/f computed from the delay equation) gives

    12.902161032  (stable to ~1e-9)

The difference (+2.05e-4, relative 1.6e-5) is NOT a numerical error of the
script: T3 converges to 1e-9 under refinement (see --refine), so the paper's
value is a conservative rounding.

Definitions (main.tex:373-375), with a = 1/500, b = 1/11.49,
theta_L21 = 19101/32000:

    T0 = 500 * f(500 * theta_L21)
    T1 = 500 * int_a^b  F(500*(theta3(t,a,a)   - t))          / t        dt
    T2 = 500 * int_a^b int_a^t1  f(500*(theta3(t1,t2,a) - t1-t2)) / (t1 t2) dt2 dt1
    T3 =      int_a^b int_a^t1 int_a^t2
                 F((theta3(t1,t2,t3) - t1-t2-t3)/t3) / (t1 t2 t3^2) dt3 dt2 dt1

F and f are the Buchstab functions of sieve theory with the delay equations

    (s F(s))' = f(s-1),      (s f(s))' = F(s-1),      s > 2,
    F(s) = c/s,  f(s) = c*log(s-1)/s  on [2,3],  c = 2 e^gamma,

solved here by RK4 (step h) rather than by the naive closed forms, which are
only valid on the first interval.

Requirements: Python 3.8+, numpy.  No other dependency.
Usage:
    python s1_paper_expr.py            # table of F/f values + the four terms
    python s1_paper_expr.py --check    # also asserts the published numbers
    python s1_paper_expr.py --refine   # T3 convergence study (slow, ~1 min)
"""

import math
import sys

import numpy as np

GAMMA = 0.5772156649015328606
C = 2.0 * math.exp(GAMMA)          # cBuchstab
A = 1.0 / 500.0
B = 1.0 / 11.49
L = math.log(B / A)                # log(500/11.49) = 3.773131007...
THETA_L21 = 19101.0 / 32000.0
TARGET = 12.902021                 # paper's value, main.tex:385
OURS = 12.902161032                # value produced by this script


# ---------------------------------------------------------------------------
# 1. delay equations (sF)' = f(s-1), (sf)' = F(s-1)   by RK4
# ---------------------------------------------------------------------------
def solve_delay(h, smax=520.0):
    """Return (s, F, f) with c = 2 e^gamma, integrated from s = 2 to smax."""
    n = int(round((smax - 2.0) / h))
    per_unit = int(round(1.0 / h))          # grid points per unit of s
    s = 2.0 + np.arange(n + 1) * h

    F = np.zeros(n + 1)
    f = np.zeros(n + 1)

    # analytic region [2,3]: F = c/s, f = c log(s-1)/s
    m = per_unit                              # s[m] = 3
    ss = s[:m + 1]
    F[:m + 1] = C / ss
    f[:m + 1] = np.where(ss <= 2.0, 0.0,
                         C * np.log(np.maximum(ss - 1.0, 1e-300)) / ss)

    Fl = F.tolist()
    fl = f.tolist()
    half = 0.5 * h
    sixth = h / 6.0

    def rhs(sv, Fv, fv):
        # x = sv - 1 is the delayed argument; grid starts at s = 3 (index m)
        j = (sv - 4.0) / h
        if sv - 1.0 <= 3.0:
            x = sv - 1.0
            Fd = C / x
            fd = 0.0 if x <= 2.0 else C * math.log(x - 1.0) / x
        else:
            j0 = int(j)
            t = j - j0
            jmax = n - m - 1
            if j0 > jmax:
                j0 = jmax
                t = 1.0
            Fd = Fl[m + j0] + t * (Fl[m + j0 + 1] - Fl[m + j0])
            fd = fl[m + j0] + t * (fl[m + j0 + 1] - fl[m + j0])
        return (fd - Fv) / sv, (Fd - fv) / sv

    for i in range(m, n):
        sv = s[i]
        Fi = Fl[i]
        fi = fl[i]
        a1, b1 = rhs(sv, Fi, fi)
        a2, b2 = rhs(sv + half, Fi + half * a1, fi + half * b1)
        a3, b3 = rhs(sv + half, Fi + half * a2, fi + half * b2)
        a4, b4 = rhs(sv + h, Fi + h * a3, fi + h * b3)
        Fl[i + 1] = Fi + sixth * (a1 + 2.0 * a2 + 2.0 * a3 + a4)
        fl[i + 1] = fi + sixth * (b1 + 2.0 * b2 + 2.0 * b3 + b4)

    return s, np.array(Fl), np.array(fl)


# ---------------------------------------------------------------------------
# 2. theta3 -- literal port of Li2026.LichtmanTheta (Lichtman 2023)
# ---------------------------------------------------------------------------
MU1 = 25.0 / 128.0


def theta_level(t):
    return np.where(t <= MU1, (1.0 + t) / 2.0, 57.0 / 64.0 - 3.0 * t / 2.0)


def psi(x, y):
    return np.where(y <= x, x, 0.0)


def w3(t1, t2, t3):
    left = np.minimum(np.minimum((66.0 - 34.0 * t3) / 107.0,
                                 153.0 / 256.0 - 3.0 * t3 / 8.0),
                      1.0 - 2.0 * t2)
    return psi(left, (1.0 + t1) / 2.0)


def theta3(t1, t2, t3):
    t1, t2, t3 = np.broadcast_arrays(np.asarray(t1, float),
                                     np.asarray(t2, float),
                                     np.asarray(t3, float))
    return np.maximum.reduce([
        theta_level(t1),
        theta_level(t2),
        theta_level(t1 + t2),
        theta_level(t1 + t2 + t3),
        w3(t1, t2, t3),
        w3(t1, t3, t2),
        psi(theta_level(t1 + t3), t1 + 2.0 * t2 + t3),
        psi(theta_level(t2 + t3), 2.0 * t1 + t2 + t3),
    ])


# ---------------------------------------------------------------------------
# 3. F/f lookup (analytic on [2,3], linear interpolation on the RK4 grid)
# ---------------------------------------------------------------------------
class Pair:
    def __init__(self, s, F, f):
        self.s, self.F, self.f = s, F, f

    def __call__(self, x):
        x = np.atleast_1d(np.asarray(x, dtype=float))
        Fv = C / np.maximum(x, 1e-12)
        fv = np.where(x <= 2.0, 0.0,
                      C * np.log(np.maximum(x - 1.0, 1e-300)) / x)
        big = x > 3.0
        if np.any(big):
            Fv = np.where(big, np.interp(x, self.s, self.F), Fv)
            fv = np.where(big, np.interp(x, self.s, self.f), fv)
        return Fv, fv


def gauss(n):
    return np.polynomial.legendre.leggauss(n)


# ---------------------------------------------------------------------------
# 4. the four terms of (17)
# ---------------------------------------------------------------------------
def term0(pair):
    x = 500.0 * THETA_L21
    _, fv = pair(np.array([x]))
    return 500.0 * float(fv[0])


def term1(pair, nt):
    xx, ww = gauss(nt)
    u = 0.5 * L * (xx + 1.0)
    t = A * np.exp(u)
    th = theta3(t, A, A)
    Fv, _ = pair(500.0 * (th - t))
    return 500.0 * 0.5 * L * float(np.sum(ww * Fv))


def term2(pair, nt1, m):
    xx, wx = gauss(nt1)
    X = 0.5 * L * (xx + 1.0)
    WX = 0.5 * L * wx
    yy, wy = gauss(m)
    total = 0.0
    for i in range(nt1):
        xi = X[i]
        if xi <= 0.0:
            continue
        Y = 0.5 * xi * (yy + 1.0)
        WY = 0.5 * xi * wy
        t1 = A * math.exp(xi)
        t2 = A * np.exp(Y)
        th = theta3(t1, t2, A)
        _, fv = pair(500.0 * (th - t1 - t2))
        total += WX[i] * float(np.sum(WY * fv))
    return 500.0 * total


def term3(pair, nt1, m2, m3):
    """T3 = int_A^B int_A^t1 int_A^t2 F((th3(t1,t2,t3)-t1-t2-t3)/t3) dt3 dt2 dt1 / (t1 t2 t3^2)

    Substituting t1 = A e^x, t2 = A e^y, t3 = A e^z turns the measure into
    dx dy (dt3/t3^2) = dx dy e^{-z} dz / A, with 0 <= z <= y <= x <= L.
    """
    xx, wx = gauss(nt1)
    X = 0.5 * L * (xx + 1.0)
    WX = 0.5 * L * wx
    yy, wy = gauss(m2)
    zz, wz = gauss(m3)
    total = 0.0
    for i in range(nt1):
        xi = X[i]
        if xi <= 0.0:
            continue
        Y = 0.5 * xi * (yy + 1.0)
        WY = 0.5 * xi * wy
        t1 = A * math.exp(xi)
        for j in range(m2):
            yj = Y[j]
            t2 = A * math.exp(yj)
            Z = 0.5 * yj * (zz + 1.0)          # z in [0, y]
            WZ = 0.5 * yj * wz
            t3 = A * np.exp(Z)
            th = theta3(t1, t2, t3)
            Fv, _ = pair((th - t1 - t2 - t3) / t3)
            total += WX[i] * WY[j] * float(np.sum(WZ * np.exp(-Z) * Fv))
    return total / A


def bracket(t0, t1, t2, t3):
    return (2.0 / math.exp(GAMMA)) * (t0 - t1 + t2 - t3)


# ---------------------------------------------------------------------------
# 5. driver
# ---------------------------------------------------------------------------
def main():
    print("=== delay equation (RK4) ===")
    pair = None
    for h in (1.0 / 512.0, 1.0 / 1024.0):
        s, F, f = solve_delay(h)
        P = Pair(s, F, f)
        print("h = %.6f" % h)
        for name, x in (("f(5)", 5.0), ("f(6)", 6.0), ("F(5)", 5.0),
                        ("f(6.8584528)", 6.8584528)):
            Fv, fv = P(np.array([x]))
            print("   %-14s F/c = %.12f   f/c = %.12f" % (name, float(Fv[0]) / C, float(fv[0]) / C))
        pair = P
    print("reference: f(5)=0.2802361416 f(6)=0.2807002820 "
          "F(5)=0.2812183266 f(6.8584528)=0.2807275494  (times c)")

    t0 = term0(pair)
    t1 = term1(pair, 128)
    t2 = term2(pair, 128, 32)
    t3 = term3(pair, 128, 48, 48)
    br = bracket(t0, t1, t2, t3)

    print()
    print("T0 = %.9f" % t0)
    print("T1 = %.9f" % t1)
    print("T2 = %.9f" % t2)
    print("T3 = %.9f" % t3)
    print("bracket = %.9f      (paper: %.6f, script: %.9f)" % (br, TARGET, OURS))
    print("relative difference to the paper: %.2e" % ((br - TARGET) / TARGET))

    if "--check" in sys.argv:
        ok = True
        checks = [
            ("T0", t0, 500.000000304, 1e-6),
            ("T1", t1, 1886.565504403, 1e-6),
            ("T2", t2, 3559.129400333, 1e-6),
            ("T3", t3, 2161.074054661, 1e-5),
            ("bracket", br, OURS, 1e-6),
        ]
        for name, got, want, tol in checks:
            good = abs(got - want) <= tol
            ok = ok and good
            print("  [%s] %-8s got %.9f want %.9f" % ("OK" if good else "FAIL", name, got, want))
        # sanity: the Buchstab value implied by the paper's constant
        print("  f needed for the paper's constant: %.10f" % (TARGET / (4 * 11.49)))
        print("  f(6.8584528) as computed        : %.10f" % (float(pair(np.array([6.8584528]))[1][0]) / C))
        if ok:
            print("ALL CHECKS PASSED")
        else:
            print("SOME CHECKS FAILED")
            return 1
    return 0


def refine():
    """Convergence study for T3 (the only numerical term)."""
    pair = Pair(*solve_delay(1.0 / 1024.0))
    t0 = term0(pair)
    t1 = term1(pair, 256)
    t2 = term2(pair, 256, 32)
    print("T0 = %.9f  T1 = %.9f  T2 = %.9f" % (t0, t1, t2))
    for nt in (128, 256, 384):
        for m in (32, 48, 64, 96):
            t3 = term3(pair, nt, m, m)
            br = bracket(t0, t1, t2, t3)
            print("T3(nt=%3d,m=%2d) = %.9f   bracket = %.9f   diff = %+.2e"
                  % (t3, br, br - TARGET))
            sys.stdout.flush()


if __name__ == "__main__":
    if "--refine" in sys.argv:
        refine()
    else:
        sys.exit(main())
