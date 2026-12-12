"""细带灵敏度（修正归一化）+ 总账。

(17) 里的 F 是 F(x) = 2 e^gamma * F1(x)，F1 是 buchstabF 1（c=1 归一化）。
F(x) -> 1，所以 |F-1| = |2 e^gamma F1(x) - 1|。
方案：F 单调递减且 F >= 1，故在带 [lo,hi) 上 0 <= F-1 <= F(lo)-1。
每带对 bracket 的贡献 <= sensitivity_band * (F(lo)-1)。
把各带贡献相加，与 budget 比较。
"""
import math
import numpy as np
import importlib.util

spec = importlib.util.spec_from_file_location(
    "s1num", r"C:\Users\zyd\goldbach\lab\s1-paper-expr-numeric.py")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

GAMMA = m.GAMMA
C2E = 2.0 * math.exp(GAMMA)
TARGET = m.TARGET
NT1, M2, M3 = 160, 40, 40
pair = m.Pair(*m.solve_delay(1.0 / 1024.0))


class Scaled:
    def __init__(self, p, lo, hi, dl):
        self.p, self.lo, self.hi, self.dl = p, lo, hi, dl

    def __call__(self, x):
        Fv, fv = self.p(x)
        x = np.atleast_1d(np.asarray(x, dtype=float))
        mask = (x >= self.lo) & (x < self.hi)
        return np.where(mask, Fv * (1.0 + self.dl), Fv), fv


def bracket_of(p):
    return m.bracket(m.term0(p), m.term1(p, NT1), m.term2(p, NT1, M2 // 2),
                     m.term3(p, NT1, M2, M3))


def Fminus1(u):
    Fv, _ = pair(np.array([u]))
    return float(Fv[0]) - 1.0     # 已经是 c*F1 口径，无需再乘


def main():
    br0 = bracket_of(pair)
    budget = br0 - TARGET
    print("baseline = %.9f  budget = %.4e" % (br0, budget))
    bands = [(3.745, 4.0), (4.0, 4.25), (4.25, 4.5), (4.5, 4.75), (4.75, 5.0),
             (5.0, 5.5), (5.5, 6.0), (6.0, 7.0), (7.0, 8.0), (8.0, 10.0),
             (10.0, 12.0), (12.0, 14.0), (14.0, 16.0), (16.0, 18.0), (18.0, 20.0),
             (20.0, 26.0), (26.0, 40.0), (40.0, 1e9)]
    d = 1e-4
    print("%-14s %12s %12s %12s %12s" % ("band", "sens", "F(lo)-1", "JR", "contribution"))
    total = 0.0
    for lo, hi in bands:
        br = bracket_of(Scaled(pair, lo, hi, d))
        sens = abs((br - br0) / d)
        fk = max(Fminus1(lo), 0.0)
        jr = C2E * math.exp(2.0) * math.exp(-lo)
        eff = min(fk, jr)
        contrib = sens * eff
        total += contrib
        print("%-14s %12.4e %12.3e %12.3e %12.3e" % ("[%g,%g)" % (lo, hi), sens, fk, jr, contrib))
    print()
    print("SUM of contributions = %.4e   budget = %.4e   %s"
          % (total, budget, "PASS" if total <= budget else "FAIL by x%.1f" % (total / budget)))


if __name__ == "__main__":
    main()
