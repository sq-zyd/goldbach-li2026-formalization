"""校验：直接用 Lean 的 T3 定义做数值积分，与脚本替换后的版本对比。

Lean（S1PaperExpr.lean:218-222）:
  T3 = ∫_{1/500}^{1/11.49} ∫_{1/500}^{t1} ∫_{1/500}^{t2}
         F((theta3 t1 t2 t3 - t1 - t2 - t3)/t3) / (t1 t2 t3^2) dt3 dt2 dt1
无 500 因子。

脚本用的是替换 u = t3/A、并被乘掉的版本。这里做独立实现，看两者是否一致。
"""
import math
import numpy as np
import importlib.util

spec = importlib.util.spec_from_file_location(
    "s1num", r"C:\Users\zyd\goldbach\lab\s1-paper-expr-numeric.py")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

A, B = m.A, m.B
pair = m.Pair(*m.solve_delay(1.0 / 1024.0))
L = math.log(B / A)


def T3_lean(nt1=96, m2=32, m3=32):
    xx, wx = np.polynomial.legendre.leggauss(nt1)
    yy, wy = np.polynomial.legendre.leggauss(m2)
    zz, wz = np.polynomial.legendre.leggauss(m3)
    total = 0.0
    for i in range(nt1):
        # t1 在 log 尺度上积分
        xi = 0.5 * L * (xx[i] + 1.0) + math.log(A)
        Wi = 0.5 * L * wx[i]
        t1 = math.exp(xi)
        for j in range(m2):
            yj = 0.5 * (xi - math.log(A)) * (yy[j] + 1.0) + math.log(A)
            Wj = 0.5 * (xi - math.log(A)) * wy[j]
            t2 = math.exp(yj)
            for k in range(m3):
                zk = 0.5 * (yj - math.log(A)) * (zz[k] + 1.0) + math.log(A)
                Wk = 0.5 * (yj - math.log(A)) * wz[k]
                t3 = math.exp(zk)
                th = float(m.theta3(t1, t2, t3))
                arg = (th - t1 - t2 - t3) / t3
                Fv, _ = pair(np.array([arg]))
                total += Wi * Wj * Wk * float(Fv[0]) * (t1 * t2 * t3) / (t1 * t2 * t3 * t3)
    return total


def main():
    print("Lean 定义下的 T3 直接积分（log 尺度）")
    for nt1, m2, m3 in ((24, 12, 12), (48, 20, 20), (96, 32, 32)):
        print("  nt1=%3d m2=%2d m3=%2d -> T3 = %.6f" % (nt1, m2, m3, T3_lean(nt1, m2, m3)))
    print("脚本替换版（m.term3）:", "%.6f" % m.term3(pair, 192, 48, 48))


if __name__ == "__main__":
    main()
