"""见证：`|lambdaSquared (optimalWeight …) d| ≤ 1` 是假的（精确有理数复算）。

背景
----
`LinkPremises.lo_le_of_premises` 的第 4 条前提（旧 `hlam`）写成
`|lambdaSquared (optimalWeight (linSieve …) z) d| ≤ 1`。
这条**不成立**。原因是 `lambdaSquared` 的口径：

    BoundingSieve.lambdaSquared lam d
      = Σ_{a ∈ d.divisors} Σ_{b ∈ d.divisors} if d = lcm a b then lam a * lam b else 0

它按「`lcm a b = d` 的**有序对**」求和。即使每个 `|λ_a| ≤ 1`（这条我们已证，
见 `SelbergLambda.abs_optimalWeight_le_one`），一个 `d` 仍可以有很多种分解成两个互素因子，
和就能超过 1。

本脚本按 Lean 里的定义逐字计算（`optimalWeight_formula` 的闭式）：
    λ_d = [d 无平方因子] · μ d · (selbergTerms d / ν d) · (补因子 / normalizer)
      selbergTerms d = ν d · Π_{q|d} (1 - ν q)^{-1}
      normalizer      = Σ_{e | P, e ≤ z} selbergTerms e
      补因子          = Σ_{t | P/d, t ≤ z/d} selbergTerms t

密度取我们 `linSieve` 的线性密度 `ν q = 1/q`（`SelbergLinear.linDensity`），
取 `P = 3·5·7 = 105`（即 `z = 30`、`N` 被 11,13,17,19,23,29 整除时的 `primorialCopN N z`）。
结论（复核用一句话）
--------------------
`P = 105`、`z = 30`、`ν q = 1/q` 时 `λ_35 = 0` 但 `λ²_35 = 420/289 ≈ 1.4533 > 1`，
所以 `|lambdaSquared (optimalWeight …) d| ≤ 1` 是假命题，`hlam` 只能写成
`|optimalWeight … d| ≤ 1`（已在 `SelbergLambda.abs_optimalWeight_le_one` 中无前提证出）；
误差汇总里改用 `|λ²_d| ≤ #(divisors d)²`（`abs_lambdaSquared_le_card_sq`），
于是 `LinkPremises.lo_le_of_premises` 的前提是 `hrem` + `hErrSum`（带 `card²` 权重）+ `hnumeric`。
"""
from fractions import Fraction as F
import math

PRIMES = [3, 5, 7]
P = 105
Z = 30


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def nu(q):
    return F(1, q)


def selberg(d):
    r = F(1)
    for q in PRIMES:
        if d % q == 0:
            r *= nu(q) / (1 - nu(q))
    return r


def nu_of(d):
    r = F(1)
    for q in PRIMES:
        if d % q == 0:
            r *= nu(q)
    return r


def optimal_weight(d, normalizer):
    mu = 0
    if not any(d % (q * q) == 0 for q in PRIMES):
        mu = 1
        for q in PRIMES:
            if d % q == 0:
                mu = -mu
    complement = sum(selberg(t) for t in divisors(P // d) if t <= Z // d)
    return F(mu) * selberg(d) / nu_of(d) * (complement / normalizer)


def lambda_squared(lam, divs, d):
    return sum(
        lam[a] * lam[b]
        for a in divs
        if d % a == 0
        for b in divs
        if d % b == 0 and math.lcm(a, b) == d
    )


def main():
    divs = divisors(P)
    normalizer = sum(selberg(e) for e in divs if e <= Z)
    lam = {d: optimal_weight(d, normalizer) for d in divs}

    print(f"P = {P} (primes {PRIMES}), z = {Z}, nu q = 1/q")
    print(f"normalizer = {normalizer} = {float(normalizer):.6f}")
    print()
    print(f"{'d':>4}  {'lambda_d':>12}  {'lambdaSquared_d':>16}")
    for d in divs:
        print(f"{d:>4}  {float(lam[d]):>12.6f}  {float(lambda_squared(lam, divs, d)):>16.6f}")

    mx_lam = max(abs(lam[d]) for d in divs)
    worst_d = max(divs, key=lambda d: abs(lambda_squared(lam, divs, d)))
    worst = lambda_squared(lam, divs, worst_d)
    print()
    print(f"max |lambda_d|        = {float(mx_lam):.6f}   (<= 1 holds)")
    print(f"max |lambdaSquared_d| = {float(abs(worst)):.6f} at d = {worst_d}  = {worst}")
    print()
    print("CONCLUSION: |lambdaSquared| <= 1 is FALSE.")
    print(f"      at d = {worst_d}: lambda_5*lambda_7 + lambda_7*lambda_5 = "
          f"{float(lam[5] * lam[7] + lam[7] * lam[5]):.6f} (lam_35 = lam_105 = 0 since 35 > z).")
    print("      So hlam must be stated at the optimalWeight level (proved: abs_optimalWeight_le_one).")


if __name__ == "__main__":
    main()
