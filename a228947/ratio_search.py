"""Exact rational search over prime supports/exponents for sigma(m^2)/m^2 = 1 + phi(m)/m.

This does not enumerate m; it enumerates prime supports and allowable exponents using
monotonicity of factor(p,e) = sigma(p^(2e))/p^(2e), so it can rule supports whose
smallest realizing m is larger than a linear search bound.
"""
import sys
from fractions import Fraction
from itertools import combinations

def primes_upto(n):
    return [p for p in range(3, n + 1, 2) if all(p % q for q in range(3, int(p ** 0.5) + 1, 2))]

def factor(p, e):
    # sigma(p^(2e))/p^(2e)
    return Fraction(p ** (2 * e + 1) - 1, p ** (2 * e) * (p - 1))

def search_support(S, report, emax=8):
    r = Fraction(1, 1)
    for p in S:
        r *= Fraction(p - 1, p)
    rhs = 1 + r
    if rhs >= Fraction(1618033, 1000000):  # loose alpha filter, exact below not needed
        pass
    if r >= Fraction(618034, 1000000):
        return 0
    # minimal exponent 1
    L1 = Fraction(1, 1)
    for p in S:
        L1 *= factor(p, 1)
    if L1 >= rhs:
        return 0
    # enumerate exponent tuples with product < rhs
    count = 0
    def rec(i, cur, exps):
        nonlocal count
        if i == len(S):
            if cur == rhs:
                report.append((S, tuple(exps)))
            return
        p = S[i]
        e = 1
        f = factor(p, e)
        while e <= emax and cur * f < rhs:
            rec(i + 1, cur * f, exps + [e])
            e += 1
            f = factor(p, e)
    rec(0, Fraction(1, 1), [])
    return 1

def main():
    maxp = int(sys.argv[1]) if len(sys.argv) > 1 else 80
    kmax = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    ps = primes_upto(maxp)
    report = []
    checked = 0
    for k in range(4, kmax + 1):
        for S in combinations(ps, k):
            # cheap float filter
            r = 1.0; L = 1.0
            for p in S:
                r *= 1 - 1 / p
                L *= 1 + 1 / p + 1 / (p * p)
            if r >= 0.618034 or L >= 1 + r:
                continue
            checked += 1
            search_support(S, report)
    print(f"maxp={maxp} kmax={kmax} supports_checked={checked} equality_hits={len(report)}")
    for S, exps in report[:20]:
        print("HIT", S, exps)

if __name__ == "__main__":
    main()