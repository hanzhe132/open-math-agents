"""Scan exponent vectors on small prime supports for A228947 necessary conditions.

Unlike probe.py (linear in m), this enumerates supports/exponents directly, so it can
inspect huge m whose support is small. It is still only a probe, not a proof.
"""
from fractions import Fraction
from itertools import combinations

def primes_upto(n):
    return [p for p in range(3, n + 1, 2) if all(p % q for q in range(3, int(p ** 0.5) + 1, 2))]

def sigma_factor(p, e):
    return Fraction(p ** (2 * e + 1) - 1, p ** (2 * e) * (p - 1))

def sigma_p_sq(p, e):
    return (p ** (2 * e + 1) - 1) // (p - 1)

def scan_support(S, emax=10):
    r = Fraction(1, 1)
    for p in S:
        r *= Fraction(p - 1, p)
    rhs = 1 + r
    if r >= Fraction(618034, 1000000):
        return []
    L1 = Fraction(1, 1)
    for p in S:
        L1 *= sigma_factor(p, 1)
    if L1 > rhs:
        return []
    hits = []
    def rec(i, cur, exps):
        if i == len(S):
            if all(e == 1 for e in exps) or all(e == 2 for e in exps):
                return
            # Necessary conditions: ratio window already holds (cur < rhs);
            # check m | sigma(m^2), mod 16, and golden ratio upper bound.
            m = 1; sig = 1
            for p, e in zip(S, exps):
                m *= p ** e
                sig *= sigma_p_sq(p, e)
            if sig % m == 0 and (sig - m * m) % 16 == 0:
                # ratio sig / m^2 < alpha
                if Fraction(sig, m * m) < Fraction(1618033, 1000000):
                    hits.append((S, tuple(exps), m))
            return
        p = S[i]
        for e in range(1, emax + 1):
            f = sigma_factor(p, e)
            if cur * f > rhs:
                break
            rec(i + 1, cur * f, exps + [e])
    rec(0, Fraction(1, 1), [])
    return hits

def main():
    ps = [p for p in primes_upto(80) if p not in (5, 7)]
    ps = [p for p in ps if p <= 50]
    total = 0
    hits = []
    for S in combinations(ps, 4):
        if 3 not in S:
            continue
        total += 1
        hits += scan_support(S)
    print("supports", total, "necessary-condition hits", len(hits))
    for h in hits[:20]:
        print(h)

if __name__ == "__main__":
    main()