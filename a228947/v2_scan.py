"""Support/exponent scan with the exact 2-adic valuation filter.

Checks necessary conditions for sigma(m^2)=m^2+phi(m^2):
  ratio window, m | sigma(m^2), mod 2^omega(m), and
  v2(sigma(m^2)-m^2) == v2(phi(m)).
Also excludes squarefree and square-of-squarefree shapes (Iannucci Thm 6).
Only a probe, not a proof.
"""
from fractions import Fraction
from itertools import combinations
import sys

def primes_upto(n):
    return [p for p in range(3, n + 1, 2)
            if all(p % q for q in range(3, int(p ** 0.5) + 1, 2))]

def sigma_factor(p, e):
    return Fraction(p ** (2 * e + 1) - 1, p ** (2 * e) * (p - 1))

def sigma_p_sq(p, e):
    return (p ** (2 * e + 1) - 1) // (p - 1)

def v2(n):
    return (n & -n).bit_length() - 1 if n else 10**9

def scan_support(S, emax):
    r = Fraction(1, 1)
    for p in S:
        r *= Fraction(p - 1, p)
    if r >= Fraction(618034, 1000000):
        return []
    rhs = 1 + r
    L1 = Fraction(1, 1)
    for p in S:
        L1 *= sigma_factor(p, 1)
    if L1 > rhs:
        return []
    k = len(S)
    mod = 1 << k
    hits = []
    def rec(i, cur, exps):
        if i == k:
            if all(e == 1 for e in exps) or all(e == 2 for e in exps):
                return
            m = 1; sig = 1; phi = 1
            for p, e in zip(S, exps):
                m *= p ** e
                sig *= sigma_p_sq(p, e)
                phi *= (p - 1) * p ** (e - 1)
            if sig % m != 0 or (sig - m * m) % mod != 0:
                return
            if v2(sig - m * m) != v2(phi):
                return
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
    # usage: v2_scan.py k maxp emax must_include_3
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    maxp = int(sys.argv[2]) if len(sys.argv) > 2 else 80
    emax = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    must3 = (sys.argv[4] == '1') if len(sys.argv) > 4 else True
    ps = [p for p in primes_upto(maxp) if p not in (5, 7)]
    if must3:
        ps = [p for p in ps if p != 3]
        candidates = [(3,) + rest for rest in combinations(ps, k - 1)]
    else:
        candidates = list(combinations(ps, k))
    hits = []
    tested = 0
    for S in candidates:
        tested += 1
        hits += scan_support(S, emax)
    print(f"k={k} maxp={maxp} emax={emax} supports={tested} hits={len(hits)}")
    for h in hits[:20]:
        print(h)

if __name__ == '__main__':
    main()