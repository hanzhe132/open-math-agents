import sys
from math import prod

def sieve_spf(n):
    spf = list(range(n + 1))
    if n >= 1:
        spf[1] = 1
    i = 2
    while i * i <= n:
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf

def factor(x, spf):
    fac = {}
    while x > 1:
        p = spf[x]
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        fac[p] = e
    return fac

def sigma_p_sq(p, e):
    # sigma(p^(2e))
    return (p ** (2 * e + 1) - 1) // (p - 1)

def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    spf = sieve_spf(N)
    total = 0
    div_survivors = []
    mod16_survivors = []
    for m in range(3, N + 1, 2):
        fac = factor(m, spf)
        if len(fac) < 4:
            continue
        total += 1
        # exclude trivial Iannucci shapes: squarefree or square of squarefree
        exps = list(fac.values())
        if all(e == 1 for e in exps):
            continue
        if all(e == 2 for e in exps):
            continue
        phi = 1
        for p, e in fac.items():
            phi *= (p - 1) * p ** (e - 1)
        sig = 1
        for p, e in fac.items():
            sig *= sigma_p_sq(p, e)
        phi_sq = m * phi
        if sig == m * m + phi_sq:
            print("FOUND SOLUTION", m, fac)
        if sig % m == 0:
            div_survivors.append((m, fac, sig))
            if (sig - m * m) % 16 == 0:
                mod16_survivors.append((m, fac))
    print(f"N={N}, odd m with omega>=4 (excluding squarefree / square-of-squarefree): {total}")
    print(f"m | sigma(m^2) survivors: {len(div_survivors)}")
    print(f"also sigma(m^2) == m^2 (mod 16): {len(mod16_survivors)}")
    print("first 30 mod16 survivors:")
    for m, fac in mod16_survivors[:30]:
        print("  ", m, fac)

if __name__ == "__main__":
    main()