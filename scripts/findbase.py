#!/usr/bin/env python3
"""Scan (base, k, Y) for prefix cover + STRICT chain + gap, using bitmask subset sums."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import labels as G

CAPS = [1 << 20, 1 << 22, 1 << 24, 1 << 26, 1 << 28, 1 << 30]


def analyse(D, k, Y, maxm=26):
    L = sorted(G.labels(set(D), k, Y), key=lambda p: (G.wt(p), p))
    ws = [G.wt(p) for p in L]
    n = len(ws)
    if n == 0:
        return None
    C0 = sum(ws)
    strict = [sum(x for x in ws if x < w) for w in ws]
    best = None
    r = 1
    C = 0
    for m in range(1, min(n, maxm) + 1):
        w = ws[m - 1]
        r = r | (r << w)
        C += w
        if C < 2:
            continue
        full = (1 << (C + 1)) - 1
        missing = (~r) & full
        half = C // 2
        low = missing & ((1 << (half + 1)) - 1)
        a = low.bit_length() - 1 if low else -1          # largest missing <= C//2
        hi = missing >> (half + 1)
        b = (half + 1 + ((hi & -hi).bit_length() - 1)) if hi else C + 1  # smallest missing > C//2
        e = max(a, C - b) + 1
        if e < 1:
            e = 1
        if 2 * e > C:
            continue
        chain = all(ws[i] + 2 * e <= strict[i] + 1 for i in range(m, n))
        gap = (Y + 2 * e <= C0 + 1)
        if chain and gap:
            ent = C - 2 * e + 1
            if best is None or ent < best['entries']:
                best = dict(D=sorted(D), k=k, Y=Y, m=m, E=e, C=C, entries=ent, C0=C0,
                            nlab=n, U0=L[:m], labels=L)
    return best


def analyse_minE(D, k, Y, maxent, maxe, maxm=64):
    """The configuration with the **smallest** edge `E` among those that stay inside the
    compilable window `entries <= maxent` and `E <= maxe`.

    `analyse` minimises `entries` instead, which is the wrong objective for coverage: the
    covering inequality `B_D(k) + 2E − 1 ≤ Y·(σ(D) − 1)` improves with a smaller `E`, and a
    smaller `E` is obtained by taking a longer prefix `U₀`, at the price of a larger table.
    Since `entries = C − 2E + 1` and `E ≤ maxe`, every admissible configuration has
    `C ≤ maxent + 2·maxe`, so the loop stops as soon as `C` exceeds that bound.
    """
    L = sorted(G.labels(set(D), k, Y), key=lambda p: (G.wt(p), p))
    ws = [G.wt(p) for p in L]
    n = len(ws)
    if n == 0:
        return None
    C0 = sum(ws)
    strict = [sum(x for x in ws if x < w) for w in ws]
    Climit = maxent + 2 * maxe
    best = None
    r = 1
    C = 0
    for m in range(1, min(n, maxm) + 1):
        w = ws[m - 1]
        C += w
        if C > Climit:
            break
        r = r | (r << w)
        if C < 2:
            continue
        full = (1 << (C + 1)) - 1
        missing = (~r) & full
        half = C // 2
        low = missing & ((1 << (half + 1)) - 1)
        a = low.bit_length() - 1 if low else -1          # largest missing <= C//2
        hi = missing >> (half + 1)
        b = (half + 1 + ((hi & -hi).bit_length() - 1)) if hi else C + 1  # smallest missing > C//2
        e = max(a, C - b) + 1
        if e < 1:
            e = 1
        if e > maxe or 2 * e > C:
            continue
        ent = C - 2 * e + 1
        if ent > maxent:
            continue
        chain = all(ws[i] + 2 * e <= strict[i] + 1 for i in range(m, n))
        gap = (Y + 2 * e <= C0 + 1)
        if chain and gap:
            if best is None or e < best['E']:
                best = dict(D=sorted(D), k=k, Y=Y, m=m, E=e, C=C, entries=ent, C0=C0,
                            nlab=n, U0=L[:m], labels=L)
    return best


if __name__ == '__main__':
    spec = eval(sys.argv[1])
    ks = eval(sys.argv[2]) if len(sys.argv) > 2 else [1]
    caps = eval(sys.argv[3]) if len(sys.argv) > 3 else CAPS
    for D in spec:
        for k in ks:
            found = False
            for Y in caps:
                b = analyse(D, k, Y)
                if b:
                    found = True
                    print('D0=%s k=%d Y=%d nlab=%d m=%d E=%d C_U0=%d entries=%d C0=%d'
                          % (b['D'], k, Y, b['nlab'], b['m'], b['E'], b['C'], b['entries'], b['C0']),
                          flush=True)
                    print('   U0=%s' % b['U0'], flush=True)
            if not found:
                print('D0=%s k=%d: NO CONFIG' % (D, k), flush=True)
