#!/usr/bin/env python3
"""Enumerate minimal sigma>1 tuples and emit verified seed/margin configurations.

For each candidate D0 and cap Y:
  labels  = {(d,j) : d in D0, 1 <= j, d^j < Y}
  C0      = total weight
  E       = smallest edge with [E, C0-E] contained in the subset sums
  gap     = Y + 2E <= C0 + 2
  sigma   = sum 1/(d-1)  (must be > 1)
  B       = sum d/(d-1)
  W0      = ceil((B + 2E - 1)/(sigma-1))
  margin  = w + 2E <= S(w) + 1 for all w in [Y, W0)
            (checked at Y, W0-1 and the label weights in [Y, W0); also full range)
"""
from fractions import Fraction
from itertools import combinations
import sys

KNOWN = [
    {3,4,5}, {3,4,6}, {4,5,6,7,8}, {3,5,6,7}, {3,4,7,8},
    {4,5,6,8,10}, {4,5,6,8,11}, {3,4,8,10}, {4,5,7,8,10}, {4,6,7,9,10,11},
    {4,6,7,8,10,11}, {3,6,7,9,11}, {4,5,7,8,9}, {3,6,7,10,11}, {3,6,8,9,10},
    {4,5,6,7,9}, {3,6,9,10,11}, {3,5,9,10,11}, {3,6,8,10,11}, {4,5,8,9,10,11},
    {4,5,6,8,9}, {4,6,7,8,9,10}, {4,6,8,9,10,11}, {4,6,7,8,9,11}, {3,7,8,10,11},
]


def labels(D, k, w):
    out = []
    for d in sorted(D):
        j = k
        while d ** j < w:
            out.append((d, j))
            j += 1
    return out


def wt(p):
    return p[0] ** p[1]


def reach_set(ws):
    r = {0}
    for x in ws:
        r |= {v + x for v in r}
    return r


def sym_edge(ws, C0):
    r = reach_set(ws)
    present = [False] * (C0 + 1)
    for v in r:
        if v <= C0:
            present[v] = True
    # nxt_missing[e] = smallest missing m >= e (or C0+1 if none)
    nxt = [C0 + 1] * (C0 + 2)
    nxt[C0 + 1] = C0 + 1
    for n in range(C0, -1, -1):
        nxt[n] = n if not present[n] else nxt[n + 1]
    for E in range(1, C0 // 2 + 1):
        if nxt[E] > C0 - E:
            return E
    return None


def S(D, k, w):
    return sum(wt(p) for p in labels(D, k, w))


def sigma(D):
    return sum(Fraction(1, d - 1) for d in D)


def Bof(D, k):
    return sum(Fraction(d ** k, d - 1) for d in D)


def ceil_frac(f):
    n, d = f.numerator, f.denominator
    return -((-n) // d)


def config(D, Y, k=1, max_labels=8):
    L = labels(D, k, Y)
    if not L or len(L) > max_labels:
        return None
    ws = [wt(p) for p in L]
    C0 = sum(ws)
    E = sym_edge(ws, C0)
    if E is None:
        return None
    if Y + 2 * E > C0 + 2:
        return None
    sg = sigma(D)
    if sg <= 1:
        return None
    B = Bof(D, k)
    W0 = ceil_frac((B + 2 * E - 1) / (sg - 1))
    if W0 <= Y:
        return None
    # check points
    Lw = labels(D, k, W0)
    pts = sorted({Y, W0 - 1} | {wt(p) for p in Lw if Y <= wt(p) < W0})
    bad = [w for w in pts if w + 2 * E > S(D, k, w) + 1]
    if bad:
        return None
    # full range verification (cheap only for small ranges; the check points above
    # are provably sufficient, this is a belt-and-braces check)
    if W0 - Y <= 3000:
        full_bad = [w for w in range(Y, W0) if w + 2 * E > S(D, k, w) + 1]
        if full_bad:
            return None
    return dict(D=sorted(D), Y=Y, E=E, C0=C0, labels=L, weights=ws, sigma=sg, B=B,
                W0=W0, pts=pts, Spts=[S(D, k, w) for w in pts], npts=len(pts))


def minimal_sigma_gt_one(D):
    sg = sigma(D)
    if sg <= 1:
        return False
    for i in range(len(D)):
        sub = set(D) - {sorted(D)[i]}
        if sigma(sub) > 1:
            return False
    return True


def covered(D):
    s = set(D)
    return any(k.issubset(s) for k in KNOWN)


CAPS = [16, 25, 27, 32, 36, 49, 64, 81, 100, 121, 125, 128, 216, 243, 256, 343,
        512, 625, 729, 1024, 1296, 2048, 2401, 3125, 4096]


def main():
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    SMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    found = []
    for size in range(2, SMAX + 1):
        for combo in combinations(range(3, NMAX + 1), size):
            D = set(combo)
            if covered(D):
                continue
            if not minimal_sigma_gt_one(D):
                continue
            best = None
            for Y in CAPS:
                c = config(D, Y)
                if c is None:
                    continue
                key = (len(c['labels']), c['npts'], c['W0'])
                if best is None or key < best[0]:
                    best = (key, c)
            if best is not None:
                found.append(best)
    found.sort(key=lambda t: (len(t[1]['D']), t[0]))
    print(f"# {len(found)} candidates")
    for key, c in found:
        print(f"D0={c['D']} Y={c['Y']} E={c['E']} C0={c['C0']} W0={c['W0']} "
              f"npts={c['npts']} nlab={len(c['labels'])} "
              f"sigma={c['sigma']} B={c['B']}")
        print(f"   labels={c['labels']}")
        print(f"   weights={c['weights']}")
        print(f"   pts={c['pts']}")
        print(f"   S={list(zip(c['pts'], c['Spts']))}")


if __name__ == '__main__':
    main()
