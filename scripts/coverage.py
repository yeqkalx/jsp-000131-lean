#!/usr/bin/env python3
"""Measure how many supercritical gcd-1 tuples are covered by the verified base seeds.

Usage: python3 coverage.py [N] [MAXLEN]

A tuple D counts as covered when some verified certificate has D₀ ⊆ D and satisfies the
capacity inequality B_D(1) + 2E − 1 ≤ Y·(σ(D) − 1) of `erdos124_of_bases`.
"""
import os, sys, re, math, json
from itertools import combinations
from fractions import Fraction

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir, 'Erdos124', 'Paper')
BUILD = os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir, '.lake', 'build',
                     'lib', 'lean', 'Erdos124', 'Paper')

bases = {}
pending = 0
for f in sorted(os.listdir(OUT)):
    m = re.match(r'Sec27_Base(\d+)\.lean$', f)
    if not m:
        continue
    if not os.path.exists(os.path.join(BUILD, 'Sec27_Base%s.olean' % m.group(1))):
        pending += 1
        continue
    s = open(os.path.join(OUT, f)).read()
    d0 = [int(x) for x in re.search(r'def D₀ : Finset ℕ := \{([^}]*)\}', s).group(1).split(',')]
    E = int(re.search(r'def E : ℕ := (\d+)', s).group(1))
    Yv = int(re.search(r'def Y : ℕ := (\d+)', s).group(1))
    bases[frozenset(d0)] = (m.group(1), E, Yv)
print('verified k=1 bases: %d (%d files without a compiled object file are ignored)'
      % (len(bases), pending), flush=True)

sizes = sorted({len(d0) for d0 in bases})
print('base sizes: %s' % sizes, flush=True)

def sigma(D):
    return sum(Fraction(1, d - 1) for d in D)

def B(D):
    return sum(Fraction(d, d - 1) for d in D)

def covered(D, sg, b):
    for r in sizes:
        if r > len(D):
            break
        for sub in combinations(sorted(D), r):
            hit = bases.get(frozenset(sub))
            if hit is None:
                continue
            tag, E, Yv = hit
            if b + 2 * E - 1 <= Yv * (sg - 1):
                return tag
    return None

N = int(sys.argv[1]) if len(sys.argv) > 1 else 20
MAXLEN = int(sys.argv[2]) if len(sys.argv) > 2 else 6
tot = 0
cov = 0
unc = []
by_size = {}
for r in range(1, MAXLEN + 1):
    for comb in combinations(range(3, N + 1), r):
        D = set(comb)
        sg = sigma(D)
        if sg <= 1:
            continue
        g = 0
        for d in D:
            g = math.gcd(g, d)
        if g != 1:
            continue
        tot += 1
        st = by_size.setdefault(r, [0, 0])
        st[0] += 1
        c = covered(D, sg, B(D))
        if c:
            cov += 1
            st[1] += 1
        else:
            unc.append((sorted(D), str(sg)))
    print('  ... size %d done (total %d, covered %d)' % (r, tot, cov), flush=True)
print('supercritical gcd-1 tuples with elements <= %d, size <= %d: %d' % (N, MAXLEN, tot))
print('covered: %d (%.1f%%), uncovered: %d' % (cov, 100.0 * cov / max(tot, 1), len(unc)))
for r in sorted(by_size):
    t, c = by_size[r]
    print('  size %d: %d / %d (%.1f%%)' % (r, c, t, 100.0 * c / max(t, 1)))
unc.sort(key=lambda x: (len(x[0]), x[0]))
print('uncovered sample:', [u[0] for u in unc[:25]])
json.dump([u[0] for u in unc], open('/tmp/uncovered_%d_%d.json' % (N, MAXLEN), 'w'))
