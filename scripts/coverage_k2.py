#!/usr/bin/env python3
"""Measure the coverage of the verified k = 2 certificates.

Usage: python3 cov_k2.py [N] [MAXLEN]

A tuple D counts as covered when a verified k = 2 certificate has D₀ ⊆ D and the capacity
inequality B_D(2) + 2E - 1 <= Y (sigma(D) - 1) holds.
"""
import math
import os
import re
import sys
from fractions import Fraction
from itertools import combinations

ROOT = '/home/kxy/code/jsp-000131-lean'
OUT = os.path.join(ROOT, 'Erdos124', 'Paper')
BUILD = os.path.join(ROOT, '.lake', 'build', 'lib', 'lean', 'Erdos124', 'Paper')

bases = {}
pending = 0
for f in sorted(os.listdir(OUT)):
    m = re.match(r'Sec27_Base(\d+)K2\.lean$', f)
    if not m:
        continue
    if not os.path.exists(os.path.join(BUILD, 'Sec27_Base%sK2.olean' % m.group(1))):
        pending += 1
        continue
    s = open(os.path.join(OUT, f)).read()
    d0 = [int(x) for x in re.search(r'def D₀ : Finset ℕ := \{([^}]*)\}', s).group(1).split(',')]
    E = int(re.search(r'def E : ℕ := (\d+)', s).group(1))
    Y = int(re.search(r'def Y : ℕ := (\d+)', s).group(1))
    bases[frozenset(d0)] = (m.group(1), E, Y)
print('verified k=2 bases: %d (%d without an object file)' % (len(bases), pending), flush=True)

sizes = sorted({len(d0) for d0 in bases})


def sigma(D):
    return sum(Fraction(1, d - 1) for d in D)


def B2(D):
    return sum(Fraction(d * d, d - 1) for d in D)


def covered(D, sg, b):
    for r in sizes:
        if r > len(D):
            break
        for sub in combinations(sorted(D), r):
            hit = bases.get(frozenset(sub))
            if hit is None:
                continue
            tag, E, Y = hit
            if b + 2 * E - 1 <= Y * (sg - 1):
                return tag
    return None


N = int(sys.argv[1]) if len(sys.argv) > 1 else 21
MAXLEN = int(sys.argv[2]) if len(sys.argv) > 2 else 6
tot = 0
cov = 0
by_size = {}
unc = []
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
        if covered(D, sg, B2(D)):
            cov += 1
            st[1] += 1
        else:
            unc.append(sorted(D))
    print('  ... size %d done (total %d, covered %d)' % (r, tot, cov), flush=True)
print('supercritical gcd-1 tuples with elements <= %d, size <= %d: %d' % (N, MAXLEN, tot))
print('covered: %d (%.2f%%), uncovered: %d' % (cov, 100.0 * cov / max(tot, 1), len(unc)))
for r in sorted(by_size):
    t, c = by_size[r]
    print('  size %d: %d / %d (%.2f%%)' % (r, c, t, 100.0 * c / max(t, 1)))
print('uncovered sample:', unc[:15])
