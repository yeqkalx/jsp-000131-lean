#!/usr/bin/env python3
"""Search certificates directly for the tuples that no pool base covers.

Usage: python3 scan_uncovered.py UNCOVERED_JSON OUT_SPEC [SPEC_JSON ...]

For every tuple of the list the script tries **all** sub-bases of size `3..|D|` and the caps
`2^24, 2^26, 2^28`, keeps the certificate with the smallest edge `E` that satisfies the capacity
inequality of the tuple, and writes the result as a spec for `genbase.py`.  The `SPEC_JSON` files
are certificates that are already scheduled, and their bases are skipped.
"""
import json
import os
import re
import sys
from fractions import Fraction
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import findbase  # noqa: E402

OUT = os.path.join(HERE, os.pardir, 'Erdos124', 'Paper')
UNC = sys.argv[1]
OUTSPEC = sys.argv[2]
CAPS = [1 << 24, 1 << 26, 1 << 28]
MAXENT = 12000
MAXE = 2594

existing = set()
for f in os.listdir(OUT):
    if f.startswith('Sec27_Base') and f.endswith('.lean'):
        s = open(os.path.join(OUT, f)).read()
        m = re.search(r'def D₀ : Finset ℕ := \{([^}]*)\}', s)
        if m:
            existing.add(frozenset(int(x) for x in m.group(1).split(',')))
for sp in sys.argv[3:]:
    for c in json.load(open(sp)):
        existing.add(frozenset(c['D0']))
print('excluded bases: %d' % len(existing), flush=True)

unc = [tuple(u) for u in json.load(open(UNC))]
print('tuples: %d' % len(unc), flush=True)


def sigma(D):
    return sum(Fraction(1, d - 1) for d in D)


def B1(D):
    return sum(Fraction(d, d - 1) for d in D)


found = {}
for D in unc:
    sg = sigma(D)
    b = B1(D)
    best = None
    for r in range(3, len(D) + 1):
        for sub in combinations(sorted(D), r):
            key = frozenset(sub)
            if key in existing or key in found:
                continue
            for Y in CAPS:
                try:
                    c = findbase.analyse(sorted(sub), 1, Y)
                except Exception:
                    c = None
                if c is None or c['entries'] > MAXENT or c['E'] > MAXE:
                    continue
                if (b + 2 * c['E'] - 1) / (sg - 1) <= Y:
                    if best is None or c['E'] < best[1]['E']:
                        best = (key, c, Y)
                    break
        if best is not None and r >= 5:
            break
    if best is not None:
        key, c, Y = best
        found[key] = (c, Y)
        print('D=%s -> base %s Y=%d E=%d entries=%d' % (sorted(D), sorted(key), Y, c['E'], c['entries']),
              flush=True)
    else:
        print('D=%s -> NONE' % sorted(D), flush=True)

tseen = set()
for f in os.listdir(OUT):
    if f.startswith('Sec27_Base') and f.endswith('.lean'):
        tseen.add(f[len('Sec27_Base'):-len('.lean')])
specs = []
for key, (c, Y) in sorted(found.items(), key=lambda kv: sorted(kv[0])):
    d0 = sorted(key)
    t = ''.join(str(d) for d in d0)
    while t in tseen:
        t += 'x'
    tseen.add(t)
    J = max(next(j for j in range(1, 80) if d ** j >= Y) for d in d0)
    specs.append(dict(tag=t, D0=d0, k=1, Y=Y, E=c['E'], J=J, extras=[], U0=c['U0']))
json.dump(specs, open(OUTSPEC, 'w'))
print('wrote %s with %d bases' % (OUTSPEC, len(specs)), flush=True)
