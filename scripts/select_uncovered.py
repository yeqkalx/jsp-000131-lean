#!/usr/bin/env python3
"""Select extra k=1 bases covering the tuples that the verified certificates miss.

Usage: python3 select_uncovered.py UNCOVERED_JSON BUDGET MAXE MAXENT OUT_SPEC [POOL_JSON ...]

`UNCOVERED_JSON` is the list written by `coverage.py`; the pool files are the scans produced by
`scan34.py` / `scan5.py` / `scan.py`.  Bases that already have a certificate in the repository are
skipped, and the greedy loop maximises the number of newly covered tuples.
"""
import json
import os
import re
import sys
from fractions import Fraction
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, os.pardir, 'Erdos124', 'Paper')
UNC = sys.argv[1]
BUDGET = int(sys.argv[2])
MAXE = int(sys.argv[3])
MAXENT = int(sys.argv[4])
OUTSPEC = sys.argv[5]
POOLS = sys.argv[6:]

existing = {}
for f in sorted(os.listdir(OUT)):
    m = re.match(r'Sec27_Base(\d+)\.lean$', f)
    if not m:
        continue
    s = open(os.path.join(OUT, f)).read()
    d0 = [int(x) for x in re.search(r'def D₀ : Finset ℕ := \{([^}]*)\}', s).group(1).split(',')]
    existing[frozenset(d0)] = True

pool = {}
for f in POOLS:
    if not os.path.exists(f):
        print('missing pool file %s' % f)
        continue
    for c in json.load(open(f)):
        d0 = frozenset(c['D0'])
        if d0 in existing or d0 in pool:
            continue
        if c['entries'] > MAXENT or c['E'] > MAXE:
            continue
        pool[d0] = c
print('pool: %d' % len(pool), flush=True)

unc = [frozenset(u) for u in json.load(open(UNC))]
print('uncovered tuples: %d' % len(unc), flush=True)


def sigma(D):
    return sum(Fraction(1, d - 1) for d in D)


def B(D):
    return sum(Fraction(d, d - 1) for d in D)


sizes = sorted({len(d0) for d0 in pool})
covers = {}
for i, D in enumerate(unc):
    sg = sigma(D)
    b = B(D)
    for r in sizes:
        if r > len(D):
            break
        for sub in combinations(sorted(D), r):
            c = pool.get(frozenset(sub))
            if c is None:
                continue
            if b + 2 * c['E'] - 1 <= c['Y'] * (sg - 1):
                covers.setdefault(frozenset(sub), set()).add(i)
print('bases with at least one hit: %d' % len(covers), flush=True)

remaining = set(range(len(unc)))
new = []
while len(new) < BUDGET and remaining:
    best = None
    for d0, idxs in covers.items():
        gain = len(idxs & remaining)
        if gain == 0:
            continue
        key = (gain, -pool[d0]['E'], -pool[d0]['entries'])
        if best is None or key > best[0]:
            best = (key, d0, gain)
    if best is None:
        break
    key, d0, gain = best
    new.append((d0, pool[d0]))
    remaining -= covers[d0]
    print('pick %s E=%d entries=%d gain=%d remaining=%d'
          % (sorted(d0), pool[d0]['E'], pool[d0]['entries'], gain, len(remaining)), flush=True)

print('still uncovered: %d of %d' % (len(remaining), len(unc)))
tseen = set()
for f in sorted(os.listdir(OUT)):
    m = re.match(r'Sec27_Base(\d+)\.lean$', f)
    if m:
        tseen.add(m.group(1))
specs = []
for d0, c in new:
    t = ''.join(str(d) for d in sorted(d0))
    while t in tseen or os.path.exists(os.path.join(OUT, 'Sec27_Base%s.lean' % t)):
        t += 'x'
    tseen.add(t)
    Yv = c['Y']
    J = max(next(j for j in range(1, 60) if d ** j >= Yv) for d in sorted(d0))
    specs.append(dict(tag=t, D0=sorted(d0), k=1, Y=Yv, E=c['E'], J=J, extras=[], U0=c['U0']))
json.dump(specs, open(OUTSPEC, 'w'))
print('wrote %s with %d bases' % (OUTSPEC, len(specs)), flush=True)
