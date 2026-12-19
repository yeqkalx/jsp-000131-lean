#!/usr/bin/env python3
"""Greedy selection of additional k=1 base seeds.

Usage: python3 select.py [N] [MAXLEN] [BUDGET] [MAXENT] [MAXE] pool.json [pool2.json ...]

The pool files are the JSON lists written by scan.py / scan34.py: each entry is a dict with
D0, k, Y, E, entries, m and U0 (the mask-table labels).  Bases already present in
Erdos124/Paper are skipped, and the selected ones are written to /tmp/spec_new.json in the
format expected by genbase.py.
"""
import os, sys, json, math, re
from itertools import combinations
from fractions import Fraction

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir, 'Erdos124', 'Paper')
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20
MAXLEN = int(sys.argv[2]) if len(sys.argv) > 2 else 6
BUDGET = int(sys.argv[3]) if len(sys.argv) > 3 else 120
MAXENT = int(sys.argv[4]) if len(sys.argv) > 4 else 12000
MAXE = int(sys.argv[5]) if len(sys.argv) > 5 else 100000
POOLS = sys.argv[6:] or ['/tmp/scanbig.json', '/tmp/scanbig2.json']

existing = []
for f in sorted(os.listdir(OUT)):
    m = re.match(r'Sec27_Base(\d+)\.lean$', f)
    if not m:
        continue
    s = open(os.path.join(OUT, f)).read()
    d0 = [int(x) for x in re.search(r'def D₀ : Finset ℕ := \{([^}]*)\}', s).group(1).split(',')]
    E = int(re.search(r'def E : ℕ := (\d+)', s).group(1))
    Yv = int(re.search(r'def Y : ℕ := (\d+)', s).group(1))
    existing.append((m.group(1), tuple(sorted(d0)), E, Yv))
print('existing bases: %d' % len(existing), flush=True)

pool = []
seen = set(d0 for _, d0, _, _ in existing)
for f in POOLS:
    if not os.path.exists(f):
        print('missing pool file %s' % f)
        continue
    for c in json.load(open(f)):
        d0 = tuple(sorted(c['D0']))
        if d0 in seen:
            continue
        if c['entries'] > MAXENT or c['E'] > MAXE:
            continue
        seen.add(d0)
        pool.append((d0, c['E'], c['Y'], c))
print('pool: %d' % len(pool), flush=True)

def sigma(D):
    return sum(Fraction(1, d - 1) for d in D)

def B(D, k=1):
    return sum(Fraction(d ** k, d - 1) for d in D)

universe = []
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
        universe.append((frozenset(D), sg, B(D)))
print('universe: %d' % len(universe), flush=True)

def covers(d0, E, Yv, D, sg, b):
    return set(d0) <= D and b + 2 * E - 1 <= Yv * (sg - 1)

cov = set()
for tag, d0, E, Yv in existing:
    for i, (D, sg, b) in enumerate(universe):
        if covers(d0, E, Yv, D, sg, b):
            cov.add(i)
print('covered by existing: %d (%.1f%%)' % (len(cov), 100.0 * len(cov) / len(universe)),
      flush=True)

covsets = {}
for idx, (d0, E, Yv, cfg) in enumerate(pool):
    cs = set()
    for i, (D, sg, b) in enumerate(universe):
        if covers(d0, E, Yv, D, sg, b):
            cs.add(i)
    covsets[idx] = cs
print('precomputed %d coverage sets' % len(covsets), flush=True)

new = []
remaining = set(range(len(pool)))
while len(new) < BUDGET:
    best = None
    for idx in remaining:
        d0, E, Yv, cfg = pool[idx]
        gain = len(covsets[idx] - cov)
        if gain == 0:
            continue
        key = (gain, -E, -cfg['entries'])
        if best is None or key > best[0]:
            best = (key, idx, gain)
    if best is None:
        break
    key, idx, gain = best
    d0, E, Yv, cfg = pool[idx]
    remaining.discard(idx)
    new.append((d0, E, Yv, cfg))
    cov |= covsets[idx]
    print('pick %s E=%d entries=%d gain=%d total=%d (%.1f%%)'
          % (list(d0), E, cfg['entries'], gain, len(cov), 100.0 * len(cov) / len(universe)),
          flush=True)

print('final coverage: %d / %d (%.1f%%)' % (len(cov), len(universe), 100.0 * len(cov) / len(universe)))
specs = []
tseen = set(tag for tag, _, _, _ in existing)
for d0, E, Yv, cfg in new:
    t = ''.join(str(d) for d in d0)
    while t in tseen or os.path.exists(os.path.join(OUT, 'Sec27_Base%s.lean' % t)):
        t += 'x'
    tseen.add(t)
    J = max(next(j for j in range(1, 60) if d ** j >= Yv) for d in d0)
    specs.append(dict(tag=t, D0=list(d0), k=1, Y=Yv, E=E, J=J, extras=[], U0=cfg['U0']))
json.dump(specs, open('/tmp/spec_new.json', 'w'))
print('wrote /tmp/spec_new.json with %d bases' % len(specs), flush=True)
