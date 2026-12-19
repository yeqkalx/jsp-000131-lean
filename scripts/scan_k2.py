#!/usr/bin/env python3
"""Search and select k = 2 certificates for the tuples they still miss.

Usage: python3 scan_k2.py OUT_SPEC [BUDGET] [MAXE] [MAXENT] [N] [MAXLEN]

The script analyses every 4- and 5-element base in `{3..N}` at the cutoff `k = 2` and the caps
`2^24` and `2^26`, keeps the configurations with `E <= MAXE` and at most `MAXENT` mask entries,
and greedily selects the bases that cover the most supercritical gcd-1 tuples.
"""
import json
import math
import os
import re
import sys
from fractions import Fraction
from itertools import combinations
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import findbase  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, 'Erdos124', 'Paper')
OUTSPEC = sys.argv[1]
BUDGET = int(sys.argv[2]) if len(sys.argv) > 2 else 200
MAXE = int(sys.argv[3]) if len(sys.argv) > 3 else 7455
MAXENT = int(sys.argv[4]) if len(sys.argv) > 4 else 12000
N = int(sys.argv[5]) if len(sys.argv) > 5 else 21
MAXLEN = int(sys.argv[6]) if len(sys.argv) > 6 else 6
CAPS = [1 << 24, 1 << 26, 1 << 28]

existing = set()
existing_certs = {}
tseen = set()
for f in sorted(os.listdir(OUT)):
    m = re.match(r'Sec27_Base(\d+)K2\.lean$', f)
    if not m:
        continue
    tseen.add(m.group(1))
    s = open(os.path.join(OUT, f)).read()
    mm = re.search(r'def D₀ : Finset ℕ := \{([^}]*)\}', s)
    if mm:
        d0 = frozenset(int(x) for x in mm.group(1).split(','))
        existing.add(d0)
        existing_certs[d0] = (int(re.search(r'def E : ℕ := (\d+)', s).group(1)),
                              int(re.search(r'def Y : ℕ := (\d+)', s).group(1)))
print('k=2 certificates in the repository: %d' % len(existing), flush=True)


def work(d0):
    res = []
    for Y in CAPS:
        try:
            c = findbase.analyse_minE(d0, 2, Y, MAXENT, MAXE)
        except Exception:
            c = None
        if c is None:
            continue
        res.append(dict(D=sorted(d0), k=2, Y=Y, E=c['E'], entries=c['entries'], m=c['m'],
                        nlab=c['nlab'], U0=[list(p) for p in c['U0']]))
    return res


def sigma(D):
    return sum(Fraction(1, d - 1) for d in D)


def B2(D):
    return sum(Fraction(d * d, d - 1) for d in D)


cands = []
for r in (4, 5):
    for comb in combinations(range(3, N + 1), r):
        k = frozenset(comb)
        if k not in existing:
            cands.append(list(comb))
print('candidate bases: %d' % len(cands), flush=True)

pool = {}
with Pool(8) as p:
    for res in p.imap_unordered(work, cands, chunksize=16):
        for c in res:
            key = frozenset(c['D'])
            cur = pool.get(key)
            if cur is None or c['E'] < cur['E']:
                pool[key] = c
print('bases with a certificate: %d' % len(pool), flush=True)

unc = []
for r in range(1, MAXLEN + 1):
    for comb in combinations(range(3, N + 1), r):
        sg = sigma(comb)
        if sg <= 1:
            continue
        g = 0
        for d in comb:
            g = math.gcd(g, d)
        if g != 1:
            continue
        unc.append((comb, sg, B2(comb)))
print('supercritical gcd-1 tuples: %d' % len(unc), flush=True)

sizes = sorted({len(k) for k in pool})
covers = {}
for i, (D, sg, b) in enumerate(unc):
    for r in sizes:
        if r > len(D):
            break
        for sub in combinations(D, r):
            c = pool.get(frozenset(sub))
            if c is None:
                continue
            if b + 2 * c['E'] - 1 <= c['Y'] * (sg - 1):
                covers.setdefault(frozenset(sub), set()).add(i)
print('bases that cover something: %d' % len(covers), flush=True)

covered0 = set()
sizes0 = sorted({len(k) for k in existing_certs})
for i, (D, sg, b) in enumerate(unc):
    for r in sizes0:
        if r > len(D):
            break
        for sub in combinations(D, r):
            c = existing_certs.get(frozenset(sub))
            if c is None:
                continue
            if b + 2 * c[0] - 1 <= c[1] * (sg - 1):
                covered0.add(i)
                break
        if i in covered0:
            break
print('already covered by the repository: %d of %d' % (len(covered0), len(unc)), flush=True)

remaining = set(range(len(unc))) - covered0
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
    _, d0, gain = best
    new.append((d0, pool[d0]))
    remaining -= covers[d0]
    print('pick %s E=%d entries=%d gain=%d remaining=%d'
          % (sorted(d0), pool[d0]['E'], pool[d0]['entries'], gain, len(remaining)), flush=True)

print('covered by the new certificates: %d of %d (%.2f%%)'
      % (len(unc) - len(remaining), len(unc), 100.0 * (len(unc) - len(remaining)) / max(len(unc), 1)),
      flush=True)

specs = []
for d0, c in new:
    t = ''.join(str(d) for d in sorted(d0))
    while t in tseen or os.path.exists(os.path.join(OUT, 'Sec27_Base%sK2.lean' % t)):
        t += 'x'
    tseen.add(t)
    J = max(next(j for j in range(1, 80) if d ** j >= c['Y']) for d in sorted(d0))
    specs.append(dict(tag=t, D0=sorted(d0), k=2, Y=c['Y'], E=c['E'], J=J, extras=[], U0=c['U0']))
json.dump(specs, open(OUTSPEC, 'w'))
print('wrote %s with %d bases' % (OUTSPEC, len(specs)), flush=True)
