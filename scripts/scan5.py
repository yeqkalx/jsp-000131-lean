#!/usr/bin/env python3
"""Scan 5-element bases with elements up to N containing 3 or 4 at k=1, Y=2^24.

Usage: python3 scan5.py [N] [MAXENT] [OUT]
"""
import os, sys, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from findbase import analyse
from itertools import combinations

N = int(sys.argv[1]) if len(sys.argv) > 1 else 30
MAXENT = int(sys.argv[2]) if len(sys.argv) > 2 else 12000
OUTJSON = sys.argv[3] if len(sys.argv) > 3 else '/tmp/scan5_30.json'
Y = 1 << 24
MAXM = 34

out = []
t0 = time.time()
cnt = 0
for comb in combinations(range(3, N + 1), 5):
    if not (3 in comb or 4 in comb):
        continue
    D = set(comb)
    cnt += 1
    try:
        b = analyse(D, 1, Y, maxm=MAXM)
    except Exception as ex:
        print('ERR', sorted(D), ex, flush=True)
        continue
    if b is None or b['entries'] > MAXENT:
        continue
    out.append(dict(D0=sorted(D), k=1, Y=Y, E=b['E'], entries=b['entries'], m=b['m'],
                    U0=[list(p) for p in b['U0']]))
    if len(out) % 20 == 0:
        json.dump(out, open(OUTJSON, 'w'))
        print('... %d found, %d scanned [%.0fs]' % (len(out), cnt, time.time() - t0), flush=True)
json.dump(out, open(OUTJSON, 'w'))
print('working bases: %d (scanned %d, %.0fs)' % (len(out), cnt, time.time() - t0), flush=True)
