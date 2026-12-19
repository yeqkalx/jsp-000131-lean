#!/usr/bin/env python3
"""Scan 3- and 4-element bases with elements up to N (containing 3, 4 or 5) at k=1, Y=2^24.

Usage: python3 scan34.py [N] [MAXENT] [OUT]

Writes a JSON pool file (default /tmp/scan34.json) with one entry per working base:
dict(D0, k, Y, E, entries, m, U0).
"""
import os, sys, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from findbase import analyse
from itertools import combinations

N = int(sys.argv[1]) if len(sys.argv) > 1 else 30
MAXENT = int(sys.argv[2]) if len(sys.argv) > 2 else 12000
OUTJSON = sys.argv[3] if len(sys.argv) > 3 else '/tmp/scan34.json'
Y = 1 << 24
MAXM = 34

out = []
t0 = time.time()
cnt = 0
for r in (3, 4):
    for comb in combinations(range(3, N + 1), r):
        if not (3 in comb or 4 in comb or 5 in comb):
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
        print('OK D0=%s E=%d entries=%d m=%d nlab=%d [%.0fs]'
              % (sorted(D), b['E'], b['entries'], b['m'], b['nlab'], time.time() - t0),
              flush=True)
        if len(out) % 20 == 0:
            json.dump(out, open(OUTJSON, 'w'))
json.dump(out, open(OUTJSON, 'w'))
print('working bases: %d (scanned %d, %.0fs)' % (len(out), cnt, time.time() - t0), flush=True)
