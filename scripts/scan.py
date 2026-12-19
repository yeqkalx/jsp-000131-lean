#!/usr/bin/env python3
"""Scan candidate bases (2..5 elements from 3..N) at k=1, Y=2^24 for seed configurations."""
import os, sys, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import labels as G
from findbase import analyse
from itertools import combinations
from fractions import Fraction

N = int(sys.argv[1]) if len(sys.argv) > 1 else 20
RMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 5
MAXENT = int(sys.argv[3]) if len(sys.argv) > 3 else 30000
Y = 1 << 24
MAXM = 34

out = []
t0 = time.time()
cnt = 0
for r in range(2, RMAX + 1):
    for comb in combinations(range(3, N + 1), r):
        D = set(comb)
        cnt += 1
        try:
            b = analyse(D, 1, Y, maxm=MAXM)
        except Exception as ex:
            print('ERR', sorted(D), ex, flush=True)
            continue
        if b is None or b['entries'] > MAXENT:
            continue
        sg = sum(Fraction(1, d - 1) for d in D)
        out.append(dict(D0=sorted(D), k=1, Y=Y, E=b['E'], entries=b['entries'],
                        m=b['m'], U0=[list(p) for p in b['U0']], sigma=str(sg)))
        print('OK D0=%s E=%d entries=%d m=%d sigma=%s  [%.0fs]'
              % (sorted(D), b['E'], b['entries'], b['m'], sg, time.time() - t0), flush=True)
json.dump(out, open('/tmp/scanbig.json', 'w'))
print('total working bases: %d  (scanned %d, %.0fs)' % (len(out), cnt, time.time() - t0), flush=True)
