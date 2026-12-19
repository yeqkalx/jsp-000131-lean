# Certificate pipeline

The files `Erdos124/Paper/Sec27_Base<tag>.lean` (cutoff `k = 1`) and
`Erdos124/Paper/Sec27_Base<tag>K2.lean` (cutoff `k = 2`) are *generated and machine-checked*
certificates.  Each one proves Erdős 124 for its cutoff for **every** tuple `D ⊇ D₀` with
`σ(D) > 1` and the capacity inequality `Y·(σ(D) − 1) ≥ B_D(k) + 2·E − 1`.  This directory holds
the Python programs that search for the certificates; nothing here is part of the Lean build.

## What a certificate contains

For a base `D₀`, a cutoff `k` and a cap `Y`, the labels are the pairs `(d, j)` with `d ∈ D₀`,
`j ≥ k` and `d ^ j < Y`; their weight is `d ^ j`.  A certificate consists of

* a subset `U₀` of the smallest labels whose subset sums cover the whole interval
  `[E, ∑U₀ − E]` — recorded as a **mask table**, one entry per integer of the interval;
* the **chain** condition `w + 2E ≤ (∑_{q < w} q) + 1` for every label outside `U₀`
  (`Erdos124.interval_propagation` then extends the interval to all subset sums);
* the **gap** condition `Y + 2E ≤ ∑_{labels below Y} + 1`.

All three are checked in Lean by `decide` (`no native_decide`); the mask table is split into
blocks of 1024 entries to stay inside the recursion limit.

## Programs

| file | role |
| --- | --- |
| `labels.py` | label enumeration, weights, `σ`, `B_D(k)` |
| `findbase.py` | `analyse(D, k, Y)`: searches for `U₀`, `E`, the chain and the gap; `analyse_minE(D, k, Y, maxent, maxe)` returns the admissible configuration with the smallest edge `E` |
| `scan.py` | scans all bases of `2..RMAX` elements in `3..N` at `k = 1`, writes `/tmp/scanbig.json` |
| `scan34.py` | scans 3- and 4-element bases in `3..N` containing 3, 4 or 5, writes `/tmp/scan34.json` |
| `scan5.py` | the same for 5-element bases containing 3 or 4, writes `/tmp/scan5_30.json` |
| `select.py` | greedy selection of the bases that cover the most supercritical tuples; writes `/tmp/spec_new.json` |
| `select_uncovered.py` | the same greedy selection, but driven by the list of tuples that `coverage.py` still reports as uncovered |
| `scan_uncovered.py` | searches certificates for *all* sub-bases of the tuples no pool base covers, at the caps `2^24`, `2^26`, `2^28` |
| `genbase.py` | emits one `Sec27_Base<tag>.lean` per selected base |
| `gencollect.py` | regenerates `Erdos124/Paper/Sec27_Bases.lean` from the files present |
| `coverage.py` | measures which supercritical gcd-1 tuples are covered by the **verified** files |
| `scan_k2.py` | scans the 4- and 5-element bases at the cutoff `k = 2`, at the caps `2^24`, `2^26`, `2^28`, and selects the bases that cover the most supercritical tuples |
| `coverage_k2.py` | the `k = 2` analogue of `coverage.py` |
| `gen_small3.py` | emits `Erdos124/Paper/Sec27_Small*.lean`: the covering of the small tuples checked **inside Lean**, split into chunks |

The cap `Y` matters twice.  The seed interval `[E, ∑U₀ − E]` is determined by the smallest labels
and is essentially independent of `Y`, so the mask table has the same size for every cap; but the
capacity inequality `Y·(σ(D) − 1) ≥ B_D(k) + 2·E − 1` that a tuple has to satisfy is `4×` easier
at `Y = 2^28` than at `Y = 2^26`.  `scan_k2.py` therefore searches all three caps and keeps, for
each base, the configuration with the smallest `E` inside the compilable window
(`entries ≤ MAXENT`, `E ≤ MAXE`).

## Typical run

```bash
python3 scripts/scan34.py 30 12000 /tmp/scan34.json          # search (~3 min)
python3 scripts/select.py 30 6 80 12000 100000 /tmp/scan34.json
python3 scripts/genbase.py /tmp/spec_new.json                # emit the Lean files
# compile them one at a time (each needs up to ~4.5 GB of RAM)
for t in $(python3 -c "import json;print(' '.join(x['tag'] for x in json.load(open('/tmp/spec_new.json'))))"); do
  lake env lean -o .lake/build/lib/lean/Erdos124/Paper/Sec27_Base$t.olean \
    Erdos124/Paper/Sec27_Base$t.lean
done
python3 scripts/gencollect.py                                # regenerate the collection
lake env lean Erdos124/Paper/Sec27_Main.lean                 # re-check the consequences
python3 scripts/coverage.py 30 6                             # measure the coverage
```

`coverage.py` only counts certificates that are present as Lean files **and** have a compiled
object file, so a tuple is reported as covered exactly when a Lean-checked base proves it (up to
the capacity inequality, which is a purely arithmetic side condition on `D`).  For the same reason
`gencollect.py` skips certificates whose object file is missing, so the generated collection always
type-checks.

## The small-range theorem

`gen_small3.py` replaces the Python enumeration of `coverage.py` by a Lean proof for a smaller
range.  Two families of tuples are covered: `D ⊆ {3..N1}` with at most `MAXLEN1` elements and
`D ⊆ {3..N2}` with at most `MAXLEN2` elements.  It emits

* `Sec27_SmallAux.lean` — the integer shadow `sigI D = L · σ(D)` (`L = lcm(1, …, N−1)`), the
  lemmas that translate `σ(D) ≥ 1 + 1/MDEN` into it (so that the kernel only does integer
  arithmetic), the bit-mask test `mask A &&& mask B = mask A → A ⊆ B` and the decomposition
  lemmas `tuple3 … tuple8`;
* `Sec27_SmallData<r>_<i>.lean` and `Sec27_SmallDataW<r>_<i>.lean` — one module per *chunk* of
  the tuples of size `r`, containing the list of bases that cover the tuples of the chunk
  (paired with their position in `baseList`) and the `decide` lemma that checks the covering.
  These modules import only `Sec27_SmallAux`, so they are light and compile one at a time;
* `Sec27_Small.lean` — the aggregator: it turns the bases into certificates of `baseList` and
  proves `erdos124_k1_of_small` and `erdos124_k1_of_small_wide`.

The chunks exist because the kernel enumerates the tuples as `a < b < c < ⋯` over nested
intervals and the whole family needs more memory than a 16 GB machine has; the split is by the
value of the first element and, for the larger sizes, of the second.  Each chunk is a separate
`lean` process, so the WHNF cache does not accumulate across the family.  `TARGET` is the
approximate number of tuples per chunk.

```bash
python3 scripts/gen_small3.py 20 8 1000 30 5 4000    # N1 MAXLEN1 MDEN N2 MAXLEN2 TARGET
# compile the chunks one at a time (each needs up to ~7 GB of RAM)
ls Erdos124/Paper/Sec27_SmallData*_*.lean | sed 's|Erdos124/Paper/||; s|\.lean$||' |
  while read m; do
    lake env lean -o ".lake/build/lib/lean/Erdos124/Paper/$m.olean" "Erdos124/Paper/$m.lean"
  done
lake env lean -o .lake/build/lib/lean/Erdos124/Paper/Sec27_Small.olean \
  Erdos124/Paper/Sec27_Small.lean
```

Do not compile the chunks with `lake build`: Lake starts one `lean` process per module with no
parallelism limit and the machine runs out of memory.

Closing the last tuples is a two-stage loop:

```bash
python3 scripts/coverage.py 30 7                                  # writes /tmp/uncovered_30_7.json
python3 scripts/select_uncovered.py /tmp/uncovered_30_7.json 200 2594 12000 /tmp/spec_unc.json \
  /tmp/scan5_30.json /tmp/scan30.json /tmp/scanbig.json           # greedy over the pools
python3 scripts/genbase.py /tmp/spec_unc.json                      # emit the Lean files
# ... compile them, regenerate the collection, measure again ...
python3 scripts/scan_uncovered.py /tmp/uncovered_30_7.json /tmp/spec_rest.json /tmp/spec_unc.json
python3 scripts/genbase.py /tmp/spec_rest.json                     # direct search for the leftovers
```

## Coverage

`coverage.py 30 6` reports 32860 of the 32860 supercritical gcd-1 tuples with elements at most `30` and at most `6`
elements, `coverage.py 30 7` reports 219913 of the 219913 with at most `7` elements and `coverage.py 30 8` reports 1063364 of the 1063364
with at most `8` elements.  A tuple counts as covered when a Lean-checked certificate of the
repository is contained in it and its capacity inequality holds.

`coverage_k2.py 21 6` reports 3244 of the 7630 such tuples at the cutoff `k = 2`.

The last tuples of a range are closed by `scan_uncovered.py`, which searches certificates for *all*
sub-bases of the tuples that no pool base covers, at the caps `2^24`, `2^26` and `2^28`.
