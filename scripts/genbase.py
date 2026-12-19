#!/usr/bin/env python3
"""Emit Lean files instantiating Erdos124.Paper.Extend.erdos124_of_base_k.

Usage: python3 genbase.py '<spec json>'
spec entry: dict(tag, D0, k, Y, E, U0, extras)
"""
import os, sys, json, os
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import labels as G

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir, 'Erdos124', 'Paper')
CHUNK = 64
BLOCK = 1024


def fmt_list(xs, per=10, indent='   '):
    out = []
    for i in range(0, len(xs), per):
        out.append(indent + ', '.join(str(x) for x in xs[i:i + per]))
    return ',\n'.join(out)


def fmt_pairs(ls, per=5, indent='   '):
    out = []
    for i in range(0, len(ls), per):
        out.append(indent + ', '.join('(%d, %d)' % p for p in ls[i:i + per]))
    return ',\n'.join(out)


def mask_table(ls, E, CU):
    ws = [G.wt(p) for p in ls]
    n = len(ws)
    best = {}
    for m in range(1 << n):
        s = 0
        for i in range(n):
            if (m >> i) & 1:
                s += ws[i]
        if s not in best:
            best[s] = m
    tab = []
    for t in range(E, CU - E + 1):
        if t not in best:
            raise SystemExit('missing sum %d' % t)
        tab.append(best[t])
    return tab


def frac_str(f):
    return '%d / %d' % (f.numerator, f.denominator)


def emit(spec):
    tag = spec['tag']
    D0 = spec['D0']
    k = spec['k']
    Y = spec['Y']
    E = spec['E']
    U0 = [tuple(p) for p in spec['U0']]
    extras = spec.get('extras', [])
    J = spec['J']

    D0s = set(D0)
    all_lab = sorted(G.labels(D0s, k, Y), key=lambda p: (G.wt(p), p))
    ws_all = [G.wt(p) for p in all_lab]
    C0 = sum(ws_all)
    assert set(U0) <= set(all_lab), 'U0 not a subset of the row'
    assert len(set(U0)) == len(U0)
    CU = sum(G.wt(p) for p in U0)
    for p in all_lab:
        if p in U0:
            continue
        w = G.wt(p)
        s = sum(q for q in ws_all if q < w)
        assert w + 2 * E <= s + 1, ('chain fails at', p, w, s)
    assert Y + 2 * E <= C0 + 1, ('gap fails', Y + 2 * E, C0 + 1)
    assert all(d ** J >= Y for d in D0), 'J too small'
    tab = mask_table(U0, E, CU)
    nlab = len(all_lab)
    nent = len(tab)
    hi = CU - E
    chunks = [tab[i:i + CHUNK] for i in range(0, nent, CHUNK)]
    lo_c = [E + CHUNK * i for i in range(len(chunks))]
    ktag = '' if k == 1 else 'K%d' % k
    fname = 'Sec27_Base%s%s.lean' % (tag, ktag)
    ns = 'Base%s%s' % (tag, ktag)

    # concrete instance
    D1 = sorted(D0s | set(extras))
    sg1 = sum(Fraction(1, d - 1) for d in D1)
    B1 = sum(Fraction(d ** k, d - 1) for d in D1)
    inst_ok = sg1 > 1 and B1 + 2 * E - 1 <= Y * (sg1 - 1)

    L = []
    A = L.append
    A('import Erdos124.Paper.Sec27_Extend')
    A('')
    A('/-!')
    A('# One base seed, infinitely many tuples: `D₀ = {%s}`, `k = %d`' % (
        ', '.join(str(d) for d in sorted(D0)), k))
    A('')
    A('This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base')
    A('`D₀ = {%s}` and the cutoff `k = %d` at the cap `Y = %d`.  The seed certificate is a' % (
        ', '.join(str(d) for d in sorted(D0)), k, Y))
    A('mask table with `%d` entries for the `%d` smallest labels of the row; the remaining' % (
        nent, len(U0)))
    A('`%d` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked' % (
        nlab - len(U0)))
    A('once by `decide`).')
    A('')
    A('The result is Erdős 124 for `k = %d` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)' % k)
    A('with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·%d − 1`; no condition is imposed on the' % E)
    A('extra rows of `D`.' + ('  The tuple `{%s}` is recorded as a concrete instance.'
                              % ', '.join(str(d) for d in D1) if extras else ''))
    A('')
    A('No `sorry`, `admit`, custom axiom or `native_decide` is used.')
    A('-/')
    A('')
    A('open Filter')
    A('open scoped Pointwise')
    A('')
    A('namespace Erdos124.Paper.%s' % ns)
    A('')
    A('open Erdos124')
    A('open Erdos124.Paper')
    A('open Erdos124.Paper.Extend')
    A('')
    A('/-- The base tuple. -/')
    A('def D₀ : Finset ℕ := {%s}' % ', '.join(str(d) for d in sorted(D0)))
    A('')
    A('/-- The cap. -/')
    A('def Y : ℕ := %d' % Y)
    A('')
    A('/-- The edge of the seed interval. -/')
    A('def E : ℕ := %d' % E)
    A('')
    A('/-- The mask-table labels. -/')
    A('def lsU : List (ℕ × ℕ) :=\n  [%s]' % fmt_pairs(U0))
    A('')
    A('/-- The full label row below `Y`. -/')
    A('def lsAll : List (ℕ × ℕ) :=\n  [%s]' % fmt_pairs(all_lab))
    A('')
    A('theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide')
    A('')
    A('theorem D₀_nonempty : D₀.Nonempty := by decide')
    A('')
    A('theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ %d := by decide' % J)
    A('')
    A('theorem bound_Y : ∀ p, p.1 ∈ D₀ → %d ≤ p.2 → labelWeight p < Y → p.2 < %d := by' % (k, J))
    A('  intro p h1 _ h3')
    A('  by_contra h')
    A('  have hle : p.1 ^ %d ≤ p.1 ^ p.2 :=' % J)
    A('    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)')
    A('  have := pow_ge p.1 h1')
    A('  unfold labelWeight at h3')
    A('  omega')
    A('')
    A('theorem labelsBelow_Y : labelsBelow D₀ %d Y =' % k)
    A('    (D₀ ×ˢ Finset.range %d).filter (fun p ↦ %d ≤ p.2 ∧ labelWeight p < Y) :=' % (J, k))
    A('  labelsBelow_eq_of_range bound_Y (by decide)')
    A('')
    A('theorem labelsBelow_eq : labelsBelow D₀ %d Y = lsAll.toFinset := by' % k)
    A('  rw [labelsBelow_Y]; decide')
    A('')
    A('theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ %d Y := by' % k)
    A('  rw [labelsBelow_eq]; decide')
    A('')
    A('theorem lsU_nodup : lsU.Nodup := by decide')
    A('')
    A('theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = %d + %d := by decide' % (hi, E))
    A('')
    A('set_option maxRecDepth 400000 in')
    A('def M : List (List ℕ) :=')
    for i, ch in enumerate(chunks):
        sep = '  [ ' if i == 0 else '  , '
        A('%s[%s]' % (sep, fmt_list(ch, per=12, indent='     ')))
    A('  ]')
    A('')
    A('def getMask (i : ℕ) : ℕ := (M.getD (i / %d) []).getD (i %% %d) 0' % (CHUNK, CHUNK))
    A('')
    blocks = [(BLOCK * b, min(BLOCK * (b + 1), nent)) for b in range((nent + BLOCK - 1) // BLOCK)]
    for b, (blo, bhi) in enumerate(blocks):
        A('set_option maxRecDepth 400000 in')
        A('theorem M_ok_%d : ∀ i ∈ Finset.Ico %d %d,' % (b, blo, bhi))
        A('    maskSum lsU (getMask i) = i + %d := by decide' % E)
        A('')
    A('theorem M_ok : ∀ i ∈ Finset.range %d,' % nent)
    A('    maskSum lsU (getMask i) = i + %d := by' % E)
    A('  intro i hi')
    A('  have hi\' : i < %d := Finset.mem_range.mp hi' % nent)
    for b, (blo, bhi) in enumerate(blocks):
        if b == len(blocks) - 1:
            A('  · exact M_ok_%d i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)' % b)
        else:
            A('  by_cases h%d : i < %d' % (b, bhi))
            A('  · exact M_ok_%d i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)' % b)
    A('')
    A('theorem tab : ∀ n, %d ≤ n → n ≤ %d → ∃ m, maskSum lsU m = n := by' % (E, hi))
    A('  intro n h1 h2')
    A('  refine ⟨getMask (n - %d), ?_⟩' % E)
    A('  have h := M_ok (n - %d) (Finset.mem_range.mpr (by omega))' % E)
    A('  omega')
    A('')
    A('theorem coverU : ∀ n, %d ≤ n → n + %d ≤ ∑ q ∈ lsU.toFinset, labelWeight q →' % (E, E))
    A('    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=')
    A('  seed_of_maskTable_finset lsU_nodup capU rfl tab')
    A('')
    A('theorem chain : ∀ p ∈ labelsBelow D₀ %d Y \\ lsU.toFinset, labelWeight p + 2 * %d ≤' % (k, E))
    A('    (∑ q ∈ (labelsBelow D₀ %d Y).filter (fun q ↦ labelWeight q < labelWeight p),' % k)
    A('      labelWeight q) + 1 := by')
    A('  rw [labelsBelow_eq]; decide')
    A('')
    A('theorem gap : Y + 2 * %d ≤ (∑ q ∈ labelsBelow D₀ %d Y, labelWeight q) + 1 := by' % (E, k))
    A('  rw [labelsBelow_eq]; decide')
    A('')
    A('/-- **Erdős 124 (`k = %d`) for every supercritical tuple containing `D₀`.** -/' % k)
    A('theorem erdos124_of_contains {D : Finset ℕ}')
    A('    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)')
    A('    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)')
    A('    (hW : (∑ d ∈ D, (d ^ %d : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (%d : ℚ) - 1 ≤' % (k, E))
    A('      (%d : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :' % Y)
    A('    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d %d := by' % k)
    A('  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := %d) (U₀ := lsU.toFinset)' % k)
    A('    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)')
    A('    U₀_sub coverU chain gap hσ hW')
    if inst_ok:
        A('')
        A('/-- A concrete instance: `D = {%s}`. -/' % ', '.join(str(d) for d in D1))
        A('def D₁ : Finset ℕ := {%s}' % ', '.join(str(d) for d in D1))
        A('')
        A('theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = %s := by' % frac_str(sg1))
        A('  unfold D₁; norm_num')
        A('')
        A('theorem B_D₁ : ∑ d ∈ D₁, (d ^ %d : ℚ) * (d - 1 : ℚ)⁻¹ = %s := by' % (k, frac_str(B1)))
        A('  unfold D₁; norm_num')
        A('')
        A('theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d %d := by' % k)
        A('  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_')
        A('  · rw [sigma_D₁]; norm_num')
        A('  · rw [B_D₁, sigma_D₁]; norm_num')
    A('')
    A('end Erdos124.Paper.%s' % ns)
    A('')

    path = os.path.join(OUT, fname)
    with open(path, 'w') as f:
        f.write('\n'.join(L))
    print('wrote %s  nlab=%d nent=%d chunks=%d C0=%d CU=%d hi=%d'
          % (fname, nlab, nent, len(chunks), C0, CU, hi), flush=True)


if __name__ == '__main__':
    for spec in json.load(open(sys.argv[1])):
        emit(spec)
