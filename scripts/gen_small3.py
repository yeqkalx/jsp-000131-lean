#!/usr/bin/env python3
"""Emit the Lean modules that verify Erdős 124 (k = 1) for the small tuples inside Lean.

Two families of tuples are covered:

* family A: `D ⊆ {3..N1}` with at most `MAXLEN1` elements (`Sec27_SmallData<r>_<i>.lean`);
* family B: `D ⊆ {3..N2}` with at most `MAXLEN2` elements (`Sec27_SmallDataW<r>_<i>.lean`).

The tuples of size `r` are enumerated by the kernel as `a < b < c < ⋯` over nested intervals, which
is about three times cheaper than `Finset.powersetCard`.  Even so the enumeration of the whole
family needs more memory than a 16 GB machine has, so the tuples are split into *chunks* by the
value of their first (and, for the larger sizes, their second) element; each chunk is a separate
module, compiled in its own `lean` process, and the aggregator `Sec27_Small.lean` glues the chunks
together.

Usage: python3 gen_small3.py [N1] [MAXLEN1] [MDEN] [N2] [MAXLEN2] [TARGET]

Files:
  Erdos124/Paper/Sec27_SmallAux.lean          the integer shadow of sigma and its bridge lemmas
  Erdos124/Paper/Sec27_SmallData<r>_<i>.lean  family A, chunk `i` of the tuples of size `r`
  Erdos124/Paper/Sec27_SmallDataW<r>_<i>.lean family B, chunk `i` of the tuples of size `r`
  Erdos124/Paper/Sec27_Small.lean             the aggregator: the certificates and the theorems
"""
import math, os, re, sys
from fractions import Fraction
from itertools import combinations

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir)
OUT = os.path.join(ROOT, 'Erdos124', 'Paper')
BUILD = os.path.join(ROOT, '.lake', 'build', 'lib', 'lean', 'Erdos124', 'Paper')
N1 = int(sys.argv[1]) if len(sys.argv) > 1 else 20
MAXLEN1 = int(sys.argv[2]) if len(sys.argv) > 2 else 8
MDEN = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
N2 = int(sys.argv[4]) if len(sys.argv) > 4 else 30
MAXLEN2 = int(sys.argv[5]) if len(sys.argv) > 5 else 5
TARGET = int(sys.argv[6]) if len(sys.argv) > 6 else 6000
NMAX = max(N1, N2)
M = 1 + Fraction(1, MDEN)
LCM = 1
for x in range(1, NMAX):
    LCM = LCM * x // math.gcd(LCM, x)

# --- the certificates, in the order of `baseList` ----------------------------
certs = []          # (tag, D0)
for f in sorted(os.listdir(OUT)):
    m = re.match(r'Sec27_Base(\d+)\.lean$', f)
    if not m:
        continue
    if not os.path.exists(os.path.join(BUILD, 'Sec27_Base%s.olean' % m.group(1))):
        continue
    s = open(os.path.join(OUT, f)).read()
    d0 = [int(x) for x in re.search(r'def D₀ : Finset ℕ := \{([^}]*)\}', s).group(1).split(',')]
    certs.append((m.group(1), frozenset(d0)))
certs.sort(key=lambda x: (len(x[1]), x[0]))
index = {}
for i, (tag, d0) in enumerate(certs):
    index.setdefault(d0, i)
print('k=1 certificates: %d (distinct bases: %d)' % (len(certs), len(index)), flush=True)


def sigma(D):
    return sum(Fraction(1, d - 1) for d in D)


def emit_aux():
    L = []
    A = L.append
    A('import Erdos124.Paper.Sec27_Cert')
    A('')
    A('/-!')
    A('# The integer shadow of `σ`')
    A('')
    A('The covering of the small tuples is decided inside Lean.  Rational arithmetic is slow for the')
    A('kernel, so the modules `Sec27_SmallData*.lean` test the condition `σ(D) ≥ 1 + 1/%d` through' % MDEN)
    A('its integer shadow `sigI D = L · σ(D)` with `L = lcm(1, …, %d)`; this file proves the' % (NMAX - 1))
    A('equivalence.')
    A('')
    A('No `sorry`, `admit`, custom axiom or `native_decide` is used.')
    A('-/')
    A('')
    A('namespace Erdos124.Paper.Small')
    A('')
    A('open Erdos124')
    A('open Erdos124.Paper')
    A('')
    A('/-- `lcm(1, …, %d)`. -/' % (NMAX - 1))
    A('def L : ℕ := %d' % LCM)
    A('')
    A('/-- The integer shadow `L · σ(D)` of `σ(D) = ∑_{d ∈ D} 1 / (d − 1)`. -/')
    A('def sigI (D : Finset ℕ) : ℕ := ∑ d ∈ D, L / (d - 1)')
    A('')
    A('lemma dvd_L {d : ℕ} (hd3 : 3 ≤ d) (hdN : d ≤ %d) : (d - 1) ∣ L := by' % NMAX)
    A('  interval_cases d <;> decide')
    A('')
    A('lemma sigI_cast {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hmax : ∀ d ∈ D, d ≤ %d) :' % NMAX)
    A('    (sigI D : ℚ) = (L : ℚ) * ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by')
    A('  unfold sigI')
    A('  rw [Nat.cast_sum, Finset.mul_sum]')
    A('  refine Finset.sum_congr rfl fun d hd ↦ ?_')
    A('  have h3 : 3 ≤ d := hD d hd')
    A('  have hne : ((d - 1 : ℕ) : ℚ) ≠ 0 := by')
    A('    have : (0 : ℕ) < d - 1 := by omega')
    A('    exact_mod_cast this.ne\'')
    A('  rw [Nat.cast_div (dvd_L (hD d hd) (hmax d hd)) hne, div_eq_mul_inv]')
    A('  have hsub : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by')
    A('    rw [Nat.cast_sub (by omega : 1 ≤ d)]')
    A('    norm_num')
    A('  rw [hsub]')
    A('')
    A('/-- The integer shadow of `σ(D) ≥ 1 + 1/%d`. -/' % MDEN)
    A('lemma sigma_le_sigI {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hmax : ∀ d ∈ D, d ≤ %d)' % NMAX)
    A('    (hσ : 1 + 1 / %d ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) : %d * L ≤ %d * sigI D := by'
      % (MDEN, MDEN + 1, MDEN))
    A('  have h1 : ((%d * L : ℕ) : ℚ) ≤ ((%d * sigI D : ℕ) : ℚ) := by' % (MDEN + 1, MDEN))
    A('    push_cast')
    A('    rw [sigI_cast hD hmax]')
    A('    have h2 : (1 + 1 / %d : ℚ) * L ≤ L * ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by' % MDEN)
    A('      calc (1 + 1 / %d : ℚ) * L' % MDEN)
    A('          ≤ (∑ d ∈ D, (d - 1 : ℚ)⁻¹) * L :=')
    A('            mul_le_mul_of_nonneg_right hσ (by norm_num [L])')
    A('        _ = L * ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := mul_comm _ _')
    A('    calc (%d : ℚ) * L = %d * ((1 + 1 / %d) * L) := by ring' % (MDEN + 1, MDEN, MDEN))
    A('      _ ≤ %d * (L * ∑ d ∈ D, (d - 1 : ℚ)⁻¹) :=' % MDEN)
    A('          mul_le_mul_of_nonneg_left h2 (by norm_num)')
    A('  exact_mod_cast h1')
    A('')
    A('/-- The bit mask of a tuple: the `d`-th bit of `mask D` is set exactly when `d ∈ D`.  The')
    A('covering of the small tuples is decided with `mask p.1 &&& mask D = mask p.1`, which costs the')
    A('kernel one bitwise operation instead of a membership test for every element. -/')
    A('def mask (D : Finset ℕ) : ℕ := D.fold (· ||| ·) 0 (fun d => 2 ^ d)')
    A('')
    A('lemma testBit_mask (D : Finset ℕ) (x : ℕ) : (mask D).testBit x = decide (x ∈ D) := by')
    A('  induction D using Finset.induction_on with')
    A('  | empty => simp [mask]')
    A('  | insert a s ha ih =>')
    A('    have hfold : mask (insert a s) = 2 ^ a ||| mask s := by')
    A('      simp [mask, Finset.fold_insert ha]')
    A('    rw [hfold, Nat.testBit_or, Nat.testBit_two_pow, ih]')
    A('    by_cases h1 : a = x <;> by_cases h2 : x ∈ s <;> simp [h1, h2] <;> omega')
    A('')
    A('lemma subset_of_mask {A B : Finset ℕ} (h : mask A &&& mask B = mask A) : A ⊆ B := by')
    A('  intro x hx')
    A('  have h1 : (mask A).testBit x = true := by rw [testBit_mask]; simp [hx]')
    A('  have h2 : (mask A &&& mask B).testBit x = true := by rw [h]; exact h1')
    A('  rw [Nat.testBit_and, testBit_mask, testBit_mask] at h2')
    A('  simpa [hx] using h2')
    A('')
    A('/-- The smallest element of a nonempty tuple, and the tuple without it. -/')
    A('lemma exists_min {D : Finset ℕ} {n : ℕ} (h : D.card = n + 1) :')
    A('    ∃ a, a ∈ D ∧ (∀ x ∈ D, a ≤ x) ∧ (D.erase a).card = n := by')
    A('  have hne : D.Nonempty := Finset.card_pos.mp (by omega)')
    A('  refine ⟨D.min\' hne, Finset.min\'_mem D hne, fun x hx ↦ Finset.min\'_le D x hx, ?_⟩')
    A('  rw [Finset.card_erase_of_mem (Finset.min\'_mem D hne), h]')
    A('  omega')
    A('')
    for r in range(3, max(MAXLEN1, MAXLEN2) + 1):
        emit_tuple_lemma(A, r)
    A('end Erdos124.Paper.Small')
    A('')
    open(os.path.join(OUT, 'Sec27_SmallAux.lean'), 'w').write('\n'.join(L))


def emit_tuple_lemma(A, r):
    """`tuple<r>`: every `D` of size `r` is `{a₁, …, a_r}` for some `a₁ < ⋯ < a_r`."""
    vs = ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j'][:r]

    def tail_of(k):
        t = 'D'
        for j in range(k):
            t = '(%s).erase %s' % (t, vs[j])
        return t

    def wrap(k, X):
        return ''.join('insert %s (' % vs[j] for j in range(k)) + X + ')' * k

    def ctx_of(k):
        return 'fun s => ' + ''.join('insert %s (' % vs[j] for j in range(k)) + 's' + ')' * k

    A('/-- Every tuple of `%d` elements is `{a₁, …, a_%d}` for some `a₁ < ⋯ < a_%d`. -/' % (r, r, r))
    A('lemma tuple%d {D : Finset ℕ} (hcard : D.card = %d) :' % (r, r))
    A('    ∃ %s : ℕ, %s ∧ D = {%s} := by' % (' '.join(vs), ' ∧ '.join(
        '%s < %s' % (vs[i], vs[i + 1]) for i in range(r - 1)), ', '.join(vs)))
    for i in range(r - 1):
        A('  obtain ⟨%s, h%s, h%smin, h%d⟩ := exists_min %s'
          % (vs[i], vs[i], vs[i], i + 1, 'hcard' if i == 0 else 'h%d' % i))
    A('  obtain ⟨%s, h%s⟩ := Finset.card_eq_one.mp h%d' % (vs[r - 1], vs[r - 1], r - 1))
    A('  refine ⟨%s, %s, ?_⟩' % (', '.join(vs), ', '.join(['?_'] * (r - 1))))
    for i in range(r - 1):
        if i < r - 2:
            A('  · have hne : %s ≠ %s := (Finset.mem_erase.mp h%s).1.symm'
              % (vs[i], vs[i + 1], vs[i + 1]))
            A('    have hle : %s ≤ %s := h%smin %s (Finset.mem_of_mem_erase h%s)'
              % (vs[i], vs[i + 1], vs[i], vs[i + 1], vs[i + 1]))
        else:
            A('  · have hmem%s : %s ∈ %s := by rw [h%s]; simp'
              % (vs[i + 1], vs[i + 1], tail_of(r - 1), vs[i + 1]))
            A('    have hne : %s ≠ %s := (Finset.mem_erase.mp hmem%s).1.symm'
              % (vs[i], vs[i + 1], vs[i + 1]))
            A('    have hle : %s ≤ %s := h%smin %s (Finset.mem_of_mem_erase hmem%s)'
              % (vs[i], vs[i + 1], vs[i], vs[i + 1], vs[i + 1]))
        A('    omega')
    A('  · calc D = %s := (Finset.insert_erase h%s).symm' % (wrap(1, tail_of(1)), vs[0]))
    for i in range(1, r - 1):
        A('    _ = %s := congrArg (%s) (Finset.insert_erase h%s).symm'
          % (wrap(i + 1, tail_of(i + 1)), ctx_of(i), vs[i]))
    A('    _ = %s := congrArg (%s) h%s' % (wrap(r - 1, '{%s}' % vs[r - 1]), ctx_of(r - 1), vs[r - 1]))
    A('')


def emit_chunk(name, r, i, pairs, N, lo, hi, blo, bhi, clo, chi):
    vs = ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j'][:r]
    L = []
    A = L.append
    A('import Erdos124.Paper.Sec27_SmallAux')
    A('')
    A('/-!')
    A('# The covering of the tuples of size `%d` with elements at most `%d` (chunk `%d`)' % (r, N, i))
    A('')
    A('Every tuple `D ⊆ {3..%d}` with `%d` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/%d` whose smallest'
      % (N, r, MDEN))
    A('element lies in `{%d..%d}`%s%s contains one of the bases of'
      % (lo, hi,
         '' if blo is None else ', whose second element lies in `{%d..%d}`' % (blo, bhi),
         '' if clo is None else ', whose third element lies in `{%d..%d}`' % (clo, chi)))
    A('`coverPairs%s%d_%d`, paired with the position of the corresponding certificate in `baseList`.' % (name, r, i))
    A('The check is a `decide`.')
    A('')
    A('No `sorry`, `admit`, custom axiom or `native_decide` is used.')
    A('-/')
    A('')
    A('namespace Erdos124.Paper.Small')
    A('')
    A('open Erdos124')
    A('open Erdos124.Paper')
    A('')
    A('/-- The bases that cover the tuples of size `%d`, most useful first, with their index in'
      % r)
    A('`baseList`. -/')
    A('def coverPairs%s%d_%d : List (ℕ × ℕ) :=' % (name, r, i))
    if not pairs:
        A('  []')
    for k, (d0, idx) in enumerate(pairs):
        sep = '  [ ' if k == 0 else '  , '
        A('%s(%d, %d)' % (sep, sum(2 ** x for x in d0), idx))
    if pairs:
        A('  ]')
    A('')
    A('set_option maxRecDepth 400000 in')
    A('set_option maxHeartbeats 40000000 in')
    A('/-- Every tuple of size `%d` in `{3..%d}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/%d` contains one'
      % (r, N, MDEN))
    A('of the bases. -/')
    A('lemma small_ok%s%d_%d : ∀ a ∈ (Finset.Icc %d %d : Finset ℕ),' % (name, r, i, lo, hi))
    for k in range(1, r):
        A('    ∀ %s ∈ (Finset.Icc (%s + 1) %d : Finset ℕ),' % (vs[k], vs[k - 1], N))
        if k == 1 and blo is not None:
            A('    %d ≤ b → b ≤ %d →' % (blo, bhi))
        if k == 2 and clo is not None:
            A('    %d ≤ c → c ≤ %d →' % (clo, chi))
    tup = '{%s}' % ', '.join(vs)
    A('    (%s : Finset ℕ).gcd id = 1 → %d * L ≤ %d * sigI %s →' % (tup, MDEN + 1, MDEN, tup))
    A('    ∃ p ∈ coverPairs%s%d_%d, p.1 &&& mask %s = p.1 := by decide' % (name, r, i, tup))
    A('')
    A('end Erdos124.Paper.Small')
    A('')
    open(os.path.join(OUT, 'Sec27_SmallData%s%d_%d.lean' % (name, r, i)), 'w').write('\n'.join(L))


def emit_main(families, chunks):
    """families: list of (name, N, MAXLEN); chunks: {(name, r): [(lo, hi, blo, bhi)]}."""
    L = []
    A = L.append
    A('import Erdos124.Paper.Sec27_Main')
    for name, N, ml in families:
        for r in range(3, ml + 1):
            for i in range(len(chunks[(name, r)])):
                A('import Erdos124.Paper.Sec27_SmallData%s%d_%d' % (name, r, i))
    A('')
    A('/-!')
    A('# Erdős 124 (`k = 1`) for every small tuple, verified inside Lean')
    A('')
    A('`scripts/coverage.py` measures the covering of the verified base certificates by a Python')
    A('enumeration.  This file replaces that enumeration by a Lean proof for the small tuples: for')
    for name, N, ml in families:
        A('every `D ⊆ {3..%d}` with at most `%d` elements,' % (N, ml))
    A('`gcd D = 1` and `σ(D) ≥ 1 + 1/%d`, the modules `Sec27_SmallData*.lean` exhibit a verified base' % MDEN)
    A('certificate contained in `D`, and `Erdos124.Paper.Main.erdos124_k1_of_bases_concrete` turns')
    A('it into the theorem.')
    A('')
    A('No `sorry`, `admit`, custom axiom or `native_decide` is used.')
    A('-/')
    A('')
    A('open Filter')
    A('open scoped Pointwise')
    A('')
    A('namespace Erdos124.Paper.Small')
    A('')
    A('open Erdos124')
    A('open Erdos124.Paper')
    A('open Erdos124.Paper.Bases')
    A('')
    A('/-- Every element of a tuple is at least `3`, so `σ(D) ≤ |D| / 2`. -/')
    A('lemma sigma_le_card {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) :')
    A('    (∑ d ∈ D, (d - 1 : ℚ)⁻¹) ≤ (D.card : ℚ) / 2 := by')
    A('  have h : ∀ d ∈ D, (d - 1 : ℚ)⁻¹ ≤ (1 / 2 : ℚ) := by')
    A('    intro d hd')
    A('    have h3 : (3 : ℚ) ≤ d := by exact_mod_cast hD d hd')
    A('    have h2 : (2 : ℚ) ≤ (d : ℚ) - 1 := by linarith')
    A('    simpa using one_div_le_one_div_of_le (by norm_num) h2')
    A('  calc (∑ d ∈ D, (d - 1 : ℚ)⁻¹) ≤ ∑ _d ∈ D, (1 / 2 : ℚ) := Finset.sum_le_sum h')
    A('    _ = (D.card : ℚ) / 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring')
    A('')
    for name, N, ml in families:
        for r in range(3, ml + 1):
            for i in range(len(chunks[(name, r)])):
                A('set_option maxRecDepth 400000 in')
                A('set_option maxHeartbeats 40000000 in')
                A('/-- The masks of `coverPairs%s%d_%d` are the masks of the bases of the certificates at the'
                  % (name, r, i))
                A('recorded positions of `baseList`. -/')
                A('lemma cover%s%d_%d : ∀ p ∈ coverPairs%s%d_%d, (baseList[p.2]?).map (fun c => mask c.D₀) = some p.1 := by'
                  % (name, r, i, name, r, i))
                A('  decide')
                A('')
                A('lemma cover%s%d_%d_ex : ∀ p ∈ coverPairs%s%d_%d, ∃ c ∈ baseList, mask c.D₀ = p.1 := by'
                  % (name, r, i, name, r, i))
                A('  intro p hp')
                A('  have h := cover%s%d_%d p hp' % (name, r, i))
                A('  cases hq : baseList[p.2]? with')
                A('  | none => rw [hq] at h; simp at h')
                A('  | some c =>')
                A('    rw [hq] at h')
                A('    simp only [Option.map_some, Option.some.injEq] at h')
                A('    obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp hq')
                A('    exact ⟨baseList[p.2]\'hb, List.getElem_mem hb, h⟩')
                A('')
    for name, N, ml in families:
        thm = 'erdos124_k1_of_small' if name == '' else 'erdos124_k1_of_small_wide'
        A('set_option maxRecDepth 400000 in')
        A('set_option maxHeartbeats 8000000 in')
        A('/-- **Erdős 124 (`k = 1`) for every tuple of at most `%d` elements in `{3..%d}` with'
          % (ml, N))
        A('`gcd D = 1` and `σ(D) ≥ 1 + 1/%d`.** -/' % MDEN)
        A('theorem %s {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)' % thm)
        A('    (hmem : D ⊆ (Finset.Icc 3 %d : Finset ℕ)) (hcard : D.card ≤ %d) (hgcd : D.gcd id = 1)'
          % (N, ml))
        A('    (hσ : 1 + 1 / %d ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) :' % MDEN)
        A('    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by')
        A('  have hmax : ∀ d ∈ D, d ≤ %d := fun d hd ↦' % NMAX)
        A('    le_trans (Finset.mem_Icc.mp (hmem hd)).2 (by decide)')
        A('  have hσi : %d * L ≤ %d * sigI D := sigma_le_sigI hD hmax hσ' % (MDEN + 1, MDEN))
        A('  have hcard0 : %s := by' % ' ∨ '.join('D.card = %d' % r for r in range(ml + 1)))
        A('    have : D.card ≤ %d := hcard' % ml)
        A('    omega')
        A('  rcases hcard0 with ' + ' | '.join(['hk'] * (ml + 1)))
        for r in range(ml + 1):
            if r < 3:
                A('  · have hle := sigma_le_card hD')
                if r == 0:
                    A('    rw [Finset.card_eq_zero.mp hk] at hle hσ')
                    A('    simp at hle hσ')
                else:
                    A('    rw [hk] at hle')
                A('    linarith')
                continue
            vs = ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j'][:r]
            A('  · obtain ⟨%s, %s, rfl⟩ := tuple%d hk' % (', '.join(vs), ', '.join(
                'h%s%s' % (vs[k], vs[k + 1]) for k in range(r - 1)), r))
            A('    have ha3 : 3 ≤ a := (Finset.mem_Icc.mp (hmem (by simp))).1')
            A('    have h%sN : %s ≤ %d := (Finset.mem_Icc.mp (hmem (by simp))).2' % (vs[r - 1], vs[r - 1], N))
            for k in range(1, r):
                A('    have h%s : %s ∈ (Finset.Icc (%s + 1) %d : Finset ℕ) :='
                  % (vs[k], vs[k], vs[k - 1], N))
                A('      Finset.mem_Icc.mpr ⟨by omega, by omega⟩')
            cl = chunks[(name, r)]

            def chunk_lines(idx, c, pad):
                blo = c[2]
                clo = c[4]
                args = 'a (Finset.mem_Icc.mpr ⟨h1, h2⟩)'
                for k in range(1, r):
                    if k == 1 and blo is not None:
                        args += ' b hb h3 h4'
                    elif k == 2 and clo is not None:
                        args += ' c hc h5 h6'
                    else:
                        args += ' %s h%s' % (vs[k], vs[k])
                args += ' hgcd hσi'
                return [
                    '%sobtain ⟨p, hp, hsub⟩ := small_ok%s%d_%d %s' % (pad, name, r, idx, args),
                    '%s  obtain ⟨cert, hcert, hEq⟩ := cover%s%d_%d_ex p hp' % (pad, name, r, idx),
                    '%s  have hsub\' : cert.D₀ ⊆ {%s} := subset_of_mask (by rw [hEq]; exact hsub)'
                    % (pad, ', '.join(vs)),
                    '%s  exact Main.erdos124_k1_of_bases_concrete hD (by omega) hσ '
                    '⟨cert, hcert, hsub\'⟩' % pad,
                ]

            groups = []
            for idx, c in enumerate(cl):
                key = (c[0], c[1])
                if groups and groups[-1][0] == key:
                    groups[-1][1].append((idx, c))
                else:
                    groups.append((key, [(idx, c)]))
            A('    have hcases : %s := by omega'
              % ' ∨ '.join('(%d ≤ a ∧ a ≤ %d)' % (lo, hi) for (lo, hi), _ in groups))
            A('    rcases hcases with ' + ' | '.join(['⟨h1, h2⟩'] * len(groups)))
            for (lo, hi), sub in groups:
                if sub[0][1][2] is None:
                    lines = chunk_lines(sub[0][0], sub[0][1], '    ')
                    lines[0] = '    · ' + lines[0].lstrip()
                    for l in lines:
                        A(l)
                    continue
                disj = []
                for _, c in sub:
                    t = '%d ≤ b ∧ b ≤ %d' % (c[2], c[3])
                    if c[4] is not None:
                        t += ' ∧ %d ≤ c ∧ c ≤ %d' % (c[4], c[5])
                    disj.append('(%s)' % t)
                A('    · have hcases2 : %s := by omega' % ' ∨ '.join(disj))
                A('      rcases hcases2 with ' + ' | '.join(
                    ['⟨h3, h4⟩' if c[4] is None else '⟨h3, h4, h5, h6⟩' for _, c in sub]))
                for idx, c in sub:
                    lines = chunk_lines(idx, c, '      ')
                    lines[0] = '      · ' + lines[0].lstrip()
                    for l in lines:
                        A(l)
        A('')
    A('end Erdos124.Paper.Small')
    A('')
    open(os.path.join(OUT, 'Sec27_Small.lean'), 'w').write('\n'.join(L))


def chunk_list(N, r, target):
    """Split the tuples of size `r` in `{3..N}` into chunks (lo, hi, blo, bhi, clo, chi)."""
    res = []
    a = 3
    while a <= N - r + 1:
        if math.comb(N - a, r - 1) <= target:
            lo = a
            tot = 0
            while a <= N - r + 1 and tot + math.comb(N - a, r - 1) <= target:
                tot += math.comb(N - a, r - 1)
                a += 1
            res.append((lo, a - 1, None, None, None, None))
            continue
        b = a + 1
        while b <= N - r + 2:
            if math.comb(N - b, r - 2) <= target:
                blo = b
                tot = 0
                while b <= N - r + 2 and tot + math.comb(N - b, r - 2) <= target:
                    tot += math.comb(N - b, r - 2)
                    b += 1
                res.append((a, a, blo, b - 1, None, None))
                continue
            c = b + 1
            while c <= N - r + 3:
                if math.comb(N - c, r - 3) > target:
                    raise Exception('N=%d r=%d a=%d b=%d c=%d needs a fourth level' % (N, r, a, b, c))
                clo = c
                tot = 0
                while c <= N - r + 3 and tot + math.comb(N - c, r - 3) <= target:
                    tot += math.comb(N - c, r - 3)
                    c += 1
                res.append((a, a, b, b, clo, c - 1))
            b += 1
        a += 1
    return res


def cover_for(tuples):
    cover = {}
    for i, D in enumerate(tuples):
        for rr in range(3, len(D) + 1):
            hit = None
            for sub in combinations(D, rr):
                if frozenset(sub) in index:
                    hit = frozenset(sub)
                    break
            if hit is not None:
                cover.setdefault(hit, set()).add(i)
                break
    remaining = set(range(len(tuples)))
    chosen = []
    while remaining:
        best = None
        for d0, idxs in cover.items():
            gain = len(idxs & remaining)
            if gain and (best is None or gain > best[0]):
                best = (gain, d0, idxs)
        if best is None:
            break
        chosen.append((best[1], index[best[1]]))
        remaining -= best[2]
    return chosen, remaining


def cover_family(name, N, ml):
    chunks = {}
    for r in range(3, ml + 1):
        tuples = []
        for comb in combinations(range(3, N + 1), r):
            if sigma(comb) < M:
                continue
            g = 0
            for d in comb:
                g = math.gcd(g, d)
            if g != 1:
                continue
            tuples.append(comb)
        cl = chunk_list(N, r, TARGET)
        chunks[(name, r)] = cl
        total_uncovered = 0
        for i, (lo, hi, blo, bhi, clo, chi) in enumerate(cl):
            sub = [t for t in tuples
                   if lo <= t[0] <= hi and (blo is None or blo <= t[1] <= bhi)
                   and (clo is None or clo <= t[2] <= chi)]
            chosen, remaining = cover_for(sub)
            if remaining:
                total_uncovered += len(remaining)
                print('  UNCOVERED N=%d r=%d chunk %d:' % (N, r, i),
                      [sub[k] for k in sorted(remaining)[:5]], flush=True)
            emit_chunk(name, r, i, chosen, N, lo, hi, blo, bhi, clo, chi)
        print('N=%d r=%d: tuples=%d chunks=%d uncovered=%d'
              % (N, r, len(tuples), len(cl), total_uncovered), flush=True)
    return chunks


families = [('', N1, MAXLEN1)]
if N2 != N1 or MAXLEN2 != MAXLEN1:
    families.append(('W', N2, MAXLEN2))
allchunks = {}
for name, N, ml in families:
    allchunks.update(cover_family(name, N, ml))

emit_aux()
emit_main(families, allchunks)
print('wrote the modules', flush=True)
