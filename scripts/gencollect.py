#!/usr/bin/env python3
"""Emit Erdos124/Paper/Sec27_Bases.lean: the collection of all verified base seeds."""
import os, re, sys

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir, 'Erdos124', 'Paper')
BUILD = os.path.join(os.path.dirname(os.path.abspath(__file__)), os.pardir, '.lake', 'build',
                     'lib', 'lean', 'Erdos124', 'Paper')
Y = 16777216

def collect():
    k1, k2 = [], []
    skipped = []
    for f in sorted(os.listdir(OUT)):
        m = re.match(r'Sec27_Base(\d+)(K2)?\.lean$', f)
        if not m:
            continue
        tag, isk2 = m.group(1), bool(m.group(2))
        if not os.path.exists(os.path.join(BUILD, 'Sec27_Base%s%s.olean' % (tag, 'K2' if isk2 else ''))):
            skipped.append(tag + ('K2' if isk2 else ''))
            continue
        s = open(os.path.join(OUT, f)).read()
        d0 = re.search(r'def D₀ : Finset ℕ := \{([^}]*)\}', s).group(1).strip()
        E = int(re.search(r'def E : ℕ := (\d+)', s).group(1))
        Yv = int(re.search(r'def Y : ℕ := (\d+)', s).group(1))
        (k2 if isk2 else k1).append((tag, d0, E, Yv))
    if skipped:
        print('skipped %d certificates without a compiled object file: %s'
              % (len(skipped), ' '.join(skipped[:20])))
    k1.sort(key=lambda x: (len(x[1].split(',')), x[0]))
    k2.sort(key=lambda x: x[0])
    return k1, k2

def emit(k1, k2):
    L = []
    A = L.append
    A('import Erdos124.Paper.Sec27_Cert')
    for tag, _, _, _ in k1:
        A('import Erdos124.Paper.Sec27_Base%s' % tag)
    for tag, _, _, _ in k2:
        A('import Erdos124.Paper.Sec27_Base%sK2' % tag)
    A('')
    A('/-!')
    A('# All verified base seeds')
    A('')
    A('Every base file `Sec27_Base<tag>.lean` proves Erdős 124 for the cutoff `k` for **every** tuple')
    A('`D ⊇ D₀` with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·E − 1`, where `Y = 2²⁴` and `E` is the')
    A('edge of the seed interval of `D₀`.  This file collects the certificates into two lists and')
    A('turns them into two statements: `erdos124_of_bases` (`k = 1`) and `erdos124_of_bases_k2`')
    A('(`k = 2`).  The hypothesis is existential: it only asks for *one* base of the list to be')
    A('contained in `D`, together with the corresponding capacity inequality for that base.')
    A('')
    A('No `sorry`, `admit`, custom axiom or `native_decide` is used.')
    A('-/')
    A('')
    A('open Filter')
    A('open scoped Pointwise')
    A('')
    A('namespace Erdos124.Paper.Bases')
    A('')
    A('open Erdos124')
    A('open Erdos124.Paper')
    A('')
    for tag, d0, E, Yv in k1:
        A('def cert%s : BaseCert 1 := ⟨Base%s.D₀, %d, %d, Base%s.erdos124_of_contains⟩'
          % (tag, tag, E, Yv, tag))
    for tag, d0, E, Yv in k2:
        A('def cert%sK2 : BaseCert 2 := ⟨Base%sK2.D₀, %d, %d, Base%sK2.erdos124_of_contains⟩'
          % (tag, tag, E, Yv, tag))
    A('')
    A('/-- The `k = 1` base certificates, smallest bases first. -/')
    A('def baseList : List (BaseCert 1) :=')
    for i, (tag, d0, E, Yv) in enumerate(k1):
        sep = '  [ ' if i == 0 else '  , '
        A('%scert%s' % (sep, tag))
    A('  ]')
    A('')
    A('/-- The `k = 2` base certificates. -/')
    A('def baseListK2 : List (BaseCert 2) :=')
    for i, (tag, d0, E, Yv) in enumerate(k2):
        sep = '  [ ' if i == 0 else '  , '
        A('%scert%sK2' % (sep, tag))
    A('  ]')
    A('')
    for name, lst, k, kk in (('erdos124_of_bases', 'baseList', 1, 'k1'),
                             ('erdos124_of_bases_k2', 'baseListK2', 2, 'k2')):
        A('/-- **Erdős 124 (`k = %d`) from any base certificate of the list.** -/' % k)
        A('theorem %s {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)' % name)
        A('    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)')
        A('    (h : ∃ c ∈ %s, c.D₀ ⊆ D ∧' % lst)
        A('      (∑ d ∈ D, (d ^ %d : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (c.E : ℚ) - 1 ≤' % k)
        A('        (c.Y : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :')
        A('    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d %d := by' % k)
        A('  obtain ⟨c, -, hsub, hcap⟩ := h')
        A('  exact c.thm hD hsub hσ hcap')
        A('')
    A('end Erdos124.Paper.Bases')
    A('')
    path = os.path.join(OUT, 'Sec27_Bases.lean')
    open(path, 'w').write('\n'.join(L))
    print('wrote Sec27_Bases.lean: %d k=1 certs, %d k=2 certs' % (len(k1), len(k2)))

if __name__ == '__main__':
    k1, k2 = collect()
    emit(k1, k2)
