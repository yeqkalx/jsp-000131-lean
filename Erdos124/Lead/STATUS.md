# Status of the `Erdos124.Lead` development

Owner: `lead` agent.  Branch/commit history: see `git log -- Erdos124/Lead`.

Everything in this directory compiles with `lake build
Erdos124.Lead.Necessary` (and `Erdos124.Lead.ZeroCase`), contains **no
`sorry`, `admit`, custom `axiom`, or `native_decide`**, and every theorem
reported below has

```
#print axioms ... = [propext, Classical.choice, Quot.sound].
```

## What is completely proved

Names are in `namespace Erdos124.Lead`.

| Theorem | What it says |
|---|---|
| `erdos124_zero` | **Erdős 124 with cutoff `k = 0`**: for finite `D` with all `d ≥ 3` and `∑ d∈D, 1/(d-1) ≥ 1`, every sufficiently large integer is in `∑ d∈D, sumsOfDistinctPowers d 0`. |
| `erdos124_zero_all` | The same hypotheses give every `n : ℕ`, not just all large ones. |
| `zero_iff` | The `k = 0` statement holds eventually iff `∑ d∈D, 1/(d-1) ≥ 1` (sufficiency plus `converse`). |
| `converse` | **Pomerance's necessity**: if all sufficiently large integers are in `∑ d∈D, sumsOfDistinctPowers d 0`, then `∑ d∈D, 1/(d-1) ≥ 1`. |
| `gcd_eq_one_of_eventually` | For `k ≠ 0`, eventual membership in `∑ d∈D, sumsOfDistinctPowers d k` implies `D.gcd id = 1`. |
| `sigma_ge_one_of_eventually` | For any `k`, eventual membership in `∑ d∈D, sumsOfDistinctPowers d k` implies `∑ d∈D, 1/(d-1) ≥ 1`. |
| `necessary_conditions` | Both necessary conditions together for `k ≠ 0`. |
| `eventually_of_analyticCore` | The combinatorial Section 27 argument: the interval/margin statement `AnalyticCore D k` implies eventual coverage. |
| `ne_zero_of_power_block` | **Solved variant**: if `D = C ⊔ E` with `C` a nonempty block of powers of one `h`, `2 σ(C) ≥ 1`, `σ(E) > 1` and some `c ∈ E` coprime to `h`, then the positive-cutoff conclusion holds for every `k ≠ 0`. |
| `ne_zero_of_three_mem` | **Solved variant**: if `3 ∈ D`, `σ(D) > 3/2` and `gcd D = 1`, then the positive-cutoff conclusion holds for every `k ≠ 0`. |

The `k = 0` sufficiency is the elementary greedy interval argument from
`paper/Scope.md`.  The two variants are adapted (with attribution headers) from
`mnn31/erdos-124-palomar` (Apache-2.0, commit
`0398a964e39e3d42b979b819f67ce02416d027ec`, whose proof was verified by
Palomar on Lean v4.35.0-rc2 and the independent `nanoda` kernel).  `converse`, `Dirichlet`, and `Position` are adapted (with
attribution headers) from `arex1337/formal-conjectures-proofs`
(Apache-2.0, commit `3b7d581c75fd00e482deabfb20675cf3ccfaf49f`); the final
section converting it to an arbitrary cutoff `k` is new.

## The one isolated gap

`erdos124_ne_zero_of_core` states the official
`Erdos124.erdos124_ne_zero` statement with one additional hypothesis,
`AnalyticCore D k` (defined in `Basic.lean`):

```lean
theorem erdos124_ne_zero_of_core :
    ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) →
      1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → D.gcd id = 1 →
      AnalyticCore D k →
      ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k
```

`AnalyticCore D k` is the purely combinatorial consequence of Sections 2–27
of `paper/Powers.tex`: there exist `Y, E` such that

1. the labels of weight `< Y` already represent every integer in
   `[E, capacity D k Y - E]`; and
2. whenever a retained label has weight `W ≥ Y`, the capacity below `W` is at
   least `W + 2E`.

Discharging `AnalyticCore D k` for `k ≥ 1` is exactly the analytic content of
the paper (Sections 2–26).  It is not currently formalized.  Known obstacles:

* Sections 3–12: the Fourier reduction needs the finite table verification of
  Appendix A (41 transfer operators, 2048-dimensional rational matrices,
  251,221 finite cases).  Without `native_decide` the literal certificate
  check is computationally infeasible in the kernel.
* Sections 13–26: the exceptional triples need the six sections of analytic
  estimates, and the strict interior positivity needs the projection theorem
  of Shmerkin (2023) and the CP-distribution projection theorem of Meng Wu
  (2025); neither has a Lean formalization in Mathlib or elsewhere.
* The special case `ne_zero_three_four_seven` (`{3,4,7}`, `k = 1`) is *also* not
  available elsewhere: the 1996 BEGL96 proof of this case uses Mignotte–Waldschmidt
  linear forms in two logarithms plus a finite computation (largest missing integer
  581 as reported there); the Palomar power-block proof does not cover it
  because `σ({3,4,7}) = 1` and no block has `2σ(C) ≥ 1` with `σ(E) > 1`.
* Matveev's theorem and the Evertse–Ferretti / subspace theorem are also used;
  third-party Lean libraries exist but target older toolchains and would need
  porting.

Consequently the top-level `Erdos124.erdos124_ne_zero` is **not** proved in
this development; only the conditional theorem above and the separate
results listed in the table are complete.

## Relation to the top-level file

`Erdos124/Lead/Basic.lean` repeats `sumsOfDistinctPowers` with the same
definition as the official `Erdos124.sumsOfDistinctPowers`.  The two are
definitionally equal, so the final integration step only has to transport the
names; no mathematical content needs to change.
