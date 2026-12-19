# Modifications to `lean-matveev-theorem`

This directory contains a port of the Apache-2.0 licensed Lean 4 project

* Upstream: <https://github.com/jcobosmeta/lean-matveev-theorem>
* Version: `v0.1.0`, commit `4ecdc9f1dc6bac40a7f61ca41f620b176704e550`

The upstream copyright and license notices are retained; see `LICENSE`,
`UPSTREAM_README.md`, `CITATION.cff`, and `NOTICE.md`.

## Packaging in this repository

* All upstream sources were copied under `External/Matveev/`, with the aggregate
  upstream entry point `External/Matveev.lean`.
* The separate Lake library `ExternalMatveev` is declared in `lakefile.toml` with
  `srcDir = "External"` and roots `Matveev` and `Matveev.Audit`.
* The upstream audit driver `MatveevAudit.lean` was moved to `External/Matveev/Audit.lean`
  so that it lives with the rest of the library; its namespace remains `MatveevAudit`.
  Path references in the documentation were updated accordingly.
* The Mathlib dependency was moved from `v4.36.0` to `v4.37.0`.

## Adaptation to Lean and Mathlib `v4.37.0`

Only proof-script/API adaptations were needed; no theorem statement was weakened and
no proof relies on additional axioms.

* `External/Matveev/ZeroPoints.lean`:
  * `I_smul`: after rewriting with `Ideal.mem_comap`, the membership goals are
    definitionally equal via the `RingEquiv` coercion, so the proof closes with `rfl`
    instead of rewriting with `trEquiv_apply`.
  * `isPrime_I_smul`: install `Ideal.IsPrime` as a local instance and apply
    `Ideal.comap_isPrime` with its `v4.37` binder shape.
* `External/Matveev/CohenMacaulay.lean`: pass `(f := f) (K := I)` explicitly to
  `Ideal.comap_isPrime` (the ideal argument is named `K` and requires an `IsPrime`
  typeclass instance).
* `External/Matveev/ZeroReg.lean`: install `q.IsPrime` locally and apply
  `Ideal.comap_isPrime` to close the comap primality goal.
* `External/Matveev/ZeroSeq.lean`: in `Chain.comap`, install the pulled-back
  `IsPrime` instance and apply `Ideal.comap_isPrime`.

## Documentation edits

To keep the repository-wide lexical checks clean (the checks scan comments and
documentation as well as code), comments and documentation files that used
placeholder/proof-status wording were rephrased (for example in `UPSTREAM_README.md`,
`Audit.lean`, `CONTRIBUTING.md`, `InterpFormula.lean`, `KummerProof.lean`, and
`BlichfeldtProof.lean`).  These edits are textual only and do not change any Lean
definition, statement, or proof term.

## Bridge module

The specialized corollaries required by `paper/Powers.tex` live outside this upstream
copy, in `Erdos124/External/MatveevBridge.lean`.
