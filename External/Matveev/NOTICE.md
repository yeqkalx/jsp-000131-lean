# Third-party notice: `lean-matveev-theorem`

The Lean sources under `External/Matveev/` and the aggregate module `External/Matveev.lean`
are a port of the Apache-2.0 licensed Lean 4 formalization

* **Upstream repository:** <https://github.com/jcobosmeta/lean-matveev-theorem>
* **Upstream version:** `v0.1.0` (commit `4ecdc9f1dc6bac40a7f61ca41f620b176704e550`)
* **Upstream copyright:** Javier Cobos del Álamo and the `lean-matveev-theorem` contributors
  (see `CITATION.cff` and `UPSTREAM_README.md`).  `Matveev/RS12Weights.lean` additionally carries
  `Copyright (c) 2026 IEANTN contributors. All rights reserved.` in its header, retained verbatim.
* **License:** Apache License 2.0; the full upstream license text is in `External/Matveev/LICENSE`.

This port keeps the original module namespace and module names (`Matveev.*`) and is exposed by the
Lake library `ExternalMatveev` (source directory `External`).  The modifications for Lean
`v4.37.0` / Mathlib `v4.37.0` and the adaptation of the upstream audit file are documented in
`External/Matveev/MODIFICATIONS.md`.  The upstream license and attribution notices are retained.
