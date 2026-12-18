-- Erdős problem #124 — statement transcription.
-- `sumsOfDistinctPowers` is verbatim from FormalConjectures/ErdosProblems/124.lean
-- (fetched 2026-08-02, problems/124/.scratch/fc124.lean). No FormalConjectures dep.
import Mathlib

open Filter
open scoped Pointwise

namespace Erdos124

/-- The set of integers which are the sum of distinct powers `d ^ i` with `i ≥ k`.
This is P(d,k) of BEGL96, including 0 (the empty sum). -/
def sumsOfDistinctPowers (d k : ℕ) : Set ℕ :=
  {x | ∃ s : Finset ℕ, (∀ i ∈ s, k ≤ i) ∧ ∑ i ∈ s, d ^ i = x}

end Erdos124
