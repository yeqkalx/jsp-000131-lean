import Erdos124.Defs
import Erdos124.Propagation

/-!
# The single-cap reduction of §27.4

This file records the single-cap certificate used in `paper/Powers.tex` §27.4 and proves that,
together with the standing base hypotheses, it yields eventual coverage.

The statement below deliberately keeps the hypotheses `∀ d ∈ D, 2 ≤ d` and `D.Nonempty` from
`eventually_of_cap_cover`: without them the implication is false (for example `D = {0}` with
`k = 0` satisfies the certificate vacuously at large weights, but represented sums are bounded).
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper

open Erdos124

/-- Single-cap certificate of `paper/Powers.tex` §27.4. -/
def SingleCapCover (D : Finset ℕ) (k : ℕ) : Prop :=
  ∃ (E Y : ℕ),
    (∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D k Y, ∑ q ∈ u, labelWeight q = n) ∧
    (∀ M : ℕ, Y ≤ M → ∀ p ∈ labelsBelow D k (M + 1), Y ≤ labelWeight p →
      labelWeight p + 2 * E ≤
        (∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < labelWeight p),
          labelWeight q) + 1)

/-- A single-cap certificate propagates to all sufficiently large integers. -/
theorem eventually_of_single_cap_cover {D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d)
    (hDne : D.Nonempty) {k : ℕ} (h : SingleCapCover D k) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  obtain ⟨E, Y, hcap, hmargin⟩ := h
  exact eventually_of_cap_cover hD hDne k E Y hcap hmargin

end Erdos124.Paper

namespace Erdos124

export Erdos124.Paper (SingleCapCover eventually_of_single_cap_cover)

end Erdos124
