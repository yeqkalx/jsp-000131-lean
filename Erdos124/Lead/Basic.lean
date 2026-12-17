import Mathlib

/-!
# Erdős 124, positive-cutoff case: combinatorial scaffolding

This file isolates the purely combinatorial part of the paper
`paper/Powers.tex` (Howe–Huffman–Kohlmeyer–Kruer, 2026).

The official statement `Erdos124.erdos124_ne_zero` lives in the top-level
`Erdos124.lean`; here the same definition is repeated under the `Erdos124.Lead`
namespace so that the development is self-contained and does not depend on the
contents of the top-level file.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Lead

/-- The set of integers which are the sum of distinct powers `d ^ i` with `i ≥ k`.
This is definitionally identical to the official `Erdos124.sumsOfDistinctPowers`. -/
def sumsOfDistinctPowers (d k : ℕ) : Set ℕ :=
  {x | ∃ s : Finset ℕ, (∀ i ∈ s, k ≤ i) ∧ ∑ i ∈ s, d ^ i = x}

/-- A label `(d, i)` carries weight `d ^ i`. -/
def labelWeight (p : ℕ × ℕ) : ℕ := p.1 ^ p.2

/-- All retained labels `(d, i)` with `d ∈ D`, `i ≥ k` and weight below `W`.

The exponent range `Finset.range W` is harmless: any `d ^ i < W` with `2 ≤ d`
satisfies `i < d ^ i < W`. -/
def labelsBelow (D : Finset ℕ) (k W : ℕ) : Finset (ℕ × ℕ) :=
  (D ×ˢ Finset.range W).filter (fun p => k ≤ p.2 ∧ p.1 ^ p.2 < W)

/-- Total weight of the retained labels below `W`. -/
def capacity (D : Finset ℕ) (k W : ℕ) : ℕ :=
  ∑ p ∈ labelsBelow D k W, p.1 ^ p.2

/-- The newly available labels of weight exactly `W`. -/
def newLabels (D : Finset ℕ) (k W : ℕ) : Finset (ℕ × ℕ) :=
  (D ×ˢ Finset.range (W + 1)).filter (fun p => k ≤ p.2 ∧ p.1 ^ p.2 = W)

/-- Subset sums of a finite set `T` of labels. -/
def labelSubsetSums (T : Finset (ℕ × ℕ)) : Set ℕ :=
  {n | ∃ s ⊆ T, ∑ p ∈ s, p.1 ^ p.2 = n}

/-- `T` already contains all integers in `[E, sum T - E]`. -/
def IsGood (E : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  ∀ n, E ≤ n → n + E ≤ (∑ p ∈ T, p.1 ^ p.2) → n ∈ labelSubsetSums T

/-- The combinatorial consequence of the analytic part of the paper that is
needed for the final interval-propagation argument.

For some cutoff `Y` and some edge `E`:

* the labels of weight below `Y` already represent every integer of
  `[E, capacity D k Y - E]`;
* whenever a retained label has weight `W ≥ Y`, the total weight of all labels
  strictly below `W` exceeds `W` by at least `2 * E`.

The paper (Sections 3–27) proves this statement for every `D`, `k` satisfying the
hypotheses of Theorem 1; the analytic content is exactly the existence of `Y`
and `E`. -/
def AnalyticCore (D : Finset ℕ) (k : ℕ) : Prop :=
  ∃ Y E : ℕ, 1 ≤ E ∧ 2 ≤ Y ∧
    IsGood E (labelsBelow D k Y) ∧
    (∀ W, Y ≤ W →
      (∃ p : ℕ × ℕ, p.1 ∈ D ∧ k ≤ p.2 ∧ p.1 ^ p.2 = W) →
      W + 2 * E ≤ capacity D k W)

end Erdos124.Lead
