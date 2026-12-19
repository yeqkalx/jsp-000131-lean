import Erdos124.Propagation
import Erdos124.Paper.Sec27_Families
import Erdos124.Paper.Sec27_Criterion

/-!
# Section 27: one verified base seed covers infinitely many tuples

The seed-plus-margin criterion of `Erdos124.Paper.Criterion` is driven by a *finite* certificate:
the subset sums of the labels of a base tuple `D₀` below a cap `Y` must contain the interval
`[E, C₀(Y) − E]`.  This file removes the last finite obstacle: the certificate is reduced to

* a **tiny mask table** for the first few labels of `D₀` (the labels where the chain of
  interval extensions is not yet self-sustaining), and
* a **chain condition** for the remaining labels, which is the pure arithmetic inequality
  `w + 2E ≤ (sum of the smaller labels) + 1` and is checked once for the base.

Because the chain absorbs the remaining labels one by one, the cap `Y` can be taken enormous
(here `2²⁴`) at no cost.  With `Y` that large the margin hypothesis
`Y (σ(D) − 1) ≥ B_D + 2E − 1` is a very weak condition on the *target* tuple `D`, so a single
base yields the Erdős 124 statement (`k = 1`) for an infinite class of tuples `D ⊇ D₀`.

The two ingredients are:

* `eventually_of_seed_family_capacity_D`: the criterion of
  `Erdos124.Paper.Criterion.eventually_of_seed_family_capacity`, with the mass hypothesis and the
  threshold inequality stated for the target tuple `D` instead of the base `D₀` (so that bases
  with `σ(D₀) ≤ 1` are allowed);
* `erdos124_of_base`: the packaged statement.  Its hypotheses are a mask-table cover of the first
  labels of `D₀`, the chain condition for the remaining labels of `D₀`, the cap inequality
  `Y + 2E ≤ C₀(Y) + 1`, and the two conditions on the target tuple `D` (`σ(D) > 1` and
  `Y (σ(D) − 1) ≥ B_D + 2E − 1`).

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Extend

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Criterion

/-! ## The criterion with the margin taken from the target tuple -/

/-- **Seed-plus-margin criterion, margin from `D`.**  Same as
`Erdos124.Paper.Criterion.eventually_of_seed_family_capacity`, except that the mass hypothesis
`σ > 1` and the threshold inequality are stated for the target tuple `D` rather than for the
base `D₀`.  This is what allows bases with `σ(D₀) ≤ 1`. -/
theorem eventually_of_seed_family_capacity_D {D₀ D : Finset ℕ}
    (hD : ∀ d ∈ D, 2 ≤ d) (hsub : D₀ ⊆ D) (hne : D₀.Nonempty)
    (k E Y W₀ : ℕ)
    (hE : E ≤ ∑ q ∈ labelsBelow D₀ k Y, labelWeight q)
    (hseed : ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D₀ k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D₀ k Y, ∑ q ∈ u, labelWeight q = n)
    (hgap : Y + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k Y, labelWeight q) + 2)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW₁ : 1 ≤ W₀)
    (hW₀ : (∑ d ∈ D, (d ^ k : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (E : ℚ) - 1 ≤
      (W₀ : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1))
    (hfin : ∀ w : ℕ, Y ≤ w → w < W₀ → w + 2 * E ≤ (∑ q ∈ labelsBelow D k w, labelWeight q) + 1) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  have hmargin : ∀ w : ℕ, Y ≤ w → w + 2 * E ≤ (∑ q ∈ labelsBelow D k w, labelWeight q) + 1 := by
    intro w hw
    by_cases hwW : W₀ ≤ w
    · exact margin_of_capacity hD k E W₀ hW₁ hσ hW₀ w hwW
    · exact hfin w hw (by omega)
  refine eventually_of_cap_cover hD (hne.mono hsub) k E Y ?_ ?_
  · refine cap_cover_of_seed k Y E hsub hseed fun p hp ↦ ?_
    have hp' := mem_labelsBelow (Finset.mem_sdiff.mp hp).1
    omega
  · exact margin_of_subset k E Y (le_rfl : D ⊆ D) hmargin

/-! ## The packaged family theorem -/

/-- **One base seed, infinitely many tuples (arbitrary cutoff `k`).**  Let `D₀` be a base whose
labels below `Y` split into a mask-table part `U₀` and a chain part.  If the chain part satisfies
the chain condition and `Y + 2E ≤ C₀(Y) + 1`, then Erdős 124 with cutoff `k` holds for **every**
tuple `D ⊇ D₀` with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2E − 1`, where
`B_D = ∑_{d ∈ D} d^k/(d−1)`.

The extra rows of `D` need no hypothesis at all: every label of `D` below `Y` which is not a label
of `D₀` has weight `< Y ≤ C₀(Y) − 2E + 1`, so it is absorbed by the same sumset step. -/
theorem erdos124_of_base_k {D₀ D : Finset ℕ} {Y E k : ℕ} {U₀ : Finset (ℕ × ℕ)}
    (hD : ∀ d ∈ D, 2 ≤ d) (hsub : D₀ ⊆ D) (hne : D₀.Nonempty) (hY : 1 ≤ Y)
    (hU₀ : U₀ ⊆ labelsBelow D₀ k Y)
    (hcover : ∀ n, E ≤ n → n + E ≤ ∑ q ∈ U₀, labelWeight q →
      ∃ u ⊆ U₀, ∑ q ∈ u, labelWeight q = n)
    (hchain : ∀ p ∈ labelsBelow D₀ k Y \ U₀, labelWeight p + 2 * E ≤
      (∑ q ∈ (labelsBelow D₀ k Y).filter (fun q ↦ labelWeight q < labelWeight p),
        labelWeight q) + 1)
    (hgap : Y + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k Y, labelWeight q) + 1)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW₀ : (∑ d ∈ D, (d ^ k : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (E : ℚ) - 1 ≤
      (Y : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  have hseed : ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D₀ k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D₀ k Y, ∑ q ∈ u, labelWeight q = n :=
    interval_propagation labelWeight U₀ E hcover (labelsBelow D₀ k Y) hU₀ hchain
  refine eventually_of_seed_family_capacity_D hD hsub hne k E Y Y ?_ hseed ?_ hσ hY hW₀ ?_
  · omega
  · omega
  · intro w hw₁ hw₂
    omega

/-- The `k = 1` instance of `erdos124_of_base_k`. -/
theorem erdos124_of_base {D₀ D : Finset ℕ} {Y E : ℕ} {U₀ : Finset (ℕ × ℕ)}
    (hD : ∀ d ∈ D, 2 ≤ d) (hsub : D₀ ⊆ D) (hne : D₀.Nonempty) (hY : 1 ≤ Y)
    (hU₀ : U₀ ⊆ labelsBelow D₀ 1 Y)
    (hcover : ∀ n, E ≤ n → n + E ≤ ∑ q ∈ U₀, labelWeight q →
      ∃ u ⊆ U₀, ∑ q ∈ u, labelWeight q = n)
    (hchain : ∀ p ∈ labelsBelow D₀ 1 Y \ U₀, labelWeight p + 2 * E ≤
      (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
        labelWeight q) + 1)
    (hgap : Y + 2 * E ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW₀ : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (E : ℚ) - 1 ≤
      (Y : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_base_k hD hsub hne hY hU₀ hcover hchain hgap hσ hW₀

/-! ## Mask tables for an arbitrary finset of labels -/

/-- A table of bitmask witnesses turns into a cover of an arbitrary list of labels (not
necessarily a full label row). -/
theorem seed_of_maskTable_finset {ls : List (ℕ × ℕ)} {E lo hi : ℕ}
    (hnodup : ls.Nodup)
    (hC : ∑ q ∈ ls.toFinset, labelWeight q = hi + E)
    (hlo : lo = E)
    (htab : ∀ n, lo ≤ n → n ≤ hi → ∃ m, maskSum ls m = n) :
    ∀ n, E ≤ n → n + E ≤ ∑ q ∈ ls.toFinset, labelWeight q →
      ∃ u ⊆ ls.toFinset, ∑ q ∈ u, labelWeight q = n := by
  intro n hn1 hn2
  rw [hC] at hn2
  obtain ⟨m, hm⟩ := htab n (by omega) (by omega)
  refine ⟨(maskSel ls m).toFinset, ?_, ?_⟩
  · intro x hx
    exact List.mem_toFinset.mpr (maskSel_subset ls m (List.mem_toFinset.mp hx))
  · rw [maskSel_sum hnodup m, hm]

end Erdos124.Paper.Extend
