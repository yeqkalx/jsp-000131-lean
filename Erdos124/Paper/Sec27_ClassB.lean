import Erdos124.Paper.Sec27_Families
import Erdos124.Paper.Sec27_Criterion

/-!
# Section 27, class B: Erdős 124 for every tuple containing `{3, 4, 6}`

This file instantiates the seed-plus-margin criterion
`Erdos124.Paper.Criterion.eventually_of_seed_family_capacity` with the seed tuple
`D₀ = {3, 4, 6}`, cutoff `k = 1`, `E = 987`, `Y = 4096` and `W₀ = 59311`.

The expensive ingredient — the seed interval `[987, 5210]` for the sixteen labels below the cap
`4096` — is `Erdos124.Paper.seed_fam346`, imported from `Sec27_Families`.  Everything proved here
is a small finite obligation:

* `hE` and `hgap` are immediate from `fam346_C`;
* `hσ` and `hW₀` are `D346_sigma_gt_one` and a `norm_num` check;
* `hfin` is checked at the eight points `4096, 6561, 7776, 16384, 19683, 46656, 59049, 59310`,
  each by rewriting `labelsBelow D346 1 w` to the finite product `D346 ×ˢ Finset.range 11` and a
  `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper

open Erdos124

/-! ### The label rows below a cap `w ≤ 59311` -/

/-- Every label of weight below `w ≤ 59311` has exponent below `11`. -/
theorem bound_D346_of_le {w : ℕ} (hw : w ≤ 59311) :
    ∀ p, p.1 ∈ D346 → 1 ≤ p.2 → labelWeight p < w → p.2 < 11 :=
  fun p h1 h2 h3 ↦ bound_fam346_cap p h1 h2 (by omega)

/-- The label row below a cap `w ∈ [10, 59311]` is the finite product
`D346 ×ˢ Finset.range 11`. -/
theorem labelsBelow_D346_eq_of_le {w : ℕ} (hw10 : 10 ≤ w) (hw : w ≤ 59311) :
    labelsBelow D346 1 w =
      (D346 ×ˢ Finset.range 11).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < w) :=
  labelsBelow_eq_of_range (bound_D346_of_le hw) (by omega)

/-! ### Capacities at the check points -/

theorem S346_4096 : ∑ q ∈ labelsBelow D346 1 4096, labelWeight q = 6197 := by
  rw [labelsBelow_D346_4096]
  exact fam346_C

theorem S346_6561 : ∑ q ∈ labelsBelow D346 1 6561, labelWeight q = 10293 := by
  rw [labelsBelow_D346_eq_of_le (by omega) (by omega)]
  decide

theorem S346_7776 : ∑ q ∈ labelsBelow D346 1 7776, labelWeight q = 16854 := by
  rw [labelsBelow_D346_eq_of_le (by omega) (by omega)]
  decide

theorem S346_16384 : ∑ q ∈ labelsBelow D346 1 16384, labelWeight q = 24630 := by
  rw [labelsBelow_D346_eq_of_le (by omega) (by omega)]
  decide

theorem S346_19683 : ∑ q ∈ labelsBelow D346 1 19683, labelWeight q = 41014 := by
  rw [labelsBelow_D346_eq_of_le (by omega) (by omega)]
  decide

theorem S346_46656 : ∑ q ∈ labelsBelow D346 1 46656, labelWeight q = 60697 := by
  rw [labelsBelow_D346_eq_of_le (by omega) (by omega)]
  decide

theorem S346_59049 : ∑ q ∈ labelsBelow D346 1 59049, labelWeight q = 107353 := by
  rw [labelsBelow_D346_eq_of_le (by omega) (by omega)]
  decide

theorem S346_59310 : ∑ q ∈ labelsBelow D346 1 59310, labelWeight q = 166402 := by
  rw [labelsBelow_D346_eq_of_le (by omega) (by omega)]
  decide

/-- The check points of `hfin`: the cap `4096`, the label weights of `{3, 4, 6}` in
`[4096, 59311)`, and `W₀ - 1 = 59310`. -/
def checkPoints346 : List ℕ :=
  [4096, 6561, 7776, 16384, 19683, 46656, 59049, 59310]

/-- The margin `w + 2E ≤ C(w) + 1` holds at every check point. -/
theorem margin346_of_mem {w : ℕ} (hw : w ∈ checkPoints346) :
    w + 2 * 987 ≤ (∑ q ∈ labelsBelow D346 1 w, labelWeight q) + 1 := by
  unfold checkPoints346 at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [S346_4096]; omega
  · rw [S346_6561]; omega
  · rw [S346_7776]; omega
  · rw [S346_16384]; omega
  · rw [S346_19683]; omega
  · rw [S346_46656]; omega
  · rw [S346_59049]; omega
  · rw [S346_59310]; omega

/-- The label weights of `{3, 4, 6}` below `59311` which are at least `4096` are all check
points. -/
theorem weight_mem_checkPoints346 {q : ℕ × ℕ} (hq : q ∈ labelsBelow D346 1 59311)
    (hq4 : 4096 ≤ labelWeight q) :
    labelWeight q ∈ checkPoints346 := by
  rw [labelsBelow_D346_59311] at hq
  unfold checkPoints346
  revert q
  decide

/-- The finite margin obligation on `[4096, 59311)`. -/
theorem hfin346 : ∀ w : ℕ, 4096 ≤ w → w < 59311 →
    (w = 4096 ∨ w + 1 = 59311 ∨ ∃ q ∈ labelsBelow D346 1 59311, labelWeight q = w) →
    w + 2 * 987 ≤ (∑ q ∈ labelsBelow D346 1 w, labelWeight q) + 1 := by
  intro w hw1 hw2 hjump
  rcases hjump with rfl | hw | ⟨q, hq, hqw⟩
  · exact margin346_of_mem (by decide)
  · have hw' : w = 59310 := by omega
    rw [hw']
    exact margin346_of_mem (by decide)
  · have hmem : w ∈ checkPoints346 := by
      rw [← hqw]
      exact weight_mem_checkPoints346 hq (by omega)
    exact margin346_of_mem hmem

/-! ### The main theorem -/

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 4, 6}`.** -/
theorem erdos124_of_contains_346 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 4, 6} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine Erdos124.Paper.Criterion.eventually_of_seed_family_capacity
    (D₀ := D346) (k := 1) (E := 987) (Y := 4096) (W₀ := 59311)
    (fun d hd ↦ by have := hD d hd; omega) D346_ge hsub D346_nonempty
    ?_ seed_fam346 ?_ D346_sigma_gt_one (by decide) ?_ hfin346
  · rw [labelsBelow_D346_4096, fam346_C]
    omega
  · rw [labelsBelow_D346_4096, fam346_C]
    omega
  · rw [D346_sigma, D346_B]
    norm_num

end Erdos124.Paper
