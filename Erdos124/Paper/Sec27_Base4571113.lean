import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 11, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 11, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `204` entries for the `10` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·56 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4571113

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 11, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 56

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (11, 1), (13, 1),
   (4, 2), (5, 2), (7, 2), (4, 3), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (11, 1), (13, 1),
   (4, 2), (5, 2), (7, 2), (4, 3), (11, 2),
   (5, 3), (13, 2), (4, 4), (7, 3), (5, 4),
   (4, 5), (11, 3), (13, 3), (7, 4), (5, 5),
   (4, 6), (11, 4), (5, 6), (4, 7), (7, 5),
   (13, 4), (4, 8), (5, 7), (7, 6), (11, 5),
   (4, 9), (13, 5), (5, 8), (7, 7), (4, 10),
   (11, 6), (5, 9), (4, 11), (13, 6), (7, 8),
   (5, 10)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 259 + 56 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     63, 103, 91, 108, 93, 94, 144, 109, 110, 95, 118, 140,
     111, 121, 119, 141, 124, 149, 123, 261, 125, 126, 151, 194,
     156, 127, 155, 172, 157, 158, 198, 173, 174, 159, 182, 209,
     175, 185, 183, 226, 188, 206, 187, 214, 189, 190, 217, 215,
     287, 191, 231, 219, 236, 221, 222, 316, 237, 238, 223, 246,
     318, 239, 249, 247]
  , [     319, 252, 347, 251, 349, 253, 254, 365, 366, 351, 255, 396,
     367, 377, 375, 397, 380, 405, 379, 524, 381, 382, 407, 450,
     412, 383, 411, 428, 413, 414, 454, 429, 430, 415, 438, 465,
     431, 441, 439, 482, 444, 462, 443, 470, 445, 446, 473, 471,
     572, 447, 487, 475, 492, 477, 478, 599, 493, 494, 479, 502,
     620, 495, 505, 503]
  , [     621, 508, 607, 507, 652, 509, 510, 631, 653, 636, 511, 635,
     773, 637, 638, 663, 706, 668, 639, 667, 684, 669, 670, 710,
     685, 686, 671, 694, 721, 687, 697, 695, 738, 700, 718, 699,
     726, 701, 702, 729, 727, 799, 703, 743, 731, 748, 733, 734,
     828, 749, 750, 735, 758, 830, 751, 761, 759, 831, 764, 859,
     763, 861, 765, 766]
  , [     877, 878, 863, 767, 908, 879, 889, 887, 909, 892, 917, 891]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 204,
    maskSum lsU (getMask i) = i + 56 := by decide

theorem M_ok : ∀ i ∈ Finset.range 204,
    maskSum lsU (getMask i) = i + 56 := by
  intro i hi
  have hi' : i < 204 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 56 ≤ n → n ≤ 259 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 56), ?_⟩
  have h := M_ok (n - 56) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 56 ≤ n → n + 56 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 56 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 56 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (56 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4571113
