import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 7, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 7, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `267` entries for the `10` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·54 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36712

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 7, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 54

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (12, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (12, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (12, 2),
   (6, 3), (3, 5), (7, 3), (3, 6), (6, 4),
   (12, 3), (3, 7), (7, 4), (3, 8), (6, 5),
   (7, 5), (3, 9), (12, 4), (6, 6), (3, 10),
   (7, 6), (3, 11), (12, 5), (6, 7), (3, 12),
   (7, 7), (3, 13), (6, 8), (12, 6), (3, 14),
   (7, 8), (6, 9), (3, 15)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 16 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 16 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 16 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 16).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 320 + 54 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     58, 55, 132, 59, 61, 133, 89, 62, 134, 90, 63, 135,
     91, 93, 141, 98, 94, 142, 99, 95, 143, 105, 102, 151,
     106, 103, 157, 107, 109, 158, 115, 110, 159, 121, 111, 166,
     122, 119, 167, 123, 125, 173, 266, 126, 174, 267, 127, 175,
     275, 186, 183, 281, 187, 189, 282, 217, 190, 283, 218, 191,
     290, 219, 221, 291]
  , [     226, 222, 297, 227, 223, 298, 233, 230, 299, 234, 231, 307,
     235, 237, 313, 243, 238, 314, 249, 239, 315, 250, 247, 345,
     251, 253, 346, 319, 254, 347, 349, 255, 354, 350, 398, 355,
     351, 399, 361, 358, 407, 362, 359, 413, 363, 365, 414, 371,
     366, 415, 377, 367, 422, 378, 375, 423, 379, 381, 429, 546,
     382, 430, 547, 383]
  , [     431, 553, 442, 439, 554, 443, 445, 555, 473, 446, 563, 474,
     447, 569, 475, 477, 570, 482, 478, 571, 483, 479, 601, 489,
     486, 602, 490, 487, 603, 491, 493, 610, 499, 494, 611, 505,
     495, 617, 506, 503, 618, 507, 509, 619, 621, 510, 627, 622,
     511, 633, 623, 678, 634, 631, 679, 635, 637, 685, 778, 638,
     686, 779, 639, 687]
  , [     787, 698, 695, 793, 699, 701, 794, 729, 702, 795, 730, 703,
     802, 731, 733, 803, 738, 734, 809, 739, 735, 810, 745, 742,
     811, 746, 743, 819, 747, 749, 825, 755, 750, 826, 761, 751,
     827, 762, 759, 857, 763, 765, 858, 831, 766, 859, 861, 767,
     866, 862, 910, 867, 863, 911, 873, 870, 919, 874, 871, 925,
     875, 877, 926, 883]
  , [     878, 927, 889, 879, 934, 890, 887, 935, 891, 893, 941]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 267,
    maskSum lsU (getMask i) = i + 54 := by decide

theorem M_ok : ∀ i ∈ Finset.range 267,
    maskSum lsU (getMask i) = i + 54 := by
  intro i hi
  have hi' : i < 267 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 54 ≤ n → n ≤ 320 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 54), ?_⟩
  have h := M_ok (n - 54) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 54 ≤ n → n + 54 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 54 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 54 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (54 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36712
