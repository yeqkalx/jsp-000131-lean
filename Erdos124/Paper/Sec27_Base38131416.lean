import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 13, 14, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 13, 14, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `313` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·46 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38131416

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 13, 14, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 46

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (13, 1), (14, 1),
   (16, 1), (3, 3), (8, 2), (3, 4), (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (13, 1), (14, 1),
   (16, 1), (3, 3), (8, 2), (3, 4), (13, 2),
   (14, 2), (3, 5), (16, 2), (8, 3), (3, 6),
   (3, 7), (13, 3), (14, 3), (8, 4), (16, 3),
   (3, 8), (3, 9), (13, 4), (8, 5), (14, 4),
   (3, 10), (16, 4), (3, 11), (8, 6), (13, 5),
   (3, 12), (14, 5), (16, 5), (3, 13), (8, 7),
   (3, 14), (13, 6), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 358 + 46 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     46, 31, 74, 47, 55, 58, 60, 85, 59, 61, 104, 78,
     86, 105, 62, 87, 90, 63, 106, 91, 93, 107, 109, 117,
     120, 94, 130, 110, 95, 131, 111, 119, 122, 124, 137, 123,
     125, 161, 135, 138, 140, 126, 139, 141, 127, 152, 165, 168,
     142, 150, 169, 143, 151, 154, 156, 170, 155, 157, 171, 173,
     181, 184, 158, 293]
  , [     174, 159, 202, 175, 183, 186, 188, 213, 187, 189, 232, 206,
     214, 233, 190, 215, 218, 191, 234, 219, 221, 235, 237, 245,
     248, 222, 317, 238, 223, 342, 239, 247, 250, 252, 319, 251,
     253, 349, 363, 365, 373, 254, 350, 386, 255, 351, 387, 367,
     375, 378, 380, 393, 379, 381, 417, 391, 394, 396, 382, 395,
     397, 383, 408, 421]
  , [     424, 398, 406, 425, 399, 407, 410, 412, 426, 411, 413, 427,
     429, 437, 440, 414, 522, 430, 415, 458, 431, 439, 442, 444,
     469, 443, 445, 488, 462, 470, 489, 446, 471, 474, 447, 490,
     475, 477, 491, 493, 501, 504, 478, 586, 494, 479, 570, 495,
     503, 506, 508, 616, 507, 509, 617, 574, 599, 602, 510, 618,
     603, 511, 619, 621]
  , [     629, 632, 606, 642, 622, 607, 643, 623, 631, 634, 636, 649,
     635, 637, 673, 647, 650, 652, 638, 651, 653, 639, 664, 677,
     680, 654, 662, 681, 655, 663, 666, 668, 682, 667, 669, 683,
     685, 693, 696, 670, 805, 686, 671, 714, 687, 695, 698, 700,
     725, 699, 701, 744, 718, 726, 745, 702, 727, 730, 703, 746,
     731, 733, 747, 749]
  , [     757, 760, 734, 829, 750, 735, 854, 751, 759, 762, 764, 831,
     763, 765, 861, 875, 877, 885, 766, 862, 898, 767, 863, 899,
     879, 887, 890, 892, 905, 891, 893, 929, 903, 906, 908, 894,
     907, 909, 895, 920, 933, 936, 910, 918, 937, 911, 919, 922,
     924, 938, 923, 925, 939, 941, 949, 952, 926]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 313,
    maskSum lsU (getMask i) = i + 46 := by decide

theorem M_ok : ∀ i ∈ Finset.range 313,
    maskSum lsU (getMask i) = i + 46 := by
  intro i hi
  have hi' : i < 313 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 46 ≤ n → n ≤ 358 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 46), ?_⟩
  have h := M_ok (n - 46) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 46 ≤ n → n + 46 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 46 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 46 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (46 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38131416
