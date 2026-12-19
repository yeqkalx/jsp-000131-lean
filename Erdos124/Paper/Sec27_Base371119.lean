import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 11, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 11, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `421` entries for the `10` smallest labels of the row; the remaining
`24` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·75 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base371119

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 11, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 75

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (11, 1), (19, 1),
   (3, 3), (7, 2), (3, 4), (11, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (11, 1), (19, 1),
   (3, 3), (7, 2), (3, 4), (11, 2), (3, 5),
   (7, 3), (19, 2), (3, 6), (11, 3), (3, 7),
   (7, 4), (3, 8), (19, 3), (11, 4), (7, 5),
   (3, 9), (3, 10), (7, 6), (19, 4), (11, 5),
   (3, 11), (3, 12), (7, 7), (3, 13), (11, 6),
   (19, 5), (3, 14), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 495 + 75 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     82, 63, 84, 83, 79, 85, 128, 89, 98, 86, 100, 90,
     87, 92, 91, 105, 93, 102, 133, 106, 94, 108, 107, 95,
     109, 135, 140, 114, 110, 116, 115, 111, 117, 142, 121, 147,
     118, 149, 122, 119, 124, 123, 164, 125, 151, 156, 155, 126,
     157, 166, 127, 170, 158, 172, 171, 159, 173, 264, 193, 178,
     174, 180, 179, 175]
  , [     181, 195, 185, 197, 182, 201, 186, 183, 188, 187, 199, 189,
     203, 209, 205, 190, 290, 210, 191, 212, 211, 207, 213, 297,
     217, 226, 214, 228, 218, 215, 220, 219, 233, 221, 230, 306,
     234, 222, 236, 235, 223, 237, 313, 325, 242, 238, 244, 243,
     239, 245, 327, 249, 331, 246, 333, 250, 247, 252, 251, 340,
     253, 335, 341, 384]
  , [     254, 354, 342, 255, 346, 343, 348, 347, 361, 349, 358, 389,
     362, 350, 364, 363, 351, 365, 391, 396, 370, 366, 372, 371,
     367, 373, 398, 377, 403, 374, 405, 378, 375, 380, 379, 420,
     381, 407, 412, 411, 382, 413, 422, 383, 426, 414, 428, 427,
     415, 429, 515, 449, 434, 430, 436, 435, 431, 437, 451, 441,
     453, 438, 457, 442]
  , [     439, 444, 443, 455, 445, 459, 465, 461, 446, 537, 466, 447,
     468, 467, 463, 469, 539, 473, 482, 470, 484, 474, 471, 476,
     475, 489, 477, 486, 577, 490, 478, 492, 491, 479, 493, 579,
     569, 498, 494, 500, 499, 495, 501, 571, 505, 573, 502, 593,
     506, 503, 508, 507, 575, 509, 595, 591, 597, 510, 601, 610,
     511, 612, 602, 599]
  , [     604, 603, 617, 605, 614, 645, 618, 606, 620, 619, 607, 621,
     647, 652, 626, 622, 628, 627, 623, 629, 654, 633, 659, 630,
     661, 634, 631, 636, 635, 676, 637, 663, 668, 667, 638, 669,
     678, 639, 682, 670, 684, 683, 671, 685, 776, 705, 690, 686,
     692, 691, 687, 693, 707, 697, 709, 694, 713, 698, 695, 700,
     699, 711, 701, 715]
  , [     721, 717, 702, 802, 722, 703, 724, 723, 719, 725, 809, 729,
     738, 726, 740, 730, 727, 732, 731, 745, 733, 742, 818, 746,
     734, 748, 747, 735, 749, 825, 837, 754, 750, 756, 755, 751,
     757, 839, 761, 843, 758, 845, 762, 759, 764, 763, 852, 765,
     847, 853, 896, 766, 866, 854, 767, 858, 855, 860, 859, 873,
     861, 870, 901, 874]
  , [     862, 876, 875, 863, 877, 903, 908, 882, 878, 884, 883, 879,
     885, 910, 889, 915, 886, 917, 890, 887, 892, 891, 932, 893,
     919, 924, 923, 894, 925, 934, 895, 938, 926, 940, 939, 927,
     941]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 421,
    maskSum lsU (getMask i) = i + 75 := by decide

theorem M_ok : ∀ i ∈ Finset.range 421,
    maskSum lsU (getMask i) = i + 75 := by
  intro i hi
  have hi' : i < 421 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 75 ≤ n → n ≤ 495 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 75), ?_⟩
  have h := M_ok (n - 75) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 75 ≤ n → n + 75 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 75 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 75 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (75 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base371119
