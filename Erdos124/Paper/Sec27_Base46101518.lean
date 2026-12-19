import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 10, 15, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 10, 15, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `430` entries for the `10` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·28 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base46101518

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 10, 15, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 28

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (10, 1), (15, 1), (4, 2),
   (18, 1), (6, 2), (4, 3), (10, 2), (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (10, 1), (15, 1), (4, 2),
   (18, 1), (6, 2), (4, 3), (10, 2), (6, 3),
   (15, 2), (4, 4), (18, 2), (10, 3), (4, 5),
   (6, 4), (15, 3), (4, 6), (18, 3), (6, 5),
   (10, 4), (4, 7), (6, 6), (15, 4), (4, 8),
   (10, 5), (18, 4), (4, 9), (6, 7), (15, 5),
   (10, 6), (4, 10), (6, 8), (18, 5), (4, 11),
   (10, 7), (6, 9), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 457 + 28 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     35, 13, 21, 14, 22, 40, 38, 15, 23, 26, 39, 42,
     50, 27, 66, 43, 51, 29, 67, 30, 53, 46, 54, 31,
     70, 47, 55, 58, 71, 74, 82, 59, 98, 75, 83, 61,
     99, 62, 85, 78, 86, 63, 102, 79, 87, 90, 103, 106,
     114, 91, 133, 107, 115, 93, 160, 94, 117, 110, 118, 95,
     162, 111, 119, 122]
  , [     163, 141, 149, 123, 150, 168, 166, 125, 151, 126, 167, 170,
     178, 127, 194, 171, 179, 157, 195, 158, 181, 174, 182, 159,
     198, 175, 183, 186, 199, 202, 210, 187, 226, 203, 211, 189,
     227, 190, 213, 206, 214, 191, 230, 207, 215, 218, 231, 234,
     242, 219, 322, 235, 243, 221, 323, 222, 245, 238, 246, 223,
     326, 239, 247, 250]
  , [     327, 330, 338, 251, 354, 331, 339, 253, 355, 254, 341, 334,
     342, 255, 358, 335, 343, 346, 359, 362, 370, 347, 389, 363,
     371, 349, 416, 350, 373, 366, 374, 351, 418, 367, 375, 378,
     419, 397, 405, 379, 406, 424, 422, 381, 407, 382, 423, 426,
     434, 383, 450, 427, 435, 413, 451, 414, 437, 430, 438, 415,
     454, 431, 439, 442]
  , [     455, 458, 466, 443, 482, 459, 467, 445, 483, 446, 469, 462,
     470, 447, 486, 463, 471, 474, 487, 490, 498, 475, 531, 491,
     499, 477, 533, 478, 501, 494, 502, 479, 535, 495, 503, 506,
     562, 539, 578, 507, 563, 541, 579, 509, 565, 510, 566, 543,
     582, 511, 567, 570, 583, 586, 594, 571, 610, 587, 595, 573,
     611, 574, 597, 590]
  , [     598, 575, 614, 591, 599, 602, 615, 618, 626, 603, 645, 619,
     627, 605, 672, 606, 629, 622, 630, 607, 674, 623, 631, 634,
     675, 653, 661, 635, 662, 680, 678, 637, 663, 638, 679, 682,
     690, 639, 706, 683, 691, 669, 707, 670, 693, 686, 694, 671,
     710, 687, 695, 698, 711, 714, 722, 699, 738, 715, 723, 701,
     739, 702, 725, 718]
  , [     726, 703, 742, 719, 727, 730, 743, 746, 754, 731, 834, 747,
     755, 733, 835, 734, 757, 750, 758, 735, 838, 751, 759, 762,
     839, 842, 850, 763, 866, 843, 851, 765, 867, 766, 853, 846,
     854, 767, 870, 847, 855, 858, 871, 874, 882, 859, 901, 875,
     883, 861, 928, 862, 885, 878, 886, 863, 930, 879, 887, 890,
     931, 909, 917, 891]
  , [     918, 936, 934, 893, 919, 894, 935, 938, 946, 895, 962, 939,
     947, 925, 963, 926, 949, 942, 950, 927, 966, 943, 951, 954,
     967, 970, 978, 955, 994, 971, 979, 957, 995, 958, 981, 974,
     982, 959, 998, 975, 983, 986, 999, 1002, 1010, 987]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 430,
    maskSum lsU (getMask i) = i + 28 := by decide

theorem M_ok : ∀ i ∈ Finset.range 430,
    maskSum lsU (getMask i) = i + 28 := by
  intro i hi
  have hi' : i < 430 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 28 ≤ n → n ≤ 457 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 28), ?_⟩
  have h := M_ok (n - 28) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 28 ≤ n → n + 28 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 28 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 28 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (28 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base46101518
