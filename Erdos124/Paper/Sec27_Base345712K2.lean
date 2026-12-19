import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 5, 7, 12}`, `k = 2`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 5, 7, 12}` and the cutoff `k = 2` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `464` entries for the `11` smallest labels of the row; the remaining
`34` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 2` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·288 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base345712K2

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 5, 7, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 288

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 2), (4, 2), (5, 2), (3, 3), (7, 2),
   (4, 3), (3, 4), (5, 3), (12, 2), (3, 5),
   (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 2), (4, 2), (5, 2), (3, 3), (7, 2),
   (4, 3), (3, 4), (5, 3), (12, 2), (3, 5),
   (4, 4), (7, 3), (5, 4), (3, 6), (4, 5),
   (12, 3), (3, 7), (7, 4), (5, 5), (4, 6),
   (3, 8), (5, 6), (4, 7), (7, 5), (3, 9),
   (12, 4), (3, 10), (4, 8), (5, 7), (7, 6),
   (3, 11), (12, 5), (4, 9), (5, 8), (3, 12),
   (7, 7), (4, 10), (3, 13), (5, 9), (12, 6),
   (4, 11), (3, 14), (7, 8), (5, 10), (3, 15)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 16 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 2 ≤ p.2 → labelWeight p < Y → p.2 < 16 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 16 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 2 Y =
    (D₀ ×ˢ Finset.range 16).filter (fun p ↦ 2 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 2 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 2 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 751 + 288 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     183, 213, 187, 217, 528, 313, 387, 227, 214, 232, 218, 189,
     314, 344, 335, 389, 229, 215, 190, 219, 341, 315, 345, 230,
     394, 234, 355, 191, 221, 346, 317, 240, 231, 395, 235, 222,
     343, 318, 347, 401, 241, 1057, 358, 237, 223, 416, 319, 242,
     1058, 398, 238, 359, 578, 363, 350, 403, 243, 408, 248, 239,
     550, 418, 365, 351]
  , [     405, 245, 370, 249, 560, 366, 419, 406, 246, 410, 250, 371,
     1096, 376, 367, 421, 407, 247, 411, 251, 373, 592, 377, 451,
     426, 456, 1073, 374, 253, 378, 432, 423, 453, 427, 414, 254,
     375, 594, 379, 433, 569, 458, 429, 415, 255, 566, 434, 381,
     455, 430, 459, 770, 610, 1081, 382, 435, 465, 440, 431, 461,
     771, 611, 480, 383]
  , [     437, 573, 441, 1079, 651, 773, 613, 438, 467, 442, 472, 463,
     774, 614, 482, 618, 439, 469, 443, 473, 654, 624, 615, 483,
     470, 488, 474, 445, 664, 655, 625, 1117, 485, 471, 446, 475,
     786, 626, 1118, 486, 622, 490, 662, 447, 477, 787, 627, 496,
     487, 623, 491, 478, 681, 667, 789, 629, 497, 633, 707, 493,
     479, 790, 630, 498]
  , [     634, 688, 494, 709, 683, 670, 791, 631, 499, 635, 504, 495,
     714, 685, 671, 840, 1221, 501, 637, 505, 686, 715, 837, 811,
     502, 638, 506, 721, 696, 687, 717, 842, 813, 503, 639, 507,
     818, 697, 839, 814, 843, 897, 694, 723, 509, 728, 719, 824,
     815, 738, 1209, 510, 725, 699, 729, 1206, 825, 899, 739, 726,
     511, 730, 701, 826]
  , [     856, 847, 901, 741, 727, 702, 731, 853, 827, 857, 742, 906,
     746, 867, 703, 733, 858, 829, 752, 743, 907, 747, 734, 855,
     830, 859, 913, 753, 1245, 870, 749, 735, 928, 831, 754, 1246,
     910, 750, 871, 1425, 875, 862, 915, 755, 920, 760, 751, 1266,
     930, 877, 863, 917, 757, 882, 761, 1427, 878, 931, 918, 758,
     922, 762, 883, 1375]
  , [     888, 879, 933, 919, 759, 923, 763, 885, 1270, 889, 963, 938,
     968, 1400, 886, 765, 890, 944, 935, 965, 939, 926, 766, 887,
     1450, 891, 945, 1398, 970, 941, 927, 767, 1477, 946, 893, 967,
     942, 971, 1403, 1457, 1593, 894, 947, 977, 952, 943, 973, 1405,
     1479, 992, 895, 949, 1634, 953, 1406, 1459, 1489, 1464, 950, 979,
     954, 984, 975, 1407]
  , [     1461, 994, 1465, 951, 981, 955, 985, 1462, 1491, 1466, 995, 982,
     1000, 986, 957, 1642, 1463, 1493, 1467, 997, 983, 958, 987, 1507,
     1494, 1512, 998, 1469, 1002, 1679, 959, 989, 1509, 1495, 1008, 999,
     1810, 1003, 990, 1510, 1646, 1514, 1686, 1009, 1501, 1811, 1005, 991,
     1511, 1647, 1010, 1502, 1705, 1006, 1813, 1653, 1521, 1657, 1731, 1011,
     1503, 1016, 1007, 1522]
  , [     1658, 1712, 1518, 1733, 1013, 1694, 1017, 1655, 1523, 1659, 1528, 1014,
     1738, 1018, 1695, 1864]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 464,
    maskSum lsU (getMask i) = i + 288 := by decide

theorem M_ok : ∀ i ∈ Finset.range 464,
    maskSum lsU (getMask i) = i + 288 := by
  intro i hi
  have hi' : i < 464 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 288 ≤ n → n ≤ 751 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 288), ?_⟩
  have h := M_ok (n - 288) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 288 ≤ n → n + 288 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 2 Y \ lsU.toFinset, labelWeight p + 2 * 288 ≤
    (∑ q ∈ (labelsBelow D₀ 2 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 288 ≤ (∑ q ∈ labelsBelow D₀ 2 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 2`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 2 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (288 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 2 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 2) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 5, 7, 12}`. -/
def D₁ : Finset ℕ := {3, 4, 5, 7, 12}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 59 / 44 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 2 : ℚ) * (d - 1 : ℚ)⁻¹ = 1643 / 44 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 2 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base345712K2
