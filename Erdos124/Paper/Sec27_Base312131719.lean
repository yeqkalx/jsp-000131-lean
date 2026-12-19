import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 12, 13, 17, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 12, 13, 17, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `402` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·168 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base312131719

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 12, 13, 17, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 168

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (12, 1), (13, 1), (17, 1),
   (19, 1), (3, 3), (3, 4), (12, 2), (13, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (12, 1), (13, 1), (17, 1),
   (19, 1), (3, 3), (3, 4), (12, 2), (13, 2),
   (3, 5), (17, 2), (19, 2), (3, 6), (12, 3),
   (3, 7), (13, 3), (17, 3), (3, 8), (19, 3),
   (3, 9), (12, 4), (13, 4), (3, 10), (17, 4),
   (19, 4), (3, 11), (12, 5), (13, 5), (3, 12),
   (17, 5), (3, 13), (19, 5), (12, 6), (3, 14),
   (13, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 569 + 168 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     247, 251, 274, 320, 253, 275, 280, 291, 277, 281, 254, 297,
     304, 255, 278, 282, 294, 279, 283, 295, 299, 285, 352, 301,
     307, 312, 523, 286, 313, 302, 287, 333, 303, 310, 314, 341,
     311, 315, 361, 368, 317, 342, 346, 358, 343, 347, 318, 363,
     349, 319, 365, 371, 376, 569, 350, 377, 366, 351, 566, 367,
     374, 378, 571, 375]
  , [     379, 573, 386, 381, 614, 387, 392, 574, 389, 382, 400, 621,
     383, 401, 390, 394, 633, 391, 395, 402, 448, 397, 403, 408,
     419, 405, 409, 398, 425, 432, 399, 406, 410, 422, 407, 411,
     423, 427, 413, 480, 429, 435, 440, 651, 414, 441, 430, 415,
     461, 431, 438, 442, 469, 439, 443, 489, 496, 445, 470, 474,
     486, 471, 475, 446]
  , [     491, 477, 447, 493, 499, 504, 697, 478, 505, 494, 479, 694,
     495, 502, 506, 699, 503, 507, 701, 726, 509, 742, 727, 731,
     702, 747, 510, 703, 749, 511, 760, 1142, 734, 761, 750, 735,
     800, 751, 758, 762, 1155, 759, 763, 786, 832, 765, 787, 792,
     803, 789, 793, 766, 809, 816, 767, 790, 794, 806, 791, 795,
     807, 811, 797, 864]
  , [     813, 819, 824, 1178, 798, 825, 814, 799, 845, 815, 822, 826,
     853, 823, 827, 873, 880, 829, 854, 858, 870, 855, 859, 830,
     875, 861, 831, 877, 883, 888, 1242, 862, 889, 878, 863, 1259,
     879, 886, 890, 1267, 887, 891, 1246, 898, 893, 1247, 899, 904,
     1270, 901, 894, 912, 1275, 895, 913, 902, 906, 1304, 903, 907,
     914, 960, 909, 915]
  , [     920, 931, 917, 921, 910, 937, 944, 911, 918, 922, 934, 919,
     923, 935, 939, 925, 992, 941, 947, 952, 1334, 926, 953, 942,
     927, 973, 943, 950, 954, 981, 951, 955, 1001, 1008, 957, 982,
     986, 998, 983, 987, 958, 1003, 989, 959, 1005, 1011, 1016, 1398,
     990, 1017, 1006, 991, 1597, 1007, 1014, 1018, 1411, 1015, 1019, 1413,
     1406, 1021, 1645, 1407]
  , [     1425, 1414, 1418, 1022, 1415, 1419, 1023, 1472, 1421, 1427, 1432, 1443,
     1429, 1433, 1422, 1449, 1456, 1423, 1430, 1434, 1446, 1431, 1435, 1447,
     1451, 1437, 1504, 1453, 1459, 1464, 1675, 1438, 1465, 1454, 1439, 1485,
     1455, 1462, 1466, 1493, 1463, 1467, 1513, 1520, 1469, 1494, 1498, 1510,
     1495, 1499, 1470, 1515, 1501, 1471, 1517, 1523, 1528, 1721, 1502, 1529,
     1518, 1503, 1718, 1519]
  , [     1526, 1530, 1723, 1527, 1531, 1725, 1750, 1533, 1766, 1751, 1755, 1726,
     1771, 1534, 1727, 1773, 1535, 1784]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 402,
    maskSum lsU (getMask i) = i + 168 := by decide

theorem M_ok : ∀ i ∈ Finset.range 402,
    maskSum lsU (getMask i) = i + 168 := by
  intro i hi
  have hi' : i < 402 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 168 ≤ n → n ≤ 569 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 168), ?_⟩
  have h := M_ok (n - 168) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 168 ≤ n → n + 168 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 168 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 168 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (168 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base312131719
