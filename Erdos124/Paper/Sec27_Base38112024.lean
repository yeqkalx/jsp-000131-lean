import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 20, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 20, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `456` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·78 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38112024

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 20, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 78

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (20, 1),
   (24, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (20, 1),
   (24, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (3, 5), (20, 2), (8, 3), (24, 2), (3, 6),
   (11, 3), (3, 7), (8, 4), (3, 8), (20, 3),
   (24, 3), (11, 4), (3, 9), (8, 5), (3, 10),
   (20, 4), (11, 5), (3, 11), (8, 6), (24, 4),
   (3, 12), (3, 13), (11, 6), (8, 7), (20, 5),
   (3, 14), (24, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 533 + 78 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     95, 110, 116, 134, 111, 117, 135, 121, 139, 141, 118, 258,
     122, 119, 142, 123, 125, 143, 149, 164, 153, 126, 165, 150,
     127, 154, 151, 166, 155, 157, 167, 270, 171, 173, 158, 203,
     205, 159, 174, 180, 225, 175, 181, 279, 185, 213, 228, 182,
     227, 186, 183, 233, 187, 189, 230, 219, 221, 231, 190, 235,
     237, 191, 341, 356]
  , [     223, 238, 244, 311, 239, 245, 317, 249, 347, 349, 246, 318,
     250, 247, 319, 251, 253, 351, 366, 372, 390, 254, 373, 391,
     255, 395, 397, 374, 587, 378, 375, 398, 379, 381, 399, 405,
     420, 409, 382, 421, 406, 383, 410, 407, 422, 411, 413, 423,
     603, 427, 429, 414, 459, 461, 415, 430, 436, 481, 431, 437,
     646, 441, 469, 484]
  , [     438, 483, 442, 439, 489, 443, 445, 486, 475, 477, 487, 446,
     491, 493, 447, 677, 662, 479, 494, 500, 678, 495, 501, 679,
     505, 683, 685, 502, 715, 506, 503, 686, 507, 509, 687, 693,
     791, 697, 510, 740, 694, 511, 698, 695, 745, 699, 701, 742,
     731, 733, 743, 702, 747, 749, 703, 853, 868, 735, 750, 756,
     823, 751, 757, 829]
  , [     761, 859, 861, 758, 830, 762, 759, 831, 763, 765, 863, 878,
     884, 902, 766, 885, 903, 767, 907, 909, 886, 1054, 890, 887,
     910, 891, 893, 911, 917, 932, 921, 894, 933, 918, 895, 922,
     919, 934, 923, 925, 935, 1126, 939, 941, 926, 971, 973, 927,
     942, 948, 993, 943, 949, 1140, 953, 981, 996, 950, 995, 954,
     951, 1001, 955, 957]
  , [     998, 987, 989, 999, 958, 1003, 1005, 959, 1150, 1189, 991, 1006,
     1012, 1175, 1007, 1013, 1181, 1017, 1294, 1195, 1014, 1182, 1018, 1015,
     1183, 1019, 1021, 1249, 1199, 1205, 1303, 1022, 1237, 1252, 1023, 1251,
     1210, 1207, 1257, 1211, 1213, 1254, 1243, 1245, 1255, 1214, 1259, 1261,
     1215, 1365, 1380, 1247, 1262, 1268, 1335, 1263, 1269, 1341, 1273, 1371,
     1373, 1270, 1342, 1274]
  , [     1271, 1343, 1275, 1277, 1375, 1390, 1396, 1414, 1278, 1397, 1415, 1279,
     1419, 1421, 1398, 1611, 1402, 1399, 1422, 1403, 1405, 1423, 1429, 1444,
     1433, 1406, 1445, 1430, 1407, 1434, 1431, 1446, 1435, 1437, 1447, 1627,
     1451, 1453, 1438, 1483, 1485, 1439, 1454, 1460, 1505, 1455, 1461, 1670,
     1465, 1493, 1508, 1462, 1507, 1466, 1463, 1513, 1467, 1469, 1510, 1499,
     1501, 1511, 1470, 1515]
  , [     1517, 1471, 1701, 1686, 1503, 1518, 1524, 1702, 1519, 1525, 1703, 1529,
     1707, 1709, 1526, 1739, 1530, 1527, 1710, 1531, 1533, 1711, 1717, 1815,
     1721, 1534, 1764, 1718, 1535, 1722, 1719, 1769, 1723, 1725, 1766, 1755,
     1757, 1767, 1726, 1771, 1773, 1727, 1877, 1892, 1759, 1774, 1780, 1847,
     1775, 1781, 1853, 1785, 1883, 1885, 1782, 1854, 1786, 1783, 1855, 1787,
     1789, 1887, 1902, 1908]
  , [     1926, 1790, 1909, 1927, 1791, 1931, 1933, 1910]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 456,
    maskSum lsU (getMask i) = i + 78 := by decide

theorem M_ok : ∀ i ∈ Finset.range 456,
    maskSum lsU (getMask i) = i + 78 := by
  intro i hi
  have hi' : i < 456 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 78 ≤ n → n ≤ 533 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 78), ?_⟩
  have h := M_ok (n - 78) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 78 ≤ n → n + 78 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 78 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 78 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (78 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38112024
