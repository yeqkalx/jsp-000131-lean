import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 10, 21, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 10, 21, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `476` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·87 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45102123

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 10, 21, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 87

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (10, 1), (4, 2), (21, 1),
   (23, 1), (5, 2), (4, 3), (10, 2), (5, 3),
   (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (10, 1), (4, 2), (21, 1),
   (23, 1), (5, 2), (4, 3), (10, 2), (5, 3),
   (4, 4), (21, 2), (23, 2), (5, 4), (10, 3),
   (4, 5), (5, 5), (4, 6), (21, 3), (10, 4),
   (23, 3), (5, 6), (4, 7), (4, 8), (5, 7),
   (10, 5), (21, 4), (4, 9), (23, 4), (5, 8),
   (10, 6), (4, 10), (5, 9), (21, 5), (4, 11),
   (23, 5), (5, 10), (10, 7)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 562 + 87 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     160, 119, 121, 122, 161, 162, 193, 123, 124, 163, 164, 195,
     125, 126, 152, 166, 168, 127, 153, 154, 169, 170, 201, 155,
     156, 171, 172, 203, 157, 158, 173, 174, 205, 159, 227, 175,
     182, 184, 214, 216, 183, 185, 186, 217, 218, 233, 187, 188,
     219, 220, 235, 189, 190, 221, 222, 237, 191, 298, 223, 283,
     239, 246, 248, 331]
  , [     285, 247, 249, 250, 333, 287, 355, 251, 252, 312, 342, 344,
     253, 254, 314, 345, 346, 255, 315, 316, 347, 348, 363, 317,
     318, 349, 350, 365, 319, 392, 351, 611, 367, 374, 376, 598,
     416, 375, 377, 378, 417, 418, 449, 379, 380, 419, 420, 451,
     381, 382, 408, 422, 424, 383, 409, 410, 425, 426, 457, 411,
     412, 427, 428, 459]
  , [     413, 414, 429, 430, 461, 415, 483, 431, 438, 440, 470, 472,
     439, 441, 442, 473, 474, 489, 443, 444, 475, 476, 491, 445,
     446, 477, 478, 493, 447, 717, 479, 739, 495, 502, 504, 726,
     728, 503, 505, 506, 729, 730, 745, 507, 508, 731, 732, 747,
     509, 510, 733, 734, 749, 511, 810, 735, 795, 751, 758, 760,
     843, 797, 759, 761]
  , [     762, 845, 799, 867, 763, 764, 824, 854, 856, 765, 766, 826,
     857, 858, 767, 827, 828, 859, 860, 875, 829, 830, 861, 862,
     877, 831, 904, 863, 1053, 879, 886, 888, 1101, 928, 887, 889,
     890, 929, 930, 961, 891, 892, 931, 932, 963, 893, 894, 920,
     934, 936, 895, 921, 922, 937, 938, 969, 923, 924, 939, 940,
     971, 925, 926, 941]
  , [     942, 973, 927, 995, 943, 950, 952, 982, 984, 951, 953, 954,
     985, 986, 1001, 955, 956, 987, 988, 1003, 957, 958, 989, 990,
     1005, 959, 1196, 991, 1181, 1007, 1014, 1016, 1229, 1183, 1015, 1017,
     1018, 1208, 1238, 1240, 1019, 1020, 1210, 1241, 1242, 1021, 1022, 1212,
     1243, 1244, 1023, 1213, 1214, 1245, 1246, 1261, 1215, 1322, 1247, 1307,
     1263, 1270, 1272, 1355]
  , [     1309, 1271, 1273, 1274, 1357, 1311, 1379, 1275, 1276, 1336, 1366, 1368,
     1277, 1278, 1338, 1369, 1370, 1279, 1339, 1340, 1371, 1372, 1387, 1341,
     1342, 1373, 1374, 1389, 1343, 1416, 1375, 1635, 1391, 1398, 1400, 1622,
     1440, 1399, 1401, 1402, 1441, 1442, 1473, 1403, 1404, 1443, 1444, 1475,
     1405, 1406, 1432, 1446, 1448, 1407, 1433, 1434, 1449, 1450, 1481, 1435,
     1436, 1451, 1452, 1483]
  , [     1437, 1438, 1453, 1454, 1485, 1439, 1507, 1455, 1462, 1464, 1494, 1496,
     1463, 1465, 1466, 1497, 1498, 1513, 1467, 1468, 1499, 1500, 1515, 1469,
     1470, 1501, 1502, 1517, 1471, 1741, 1503, 1763, 1519, 1526, 1528, 1750,
     1752, 1527, 1529, 1530, 1753, 1754, 1769, 1531, 1532, 1755, 1756, 1771,
     1533, 1534, 1757, 1758, 1773, 1535, 1834, 1759, 1819, 1775, 1782, 1784,
     1867, 1821, 1783, 1785]
  , [     1786, 1869, 1823, 1891, 1787, 1788, 1848, 1878, 1880, 1789, 1790, 1850,
     1881, 1882, 1791, 1851, 1852, 1883, 1884, 1899, 1853, 1854, 1885, 1886,
     1901, 1855, 1928, 1887]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 476,
    maskSum lsU (getMask i) = i + 87 := by decide

theorem M_ok : ∀ i ∈ Finset.range 476,
    maskSum lsU (getMask i) = i + 87 := by
  intro i hi
  have hi' : i < 476 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 87 ≤ n → n ≤ 562 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 87), ?_⟩
  have h := M_ok (n - 87) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 87 ≤ n → n + 87 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 87 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 87 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (87 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45102123
