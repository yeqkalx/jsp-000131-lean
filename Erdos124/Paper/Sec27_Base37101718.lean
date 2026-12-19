import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 10, 17, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 10, 17, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `463` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·51 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37101718

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 10, 17, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 51

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (17, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (10, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (17, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (10, 2),
   (3, 5), (17, 2), (18, 2), (7, 3), (3, 6),
   (10, 3), (3, 7), (7, 4), (17, 3), (18, 3),
   (3, 8), (10, 4), (7, 5), (3, 9), (3, 10),
   (17, 4), (10, 5), (18, 4), (7, 6), (3, 11),
   (3, 12), (7, 7), (10, 6), (17, 5), (3, 13),
   (18, 5), (3, 14), (7, 8), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 513 + 51 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     54, 58, 78, 55, 59, 79, 61, 105, 131, 86, 62, 106,
     87, 63, 107, 93, 109, 135, 114, 94, 110, 115, 95, 111,
     121, 147, 163, 118, 122, 169, 119, 123, 154, 125, 151, 155,
     171, 126, 173, 260, 127, 158, 174, 179, 159, 175, 185, 205,
     288, 182, 186, 206, 183, 187, 207, 189, 233, 275, 214, 190,
     234, 215, 191, 235]
  , [     221, 237, 279, 242, 222, 238, 243, 223, 239, 249, 302, 307,
     246, 250, 313, 247, 251, 310, 253, 334, 311, 315, 254, 317,
     361, 255, 342, 318, 362, 343, 319, 363, 349, 365, 391, 370,
     350, 366, 371, 351, 367, 377, 403, 419, 374, 378, 425, 375,
     379, 410, 381, 407, 411, 427, 382, 429, 622, 383, 414, 430,
     435, 415, 431, 441]
  , [     461, 681, 438, 442, 462, 439, 443, 463, 445, 489, 685, 470,
     446, 490, 471, 447, 491, 477, 493, 717, 498, 478, 494, 499,
     479, 495, 505, 701, 745, 502, 506, 702, 503, 507, 703, 509,
     733, 749, 791, 510, 734, 750, 511, 735, 751, 761, 814, 819,
     758, 762, 825, 759, 763, 822, 765, 846, 823, 827, 766, 829,
     873, 767, 854, 830]
  , [     874, 855, 831, 875, 861, 877, 903, 882, 862, 878, 883, 863,
     879, 889, 915, 931, 886, 890, 937, 887, 891, 922, 893, 919,
     923, 939, 894, 941, 1059, 895, 926, 942, 947, 927, 943, 953,
     973, 1051, 950, 954, 974, 951, 955, 975, 957, 1001, 1055, 982,
     958, 1002, 983, 959, 1003, 989, 1005, 1083, 1010, 990, 1006, 1011,
     991, 1007, 1017, 1111]
  , [     1087, 1014, 1018, 1133, 1015, 1019, 1118, 1021, 1139, 1119, 1135, 1022,
     1171, 1187, 1023, 1146, 1193, 1143, 1147, 1178, 1149, 1175, 1179, 1195,
     1150, 1197, 1284, 1151, 1182, 1198, 1203, 1183, 1199, 1209, 1229, 1312,
     1206, 1210, 1230, 1207, 1211, 1231, 1213, 1257, 1299, 1238, 1214, 1258,
     1239, 1215, 1259, 1245, 1261, 1303, 1266, 1246, 1262, 1267, 1247, 1263,
     1273, 1326, 1331, 1270]
  , [     1274, 1337, 1271, 1275, 1334, 1277, 1358, 1335, 1339, 1278, 1341, 1385,
     1279, 1366, 1342, 1386, 1367, 1343, 1387, 1373, 1389, 1415, 1394, 1374,
     1390, 1395, 1375, 1391, 1401, 1427, 1443, 1398, 1402, 1449, 1399, 1403,
     1434, 1405, 1431, 1435, 1451, 1406, 1453, 1646, 1407, 1438, 1454, 1459,
     1439, 1455, 1465, 1485, 1705, 1462, 1466, 1486, 1463, 1467, 1487, 1469,
     1513, 1709, 1494, 1470]
  , [     1514, 1495, 1471, 1515, 1501, 1517, 1741, 1522, 1502, 1518, 1523, 1503,
     1519, 1529, 1725, 1769, 1526, 1530, 1726, 1527, 1531, 1727, 1533, 1757,
     1773, 1815, 1534, 1758, 1774, 1535, 1759, 1775, 1785, 1838, 1843, 1782,
     1786, 1849, 1783, 1787, 1846, 1789, 1870, 1847, 1851, 1790, 1853, 1897,
     1791, 1878, 1854, 1898, 1879, 1855, 1899, 1885, 1901, 1927, 1906, 1886,
     1902, 1907, 1887, 1903]
  , [     1913, 1939, 1955, 1910, 1914, 1961, 1911, 1915, 1946, 1917, 1943, 1947,
     1963, 1918, 1965]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 463,
    maskSum lsU (getMask i) = i + 51 := by decide

theorem M_ok : ∀ i ∈ Finset.range 463,
    maskSum lsU (getMask i) = i + 51 := by
  intro i hi
  have hi' : i < 463 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 51 ≤ n → n ≤ 513 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 51), ?_⟩
  have h := M_ok (n - 51) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 51 ≤ n → n + 51 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 51 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 51 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (51 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37101718
