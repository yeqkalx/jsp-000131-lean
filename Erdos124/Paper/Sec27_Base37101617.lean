import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 10, 16, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 10, 16, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `465` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·49 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37101617

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 10, 16, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 49

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (16, 1),
   (17, 1), (3, 3), (7, 2), (3, 4), (10, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (16, 1),
   (17, 1), (3, 3), (7, 2), (3, 4), (10, 2),
   (3, 5), (16, 2), (17, 2), (7, 3), (3, 6),
   (10, 3), (3, 7), (7, 4), (16, 3), (17, 3),
   (3, 8), (10, 4), (7, 5), (3, 9), (3, 10),
   (16, 4), (17, 4), (10, 5), (7, 6), (3, 11),
   (3, 12), (7, 7), (10, 6), (16, 5), (17, 5),
   (3, 13), (3, 14), (7, 8), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 513 + 49 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     54, 58, 98, 55, 59, 99, 61, 79, 105, 132, 62, 90,
     106, 63, 91, 107, 93, 109, 114, 135, 94, 110, 141, 95,
     111, 148, 142, 118, 122, 143, 119, 123, 150, 125, 170, 151,
     155, 126, 157, 173, 127, 260, 158, 174, 202, 159, 175, 203,
     262, 182, 186, 226, 183, 187, 227, 189, 207, 233, 270, 190,
     218, 234, 191, 219]
  , [     235, 221, 237, 242, 283, 222, 238, 301, 223, 239, 286, 302,
     246, 250, 303, 247, 251, 310, 253, 354, 311, 315, 254, 317,
     335, 255, 388, 318, 346, 362, 319, 347, 363, 349, 365, 370,
     391, 350, 366, 397, 351, 367, 404, 398, 374, 378, 399, 375,
     379, 406, 381, 426, 407, 411, 382, 413, 429, 383, 653, 414,
     430, 458, 415, 431]
  , [     459, 655, 438, 442, 482, 439, 443, 483, 445, 463, 489, 685,
     446, 474, 490, 447, 475, 491, 477, 493, 498, 694, 478, 494,
     695, 479, 495, 701, 719, 502, 506, 702, 503, 507, 703, 509,
     747, 733, 749, 510, 795, 734, 511, 813, 735, 751, 798, 814,
     758, 762, 815, 759, 763, 822, 765, 866, 823, 827, 766, 829,
     847, 767, 900, 830]
  , [     858, 874, 831, 859, 875, 861, 877, 882, 903, 862, 878, 909,
     863, 879, 916, 910, 886, 890, 911, 887, 891, 918, 893, 938,
     919, 923, 894, 925, 941, 895, 1045, 926, 942, 970, 927, 943,
     971, 1047, 950, 954, 994, 951, 955, 995, 957, 975, 1001, 1055,
     958, 986, 1002, 959, 987, 1003, 989, 1005, 1010, 1085, 990, 1006,
     1156, 991, 1007, 1130]
  , [     1087, 1014, 1018, 1117, 1015, 1019, 1159, 1021, 1134, 1165, 1119, 1022,
     1172, 1166, 1023, 1146, 1167, 1143, 1147, 1174, 1149, 1194, 1175, 1179,
     1150, 1181, 1197, 1151, 1284, 1182, 1198, 1226, 1183, 1199, 1227, 1286,
     1206, 1210, 1250, 1207, 1211, 1251, 1213, 1231, 1257, 1294, 1214, 1242,
     1258, 1215, 1243, 1259, 1245, 1261, 1266, 1307, 1246, 1262, 1325, 1247,
     1263, 1310, 1326, 1270]
  , [     1274, 1327, 1271, 1275, 1334, 1277, 1378, 1335, 1339, 1278, 1341, 1359,
     1279, 1412, 1342, 1370, 1386, 1343, 1371, 1387, 1373, 1389, 1394, 1415,
     1374, 1390, 1421, 1375, 1391, 1428, 1422, 1398, 1402, 1423, 1399, 1403,
     1430, 1405, 1450, 1431, 1435, 1406, 1437, 1453, 1407, 1677, 1438, 1454,
     1482, 1439, 1455, 1483, 1679, 1462, 1466, 1506, 1463, 1467, 1507, 1469,
     1487, 1513, 1709, 1470]
  , [     1498, 1514, 1471, 1499, 1515, 1501, 1517, 1522, 1718, 1502, 1518, 1719,
     1503, 1519, 1725, 1743, 1526, 1530, 1726, 1527, 1531, 1727, 1533, 1771,
     1757, 1773, 1534, 1819, 1758, 1535, 1837, 1759, 1775, 1822, 1838, 1782,
     1786, 1839, 1783, 1787, 1846, 1789, 1890, 1847, 1851, 1790, 1853, 1871,
     1791, 1924, 1854, 1882, 1898, 1855, 1883, 1899, 1885, 1901, 1906, 1927,
     1886, 1902, 1933, 1887]
  , [     1903, 1940, 1934, 1910, 1914, 1935, 1911, 1915, 1942, 1917, 1962, 1943,
     1947, 1918, 1949, 1965, 1919]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 465,
    maskSum lsU (getMask i) = i + 49 := by decide

theorem M_ok : ∀ i ∈ Finset.range 465,
    maskSum lsU (getMask i) = i + 49 := by
  intro i hi
  have hi' : i < 465 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 49 ≤ n → n ≤ 513 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 49), ?_⟩
  have h := M_ok (n - 49) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 49 ≤ n → n + 49 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 49 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 49 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (49 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37101617
