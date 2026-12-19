import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 10, 16, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 10, 16, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `462` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·52 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37101620

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 10, 16, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 52

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (16, 1),
   (20, 1), (3, 3), (7, 2), (3, 4), (10, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (16, 1),
   (20, 1), (3, 3), (7, 2), (3, 4), (10, 2),
   (3, 5), (16, 2), (7, 3), (20, 2), (3, 6),
   (10, 3), (3, 7), (7, 4), (16, 3), (3, 8),
   (20, 3), (10, 4), (7, 5), (3, 9), (3, 10),
   (16, 4), (10, 5), (7, 6), (20, 4), (3, 11),
   (3, 12), (7, 7), (10, 6), (16, 5), (3, 13),
   (20, 5), (3, 14), (7, 8), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 513 + 52 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     54, 58, 98, 55, 59, 99, 61, 86, 90, 133, 62, 91,
     106, 63, 103, 107, 135, 94, 114, 141, 95, 110, 148, 117,
     111, 149, 143, 118, 122, 150, 119, 123, 151, 125, 170, 157,
     167, 126, 260, 158, 127, 202, 159, 174, 203, 181, 175, 210,
     263, 182, 186, 226, 183, 187, 227, 189, 214, 218, 271, 190,
     219, 234, 191, 231]
  , [     235, 283, 222, 242, 295, 223, 238, 286, 245, 239, 287, 302,
     246, 250, 303, 247, 251, 310, 253, 354, 311, 315, 254, 317,
     342, 255, 389, 318, 347, 362, 319, 359, 363, 391, 350, 370,
     397, 351, 366, 404, 373, 367, 405, 399, 374, 378, 406, 375,
     379, 407, 381, 426, 413, 423, 382, 653, 414, 383, 458, 415,
     430, 459, 437, 431]
  , [     466, 662, 438, 442, 482, 439, 443, 483, 445, 470, 474, 670,
     446, 475, 490, 447, 487, 491, 687, 478, 498, 694, 479, 494,
     695, 501, 495, 701, 726, 502, 506, 702, 503, 507, 703, 509,
     747, 795, 734, 510, 807, 735, 511, 798, 757, 751, 799, 814,
     758, 762, 815, 759, 763, 822, 765, 866, 823, 827, 766, 829,
     854, 767, 901, 830]
  , [     859, 874, 831, 871, 875, 903, 862, 882, 909, 863, 878, 916,
     885, 879, 917, 911, 886, 890, 918, 887, 891, 919, 893, 938,
     925, 935, 894, 1045, 926, 895, 970, 927, 942, 971, 949, 943,
     978, 1053, 950, 954, 994, 951, 955, 995, 957, 982, 986, 1077,
     958, 987, 1002, 959, 999, 1003, 1079, 990, 1010, 1085, 991, 1006,
     1157, 1013, 1007, 1130]
  , [     1087, 1014, 1018, 1159, 1015, 1019, 1165, 1021, 1134, 1172, 1141, 1022,
     1173, 1167, 1023, 1146, 1174, 1143, 1147, 1175, 1149, 1194, 1181, 1191,
     1150, 1284, 1182, 1151, 1226, 1183, 1198, 1227, 1205, 1199, 1234, 1287,
     1206, 1210, 1250, 1207, 1211, 1251, 1213, 1238, 1242, 1295, 1214, 1243,
     1258, 1215, 1255, 1259, 1307, 1246, 1266, 1319, 1247, 1262, 1310, 1269,
     1263, 1311, 1326, 1270]
  , [     1274, 1327, 1271, 1275, 1334, 1277, 1378, 1335, 1339, 1278, 1341, 1366,
     1279, 1413, 1342, 1371, 1386, 1343, 1383, 1387, 1415, 1374, 1394, 1421,
     1375, 1390, 1428, 1397, 1391, 1429, 1423, 1398, 1402, 1430, 1399, 1403,
     1431, 1405, 1450, 1437, 1447, 1406, 1677, 1438, 1407, 1482, 1439, 1454,
     1483, 1461, 1455, 1490, 1686, 1462, 1466, 1506, 1463, 1467, 1507, 1469,
     1494, 1498, 1694, 1470]
  , [     1499, 1514, 1471, 1511, 1515, 1711, 1502, 1522, 1718, 1503, 1518, 1719,
     1525, 1519, 1725, 1750, 1526, 1530, 1726, 1527, 1531, 1727, 1533, 1771,
     1819, 1758, 1534, 1831, 1759, 1535, 1822, 1781, 1775, 1823, 1838, 1782,
     1786, 1839, 1783, 1787, 1846, 1789, 1890, 1847, 1851, 1790, 1853, 1878,
     1791, 1925, 1854, 1883, 1898, 1855, 1895, 1899, 1927, 1886, 1906, 1933,
     1887, 1902, 1940, 1909]
  , [     1903, 1941, 1935, 1910, 1914, 1942, 1911, 1915, 1943, 1917, 1962, 1949,
     1959, 1918]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 462,
    maskSum lsU (getMask i) = i + 52 := by decide

theorem M_ok : ∀ i ∈ Finset.range 462,
    maskSum lsU (getMask i) = i + 52 := by
  intro i hi
  have hi' : i < 462 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 52 ≤ n → n ≤ 513 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 52), ?_⟩
  have h := M_ok (n - 52) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 52 ≤ n → n + 52 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 52 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 52 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (52 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37101620
