import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 17, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 17, 25}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `506` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·44 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4571725

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 17, 25}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 44

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (17, 1),
   (5, 2), (25, 1), (7, 2), (4, 3), (5, 3),
   (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (4, 2), (17, 1),
   (5, 2), (25, 1), (7, 2), (4, 3), (5, 3),
   (4, 4), (17, 2), (7, 3), (5, 4), (25, 2),
   (4, 5), (7, 4), (5, 5), (4, 6), (17, 3),
   (5, 6), (25, 3), (4, 7), (7, 5), (4, 8),
   (5, 7), (17, 4), (7, 6), (4, 9), (5, 8),
   (25, 4), (7, 7), (4, 10), (17, 5), (5, 9),
   (4, 11), (7, 8), (5, 10), (25, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 549 + 44 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     29, 30, 42, 50, 44, 31, 43, 51, 45, 46, 54, 98,
     132, 47, 55, 99, 133, 101, 57, 58, 256, 60, 103, 59,
     257, 61, 62, 106, 114, 108, 63, 107, 115, 109, 110, 118,
     263, 143, 111, 119, 265, 165, 153, 121, 122, 156, 124, 155,
     123, 157, 125, 126, 178, 172, 159, 127, 179, 173, 174, 182,
     226, 295, 175, 183]
  , [     227, 286, 229, 185, 186, 287, 188, 231, 187, 302, 189, 190,
     234, 242, 236, 191, 235, 243, 237, 238, 246, 316, 359, 239,
     247, 317, 318, 362, 249, 250, 319, 252, 371, 251, 366, 253,
     254, 399, 367, 375, 255, 421, 409, 377, 378, 412, 380, 411,
     379, 413, 381, 382, 434, 428, 415, 383, 435, 429, 430, 438,
     482, 541, 431, 439]
  , [     483, 556, 485, 441, 442, 557, 444, 487, 443, 644, 445, 446,
     490, 498, 492, 447, 491, 499, 493, 494, 502, 769, 573, 495,
     503, 626, 620, 575, 505, 506, 621, 508, 630, 507, 655, 509,
     510, 777, 677, 665, 511, 634, 668, 636, 667, 635, 669, 637,
     638, 690, 684, 671, 639, 691, 685, 686, 694, 738, 807, 687,
     695, 739, 798, 741]
  , [     697, 698, 799, 700, 743, 699, 814, 701, 702, 746, 754, 748,
     703, 747, 755, 749, 750, 758, 828, 871, 751, 759, 829, 830,
     874, 761, 762, 831, 764, 883, 763, 878, 765, 766, 911, 879,
     887, 767, 933, 921, 889, 890, 924, 892, 923, 891, 925, 893,
     894, 946, 940, 927, 895, 947, 941, 942, 950, 994, 1050, 943,
     951, 995, 1051, 997]
  , [     953, 954, 1066, 956, 999, 955, 1067, 957, 958, 1002, 1010, 1004,
     959, 1003, 1011, 1005, 1006, 1014, 1081, 1082, 1007, 1015, 1127, 1083,
     1281, 1017, 1018, 1130, 1020, 1132, 1019, 1131, 1021, 1022, 1134, 1142,
     1287, 1023, 1135, 1143, 1289, 1189, 1177, 1145, 1146, 1180, 1148, 1179,
     1147, 1181, 1149, 1150, 1202, 1196, 1183, 1151, 1203, 1197, 1198, 1206,
     1250, 1319, 1199, 1207]
  , [     1251, 1310, 1253, 1209, 1210, 1311, 1212, 1255, 1211, 1326, 1213, 1214,
     1258, 1266, 1260, 1215, 1259, 1267, 1261, 1262, 1270, 1340, 1383, 1263,
     1271, 1341, 1342, 1386, 1273, 1274, 1343, 1276, 1395, 1275, 1390, 1277,
     1278, 1423, 1391, 1399, 1279, 1445, 1433, 1401, 1402, 1436, 1404, 1435,
     1403, 1437, 1405, 1406, 1458, 1452, 1439, 1407, 1459, 1453, 1454, 1462,
     1506, 1565, 1455, 1463]
  , [     1507, 1580, 1509, 1465, 1466, 1581, 1468, 1511, 1467, 1668, 1469, 1470,
     1514, 1522, 1516, 1471, 1515, 1523, 1517, 1518, 1526, 1793, 1597, 1519,
     1527, 1650, 1644, 1599, 1529, 1530, 1645, 1532, 1654, 1531, 1679, 1533,
     1534, 1801, 1701, 1689, 1535, 1658, 1692, 1660, 1691, 1659, 1693, 1661,
     1662, 1714, 1708, 1695, 1663, 1715, 1709, 1710, 1718, 1762, 1831, 1711,
     1719, 1763, 1822, 1765]
  , [     1721, 1722, 1823, 1724, 1767, 1723, 1838, 1725, 1726, 1770, 1778, 1772,
     1727, 1771, 1779, 1773, 1774, 1782, 1852, 1895, 1775, 1783, 1853, 1854,
     1898, 1785, 1786, 1855, 1788, 1907, 1787, 1902, 1789, 1790, 1935, 1903,
     1911, 1791, 1957, 1945, 1913, 1914, 1948, 1916, 1947, 1915, 1949, 1917,
     1918, 1970, 1964, 1951, 1919, 1971, 1965, 1966, 1974, 2018]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 506,
    maskSum lsU (getMask i) = i + 44 := by decide

theorem M_ok : ∀ i ∈ Finset.range 506,
    maskSum lsU (getMask i) = i + 44 := by
  intro i hi
  have hi' : i < 506 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 44 ≤ n → n ≤ 549 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 44), ?_⟩
  have h := M_ok (n - 44) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 44 ≤ n → n + 44 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 44 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 44 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (44 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4571725
