import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 6, 15, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 6, 15, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `439` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·159 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4561519

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 6, 15, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 159

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (15, 1), (4, 2),
   (19, 1), (5, 2), (6, 2), (4, 3), (5, 3),
   (6, 3), (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (15, 1), (4, 2),
   (19, 1), (5, 2), (6, 2), (4, 3), (5, 3),
   (6, 3), (15, 2), (4, 4), (19, 2), (5, 4),
   (4, 5), (6, 4), (5, 5), (15, 3), (4, 6),
   (19, 3), (6, 5), (5, 6), (4, 7), (6, 6),
   (15, 4), (4, 8), (5, 7), (19, 4), (4, 9),
   (6, 7), (5, 8), (15, 5), (4, 10), (6, 8),
   (5, 9), (19, 5), (4, 11), (5, 10), (6, 9),
   (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 597 + 159 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     443, 445, 446, 476, 489, 490, 447, 477, 478, 491, 493, 494,
     479, 596, 609, 495, 503, 590, 598, 611, 505, 506, 508, 652,
     660, 507, 509, 510, 604, 617, 618, 511, 605, 606, 619, 621,
     622, 607, 666, 668, 623, 631, 667, 669, 670, 633, 634, 636,
     671, 724, 635, 637, 638, 718, 726, 739, 639, 698, 700, 805,
     783, 699, 701, 702]
  , [     732, 745, 746, 703, 733, 734, 747, 749, 750, 735, 813, 814,
     751, 759, 865, 815, 823, 761, 762, 764, 825, 826, 763, 765,
     766, 827, 829, 830, 767, 873, 874, 831, 861, 862, 875, 877,
     878, 863, 922, 924, 879, 887, 923, 925, 926, 889, 890, 892,
     927, 980, 891, 893, 894, 974, 982, 995, 895, 954, 956, 1117,
     1118, 955, 957, 958]
  , [     988, 1001, 1002, 959, 989, 990, 1003, 1005, 1006, 991, 1148, 1183,
     1007, 1015, 1149, 1150, 1230, 1017, 1018, 1020, 1210, 1212, 1019, 1021,
     1022, 1213, 1214, 1244, 1023, 1258, 1215, 1245, 1246, 1259, 1261, 1262,
     1247, 1325, 1326, 1263, 1271, 1377, 1327, 1335, 1273, 1274, 1276, 1337,
     1338, 1275, 1277, 1278, 1339, 1341, 1342, 1279, 1385, 1386, 1343, 1373,
     1374, 1387, 1389, 1390]
  , [     1375, 1434, 1436, 1391, 1399, 1435, 1437, 1438, 1401, 1402, 1404, 1439,
     1492, 1403, 1405, 1406, 1486, 1494, 1507, 1407, 1466, 1468, 2427, 2429,
     1467, 1469, 1470, 1500, 1513, 1514, 1471, 1501, 1502, 1515, 1517, 1518,
     1503, 1620, 1633, 1519, 1527, 1614, 1622, 1635, 1529, 1530, 1532, 1676,
     1684, 1531, 1533, 1534, 1628, 1641, 1642, 1535, 1629, 1630, 1643, 1645,
     1646, 1631, 1690, 1692]
  , [     1647, 1655, 1691, 1693, 1694, 1657, 1658, 1660, 1695, 1748, 1659, 1661,
     1662, 1742, 1750, 1763, 1663, 1722, 1724, 1829, 1807, 1723, 1725, 1726,
     1756, 1769, 1770, 1727, 1757, 1758, 1771, 1773, 1774, 1759, 1837, 1838,
     1775, 1783, 1889, 1839, 1847, 1785, 1786, 1788, 1849, 1850, 1787, 1789,
     1790, 1851, 1853, 1854, 1791, 1897, 1898, 1855, 1885, 1886, 1899, 1901,
     1902, 1887, 1946, 1948]
  , [     1903, 1911, 1947, 1949, 1950, 1913, 1914, 1916, 1951, 2004, 1915, 1917,
     1918, 1998, 2006, 2019, 1919, 1978, 1980, 2939, 2941, 1979, 1981, 1982,
     2012, 2025, 2026, 1983, 2013, 2014, 2027, 2029, 2030, 2015, 3049, 3050,
     2031, 2039, 3038, 3051, 3053, 2041, 2042, 2044, 3231, 3055, 2043, 2045,
     2046, 3278, 3065, 3066, 2047, 3258, 3260, 3067, 3069, 3070, 3261, 3262,
     3292, 3071, 3306, 3263]
  , [     3293, 3294, 3307, 3309, 3310, 3295, 3373, 3374, 3311, 3319, 3425, 3375,
     3383, 3321, 3322, 3324, 3385, 3386, 3323, 3325, 3326, 3387, 3389, 3390,
     3327, 3433, 3434, 3391, 3421, 3422, 3435, 3437, 3438, 3423, 3482, 3484,
     3439, 3447, 3483, 3485, 3486, 3449, 3450, 3452, 3487, 3540, 3451, 3453,
     3454, 3534, 3542, 3555, 3455, 3514, 3516]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 439,
    maskSum lsU (getMask i) = i + 159 := by decide

theorem M_ok : ∀ i ∈ Finset.range 439,
    maskSum lsU (getMask i) = i + 159 := by
  intro i hi
  have hi' : i < 439 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 159 ≤ n → n ≤ 597 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 159), ?_⟩
  have h := M_ok (n - 159) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 159 ≤ n → n + 159 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 159 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 159 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (159 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4561519
