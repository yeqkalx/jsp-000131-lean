import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 18, 21, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 18, 21, 22}` and the cutoff `k = 1` at the cap `Y = 67108864`.  The seed certificate is a
mask table with `614` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·324 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38182122

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 18, 21, 22}

/-- The cap. -/
def Y : ℕ := 67108864

/-- The edge of the seed interval. -/
def E : ℕ := 324

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (18, 1), (21, 1),
   (22, 1), (3, 3), (8, 2), (3, 4), (3, 5),
   (18, 2), (21, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (18, 1), (21, 1),
   (22, 1), (3, 3), (8, 2), (3, 4), (3, 5),
   (18, 2), (21, 2), (22, 2), (8, 3), (3, 6),
   (3, 7), (8, 4), (18, 3), (3, 8), (21, 3),
   (22, 3), (3, 9), (8, 5), (3, 10), (18, 4),
   (3, 11), (21, 4), (22, 4), (8, 6), (3, 12),
   (3, 13), (18, 5), (8, 7), (21, 5), (3, 14),
   (22, 5), (3, 15), (8, 8), (18, 6), (3, 16)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 17 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 17 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 17 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 17).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 937 + 324 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     575, 629, 606, 622, 649, 607, 623, 632, 673, 631, 633, 771,
     651, 653, 676, 634, 636, 677, 635, 637, 775, 655, 664, 680,
     638, 665, 681, 639, 712, 689, 666, 668, 684, 667, 669, 685,
     714, 691, 693, 670, 686, 740, 671, 687, 696, 718, 695, 697,
     719, 728, 744, 727, 698, 700, 819, 699, 701, 730, 732, 748,
     731, 702, 749, 823]
  , [     703, 757, 734, 750, 855, 735, 751, 760, 827, 759, 761, 860,
     876, 859, 830, 762, 764, 831, 763, 765, 878, 905, 863, 879,
     766, 929, 887, 767, 1283, 907, 909, 932, 890, 892, 933, 891,
     893, 1287, 911, 920, 936, 894, 921, 937, 895, 968, 945, 922,
     924, 940, 923, 925, 941, 970, 947, 949, 926, 942, 996, 927,
     943, 952, 974, 951]
  , [     953, 975, 984, 1000, 983, 954, 956, 1331, 955, 957, 986, 988,
     1004, 987, 958, 1005, 1335, 959, 1013, 990, 1006, 1367, 991, 1007,
     1016, 1339, 1015, 1017, 1372, 1388, 1371, 1342, 1018, 1020, 1343, 1019,
     1021, 1390, 1417, 1375, 1391, 1022, 1441, 1399, 1023, 2078, 1419, 1421,
     1444, 1402, 1404, 1445, 1403, 1405, 2127, 1423, 1432, 1448, 1406, 1433,
     1449, 1407, 1480, 1457]
  , [     1434, 1436, 1452, 1435, 1437, 1453, 1482, 1459, 1461, 1438, 1454, 1508,
     1439, 1455, 1464, 1486, 1463, 1465, 1487, 1496, 1512, 1495, 1466, 1468,
     2171, 1467, 1469, 1498, 1500, 1516, 1499, 1470, 1517, 2175, 1471, 1525,
     1502, 1518, 2220, 1503, 1519, 1528, 2250, 1527, 1529, 2206, 2222, 2276,
     2207, 1530, 1532, 1536, 1531, 1533, 1537, 2264, 2280, 2263, 1534, 1538,
     1540, 1535, 1539, 1541]
  , [     2268, 2284, 2267, 2238, 1542, 1544, 2239, 1543, 1545, 1568, 2391, 1553,
     1569, 1546, 1548, 2295, 1547, 1549, 1572, 1555, 1557, 1573, 1550, 1604,
     2299, 1551, 1560, 1576, 1559, 1561, 1577, 1606, 1608, 1585, 1562, 1564,
     1580, 1563, 1565, 1581, 1610, 1587, 1589, 1566, 1582, 1636, 1567, 1583,
     1592, 1614, 1591, 1593, 1615, 1624, 1640, 1623, 1594, 1596, 2477, 1595,
     1597, 1626, 1628, 1644]
  , [     1627, 1598, 1645, 2488, 1599, 1653, 1630, 1646, 1673, 1631, 1647, 1656,
     1697, 1655, 1657, 1795, 1675, 1677, 1700, 1658, 1660, 1701, 1659, 1661,
     1799, 1679, 1688, 1704, 1662, 1689, 1705, 1663, 1736, 1713, 1690, 1692,
     1708, 1691, 1693, 1709, 1738, 1715, 1717, 1694, 1710, 1764, 1695, 1711,
     1720, 1742, 1719, 1721, 1743, 1752, 1768, 1751, 1722, 1724, 1843, 1723,
     1725, 1754, 1756, 1772]
  , [     1755, 1726, 1773, 1847, 1727, 1781, 1758, 1774, 1879, 1759, 1775, 1784,
     1851, 1783, 1785, 1884, 1900, 1883, 1854, 1786, 1788, 1855, 1787, 1789,
     1902, 1929, 1887, 1903, 1790, 1953, 1911, 1791, 2590, 1931, 1933, 1956,
     1914, 1916, 1957, 1915, 1917, 2639, 1935, 1944, 1960, 1918, 1945, 1961,
     1919, 1992, 1969, 1946, 1948, 1964, 1947, 1949, 1965, 1994, 1971, 1973,
     1950, 1966, 2020, 1951]
  , [     1967, 1976, 1998, 1975, 1977, 1999, 2008, 2024, 2007, 1978, 1980, 2683,
     1979, 1981, 2010, 2012, 2028, 2011, 1982, 2029, 2687, 1983, 2037, 2014,
     2030, 2732, 2015, 2031, 2040, 2762, 2039, 2041, 2718, 2734, 2788, 2719,
     2042, 2044, 2766, 2043, 2045, 2767, 2776, 2792, 2775, 2046, 2748, 2867,
     2047, 2749, 2778, 2780, 2796, 2779, 2750, 2797, 2871, 2751, 2805, 2782,
     2798, 2903, 2783, 2799]
  , [     2808, 2875, 2807, 2809, 2908, 2924, 2907, 2878, 2810, 2812, 2879, 2811,
     2813, 2926, 2953, 2911, 2927, 2814, 2977, 2935, 2815, 3331, 2955, 2957,
     2980, 2938, 2940, 2981, 2939, 2941, 3335, 2959, 2968, 2984, 2942, 2969,
     2985, 2943, 3016, 2993, 2970, 2972, 2988, 2971, 2973, 2989, 3018, 2995,
     2997, 2974, 2990, 3044, 2975, 2991, 3000, 3022, 2999, 3001, 3023, 3032,
     3048, 3031, 3002, 3004]
  , [     3379, 3003, 3005, 3034, 3036, 3052, 3035, 3006, 3053, 3383, 3007, 3061,
     3038, 3054, 3415, 3039, 3055, 3064, 3387, 3063, 3065, 3420, 3436, 3419,
     3390, 3066, 3068, 3391, 3067, 3069, 3438, 3465, 3423, 3439, 3070, 3489,
     3447, 3071]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 614,
    maskSum lsU (getMask i) = i + 324 := by decide

theorem M_ok : ∀ i ∈ Finset.range 614,
    maskSum lsU (getMask i) = i + 324 := by
  intro i hi
  have hi' : i < 614 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 324 ≤ n → n ≤ 937 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 324), ?_⟩
  have h := M_ok (n - 324) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 324 ≤ n → n + 324 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 324 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 324 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (324 : ℚ) - 1 ≤
      (67108864 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38182122
