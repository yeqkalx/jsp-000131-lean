import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 17, 18, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 17, 18, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `535` entries for the `12` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·286 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38171823

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 17, 18, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 286

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (17, 1), (18, 1),
   (23, 1), (3, 3), (8, 2), (3, 4), (3, 5),
   (17, 2), (18, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (17, 1), (18, 1),
   (23, 1), (3, 3), (8, 2), (3, 4), (3, 5),
   (17, 2), (18, 2), (8, 3), (23, 2), (3, 6),
   (3, 7), (8, 4), (17, 3), (18, 3), (3, 8),
   (23, 3), (3, 9), (8, 5), (3, 10), (17, 4),
   (18, 4), (3, 11), (8, 6), (23, 4), (3, 12),
   (17, 5), (3, 13), (18, 5), (8, 7), (3, 14),
   (23, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 820 + 286 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     538, 540, 592, 539, 541, 554, 556, 564, 555, 542, 565, 596,
     543, 589, 558, 566, 612, 559, 567, 598, 1030, 591, 599, 570,
     572, 624, 571, 573, 604, 642, 603, 605, 574, 620, 628, 575,
     606, 629, 646, 607, 1039, 622, 630, 1062, 623, 631, 650, 652,
     660, 651, 634, 636, 674, 635, 637, 654, 662, 708, 655, 638,
     709, 678, 639, 778]
  , [     666, 668, 720, 667, 669, 682, 684, 692, 683, 670, 693, 724,
     671, 717, 686, 694, 740, 687, 695, 726, 795, 719, 727, 698,
     700, 752, 699, 701, 732, 799, 731, 733, 702, 748, 756, 703,
     734, 757, 847, 735, 826, 750, 758, 827, 751, 759, 898, 859,
     861, 830, 762, 764, 831, 763, 765, 902, 863, 1236, 878, 766,
     1198, 879, 767, 906]
  , [     908, 916, 907, 890, 892, 930, 891, 893, 910, 918, 964, 911,
     894, 965, 934, 895, 1268, 922, 924, 976, 923, 925, 938, 940,
     948, 939, 926, 949, 980, 927, 973, 942, 950, 996, 943, 951,
     982, 1414, 975, 983, 954, 956, 1008, 955, 957, 988, 1420, 987,
     989, 958, 1004, 1012, 959, 990, 1013, 1430, 991, 1423, 1006, 1014,
     1446, 1007, 1015, 1434]
  , [     1436, 1488, 1435, 1018, 1020, 1452, 1019, 1021, 1438, 1461, 1492, 1439,
     1022, 1454, 1462, 1023, 1455, 1463, 1494, 2443, 1487, 1495, 1466, 1468,
     1520, 1467, 1469, 1500, 2447, 1499, 1501, 1470, 1516, 1524, 1471, 1502,
     1525, 2459, 1503, 2474, 1518, 1526, 2475, 1519, 1527, 2516, 2463, 2509,
     2478, 1530, 1532, 2479, 1531, 1533, 1536, 2511, 2519, 1537, 1534, 2544,
     2491, 1535, 1538, 1540]
  , [     2523, 1539, 1541, 2540, 2548, 2495, 2526, 1542, 1552, 2527, 1543, 1553,
     2550, 1568, 2543, 1546, 1548, 1556, 1547, 1549, 1557, 1570, 1572, 2555,
     1550, 1558, 1604, 1551, 1559, 1605, 1574, 1584, 2559, 1562, 1564, 1616,
     1563, 1565, 1578, 1580, 1588, 1579, 1566, 1589, 1620, 1567, 1613, 1582,
     1590, 1636, 1583, 1591, 1622, 2571, 1615, 1623, 1594, 1596, 1648, 1595,
     1597, 1628, 1666, 1627]
  , [     1629, 1598, 1644, 1652, 1599, 1630, 1653, 1670, 1631, 2602, 1646, 1654,
     2603, 1647, 1655, 1674, 1676, 1684, 1675, 1658, 1660, 1698, 1659, 1661,
     1678, 1686, 1732, 1679, 1662, 1733, 1702, 1663, 1802, 1690, 1692, 1744,
     1691, 1693, 1706, 1708, 1716, 1707, 1694, 1717, 1748, 1695, 1741, 1710,
     1718, 1764, 1711, 1719, 1750, 1819, 1743, 1751, 1722, 1724, 1776, 1723,
     1725, 1756, 1823, 1755]
  , [     1757, 1726, 1772, 1780, 1727, 1758, 1781, 1871, 1759, 1850, 1774, 1782,
     1851, 1775, 1783, 1922, 1883, 1885, 1854, 1786, 1788, 1855, 1787, 1789,
     1926, 1887, 2775, 1902, 1790, 2800, 1903, 1791, 1930, 1932, 1940, 1931,
     1914, 1916, 1954, 1915, 1917, 1934, 1942, 1988, 1935, 1918, 1989, 1958,
     1919, 2807, 1946, 1948, 2000, 1947, 1949, 1962, 1964, 1972, 1963, 1950,
     1973, 2004, 1951, 1997]
  , [     1966, 1974, 2020, 1967, 1975, 2006, 2955, 1999, 2007, 1978, 1980, 2032,
     1979, 1981, 2012, 2959, 2011, 2013, 1982, 2028, 2036, 1983, 2014, 2037,
     2971, 2015, 2986, 2030, 2038, 2987, 2031, 2039, 3028, 2975, 3021, 2990,
     2042, 2044, 2991, 2043, 2045, 3462, 3023, 3031, 3002, 2046, 3056, 3003,
     2047, 3036, 3468, 3035, 3037, 3006, 3052, 3060, 3007, 3038, 3061, 3478,
     3039, 3471, 3054, 3062]
  , [     3494, 3055, 3063, 3482, 3484, 3536, 3483, 3066, 3068, 3500, 3067, 3069,
     3486, 3509, 3540, 3487, 3070, 3502, 3510, 3071, 3503, 3511, 3542]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 535,
    maskSum lsU (getMask i) = i + 286 := by decide

theorem M_ok : ∀ i ∈ Finset.range 535,
    maskSum lsU (getMask i) = i + 286 := by
  intro i hi
  have hi' : i < 535 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 286 ≤ n → n ≤ 820 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 286), ?_⟩
  have h := M_ok (n - 286) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 286 ≤ n → n + 286 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 286 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 286 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (286 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38171823
