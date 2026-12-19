import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 19, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 19, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `544` entries for the `12` smallest labels of the row; the remaining
`24` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·281 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341922

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 19, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 281

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (4, 2), (19, 1),
   (22, 1), (3, 3), (4, 3), (3, 4), (3, 5),
   (4, 4), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (4, 2), (19, 1),
   (22, 1), (3, 3), (4, 3), (3, 4), (3, 5),
   (4, 4), (19, 2), (22, 2), (3, 6), (4, 5),
   (3, 7), (4, 6), (3, 8), (19, 3), (22, 3),
   (4, 7), (3, 9), (3, 10), (4, 8), (19, 4),
   (3, 11), (22, 4), (4, 9), (3, 12), (4, 10),
   (3, 13), (19, 5), (4, 11), (3, 14), (22, 5),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 824 + 281 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     537, 538, 582, 553, 539, 583, 540, 555, 585, 541, 542, 593,
     557, 543, 588, 565, 559, 589, 590, 567, 597, 591, 569, 570,
     599, 1069, 571, 601, 572, 641, 617, 573, 574, 604, 619, 575,
     605, 606, 645, 621, 607, 1084, 629, 623, 1085, 649, 631, 770,
     657, 633, 634, 652, 659, 635, 653, 636, 705, 661, 637, 638,
     677, 663, 639, 778]
  , [     665, 666, 710, 681, 667, 711, 668, 683, 713, 669, 670, 721,
     685, 671, 716, 693, 687, 717, 718, 695, 725, 719, 697, 698,
     727, 841, 699, 729, 700, 813, 745, 701, 702, 732, 747, 703,
     733, 734, 847, 749, 735, 855, 757, 751, 857, 828, 759, 873,
     829, 761, 762, 875, 831, 763, 862, 764, 877, 863, 765, 766,
     879, 1341, 767, 887]
  , [     1387, 913, 889, 890, 908, 915, 891, 909, 892, 961, 917, 893,
     894, 933, 919, 895, 1402, 921, 922, 966, 937, 923, 967, 924,
     939, 969, 925, 926, 977, 941, 927, 972, 949, 943, 973, 974,
     951, 981, 975, 953, 954, 983, 1453, 955, 985, 956, 1455, 1001,
     957, 958, 988, 1003, 959, 989, 990, 2202, 1005, 991, 1468, 1013,
     1007, 1469, 1470, 1015]
  , [     1515, 1471, 1017, 1018, 2252, 1517, 1019, 2253, 1020, 1519, 2261, 1021,
     1022, 2234, 2263, 1023, 1530, 2265, 2236, 1531, 2281, 1532, 2238, 2268,
     1533, 1534, 1536, 2270, 1535, 1537, 1538, 2391, 2293, 1539, 2393, 1540,
     2295, 2409, 1541, 1542, 2298, 2411, 1543, 2299, 2398, 1545, 1546, 2399,
     1553, 1547, 2415, 1548, 1555, 1600, 1549, 1550, 1601, 1557, 1551, 2451,
     1573, 1559, 1604, 2497]
  , [     1561, 1562, 1606, 1577, 1563, 1607, 1564, 1579, 1609, 1565, 1566, 1617,
     1581, 1567, 1612, 1589, 1583, 1613, 1614, 1591, 1621, 1615, 1593, 1594,
     1623, 2510, 1595, 1625, 1596, 1665, 1641, 1597, 1598, 1628, 1643, 1599,
     1629, 1630, 1669, 1645, 1631, 2539, 1653, 1647, 2526, 1673, 1655, 1794,
     1681, 1657, 1658, 1676, 1683, 1659, 1677, 1660, 1729, 1685, 1661, 1662,
     1701, 1687, 1663, 1802]
  , [     1689, 1690, 1734, 1705, 1691, 1735, 1692, 1707, 1737, 1693, 1694, 1745,
     1709, 1695, 1740, 1717, 1711, 1741, 1742, 1719, 1749, 1743, 1721, 1722,
     1751, 1865, 1723, 1753, 1724, 1837, 1769, 1725, 1726, 1756, 1771, 1727,
     1757, 1758, 1871, 1773, 1759, 1879, 1781, 1775, 1881, 1852, 1783, 1897,
     1853, 1785, 1786, 1899, 1855, 1787, 1886, 1788, 1901, 1887, 1789, 1790,
     1903, 2645, 1791, 1911]
  , [     2618, 1937, 1913, 1914, 1932, 1939, 1915, 1933, 1916, 1985, 1941, 1917,
     1918, 1957, 1943, 1919, 2669, 1945, 1946, 1990, 1961, 1947, 1991, 1948,
     1963, 1993, 1949, 1950, 2001, 1965, 1951, 1996, 1973, 1967, 1997, 1998,
     1975, 2005, 1999, 1977, 1978, 2007, 2714, 1979, 2009, 1980, 2759, 2025,
     1981, 1982, 2012, 2027, 1983, 2013, 2014, 2764, 2029, 2015, 2765, 2037,
     2031, 2773, 2767, 2039]
  , [     2746, 2775, 2041, 2042, 2777, 2748, 2043, 2793, 2044, 2750, 2780, 2045,
     2046, 2781, 2782, 2047, 2797, 2783, 2903, 2805, 2799, 2905, 2876, 2807,
     2921, 2877, 2809, 2810, 2923, 2879, 2811, 2910, 2812, 2925, 2911, 2813,
     2814, 2927, 3389, 2815, 2935, 3435, 2961, 2937, 2938, 2956, 2963, 2939,
     2957, 2940, 3009, 2965, 2941, 2942, 2981, 2967, 2943, 3450, 2969, 2970,
     3014, 2985, 2971, 3015]
  , [     2972, 2987, 3017, 2973, 2974, 3025, 2989, 2975, 3020, 2997, 2991, 3021,
     3022, 2999, 3029, 3023, 3001, 3002, 3031, 3501, 3003, 3033, 3004, 3503,
     3049, 3005, 3006, 3036, 3051, 3007, 3037, 3038]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 544,
    maskSum lsU (getMask i) = i + 281 := by decide

theorem M_ok : ∀ i ∈ Finset.range 544,
    maskSum lsU (getMask i) = i + 281 := by
  intro i hi
  have hi' : i < 544 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 281 ≤ n → n ≤ 824 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 281), ?_⟩
  have h := M_ok (n - 281) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 281 ≤ n → n + 281 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 281 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 281 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (281 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341922
