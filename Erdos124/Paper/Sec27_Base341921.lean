import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 19, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 19, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `581` entries for the `12` smallest labels of the row; the remaining
`24` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·262 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341921

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 19, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 262

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (4, 2), (19, 1),
   (21, 1), (3, 3), (4, 3), (3, 4), (3, 5),
   (4, 4), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (4, 2), (19, 1),
   (21, 1), (3, 3), (4, 3), (3, 4), (3, 5),
   (4, 4), (19, 2), (21, 2), (3, 6), (4, 5),
   (3, 7), (4, 6), (3, 8), (19, 3), (21, 3),
   (4, 7), (3, 9), (3, 10), (4, 8), (19, 4),
   (3, 11), (21, 4), (4, 9), (3, 12), (4, 10),
   (3, 13), (19, 5), (21, 5), (4, 11), (3, 14),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 842 + 262 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     521, 522, 544, 529, 523, 545, 524, 531, 576, 525, 526, 548,
     533, 527, 549, 550, 535, 580, 551, 537, 538, 553, 554, 539,
     561, 540, 1039, 556, 541, 542, 557, 558, 543, 565, 559, 1066,
     589, 567, 612, 597, 569, 570, 614, 599, 571, 615, 572, 602,
     617, 573, 574, 625, 604, 575, 620, 605, 606, 621, 622, 607,
     629, 623, 768, 1086]
  , [     631, 650, 672, 633, 634, 673, 652, 635, 704, 636, 654, 676,
     637, 638, 677, 678, 639, 708, 679, 665, 666, 681, 682, 667,
     689, 668, 781, 684, 669, 670, 685, 686, 671, 693, 687, 807,
     717, 695, 740, 725, 697, 698, 742, 727, 699, 743, 700, 730,
     745, 701, 702, 753, 732, 703, 748, 733, 734, 749, 750, 735,
     757, 751, 871, 828]
  , [     759, 873, 829, 761, 762, 860, 831, 763, 861, 764, 877, 878,
     765, 766, 879, 1341, 767, 887, 906, 928, 889, 890, 929, 908,
     891, 960, 892, 910, 932, 893, 894, 933, 934, 895, 964, 935,
     921, 922, 937, 938, 923, 945, 924, 1406, 940, 925, 926, 941,
     942, 927, 949, 943, 1450, 973, 951, 996, 981, 953, 954, 998,
     983, 955, 999, 956]
  , [     986, 1001, 957, 958, 1009, 988, 959, 1004, 989, 990, 1005, 1006,
     991, 1013, 1007, 1469, 1470, 1015, 1500, 1471, 1017, 1018, 1502, 1517,
     1019, 1503, 1020, 1519, 2276, 1021, 1022, 2234, 2278, 1023, 1530, 2279,
     2236, 1531, 2281, 1532, 2238, 2289, 1533, 1534, 2284, 1536, 1535, 2285,
     1537, 1538, 2293, 2287, 1539, 2364, 1540, 2409, 2365, 1541, 1542, 2396,
     2367, 1543, 2397, 2300]
  , [     1545, 1546, 1568, 1553, 1547, 1569, 1548, 1555, 1600, 1549, 1550, 1572,
     1557, 1551, 1573, 1574, 1559, 1604, 1575, 1561, 1562, 1577, 1578, 1563,
     1585, 1564, 2457, 1580, 1565, 1566, 1581, 1582, 1567, 1589, 1583, 2461,
     1613, 1591, 1636, 1621, 1593, 1594, 1638, 1623, 1595, 1639, 1596, 1626,
     1641, 1597, 1598, 1649, 1628, 1599, 1644, 1629, 1630, 1645, 1646, 1631,
     1653, 1647, 1792, 2526]
  , [     1655, 1674, 1696, 1657, 1658, 1697, 1676, 1659, 1728, 1660, 1678, 1700,
     1661, 1662, 1701, 1702, 1663, 1732, 1703, 1689, 1690, 1705, 1706, 1691,
     1713, 1692, 1805, 1708, 1693, 1694, 1709, 1710, 1695, 1717, 1711, 1831,
     1741, 1719, 1764, 1749, 1721, 1722, 1766, 1751, 1723, 1767, 1724, 1754,
     1769, 1725, 1726, 1777, 1756, 1727, 1772, 1757, 1758, 1773, 1774, 1759,
     1781, 1775, 1895, 1852]
  , [     1783, 1897, 1853, 1785, 1786, 1884, 1855, 1787, 1885, 1788, 1901, 1902,
     1789, 1790, 1903, 2660, 1791, 1911, 1930, 1952, 1913, 1914, 1953, 1932,
     1915, 1984, 1916, 1934, 1956, 1917, 1918, 1957, 1958, 1919, 1988, 1959,
     1945, 1946, 1961, 1962, 1947, 1969, 1948, 2720, 1964, 1949, 1950, 1965,
     1966, 1951, 1973, 1967, 2724, 1997, 1975, 2020, 2005, 1977, 1978, 2022,
     2007, 1979, 2023, 1980]
  , [     2010, 2025, 1981, 1982, 2033, 2012, 1983, 2028, 2013, 2014, 2029, 2030,
     2015, 2037, 2031, 2788, 2773, 2039, 2746, 2790, 2041, 2042, 2791, 2748,
     2043, 2793, 2044, 2750, 2801, 2045, 2046, 2796, 2781, 2047, 2797, 2798,
     2783, 2805, 2799, 2919, 2876, 2807, 2921, 2877, 2809, 2810, 2908, 2879,
     2811, 2909, 2812, 2925, 2926, 2813, 2814, 2927, 3389, 2815, 2935, 2954,
     2976, 2937, 2938, 2977]
  , [     2956, 2939, 3008, 2940, 2958, 2980, 2941, 2942, 2981, 2982, 2943, 3012,
     2983, 2969, 2970, 2985, 2986, 2971, 2993, 2972, 3454, 2988, 2973, 2974,
     2989, 2990, 2975, 2997, 2991, 3498, 3021, 2999, 3044, 3029, 3001, 3002,
     3046, 3031, 3003, 3047, 3004, 3034, 3049, 3005, 3006, 3057, 3036, 3007,
     3052, 3037, 3038, 3053, 3054, 3039, 3061, 3055, 3517, 3518, 3063, 3548,
     3519, 3065, 3066, 3550]
  , [     3565, 3067, 3551, 3068, 3567]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 581,
    maskSum lsU (getMask i) = i + 262 := by decide

theorem M_ok : ∀ i ∈ Finset.range 581,
    maskSum lsU (getMask i) = i + 262 := by
  intro i hi
  have hi' : i < 581 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 262 ≤ n → n ≤ 842 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 262), ?_⟩
  have h := M_ok (n - 262) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 262 ≤ n → n + 262 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 262 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 262 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (262 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341921
